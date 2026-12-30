import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureTail
import Mathlib.Algebra.BigOperators.Fin

/-! The ordered synthetic erasure process for an MDS kernel. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def mdsErasureStep {l : ℕ} (z : ℝ) (i : Fin l) : ℝ := kernelErasureTail z l (i.val + 1)

theorem mdsErasureStep_unit {l : ℕ} (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : Fin l) :
    mdsErasureStep z i ∈ Set.Icc (0 : ℝ) 1 := kernelErasureTail_unit z hz l (i.val + 1)

theorem mdsErasureStep_complement {l : ℕ} (z : ℝ) (i : Fin l) :
    1 - mdsErasureStep z i = kernelErasureTail (1 - z) l (l - i.val) := by
  rw [mdsErasureStep, kernelErasureTail_reflect z (show i.val + 1 ≤ l + 1 by have := i.isLt; omega)]
  congr 1
  omega

theorem mdsErasureStep_interior {l : ℕ} (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (i : Fin l) :
    mdsErasureStep z i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hFirst : z ^ (i.val + 1) ≤ mdsErasureStep z i :=
    kernelErasureTail_pow_le z hz' i.isLt
  have hSecond : (1 - z) ^ (l - i.val) ≤ 1 - mdsErasureStep z i := by
    rw [mdsErasureStep_complement]
    exact kernelErasureTail_pow_le (1 - z) ⟨sub_nonneg.mpr hz.2.le, sub_le_self _ hz.1.le⟩
      (Nat.sub_le _ _)
  exact ⟨(pow_pos hz.1 _).trans_le hFirst, sub_pos.mp ((pow_pos (sub_pos.mpr hz.2) _).trans_le hSecond)⟩

theorem mdsErasureStep_index_antitone {l : ℕ} (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (mdsErasureStep (l := l) z) := by
  have h : Antitone (fun j : ℕ => kernelErasureTail z l j) :=
    antitone_nat_of_succ_le (kernelErasureTail_succIndex_le z hz l)
  intro i j hij
  exact h (Nat.succ_le_succ hij)

/-- The actual synthetic process starting from a q-ary erasure channel. -/
noncomputable def mdsErasurePath {l t : ℕ} (z : ℝ) (w : Fin t → Fin l) : ℝ :=
  (List.ofFn w).foldl mdsErasureStep z

theorem mdsErasurePath_antitone {l t : ℕ} (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (mdsErasurePath (l := l) (t := t) z) := by
  have hCompare {n : ℕ} (z y : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
      (hzy : z ≤ y) (v w : Fin n → Fin l) (hvw : v ≤ w) : mdsErasurePath y v ≥ mdsErasurePath z w := by
    induction n generalizing z y with
    | zero => simpa [mdsErasurePath] using hzy
    | succ n ih =>
      obtain ⟨⟨b, v'⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Fin l)).surjective v
      obtain ⟨⟨c, w'⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Fin l)).surjective w
      change (List.ofFn (Fin.cons c w')).foldl mdsErasureStep z ≤
        (List.ofFn (Fin.cons b v')).foldl mdsErasureStep y
      rw [List.ofFn_cons, List.ofFn_cons, List.foldl_cons, List.foldl_cons]
      have hb : b ≤ c := by simpa using hvw 0
      have hRest : v' ≤ w' := fun j => by simpa using hvw j.succ
      have hBranch : mdsErasureStep z c ≤ mdsErasureStep y b :=
        (kernelErasureTail_mono hz hy hzy l (c.val + 1)).trans (mdsErasureStep_index_antitone y hy hb)
      exact ih _ _ (mdsErasureStep_unit z hz c) (mdsErasureStep_unit y hy b) hBranch v' w' hRest
  intro v w hvw
  exact hCompare z z hz hz le_rfl v w hvw

/-- Threshold selection in the actual MDS erasure process is upward-closed. -/
theorem mdsErasure_threshold_upward {l t : ℕ} {z τ : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (v w : Fin t → Fin l) (hvw : v ≤ w) (hv : mdsErasurePath z v < τ) : mdsErasurePath z w < τ :=
  (mdsErasurePath_antitone z hz hvw).trans_lt hv

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
