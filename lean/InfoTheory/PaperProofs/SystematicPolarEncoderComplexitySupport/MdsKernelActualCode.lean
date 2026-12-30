import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelPrefixMass
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasurePrunedComplexity

/-! The scalar MDS recursion is the actual erasure threshold code. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

universe u

theorem kernelErasureInformation_mds {F : Type*} [Field F] {l m : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hMds : kernelMdsTailDistance G) (z f : ℝ) :
    (kernelErasureInformation G z f : KernelWord l m → Prop) = mdsThresholdSet z f := by
  funext w
  unfold kernelErasureInformation mdsThresholdSet kernelScalarPath mdsErasurePath
  simp_rw [kernelSyntheticErasure_mds G hMds]
  rfl

theorem kernelErasureInformation_mds_upward {F : Type*} [Field F] {l m : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hMds : kernelMdsTailDistance G) {z f : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (x y : KernelWord l m) (hxy : x ≤ y) :
    kernelErasureInformation G z f x → kernelErasureInformation G z f y := by
  rw [kernelErasureInformation_mds G hMds]
  exact mdsErasure_threshold_upward hz x y hxy

/-- The final MDS row must survive every singleton observation.
    A column permutation to upper triangular form would have a zero there. -/
theorem mdsKernel_erasurePolarizing {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hMds : kernelMdsTailDistance G) :
    ¬∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0 := by
  classical
  rintro ⟨σ, hσ⟩
  let i : Fin l := ⟨l - 1, by omega⟩
  let j : Fin l := ⟨0, by omega⟩
  let R : Finset (Fin l) := {σ j}
  have hCard : l - i.val ≤ R.card := by simp [i, R]; omega
  have hRecover := (kernelTailRecovers_iff_card G hMds i R).mpr hCard
  let x : KernelTailCoordinates l i.val → F := fun _ => 1
  have hZero : kernelTailReceive G i.val R x = 0 := by
    funext c
    have hc : c.val = σ j := Finset.mem_singleton.mp c.property
    change (∑ r : KernelTailCoordinates l i.val, G r.val c.val * x r) = 0
    apply Finset.sum_eq_zero
    intro r _
    have hr : j < r.val := by
      change 0 < r.val.val
      have h := r.property
      change l - 1 ≤ r.val.val at h
      omega
    rw [hc, hσ r.val j hr, zero_mul]
  have hOne : (1 : F) = 0 := hRecover x hZero
  exact one_ne_zero hOne

/-- The general erasure tail bound, at an actual sampled depth, applies to
    the MDS process at an explicit size-only logarithmic scale. -/
theorem mdsKernel_logarithmic_tail {F : Type u} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (hMds : kernelMdsTailDistance G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {z f : ℝ}, 2 ≤ m → z ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ f →
      ∃ s : ℕ, s ≤ m ∧ (s : ℝ) ≤ C * (Real.logb 2 (m : ℝ) + Real.logb 2 f) ∧
        kernelMixedDensity (mdsThresholdSet (l := l) (m := m) z f) s ≤ 1 / (2 * (m : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := kernelErasure_prunedComplexity.{u} hl
  refine ⟨C, hC, ?_⟩
  intro m z f hm hz hf
  obtain ⟨⟨s, hs, hCut⟩, _⟩ := h G hG (mdsKernel_erasurePolarizing hl G hMds) hm hz hf
  refine ⟨min s m, min_le_right _ _, ?_, ?_⟩
  · exact (by exact_mod_cast min_le_left s m : ((min s m : ℕ) : ℝ) ≤ (s : ℝ)).trans hs
  · by_cases hsm : s < m
    · simpa only [min_eq_left hsm.le, kernelErasureInformation_mds G hMds] using hCut hsm
    · rw [min_eq_right (Nat.le_of_not_gt hsm), kernelMixedDensity_terminal (show 0 < l by omega)]
      positivity

/-- In particular, the actual transpose-kernel systematic parity map meets
    the stated complexity upper bound throughout the MDS threshold regimes. -/
theorem mdsKernel_prunedComplexity {l : ℕ} (hl : 2 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] (G : Matrix (Fin l) (Fin l) F),
      IsUnit G.det → kernelMdsTailDistance G →
      ∀ {m : ℕ} {z f : ℝ}, 2 ≤ m → z ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ f →
      let p : KernelWord l m → Prop := kernelErasureInformation G z f
      letI : DecidablePred p := Classical.decPred p
      ∃ θ : Equiv.Perm (Fin l),
        let σ := kernelWordPerm (m := m) θ
        let q (i : KernelWord l m) := p (σ.symm i)
        letI : DecidablePred q := Classical.decPred q
        let code := selectedKernelCode (kernelTensor m G.transpose) p
        ∃ hRead : Function.Bijective ((coordinateRead q).comp code.subtype),
          (fieldLinearGateComplexity (fun (x : {i // q i} → F) (j : {i // ¬q i}) =>
            coordinateSystematicProjection code q hRead (fun i => if h : q i then x ⟨i, h⟩ else 0) j.val) : ℝ) ≤
            C * (l : ℝ) ^ m * (Real.logb 2 (m : ℝ) + Real.logb 2 f) := by
  obtain ⟨C, hC, h⟩ := kernelErasure_prunedComplexity.{u} hl
  refine ⟨C, hC, ?_⟩
  intro F _ G hG hMds m z f hm hz hf
  exact (h G hG (mdsKernel_erasurePolarizing hl G hMds) hm hz hf).2
    (kernelErasureInformation_mds_upward G hMds hz)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
