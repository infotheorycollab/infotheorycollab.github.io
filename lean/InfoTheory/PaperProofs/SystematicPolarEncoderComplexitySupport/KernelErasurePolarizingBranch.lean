import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelCoordinateTailRanks
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureUniformContraction

/-! Finding the nontrivial power branch of any erasure-polarizing linear kernel. -/

open Matrix
open InfoTheory.PaperProofs.ReedMullerWeightPlateaus (erasureMass erasureMass_nonneg erasureMass_sum)
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A tail is coordinate-supported when its range is an entire coordinate subspace. -/
def kernelTailIsCoordinate {F : Type*} [Field F] {l : ℕ} (G : Matrix (Fin l) (Fin l) F) (i : ℕ) : Prop :=
  ∃ S : Finset (Fin l), (kernelFullTailReceive G i).range = kernelCoordinateSpace id S

private theorem kernelTail_coordinate_of_le {F : Type*} [Field F] {l i : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (hi : l ≤ i) : kernelTailIsCoordinate G i := by
  refine ⟨∅, ?_⟩
  rw [kernelCoordinateSpace_empty, ← Submodule.finrank_eq_zero]
  rw [kernelFullTailReceive_rank G hG i, Nat.sub_eq_zero_of_le hi]

private theorem kernel_column_upper_of_coordinate_tails {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (h : ∀ i, kernelTailIsCoordinate G i) :
    ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0 := by
  classical
  choose S hS using h
  have hCard (i : ℕ) : (S i).card = l - i := by
    have h := kernelFullTailReceive_rank G hG i
    rwa [hS i, kernelCoordinateSpace_rank] at h
  have hSub {i j : ℕ} (hij : i ≤ j) : S j ⊆ S i := by
    apply (kernelCoordinateSpace_le_iff (F := F)).mp
    rw [← hS j, ← hS i]
    exact kernelFullTailReceive_range_antitone G hij
  have hOne (i : Fin l) : (S i.val \ S (i.val + 1)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hSub (Nat.le_succ i.val)), hCard, hCard]
    have := i.isLt
    omega
  choose c hc using fun i : Fin l => Finset.card_eq_one.mp (hOne i)
  have hHere (i : Fin l) : c i ∈ S i.val ∧ c i ∉ S (i.val + 1) := by
    apply Finset.mem_sdiff.mp
    rw [hc i]
    exact Finset.mem_singleton_self _
  have hOrdered {i j : Fin l} (hij : i < j) : c i ≠ c j := by
    intro he
    exact (hHere i).2 (he.symm ▸ hSub hij (hHere j).1)
  have hInj : Function.Injective c := by
    intro i j hEq
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · exact hOrdered hlt hEq
    · exact hOrdered hgt hEq.symm
  let σ := Equiv.ofBijective c ⟨hInj, Finite.surjective_of_injective hInj⟩
  refine ⟨σ, fun i j hij => ?_⟩
  have hOutside : c j ∉ S i.val := fun hIn => (hHere j).2 (hSub hij hIn)
  have hRow : G i ∈ kernelCoordinateSpace (F := F) id (S i.val) := by
    rw [← hS, kernelFullTailReceive_range_span]
    exact Submodule.subset_span ⟨⟨i, le_rfl⟩, rfl⟩
  exact hRow (c j) hOutside

/-- The first non-coordinate tail above a coordinate-supported tail has at
    least two nonzero positions outside the latter's coordinates. -/
theorem kernelErasurePolarizing_large_coordinateRemainder {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) :
    ∃ i : Fin l, ∃ S : Finset (Fin l),
      (kernelFullTailReceive G (i.val + 1)).range = kernelCoordinateSpace id S ∧
      2 ≤ (kernelCoordinateRemainder G i S).card := by
  classical
  let bad := (Finset.univ : Finset (Fin l)).filter fun i => ¬kernelTailIsCoordinate G i.val
  have hBad : bad.Nonempty := by
    by_contra hEmpty
    apply hNo
    apply kernel_column_upper_of_coordinate_tails G hG
    intro i
    by_cases hi : i < l
    · by_contra hBadI
      apply hEmpty
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBadI⟩⟩
    · exact kernelTail_coordinate_of_le G hG (Nat.le_of_not_gt hi)
  let i := bad.max' hBad
  have hi : ¬kernelTailIsCoordinate G i.val := (Finset.mem_filter.mp (Finset.max'_mem bad hBad)).2
  have hNext : kernelTailIsCoordinate G (i.val + 1) := by
    by_cases h : i.val + 1 < l
    · by_contra hNoNext
      let j : Fin l := ⟨i.val + 1, h⟩
      have hj : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNoNext⟩
      have hMax : j ≤ i := Finset.le_max' _ _ hj
      exact Nat.not_succ_le_self _ hMax
    · exact kernelTail_coordinate_of_le G hG (Nat.le_of_not_gt h)
  obtain ⟨S, hS⟩ := hNext
  let D := kernelCoordinateRemainder G i S
  refine ⟨i, S, hS, ?_⟩
  change 2 ≤ D.card
  by_contra! hD
  apply hi
  refine ⟨S ∪ D, ?_⟩
  have hSub : (kernelFullTailReceive G i.val).range ≤ kernelCoordinateSpace id (S ∪ D) := by
    rw [kernelFullTailReceive_range_succ, hS]
    apply sup_le
    · exact (kernelCoordinateSpace_le_iff (F := F)).mpr Finset.subset_union_left
    · apply Submodule.span_le.mpr
      intro v hv
      change v = G i at hv
      subst v
      intro j hj
      by_contra hNonzero
      have hjS : j ∉ S := fun h => hj (Finset.mem_union_left _ h)
      exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS, hNonzero⟩))
  apply Submodule.eq_of_le_of_finrank_le hSub
  rw [kernelCoordinateSpace_rank, kernelFullTailReceive_rank G hG]
  have hScard := kernelFullTailReceive_rank G hG (i.val + 1)
  rw [hS, kernelCoordinateSpace_rank] at hScard
  have hCard := Finset.card_union_le S D
  have := i.isLt
  omega

/-- The selected branch has the same nontrivial power at every erasure rate. -/
theorem kernelErasurePolarizing_has_power_branch {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) :
    ∃ i : Fin l, ∃ d : ℕ, 2 ≤ d ∧ d ≤ l ∧ ∀ z : ℝ, kernelSyntheticErasure G z i = z ^ d := by
  classical
  obtain ⟨i, S, hS, hD⟩ := kernelErasurePolarizing_large_coordinateRemainder G hG hNo
  refine ⟨i, _, hD, ?_, fun z => kernelSyntheticErasure_of_coordinate_tail G i S hS z⟩
  simpa [kernelCoordinateRemainder] using
    (Finset.card_le_card (Finset.filter_subset (fun j : Fin l => j ∉ S ∧ G i j ≠ 0) Finset.univ))

theorem kernelSyntheticErasure_unit {F : Type*} [Field F] {l : ℕ} (G : Matrix (Fin l) (Fin l) F)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : Fin l) :
    kernelSyntheticErasure G z i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold kernelSyntheticErasure
  refine ⟨Finset.sum_nonneg (fun w _ => ?_), ?_⟩
  · split_ifs
    · exact le_rfl
    · exact erasureMass_nonneg hz w
  · rw [← erasureMass_sum (ι := Fin l) z]
    apply Finset.sum_le_sum
    intro w _
    split_ifs
    · exact erasureMass_nonneg hz w
    · exact le_rfl

/-- The exact ratio appearing in the erasure-channel Lyapunov estimate. -/
noncomputable def kernelErasureLyapunovRatio {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (z : ℝ) : ℝ :=
  (∑ i, Real.sqrt (kernelSyntheticErasure G z i * (1 - kernelSyntheticErasure G z i) / (z * (1 - z)))) / l

/-- Every erasure-polarizing kernel has a uniform strict contraction over
    all interior erasure rates. -/
theorem kernelErasurePolarizing_lyapunovSup_lt_one {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) :
    sSup (kernelErasureLyapunovRatio G '' Set.Ioo (0 : ℝ) 1) < 1 := by
  obtain ⟨i, d, hd, hdl, hPower⟩ := kernelErasurePolarizing_has_power_branch G hG hNo
  have hNonempty : (kernelErasureLyapunovRatio G '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨kernelErasureLyapunovRatio G (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩
  have hBound : sSup (kernelErasureLyapunovRatio G '' Set.Ioo (0 : ℝ) 1) ≤
      1 - 1 / (128 * (l : ℝ) ^ 3) := by
    apply csSup_le hNonempty
    rintro _ ⟨z, hz, rfl⟩
    exact kernelErasure_uniform_contraction_from_power hl hd hdl hz (kernelSyntheticErasure G z)
      (kernelSyntheticErasure_unit G ⟨hz.1.le, hz.2.le⟩) (kernelSyntheticErasure_sum G hG z) i (hPower z)
  exact hBound.trans_lt (sub_lt_self 1 (by positivity))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
