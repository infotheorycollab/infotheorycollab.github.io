import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureThreshold
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Rank increments and coefficient recovery for an arbitrary linear kernel. -/

open Matrix Submodule
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The portion of row i observed after erasing the complementary columns. -/
def kernelObservedRow {F : Type*} {l : ℕ} (G : Matrix (Fin l) (Fin l) F) (i : Fin l)
    (R : Finset (Fin l)) : ↥R → F := fun j => G i j.val

private def laterKernelCoefficients {F : Type*} {l : ℕ} (i : Fin l)
    (x : KernelTailCoordinates l i.val → F) (r : KernelTailCoordinates l (i.val + 1)) : F :=
  x (mdsTailSuccEquiv i (Sum.inr r))

private theorem kernelTailReceive_split {F : Type*} [Field F] {l : ℕ} (G : Matrix (Fin l) (Fin l) F)
    (i : Fin l) (R : Finset (Fin l)) (x : KernelTailCoordinates l i.val → F) :
    kernelTailReceive G i.val R x = x (mdsTailPivot i) • kernelObservedRow G i R +
      kernelTailReceive G (i.val + 1) R (laterKernelCoefficients i x) := by
  classical
  let e := mdsTailSuccEquiv i
  funext j
  change (∑ r : KernelTailCoordinates l i.val, G r.val j.val * x r) =
    x (mdsTailPivot i) * G i j.val +
      ∑ r : KernelTailCoordinates l (i.val + 1), G r.val j.val * laterKernelCoefficients i x r
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  simp [e, mdsTailSuccEquiv, mdsTailPivot, mul_comm]

private def combineKernelCoefficients {F : Type*} {l : ℕ} (i : Fin l) (a : F)
    (y : KernelTailCoordinates l (i.val + 1) → F) : KernelTailCoordinates l i.val → F :=
  Sum.elim (fun _ : Unit => a) y ∘ (mdsTailSuccEquiv i).symm

private theorem combineKernelCoefficients_head {F : Type*} {l : ℕ} (i : Fin l) (a : F)
    (y : KernelTailCoordinates l (i.val + 1) → F) : combineKernelCoefficients i a y (mdsTailPivot i) = a := by
  change combineKernelCoefficients i a y (mdsTailSuccEquiv i (Sum.inl ())) = a
  simp [combineKernelCoefficients]

private theorem combineKernelCoefficients_tail {F : Type*} {l : ℕ} (i : Fin l) (a : F)
    (y : KernelTailCoordinates l (i.val + 1) → F) :
    laterKernelCoefficients i (combineKernelCoefficients i a y) = y := by
  funext r
  simp [laterKernelCoefficients, combineKernelCoefficients]

theorem kernelTailReceive_range_succ {F : Type*} [Field F] {l : ℕ} (G : Matrix (Fin l) (Fin l) F)
    (i : Fin l) (R : Finset (Fin l)) :
    (kernelTailReceive G i.val R).range = (kernelTailReceive G (i.val + 1) R).range ⊔
      Submodule.span F {kernelObservedRow G i R} := by
  let T := (kernelTailReceive G (i.val + 1) R).range
  let W := Submodule.span F {kernelObservedRow G i R}
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    rw [kernelTailReceive_split]
    have hSubW : W ≤ T ⊔ W := le_sup_right
    have hSubT : T ≤ T ⊔ W := le_sup_left
    have hRow : kernelObservedRow G i R ∈ T ⊔ W :=
      hSubW (Submodule.subset_span (Set.mem_singleton _))
    have hLater : kernelTailReceive G (i.val + 1) R (laterKernelCoefficients i x) ∈ T ⊔ W :=
      hSubT ⟨_, rfl⟩
    exact (T ⊔ W).add_mem ((T ⊔ W).smul_mem _ hRow) hLater
  · apply sup_le
    · rintro z ⟨y, rfl⟩
      refine ⟨combineKernelCoefficients i 0 y, ?_⟩
      rw [kernelTailReceive_split, combineKernelCoefficients_head, combineKernelCoefficients_tail, zero_smul, zero_add]
    · apply Submodule.span_le.mpr
      intro z hz
      have he : z = kernelObservedRow G i R := hz
      subst z
      refine ⟨combineKernelCoefficients i 1 0, ?_⟩
      rw [kernelTailReceive_split, combineKernelCoefficients_head, combineKernelCoefficients_tail, one_smul,
        map_zero, add_zero]

/-- A coefficient is recovered exactly when its observed row is outside
    the range from the remaining coefficients. -/
theorem kernelTailRecovers_iff_row_outside_range {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : Fin l) (R : Finset (Fin l)) :
    kernelTailRecovers G i R ↔ kernelObservedRow G i R ∉ (kernelTailReceive G (i.val + 1) R).range := by
  constructor
  · rintro h ⟨y, hy⟩
    let x := combineKernelCoefficients i 1 (-y)
    have hObs : kernelTailReceive G i.val R x = 0 := by
      rw [kernelTailReceive_split]
      dsimp only [x]
      rw [combineKernelCoefficients_head, combineKernelCoefficients_tail, map_neg, hy, one_smul, add_neg_cancel]
    have hOne := h x hObs
    change combineKernelCoefficients i 1 (-y) (mdsTailPivot i) = 0 at hOne
    rw [combineKernelCoefficients_head] at hOne
    exact one_ne_zero hOne
  · intro h x hx
    by_contra hScalar
    rw [kernelTailReceive_split] at hx
    let T := (kernelTailReceive G (i.val + 1) R).range
    have hScaled : x (mdsTailPivot i) • kernelObservedRow G i R ∈ T := by
      rw [eq_neg_of_add_eq_zero_left hx]
      exact T.neg_mem ⟨_, rfl⟩
    apply h
    have hm := T.smul_mem ((x (mdsTailPivot i))⁻¹) hScaled
    rwa [smul_smul, inv_mul_cancel₀ hScalar, one_smul] at hm

/-- The rank difference is exactly one for a recovered coefficient and
    zero for an erased coefficient. -/
theorem kernelTailReceive_rank_increment {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : Fin l) (R : Finset (Fin l)) :
    Module.finrank F (kernelTailReceive G i.val R).range =
      Module.finrank F (kernelTailReceive G (i.val + 1) R).range +
        (by classical exact if kernelTailRecovers G i R then 1 else 0) := by
  classical
  rw [kernelTailReceive_range_succ, kernelTailRecovers_iff_row_outside_range]
  by_cases h : kernelObservedRow G i R ∈ (kernelTailReceive G (i.val + 1) R).range
  · rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))]
    simp [h]
  · simpa [h, add_comm] using Submodule.finrank_sup_span_singleton h

private def allKernelCoefficients (l : ℕ) : KernelTailCoordinates l 0 ≃ Fin l where
  toFun r := r.val
  invFun r := ⟨r, Nat.zero_le _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

private theorem kernelTailReceive_zero_surjective {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (R : Finset (Fin l)) :
    Function.Surjective (kernelTailReceive G 0 R) := by
  classical
  intro y
  let v (j : Fin l) : F := if h : j ∈ R then y ⟨j, h⟩ else 0
  let x := G.transpose⁻¹ *ᵥ v
  have hT : IsUnit G.transpose.det := by simpa only [Matrix.det_transpose] using hG
  have hFull : G.transpose *ᵥ x = v := by
    change G.transpose *ᵥ (G.transpose⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G.transpose hT, Matrix.one_mulVec]
  refine ⟨fun r => x r.val, funext fun j => ?_⟩
  change (∑ r : KernelTailCoordinates l 0, G r.val j.val * x r.val) = y j
  calc
    _ = ∑ r : Fin l, G r j.val * x r := (allKernelCoefficients l).sum_comp (fun r => G r j.val * x r)
    _ = _ := by
      change (G.transpose *ᵥ x) j.val = y j
      rw [hFull]
      simp [v, j.property]

private theorem kernelTailReceive_end_zero {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (R : Finset (Fin l)) : kernelTailReceive G l R = 0 := by
  apply LinearMap.ext
  intro x
  have hx : x = 0 := by
    funext j
    exact False.elim ((not_le_of_gt j.val.isLt) j.property)
  rw [hx, map_zero, LinearMap.zero_apply]

/-- One recovered input coefficient per received coordinate, for every
    erasure mask and every invertible kernel. -/
theorem kernelTailRecovers_count_eq_received {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (R : Finset (Fin l)) :
    (by classical exact ∑ i : Fin l, if kernelTailRecovers G i R then (1 : ℕ) else 0) = R.card := by
  classical
  let d (i : ℕ) := Module.finrank F (kernelTailReceive G i R).range
  let success (j : ℕ) := if hj : j < l then (if kernelTailRecovers G (⟨j, hj⟩ : Fin l) R then 1 else 0) else 0
  have hFull : d 0 = R.card := by
    dsimp only [d]
    rw [LinearMap.range_eq_top.mpr (kernelTailReceive_zero_surjective G hG R), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hEmpty : d l = 0 := by simp [d, kernelTailReceive_end_zero]
  have hTel (k : ℕ) (hk : k ≤ l) : d 0 = d k + ∑ j ∈ Finset.range k, success j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hSlack : k < l := hk
      have hStep : d k = d (k + 1) + success k := by
        simpa only [d, success, dite_eq_left hSlack] using
          kernelTailReceive_rank_increment G (⟨k, hSlack⟩ : Fin l) R
      rw [Finset.sum_range_succ]
      have h := ih hSlack.le
      omega
  have hCount : (∑ i : Fin l, if kernelTailRecovers G i R then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.range l, success j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [success, i.isLt]
  rw [hCount]
  simpa only [hFull, hEmpty, zero_add] using (hTel l le_rfl).symm

/-- The remaining coefficients are erased, one for each erased column. -/
theorem kernelTailErased_count {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (R : Finset (Fin l)) :
    (by classical exact ∑ i : Fin l, if ¬kernelTailRecovers G i R then (1 : ℕ) else 0) = l - R.card := by
  classical
  have h : (∑ i : Fin l, ((if kernelTailRecovers G i R then (1 : ℕ) else 0) +
      (if ¬kernelTailRecovers G i R then 1 else 0))) = l := by
    have hOne (i : Fin l) : (if kernelTailRecovers G i R then (1 : ℕ) else 0) +
        (if ¬kernelTailRecovers G i R then 1 else 0) = 1 := by split_ifs <;> omega
    simp_rw [hOne]
    simp
  rw [Finset.sum_add_distrib, kernelTailRecovers_count_eq_received G hG R] at h
  omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
