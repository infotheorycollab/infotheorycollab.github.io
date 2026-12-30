import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual finite erasure observations for the nested row codes of a kernel. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev KernelTailCoordinates (l i : ℕ) := {r : Fin l // i ≤ r.val}

private def kernelTailEquiv (l i : ℕ) : Fin (l - i) ≃ KernelTailCoordinates l i where
  toFun j := ⟨⟨i + j.val, by have := j.isLt; omega⟩, Nat.le_add_right _ _⟩
  invFun r := ⟨r.val.val - i, by have := r.val.isLt; omega⟩
  left_inv j := Fin.ext (Nat.add_sub_cancel_left i j.val)
  right_inv r := by
    apply Subtype.ext
    apply Fin.ext
    change i + (r.val.val - i) = r.val.val
    have := r.property
    omega

theorem kernelTailCoordinates_card (l i : ℕ) :
    Fintype.card (KernelTailCoordinates l i) = l - i := by
  simpa using (Fintype.card_congr (kernelTailEquiv l i)).symm

/-- The remaining coefficients act on the columns that reach the receiver. -/
noncomputable def kernelTailReceive {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : ℕ) (R : Finset (Fin l)) :
    (KernelTailCoordinates l i → F) →ₗ[F] (↥R → F) :=
  (G.transpose.submatrix (fun c : ↥R => c.val) (fun r : KernelTailCoordinates l i => r.val)).mulVecLin

/-- The MDS distance property for each nonzero combination of the final rows. -/
def kernelMdsTailDistance {F : Type*} [Field F] {l : ℕ} (G : Matrix (Fin l) (Fin l) F) : Prop := by
  classical
  exact ∀ (i : ℕ) (x : KernelTailCoordinates l i → F), x ≠ 0 →
    i + 1 ≤ (Finset.univ.filter fun c : Fin l => (∑ r, G r.val c * x r) ≠ 0).card

/-- At least the tail dimension's worth of observed columns determines all
    remaining coefficients. The support bound is the MDS distance input. -/
theorem kernelTailReceive_injective {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hMds : kernelMdsTailDistance G)
    (i : ℕ) (R : Finset (Fin l)) (hR : l - i ≤ R.card) :
    Function.Injective (kernelTailReceive G i R) := by
  classical
  intro x y hxy
  have hZero : kernelTailReceive G i R (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  by_contra hNe
  let S := Finset.univ.filter fun c : Fin l => (∑ r, G r.val c * (x - y) r) ≠ 0
  have hS : S.card ≤ l - R.card := by
    have hSubset : S ⊆ Finset.univ \ R := by
      intro c hc
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, fun hcr => ?_⟩
      exact (Finset.mem_filter.mp hc).2 (congrFun hZero (⟨c, hcr⟩ : ↥R))
    simpa [Finset.card_sdiff_of_subset (Finset.subset_univ R)] using Finset.card_le_card hSubset
  have hWeight : i + 1 ≤ S.card := hMds i (x - y) (sub_ne_zero.mpr hNe)
  omega

/-- Up to the tail dimension's worth of observed columns, the possible
    observations include every tuple on those columns. -/
theorem kernelTailReceive_surjective {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hMds : kernelMdsTailDistance G)
    (i : ℕ) (R : Finset (Fin l)) (hR : R.card ≤ l - i) :
    Function.Surjective (kernelTailReceive G i R) := by
  classical
  have hAvail : l - i - R.card ≤ (Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hCard⟩ := Finset.exists_subset_card_eq hAvail
  let S := T ∪ R
  have hDisjoint : Disjoint T R := Finset.disjoint_left.mpr fun j hj hj' =>
    (Finset.mem_sdiff.mp (hT hj)).2 hj'
  have hS : S.card = l - i := by
    rw [show S = T ∪ R by rfl, Finset.card_union_of_disjoint hDisjoint, hCard]
    omega
  have hSurj : Function.Surjective (kernelTailReceive G i S) := by
    have hDim : Module.finrank F (KernelTailCoordinates l i → F) = Module.finrank F (↥S → F) := by
      simp [Module.finrank_fintype_fun_eq_card, kernelTailCoordinates_card, Fintype.card_coe, hS]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp
      (kernelTailReceive_injective G hMds i S hS.ge)
  intro y
  let v (j : ↥S) := if h : j.val ∈ R then y ⟨j.val, h⟩ else 0
  obtain ⟨x, hx⟩ := hSurj v
  refine ⟨x, funext fun j => ?_⟩
  let jS : ↥S := ⟨j.val, Finset.mem_union_right T j.property⟩
  change kernelTailReceive G i S x jS = y j
  rw [hx]
  simp [v, jS, j.property]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
