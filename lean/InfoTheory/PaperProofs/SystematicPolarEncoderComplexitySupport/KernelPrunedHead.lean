import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPrefixSplit

/-! The first level of the actual general-kernel masked tensor projection. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev kernelHeadWords (l m : ℕ) : Fin l × KernelWord l m ≃ KernelWord l (m + 1) :=
  Fin.consEquiv (fun _ => Fin l)

def kernelHeadSlice {l m : ℕ} (p : KernelWord l (m + 1) → Prop) (b : Fin l) : KernelWord l m → Prop :=
  fun v => p (Fin.cons b v)

instance kernelHeadSliceDecidable {l m : ℕ} (p : KernelWord l (m + 1) → Prop)
    [DecidablePred p] (b : Fin l) : DecidablePred (kernelHeadSlice p b) := fun v => ‹DecidablePred p› _

/-- The general masked transform after the Bruhat lower factor cancels. -/
noncomputable def kernelMasked {F : Type*} [Field F] {l m : ℕ} (A : Matrix (Fin l) (Fin l) F)
    (p : KernelWord l m → Prop) [DecidablePred p] : Matrix (KernelWord l m) (KernelWord l m) F :=
  kernelTensor m A * kernelSelectionDiagonal p * (kernelTensor m A)⁻¹

private theorem kernelTensor_head {F : Type*} [CommSemiring F] {l m : ℕ} (A : Matrix (Fin l) (Fin l) F) :
    (kernelTensor (m + 1) A).submatrix (kernelHeadWords l m) (kernelHeadWords l m) =
      A ⊗ₖ kernelTensor m A := by
  ext x y
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, kernelTensor, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem kernelSelection_head {F : Type*} [Field F] {l m : ℕ}
    (p : KernelWord l (m + 1) → Prop) [DecidablePred p] :
    (kernelSelectionDiagonal (F := F) p).submatrix (kernelHeadWords l m) (kernelHeadWords l m) =
      kernelPrefixDiagonal (fun b => kernelSelectionDiagonal (kernelHeadSlice p b)) := by
  classical
  ext x y
  change kernelSelectionDiagonal (F := F) p (kernelHeadWords l m x) (kernelHeadWords l m y) =
    (if x.1 = y.1 then kernelSelectionDiagonal (F := F) (kernelHeadSlice p x.1) x.2 y.2 else 0)
  by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2
  · have hxy := Prod.ext hx hy
    subst y
    simp [kernelSelectionDiagonal, kernelHeadSlice, kernelHeadWords]
  all_goals
    have hxy : x ≠ y := by intro hh; subst y; contradiction
    have hSplit := (kernelHeadWords l m).injective.ne hxy
    simp [kernelSelectionDiagonal, Matrix.diagonal_apply_ne, hx, hy, hSplit]

/-- The first level exposes the original kernels around independently
    masked suffix tensors. -/
theorem kernelMasked_head {F : Type*} [Field F] {l m : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A.det)
    (p : KernelWord l (m + 1) → Prop) [DecidablePred p] :
    (kernelMasked A p).submatrix (kernelHeadWords l m) (kernelHeadWords l m) =
      (A ⊗ₖ (1 : Matrix (KernelWord l m) (KernelWord l m) F)) *
        kernelPrefixDiagonal (fun b => kernelMasked A (kernelHeadSlice p b)) *
        (A⁻¹ ⊗ₖ (1 : Matrix (KernelWord l m) (KernelWord l m) F)) := by
  unfold kernelMasked
  rw [kernelTensor_nonsing_inv (m + 1) A hA, kernelTensor_nonsing_inv m A hA,
    ← Matrix.submatrix_mul_equiv _ _ _ (kernelHeadWords l m) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (kernelHeadWords l m) _, kernelTensor_head, kernelTensor_head,
    kernelSelection_head]
  exact kernelPrefix_conjugation _ _ _ _ _

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
