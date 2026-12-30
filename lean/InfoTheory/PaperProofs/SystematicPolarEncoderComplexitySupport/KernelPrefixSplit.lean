import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.GeneralKernelTensor
import Mathlib.Data.Matrix.Block

/-! Prefix cancellation for general kernel tensor powers. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Split kernel words at the requested depth. -/
def kernelJoinWords (l s t : ℕ) : KernelWord l s × KernelWord l t ≃ KernelWord l (s + t) where
  toFun a := Fin.append a.1 a.2
  invFun w := (fun i => w (Fin.castAdd t i), fun i => w (Fin.natAdd s i))
  left_inv a := by
    apply Prod.ext <;> funext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := Fin.append_castAdd_natAdd

def kernelPrefixDiagonal {F A B : Type*} [Semiring F] [DecidableEq A]
    (D : A → Matrix B B F) : Matrix (A × B) (A × B) F :=
  Matrix.reindex (Equiv.prodComm B A) (Equiv.prodComm B A) (Matrix.blockDiagonal D)

private theorem kernelPrefixDiagonal_mul {F A B : Type*} [Semiring F] [DecidableEq A]
    [Fintype A] [Fintype B] (D E : A → Matrix B B F) :
    kernelPrefixDiagonal D * kernelPrefixDiagonal E = kernelPrefixDiagonal (fun a => D a * E a) := by
  simp only [kernelPrefixDiagonal, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

private theorem kernelPrefixDiagonal_const {F A B : Type*} [CommSemiring F] [DecidableEq A]
    (D : Matrix B B F) : kernelPrefixDiagonal (fun _ : A => D) = (1 : Matrix A A F) ⊗ₖ D :=
  (Matrix.one_kronecker _).symm

theorem kernelPrefix_conjugation {F A B : Type*} [CommSemiring F] [DecidableEq A]
    [DecidableEq B] [Fintype A] [Fintype B] (U V : Matrix A A F) (X Y : Matrix B B F)
    (D : A → Matrix B B F) :
    (U ⊗ₖ X) * kernelPrefixDiagonal D * (V ⊗ₖ Y) =
      (U ⊗ₖ (1 : Matrix B B F)) * kernelPrefixDiagonal (fun a => X * D a * Y) *
        (V ⊗ₖ (1 : Matrix B B F)) := by
  let outer := U ⊗ₖ (1 : Matrix B B F)
  let inner := (1 : Matrix A A F) ⊗ₖ X
  let outer' := V ⊗ₖ (1 : Matrix B B F)
  let inner' := (1 : Matrix A A F) ⊗ₖ Y
  have hL : outer * inner = U ⊗ₖ X := by simp [outer, inner, ← Matrix.mul_kronecker_mul]
  have hR : inner' * outer' = V ⊗ₖ Y := by simp [outer', inner', ← Matrix.mul_kronecker_mul]
  have hMid : inner * kernelPrefixDiagonal D * inner' = kernelPrefixDiagonal (fun a => X * D a * Y) := by
    simp only [inner, inner', ← kernelPrefixDiagonal_const, kernelPrefixDiagonal_mul]
  rw [← hL, ← hR]
  change (outer * inner) * kernelPrefixDiagonal D * (inner' * outer') = _
  calc
    _ = outer * (inner * kernelPrefixDiagonal D * inner') * outer' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hMid]

/-- The diagonal selection in the tensor projection. -/
def kernelSelectionDiagonal {F I : Type*} [Semiring F] [DecidableEq I]
    (p : I → Prop) [DecidablePred p] : Matrix I I F := Matrix.diagonal (fun i => if p i then 1 else 0)

private theorem kernel_selection_split {F : Type*} [Field F] {l s t : ℕ}
    (p : KernelWord l (s + t) → Prop) [DecidablePred p] :
    (kernelSelectionDiagonal (F := F) p).submatrix (kernelJoinWords l s t) (kernelJoinWords l s t) =
      kernelPrefixDiagonal (fun w => kernelSelectionDiagonal (fun u => p (kernelJoinWords l s t (w,u)))) := by
  classical
  ext x y
  rw [Matrix.submatrix_apply]
  change kernelSelectionDiagonal (F := F) p (kernelJoinWords l s t x) (kernelJoinWords l s t y) =
    (if x.1 = y.1 then kernelSelectionDiagonal (F := F) (fun u => p (kernelJoinWords l s t (x.1,u))) x.2 y.2 else 0)
  by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2
  · have hxy := Prod.ext hx hy
    subst y
    simp [kernelSelectionDiagonal]
  all_goals
    have hxy : x ≠ y := by intro h; subst y; contradiction
    have hSplit := (kernelJoinWords l s t).injective.ne hxy
    simp [kernelSelectionDiagonal, Matrix.diagonal_apply_ne, hx, hy, hSplit]

/-- After a split, all interactions beyond the prefix occur within the
    independent suffix blocks, prior to the final prefix transform. -/
theorem kernelTensor_systematic_prefix_split {F : Type*} [Field F] {l s t : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A.det)
    (p : KernelWord l (s + t) → Prop) [DecidablePred p] :
    let e := kernelJoinWords l s t
    let U := kernelTensor (s + t) A
    let S := kernelTensor s A
    let T := kernelTensor t A
    (U * kernelSelectionDiagonal p * U⁻¹).submatrix e e =
      (S ⊗ₖ (1 : Matrix (KernelWord l t) (KernelWord l t) F)) *
      kernelPrefixDiagonal (fun w => T * kernelSelectionDiagonal (fun u => p (e (w,u))) * T⁻¹) *
      (S⁻¹ ⊗ₖ (1 : Matrix (KernelWord l t) (KernelWord l t) F)) := by
  classical
  dsimp only
  have hSplit (M : Matrix (Fin l) (Fin l) F) :
      (kernelTensor (s + t) M).submatrix (kernelJoinWords l s t) (kernelJoinWords l s t) =
        kernelTensor s M ⊗ₖ kernelTensor t M := kernelTensor_append s t M
  rw [kernelTensor_nonsing_inv (s + t) A hA, kernelTensor_nonsing_inv s A hA,
    kernelTensor_nonsing_inv t A hA, ← Matrix.submatrix_mul_equiv _ _ _ (kernelJoinWords l s t) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (kernelJoinWords l s t) _, hSplit A, hSplit A⁻¹,
    kernel_selection_split]
  exact kernelPrefix_conjugation _ _ _ _ _

/-- All-selected suffixes cancel to a free identity, and all-omitted
    suffixes cancel to zero, independently of involutivity. -/
theorem kernelTensor_pure_block {F : Type*} [Field F] {l t : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A.det)
    (p : KernelWord l t → Prop) [DecidablePred p] :
    ((∀ w, p w) → kernelTensor t A * kernelSelectionDiagonal p * (kernelTensor t A)⁻¹ = 1) ∧
    ((∀ w, ¬p w) → kernelTensor t A * kernelSelectionDiagonal p * (kernelTensor t A)⁻¹ = 0) := by
  classical
  constructor
  · intro h
    rw [show kernelSelectionDiagonal (F := F) p = 1 by simp [kernelSelectionDiagonal, h],
      Matrix.mul_one, kernelTensor_nonsing_inv _ A hA, ← kernelTensor_mul,
      Matrix.mul_nonsing_inv _ hA, kernelTensor_one]
  · intro h
    simp [kernelSelectionDiagonal, h]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
