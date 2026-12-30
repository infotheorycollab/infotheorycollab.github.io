import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

abbrev Qb := Fin 2
abbrev Single := Op Qb
abbrev Joint := Op (Qb × Qb)

def block (X : Joint) (i j : Qb) : Single :=
  X.submatrix (fun a => (a,i)) (fun b => (b,j))

/-- A block determinant identity valid without invertibility of any subblock.
Use row selectors and multiply on the right by a shear. -/
lemma minor_shear (A B C D E F G H T : Single)
    (h : fromBlocks A B C D * fromBlocks E F G H = 1) :
    (A + B*T).det = (fromBlocks A B C D).det * (H - T*F).det := by
  let X := fromBlocks A B C D
  let Y := fromBlocks E F G H
  let P : Op (Qb ⊕ Qb) := fromBlocks 1 0 0 0
  let R : Op (Qb ⊕ Qb) := fromBlocks 0 0 (-T) 1
  let L : Op (Qb ⊕ Qb) := fromBlocks 1 0 T 1
  let Z := P * X + R
  have hd : L.det = 1 := by simp [L]
  have hz : Z * L = fromBlocks (A+B*T) B 0 1 := by
    simp [Z,P,X,R,L,fromBlocks_multiply,fromBlocks_add]
  have hx : X * Y = 1 := h
  have hy : Z * Y = fromBlocks 1 0 (G-T*E) (H-T*F) := by
    unfold Z
    rw [Matrix.add_mul,Matrix.mul_assoc,hx,Matrix.mul_one]
    simp [P,R,Y,fromBlocks_multiply,fromBlocks_add,sub_eq_add_neg,add_comm]
  have hdZ : Z.det = (A+B*T).det := by
    simpa [det_mul,hd] using congrArg Matrix.det hz
  have hdY : Z.det * Y.det = (H-T*F).det := by
    simpa [det_mul] using congrArg Matrix.det hy
  change _ = X.det * _
  rw [← hdZ,← hdY,mul_left_comm,← det_mul,hx,det_one,mul_one]

/-- Enumerate the two blocks in either order. -/
def split (i j : Qb) (h : i ≠ j) : (Qb ⊕ Qb) ≃ (Qb × Qb) where
  toFun := Sum.elim (fun a => (a,i)) (fun a => (a,j))
  invFun := fun a => if a.2 = i then .inl a.1 else .inr a.1
  left_inv := by rintro (a|a) <;> simp [Ne.symm h]
  right_inv := by
    rintro ⟨a,b⟩
    fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all

lemma split_blocks (X : Joint) (i j : Qb) (h : i ≠ j) :
    X.submatrix (split i j h) (split i j h) =
      fromBlocks (block X i i) (block X i j) (block X j i) (block X j j) := by
  ext (a|a) (b|b) <;> rfl

lemma complementary {X Y : Joint} (hxy : X*Y = 1)
    (i j : Qb) (h : i ≠ j) (T : Single) :
    (block X i i + block X i j * T).det =
      X.det * (block Y j j - T * block Y i j).det := by
  let e := split i j h
  have he : X.submatrix e e * Y.submatrix e e = 1 := by
    rw [submatrix_mul_equiv,hxy,submatrix_one_equiv]
  dsimp only [e] at he
  rw [split_blocks,split_blocks] at he
  have hr := minor_shear _ _ _ _ _ _ _ _ T he
  rwa [← split_blocks X i j h,det_submatrix_equiv_self] at hr

open Lean in
run_cmd do
  for n in #[``minor_shear, ``split_blocks, ``complementary] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
