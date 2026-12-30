import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockExtend
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RefOut
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable [Nonempty I] [Nonempty J] [Nonempty L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

def carry (R : Type) [Fintype R] [DecidableEq R] (N : Chan X B E) :
    Chan (R × X) (R × B) E where
  V := ((1 : Op R) ⊗ₖ N.V).submatrix (Equiv.prodAssoc R B E) id
  iso := by
    ext i j
    have ht := iso_left R N.iso
    rw [← ht]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    exact (Equiv.prodAssoc R B E).sum_comp (fun z =>
      star (((1 : Op R) ⊗ₖ N.V) z i) * ((1 : Op R) ⊗ₖ N.V) z j)

theorem carry_out (N : Chan X B E) (ρ : Op (R × X)) :
    (carry R N).out ρ = N.refOut ρ := by
  ext ⟨f,b⟩ ⟨g,c⟩
  simp [Chan.refOut,extend,Chan.out,trR,carry,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite,
    Fintype.sum_prod_type,apply_ite star,← Finset.ite_sum_zero]

theorem out_smul (N : Chan X B E) (z : ℂ) (ρ : Op X) :
    N.out (z • ρ) = z • N.out ρ := by
  ext i j
  simp [Chan.out,trR,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum]

theorem out_add (N : Chan X B E) (ρ τ : Op X) :
    N.out (ρ+τ) = N.out ρ + N.out τ := by
  ext i j
  simp [Chan.out,trR,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

theorem carry_tensor (N : Chan X B E) (A : Op R) (ρ : Op X) :
    (carry R N).out (A ⊗ₖ ρ) = A ⊗ₖ N.out ρ := by
  rw [carry_out]
  ext ⟨i,x⟩ ⟨j,y⟩
  change N.out (A i j • ρ) x y = A i j * N.out ρ x y
  rw [out_smul]
  <;> rfl

theorem carry_pos (N : Chan X B E) (hh : (N.out 1).PosDef) :
    ((carry R N).out 1).PosDef := by
  rw [← one_kronecker_one,carry_tensor]
  exact PosDef.one.kronecker hh

end Block
open Lean in
run_cmd do
  for n in #[``Block.carry, ``Block.carry_out, ``Block.out_smul, ``Block.out_add, ``Block.carry_tensor, ``Block.carry_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
