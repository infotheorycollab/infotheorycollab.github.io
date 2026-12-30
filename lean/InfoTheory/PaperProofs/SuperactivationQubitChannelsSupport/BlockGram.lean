import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockComplete
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchJoint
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
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem gram_factor {A : Matrix I X ℂ} {C : Matrix J X ℂ}
    (ha : IsUnit (A*Aᴴ)) (he : Cᴴ*C = Aᴴ*A) :
    ∃ V : Matrix J I ℂ, Vᴴ*V = 1 ∧ V*A = C := by
  let T := Aᴴ * (A*Aᴴ)⁻¹
  have ht : A*T=1 := by
    unfold T
    rw [← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha)
  have hs : Tᴴ*Aᴴ=1 := by rw [← conjTranspose_mul,ht,conjTranspose_one]
  refine ⟨C*T,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ,he,
      ← Matrix.mul_assoc Tᴴ Aᴴ A,hs,Matrix.one_mul,ht]
  · apply sub_eq_zero.mp
    apply conjTranspose_mul_self_eq_zero.mp
    have hz : Cᴴ*(C*T*A-C)=0 := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,he,
        Matrix.mul_assoc Aᴴ A,ht,Matrix.mul_one,sub_self]
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc Tᴴ,hz,Matrix.mul_zero,Matrix.mul_zero,sub_self]
end Block
open Lean in
run_cmd do
  for n in #[``Block.gram_factor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
