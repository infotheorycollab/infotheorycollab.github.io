import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRange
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

theorem supported (N : Chan X B E) {P : Op B} (hp : P * N.out 1 = N.out 1) :
    (P ⊗ₖ (1 : Op E)) * N.V = N.V := by
  let Z := P - 1
  suffices he : (Z ⊗ₖ (1 : Op E)) * N.V = 0 by
    have hh : Z ⊗ₖ (1 : Op E) = P ⊗ₖ (1 : Op E) - 1 := by
      unfold Z
      rw [← one_kronecker_one (m:=B) (n:=E)]
      ext i j
      simp only [kroneckerMap_apply,Matrix.sub_apply,sub_mul]
    rw [hh,Matrix.sub_mul,Matrix.one_mul] at he
    exact sub_eq_zero.mp he
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [← trace_trR,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (Z ⊗ₖ (1 : Op E)),trR_map]
  have hh : Z*N.out 1 = 0 := by rw [show Z = P-1 from rfl,Matrix.sub_mul,hp,Matrix.one_mul,sub_self]
  rw [Chan.out,Matrix.mul_one] at hh
  rw [hh,Matrix.zero_mul,trace_zero]

def compressed (N : Chan X B E) (V : Matrix B I ℂ)
    (hp : V*Vᴴ*N.out 1 = N.out 1) : Chan X I E where
  V := (Vᴴ ⊗ₖ (1 : Op E)) * N.V
  iso := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ N.V,
      conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one,
      ← mul_kronecker_mul,Matrix.one_mul,supported N hp,N.iso]

theorem compress_out (N : Chan X B E) (V : Matrix B I ℂ)
    (hp : V*Vᴴ*N.out 1 = N.out 1) (ρ : Op X) :
    (compressed N V hp).out ρ = Vᴴ * N.out ρ * V := by
  unfold Chan.out
  dsimp only [compressed]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ N.V,
    Matrix.mul_assoc _ (N.V*ρ),trR_map,conjTranspose_conjTranspose]

theorem recover_out (N : Chan X B E) (V : Matrix B I ℂ)
    (hp : V*Vᴴ*N.out 1 = N.out 1) (ρ : Op X) :
    V * (compressed N V hp).out ρ * Vᴴ = N.out ρ := by
  have ht : (V ⊗ₖ (1 : Op E)) * (compressed N V hp).V = N.V := by
    dsimp only [compressed]
    rw [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,supported N hp]
  rw [Chan.out,← trR_map,Matrix.mul_assoc _ _ _]
  conv_rhs => rw [Chan.out,← ht]
  simp only [conjTranspose_mul,Matrix.mul_assoc]

end Block
open Lean in
run_cmd do
  for n in #[``Block.supported, ``Block.compressed, ``Block.compress_out, ``Block.recover_out] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
