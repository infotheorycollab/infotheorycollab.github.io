import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockCompress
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

theorem occupied [Nonempty X] (N : Chan X B E) :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
      (M : Chan X F E) (V : Matrix B F ℂ), Vᴴ*V = 1 ∧
      (M.out 1).PosDef ∧ ∀ A, V * M.out A * Vᴴ = N.out A := by
  have hn : N.out 1 ≠ 0 := by
    intro h
    have ht := congrArg Matrix.trace h
    rw [Chan.out,trace_trR,trace_mul_cycle,N.iso,Matrix.one_mul,trace_one,trace_zero] at ht
    exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') ht
  obtain ⟨F,ft,de,ne,V,T,hv,ht,he⟩ := range_factor (out_psd N PosSemidef.one) hn
  have hp : V*Vᴴ*N.out 1 = N.out 1 := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one]
  refine ⟨F,ft,de,ne,compressed N V hp,V,hv,?_,recover_out N V hp⟩
  rw [compress_out,he,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
    Matrix.mul_assoc,hv,Matrix.mul_one]
  exact ht

end Block
open Lean in
run_cmd do
  for n in #[``Block.occupied] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
