import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockOrders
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

theorem eval_score (W D G : Op I) :
    score W (D-W) G = 2*((G*D).trace.re-(G*W).trace.re) - (G^2*W).trace.re := by
  rw [score,Matrix.sub_mul,trace_sub,Complex.sub_re,trace_mul_comm D G,
    trace_mul_comm W G,trace_mul_cycle G W G,pow_two]

theorem shadow_pearson (N : Chan X B E) (h : Shadow N) : PearsonComplete N := by
  obtain ⟨Φ,_,hΦ⟩ := h
  intro F _ _ _ ρ ω hρ hω v hv u hu
  obtain ⟨G,hg,rfl⟩ := hu
  obtain ⟨hh,ha,hb⟩ := hΦ F G ω hg hω
  obtain ⟨_,hc,_⟩ := hΦ F G ρ hg hρ
  have he := hv (show score (N.refEnv ω) (N.refEnv ρ-N.refEnv ω) (extend Φ G) ∈
    scores (N.refEnv ω) (N.refEnv ρ-N.refEnv ω) from ⟨_,hh,rfl⟩)
  rw [eval_score,ha,hc] at he
  rw [eval_score]
  exact le_trans (sub_le_sub_left hb _) he

end Block
open Lean in
run_cmd do
  for n in #[``Block.eval_score, ``Block.shadow_pearson] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
