import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockTransport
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

variable {F : Type} [Fintype F] [DecidableEq F]

theorem carry_assoc (N : Chan X B E) (A : Op (F × (R × X))) :
    assoc ((carry F (carry R N)).out A) = N.refOut (assoc A) := by
  rw [carry_out]
  have he : (carry R N).out = N.refOut := funext (carry_out N)
  rw [Chan.refOut,he]
  rfl

theorem carry_information (N : Chan X B E) {ρ : Bit → Op (F × (R × X))}
    (h : ∀ i, IsState (ρ i)) :
    holevoNat (fun _ : Bit => 1/2) (fun i => N.refOut (assoc (ρ i))) =
    holevoNat (fun _ : Bit => 1/2) (fun i => (carry F (carry R N)).out (ρ i)) := by
  simpa only [carry_assoc] using assoc_gap
    (fun i => (carry F (carry R N)).out_state (h i))

theorem cln_pearson [Nonempty X] (N : Chan X B E) (h : CLN N) :
    PearsonComplete N := by
  intro R _ _ _ ρ ω hρ hω
  have hu : binary_order (carry R N) (carry R N.compl) := by
    intro d σ hσ
    rw [← carry_information N hσ,← carry_information N.compl hσ,N.refOut_compl]
    exact h (Slot d × R) 2 (fun _ => 1/2) (fun i => assoc (σ i))
      (fun _ => by norm_num) (by rw [Fin.sum_univ_two];norm_num)
      (fun i => assoc_state (hσ i))
  have ht := general_pearson _ _ hu hω hρ
  simpa only [MeasuredAt,carry_out,N.refOut_compl] using ht

end Block
open Lean in
run_cmd do
  for n in #[``Block.carry_assoc, ``Block.carry_information, ``Block.cln_pearson] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
