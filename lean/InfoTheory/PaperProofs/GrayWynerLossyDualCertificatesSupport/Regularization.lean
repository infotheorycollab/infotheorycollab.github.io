import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Transfer
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.FullInformation
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.OperationalSandwich
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

/-- Ordinary two-decoder achievability instantiated on finite blocks.
This is the only coding theorem used for regularization. -/
def superLetters := ∀ n : ℕ, 0 < n → Achievability (iidDist p n)
    (Block.channel n W) (Block.channel n V) (Block.total n d) (Block.total n e)

variable [Nonempty X] {D F : ℝ} (hi : interiorPair p W V d e D F)
    (ha : superLetters p W V d e)
include hi

theorem all_feasible (n : ℕ) : (Block.feasible n p W V d e D F).Nonempty := by
  obtain ⟨δ,hδ,hD,hF,hd,he⟩ := strict_pair p W V d e hi
  exact full_information p W V d e n (by linarith) (by linarith) (by linarith) (by linarith)

include ha

theorem block_achievable (n : ℕ) (hn : 0 < n) :
    perSymbol p W V d e D F n ∈ rates p W V d e D F := by
  obtain ⟨δ,hδ,hD,hF,hd,he⟩ := strict_pair p W V d e hi
  apply transfer p W V d e hn (by linarith) (by linarith)
  apply ha n hn (n*D) (n*F)
  have h := all_feasible p W V d e hi n
  rw [Block.rates_eq] at h ⊢
  exact (Broadcast.attained _ _ _ h).1

theorem regularization :
    Tendsto (perSymbol p W V d e D F) atTop (nhds (sInf (rates p W V d e D F))) ∧
    sInf (rates p W V d e D F) =
      sInf (perSymbol p W V d e D F '' Set.Ioi 0) := by
  have hc := block_achievable p W V d e hi ha
  obtain ⟨ht,hl⟩ := limit_of_lower p W V d e hi ⟨_,hc 1 Nat.one_pos⟩
    (fun n hn => csInf_le ⟨0,fun _ hx => hx.1⟩ (hc n hn))
  exact ⟨ht,(hl.csInf_eq ⟨_,1,Nat.one_pos,rfl⟩).symm⟩

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.all_feasible, ``Operational.block_achievable, ``Operational.regularization] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
