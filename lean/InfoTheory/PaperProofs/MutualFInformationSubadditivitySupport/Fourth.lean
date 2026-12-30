import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Second
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Rare

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem Binary.four_smooth (h : Binary f) (hf : Smooth f) (h1 : f 1 = 0)
    (hk : DifferentiableAt ℝ (deriv f) 1) : Four f := by
  intro X _ hx p A B ha hb
  have e := Valid.rare (h.step1 hx hf h1 ha) hb (K_one h1 ha.2) (K_deriv hf hk h1 ha hb.2)
  unfold K at e
  unfold R
  linarith

open Lean in
run_cmd do
  for n in #[``Binary.four_smooth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
