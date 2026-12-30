import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Four
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Triple
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Away
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Fourth

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


/-- Condition (c) in Theorem 1. -/
def Criterion (f : ℝ → ℝ) := Smooth f ∧ DifferentiableAt ℝ (deriv f) 1 ∧ Four f

theorem Binary.criterion (h : Binary f) (hg : Generator f) : Criterion f := by
  have hf := h.smooth hg
  have hk := h.second hg hf
  exact ⟨hf,hk,h.four_smooth hf hg.2 hk⟩

theorem Criterion.subadd (h : Criterion f) : Subadd f := Four.subadd h.2.2 h.1

theorem characterization (hg : Generator f) :
    (Subadd f ↔ Binary f) ∧ (Binary f ↔ Criterion f) ∧ (Subadd f ↔ Criterion f) := by
  exact ⟨⟨Subadd.binary,fun h => (Binary.criterion h hg).subadd⟩,
    ⟨fun h => Binary.criterion h hg,fun h => Subadd.binary h.subadd⟩,
    ⟨fun h => Binary.criterion (Subadd.binary h) hg,Criterion.subadd⟩⟩

theorem nonsmooth (hg : Generator f) {x : ℝ} (hx : 0 < x) (hd : ¬DifferentiableAt ℝ f x) :
    ¬ Subadd f := fun h => hd (Binary.smooth (Subadd.binary h) hg x hx)

open Lean in
run_cmd do
  for n in #[``Criterion, ``Binary.criterion, ``Criterion.subadd, ``characterization, ``nonsmooth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
