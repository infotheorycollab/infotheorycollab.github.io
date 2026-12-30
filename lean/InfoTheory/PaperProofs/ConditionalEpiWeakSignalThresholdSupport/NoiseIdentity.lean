import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyCost
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.OutputMoment
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CompareKL
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

theorem noise_identity (h : Regular volume Q) (hq : Integrable (fun x => ‖x‖^2) Q)
    (hp : Integrable (fun w => ‖w‖^2) P) (ε : ℝ) :
    Regular volume (signal P Q ε).snd ∧ pairInfo (signal P Q ε) ≠ ∞ ∧
    diffEntropy volume (signal P Q ε).snd =
      diffEntropy volume Q + (pairInfo (signal P Q ε)).toReal ∧
    diffEntropy volume Q ≤ diffEntropy volume (signal P Q ε).snd := by
  obtain ⟨G,c,hG,hr⟩ := reference_exists E
  let M := signal P Q ε
  have hi := (output_moment hq hp ε).1
  obtain ⟨hf,he⟩ := joint_cost hr h hi
  have hchain := marginal_chain M G
  rw [show M.fst = P from signal_fst P Q] at hchain
  rw [hchain] at hf he
  obtain ⟨hd,hp'⟩ := ENNReal.add_ne_top.mp hf
  have hm : Regular volume M.snd := recover_entropy hr.density hr.full hr.cost (cost_int c hi) hd
  rw [ENNReal.toReal_add hd hp',(entropy_cost hr hm hi).2] at he
  change -diffEntropy volume M.snd + (∫ x, cost c x ∂M.snd) + (pairInfo M).toReal =
    -diffEntropy volume Q + ∫ x, cost c x ∂M.snd at he
  have ht : diffEntropy volume M.snd = diffEntropy volume Q + (pairInfo M).toReal := by linarith
  exact ⟨hm,hp',ht,(le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq ht.symm⟩

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.noise_identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
