import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LogChain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

namespace Ent
variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable {V : Measure Ω} [SigmaFinite V] {f : Ω → ℝ}

theorem transfer (ha : P ≪ V) (hb : V ≪ Q) (hc : llr V Q =ᵐ[V] f)
    (hi : Integrable f P) (hp : Integrable (llr P V) P) :
    klDiv P Q ≠ ∞ ∧ (klDiv P Q).toReal = (∫ x, llr P V x ∂P) + ∫ x, f x ∂P := by
  have he : llr P Q =ᵐ[P] fun x => llr P V x + f x :=
    (log_chain ha hb).trans ((EventuallyEq.refl _ _).add (ha.ae_le hc))
  exact ⟨klDiv_ne_top (ha.trans hb) ((hp.add hi).congr he.symm),
    (toReal_klDiv_of_measure_eq (ha.trans hb) (by simp)).trans
      ((integral_congr_ae he).trans (integral_add hp hi))⟩

theorem recover_entropy (ha : Q ≪ V) (hb : V ≪ Q) (hc : llr V Q =ᵐ[V] f)
    (hi : Integrable f P) (hp : klDiv P Q ≠ ∞) :
    P ≪ V ∧ Integrable (llr P V) P := by
  obtain ⟨hac, hll⟩ := klDiv_ne_top_iff.mp hp
  have h := hac.trans ha
  refine ⟨h, (hll.sub hi).congr ?_⟩
  filter_upwards [log_chain h hb,h.ae_le hc] with x hx hy
  simp only [Pi.sub_apply,hx,hy,add_sub_cancel_right]

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.transfer, ``Ent.recover_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
