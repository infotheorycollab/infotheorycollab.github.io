import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.KLTransfer
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Reference
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Shear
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
variable {G : Measure E} [IsProbabilityMeasure G] [V.IsAddHaarMeasure] {c ε : ℝ}

def cost (c : ℝ) (x : E) := c + ‖x‖ ^ 2

theorem cost_int (c : ℝ) (hi : Integrable (fun x => ‖x‖^2) Q) : Integrable (cost c) Q :=
  (integrable_const c).add hi

theorem entropy_cost (hr : Reference V G c) (h : Regular V Q)
    (hi : Integrable (fun x => ‖x‖^2) Q) :
    klDiv Q G ≠ ∞ ∧ (klDiv Q G).toReal = -diffEntropy V Q + ∫ x, cost c x ∂Q := by
  rw [diffEntropy,neg_neg]
  exact transfer h.1 hr.full hr.cost (cost_int c hi) h.2

theorem joint_regular (P : Measure E) [IsProbabilityMeasure P] (ε : ℝ) (h : Regular V Q) :
    signal P Q ε ≪ P.prod V ∧
    Integrable (llr (signal P Q ε) (P.prod V)) (signal P Q ε) ∧
    (∫ x, llr (signal P Q ε) (P.prod V) x ∂signal P Q ε) = -diffEntropy V Q := by
  obtain ⟨ha,he⟩ := shear_log P ε h.1
  have hm := (measurable_llr (signal P Q ε) (P.prod V)).aestronglyMeasurable
    (μ := signal P Q ε)
  refine ⟨ha, (integrable_map_measure hm channel_meas.aemeasurable).mpr
    ((h.2.comp_fst P).congr he.symm), ?_⟩
  refine (integral_map (channel_meas (ε := ε)).aemeasurable hm).trans ?_
  refine (integral_congr_ae he).trans ?_
  rw [integral_fun_fst,probReal_univ,one_smul,diffEntropy,neg_neg]

theorem joint_cost (hr : Reference V G c) (h : Regular V Q)
    (hi : Integrable (fun x => ‖x‖^2) (signal P Q ε).snd) :
    klDiv (signal P Q ε) (P.prod G) ≠ ∞ ∧
    (klDiv (signal P Q ε) (P.prod G)).toReal =
      -diffEntropy V Q + ∫ x, cost c x ∂(signal P Q ε).snd := by
  have hm : Measurable (cost c : E → ℝ) := by unfold cost; fun_prop
  have hj := (integrable_map_measure hm.aestronglyMeasurable
    measurable_snd.aemeasurable).mp (cost_int c hi)
  obtain ⟨ha,hint,he⟩ := joint_regular P ε h
  have hb : P.prod V ≪ P.prod G := Measure.AbsolutelyContinuous.rfl.prod hr.full
  have hc : llr (P.prod V) (P.prod G) =ᵐ[P.prod V] fun x => cost c x.2 :=
    EventuallyEq.trans (hb.ae_le (log_right P hr.full))
      (Measure.quasiMeasurePreserving_snd.ae hr.cost)
  have ht := transfer ha hb hc hj hint
  rw [he] at ht
  unfold Measure.snd
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact ht

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.cost_int, ``Ent.entropy_cost, ``Ent.joint_regular, ``Ent.joint_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
