import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyGap
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyContinuity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent

def scaleLaw (P : Measure E) (t : ℝ) := P.map (fun x => t • x)

instance scaleLaw_probability (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (scaleLaw P t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const.smul measurable_id).aemeasurable).mpr
    inferInstance

theorem scaleLaw_moment (hp : Integrable (fun x => ‖x‖^2) P) (t : ℝ) :
    Integrable (fun x => ‖x‖^2) (scaleLaw P t) ∧
    (∫ x, ‖x‖^2 ∂scaleLaw P t) = t^2 * ∫ x, ‖x‖^2 ∂P := by
  let f : E → ℝ := fun x => ‖x‖^2
  have hm : Measurable f := measurable_id.norm.pow_const 2
  have ht : Measurable (fun x : E => t • x) := measurable_const.smul measurable_id
  have he (x : E) : f (t • x) = t^2 * f x := by
    simp [f,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  change Integrable f (scaleLaw P t) ∧ (∫ x, f x ∂scaleLaw P t) = _
  constructor
  · exact (integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mpr
      ((hp.const_mul _).congr (Eventually.of_forall fun x => (he x).symm))
  rw [scaleLaw,integral_map ht.aemeasurable hm.aestronglyMeasurable]
  simp_rw [he,integral_const_mul] <;> rfl

theorem noise_law (P Q : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    (signal P Q t).snd = Q ∗ scaleLaw P t := by
  have ht : Measurable (fun x : E => t • x) := measurable_const.smul measurable_id
  have hm : Q.prod (scaleLaw P t) = (Q.prod P).map (Prod.map id (fun x => t • x)) := by
    simpa only [scaleLaw,Measure.map_id] using
      Measure.map_prod_map Q P measurable_id ht
  have ha : Measurable (fun z : E × E => z.1+z.2) := measurable_fst.add measurable_snd
  rw [signal,Measure.snd,Measure.map_map measurable_snd channel_meas,Measure.conv,hm,
    Measure.map_map ha (measurable_id.prodMap ht)] <;> rfl

theorem small_power (hq : finiteLaw Q) (P : ℕ → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    (hp : ∀ i, Integrable (fun x => ‖x‖^2) (P i)) {t : ℕ → ℝ}
    (ht : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂P i) atTop (𝓝 0)) :
    Tendsto (fun i => power (signal (P i) Q (t i)).snd) atTop (𝓝 (power Q)) := by
  have hm := fun i => scaleLaw_moment (hp i) (t i)
  have he := entropy_continuous hq.1 hq.2 (fun i => scaleLaw (P i) (t i))
    (fun i => (hm i).1) (ht.congr fun i => (hm i).2.symm)
  simp only [snd_one] at he
  simp only [noise_law,power]
  exact ((he.const_mul _).rexp).const_mul _

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.scaleLaw_moment, ``Reverse.noise_law, ``Reverse.small_power] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
