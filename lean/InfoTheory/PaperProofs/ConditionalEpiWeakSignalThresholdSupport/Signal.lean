import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ProductCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}
variable (Q : Measure E) [IsProbabilityMeasure Q] {ε : ℝ}

def channel (ε : ℝ) (x : E × E) := (x.2,x.1 + ε • x.2)

theorem channel_meas : Measurable (channel ε : E × E → E × E) := by
  unfold channel
  fun_prop

/-- The joint law of W and U + εW with independent W ~ P and U ~ Q. -/
def signal (ε : ℝ) := (Q.prod P).map (channel ε)

instance signal_probability : IsProbabilityMeasure (signal P Q ε) :=
  (Measure.isProbabilityMeasure_map_iff (μ := Q.prod P) (f := channel ε) channel_meas.aemeasurable).mpr inferInstance

theorem signal_fst : (signal P Q ε).fst = P := by
  have hm : Measurable (fun x : E × E => x.1 + ε • x.2) := by fun_prop
  unfold signal channel
  rw [Measure.fst_map_prodMk measurable_snd hm,Measure.map_snd_prod,measure_univ,one_smul]

def avg (P : Measure E) (ε : ℝ) (f : E × E → ℝ) (u : E) :=
  ∫ w, f (w,u + ε • w) ∂P

theorem average {f : E × E → ℝ} (hm : Measurable f) (hi : Integrable f (signal P Q ε)) :
    Integrable (avg P ε f) Q ∧ (∫ x, f x ∂signal P Q ε) = ∫ u, avg P ε f u ∂Q := by
  have hj : Integrable (fun x => f (channel ε x)) (Q.prod P) :=
    (integrable_map_measure hm.aestronglyMeasurable channel_meas.aemeasurable).mp hi
  refine ⟨hj.integral_prod_left,?_⟩
  rw [signal,integral_map channel_meas.aemeasurable hm.aestronglyMeasurable,integral_prod _ hj]
  rfl

theorem output_average {f : E → ℝ} (hm : Measurable f)
    (hi : Integrable f (signal P Q ε).snd) :
    Integrable (avg P ε (fun x => f x.2)) Q ∧
    (∫ z, f z ∂(signal P Q ε).snd) = ∫ u, avg P ε (fun x => f x.2) u ∂Q := by
  have hj : Integrable (fun x : E × E => f x.2) (signal P Q ε) :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp hi
  change _ ∧ (∫ z, f z ∂(signal P Q ε).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact average P Q (hm.comp measurable_snd) hj

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.channel_meas, ``Weak.signal_probability, ``Weak.signal_fst, ``Weak.average, ``Weak.output_average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
