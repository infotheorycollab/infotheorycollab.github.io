import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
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

theorem process_pair (M : Measure (E × E)) [IsProbabilityMeasure M]
    {f g : E → E} (hf : Measurable f) (hg : Measurable g) :
    pairInfo (M.map (Prod.map f g)) ≤ pairInfo M := by
  have hm : Measurable (Prod.map f g) := by fun_prop
  have h1 : (M.map (Prod.map f g)).fst = M.fst.map f := by
    change (M.map _).map Prod.fst = (M.map Prod.fst).map f
    rw [Measure.map_map measurable_fst hm,Measure.map_map hf measurable_fst]
    rfl
  have h2 : (M.map (Prod.map f g)).snd = M.snd.map g := by
    change (M.map _).map Prod.snd = (M.map Prod.snd).map g
    rw [Measure.map_map measurable_snd hm,Measure.map_map hg measurable_snd]
    rfl
  rw [pairInfo,h1,h2,Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le _ _ hm

def center (P : Measure E) := P.map (fun w => w - ∫ v, v ∂P)

instance center_probability : IsProbabilityMeasure (center P) :=
  (Measure.isProbabilityMeasure_map_iff (μ := P) (measurable_id.sub measurable_const).aemeasurable).mpr
    inferInstance

theorem center_signal (Q : Measure E) [IsProbabilityMeasure Q] (ε : ℝ) :
    pairInfo (signal (center P) Q ε) ≤ pairInfo (signal P Q ε) := by
  let a := ∫ v, v ∂P
  let f (w : E) := w - a
  let g (z : E) := z - ε • a
  have hf : Measurable f := measurable_id.sub measurable_const
  have hg : Measurable g := measurable_id.sub measurable_const
  have hm : Measurable (Prod.map f g) := by fun_prop
  suffices signal (center P) Q ε = (signal P Q ε).map (Prod.map f g) by
    rw [this]
    exact process_pair _ hf hg
  have hp : Q.prod (center P) = (Q.prod P).map (Prod.map id f) := by
    simpa [center,f,a] using Measure.map_prod_map Q P measurable_id hf
  have hi : Measurable (Prod.map (id : E → E) f) := by fun_prop
  unfold signal
  rw [hp,Measure.map_map channel_meas hi,Measure.map_map hm channel_meas]
  congr 1
  funext x
  simp [Function.comp,channel,f,g,smul_sub,add_sub_assoc]

theorem mean_zero (h : Integrable (fun w => ‖w‖^2) P) :
    (∫ w, w ∂center P) = 0 := by
  unfold center
  have hm : Measurable (fun w : E => w - ∫ v, v ∂P) := measurable_id.sub measurable_const
  have hi : AEStronglyMeasurable (fun w : E => w) (center P) := measurable_id.aestronglyMeasurable
  rw [integral_map hm.aemeasurable hi]
  rw [integral_sub (first_moment h) (integrable_const _)]
  simp

theorem center_second (h : Integrable (fun w => ‖w‖^2) P) :
    Integrable (fun w => ‖w‖^2) (center P) := by
  let a := ∫ v, v ∂P
  have hm : Measurable (fun w : E => w - a) := measurable_id.sub measurable_const
  refine (integrable_map_measure (measurable_id.norm.pow_const 2).aestronglyMeasurable
    hm.aemeasurable).mpr ?_
  refine ((h.const_mul 2).add (integrable_const (2*‖a‖^2))).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with w
  change ‖‖w-a‖^2‖ ≤ 2*‖w‖^2 + 2*‖a‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖w‖-‖a‖),pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w a) 2]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.process_pair, ``Weak.center_signal, ``Weak.mean_zero, ``Weak.center_second] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
