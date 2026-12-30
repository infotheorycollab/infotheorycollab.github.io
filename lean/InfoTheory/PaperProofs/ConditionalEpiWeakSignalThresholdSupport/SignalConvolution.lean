import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.AddNoise
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SmoothSignal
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


theorem addNoise_signal (W R : Measure E) [IsProbabilityMeasure W] [IsProbabilityMeasure R]
    (t : ℝ) : addNoise (signal W Q t) R = signal W (Q ∗ R) t := by
  let f (z : (E × E) × E) := (z.1.1,z.1.2+z.2)
  let g (z : E × (E × E)) := (z.1,z.2.1+z.2.2+t • z.1)
  let s := Prod.map (Prod.swap : E × E → E × E) (id : E → E)
  let a : (E × E) × E ≃ᵐ E × E × E := MeasurableEquiv.prodAssoc
  let k (z : E × E) := z.1+z.2
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hs : Measurable s := measurable_swap.prodMap measurable_id
  have hk : Measurable k := measurable_fst.add measurable_snd
  have h₁ : (((Q.prod W).map (channel t)).prod R) =
      (((Q.prod W).prod R).map (Prod.map (channel t) id)) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map (Q.prod W) R channel_meas measurable_id
  have h₂ : (W.prod (Q ∗ R)) = (W.prod (Q.prod R)).map (Prod.map id k) := by
    simpa only [Measure.map_id,Measure.conv] using
      Measure.map_prod_map W (Q.prod R) measurable_id hk
  have h₃ : ((Q.prod W).prod R).map s = (W.prod Q).prod R := by
    simpa only [s,Measure.map_id,Measure.prod_swap] using
      (Measure.map_prod_map (Q.prod W) R measurable_swap measurable_id).symm
  have h₄ : ((W.prod Q).prod R).map a = W.prod (Q.prod R) := Measure.prodAssoc_prod
  calc
    addNoise (signal W Q t) R = (((Q.prod W).prod R).map (f ∘ Prod.map (channel t) id)) := by
      rw [addNoise,signal,h₁,Measure.map_map hf (channel_meas.prodMap measurable_id)]
    _ = (((Q.prod W).prod R).map s).map (g ∘ a) := by
      rw [Measure.map_map (hg.comp a.measurable) hs]
      congr 1
      funext z
      rcases z with ⟨⟨x,w⟩,r⟩
      change (w,x + t • w + r) = (w,x + r + t • w)
      rw [add_right_comm]
    _ = (W.prod (Q.prod R)).map g := by rw [h₃,← Measure.map_map hg a.measurable,h₄]
    _ = ((W.prod (Q ∗ R)).map Prod.swap).map (channel t) := by
      rw [h₂,Measure.map_map measurable_swap (measurable_id.prodMap hk),
        Measure.map_map channel_meas (measurable_swap.comp (measurable_id.prodMap hk))]
      rfl
    _ = signal W (Q ∗ R) t := by rw [Measure.prod_swap,signal]

theorem signal_conv_info (W : Measure E) [IsProbabilityMeasure W] (t : ℝ) :
    pairInfo (signal W (Q ∗ P) t) ≤ pairInfo (signal W Q t) := by
  rw [← addNoise_signal W P]
  exact addNoise_info _ _

theorem convolved_power_upper {W : Measure E} [IsProbabilityMeasure W]
    (hq : finiteLaw Q) (hp : finiteLaw P)
    (hw : Integrable (fun x => ‖x‖^2) W) {t τ : ℝ}
    (h : pairInfo (signal W Q t) ≤ ENNReal.ofReal (t^2*τ/2)) (hτ : 0 ≤ τ) :
    power (signal W (Q ∗ P) t).snd ≤ power (Q ∗ P) * exp (τ/finrank ℝ E*t^2) := by
  have hi := ENNReal.toReal_le_of_le_ofReal (by positivity) ((signal_conv_info (P := P) (Q := Q) W t).trans h)
  rw [power_noise (hq.conv hp) hw]
  apply mul_le_mul_of_nonneg_left _ (power_pos _).le
  rw [exp_le_exp]
  calc
    _ ≤ 2/(finrank ℝ E : ℝ)*(t^2*τ/2) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.addNoise_signal, ``Reverse.signal_conv_info, ``Reverse.convolved_power_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
