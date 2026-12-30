import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Shear
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TranslateBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak Potential

theorem noisy_density {g : E → ℝ} (hg : Bounded g) (hp : ∀ x, 0 ≤ g x)
    (hq : Q = volume.withDensity fun x => ENNReal.ofReal (g x)) (P : Measure E)
    [IsProbabilityMeasure P] :
    (signal P Q 1).snd = volume.withDensity fun x => ENNReal.ofReal (conv P g x) := by
  let f := fun x => ENNReal.ofReal (g x)
  have hf : Measurable f := hg.1.measurable.ennreal_ofReal
  ext s hs
  let F := fun z : E × E => s.indicator (fun x => f (x-z.1)) z.2
  have hm : Measurable F := by
    have he : F = (Prod.snd ⁻¹' s).indicator (fun z => f (z.2-z.1)) := by
      ext z
      by_cases hx : z.2 ∈ s <;> simp [F,hx]
    rw [he]
    exact (hf.comp (measurable_snd.sub measurable_fst)).indicator (measurable_snd hs)
  have h₁ : (signal P Q 1).snd s = ∫⁻ z, F z ∂P.prod volume := by
    rw [← Ent.shear_preserves P volume 1,lintegral_map hm channel_meas,
      Measure.snd_apply hs,signal,Measure.map_apply channel_meas (measurable_snd hs),hq,
      prod_withDensity_left hf,withDensity_apply _ (channel_meas (measurable_snd hs)),
      ← lintegral_indicator (channel_meas (measurable_snd hs))]
    refine lintegral_congr fun z => ?_
    by_cases hx : z.1 + z.2 ∈ s <;> simp [F,channel,hx,f]
  rw [h₁,lintegral_prod_symm' F hm,withDensity_apply _ hs,← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · simp only [F,hx,indicator_of_mem]
    exact (ofReal_integral_eq_lintegral_ofReal (hg.int P x)
      (Eventually.of_forall fun y => hp (x-y))).symm
  simp [F,hx]

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.noisy_density] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
