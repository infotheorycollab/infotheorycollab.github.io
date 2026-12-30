import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CovarianceMaximum
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SlopeFloor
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


theorem shift_power {Z : Measure E} [IsProbabilityMeasure Z] (h : Regular volume Z) (a : E) :
    power (Z.map (fun x => x+a)) = power Z := by
  let A := Homeomorph.addRight a
  have ht : Measure.map (fun x : E => x+a) volume = ENNReal.ofReal 1 • volume := by
    simp [map_add_right_eq_self]
  obtain ⟨_,he⟩ := entropy_map h A.toMeasurableEquiv.measurableEmbedding zero_lt_one ht
  change diffEntropy volume (Z.map (fun x => x+a)) = _ at he
  rw [power,power,he,Real.log_one,sub_zero]

theorem shifted_output (W Z : Measure E) [IsProbabilityMeasure W] [IsProbabilityMeasure Z]
    (a : E) (t : ℝ) :
    (signal (W.map (fun x => x+a)) Z t).snd =
      (signal W Z t).snd.map (fun z => z+t • a) := by
  let f (x : E) := x+a
  let g (z : E) := z+t • a
  have hf : Measurable f := measurable_id.add measurable_const
  have hg : Measurable g := measurable_id.add measurable_const
  have hi : Measurable (Prod.map (id : E → E) f) := measurable_id.prodMap hf
  have hp : Z.prod (W.map f) = (Z.prod W).map (Prod.map id f) := by
    simpa only [Measure.map_id] using Measure.map_prod_map Z W measurable_id hf
  change (signal (W.map f) Z t).snd = (signal W Z t).snd.map g
  simp only [signal,Measure.snd,hp,Measure.map_map channel_meas hi,
    Measure.map_map measurable_snd channel_meas,Measure.map_map measurable_snd (channel_meas.comp hi),
    Measure.map_map hg (measurable_snd.comp channel_meas)]
  congr 1
  ext z
  simp [Function.comp_def,channel,f,g,smul_add,add_assoc]

theorem center_gap (hp : finiteLaw P) (hq : finiteLaw Q) {W : Measure E}
    [IsProbabilityMeasure W] (hw : finiteLaw W) (t : ℝ) :
    commonGap Q P (center W) t = commonGap Q P W t := by
  have he (Z : Measure E) [IsProbabilityMeasure Z] (hz : finiteLaw Z) :
      power (signal (center W) Z t).snd = power (signal W Z t).snd := by
    simp only [center,sub_eq_add_neg,shifted_output]
    exact shift_power (noise_identity hz.1 hz.2 hw.2 t).1 _
  rw [commonGap,commonGap,he Q hq,he P hp,he (Q ∗ P) (hq.conv hp),(center_entropy hw).2]

theorem centered_slope {W : ℕ → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : ∀ i, finiteLaw (W i))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    {C : E →L[ℝ] E} (hc : ∀ i, Moments (center (W i)) C)
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ m n) (hC : C.IsPositive) (hn : C ≠ 0)
    {a b U r : ℝ} (ha : ENNReal.ofReal a ≤ CR.fisher Q C)
    (hb : ENNReal.ofReal b ≤ CR.fisher P C) (hU : ∀ i, power (W i) ≤ U)
    (hr : r < power Q * power P * ((a+b) / finrank ℝ E) - U * power (Q ∗ P)) :
    ∀ᶠ i in atTop, r ≤ commonGap Q P (W i) (t i) := by
  have hcc (i : ℕ) : center (center (W i)) = center (W i) := by
    rw [center,mean_zero (W i) (hw i).2]
    simp
  have htm : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂center (W i)) atTop (𝓝 0) := by
    simp_rw [(hc _).total]
    simpa using ((ht.mono_right nhdsWithin_le_nhds).pow 2).mul_const
      (LinearMap.trace ℝ E C.toLinearMap)
  filter_upwards [slope_floor (W := fun i => center (W i)) hp hq (fun i => (center_entropy (hw i)).1) ht htm
    (fun i => by rw [hcc i]; exact hc i) hm (fun i n => by rw [hcc i]; exact hu i n) hC hn ha hb
    (fun i => (center_entropy (hw i)).2.trans_le (hU i)) hr] with i hi
  exact hi.trans_eq (center_gap hp hq (hw i) (t i))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.shift_power, ``Reverse.shifted_output, ``Reverse.center_gap, ``Reverse.centered_slope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
