import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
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

variable {F : E → ℝ} {B : ℝ}

theorem small_bound (hc : ContinuousAt F 0) (hb : ∀ z, ‖F z‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ z, ‖F z - F 0‖ ≤ δ + C * ‖z‖^2 := by
  obtain ⟨r,hr,hl⟩ := Metric.continuousAt_iff.mp hc δ hδ
  have hB := (norm_nonneg _).trans (hb 0)
  refine ⟨2*B/r^2,fun z => ?_⟩
  rcases lt_or_ge ‖z‖ r with hz|hz
  · have hi := hl (show dist z 0 < r by simpa using hz)
    rw [dist_eq_norm] at hi
    exact hi.le.trans (le_add_of_nonneg_right (by positivity))
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 2)
    (by positivity : 0 ≤ 2*B/r^2)
  rw [div_mul_cancel₀ _ (by positivity)] at hi
  linarith [norm_sub_le (F z) (F 0),hb z,hb 0]

theorem small_average (W : ℕ → Measure E) [∀ n, IsProbabilityMeasure (W n)]
    (hc : ContinuousAt F 0) (hb : ∀ z, ‖F z‖ ≤ B)
    (hi : ∀ n, Integrable F (W n)) (hs : ∀ n, Integrable (fun z => ‖z‖^2) (W n))
    (ht : Tendsto (fun n => ∫ z, ‖z‖^2 ∂W n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, F z ∂W n) atTop (𝓝 (F 0)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨C,hC⟩ := small_bound hc hb (half_pos hδ)
  have hm : Tendsto (fun n => δ/2 + C * (∫ z, ‖z‖^2 ∂W n)) atTop (𝓝 (δ/2)) := by
    simpa using (ht.const_mul C).const_add (δ/2)
  filter_upwards [hm.eventually (gt_mem_nhds (half_lt_self hδ))] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  have hu : (∫ _ : E, F 0 ∂W n) = F 0 := by simp
  have hv : (∫ _ : E, δ/2 ∂W n) = δ/2 := by simp
  have hx := norm_integral_le_of_norm_le (f := fun z => F z - F 0)
    ((integrable_const (δ/2)).add ((hs n).const_mul C)) (Eventually.of_forall hC)
  simp only [Pi.add_apply] at hx
  rw [integral_sub (hi n) (integrable_const _),hu,
    integral_add (integrable_const _) ((hs n).const_mul C),hv,integral_const_mul] at hx
  exact hx

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.small_bound, ``Ent.small_average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
