import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitSlope
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LogSeries

/-! Closed-form evaluation of the erasure exponential-profile integral. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Set
noncomputable section

lemma deficit_log_ratio {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    -Real.log (1-x^2)/x = Real.log (1+x)-Real.log (1-x)-2*(deficit x/x) := by
  rw [show 1-x^2 = (1+x)*(1-x) by ring,
    Real.log_mul (by linarith : 1+x ≠ 0) (by linarith : 1-x ≠ 0)]
  unfold deficit Real.binEntropy
  rw [show 1-(1-x)/2 = (1+x)/2 by ring,Real.log_inv,Real.log_inv,
    Real.log_div (by linarith : 1-x ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : 1+x ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  field_simp
  ring

theorem exponential_area :
    (∫ x in (0:ℝ)..1, deficit x/x) = Real.log 2-Real.pi^2/24 := by
  have hd : IntervalIntegrable (fun x => deficit x/x) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact deficit_slope_mono
  have hp : IntervalIntegrable (fun x => Real.log (1+x)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 2)).comp_add_left 1
    norm_num at h
    exact h
  have hm : IntervalIntegrable (fun x => Real.log (1-x)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  have he : (∫ x in (0:ℝ)..1, Real.log (1+x)-Real.log (1-x)-2*(deficit x/x)) =
      Real.pi^2/12 := by
    rw [← integral_log_ratio,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hx =>
      (deficit_log_ratio hx.1 hx.2).symm
  rw [intervalIntegral.integral_sub (hp.sub hm) (hd.const_mul 2),
    intervalIntegral.integral_sub hp hm,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left Real.log,
    intervalIntegral.integral_comp_sub_left Real.log,integral_log,integral_log] at he
  norm_num at he
  linarith

end
run_cmd do
  for result in #[``deficit_log_ratio, ``exponential_area] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
