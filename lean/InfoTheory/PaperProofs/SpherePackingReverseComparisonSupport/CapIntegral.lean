import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Wallis

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real intervalIntegral

theorem half_integral (m : ℕ) : (∫ x in (0:ℝ)..1, slice m x) = wallis (m+1)/2 := by
  have he := integral_comp_neg (a:=0) (b:=1) (slice m)
  simp only [neg_zero, slice, neg_sq] at he
  have ha := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    ((slice_cont m).intervalIntegrable (-1) 0) ((slice_cont m).intervalIntegrable 0 1)
  rw [slice_integral] at ha
  unfold slice at ha ⊢
  linarith

theorem affine_slice {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    slice m ((1-t)*x+t) ≤ (√(1-t^2))^m * slice m x := by
  have h : 1 - ((1-t)*x+t)^2 ≤ (1-t^2)*(1-x^2) := by
    have hh := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'.le))
      (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    nlinarith
  unfold slice
  rw [← mul_pow, ← sqrt_mul (by nlinarith : 0 ≤ 1-t^2)]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h) _

theorem cap_strict {t : ℝ} (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    (∫ x in t..1, slice m x) < (√(1-t^2))^(m+1) * (wallis (m+1)/2) := by
  have he := smul_integral_comp_mul_add (a:=0) (b:=1) (slice m) (1-t) t
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at he
  rw [← he]
  have hl := integral_mono_on (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1)
    ((show Continuous (fun x => slice m ((1-t)*x+t)) from
      (slice_cont m).comp (by fun_prop : Continuous (fun x : ℝ => (1-t)*x+t))).intervalIntegrable _ _)
    ((continuous_const.mul (slice_cont m)).intervalIntegrable _ _)
    (fun x hx => affine_slice ht.le ht' hx m)
  simp only [Pi.mul_apply] at hl
  rw [integral_const_mul, half_integral] at hl
  apply (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'.le)).trans_lt
  rw [pow_succ (√(1-t^2)) m, mul_comm _ (√(1-t^2)), mul_assoc]
  have hp : 0 < 1-t^2 := by nlinarith
  have hw := wallis_pos (m+1)
  exact mul_lt_mul_of_pos_right ((lt_sqrt (by linarith : 0 ≤ 1-t)).2 (by nlinarith))
    (by positivity)

theorem weighted {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (m : ℕ) :
    (∫ x in t..1, x * slice m x) = (√(1-t^2))^(m+2)/((m:ℝ)+2) := by
  let f := fun y : ℝ => -(slice (m+2) y) / ((m:ℝ)+2)
  have hc : Continuous f := ((slice_cont _).neg.div_const _)
  have hd : ∀ x ∈ Set.Ioo t 1, HasDerivAt f (x * slice m x) x := by
    intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have h := (((((hasDerivAt_id' x).pow 2).const_sub (1:ℝ)).sqrt hp.ne').pow (m+2)).neg.div_const ((m:ℝ)+2)
    have hs := sqrt_pos_of_pos hp
    unfold f slice
    convert h using 1
    push_cast
    simp only [Pi.pow_apply, pow_one]
    rw [pow_succ (√(1-x^2)) m]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt_of_le ht'.le hc.continuousOn hd
    ((continuous_id'.mul (slice_cont m)).intervalIntegrable _ _)]
  simp [f, slice, neg_div]

theorem cap_weight {t : ℝ} (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    (∫ x in t..1, slice m x) ≤ (√(1-t^2))^(m+2)/(((m:ℝ)+2)*t) := by
  rw [← div_div, le_div_iff₀ ht, ← weighted ht.le ht' m, mul_comm, ← integral_const_mul]
  apply integral_mono_on ht'.le ((continuous_const.mul (slice_cont m)).intervalIntegrable _ _)
    ((continuous_id'.mul (slice_cont m)).intervalIntegrable _ _)
  intro x hx
  exact mul_le_mul_of_nonneg_right hx.1 (pow_nonneg (sqrt_nonneg _) m)

open Lean in
run_cmd do
  for result in [``half_integral, ``affine_slice, ``cap_strict, ``weighted, ``cap_weight] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
