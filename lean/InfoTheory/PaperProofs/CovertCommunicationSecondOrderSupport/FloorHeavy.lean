import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorScore

/-! Heavy codewords: the true likelihood alone suffices uniformly for all score thresholds bounded below. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_heavy {D W A χ : ℝ} (hd : 0 < D) (hv : 0 < W) (hp : 0 < χ) (b t₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ n w t : ℝ, 0 < n → x ≤ A*√n → 2*x ≤ w → t₀ ≤ t →
      stdNormalCDF ((floorRate D b x-D*w)/(√w*√W)) ≤ floorSelf b W x * stdNormalCDF (t-x*√χ/√n) := by
  let a := stdNormalCDF (b/√W)
  let c := stdNormalCDF (t₀-A*√χ)
  have ha : 0 < a := (multiTesting_range _).1
  have hc : 0 < c := (multiTesting_range _).1
  have hac : a*c < 1 := (mul_le_of_le_one_right ha.le (multiTesting_range _).2.le).trans_lt
    (multiTesting_range _).2
  let T := gaussQinv (1-a*c)
  have ht : stdNormalCDF T = a*c := by
    have h : stdNormalCDF T = 1-(1-a*c) :=
      gaussQinv_cdf (sub_pos.mpr hac) (by linarith only [mul_pos ha hc])
    linarith
  let J := |b|+1
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (2*J/D)),Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (4*|T| *√W/D))] with x hx h₁ h₂ n w t hn hn' hw hlow
  have hx0 := zero_lt_one.trans_le hx
  have hw0 : 0 < w := by linarith
  have hr := sqrt_pos.mpr hx0
  have hlog := Real.log_le_sub_one_of_pos hr
  rw [log_sqrt hx0.le] at hlog
  have hm : floorRate D b x ≤ 3*D*x/2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₁) hr.le
    unfold floorRate
    unfold J at h
    linarith only [h,hlog,congrArg (fun y => D*y) (sq_sqrt hx0.le),
      mul_le_mul_of_nonneg_right (le_abs_self b) hr.le]
  have hT : (floorRate D b x-D*w)/(√w*√W) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hd).mp (h₂.trans (sqrt_le_sqrt (by linarith : x ≤ w)))) (sqrt_nonneg w)
    linarith only [h,hm,congrArg (fun y => D*y) (sq_sqrt hw0.le),
      mul_le_mul_of_nonneg_left hw hd.le,mul_le_mul_of_nonneg_right (neg_le_abs T)
        (show 0 ≤ √w*√W by positivity)]
  refine ((multiTesting_cdf_strict.monotone hT).trans_eq ht).trans ?_
  refine mul_le_mul (multiTesting_cdf_strict.monotone ?_) (multiTesting_cdf_strict.monotone ?_)
    hc.le (multiTesting_range _).1.le
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (div_nonneg (log_nonneg hx) (by positivity))) (sqrt_nonneg W)
  apply sub_le_sub hlow
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hn' (sqrt_nonneg χ)]

end
open Lean in
run_cmd do
  for decl in [``floor_heavy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
