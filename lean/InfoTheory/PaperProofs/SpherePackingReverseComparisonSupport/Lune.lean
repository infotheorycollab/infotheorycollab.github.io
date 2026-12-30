import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Moments

/-! Convert the missing inner portion of a lune slice into a shifted cap. -/
noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real intervalIntegral Filter Topology

def innerSlice (m : ℕ) (t c x : ℝ) := (√(1-x^2-2*c*(x-t)))^m
def body (m : ℕ) (t : ℝ) := ∫ x in t..1, slice m x
def missing (m : ℕ) (t c : ℝ) := ∫ x in t..1, innerSlice m t c x

variable {t c A : ℝ}

theorem shifted (ht : 0 < t) (ht' : t < 1) (hc : 0 < c)
    (hA : 0 < A) (he : A^2 = 1+c^2+2*c*t) (m : ℕ) (hm : m ≠ 0) :
    missing m t c = A^(m+1) * body m ((t+c)/A) := by
  have hf : Continuous (innerSlice m t c) := by unfold innerSlice; fun_prop
  have ha : A-c ≤ 1 := by nlinarith
  have hz : (∫ x in A-c..1, innerSlice m t c x) = 0 := by
    rw [← integral_zero (a:=A-c) (b:=1) (μ:=MeasureTheory.volume) (E:=ℝ)]
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    have h : 1-x^2-2*c*(x-t) ≤ 0 := by
      nlinarith [hx.1, sq_nonneg (x+c-A)]
    change (√(1-x^2-2*c*(x-t)))^m = 0
    rw [sqrt_eq_zero_of_nonpos h, zero_pow hm]
  have hb := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (hf.intervalIntegrable t (A-c)) (hf.intervalIntegrable (A-c) 1)
  rw [hz, add_zero] at hb
  have hu := smul_integral_comp_mul_add (a:=(t+c)/A) (b:=1) (innerSlice m t c) A (-c)
  rw [mul_div_cancel₀ _ hA.ne', add_neg_cancel_right, mul_one, ← sub_eq_add_neg,
    smul_eq_mul] at hu
  rw [missing, ← hb, ← hu, body, pow_succ', mul_assoc, ← integral_const_mul (A^m)]
  congr 1
  apply integral_congr
  intro x _
  change innerSlice m t c (A*x + -c) = A^m * slice m x
  unfold innerSlice slice
  rw [← mul_pow]
  have h : 1-(A*x + -c)^2 - 2*c*(A*x + -c-t) = A^2*(1-x^2) := by
    linear_combination -he
  rw [h, sqrt_mul (sq_nonneg A), sqrt_sq hA.le]


theorem missing_tendsto (ht : 0 < t) (ht' : t < 1) (hc : 0 < c) :
    Tendsto (fun m => t * missing m t c / moment m t) atTop (𝓝 (t/(t+c))) := by
  let A := √(1+c^2+2*c*t)
  have hA : 0 < A := by unfold A; positivity
  have he : A^2 = 1+c^2+2*c*t := sq_sqrt (by positivity)
  have hu : 0 < (t+c)/A := by positivity
  have hu' : (t+c)/A < 1 := by rw [div_lt_iff₀ hA]; nlinarith
  have hh := (moment_tendsto hu hu').const_mul (t/(t+c))
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  change t/(t+c) * ((t+c)/A * body m ((t+c)/A) / moment m ((t+c)/A)) =
    t * missing m t c / moment m t
  have hx : √(1-((t+c)/A)^2) = √(1-t^2)/A := by
    rw [show 1-((t+c)/A)^2 = (1-t^2)/A^2 by field_simp; nlinarith,
      sqrt_div (by nlinarith : 0 ≤ 1-t^2), sqrt_sq hA.le]
  rw [shifted ht ht' hc hA he m hm.ne', moment, moment, hx, div_pow, pow_succ A (m+1)]
  have hr : 0 < 1-t^2 := by nlinarith
  field_simp

theorem lune_tendsto (ht : 0 < t) (ht' : t < 1) (hc : 0 < c) :
    Tendsto (fun m => t * (body m t - missing m t c) / moment m t) atTop (𝓝 (c/(t+c))) := by
  have h := (moment_tendsto ht ht').sub (missing_tendsto ht ht' hc)
  rw [show 1 - t/(t+c) = c/(t+c) by field_simp; ring] at h
  simpa only [body, mul_sub, sub_div] using h

open Lean in
run_cmd do
  for result in [``shifted, ``missing_tendsto, ``lune_tendsto] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
