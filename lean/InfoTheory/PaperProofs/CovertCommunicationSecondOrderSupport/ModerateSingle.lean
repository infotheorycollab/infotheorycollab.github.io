import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateDouble

/-! The single-block tail estimate uses the provable independent-row CDF bound and a Gaussian window wider than the additive error. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_single (P : ProbDist Z) (f : Z → ℝ) {μ V B : ℝ}
    (hm : ∑ z, P.pmf z * f z = μ)
    (hv : ∑ z, P.pmf z * (f z-μ)^2 = V) (hV : 0 < V)
    (hb : ∀ z, |f z-μ| ≤ B) (hB : 0 < B)
    {c r A : ℝ} (hc : 0 < c) (hcr : c^2 < 2*r) (hr : r ≤ 1/4) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Fin n → ProbDist Z) (s : Finset (Fin n)),
      A*√n ≤ (s.card:ℝ) → (∀ i ∈ s, R i = P) →
      1/(n:ℝ)^r ≤ eventMass (trueWordLaw R) (moderateTail s f μ V (c*√(log n))) := by
  have hr' : 0 < 2*r := (sq_pos_of_pos hc).trans hcr
  have hlt : c/√(2*r) < 1 := (div_lt_one (by positivity)).mpr
    (Real.lt_sqrt_of_sq_lt hcr)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(2*r)) atTop atTop :=
    (tendsto_rpow_atTop hr').comp tendsto_natCast_atTop_atTop
  have hh := globalKL_window (show 0 < c/√(2*r) by positivity) hlt (1+30*B/√(A*V))
  filter_upwards [ht.eventually hh,eventually_gt_atTop 1] with n hu hn R s hs hR
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := log_pos hn'
  have hq : √((n:ℝ)^(2*r)) = (n:ℝ)^r := by
    rw [sqrt_eq_rpow,← Real.rpow_mul hp.le,show 2*r*(1/2) = r by ring]
  rw [log_rpow hp,sqrt_mul hr'.le,← mul_assoc,div_mul_cancel₀ _ (by positivity),hq] at hu
  have hs' : 0 < (s.card:ℝ) := lt_of_lt_of_le (by positivity) hs
  have he : √(A*V)*(n:ℝ)^r ≤ √(s.card*V) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn'.le hr
    refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans ?_
    rw [show (n:ℝ)^(1/4:ℝ) = √(√n) by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul hp.le]; norm_num,
      ← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_right hs hV.le]
  have hb' : 30*B/√(s.card*V)*(n:ℝ)^r ≤ 30*B/√(A*V) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 30*B by positivity)]
  let t := c*√(log n)
  let Q := trueWordLaw R
  let S := univ.filter fun y : Fin n → Z => (∑ i ∈ s, f (y i)) ≤ s.card*μ+√(s.card*V)*t
  have hh' : eventMass Q S - stdNormalCDF t ≤ 30*B/√(s.card*V) :=
    (abs_le.mp (moderate_berry R P f hm hv hV hb s (by exact_mod_cast hs') hR t)).2
  have hsum : eventMass Q S + eventMass Q (moderateTail s f μ V t) = 1 := by
    unfold S
    rw [eventMass,eventMass,moderateTail,sum_filter,sum_filter,← sum_add_distrib,← Q.sum_one]
    refine sum_congr rfl fun z _ => ?_
    split
    · next h => rw [ite_eq_right (not_lt.mpr h),add_zero]
    · next h => rw [ite_eq_left (lt_of_not_ge h),zero_add]
  change 1+30*B/√(A*V) ≤ (1-stdNormalCDF t)*(n:ℝ)^r at hu
  rw [div_le_iff₀ (by positivity)]
  change 1 ≤ eventMass Q (moderateTail s f μ V t)*(n:ℝ)^r
  have htail : 1 - stdNormalCDF t ≤ eventMass Q (moderateTail s f μ V t) + 30*B/√(s.card*V) :=
    by linarith only [hh',hsum]
  linarith only [hu,hb',mul_le_mul_of_nonneg_right htail (show 0 ≤ (n:ℝ)^r by positivity)]

end
open Lean in
run_cmd do
  for decl in [``moderate_single] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
