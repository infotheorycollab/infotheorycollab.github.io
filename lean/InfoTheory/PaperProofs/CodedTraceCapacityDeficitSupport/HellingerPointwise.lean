import InfoTheory.Known.Channels
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-! A scalar Jensen-gap estimate for the sharp binary Hellinger inequality. -/
open Real Set
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

/-- The substitution t = √z avoids a sign ambiguity at z = 1. -/
theorem log_comparison {t : ℝ} (ht : 1 ≤ t) : 2 * log t ≤ t - 1/t := by
  let f (x : ℝ) := x - 1/x - 2 * log x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f ((x-1)^2/x^2) x := by
    have h := ((hasDerivAt_id' x).sub ((hasDerivAt_const x (1 : ℝ)).div
      (hasDerivAt_id' x) hx.ne')).sub ((Real.hasDerivAt_log hx.ne').const_mul 2)
    convert h using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hd x hx).deriv]
      positivity
  have h := hm (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show t ∈ Ioi 0 by exact zero_lt_one.trans_le ht) ht
  simpa [f, sub_nonneg] using h

private theorem slope_bound {p s t : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hst : s < t) :
    2*p*t * (log (t^2) - log (p*t^2 + (1-p)*s^2)) ≤ t-s := by
  let m := p*t^2 + (1-p)*s^2
  have ht := hs.trans_lt hst
  have hq := sub_nonneg.mpr hp'
  have hm : 0 < m := by unfold m; positivity
  have hr := Real.sqrt_pos.mpr hm
  have hr2 := Real.sq_sqrt hm.le
  have hl : 1 ≤ t / √m := by
    rw [le_div_iff₀ hr, one_mul]
    exact Real.sqrt_le_iff.mpr ⟨ht.le, by
      unfold m
      nlinarith [mul_nonneg hq (sub_nonneg.mpr (pow_le_pow_left₀ hs hst.le 2))]⟩
  have hlog : log (t^2) - log m ≤ (t^2-m)/(t*√m) := by
    have H := log_comparison hl
    rw [Real.log_div ht.ne' hr.ne', Real.log_sqrt hm.le] at H
    rw [Real.log_pow, Nat.cast_ofNat]
    calc
      _ = 2 * (log t - log m / 2) := by ring
      _ ≤ _ := H
      _ = _ := by field_simp; nlinarith only [hr2]
  have hcs : 2*p*(1-p)*(t+s) ≤ √m := by
    have hc : p*(1-p)*(t+s)^2 ≤ m := by
      unfold m
      nlinarith only [sq_nonneg (p*t-(1-p)*s)]
    have h4 : 4*p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (2*p-1)]
    have h0 : 0 ≤ p*(1-p)*(t+s)^2 := by positivity
    nlinarith only [hr, hr2, hc, mul_le_of_le_one_left h0 h4]
  calc
    _ ≤ 2*p*t * ((t^2-m)/(t*√m)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (2*p*(1-p)*(t+s)/√m)*(t-s) := by
      have he : t^2-m = (1-p)*(t+s)*(t-s) := by unfold m; ring
      rw [he]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr hst.le) ((div_le_one hr).mpr hcs)

private theorem ordered_gap {p s t : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    p * (t^2 * log (t^2)) + (1-p) * (s^2 * log (s^2)) -
      (p*t^2 + (1-p)*s^2) * log (p*t^2 + (1-p)*s^2) ≤ (t-s)^2 / 2 := by
  let m (x : ℝ) := p*x^2 + (1-p)*s^2
  let f (x : ℝ) := (x-s)^2 / 2 - p * (x^2 * log (x^2)) + m x * log (m x)
  have hd (x : ℝ) (hx : s < x) :
      HasDerivAt f (x-s - 2*p*x * (log (x^2) - log (m x))) x := by
    have hx' := hs.trans_lt hx
    have hq := sub_nonneg.mpr hp'
    have hm : 0 < m x := by unfold m; positivity
    have h2 := (hasDerivAt_id' x).pow 2
    have h1 := (((hasDerivAt_id' x).sub_const s).pow 2).div_const 2
    have h3 := ((Real.hasDerivAt_mul_log (by positivity : x^2 ≠ 0)).comp x h2).const_mul p
    have h4 := (Real.hasDerivAt_mul_log hm.ne').comp x
      ((h2.const_mul p).add_const ((1-p)*s^2))
    convert (h1.sub h3).add h4 using 1
    · rfl
    norm_num
    ring
  have hmono : MonotoneOn f (Ici s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s)
    · have hc : Continuous m := by unfold m; fun_prop
      exact (show Continuous f from
        (Continuous.sub (by fun_prop) (continuous_const.mul
          (Real.continuous_mul_log.comp (continuous_id.pow 2)))).add
          (Real.continuous_mul_log.comp hc)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x hx).deriv]
      exact sub_nonneg.mpr (slope_bound hp hp' hs hx)
  have H := hmono (Set.mem_Ici.mpr (le_refl s)) (Set.mem_Ici.mpr hst) hst
  unfold f m at H
  rw [show p*s^2+(1-p)*s^2 = s^2 by ring] at H
  linarith only [H]

/-- The pointwise information contribution in nats is at most half the
squared difference of the square roots, even at zero mass. -/
theorem hellinger_pointwise {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p * (a * log a) + (1-p) * (b * log b) -
      (p*a + (1-p)*b) * log (p*a + (1-p)*b) ≤ (√a - √b)^2 / 2 := by
  rcases hp.eq_or_lt with he | hp
  · subst p; simp; positivity
  rcases hp'.eq_or_lt with he | hp'
  · subst p; simp; positivity
  rcases le_total (√b) (√a) with h | h
  · have H := ordered_gap hp hp'.le (Real.sqrt_nonneg _) h
    rwa [Real.sq_sqrt ha, Real.sq_sqrt hb] at H
  · have H := ordered_gap (sub_pos.mpr hp') (sub_le_self 1 hp.le) (Real.sqrt_nonneg _) h
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb, sub_sub_cancel, add_comm ((1-p)*b) (p*a)] at H
    linarith only [H]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``log_comparison, ``hellinger_pointwise] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
