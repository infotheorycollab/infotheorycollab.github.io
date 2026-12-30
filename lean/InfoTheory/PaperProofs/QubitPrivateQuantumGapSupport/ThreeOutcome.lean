import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Curve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Entropy of three outcomes in terms of the sum of square roots. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Real

/-- `x ^ 2 log x` minus its second-order expansion at one is monotone. -/
def cubicRem (x : ℝ) : ℝ := x^2 * log x - (x - 1) - 3/2 * (x - 1)^2

lemma cubicRem_mono : MonotoneOn cubicRem (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt cubicRem (2 * x * log x - 2 * x + 2) x := by
    have h1 := ((hasDerivAt_pow 2 x).mul (hasDerivAt_log hx.ne'))
    have h2 := (hasDerivAt_id x).sub_const 1
    have h := (h1.sub h2).sub ((h2.pow 2).const_mul (3/2))
    refine h.congr_deriv ?_
    simp; field_simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hd x hx).deriv]
    have hx' : 0 < x := hx
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr hx')
    rw [log_inv] at h1
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx'.ne'
    nlinarith [mul_le_mul_of_nonneg_left h1 hx'.le]

lemma two_log_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : x - 1 / x ≤ 2 * log x := by
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y : ℝ => y - y⁻¹ - 2 * log y) ((1 - y⁻¹)^2) y := by
    have h := ((hasDerivAt_id y).sub (hasDerivAt_inv hy.ne')).sub ((hasDerivAt_log hy.ne').const_mul 2)
    refine h.congr_deriv ?_
    field_simp; ring
  have hm : MonotoneOn (fun y : ℝ => y - y⁻¹ - 2 * log y) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro x hx; rw [(hd x hx).deriv]; positivity
  have := hm (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr one_pos) h1
  simp only [inv_one, log_one] at this
  rw [one_div]; linarith

/-- Second divided difference of `x ^ 2 log x` at a double node one. -/
def divd (x : ℝ) : ℝ := (x^2 * log x - (x - 1)) / (x - 1)^2

lemma divd_mono : MonotoneOn divd (Set.Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt divd (x * (2 * log x - (x - 1 / x)) / (1 - x)^3) x := by
    have h0 := hx.1
    have hne : x - 1 ≠ 0 := by linarith [hx.2]
    have hne' : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 := ((hasDerivAt_pow 2 x).mul (hasDerivAt_log h0.ne'))
    have h2 := (hasDerivAt_id x).sub_const 1
    have h := (h1.sub h2).div (h2.pow 2) (pow_ne_zero 2 hne)
    refine h.congr_deriv ?_
    have e : (1 - x)^3 = -(x - 1)^3 := by ring
    rw [e]
    simp
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hd x hx).deriv]
    have := two_log_le hx.1 hx.2.le
    exact div_nonneg (mul_nonneg hx.1.le (by linarith)) (pow_nonneg (by linarith [hx.2]) 3)

/-- Quadratic lower bound with a double contact at one and a contact at `t`. -/
lemma quad_lower {t x : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : t ≤ x) :
    (x - 1) + divd t * (x - 1)^2 ≤ x^2 * log x := by
  have hx0 : 0 < x := ht.trans_le hx
  have hc1 : cubicRem 1 = 0 := by simp [cubicRem]
  have hk : divd t ≤ 3/2 := by
    have := cubicRem_mono (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr one_pos) ht1.le
    rw [hc1] at this
    have hp : 0 < (t - 1)^2 := by have : t - 1 ≠ 0 := by linarith
                                  positivity
    rw [divd, div_le_iff₀ hp]
    unfold cubicRem at this; linarith
  rcases lt_or_ge x 1 with h | h
  · have hm := divd_mono ⟨ht, ht1⟩ ⟨hx0, h⟩ hx
    have hp : 0 < (x - 1)^2 := by have : x - 1 ≠ 0 := by linarith
                                  positivity
    have h2 : divd x * (x - 1)^2 = x^2 * log x - (x - 1) := by
      rw [divd]; exact div_mul_cancel₀ _ hp.ne'
    have h3 := mul_le_mul_of_nonneg_right hm hp.le
    linarith
  · have := cubicRem_mono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hx0) h
    rw [hc1] at this
    unfold cubicRem at this
    have h3 := mul_le_mul_of_nonneg_right hk (sq_nonneg (x - 1))
    linarith

/-- The entropy of the distribution proportional to `(1, 1, t ^ 2)`. -/
def Bt (t : ℝ) : ℝ := (log (2 + t^2) - 2 * t^2 * log t / (2 + t^2)) / log 2

def mt (t : ℝ) : ℝ := (2 + t)^2 / (2 + t^2)

namespace Tail
variable (q : Tail)

lemma H_nat : q.H * log 2 = -2 * (q.a^2 * log q.a + q.b^2 * log q.b + q.c^2 * log q.c) := by
  have h (x : ℝ) : negPLogP (x^2) * log 2 = -2 * (x^2 * log x) := by
    rw [negPLogP_eq (sq_nonneg x), div_mul_cancel₀ _ log2_pos.ne', negMulLog, log_pow]
    push_cast; ring
  unfold H
  rw [add_mul, add_mul, h, h, h]; ring

/-- Entropy is at most the logarithm of the squared sum of square roots. -/
lemma H_le_log : q.H ≤ log q.m / log 2 := by
  rw [le_div_iff₀ log2_pos, q.H_nat]
  have hr : 0 < q.r := by
    have := q.m_ge; have h := q.r_nonneg
    rcases h.eq_or_lt with h | h
    · unfold m at this; rw [← h] at this; norm_num at this
    · exact h
  have hm : log q.m = 2 * log q.r := by unfold m; rw [log_pow]; push_cast; ring
  -- `log (r z) <= r z - 1` for each root `z`, i.e. `log z >= 1 - 1 / (r z)`, weighted by `z ^ 2`
  have key (z : ℝ) (hz : 0 ≤ z) : z^2 - z / q.r ≤ z^2 * log z + z^2 * log q.r := by
    rcases hz.eq_or_lt with h | h
    · simp [← h]
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hr h))
    rw [log_inv, log_mul hr.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
    have h3 : z^2 * (q.r * z)⁻¹ = z / q.r := by field_simp
    nlinarith
  have h1 := key _ q.ha
  have h2 := key _ q.hb
  have h3 := key _ q.hc
  have h4 : q.a / q.r + q.b / q.r + q.c / q.r = 1 := by
    rw [← add_div, ← add_div]; exact div_self hr.ne'
  have h5 : (q.a^2 + q.b^2 + q.c^2) * log q.r = log q.r := by rw [q.sum, one_mul]
  rw [hm]
  linarith [q.sum]

/-- For `m` between two and three the entropy is at most that of a distribution
proportional to `(1, 1, t ^ 2)` with the same `m`. -/
theorem H_le_Bt (h2 : 2 ≤ q.m) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ q.m = mt t ∧ q.H ≤ Bt t := by
  have h3 := q.m_le
  have hr := q.r_nonneg
  have hm : q.m = q.r^2 := rfl
  rw [hm] at h2 h3
  have hr1 : 1 < q.r := by nlinarith
  set e := sqrt (6 - 2 * q.r^2) with he
  have he0 : 0 ≤ e := sqrt_nonneg _
  have he2 : e^2 = 6 - 2 * q.r^2 := sq_sqrt (by linarith)
  have her : e ≤ q.r := by
    have : e^2 ≤ q.r^2 := by linarith
    exact (sq_le_sq₀ he0 hr).mp this
  set s := (q.r - e) / 3 with hs
  set z := (2 * q.r + e) / 6 with hz
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hz0 : 0 < z := by rw [hz]; linarith
  have hsz : s ≤ z := by rw [hs, hz]; linarith
  have hsum : 2 * z + s = q.r := by rw [hs, hz]; ring
  have hsq : 2 * z^2 + s^2 = 1 := by rw [hs, hz]; nlinarith
  have comp (x y w : ℝ) (h : x^2 + y^2 + w^2 = 1) (hh : x + y + w = q.r) : s ≤ x := by
    have h1 : 3 * (x - s) * (x - (q.r + e) / 3) ≤ 0 := by
      have : 3 * (x - s) * (x - (q.r + e) / 3) = 3 * x^2 - 2 * q.r * x + q.r^2 - 2 := by
        rw [hs]; nlinarith
      rw [this, ← hh]; nlinarith [sq_nonneg (y - w)]
    by_contra! hc
    have h4 : x < (q.r + e) / 3 := by rw [hs] at hc; linarith
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr h4)]
  have ha := comp q.a q.b q.c q.sum rfl
  have hb := comp q.b q.a q.c (by linarith [q.sum]) (by unfold r; ring)
  have hc := comp q.c q.a q.b (by linarith [q.sum]) (by unfold r; ring)
  refine ⟨s / z, div_nonneg hs0 hz0.le, (div_le_one hz0).mpr hsz, ?_, ?_⟩
  · have e1 : 2 + (s / z)^2 = 1 / z^2 := by rw [← hsq]; field_simp
    have e2 : 2 + s / z = q.r / z := by rw [← hsum]; field_simp
    rw [mt, e1, e2, hm]; field_simp
  rcases hs0.eq_or_lt with hs00 | hspos
  · -- two equal outcomes
    have hm2 : q.m = 2 := by
      rw [hm, ← hsum, ← hs00]; rw [← hs00] at hsq; nlinarith
    have := q.H_le_log
    rw [hm2] at this
    rw [← hs00]
    simpa [Bt] using this
  rcases hsz.eq_or_lt with hszeq | hszlt
  · have hm3 : q.m = 3 := by
      rw [hm, ← hsum, hszeq]; rw [hszeq] at hsq; nlinarith
    have := q.H_le_log
    rw [hm3] at this
    rw [hszeq, div_self hz0.ne']
    refine this.trans (le_of_eq ?_)
    simp [Bt]; norm_num
  set t := s / z with ht
  have ht0 : 0 < t := div_pos hspos hz0
  have ht1 : t < 1 := (div_lt_one hz0).mpr hszlt
  have hst : s = t * z := by rw [ht]; field_simp
  have low (x : ℝ) (hx : s ≤ x) : z * (x - z) + divd t * (x - z)^2 + x^2 * log z ≤ x^2 * log x := by
    have hx0 : 0 < x := hspos.trans_le hx
    have h := quad_lower ht0 ht1 (x := x / z) (div_le_div_of_nonneg_right hx hz0.le)
    rw [log_div hx0.ne' hz0.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg z)
    have e1 : z^2 * (x / z - 1 + divd t * (x / z - 1)^2) = z * (x - z) + divd t * (x - z)^2 := by
      field_simp
    have e2 : z^2 * ((x / z)^2 * (log x - log z)) = x^2 * log x - x^2 * log z := by
      field_simp
    rw [e1, e2] at h'; linarith
  have hsumlow := add_le_add (add_le_add (low _ ha) (low _ hb)) (low _ hc)
  have hdt : divd t * (t - 1)^2 = t^2 * log t - (t - 1) := by
    rw [divd]; refine div_mul_cancel₀ _ (pow_ne_zero 2 ?_); linarith
  have hS1 : q.a + q.b + q.c = 2 * z + s := hsum.symm
  have hS2 : q.a^2 + q.b^2 + q.c^2 = 2 * z^2 + s^2 := by rw [q.sum, hsq]
  have hleft : z * (q.a - z) + divd t * (q.a - z)^2 + q.a^2 * log z +
      (z * (q.b - z) + divd t * (q.b - z)^2 + q.b^2 * log z) +
      (z * (q.c - z) + divd t * (q.c - z)^2 + q.c^2 * log z) = z^2 * (t^2 * log t) + log z := by
    have e1 : (q.a^2 + q.b^2 + q.c^2) * log z = log z := by rw [q.sum, one_mul]
    have e2 : (q.a - z)^2 + (q.b - z)^2 + (q.c - z)^2 = (s - z)^2 := by
      linear_combination hS2 - 2 * z * hS1
    have e3 : (q.a - z) + (q.b - z) + (q.c - z) = s - z := by linear_combination hS1
    have e4 : (s - z)^2 = z^2 * (t - 1)^2 := by rw [hst]; ring
    have e5 : s - z = z * (t - 1) := by rw [hst]; ring
    calc _ = z * ((q.a - z) + (q.b - z) + (q.c - z)) +
          divd t * ((q.a - z)^2 + (q.b - z)^2 + (q.c - z)^2) +
          (q.a^2 + q.b^2 + q.c^2) * log z := by ring
      _ = z * (z * (t - 1)) + z^2 * (divd t * (t - 1)^2) + log z := by rw [e1, e2, e3, e4, e5]; ring
      _ = _ := by rw [hdt]; ring
  rw [hleft] at hsumlow
  have hz2 : z^2 * (2 + t^2) = 1 := by rw [← hsq, hst]; ring
  have hlogz : 2 * log z = - log (2 + t^2) := by
    have : log (z^2 * (2 + t^2)) = 0 := by rw [hz2, log_one]
    rw [log_mul (pow_ne_zero 2 hz0.ne') (by positivity), log_pow] at this
    push_cast at this; linarith
  rw [Bt, le_div_iff₀ log2_pos, q.H_nat]
  have hz3 : 2 * t^2 * log t / (2 + t^2) = 2 * (z^2 * (t^2 * log t)) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-2 * t^2 * log t) * hz2
  rw [hz3]; linarith

end Tail
end InfoTheory.PaperProofs.QubitPrivateQuantumGap
