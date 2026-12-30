import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Appendix A: Exact Rational Scalar Estimates and Section I Example

Proves all rational/Taylor scalar estimates in Appendix A of `main.tex`,
including:
- `e < 2√2`
- For `49/81 ≤ b < 1`: `r < 0.207 x`, `2x ≤ d < 2.011 x`, `r < x/2 ≤ t_B < t_Z`,
  `(a - r) / T > 0.182`
- Reveal-process constants `A_0`, `D_0`, `c`, `J(s)` and existence of `η ∈ (0, 1/4)`
  with `T * J(1/4 + η) < a - r`
- Section I worked example at `b = 16/25, p_* = 1/5`
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset

/-! ### Elementary Exponential & Logarithm Numerical Bounds -/

lemma exp_one_lt_two_sqrt_two : Real.exp 1 < 2 * Real.sqrt 2 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (2.7182818286 : ℝ) ^ 2 < 8 := by norm_num
  have h3 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  nlinarith [Real.exp_pos 1]

lemma log_two_gt_069 : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

private lemma exp_upper_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) +
      x ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) :=
  Real.exp_bound' hx0 hx1 hn

private lemma exp_lower_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx0 n

lemma exp_half_lt_81_49 : Real.exp (1 / 2) < 81 / 49 := by
  have h := exp_upper_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 7 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_0587_lt_18 : Real.exp (587 / 1000) < 9 / 5 := by
  have h := exp_upper_of_le_one (by norm_num : (0 : ℝ) ≤ 587 / 1000) (by norm_num) 8 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_0588_gt_18 : (9 / 5 : ℝ) < Real.exp (588 / 1000) := by
  have h := exp_lower_of_nonneg (by norm_num : (0 : ℝ) ≤ 588 / 1000) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_nine_fifths_bounds : (0.587 : ℝ) < Real.log (9 / 5) ∧ Real.log (9 / 5) < 0.588 := by
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    simpa [show (0.587 : ℝ) = 587 / 1000 by norm_num] using exp_0587_lt_18
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    simpa [show (0.588 : ℝ) = 588 / 1000 by norm_num] using exp_0588_gt_18

lemma exp_neg_nine_fifths_bounds :
    (0.165 : ℝ) < Real.exp (-(9 / 5 : ℝ)) ∧ Real.exp (-(9 / 5 : ℝ)) < 0.166 := by
  have hlo : (2.459 : ℝ) < Real.exp (9 / 10) := by
    have h := exp_lower_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hhi : Real.exp (9 / 10) < 2.46 := by
    have h := exp_upper_of_le_one (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) 9 (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hsq : Real.exp (9 / 5 : ℝ) = (Real.exp (9 / 10)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h18_lo : (6.04 : ℝ) < Real.exp (9 / 5 : ℝ) := by rw [hsq]; nlinarith
  have h18_hi : Real.exp (9 / 5 : ℝ) < 6.06 := by rw [hsq]; nlinarith
  have hpos : 0 < Real.exp (9 / 5 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  · rw [inv_lt_comm₀ hpos (by norm_num)]; linarith

lemma exp_554_gt : (64 : ℝ) < 0.252 * Real.exp (554 / 100) := by
  have hlo : (1.9985 : ℝ) < Real.exp (554 / 800) := by
    have h := exp_lower_of_nonneg (by norm_num : (0 : ℝ) ≤ 554 / 800) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpow : Real.exp (554 / 100 : ℝ) = (Real.exp (554 / 800)) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h8 : (1.9985 : ℝ) ^ 8 < (Real.exp (554 / 800)) ^ 8 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  norm_num at h8
  linarith

lemma cosh_08_gt : (9 / 7 : ℝ) < Real.cosh (4 / 5) := by
  have hlo : (2.225 : ℝ) < Real.exp (4 / 5) := by
    have h := exp_lower_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hhi : Real.exp (4 / 5) < 2.226 := by
    have h := exp_upper_of_le_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num) 7 (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  rw [Real.cosh_eq, Real.exp_neg]
  have hinv : (1 / 2.226 : ℝ) < (Real.exp (4 / 5))⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos _) hhi
  linarith

/-! ### High-Noise Regime `49/81 ≤ b < 1` Estimates (eq. (9) / Appendix A) -/

lemma b_ge_49_81_iff_z_ge_7_9 {b : ℝ} (hb0 : 0 ≤ b) :
    49 / 81 ≤ b ↔ 7 / 9 ≤ zParam b := by
  unfold zParam
  rw [Real.le_sqrt (by norm_num) hb0]
  norm_num

lemma xParam_le_one_eighth {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    xParam b ≤ 1 / 8 := by
  have hz : 7 / 9 ≤ zParam b := (b_ge_49_81_iff_z_ge_7_9 (by linarith)).mp hb0
  unfold xParam
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma tau_qParam_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    tau (qParam b) = (1 - Real.sqrt (1 - (xParam b) ^ 2)) / 2 := by
  unfold tau qParam xParam
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have h1z : 1 + zParam b ≠ 0 := by linarith
  have hprod : zParam b / (1 + zParam b) * (1 - zParam b / (1 + zParam b)) =
      (1 - ((1 - zParam b) / (1 + zParam b)) ^ 2) / 4 := by
    field_simp; ring
  rw [hprod, Real.sqrt_div (by
    have hx : (1 - zParam b) / (1 + zParam b) < 1 := xParam_lt_one hb0
    have hx0 : 0 < (1 - zParam b) / (1 + zParam b) := xParam_pos hb0 hb1
    nlinarith)]
  rw [show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

lemma tau_qParam_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < tau (qParam b) := by
  rw [tau_qParam_eq hb0 hb1]
  have hx0 := xParam_pos hb0 hb1
  have hx1 := xParam_lt_one hb0
  have hsq : Real.sqrt (1 - (xParam b) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  linarith

lemma tau_qParam_lt_half {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    tau (qParam b) < 1 / 2 := by
  rw [tau_qParam_eq hb0 hb1]
  have hx0 := xParam_pos hb0 hb1
  have hx1 := xParam_lt_one hb0
  have hpos : 0 < Real.sqrt (1 - (xParam b) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

lemma tau_qParam_le {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    tau (qParam b) ≤ 0.252 * (xParam b) ^ 2 := by
  have hb_pos : 0 < b := by linarith
  rw [tau_qParam_eq hb_pos hb1]
  have hx0 : 0 < xParam b := xParam_pos hb_pos hb1
  have hx8 : xParam b ≤ 1 / 8 := xParam_le_one_eighth hb0 hb1
  have h1mx : 63 / 64 ≤ 1 - (xParam b) ^ 2 := by nlinarith
  have hrt_ge : (124 / 126 : ℝ) ≤ Real.sqrt (1 - (xParam b) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  have hden : 0 < 1 + Real.sqrt (1 - (xParam b) ^ 2) := by linarith
  have hrat : (1 - Real.sqrt (1 - (xParam b) ^ 2)) / 2 =
      (xParam b) ^ 2 / (2 * (1 + Real.sqrt (1 - (xParam b) ^ 2))) := by
    have hsq : (Real.sqrt (1 - (xParam b) ^ 2)) ^ 2 = 1 - (xParam b) ^ 2 :=
      Real.sq_sqrt (by linarith)
    field_simp
    nlinarith
  rw [hrat, div_le_iff₀ (by linarith)]
  nlinarith

lemma h_le_mul_one_sub_log {y : ℝ} (hy1 : y < 1) :
    h y ≤ y * (1 - Real.log y) := by
  rw [h_eq]
  have h1 : Real.log (1 / (1 - y)) ≤ 1 / (1 - y) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [one_div, Real.log_inv] at h1
  have h2 : -(1 - y) * Real.log (1 - y) ≤ y := by
    have hpos : 0 < 1 - y := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    have hsimp : (1 - y) * ((1 - y)⁻¹ - 1) = y := by
      field_simp; ring
    linarith
  linarith

lemma rRate_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < rRate b := by
  unfold rRate
  have ht0 := tau_qParam_pos hb0 hb1
  have ht1 := tau_qParam_lt_half hb0 hb1
  rw [h_eq]
  have h1 : Real.log (tau (qParam b)) < 0 := Real.log_neg ht0 (by linarith)
  have h2 : Real.log (1 - tau (qParam b)) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma rRate_lt_0207_x {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    rRate b < 0.207 * xParam b := by
  have hb_pos : 0 < b := by linarith
  have hx0 : 0 < xParam b := xParam_pos hb_pos hb1
  have hx8 : xParam b ≤ 1 / 8 := xParam_le_one_eighth hb0 hb1
  have ht0 : 0 < tau (qParam b) := tau_qParam_pos hb_pos hb1
  have ht_le : tau (qParam b) ≤ 0.252 * (xParam b) ^ 2 := tau_qParam_le hb0 hb1
  have hu_pos : 0 < 0.252 * (xParam b) ^ 2 := by positivity
  have hu_le : 0.252 * (xParam b) ^ 2 ≤ 0.252 / 64 := by nlinarith
  have ht1 : tau (qParam b) < 1 := by linarith
  have hstep1 : rRate b ≤ tau (qParam b) * (1 - Real.log (tau (qParam b))) :=
    h_le_mul_one_sub_log ht1
  have hmono : MonotoneOn (fun y : ℝ => y * (1 - Real.log y)) (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · intro y hy
      exact ((continuousAt_id).mul (continuousAt_const.sub (Real.continuousAt_log hy.1.ne'))).continuousWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      have hd : HasDerivAt (fun t : ℝ => t * (1 - Real.log t)) (-Real.log y) y := by
        have h1 := (hasDerivAt_id' y).fun_mul
          ((hasDerivAt_const y (1 : ℝ)).fun_sub (Real.hasDerivAt_log hy.1.ne'))
        convert h1 using 1
        field_simp [hy.1.ne']; ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      have hd : HasDerivAt (fun t : ℝ => t * (1 - Real.log t)) (-Real.log y) y := by
        have h1 := (hasDerivAt_id' y).fun_mul
          ((hasDerivAt_const y (1 : ℝ)).fun_sub (Real.hasDerivAt_log hy.1.ne'))
        convert h1 using 1
        field_simp [hy.1.ne']; ring
      rw [hd.deriv]
      have := Real.log_neg hy.1 hy.2
      linarith
  have hstep2 : tau (qParam b) * (1 - Real.log (tau (qParam b))) ≤
      (0.252 * (xParam b) ^ 2) * (1 - Real.log (0.252 * (xParam b) ^ 2)) :=
    hmono ⟨ht0, ht1.le⟩ ⟨hu_pos, by linarith⟩ ht_le
  have hmono_x : MonotoneOn (fun x : ℝ => 0.252 * x * (1 - Real.log (0.252 * x ^ 2)))
      (Set.Ioc 0 (1 / 8)) := by
    have hd_x : ∀ x : ℝ, 0 < x →
        HasDerivAt (fun t : ℝ => 0.252 * t * (1 - Real.log (0.252 * t ^ 2)))
          (0.252 * (-1 - Real.log (0.252 * x ^ 2))) x := by
      intro x hx
      have hpos : 0.252 * x ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => 0.252 * t ^ 2) (0.504 * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (0.252 : ℝ)
        convert this using 1; ring
      have hd2 : HasDerivAt (fun t : ℝ => 1 - Real.log (0.252 * t ^ 2)) (-(2 / x)) x := by
        have := (hasDerivAt_const x (1 : ℝ)).fun_sub (hd1.log hpos)
        convert this using 1
        field_simp [hx.ne']; ring
      have hd3 := ((hasDerivAt_id' x).const_mul (0.252 : ℝ)).fun_mul hd2
      convert hd3 using 1
      field_simp [hx.ne']; ring
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 8))
    · intro x hx
      exact (hd_x x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hd_x x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hd_x x hx.1).deriv]
      have hlt : 0.252 * x ^ 2 < Real.exp (-1) := by
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : (1 / 3 : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_strictAnti₀ (Real.exp_pos 1) he1
        nlinarith [hx.1, hx.2]
      have hlog : Real.log (0.252 * x ^ 2) < -1 := by
        rw [← Real.exp_lt_exp, Real.exp_log (mul_pos (by norm_num) (sq_pos_of_pos hx.1))]
        exact hlt
      linarith
  have hstep3 : 0.252 * xParam b * (1 - Real.log (0.252 * (xParam b) ^ 2)) ≤
      0.252 * (1 / 8 : ℝ) * (1 - Real.log (0.252 * (1 / 8 : ℝ) ^ 2)) :=
    hmono_x ⟨hx0, hx8⟩ ⟨by norm_num, le_refl _⟩ hx8
  have hlog_bound : -Real.log (0.252 * (1 / 8 : ℝ) ^ 2) < 5.54 := by
    have h1 : 0.252 * (1 / 8 : ℝ) ^ 2 = 0.252 / 64 := by ring
    rw [h1, Real.log_div (by norm_num) (by norm_num)]
    have h2 : Real.log (64 / 0.252) < 554 / 100 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      rw [div_lt_iff₀ (by norm_num)]
      linarith [exp_554_gt]
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    linarith
  have hnum : 0.252 * (1 / 8 : ℝ) * (1 - Real.log (0.252 * (1 / 8 : ℝ) ^ 2)) < 0.207 := by
    linarith
  have hstep2' : rRate b ≤ xParam b * (0.252 * xParam b * (1 - Real.log (0.252 * (xParam b) ^ 2))) := by
    linarith
  nlinarith

lemma log_one_add_ge_poly4 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (t ^ 4 / (1 + t)) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    have hlog := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1t
    have hp : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
        (1 - t + t ^ 2 - t ^ 3) t := by
      have h1 := hasDerivAt_id' t
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h4 := (hasDerivAt_pow 4 t).div_const (4 : ℝ)
      convert ((h1.fun_sub h2).fun_add h3).fun_sub h4 using 1; ring
    convert hlog.fun_sub hp using 1
    field_simp [h1t]; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht; exact (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hg_deriv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hg_deriv t ht.le).deriv]
      have ht0 : 0 < t := ht
      positivity
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_self, add_zero] at h0
  linarith

lemma aParam_gt_0942_x {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    0.942 * xParam b < aParam b := by
  have hb_pos : 0 < b := by linarith
  have hx0 : 0 < xParam b := xParam_pos hb_pos hb1
  have hx8 : xParam b ≤ 1 / 8 := xParam_le_one_eighth hb0 hb1
  have h1 := log_one_add_ge_poly4 hx0.le
  rw [← aParam] at h1
  have hpoly : 0.942 < 1 - xParam b / 2 + (xParam b) ^ 2 / 3 - (xParam b) ^ 3 / 4 := by
    have : 0 ≤ (xParam b) ^ 2 * (1 / 3 - xParam b / 4) := by nlinarith
    nlinarith
  nlinarith

lemma log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) := by
  have hlog_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hq : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1 h2
    have hquot : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)) h2
      convert this using 1; ring
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    convert hquot.log hq using 1
    field_simp [h1, h2, h1t2]; ring
  constructor
  · let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
    have hg_d : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      convert (hlog_deriv t ht).fun_sub ((hasDerivAt_id' t).const_mul (2 : ℝ)) using 1
      field_simp [h1]; ring
    have hmono : MonotoneOn g (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro t ht; exact (hg_d t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ico] at ht
        exact (hg_d t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ico] at ht
        rw [(hg_d t ⟨ht.1.le, ht.2⟩).deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        positivity
    have h0 := hmono ⟨le_refl _, one_pos⟩ ⟨hx0, hx1⟩ hx0
    simp only [g, add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self] at h0
    linarith
  · let g : ℝ → ℝ := fun t => 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
    have hg_d : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
      intro t ht
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have h3 : 3 * (1 - t ^ 2) ≠ 0 := by nlinarith [ht.1, ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => 2 * s ^ 3 / (3 * (1 - s ^ 2)))
          (2 * t ^ 2 * (3 - t ^ 2) / (3 * (1 - t ^ 2) ^ 2)) t := by
        have ha : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (6 * t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).const_mul (2 : ℝ) using 1; ring
        have hb : HasDerivAt (fun s : ℝ => 3 * (1 - s ^ 2)) (-6 * t) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).const_mul (3 : ℝ) using 1; ring
        convert ha.fun_div hb h3 using 1
        field_simp [h3]; ring
      convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_add hd1).fun_sub (hlog_deriv t ht) using 1
      field_simp [h1t2]; ring
    have hmono : MonotoneOn g (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro t ht; exact (hg_d t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ico] at ht
        exact (hg_d t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ico] at ht
        rw [(hg_d t ⟨ht.1.le, ht.2⟩).deriv]
        positivity
    have h0 := hmono ⟨le_refl _, one_pos⟩ ⟨hx0, hx1⟩ hx0
    simp only [g, add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (by norm_num : 3 ≠ 0),
      zero_div, sub_self] at h0
    linarith

lemma dParam_eq_log_ratio {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    dParam b = Real.log ((1 + xParam b) / (1 - xParam b)) := by
  unfold dParam xParam
  have hz0 := zParam_pos hb0
  have hz1 := zParam_lt_one hb1
  have h1z : 1 + zParam b ≠ 0 := by linarith
  have hratio : (1 + (1 - zParam b) / (1 + zParam b)) / (1 - (1 - zParam b) / (1 + zParam b)) =
      (zParam b)⁻¹ := by
    field_simp [h1z, hz0.ne']; ring
  rw [hratio, Real.log_inv]

lemma dParam_bounds {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    2 * xParam b ≤ dParam b ∧ dParam b < 2.011 * xParam b := by
  have hb_pos : 0 < b := by linarith
  have hx0 := xParam_pos hb_pos hb1
  have hx8 := xParam_le_one_eighth hb0 hb1
  have hx1 : xParam b < 1 := by linarith
  rw [dParam_eq_log_ratio hb_pos hb1]
  obtain ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds hx0.le hx1
  refine ⟨hlo, ?_⟩
  have hden : 63 / 64 ≤ 1 - (xParam b) ^ 2 := by nlinarith
  have hnum : 2 * (xParam b) ^ 2 / (3 * (1 - (xParam b) ^ 2)) < 0.011 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hfact : 2 * xParam b + 2 * (xParam b) ^ 3 / (3 * (1 - (xParam b) ^ 2)) =
      xParam b * (2 + 2 * (xParam b) ^ 2 / (3 * (1 - (xParam b) ^ 2))) := by ring
  rw [hfact] at hhi
  nlinarith

lemma tB_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    xParam b / 2 ≤ tB b ∧ tB b ≤ xParam b / (2 * (1 - xParam b)) := by
  have hx0 := xParam_pos hb0 hb1
  have hx1 := xParam_lt_one hb0
  set u := Real.sqrt (xParam b)
  have hu0 : 0 < u := Real.sqrt_pos.mpr hx0
  have hu1 : u < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hx1
  have hu_sq : u ^ 2 = xParam b := Real.sq_sqrt hx0.le
  let F : ℝ → ℝ := fun t => Real.log 2 - h ((1 - t) / 2)
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 / 2) * Real.log ((1 + t) / (1 - t))) t := by
    intro t ht
    have hv0 : 0 < (1 - t) / 2 := by linarith [ht.2]
    have hv1 : (1 - t) / 2 < 1 := by linarith [ht.1]
    have hinner : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const (2 : ℝ)
      convert this using 1; ring
    have hh : HasDerivAt (fun s : ℝ => h ((1 - s) / 2))
        (Real.log ((1 - (1 - t) / 2) / ((1 - t) / 2)) * (-1 / 2)) t :=
      (hasDerivAt_h hv0 hv1).comp t hinner
    have hF := (hasDerivAt_const t (Real.log 2)).fun_sub hh
    convert hF using 1
    have harg : (1 - (1 - t) / 2) / ((1 - t) / 2) = (1 + t) / (1 - t) := by
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [hne]; ring
    rw [harg]; ring
  have hF_cont : ContinuousOn F (Set.Ico 0 1) := by
    intro t _
    exact (continuousAt_const.sub
      (continuous_h.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div_const 2))).continuousWithinAt
  have hF0 : F 0 = 0 := by
    simp only [F, sub_zero, h_half, sub_self]
  constructor
  · have hmono : MonotoneOn (fun t => F t - t ^ 2 / 2) (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact hF_cont.sub (by fun_prop)
      · intro t ht
        rw [interior_Ico] at ht
        exact ((hF_deriv t ht).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hd : HasDerivAt (fun s => F s - s ^ 2 / 2)
            ((1 / 2) * Real.log ((1 + t) / (1 - t)) - t) t := by
          convert (hF_deriv t ht).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
        rw [hd.deriv]
        have := (log_one_add_div_one_sub_bounds ht.1.le ht.2).1
        linarith
    have h0 := hmono ⟨le_refl _, one_pos⟩ ⟨hu0.le, hu1⟩ hu0.le
    simp only [hF0, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at h0
    have hFu : F u = tB b := rfl
    linarith [hFu, hu_sq]
  · have hlog_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
      intro t ht
      have h2 := (log_one_add_div_one_sub_bounds ht.1.le ht.2).2
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hcomp : 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) ≤ 2 * t / (1 - t ^ 2) := by
        rw [le_div_iff₀ h1t2]
        have : 2 * t ^ 3 / (3 * (1 - t ^ 2)) * (1 - t ^ 2) = 2 * t ^ 3 / 3 := by
          field_simp [h1t2.ne']
        nlinarith [ht.1, ht.2]
      linarith
    have hd_rat : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (1 - s ^ 2))) (t / (1 - t ^ 2) ^ 2) t := by
      intro t ht
      have hne : 2 * (1 - t ^ 2) ≠ 0 := by nlinarith [ht.1, ht.2]
      have ha := hasDerivAt_pow 2 t
      have hb : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2)) (-4 * t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).const_mul (2 : ℝ) using 1; ring
      convert ha.fun_div hb hne using 1
      field_simp [hne]; ring
    have hmono : MonotoneOn (fun t => t ^ 2 / (2 * (1 - t ^ 2)) - F t) (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact ContinuousOn.sub (fun t ht => (hd_rat t ht).continuousAt.continuousWithinAt) hF_cont
      · intro t ht
        rw [interior_Ico] at ht
        exact ((hd_rat t ⟨ht.1.le, ht.2⟩).fun_sub (hF_deriv t ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hd := (hd_rat t ⟨ht.1.le, ht.2⟩).fun_sub (hF_deriv t ht)
        rw [hd.deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have h1t2_le : 1 - t ^ 2 ≤ 1 := by nlinarith [ht.1]
        have hstep1 : t / (1 - t ^ 2) ≤ t / (1 - t ^ 2) ^ 2 := by
          rw [div_le_div_iff₀ h1t2 (sq_pos_of_pos h1t2)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) ht.1.le
        have hstep2 := hlog_le t ht
        have hstep3 : (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)) ≤ t / (1 - t ^ 2) := by
          have : (1 / 2 : ℝ) * (2 * t / (1 - t ^ 2)) = t / (1 - t ^ 2) := by ring
          linarith
        linarith
    have h0 := hmono ⟨le_refl _, one_pos⟩ ⟨hu0.le, hu1⟩ hu0.le
    simp only [hF0, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at h0
    have hFu : F u = tB b := rfl
    rw [hFu, hu_sq] at h0
    linarith

lemma tZ_ge_x_log2 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    xParam b * Real.log 2 / (1 + xParam b) ≤ tZ b := by
  unfold tZ
  have h1z : 0 < 1 + zParam b := by linarith [zParam_pos hb0]
  have hq_le : h (qParam b) ≤ Real.log 2 := h_le_log_two _
  have h1 : Real.log 2 - (1 + zParam b) / 2 * Real.log 2 ≤
      Real.log 2 - (1 + zParam b) / 2 * h (qParam b) := by
    nlinarith
  have h2 : xParam b * Real.log 2 / (1 + xParam b) =
      Real.log 2 - (1 + zParam b) / 2 * Real.log 2 := by
    unfold xParam
    field_simp [h1z.ne']
    ring
  linarith

lemma rRate_lt_half_x_le_tB_lt_tZ {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    rRate b < xParam b / 2 ∧ xParam b / 2 ≤ tB b ∧ tB b < tZ b := by
  have hb_pos : 0 < b := by linarith
  have hx0 := xParam_pos hb_pos hb1
  have hx8 := xParam_le_one_eighth hb0 hb1
  refine ⟨?_, (tB_bounds hb_pos hb1).1, ?_⟩
  · linarith [rRate_lt_0207_x hb0 hb1]
  · have htB_hi := (tB_bounds hb_pos hb1).2
    have htZ_lo := tZ_ge_x_log2 hb_pos hb1
    have hmid : xParam b / (2 * (1 - xParam b)) < xParam b * Real.log 2 / (1 + xParam b) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have hlog2 := log_two_gt_069
      have h1 : 1 + xParam b < 2 * (1 - xParam b) * Real.log 2 := by nlinarith
      nlinarith
    linarith

lemma a_sub_r_div_T_gt_0182 {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    0.182 < (aParam b - rRate b) / TParam b := by
  have hb_pos : 0 < b := by linarith
  have hx0 := xParam_pos hb_pos hb1
  have hr := rRate_lt_0207_x hb0 hb1
  have ha := aParam_gt_0942_x hb0 hb1
  have hd := (dParam_bounds hb0 hb1).2
  have hT_pos : 0 < TParam b := by unfold TParam; linarith [dParam_pos hb_pos hb1]
  rw [lt_div_iff₀ hT_pos]
  unfold TParam
  nlinarith

/-! ### Reveal-Process Constants (`λ = 9/5`, `A_0`, `D_0`, `c`, `J(s)`) -/

def lambdaRev : ℝ := 9 / 5
def A0Rev : ℝ := 1 - Real.exp (-lambdaRev)
def D0Rev : ℝ := lambdaRev - 1 - Real.log lambdaRev
def cRev (b : ℝ) : ℝ := D0Rev * (b - Real.exp (-lambdaRev)) / (lambdaRev - TParam b)
def JRev (b s : ℝ) : ℝ := s - 2 * s * Real.sqrt (A0Rev * cRev b) + cRev b * (1 - s)

lemma A0Rev_bounds : 0.834 < A0Rev ∧ A0Rev < 0.835 := by
  unfold A0Rev lambdaRev
  obtain ⟨hlo, hhi⟩ := exp_neg_nine_fifths_bounds
  constructor <;> linarith

lemma D0Rev_bounds : 0.212 < D0Rev ∧ D0Rev < 0.213 := by
  unfold D0Rev lambdaRev
  obtain ⟨hlo, hhi⟩ := log_nine_fifths_bounds
  constructor <;> linarith

lemma TParam_lt_of_ge_49_81 {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    0 < TParam b ∧ TParam b < 0.503 := by
  have hb_pos : 0 < b := by linarith
  constructor
  · unfold TParam; linarith [dParam_pos hb_pos hb1]
  · have hd := (dParam_bounds hb0 hb1).2
    have hx8 := xParam_le_one_eighth hb0 hb1
    unfold TParam
    nlinarith

lemma TParam_49_81_gt_half : (0.50 : ℝ) < TParam (49 / 81) := by
  rw [TParam_eq_neg_log (by norm_num)]
  have h : Real.log (81 / 49) > 1 / 2 := by
    rw [gt_iff_lt, ← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact exp_half_lt_81_49
  have hinv : -Real.log (49 / 81 : ℝ) = Real.log (81 / 49) := by
    rw [← Real.log_inv]; norm_num
  linarith

private lemma exp_sub_one_div_monotoneOn :
    MonotoneOn (fun u : ℝ => (Real.exp u - 1) / u) (Set.Ioi 0) := by
  have hd : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun s : ℝ => (Real.exp s - 1) / s)
        ((Real.exp u * u - (Real.exp u - 1)) / u ^ 2) u := by
    intro u hu
    convert ((Real.hasDerivAt_exp u).sub_const 1).fun_div (hasDerivAt_id' u) hu.ne' using 1; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro u hu; exact (hd u hu).continuousAt.continuousWithinAt
  · intro u hu; rw [interior_Ioi] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ioi] at hu
    rw [(hd u hu).deriv]
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : Real.exp u * (1 - u) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hnum : 0 ≤ Real.exp u * u - (Real.exp u - 1) := by linarith
    positivity

lemma cRev_bounds {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    0.070 < cRev b ∧ cRev b < 0.099 := by
  have hb_pos : 0 < b := by linarith
  obtain ⟨hD_lo, hD_hi⟩ := D0Rev_bounds
  obtain ⟨he_lo, he_hi⟩ := exp_neg_nine_fifths_bounds
  obtain ⟨hT_pos, hT_hi⟩ := TParam_lt_of_ge_49_81 hb0 hb1
  have hT_le_49 : TParam b ≤ TParam (49 / 81) := by
    rw [TParam_eq_neg_log hb_pos, TParam_eq_neg_log (by norm_num)]
    linarith [Real.log_le_log (by norm_num) hb0]
  have hrew : ∀ c : ℝ, 0 < c → (c - Real.exp (-(9 / 5 : ℝ))) / (9 / 5 - TParam c) =
      Real.exp (-(9 / 5 : ℝ)) * ((Real.exp (9 / 5 - TParam c) - 1) / (9 / 5 - TParam c)) := by
    intro c hc
    have hbc : Real.exp (-(9 / 5 : ℝ)) * Real.exp (9 / 5 - TParam c) = c := by
      rw [← Real.exp_add, show -(9 / 5 : ℝ) + (9 / 5 - TParam c) = -TParam c by ring,
        TParam_eq_neg_log hc, neg_neg, Real.exp_log hc]
    have h1 : Real.exp (-(9 / 5 : ℝ)) * (Real.exp (9 / 5 - TParam c) - 1) =
        c - Real.exp (-(9 / 5 : ℝ)) := by linarith
    rw [← mul_div_assoc, h1]
  unfold cRev lambdaRev
  constructor
  · have hu0 : (0 : ℝ) < 9 / 5 - TParam (49 / 81) := by
      have h49 := (TParam_lt_of_ge_49_81 (le_refl _) (by norm_num)).2
      linarith
    have hstep := exp_sub_one_div_monotoneOn (Set.mem_Ioi.mpr hu0)
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 9 / 5 - TParam b)) (by linarith)
    have hge49 : (49 / 81 - Real.exp (-(9 / 5 : ℝ))) / (9 / 5 - TParam (49 / 81)) ≤
        (b - Real.exp (-(9 / 5 : ℝ))) / (9 / 5 - TParam b) := by
      rw [hrew (49 / 81) (by norm_num), hrew b hb_pos]
      exact mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    have h49_lo : (0.335 : ℝ) < (49 / 81 - Real.exp (-(9 / 5 : ℝ))) / (9 / 5 - TParam (49 / 81)) := by
      rw [lt_div_iff₀ hu0]
      have hT49 := TParam_49_81_gt_half
      nlinarith
    rw [mul_div_assoc]
    nlinarith
  · have hstep := exp_sub_one_div_monotoneOn
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 9 / 5 - TParam b))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 9 / 5)) (by linarith)
    have hle1 : (b - Real.exp (-(9 / 5 : ℝ))) / (9 / 5 - TParam b) ≤
        (1 - Real.exp (-(9 / 5 : ℝ))) / (9 / 5) := by
      rw [hrew b hb_pos]
      have h1 : Real.exp (-(9 / 5 : ℝ)) * ((Real.exp (9 / 5 : ℝ) - 1) / (9 / 5)) =
          (1 - Real.exp (-(9 / 5 : ℝ))) / (9 / 5) := by
        rw [← mul_div_assoc, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    rw [mul_div_assoc]
    nlinarith

lemma JRev_strictMono {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    StrictMono (JRev b) := by
  obtain ⟨hA_lo, hA_hi⟩ := A0Rev_bounds
  obtain ⟨hc_lo, hc_hi⟩ := cRev_bounds hb0 hb1
  have hcoeff : 0 < 1 - 2 * Real.sqrt (A0Rev * cRev b) - cRev b := by
    have hsq : (2 * Real.sqrt (A0Rev * cRev b)) ^ 2 < (1 - cRev b) ^ 2 := by
      have : (Real.sqrt (A0Rev * cRev b)) ^ 2 = A0Rev * cRev b := Real.sq_sqrt (by positivity)
      nlinarith
    have hpos1 : 0 ≤ 2 * Real.sqrt (A0Rev * cRev b) := by positivity
    have hpos2 : 0 < 1 - cRev b := by linarith
    nlinarith
  intro s₁ s₂ hlt
  unfold JRev
  nlinarith

lemma JRev_quarter_lt_0182 {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    JRev b (1 / 4) < 0.182 := by
  obtain ⟨hA_lo, hA_hi⟩ := A0Rev_bounds
  obtain ⟨hc_lo, hc_hi⟩ := cRev_bounds hb0 hb1
  unfold JRev
  have hq : 4 * (1 / 4 + 3 / 4 * cRev b - 0.182) ^ 2 < A0Rev * cRev b := by
    have hc_quad : (cRev b - 0.070) * (cRev b - 0.099) ≤ 0 := by nlinarith
    nlinarith
  have hsq : (Real.sqrt (A0Rev * cRev b)) ^ 2 = A0Rev * cRev b := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ Real.sqrt (A0Rev * cRev b) := Real.sqrt_nonneg _
  nlinarith

lemma exists_eta_reveal {b : ℝ} (hb0 : 49 / 81 ≤ b) (hb1 : b < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ TParam b * JRev b (1 / 4 + η) < aParam b - rRate b := by
  have hb_pos : 0 < b := by linarith
  have hT_pos : 0 < TParam b := by unfold TParam; linarith [dParam_pos hb_pos hb1]
  have hJ_lt : JRev b (1 / 4) < (aParam b - rRate b) / TParam b :=
    lt_trans (JRev_quarter_lt_0182 hb0 hb1) (a_sub_r_div_T_gt_0182 hb0 hb1)
  have hgap : 0 < (aParam b - rRate b) / TParam b - JRev b (1 / 4) := by linarith
  set m := 1 - 2 * Real.sqrt (A0Rev * cRev b) - cRev b
  have hm_pos : 0 < m := by
    have := JRev_strictMono hb0 hb1 (show (0 : ℝ) < 1 by norm_num)
    unfold JRev at this
    linarith
  set η := min (1 / 8 : ℝ) (((aParam b - rRate b) / TParam b - JRev b (1 / 4)) / (2 * m))
  refine ⟨η, by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  have hJ_lin : JRev b (1 / 4 + η) = JRev b (1 / 4) + m * η := by
    unfold JRev m; ring
  have hη_le : m * η ≤ ((aParam b - rRate b) / TParam b - JRev b (1 / 4)) / 2 := by
    have h1 : η ≤ ((aParam b - rRate b) / TParam b - JRev b (1 / 4)) / (2 * m) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    have hsimp : m * (((aParam b - rRate b) / TParam b - JRev b (1 / 4)) / (2 * m)) =
        ((aParam b - rRate b) / TParam b - JRev b (1 / 4)) / 2 := by
      field_simp [hm_pos.ne']
    linarith
  have hJ_bound : JRev b (1 / 4 + η) < (aParam b - rRate b) / TParam b := by linarith
  rwa [lt_div_iff₀ hT_pos, mul_comm] at hJ_bound

/-! ### Section I Worked Example at `b = 16/25`, `p_* = 1/5` -/

lemma example_16_25_constants :
    (49 / 81 : ℝ) < 16 / 25 ∧
    pStar (16 / 25) = 1 / 5 ∧
    zParam (16 / 25) = 4 / 5 ∧
    xParam (16 / 25) = 1 / 9 ∧
    qParam (16 / 25) = 4 / 9 ∧
    tB (16 / 25) = Real.log 2 - h (1 / 3) ∧
    tZ (16 / 25) = Real.log 2 - (9 / 10) * h (4 / 9) := by
  have hsqrt1625 : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt925 : Real.sqrt (1 - 16 / 25 : ℝ) = 3 / 5 := by
    rw [show (1 - 16 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt19 : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pStar; rw [hsqrt925]; norm_num
  · unfold zParam; exact hsqrt1625
  · unfold xParam zParam; rw [hsqrt1625]; norm_num
  · unfold qParam zParam; rw [hsqrt1625]; norm_num
  · unfold tB xParam zParam; rw [hsqrt1625]
    rw [show (1 - 4 / 5 : ℝ) / (1 + 4 / 5) = 1 / 9 by norm_num, hsqrt19]
    norm_num
  · unfold tZ qParam zParam; rw [hsqrt1625]; norm_num

end InfoTheory.PaperProofs.CompoundBscZReliability
