import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BmsQuantilesDispersion
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Subtree
import Mathlib.Analysis.Calculus.MeanValue

/-! Lemma 1(a) and Appendix B.1: Elementary two-term BMS Lyapunov bounds
and universal lower and upper polar quantile bounds. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Quantiles
open Real Dispersion
open scoped Classical

/-- Elementary upper bound for `-(1-x) log(1-x)` on `[0, 1)`. -/
theorem neg_one_sub_log_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -(1 - x) * log (1 - x) ≤ x - x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + (1 - t) * log (1 - t)
  have hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (-t - log (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      simpa [mul_comm] using (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h3 : HasDerivAt (fun s : ℝ => log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using h2.log h1t.ne'
    have h4 : HasDerivAt (fun s : ℝ => (1 - s) * log (1 - s))
        ((-1) * log (1 - t) + (1 - t) * (-1 / (1 - t))) t := h2.fun_mul h3
    convert h1.fun_add h4 using 1
    field_simp [h1t.ne']
    ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts := interior_subset ht
      rw [(hf_diff t hts).deriv]
      have h1t : 0 < 1 - t := by linarith [hts.2]
      linarith [log_le_sub_one_of_pos h1t]
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, log_one, mul_zero, add_zero] at h0
  linarith

/-- Elementary lower bound for `-(1-x) log(1-x)` on `[0, 1/4]`. -/
theorem neg_one_sub_log_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    x - 2 / 3 * x ^ 2 ≤ -(1 - x) * log (1 - x) := by
  let f : ℝ → ℝ := fun t => -(1 - t) * log (1 - t) - (t - 2 / 3 * t ^ 2)
  have hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (log (1 - t) + 4 / 3 * t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h2' : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s : ℝ => -(1 - s)) 1 t := by
      simpa using h2'.fun_neg
    have h2 : HasDerivAt (fun s : ℝ => log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using h2'.log h1t.ne'
    have h3 : HasDerivAt (fun s : ℝ => -(1 - s) * log (1 - s))
        (1 * log (1 - t) + -(1 - t) * (-1 / (1 - t))) t := h1.fun_mul h2
    have h4 : HasDerivAt (fun s : ℝ => s - 2 / 3 * s ^ 2) (1 - 4 / 3 * t) t := by
      have h4' := (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).const_mul (2 / 3 : ℝ))
      convert h4' using 1; ring
    convert h3.fun_sub h4 using 1
    field_simp [h1t.ne']
    ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts := interior_subset ht
      rw [(hf_diff t hts).deriv]
      have h1t : 0 < 1 - t := by linarith [hts.2]
      have hinv := log_le_sub_one_of_pos (inv_pos.mpr h1t)
      rw [log_inv] at hinv
      have hfrac : t / (1 - t) ≤ 4 / 3 * t := by
        rw [div_le_iff₀ h1t]
        nlinarith [hts.1, hts.2]
      have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by
        field_simp [h1t.ne']; ring
      linarith
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, sub_zero, log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  linarith

/-- Monotonicity of `t ↦ t log(1/t)` on `(0, 1/4]`. -/
theorem mul_log_inv_le_of_le {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a) (ha : a ≤ 1 / 4) :
    p * log (1 / p) ≤ a * log (1 / a) := by
  let f : ℝ → ℝ := fun t => -t * log t
  have hf : ∀ t ∈ Set.Icc p a, HasDerivAt f (-log t - 1) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hp ht.1
    have h1 := ((hasDerivAt_id' t).fun_neg).fun_mul (hasDerivAt_log ht0.ne')
    convert h1 using 1
    simp [ht0.ne']
    ring
  have hmono : MonotoneOn f (Set.Icc p a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p a)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts := interior_subset ht
      rw [(hf t hts).deriv]
      have ht0 : 0 < t := lt_of_lt_of_le hp hts.1
      have hle : t ≤ 1 / 4 := hts.2.trans ha
      have hlog : log t ≤ -log 4 := by
        have := log_le_log ht0 hle
        rw [one_div, log_inv] at this
        exact this
      have h4 : (1 : ℝ) ≤ log 4 := by
        have : log (4 : ℝ) = 2 * log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
        linarith [log_two_gt_d9]
      linarith
  have h0 := hmono ⟨le_rfl, hpa⟩ ⟨hpa, le_rfl⟩ hpa
  simp only [f, one_div, log_inv] at h0 ⊢
  linarith

/-- Appendix B.1: `2 h_2(p) - h_2(2p(1-p)) ≤ 3p` for all `p ∈ (0, 2⁻⁶]`. -/
theorem bsc_check_taylor {p : ℝ} (hp : 0 < p) (hu : p ≤ 1 / 64) :
    2 * H p - H (2 * p * (1 - p)) ≤ 3 * p := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h1p : 0 < 1 - p := by linarith
  set q := 2 * p * (1 - p)
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 4 := by nlinarith
  have hpart1 : 2 * (p * log (1 / p)) - q * log (1 / q) ≤
      2 * p * log 2 + 2 * p ^ 2 * log (1 / p) := by
    have hlogq : log (1 / q) = -log 2 + log (1 / p) - log (1 - p) := by
      have : 1 / q = (1 / p) / (2 * (1 - p)) := by unfold q; field_simp [hp.ne', h1p.ne']
      rw [this, log_div (one_div_pos.mpr hp).ne' (by positivity), log_mul (by norm_num) h1p.ne']
      ring
    rw [hlogq]
    have hlog1p : log (1 - p) ≤ 0 := log_nonpos h1p.le (by linarith)
    have hneg : q * log (1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le hlog1p
    have hring : 2 * (p * log (1 / p)) - q * (-log 2 + log (1 / p) - log (1 - p)) =
        2 * p * (1 - p) * log 2 + 2 * p ^ 2 * log (1 / p) + q * log (1 - p) := by
      unfold q; ring
    rw [hring]
    nlinarith [mul_nonneg (sq_nonneg p) hl2.le]
  have hpart2 : 2 * (-(1 - p) * log (1 - p)) - (-(1 - q) * log (1 - q)) ≤ 11 / 3 * p ^ 2 := by
    have hup := neg_one_sub_log_le hp.le (by linarith)
    have hlo := neg_one_sub_log_ge hq0.le hq1
    have hq2 : q ^ 2 ≤ 4 * p ^ 2 := by
      unfold q; nlinarith [sq_nonneg (1 - p)]
    have hlin : 2 * (p - p ^ 2 / 2) - (q - 2 / 3 * q ^ 2) = p ^ 2 + 2 / 3 * q ^ 2 := by
      unfold q; ring
    nlinarith
  have hnat : 2 * binEntropy p - binEntropy q ≤
      2 * p * log 2 + 2 * p ^ 2 * log (1 / p) + 11 / 3 * p ^ 2 := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [negMulLog_def]
    have e1 : -(p * log p) = p * log (1 / p) := by rw [one_div, log_inv]; ring
    have e2 : -(q * log q) = q * log (1 / q) := by rw [one_div, log_inv]; ring
    linarith [hpart1, hpart2, e1, e2]
  have hplog : p * log (1 / p) ≤ (6 / 64) * log 2 := by
    have hm := mul_log_inv_le_of_le hp hu (by norm_num : (1 : ℝ) / 64 ≤ 1 / 4)
    have h64 : log (1 / (1 / 64 : ℝ)) = 6 * log 2 := by
      rw [show (1 : ℝ) / (1 / 64 : ℝ) = 2 ^ 6 by norm_num, log_pow]; norm_num
    rw [h64] at hm
    linarith
  have hrem : 2 * p ^ 2 * log (1 / p) + 11 / 3 * p ^ 2 ≤ p * log 2 := by
    have h1 : 2 * p ^ 2 * log (1 / p) = 2 * p * (p * log (1 / p)) := by ring
    rw [h1]
    have h2 : 2 * p * (p * log (1 / p)) ≤ 2 * p * ((6 / 64) * log 2) :=
      mul_le_mul_of_nonneg_left hplog (by positivity)
    have h4 : 11 / 3 * (1 / 64 : ℝ) + 12 / 64 * log 2 ≤ log 2 := by
      linarith [log_two_gt_d9]
    nlinarith
  unfold H
  rw [show 2 * (binEntropy p / log 2) - binEntropy q / log 2 =
      (2 * binEntropy p - binEntropy q) / log 2 by ring, div_le_iff₀ hl2]
  linarith

/-- Binary entropy is monotone on `[0, 1/2]`. -/
theorem binEntropy_mono_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binEntropy a ≤ binEntropy b := by
  have hd_at : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt binEntropy (log ((1 - x) / x)) x := by
    intro x hx
    have h1 : 0 < x := hx.1
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have h' : binEntropy = fun t => -(t * log t) + -((1 - t) * log (1 - t)) := by
      funext t; rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp [negMulLog_def]
    rw [h']
    have da : HasDerivAt (fun t => -(t * log t)) (-log x - 1) x := by
      convert ((hasDerivAt_id' x).fun_mul (hasDerivAt_log h1.ne')).fun_neg using 1
      simp [h1.ne']; ring
    have d1 : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have db : HasDerivAt (fun t => -((1 - t) * log (1 - t))) (log (1 - x) + 1) x := by
      convert (d1.fun_mul (d1.log h2.ne')).fun_neg using 1
      field_simp [h2.ne']; ring
    convert da.fun_add db using 1
    rw [log_div h2.ne' h1.ne']; ring
  have hcont : Continuous binEntropy := by
    have h' : binEntropy = fun t => negMulLog t + negMulLog (1 - t) := by
      funext t; exact binEntropy_eq_negMulLog_add_negMulLog_one_sub t
    rw [h']
    exact continuous_negMulLog.add (continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hmono : MonotoneOn binEntropy (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact hcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd_at x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd_at x hx).deriv]
      apply log_nonneg
      rw [one_le_div hx.1]; linarith [hx.2]
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

/-- Binary entropy lower bound `2 p ≤ H p` for `p ∈ [0, 1/2]`. -/
theorem two_mul_le_H {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : 2 * p ≤ H p := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  unfold H
  rw [le_div_iff₀ hl2]
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) negMulLog := concaveOn_negMulLog
  have h1 := hconc.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 - 2 * p by linarith) (show (0 : ℝ) ≤ 2 * p by linarith) (by ring)
  have h2 := hconc.2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 - 2 * p by linarith) (show (0 : ℝ) ≤ 2 * p by linarith) (by ring)
  simp only [smul_eq_mul, negMulLog_zero, negMulLog_one, mul_zero, zero_add] at h1 h2
  have e1 : 2 * p * (1 / 2 : ℝ) = p := by ring
  have e2 : (1 - 2 * p) * 1 + 2 * p * (1 / 2 : ℝ) = 1 - p := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hhalf : negMulLog (1 / 2) + negMulLog (1 / 2) = log 2 := by
    simp only [negMulLog_def, one_div, log_inv]; ring
  have hsum : 2 * p * ((1 / 2 : ℝ).negMulLog + (1 / 2 : ℝ).negMulLog) ≤
      p.negMulLog + (1 - p).negMulLog := by linarith
  rw [hhalf] at hsum
  exact hsum

/-- Lower Lyapunov function `ψ(c, h) = (1 - h) (h - c √h)`. -/
def psi (c h : ℝ) : ℝ := (1 - h) * (h - c * √h)

theorem psi_le_indicator {c h : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    psi c h ≤ (if c ^ 2 / 9 < h then (1 : ℝ) else 0) - h := by
  unfold psi
  split_ifs with hgt
  · have : 0 ≤ c * √h := mul_nonneg hc0 (sqrt_nonneg h)
    nlinarith
  · push Not at hgt
    have hsq : √h ≤ c / 3 := by
      have : h ≤ (c / 3) ^ 2 := by linarith
      exact (sqrt_le_sqrt this).trans_eq (sqrt_sq (by linarith))
    have hh4 : h ≤ 1 / 4 := by nlinarith
    have h1 : (2 - h) * √h ≤ c * (1 - h) := by nlinarith [sqrt_nonneg h]
    have h2 : √h * √h = h := mul_self_sqrt hh0
    nlinarith [sqrt_nonneg h]

/-- Algebraic tangent inequality for `η(h) = √h (1 - h)` on `[0, 1]`. -/
theorem eta_tangent {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    √t * (1 - t) - √h * (1 - h) ≤ (1 / (2 * √h) - 3 / 2 * √h) * (t - h) := by
  have hs : 0 < √h := sqrt_pos.mpr hh
  have hst : 0 ≤ √t := sqrt_nonneg t
  set s := √t
  set r := √h
  have hsq_t : s ^ 2 = t := sq_sqrt ht
  have hsq_h : r ^ 2 = h := sq_sqrt hh.le
  rw [← hsq_t, ← hsq_h]
  have hid : s * (1 - s ^ 2) - r * (1 - r ^ 2) -
      (1 / (2 * r) - 3 / 2 * r) * (s ^ 2 - r ^ 2) =
      -(s - r) ^ 2 * (1 / (2 * r) + s + r / 2) := by
    field_simp [hs.ne']
    ring
  have hpos : 0 ≤ (s - r) ^ 2 * (1 / (2 * r) + s + r / 2) := by positivity
  linarith

/-- Concavity of `η(h) = √h (1 - h)` on `[0, ∞)`: general weighted version. -/
theorem eta_concave_weighted {a b w₁ w₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    w₁ * (√a * (1 - a)) + w₂ * (√b * (1 - b)) ≤
      √(w₁ * a + w₂ * b) * (1 - (w₁ * a + w₂ * b)) := by
  set h := w₁ * a + w₂ * b
  have hh0 : 0 ≤ h := by positivity
  rcases hh0.eq_or_lt with heq | hpos
  · have h1 : w₁ * a = 0 := by nlinarith
    have h2 : w₂ * b = 0 := by nlinarith
    rw [← heq, sqrt_zero, zero_mul]
    rcases mul_eq_zero.mp h1 with rfl | rfl <;> rcases mul_eq_zero.mp h2 with rfl | rfl <;> simp
  · have t1 := mul_le_mul_of_nonneg_left (eta_tangent hpos ha) hw1
    have t2 := mul_le_mul_of_nonneg_left (eta_tangent hpos hb) hw2
    have hsum : w₁ * (a - h) + w₂ * (b - h) = 0 := by
      unfold h; linear_combination -h * hw
    have hrhs : w₁ * ((1 / (2 * √h) - 3 / 2 * √h) * (a - h)) +
        w₂ * ((1 / (2 * √h) - 3 / 2 * √h) * (b - h)) = 0 := by
      linear_combination (1 / (2 * √h) - 3 / 2 * √h) * hsum
    have hlhs : w₁ * (√h * (1 - h)) + w₂ * (√h * (1 - h)) = √h * (1 - h) := by
      linear_combination (√h * (1 - h)) * hw
    linarith only [t1, t2, hrhs, hlhs]

/-- Concavity of `η(h) = √h (1 - h)` on `[0, 1]`: midpoint inequality. -/
theorem eta_concave {h hm hp : ℝ} (hm0 : 0 ≤ hm) (hp0 : 0 ≤ hp) (havg : hm + hp = 2 * h) :
    (√hm * (1 - hm) + √hp * (1 - hp)) / 2 ≤ √h * (1 - h) := by
  have := eta_concave_weighted hm0 hp0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) * hm + (1 / 2 : ℝ) * hp = h := by linarith
  rw [heq] at this
  linarith

/-- Monotonicity of `Δ ↦ (η(h + Δ) + η(h - Δ)) / 2` in `Δ`: smaller `Δ` gives larger value. -/
theorem eta_pair_antitone {h Δ₁ Δ₂ : ℝ} (hΔ1 : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂)
    (hlo : 0 ≤ h - Δ₂) :
    (√(h + Δ₂) * (1 - (h + Δ₂)) + √(h - Δ₂) * (1 - (h - Δ₂))) / 2 ≤
    (√(h + Δ₁) * (1 - (h + Δ₁)) + √(h - Δ₁) * (1 - (h - Δ₁))) / 2 := by
  rcases eq_or_lt_of_le (hΔ1.trans hΔ) with h0 | hpos
  · have h1 : Δ₁ = 0 := by linarith
    have h2 : Δ₂ = 0 := by linarith
    simp [h1, h2]
  set t := (Δ₂ - Δ₁) / (2 * Δ₂)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : 0 ≤ 1 - t := by
    unfold t; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have ha : 0 ≤ h + Δ₂ := by linarith
  have hc1 := eta_concave_weighted ha hlo ht1 ht0 (by ring)
  have hc2 := eta_concave_weighted ha hlo ht0 ht1 (by ring)
  have e1 : (1 - t) * (h + Δ₂) + t * (h - Δ₂) = h + Δ₁ := by
    unfold t; field_simp [hpos.ne']; ring
  have e2 : t * (h + Δ₂) + (1 - t) * (h - Δ₂) = h - Δ₁ := by
    unfold t; field_simp [hpos.ne']; ring
  rw [e1] at hc1
  rw [e2] at hc2
  linarith

/-- Helper avoiding `whnf` unfolding of `H` inside `sqrt`. -/
theorem sqrt_mul_one_sub_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b * x) :
    √a * (1 - a) ≤ √b * √x := by
  have h0 : √a * (1 - a) ≤ √a := by nlinarith only [ha, sqrt_nonneg a]
  exact h0.trans ((sqrt_le_sqrt hab).trans_eq (sqrt_mul hb x))

/-- Lower Lyapunov drift inequality (eq. (19) of Lemma 1(a)). -/
theorem lyap_lower {c p hm hp : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ) ^ (-510 : ℤ))
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (havg : hm + hp = 2 * H p)
    (hlo : H (2 * p * (1 - p)) ≤ hm) (hhi : hm ≤ 2 * H p - (H p) ^ 2) :
    0.74 * psi c (H p) ≤ (psi c hm + psi c hp) / 2 := by
  set h := H p
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hh0 : 0 < h := by linarith [two_mul_le_H hp0.le hp1.le]
  have hh1 : h < 1 := by
    unfold h H; rw [div_lt_one hl2]; exact binEntropy_lt_log_two.mpr (by linarith)
  have h2p0 : 0 < 2 * p * (1 - p) := by nlinarith
  have h2p1 : 2 * p * (1 - p) < 1 / 2 := by nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * p by linarith)]
  have hhm_ge : h ≤ hm := by
    have hle : p ≤ 2 * p * (1 - p) := by nlinarith
    have hmono := binEntropy_mono_half hp0.le hle h2p1.le
    have : H p ≤ H (2 * p * (1 - p)) := div_le_div_of_nonneg_right hmono hl2.le
    linarith
  have hhm1 : hm ≤ 1 := by nlinarith [sq_nonneg (1 - h)]
  have hhp0 : 0 ≤ hp := by nlinarith
  set Δ := hm - h
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΔ1 : Δ ≤ h * (1 - h) := by unfold Δ; nlinarith
  have hphi : (hm * (1 - hm) + hp * (1 - hp)) / 2 - 0.74 * (h * (1 - h)) ≥ 0.01 * (h * (1 - h)) := by
    have h1 : (hm * (1 - hm) + hp * (1 - hp)) / 2 = h * (1 - h) - Δ ^ 2 := by
      have e1 : hp = h - Δ := by unfold Δ; linarith
      have e2 : hm = h + Δ := by unfold Δ; linarith
      rw [e1, e2]; ring
    rw [h1]
    have hprod : h * (1 - h) ≤ 1 / 4 := by nlinarith [sq_nonneg (h - 1 / 2)]
    nlinarith
  by_cases hbig : (26 * c) ^ 2 ≤ h
  · have heta := eta_concave (by linarith) hhp0 havg
    have hsqc : 26 * c ≤ √h := le_of_eq_of_le (sqrt_sq (by positivity)).symm (sqrt_le_sqrt hbig)
    have hdiff : 0 ≤ √h * (1 - h) * (0.01 * √h - 0.26 * c) :=
      mul_nonneg (mul_nonneg (sqrt_nonneg h) (by linarith)) (by linarith)
    have hsq : √h * √h = h := mul_self_sqrt hh0.le
    unfold psi
    nlinarith [mul_le_mul_of_nonneg_left heta hc0]
  · push Not at hbig
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hc_rpow : c ≤ (2 : ℝ) ^ (-510 : ℝ) := by
      simpa only [show (-510 : ℝ) = ((-510 : ℤ) : ℝ) by norm_num, rpow_intCast] using hc
    have hc_ub : 26 * c < (2 : ℝ) ^ (-500 : ℝ) := by
      have h26 : (26 : ℝ) < (2 : ℝ) ^ (10 : ℝ) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
      have hmul : 26 * c ≤ 26 * (2 : ℝ) ^ (-510 : ℝ) := mul_le_mul_of_nonneg_left hc_rpow (by norm_num)
      have hmul2 : 26 * (2 : ℝ) ^ (-510 : ℝ) < (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (-510 : ℝ) :=
        mul_lt_mul_of_pos_right h26 (rpow_pos_of_pos h2pos _)
      have hpow : (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (-510 : ℝ) = (2 : ℝ) ^ (-500 : ℝ) := by
        rw [← rpow_add h2pos]; norm_num
      exact (hmul.trans_lt hmul2).trans_eq hpow
    have hh_small : h < (2 : ℝ) ^ (-1000 : ℝ) := by
      have h1 : (26 * c) ^ 2 < ((2 : ℝ) ^ (-500 : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hc_ub (by positivity) (by norm_num)
      have h2 : ((2 : ℝ) ^ (-500 : ℝ)) ^ 2 = (2 : ℝ) ^ (-1000 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul h2pos.le]; norm_num
      exact (hbig.trans h1).trans_eq h2
    have hp_small : p < (2 : ℝ) ^ (-1001 : ℝ) := by
      have h2p_le := two_mul_le_H hp0.le hp1.le
      have h1 : 2 * p < (2 : ℝ) ^ (-1000 : ℝ) := h2p_le.trans_lt hh_small
      have h2 : p < (2 : ℝ) ^ (-1000 : ℝ) / 2 := (lt_div_iff₀' h2pos).mpr h1
      have h3 : (2 : ℝ) ^ (-1000 : ℝ) / 2 = (2 : ℝ) ^ (-1001 : ℝ) := by
        rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by rw [rpow_neg_one],
          ← rpow_add h2pos]; norm_num
      exact h2.trans_eq h3
    have hp_h : 1000 * p < h := by
      have hlog : 1000 * log 2 < log (1 / p) := by
        have h1 : (2 : ℝ) ^ (1001 : ℝ) < 1 / p := by
          rw [lt_div_iff₀ hp0]
          have hmul := mul_lt_mul_of_pos_left hp_small (rpow_pos_of_pos h2pos (1001 : ℝ))
          rw [← rpow_add h2pos, show (1001 : ℝ) + -1001 = 0 by norm_num, rpow_zero] at hmul
          exact hmul
        have h2 := log_lt_log (rpow_pos_of_pos h2pos _) h1
        rw [log_rpow h2pos] at h2
        linarith only [h2, hl2]
      have hge : p * log (1 / p) / log 2 ≤ h := by
        unfold h H
        apply div_le_div_of_nonneg_right _ hl2.le
        rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [negMulLog_def]
        have h1 : -(p * log p) = p * log (1 / p) := by rw [one_div, log_inv]; ring
        have h2 : 0 ≤ -((1 - p) * log (1 - p)) := by
          have := log_nonpos (show 0 ≤ 1 - p by linarith) (by linarith)
          nlinarith only [this, hp1]
        linarith only [h1, h2]
      have h3 : 1000 * p < p * log (1 / p) / log 2 := by
        rw [lt_div_iff₀ hl2]; nlinarith only [hlog, hp0]
      exact h3.trans_le hge
    have hp64 : p ≤ 1 / 64 := by
      have hle : (2 : ℝ) ^ (-1001 : ℝ) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h6 : (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 := by
        rw [show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, rpow_intCast]; norm_num
      exact hp_small.le.trans (hle.trans_eq h6)
    have hplus_ub : 2 * h - H (2 * p * (1 - p)) ≤ 3 * p := bsc_check_taylor hp0 hp64
    set hbsc := H (2 * p * (1 - p))
    have hΔ_bsc : 0 ≤ hbsc - h := by
      have hle : p ≤ 2 * p * (1 - p) := by nlinarith only [hp0, hp1]
      have hmono := binEntropy_mono_half hp0.le hle h2p1.le
      have : h ≤ hbsc := div_le_div_of_nonneg_right hmono hl2.le
      linarith only [this]
    have heta_step : (√hm * (1 - hm) + √hp * (1 - hp)) / 2 ≤
        (√hbsc * (1 - hbsc) + √(2 * h - hbsc) * (1 - (2 * h - hbsc))) / 2 := by
      have h1 : hm = h + Δ := by unfold Δ; ring
      have h2 : hp = h - Δ := by unfold Δ; linarith only [havg]
      have h3 : hbsc = h + (hbsc - h) := by ring
      have h4 : 2 * h - hbsc = h - (hbsc - h) := by ring
      have hres := eta_pair_antitone (h := h) (Δ₁ := hbsc - h) (Δ₂ := Δ)
        hΔ_bsc (by unfold Δ; linarith only [hlo]) (by linarith only [hhp0, havg, hlo])
      rwa [← h1, ← h2, ← h3, ← h4] at hres
    have hbsc_le : hbsc ≤ 2 * h := by linarith only [hlo, havg, hhp0]
    have hplus_le : 2 * h - hbsc ≤ 0.003 * h := by linarith only [hplus_ub, hp_h]
    have hη1 : √hbsc * (1 - hbsc) ≤ √2 * √h :=
      sqrt_mul_one_sub_le (by linarith only [hh0, hΔ_bsc]) (by norm_num) hbsc_le
    have hη2 : √(2 * h - hbsc) * (1 - (2 * h - hbsc)) ≤ √0.003 * √h :=
      sqrt_mul_one_sub_le (by linarith only [hlo, havg, hhp0]) (by norm_num) hplus_le
    have hroot2 : √2 < 1.415 := by
      nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
    have hroot3 : √0.003 < 0.055 := by
      nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.003), sqrt_nonneg 0.003]
    have hh_tiny : h ≤ 1 / 1024 := by
      have hle : (2 : ℝ) ^ (-1000 : ℝ) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h10 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by
        rw [show (-10 : ℝ) = ((-10 : ℤ) : ℝ) by norm_num, rpow_intCast]; norm_num
      exact hh_small.le.trans (hle.trans_eq h10)
    have hcoef : (√2 + √0.003) / 2 ≤ 0.74 * (1 - h) := by linarith only [hroot2, hroot3, hh_tiny]
    have heta_final : (√hm * (1 - hm) + √hp * (1 - hp)) / 2 ≤ 0.74 * (√h * (1 - h)) := by
      have hcomb : (√hm * (1 - hm) + √hp * (1 - hp)) / 2 ≤ ((√2 + √0.003) / 2) * √h := by
        linarith only [heta_step, hη1, hη2]
      exact hcomb.trans (by nlinarith only [hcoef, sqrt_nonneg h])
    have hdecomp : (psi c hm + psi c hp) / 2 - 0.74 * psi c h =
        ((hm * (1 - hm) + hp * (1 - hp)) / 2 - 0.74 * (h * (1 - h))) -
        c * ((√hm * (1 - hm) + √hp * (1 - hp)) / 2 - 0.74 * (√h * (1 - h))) := by
      unfold psi; ring
    have hc_term : c * ((√hm * (1 - hm) + √hp * (1 - hp)) / 2 - 0.74 * (√h * (1 - h))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0 (sub_nonpos.mpr heta_final)
    have hpos_phi : 0 ≤ 0.01 * (h * (1 - h)) := by nlinarith only [hh0, hh1]
    linarith only [hdecomp, hphi, hc_term, hpos_phi]

/-- Pinsker lower bound `2 (1/2 - p)² ≤ log 2 - binEntropy p` for `p ∈ (0, 1/2)`. -/
theorem pinsker_binEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    2 * (1 / 2 - p) ^ 2 ≤ log 2 - binEntropy p := by
  set δ := 1 / 2 - p
  have hδ0 : 0 < δ := by unfold δ; linarith
  have hδ1 : 2 * δ < 1 := by unfold δ; linarith
  have hlog_ge : ∀ t ∈ Set.Icc (0 : ℝ) (2 * δ), 2 * t ≤ log (1 + t) - log (1 - t) := by
    let k : ℝ → ℝ := fun t => log (1 + t) - log (1 - t) - 2 * t
    have hk : ∀ t ∈ Set.Icc (0 : ℝ) (2 * δ),
        HasDerivAt k (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have d1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      have d2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have ha := d1.log h1.ne'
      have hb := d2.log h2.ne'
      have hc : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      convert (ha.fun_sub hb).fun_sub hc using 1
      have h12 : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1.ne', h2.ne', h12]; ring
    have hmk : MonotoneOn k (Set.Icc 0 (2 * δ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * δ))
      · exact fun t ht => (hk t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hk t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts := interior_subset ht
        rw [(hk t hts).deriv]
        have : 0 < 1 - t ^ 2 := by nlinarith [hts.1, hts.2]
        positivity
    intro t ht
    have := hmk ⟨le_rfl, by linarith⟩ ht ht.1
    simp only [k, add_zero, sub_zero, log_one, mul_zero] at this
    linarith
  let g : ℝ → ℝ := fun t => (1 - t) * log (1 - t) + (1 + t) * log (1 + t) - t ^ 2
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) (2 * δ),
      HasDerivAt g (log (1 + t) - log (1 - t) - 2 * t) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have d1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    have d2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have ha : HasDerivAt (fun s => (1 - s) * log (1 - s)) (-log (1 - t) - 1) t := by
      convert d2.fun_mul (d2.log h2.ne') using 1; field_simp [h2.ne']; ring
    have hb : HasDerivAt (fun s => (1 + s) * log (1 + s)) (log (1 + t) + 1) t := by
      convert d1.fun_mul (d1.log h1.ne') using 1; field_simp [h1.ne']
    have hc : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert (ha.fun_add hb).fun_sub hc using 1; ring
  have hmg : MonotoneOn g (Set.Icc 0 (2 * δ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * δ))
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts := interior_subset ht
      rw [(hg t hts).deriv]
      linarith [hlog_ge t hts]
  have hg0 := hmg ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [g, sub_zero, add_zero, log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hg0
  have h1 : 1 - 2 * δ = 2 * p := by unfold δ; ring
  have h2 : 1 + 2 * δ = 2 * (1 - p) := by unfold δ; ring
  rw [h1, h2, log_mul (by norm_num) hp0.ne', log_mul (by norm_num) (by linarith)] at hg0
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  linarith

/-- Upper Lyapunov drift inequality (eq. (20) of Lemma 1(a)). -/
theorem lyap_upper {c p um up : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 1000)
    (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (havg : um + up = 2 * (1 - H p))
    (hlo : (1 - H p) ^ 2 ≤ um) (hhi : um ≤ 1 - H (2 * p * (1 - p))) :
    0.74 * psi c (1 - H p) ≤ (psi c um + psi c up) / 2 := by
  set u := 1 - H p
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hh0 : 0 < H p := by linarith [two_mul_le_H hp0.le hp1.le]
  have hh1 : H p < 1 := by
    unfold H; rw [div_lt_one hl2]; exact binEntropy_lt_log_two.mpr (by linarith)
  have hu0 : 0 < u := by unfold u; linarith
  have hu1 : u < 1 := by unfold u; linarith
  have h2p0 : 0 < 2 * p * (1 - p) := by nlinarith
  have h2p1 : 2 * p * (1 - p) < 1 / 2 := by nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * p by linarith)]
  have hum_le : um ≤ u := by
    have hle : p ≤ 2 * p * (1 - p) := by nlinarith
    have hmono := binEntropy_mono_half hp0.le hle h2p1.le
    have : H p ≤ H (2 * p * (1 - p)) := div_le_div_of_nonneg_right hmono hl2.le
    unfold u; linarith
  have hum0 : 0 ≤ um := by nlinarith
  have hup0 : 0 ≤ up := by linarith
  set Δ := u - um
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΔ1 : Δ ≤ u * (1 - u) := by unfold Δ; nlinarith
  have hphi : (um * (1 - um) + up * (1 - up)) / 2 - 0.74 * (u * (1 - u)) ≥ 0.01 * (u * (1 - u)) := by
    have h1 : (um * (1 - um) + up * (1 - up)) / 2 = u * (1 - u) - Δ ^ 2 := by
      have e1 : um = u - Δ := by unfold Δ; linarith
      have e2 : up = u + Δ := by unfold Δ; linarith
      rw [e1, e2]; ring
    rw [h1]
    have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    nlinarith
  by_cases hbig : (26 * c) ^ 2 ≤ u
  · have heta := eta_concave hum0 hup0 havg
    have hsqc : 26 * c ≤ √u := le_of_eq_of_le (sqrt_sq (by positivity)).symm (sqrt_le_sqrt hbig)
    have hdiff : 0 ≤ √u * (1 - u) * (0.01 * √u - 0.26 * c) :=
      mul_nonneg (mul_nonneg (sqrt_nonneg u) (by linarith)) (by linarith)
    have hsq : √u * √u = u := mul_self_sqrt hu0.le
    unfold psi
    nlinarith [mul_le_mul_of_nonneg_left heta hc0]
  · push Not at hbig
    have hu_small : u < 0.0007 := by nlinarith
    set δ := 1 / 2 - p
    have hlower_u : 2 * δ ^ 2 ≤ u * log 2 := by
      have hpin : 2 * δ ^ 2 ≤ log 2 - binEntropy p := pinsker_binEntropy hp0 hp1
      have : u * log 2 = log 2 - binEntropy p := by unfold u H; field_simp [hl2.ne']
      linarith
    have hδ2_ub : δ ^ 2 ≤ 0.00025 := by
      have hl2_ub : log 2 < 0.7 := by linarith [log_two_lt_d9]
      nlinarith
    set q := 2 * p * (1 - p)
    have hq_eq : q = 1 / 2 - 2 * δ ^ 2 := by unfold q δ; ring
    have hquad := Dispersion.quadratic h2p0 (by linarith)
    have hodds : odds q ≤ 8.1 * δ ^ 2 := by
      unfold odds
      have h1q : 0 < 1 - q := by linarith
      have hden : 0 < 1 - 4 * δ ^ 2 := by nlinarith
      have hfrac : (1 - q) / q - 1 = 8 * δ ^ 2 / (1 - 4 * δ ^ 2) := by
        rw [hq_eq]
        have hq' : (1 : ℝ) / 2 - 2 * δ ^ 2 = (1 - 4 * δ ^ 2) / 2 := by ring
        rw [hq']
        field_simp [hden.ne']
        ring
      have hlog := log_le_sub_one_of_pos (div_pos h1q h2p0)
      rw [hfrac] at hlog
      have hbound : 8 * δ ^ 2 / (1 - 4 * δ ^ 2) ≤ 8.1 * δ ^ 2 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hodds_nn : 0 ≤ odds q := by
      unfold odds; apply log_nonneg; rw [one_le_div h2p0]; linarith
    have h1Hq : 1 - H q ≤ 1.5 * u ^ 2 := by
      have hsq : odds q ^ 2 / 8 ≤ 8.21 * δ ^ 4 := by
        have : odds q ^ 2 ≤ (8.1 * δ ^ 2) ^ 2 := by nlinarith
        nlinarith
      have hnat : log 2 - binEntropy q ≤ 8.21 * δ ^ 4 := by linarith
      have hδ4 : δ ^ 4 ≤ (u * log 2 / 2) ^ 2 := by
        have h1 : 0 ≤ δ ^ 2 := sq_nonneg δ
        have h2 : δ ^ 2 ≤ u * log 2 / 2 := by linarith
        nlinarith
      have hdiv : 1 - H q = (log 2 - binEntropy q) / log 2 := by
        unfold H; field_simp [hl2.ne']
      rw [hdiv, div_le_iff₀ hl2]
      have hl2_ub : log 2 < 0.7 := by linarith [log_two_lt_d9]
      have hcoef : 8.21 / 4 * log 2 ≤ 1.5 := by linarith
      have hmul : 8.21 * (u * log 2 / 2) ^ 2 = (8.21 / 4 * log 2) * (u ^ 2 * log 2) := by ring
      nlinarith [sq_nonneg u]
    set ubsc := 1 - H q
    have hubsc_nn : 0 ≤ ubsc := by
      unfold ubsc H; rw [sub_nonneg, div_le_one hl2]; exact binEntropy_le_log_two
    have heta_step : (√um * (1 - um) + √up * (1 - up)) / 2 ≤
        (√(2 * u - ubsc) * (1 - (2 * u - ubsc)) + √ubsc * (1 - ubsc)) / 2 := by
      have h1 : um = u - Δ := by unfold Δ; ring
      have h2 : up = u + Δ := by unfold Δ; linarith only [havg]
      have h3 : 2 * u - ubsc = u + (u - ubsc) := by ring
      have h4 : ubsc = u - (u - ubsc) := by ring
      have hres := eta_pair_antitone (h := u) (Δ₁ := u - ubsc) (Δ₂ := Δ)
        (by nlinarith only [h1Hq, hu_small, hu0]) (by unfold Δ; linarith only [hhi])
        (by linarith only [hum0, h1])
      rw [← h2, ← h1, ← h3, ← h4, add_comm (√up * (1 - up))] at hres
      exact hres
    have hη1 : √(2 * u - ubsc) * (1 - (2 * u - ubsc)) ≤ √2 * √u :=
      sqrt_mul_one_sub_le (by nlinarith only [h1Hq, hu_small, hu0]) (by norm_num) (by linarith only [hubsc_nn])
    have hη2 : √ubsc * (1 - ubsc) ≤ (1 / 30) * √u := by
      have h1 : ubsc ≤ (1 / 900) * u := by
        have h15 : 1.5 * u ^ 2 ≤ (1 / 900) * u := by nlinarith only [hu_small, hu0]
        linarith only [h1Hq, h15]
      have h900 : √(1 / 900 : ℝ) = 1 / 30 := by
        rw [show (1 / 900 : ℝ) = (1 / 30) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      have h := sqrt_mul_one_sub_le hubsc_nn (by norm_num : (0 : ℝ) ≤ 1 / 900) h1
      rwa [h900] at h
    have hroot2 : √2 < 1.415 := by
      nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
    have heta_final : (√um * (1 - um) + √up * (1 - up)) / 2 ≤ 0.74 * (√u * (1 - u)) := by
      have hcomb : (√um * (1 - um) + √up * (1 - up)) / 2 ≤ ((√2 + 1 / 30) / 2) * √u := by
        linarith only [heta_step, hη1, hη2]
      have hcoef : (√2 + 1 / 30) / 2 ≤ 0.74 * (1 - u) := by
        linarith only [hroot2, hu_small]
      exact hcomb.trans (by nlinarith only [hcoef, sqrt_nonneg u])
    have hdecomp : (psi c um + psi c up) / 2 - 0.74 * psi c u =
        ((um * (1 - um) + up * (1 - up)) / 2 - 0.74 * (u * (1 - u))) -
        c * ((√um * (1 - um) + √up * (1 - up)) / 2 - 0.74 * (√u * (1 - u))) := by
      unfold psi; ring
    have hc_term : c * ((√um * (1 - um) + √up * (1 - up)) / 2 - 0.74 * (√u * (1 - u))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0 (sub_nonpos.mpr heta_final)
    have hpos_phi : 0 ≤ 0.01 * (u * (1 - u)) := by nlinarith only [hu0, hu1]
    linarith only [hdecomp, hphi, hc_term, hpos_phi]

/-- Lemma 1(a) quantile bounds from iterated Lyapunov bounds and `H_i ≤ Z_i ≤ √H_i`. -/
theorem quantile_bounds {N K : ℕ} {h₀ c cu : ℝ}
    (Hvals Zvals : Fin N → ℝ)
    (hN : 0 < N) (hK_eq : (K : ℝ) ≤ (1 - h₀) * (N : ℝ) ∧ (1 - h₀) * (N : ℝ) - 1 < (K : ℝ))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hcu0 : 0 ≤ cu) (hcu1 : cu ≤ 1 / 2)
    (hH_rng : ∀ i, 0 ≤ Hvals i ∧ Hvals i ≤ 1)
    (hH_avg : (∑ i, Hvals i) / (N : ℝ) = h₀)
    (hZ_hi : ∀ i, Zvals i ≤ √(Hvals i))
    (hlyap_lo : 1 / (N : ℝ) < (∑ i, psi c (Hvals i)) / (N : ℝ))
    (hlyap_hi : 1 / (N : ℝ) < (∑ i, psi cu (1 - Hvals i)) / (N : ℝ)) :
    (Finset.univ.filter fun i => Hvals i ≤ c ^ 2 / 9).card < K ∧
    K < (Finset.univ.filter fun i => Zvals i ≤ 1 - cu ^ 2 / 18).card := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · have hsum : (∑ i, psi c (Hvals i)) ≤
        ((Finset.univ.filter fun i => c ^ 2 / 9 < Hvals i).card : ℝ) - ∑ i, Hvals i := by
      have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        psi_le_indicator hc0 hc1 (hH_rng i).1 (hH_rng i).2
      rw [Finset.sum_sub_distrib, Finset.sum_boole] at this
      exact this
    have hcard_split : ((Finset.univ.filter fun i => Hvals i ≤ c ^ 2 / 9).card : ℝ) +
        ((Finset.univ.filter fun i => c ^ 2 / 9 < Hvals i).card : ℝ) = (N : ℝ) := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin N => Hvals i ≤ c ^ 2 / 9)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : 1 < ∑ i, psi c (Hvals i) := (div_lt_div_iff_of_pos_right hN_pos).mp hlyap_lo
    have h2 : ∑ i, Hvals i = h₀ * (N : ℝ) := (div_eq_iff hN_pos.ne').mp hH_avg
    have hlt : ((Finset.univ.filter fun i => Hvals i ≤ c ^ 2 / 9).card : ℝ) < (K : ℝ) := by
      linarith
    exact_mod_cast hlt
  · have hsum : (∑ i, psi cu (1 - Hvals i)) ≤
        ((Finset.univ.filter fun i => cu ^ 2 / 9 < 1 - Hvals i).card : ℝ) -
        ∑ i, (1 - Hvals i) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        psi_le_indicator hcu0 hcu1 (sub_nonneg.mpr (hH_rng i).2)
          (sub_le_self 1 (hH_rng i).1)
      rw [Finset.sum_sub_distrib, Finset.sum_boole] at this
      exact this
    have h1 : 1 < ∑ i, psi cu (1 - Hvals i) := (div_lt_div_iff_of_pos_right hN_pos).mp hlyap_hi
    have h2 : ∑ i, (1 - Hvals i) = (1 - h₀) * (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, (div_eq_iff hN_pos.ne').mp hH_avg]
      ring
    have hsub : (Finset.univ.filter fun i => cu ^ 2 / 9 < 1 - Hvals i) ⊆
        (Finset.univ.filter fun i => Zvals i ≤ 1 - cu ^ 2 / 18) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hsq : √(Hvals i) ≤ 1 - cu ^ 2 / 18 := by
        have hpos : 0 ≤ 1 - cu ^ 2 / 18 := by nlinarith
        rw [sqrt_le_iff]
        refine ⟨hpos, ?_⟩
        nlinarith [sq_nonneg (cu ^ 2 / 18)]
      exact (hZ_hi i).trans hsq
    have hcard_le : ((Finset.univ.filter fun i => cu ^ 2 / 9 < 1 - Hvals i).card : ℝ) ≤
        ((Finset.univ.filter fun i => Zvals i ≤ 1 - cu ^ 2 / 18).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hlt : (K : ℝ) < ((Finset.univ.filter fun i => Zvals i ≤ 1 - cu ^ 2 / 18).card : ℝ) := by
      linarith
    exact_mod_cast hlt

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Quantiles
