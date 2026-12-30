import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.OneUse
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Joint concentration of the score and the energy under the Gaussian posterior

For a Gaussian input coordinate `g ~ N(0,P)` and an observation `(h,y)`, `exp (score)` is the
posterior density.  The joint characteristic function of the score and of `g ^ 2` is computed
exactly, and a Gaussian smoothing argument turns it into a bound of order `1 / m` for a box.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal BigOperators

/-- Information density of input `g` at the observation `o`. -/
noncomputable def score (P g : ℝ) (o : ℝ × ℝ) : ℝ := idens P (cfun P) g o

/-- The Gaussian law of variance `P`. -/
noncomputable def gaussP (P : ℝ) : Measure ℝ := gaussianReal 0 (Real.toNNReal P)

instance (P : ℝ) : IsProbabilityMeasure (gaussP P) := by unfold gaussP; infer_instance

/-- One-coordinate posterior transform. -/
noncomputable def postChar (P : ℝ) (o : ℝ × ℝ) (t u : ℝ) : ℂ :=
  ∫ g : ℝ, cexp ((score P g o : ℂ) + ((t * score P g o + u * g ^ 2 : ℝ) : ℂ) * I) ∂gaussP P

lemma re_sq_div (r t a b : ℝ) (ha : 0 < a) :
    (((1 + t * I) * r) ^ 2 / (4 * (a + b * I)) : ℂ).re =
      r ^ 2 * ((1 - t ^ 2) * a + 2 * t * b) / (4 * (a ^ 2 + b ^ 2)) := by
  have hn : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hz : (a + b * I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; exact ha.ne' this
  have h1 : (((1 + t * I) * r) ^ 2 / (4 * (a + b * I)) : ℂ) =
      ((r ^ 2 * ((1 - t ^ 2) * a + 2 * t * b) / (4 * (a ^ 2 + b ^ 2)) : ℝ) : ℂ) +
      ((r ^ 2 * (2 * t * a - (1 - t ^ 2) * b) / (4 * (a ^ 2 + b ^ 2)) : ℝ) : ℂ) * I := by
    have hn' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hn
    rw [div_eq_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hz)]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring,
      show (I : ℂ) ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num]
    ring
  rw [h1, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

set_option maxHeartbeats 2000000 in
/-- Fourth power of the modulus of the posterior transform. -/
theorem norm_postChar_pow {P : ℝ} (hP : 0 < P) (o : ℝ × ℝ) (t u : ℝ) :
    ‖postChar P o t u‖ ^ 4 ≤ 1 / (1 + ((t * o.1 ^ 2 / 2 - u) / (sfun P o.1 / (2 * P))) ^ 2 +
      o.1 ^ 2 * o.2 ^ 2 * (t / (2 * P) + u) ^ 2 / (sfun P o.1 / (2 * P)) ^ 3) := by
  obtain ⟨h, y⟩ := o
  simp only
  have hs := sfun_pos hP h
  set s := sfun P h with hsdef
  set a := s / (2 * P) with ha
  have ha0 : 0 < a := by positivity
  set b := t * h ^ 2 / 2 - u with hb
  set w := t / (2 * P) + u with hw
  set e := cfun P h + y ^ 2 / (2 * s) - y ^ 2 / 2 with he
  have htoNN : ((Real.toNNReal P : ℝ≥0) : ℝ) = P := Real.coe_toNNReal P hP.le
  have hne : Real.toNNReal P ≠ 0 := by
    intro h0; have := congrArg NNReal.toReal h0; rw [htoNN] at this; exact hP.ne' this
  have h1 : postChar P (h, y) t u = ((√(2 * Real.pi * P))⁻¹ : ℝ) *
      ∫ g : ℝ, cexp (-(a + b * I) * g ^ 2 + ((1 + t * I) * ((h * y : ℝ) : ℂ)) * g +
        (1 + t * I) * e) := by
    rw [postChar, gaussP, integral_gaussianReal_eq_integral_smul hne, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [gaussianPDFReal, htoNN, sub_zero, real_smul]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have h2 : -(g ^ 2) / (2 * P) + score P g (h, y) =
        -a * g ^ 2 + h * y * g + e := by
      simp only [score, idens, he, ← hsdef]
      have : a = 1 / (2 * P) + h ^ 2 / 2 := by
        rw [ha, hsdef, sfun]; field_simp
      rw [this]; field_simp; ring
    have h3 : t * score P g (h, y) + u * g ^ 2 = -b * g ^ 2 + t * (h * y) * g + t * e := by
      simp only [score, idens, he, hb, ← hsdef]
      ring
    have h2' := congrArg (Complex.ofReal) h2
    have h3' := congrArg (Complex.ofReal) h3
    push_cast at h2' h3'
    linear_combination h2' + I * h3'
  have hre : (-(a + b * I) : ℂ).re < 0 := by simp [ha0]
  rw [h1, integral_cexp_quadratic hre]
  have hz : ‖(a + b * I : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  have hr2 : ‖((Real.pi : ℂ) / -(-(a + b * I))) ^ (1 / 2 : ℂ)‖ ^ 4 = Real.pi ^ 2 / (a ^ 2 + b ^ 2) := by
    have h2 : (((Real.pi : ℂ) / -(-(a + b * I))) ^ (1 / 2 : ℂ)) ^ 2 = Real.pi / (a + b * I) := by
      have := cpow_nat_inv_pow ((Real.pi : ℂ) / -(-(a + b * I))) two_ne_zero
      rw [neg_neg] at this ⊢
      rw [one_div]; exact_mod_cast this
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← norm_pow, h2, norm_div, div_pow, hz]
    simp [abs_of_pos Real.pi_pos]
  have hexp : ‖cexp ((1 + t * I) * e - ((1 + t * I) * ((h * y : ℝ) : ℂ)) ^ 2 /
      (4 * -(a + b * I)))‖ = Real.exp (e + (h * y) ^ 2 * ((1 - t ^ 2) * a + 2 * t * b) /
        (4 * (a ^ 2 + b ^ 2))) := by
    rw [Complex.norm_exp]
    congr 1
    rw [mul_neg, div_neg, sub_neg_eq_add, add_re, re_sq_div _ _ _ _ ha0]
    simp
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hr2, hexp, Complex.norm_real, Real.norm_of_nonneg
    (by positivity), ← Real.exp_nat_mul]
  have hpre : (√(2 * Real.pi * P))⁻¹ ^ 4 = 1 / (4 * Real.pi ^ 2 * P ^ 2) := by
    rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [one_div]; congr 1; ring
  rw [hpre]
  have hab : 0 < a ^ 2 + b ^ 2 := by positivity
  -- exponent at zero frequency plus a negative correction
  have hexp2 : ((4 : ℕ) : ℝ) * (e + (h * y) ^ 2 * ((1 - t ^ 2) * a + 2 * t * b) /
      (4 * (a ^ 2 + b ^ 2))) = 2 * Real.log s - h ^ 2 * y ^ 2 * w ^ 2 / (a * (a ^ 2 + b ^ 2)) := by
    have k1 : t * a - b = w := by
      rw [ha, hb, hw, hsdef, sfun]; field_simp; ring
    have k2 : (h * y) ^ 2 * ((1 - t ^ 2) * a + 2 * t * b) / (4 * (a ^ 2 + b ^ 2)) =
        h ^ 2 * y ^ 2 / (4 * a) - h ^ 2 * y ^ 2 * (t * a - b) ^ 2 / (4 * (a * (a ^ 2 + b ^ 2))) := by
      field_simp; ring
    have k3 : e + h ^ 2 * y ^ 2 / (4 * a) = Real.log s / 2 := by
      have : cfun P h = Real.log s / 2 := rfl
      rw [he, this, ha, hsdef]
      have := hs.ne'
      unfold sfun at *
      field_simp; ring
    rw [k2, k1]
    push_cast
    have k4 : h ^ 2 * y ^ 2 * w ^ 2 / (4 * (a * (a ^ 2 + b ^ 2))) =
      h ^ 2 * y ^ 2 * w ^ 2 / (a * (a ^ 2 + b ^ 2)) / 4 := by field_simp
    rw [k4]; linarith
  rw [hexp2, Real.exp_sub, show 2 * Real.log s = Real.log s + Real.log s by ring, Real.exp_add,
    Real.exp_log hs]
  set q := h ^ 2 * y ^ 2 * w ^ 2 / (a * (a ^ 2 + b ^ 2)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hs2 : s = 2 * P * a := by rw [ha]; field_simp
  calc 1 / (4 * Real.pi ^ 2 * P ^ 2) * (Real.pi ^ 2 / (a ^ 2 + b ^ 2) * (s * s / Real.exp q))
      = a ^ 2 / (a ^ 2 + b ^ 2) / Real.exp q := by
        have := Real.pi_pos.ne'
        have := (Real.exp_pos q).ne'
        rw [hs2]; field_simp; ring
    _ ≤ a ^ 2 / (a ^ 2 + b ^ 2) / (1 + q) := by
        gcongr
        linarith [Real.add_one_le_exp q]
    _ = _ := by
        rw [hq]; field_simp

set_option maxHeartbeats 2000000 in
/-- A uniform decay bound on the good coordinates. -/
theorem norm_postChar_good {P : ℝ} (hP : 0 < P) {h1 h2 : ℝ} (hh1 : 0 < h1) :
    ∃ k > 0, ∀ o : ℝ × ℝ, h1 ≤ |o.1| → |o.1| ≤ h2 → 1 ≤ |o.2| → ∀ t u,
      ‖postChar P o t u‖ ^ 4 ≤ 1 / (1 + k * (t ^ 2 + u ^ 2)) := by
  set S := 1 + P * h2 ^ 2 with hS
  have hS0 : 0 < S := by positivity
  set k1 := min ((2 * P / S) ^ 2) (h1 ^ 2 * (2 * P / S) ^ 3) with hk1
  have hk10 : 0 < k1 := by rw [hk1]; positivity
  -- quadratic form comparison
  set k2 := 1 / (8 * P ^ 2 + 6) with hk2
  have hk20 : 0 < k2 := by positivity
  refine ⟨k1 * k2, by positivity, fun o ho1 ho2 hy t u => ?_⟩
  obtain ⟨h, y⟩ := o
  simp only at ho1 ho2 hy ⊢
  refine (norm_postChar_pow hP (h, y) t u).trans ?_
  simp only
  have hs := sfun_pos hP h
  set s := sfun P h with hsdef
  set b := t * h ^ 2 / 2 - u with hb
  set w := t / (2 * P) + u with hw
  have hsS : s ≤ S := by
    rw [hsdef, hS, sfun]
    have : h ^ 2 ≤ h2 ^ 2 := by rw [← sq_abs h]; gcongr
    gcongr
  have hs1 : 1 ≤ s := one_le_sfun hP h
  have hh : h1 ^ 2 ≤ h ^ 2 := by rw [← sq_abs h]; gcongr
  have hyy : 1 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith
  have hinv : 2 * P / S ≤ (s / (2 * P))⁻¹ := by
    rw [inv_div]; gcongr
  apply one_div_le_one_div_of_le (by positivity)
  have t1 : k1 * b ^ 2 ≤ (b / (s / (2 * P))) ^ 2 := by
    rw [div_eq_mul_inv, mul_pow, mul_comm]
    gcongr
    exact (min_le_left _ _).trans (by gcongr)
  have t2 : k1 * w ^ 2 ≤ h ^ 2 * y ^ 2 * w ^ 2 / (s / (2 * P)) ^ 3 := by
    have e1 : h ^ 2 * y ^ 2 * w ^ 2 / (s / (2 * P)) ^ 3 =
        (h ^ 2 * y ^ 2) * ((s / (2 * P))⁻¹) ^ 3 * w ^ 2 := by rw [inv_pow]; ring
    rw [e1]
    gcongr
    refine (min_le_right _ _).trans ?_
    gcongr
    nlinarith [sq_nonneg h1, sq_nonneg h]
  have t3 : k2 * (t ^ 2 + u ^ 2) ≤ b ^ 2 + w ^ 2 := by
    have e1 : b + w = t * (s / (2 * P)) := by
      rw [hb, hw, hsdef, sfun]; field_simp; ring
    have e2 : t ^ 2 ≤ 8 * P ^ 2 * (b ^ 2 + w ^ 2) := by
      have e3 : t ^ 2 ≤ (2 * P * (b + w)) ^ 2 := by
        have : 2 * P * (b + w) = t * s := by rw [e1]; field_simp
        rw [this, mul_pow]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hs1)
      nlinarith [sq_nonneg (b - w), sq_nonneg P, mul_nonneg (sq_nonneg P) (sq_nonneg (b - w))]
    have e4 : u ^ 2 ≤ 2 * w ^ 2 + 2 * (t / (2 * P)) ^ 2 := by
      have : u = w - t / (2 * P) := by rw [hw]; ring
      rw [this]; nlinarith [sq_nonneg (w + t / (2 * P))]
    have e5 : (t / (2 * P)) ^ 2 ≤ 2 * (b ^ 2 + w ^ 2) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := e2
        _ = _ := by ring
    rw [hk2, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg b, sq_nonneg w]
  have t4 := mul_le_mul_of_nonneg_left t3 hk10.le
  nlinarith

lemma norm_postChar_le_one {P : ℝ} (hP : 0 < P) (o : ℝ × ℝ) (t u : ℝ) :
    ‖postChar P o t u‖ ≤ 1 := by
  have h := norm_postChar_pow hP o t u
  have hs := sfun_pos hP o.1
  have h1 : ‖postChar P o t u‖ ^ 4 ≤ 1 := h.trans (by
    rw [div_le_one (by positivity), add_assoc]
    exact le_add_of_nonneg_right (by positivity))
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
