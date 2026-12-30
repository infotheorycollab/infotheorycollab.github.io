import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DeconvolutionKernel
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBound

/-!
# Lemma 4 Saddle-Point Bounds & Theorem 2/3 Certified Gamma-Weight Inequalities

Formalizes:
1. **Lemma 4 (Appendix A):** Saddle-point phase `g(w) = (1/2) log(1 + w^2) - w arctan w`,
   exact derivative `g'(w) = -arctan w`, quadratic bound `g(w) ≤ -w^2 / 4` on `|w| ≤ 1`,
   linear tail bound `g(w) ≤ (log 2)/2 - (π/4)|w|` on `|w| ≥ 1`, certified margin
   `(log 2)/2 - (π/4 - 1/12) < -3/10`, uniform envelope `x g(w) + |w|/(12x)` for `x ≥ 1`,
   and `L¹(ℝ)` integrability of the dominating function `e^{-v^2/4} + e^{-0.3|v|}`.
2. **Theorem 2 (Appendix B.1 & B.2):** Certified uniform Gamma-weight bounds for
   `H_θ(x) = log(x/(7/8)) + ((7/8) - x)/θ` over `θ ∈ [1/4, 3/4]`:
   - `0.0125 < H_{3/4}(3/4) ≤ H_θ(θ) ≤ H_{1/4}(1/4) < 1.25`,
   - `H_θ(x) < -0.0143` for `x ≥ 15/16`,
   - `H_θ(x) < -0.25` for `0 < x ≤ 0.02`,
   - Cauchy–Hermite perturbation constant `3 e q / (1 - q)^2 < 0.05` and `1 - 2(0.05) - 0.05^2 > 0.89`.
3. **Theorem 3 (eq. (20)):** Strict positivity and explicit lower bound for the limiting integral
   `c(∞) = (1/π) ∫_{1/2}^{√3/2} √(2 · 10^{-3} H_{ξ^2}(ξ^2)) dξ`.
-/

open Real MeasureTheory Set Filter

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Lemma 4: Saddle-Point Phase `g(w) = (1/2) log(1 + w^2) - w arctan w` -/

/-- The Mellin saddle-point phase function `g(w) = (1/2) log(1 + w^2) - w arctan w`. -/
noncomputable def saddlePhase (w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + w ^ 2) - w * Real.arctan w

lemma saddlePhase_zero : saddlePhase 0 = 0 := by
  simp [saddlePhase]

lemma saddlePhase_even (w : ℝ) : saddlePhase (-w) = saddlePhase w := by
  unfold saddlePhase
  rw [neg_sq, Real.arctan_neg]; ring

lemma hasDerivAt_saddlePhase (w : ℝ) :
    HasDerivAt saddlePhase (-Real.arctan w) w := by
  unfold saddlePhase
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 + t ^ 2)) (w / (1 + w ^ 2)) w := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * w) w := by
      have := (hasDerivAt_pow 2 w).const_add (1 : ℝ)
      simpa using this
    have hb := (ha.log (by positivity)).const_mul (1 / 2 : ℝ)
    convert hb using 1; field_simp
  have h2 : HasDerivAt (fun t : ℝ => t * Real.arctan t)
      (Real.arctan w + w / (1 + w ^ 2)) w := by
    have := (hasDerivAt_id' w).mul (Real.hasDerivAt_arctan w)
    convert this using 1; ring
  have hsub := h1.sub h2
  convert hsub using 1; ring

lemma continuous_saddlePhase : Continuous saddlePhase :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_saddlePhase w).continuousAt

/-- On `[0, 1]`, `arctan w ≥ w / 2` (since `(arctan w)' = 1/(1 + w^2) ≥ 1/2`). -/
lemma arctan_ge_half_on_Icc {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : w / 2 ≤ Real.arctan w := by
  have hmono : MonotoneOn (fun t : ℝ => Real.arctan t - t / 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((Real.continuous_arctan.sub (by fun_prop)).continuousOn)
      (fun t _ => ((Real.hasDerivAt_arctan t).sub
        ((hasDerivAt_id' t).div_const 2)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have hmem : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    have hd : HasDerivAt (fun s : ℝ => Real.arctan s - s / 2) ((1 + t ^ 2)⁻¹ - 1 / 2) t := by
      have := (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id' t).div_const 2)
      convert this using 1; simp [one_div]
    rw [hd.deriv]
    have h1 : (1 : ℝ) + t ^ 2 ≤ 2 := by nlinarith [hmem.1, hmem.2]
    have h2 : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      exact h1
    linarith
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hw0, hw1⟩ hw0
  simp only [Real.arctan_zero, zero_div, sub_zero] at h0
  linarith

/-- **Lemma 4 (Quadratic Saddle Bound on `|w| ≤ 1`):**
    `saddlePhase w ≤ -w ^ 2 / 4` for all `|w| ≤ 1`. -/
theorem saddlePhase_le_neg_sq_div_four {w : ℝ} (hw : |w| ≤ 1) :
    saddlePhase w ≤ -(w ^ 2) / 4 := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → saddlePhase t ≤ -(t ^ 2) / 4 by
    have := hpos |w| (abs_nonneg w) hw
    rw [sq_abs] at this
    rcases le_or_gt 0 w with hw0 | hw0
    · rwa [abs_of_nonneg hw0] at this
    · rw [abs_of_neg hw0, saddlePhase_even] at this; exact this
  intro t ht0 ht1
  have hanti : AntitoneOn (fun s : ℝ => saddlePhase s + s ^ 2 / 4) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      ((continuous_saddlePhase.add (by fun_prop)).continuousOn)
      (fun s _ => ((hasDerivAt_saddlePhase s).add
        ((hasDerivAt_pow 2 s).div_const 4)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem : s ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
    have hd : HasDerivAt (fun u : ℝ => saddlePhase u + u ^ 2 / 4) (-Real.arctan s + s / 2) s := by
      have := (hasDerivAt_saddlePhase s).add ((hasDerivAt_pow 2 s).div_const 4)
      convert this using 1; ring
    rw [hd.deriv]
    linarith [arctan_ge_half_on_Icc hmem.1.le hmem.2.le]
  have h0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [saddlePhase_zero, sq, mul_zero, zero_div, add_zero] at h0
  linarith

/-- **Lemma 4 (Linear Tail Saddle Bound on `|w| ≥ 1`):**
    `saddlePhase w ≤ Real.log 2 / 2 - (Real.pi / 4) * |w|` for all `|w| ≥ 1`. -/
theorem saddlePhase_le_linear_tail {w : ℝ} (hw : 1 ≤ |w|) :
    saddlePhase w ≤ Real.log 2 / 2 - (Real.pi / 4) * |w| := by
  suffices hpos : ∀ t : ℝ, 1 ≤ t → saddlePhase t ≤ Real.log 2 / 2 - (Real.pi / 4) * t by
    have := hpos |w| hw
    rcases le_or_gt 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0] at this ⊢; exact this
    · rw [abs_of_neg hw0, saddlePhase_even] at this; rw [abs_of_neg hw0]; exact this
  intro t ht1
  have hanti : AntitoneOn (fun s : ℝ => saddlePhase s + (Real.pi / 4) * s) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      ((continuous_saddlePhase.add (by fun_prop)).continuousOn)
      (fun s _ => ((hasDerivAt_saddlePhase s).add
        ((hasDerivAt_id' s).const_mul (Real.pi / 4))).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hmem : (1 : ℝ) < s := by rwa [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ => saddlePhase u + (Real.pi / 4) * u)
        (-Real.arctan s + Real.pi / 4) s := by
      have := (hasDerivAt_saddlePhase s).add ((hasDerivAt_id' s).const_mul (Real.pi / 4))
      convert this using 1; ring
    rw [hd.deriv]
    have harc : Real.pi / 4 ≤ Real.arctan s := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono hmem.le
    linarith
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht1) ht1
  have hg1 : saddlePhase 1 + Real.pi / 4 * 1 = Real.log 2 / 2 := by
    unfold saddlePhase
    rw [one_pow, Real.arctan_one, show (1 : ℝ) + 1 = 2 by norm_num]
    ring
  dsimp only at h1
  rw [hg1] at h1
  linarith

/-- Certified rational upper bound `Real.log 2 < 6932 / 10000` via `Real.log_two_lt_d9`. -/
lemma log_two_lt_6932 : Real.log 2 < 6932 / 10000 := by
  linarith [Real.log_two_lt_d9]

/-- **Lemma 4 (Certified Tail Margin):**
    `Real.log 2 / 2 - (Real.pi / 4 - 1 / 12) < -3 / 10`. -/
theorem saddlePhase_tail_exponent_lt :
    Real.log 2 / 2 - (Real.pi / 4 - 1 / 12 : ℝ) < -(3 / 10 : ℝ) := by
  have hlog := log_two_lt_6932
  have hpi := Real.pi_gt_d4
  linarith

/-- **Lemma 4 (Uniform Integrable Envelope for `x ≥ 1`):**
    For all `x ≥ 1` and `w : ℝ`:
    - if `|w| ≤ 1`, then `x * saddlePhase w + |w| / (12 * x) ≤ -x * w^2 / 4 + 1 / 12`;
    - if `|w| ≥ 1`, then `x * saddlePhase w + |w| / (12 * x) ≤ -(3 / 10) * x * |w|`. -/
theorem saddlePhase_uniform_envelope {x : ℝ} (hx : 1 ≤ x) (w : ℝ) :
    x * saddlePhase w + |w| / (12 * x) ≤
      if |w| ≤ 1 then -(x * w ^ 2 / 4) + 1 / 12 else -(3 / 10 : ℝ) * x * |w| := by
  split_ifs with hw
  · have h1 := mul_le_mul_of_nonneg_left (saddlePhase_le_neg_sq_div_four hw) (by linarith : 0 ≤ x)
    have h2 : |w| / (12 * x) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg w]
    linarith
  · push_neg at hw
    have h1 := mul_le_mul_of_nonneg_left (saddlePhase_le_linear_tail hw.le) (by linarith : 0 ≤ x)
    have h2 : |w| / (12 * x) ≤ x * |w| / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [abs_nonneg w]
    have hmargin := saddlePhase_tail_exponent_lt
    have hlog_pos : 0 ≤ Real.log 2 / 2 := by linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hlog_w : x * (Real.log 2 / 2) ≤ x * (Real.log 2 / 2) * |w| := by
      have := mul_le_mul_of_nonneg_left hw.le (mul_nonneg (by linarith : 0 ≤ x) hlog_pos)
      linarith
    have hx_w : 0 < x * |w| := by positivity
    nlinarith

/-- **Lemma 4 (L¹ Dominator):**
    The dominating function `v ↦ exp(-v^2 / 4) + exp(-(3/10) |v|)` is integrable on `ℝ`. -/
theorem saddlePhase_dominator_integrable :
    Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) volume := by
  have h1 : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / 4)) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    refine h.congr (Eventually.of_forall fun v => ?_); dsimp only; congr 1; ring
  have h2 : Integrable (fun v : ℝ => Real.exp (-(3 / 10 : ℝ) * |v|)) volume := by
    have hpos : IntegrableOn (fun v : ℝ => Real.exp (-(3 / 10 : ℝ) * v)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -(3 / 10 : ℝ) < 0 by norm_num) 0
    have hneg : IntegrableOn (fun v : ℝ => Real.exp ((3 / 10 : ℝ) * v)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic (show (0 : ℝ) < 3 / 10 by norm_num) 0
    have hsplit : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi (a := (0 : ℝ))).symm
    rw [← integrableOn_univ, hsplit, integrableOn_union]
    constructor
    · refine hneg.congr_fun (fun v hv => ?_) measurableSet_Iic
      rw [abs_of_nonpos hv]; ring_nf
    · refine hpos.congr_fun (fun v hv => ?_) measurableSet_Ioi
      rw [abs_of_pos hv]
  exact h1.add h2

/-! ## 2. Theorem 2 (Appendix B.1): Certified Gamma-Weight Inequalities -/

/-- Derivative of `x ↦ gammaWeightH θ x` for `θ > 0` and `x > 0`. -/
lemma hasDerivAt_gammaWeightH {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (gammaWeightH θ) (1 / x - 1 / θ) x := by
  unfold gammaWeightH
  have h1 : HasDerivAt (fun s : ℝ => Real.log (s / (7 / 8 : ℝ))) (1 / x) x := by
    have ha : HasDerivAt (fun s : ℝ => s / (7 / 8 : ℝ)) (1 / (7 / 8 : ℝ)) x := by
      simpa using (hasDerivAt_id' x).div_const (7 / 8 : ℝ)
    have hb := ha.log (by positivity)
    convert hb using 1; field_simp
  have h2 : HasDerivAt (fun s : ℝ => ((7 / 8 : ℝ) - s) / θ) (-1 / θ) x := by
    have ha : HasDerivAt (fun s : ℝ => (7 / 8 : ℝ) - s) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (7 / 8 : ℝ)
    exact ha.div_const θ
  have hsum := h1.add h2
  convert hsum using 1; ring

/-- Elementary upper bound `log((1 + x) / (1 - x)) ≤ 2 x + (2 / (1 - x^2)) * (x^3 / 3)`
    for `0 ≤ x < 1` (proved by integrating `2 / (1 - t^2) ≤ 2 + (2 / (1 - x^2)) t^2`). -/
lemma log_one_add_div_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x + (2 / (1 - x ^ 2)) * (x ^ 3 / 3) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2, hx1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1.ne'
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h2.ne'
    convert hd1.sub hd2 using 1
    have h1' : 1 + t ≠ 0 := h1.ne'
    have h2' : 1 - t ≠ 0 := h2.ne'
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  have hcont : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (uIcc 0 x) := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    have hne : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hlog_eq : Real.log ((1 + x) / (1 - x)) = ∫ t in (0 : ℝ)..x, 2 / (1 - t ^ 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume))
    rw [hftc, Real.log_div (by linarith) (by linarith)]
    simp [Real.log_one]
  have hmono_int : ∫ t in (0 : ℝ)..x, 2 / (1 - t ^ 2) ≤
      ∫ t in (0 : ℝ)..x, (2 + (2 / (1 - x ^ 2)) * t ^ 2) := by
    refine intervalIntegral.integral_mono_on hx0
      (hcont.intervalIntegrable (μ := volume))
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 x) ?_
    intro t ht
    have hden1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx1]
    have hden2 : 0 < 1 - x ^ 2 := by nlinarith
    have hle : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdiv : t ^ 2 / (1 - t ^ 2) ≤ t ^ 2 / (1 - x ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg t) hden2 hle
    have hid : 2 / (1 - t ^ 2) = 2 + 2 * (t ^ 2 / (1 - t ^ 2)) := by
      have : 1 - t ^ 2 ≠ 0 := hden1.ne'
      field_simp; ring
    linarith [show (2 / (1 - x ^ 2)) * t ^ 2 = 2 * (t ^ 2 / (1 - x ^ 2)) by ring]
  have hrhs_val : ∫ t in (0 : ℝ)..x, (2 + (2 / (1 - x ^ 2)) * t ^ 2) =
      2 * x + (2 / (1 - x ^ 2)) * (x ^ 3 / 3) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 x),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul, sub_zero, zero_pow (Nat.succ_ne_zero _)]
    ring
  linarith

/-- **Theorem 2 (Appendix B.1):** `0.0125 < H_{3/4}(3/4) ≤ H_θ(θ)` for all `θ ∈ [1/4, 3/4]`. -/
theorem gammaWeightH_diag_gt_00125 {θ : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) :
    (125 / 10000 : ℝ) < gammaWeightH θ θ := by
  have hmono := gammaWeightH_diag_antitone (by positivity : (0 : ℝ) < θ) hθ2 (by norm_num)
  have hlog_ub : Real.log (7 / 6 : ℝ) < 15416 / 100000 := by
    have h := log_one_add_div_one_sub_le (x := (1 / 13 : ℝ)) (by norm_num) (by norm_num)
    rw [show ((1 + (1 / 13 : ℝ)) / (1 - (1 / 13 : ℝ))) = 7 / 6 by norm_num] at h
    linarith [show 2 * (1 / 13 : ℝ) + (2 / (1 - (1 / 13 : ℝ) ^ 2)) * ((1 / 13 : ℝ) ^ 3 / 3) <
      15416 / 100000 by norm_num]
  have h34 : gammaWeightH (3 / 4) (3 / 4) = -Real.log (7 / 6 : ℝ) + 1 / 6 := by
    unfold gammaWeightH
    rw [show ((3 / 4 : ℝ) / (7 / 8 : ℝ)) = (7 / 6 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num
  linarith

/-- **Theorem 2 (Appendix B.1):** `H_θ(θ) ≤ H_{1/4}(1/4) < 5/4 = 1.25` for all `θ ∈ [1/4, 3/4]`. -/
theorem gammaWeightH_diag_lt_125 {θ : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) :
    gammaWeightH θ θ < 5 / 4 := by
  have hmono := gammaWeightH_diag_antitone (by norm_num : (0 : ℝ) < 1 / 4) hθ1 (by linarith)
  have hlog_lb : (5 / 4 : ℝ) < Real.log (7 / 2 : ℝ) := by
    have h := log_ge_two_mul_partial_sum (show (1 : ℝ) < 7 / 2 by norm_num) 5
    dsimp only at h
    have hval : (5 / 4 : ℝ) <
        2 * ∑ k ∈ Finset.range 5, (((7 / 2 : ℝ) - 1) / ((7 / 2 : ℝ) + 1)) ^ (2 * k + 1) /
          (2 * (k : ℝ) + 1) := by
      norm_num [Finset.sum_range_succ]
    linarith
  have h14 : gammaWeightH (1 / 4) (1 / 4) = -Real.log (7 / 2 : ℝ) + 5 / 2 := by
    unfold gammaWeightH
    rw [show ((1 / 4 : ℝ) / (7 / 8 : ℝ)) = (7 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num
  linarith

/-- **Theorem 2 (Appendix B.1):** `H_θ(x) < -0.0143` for all `θ ∈ [1/4, 3/4]` and `x ≥ 15/16`. -/
theorem gammaWeightH_high_lt {θ x : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hx : (15 / 16 : ℝ) ≤ x) :
    gammaWeightH θ x < -(143 / 10000 : ℝ) := by
  have hθ_step : gammaWeightH θ x ≤ gammaWeightH (3 / 4) x := by
    unfold gammaWeightH
    have hneg : (7 / 8 : ℝ) - x ≤ 0 := by linarith
    have hinv : (4 / 3 : ℝ) ≤ θ⁻¹ := by
      rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by linarith) hθ2
    have hdiv : ((7 / 8 : ℝ) - x) / θ ≤ ((7 / 8 : ℝ) - x) / (3 / 4) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have := mul_le_mul_of_nonpos_left hinv hneg
      linarith [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num]
    linarith
  have hx_step : gammaWeightH (3 / 4) x ≤ gammaWeightH (3 / 4) (15 / 16) := by
    have hanti : AntitoneOn (gammaWeightH (3 / 4)) (Ici (3 / 4)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (3 / 4))
        (fun s hs => (hasDerivAt_gammaWeightH (by norm_num) (by linarith [mem_Ici.mp hs])).continuousAt.continuousWithinAt)
        (fun s hs => (hasDerivAt_gammaWeightH (by norm_num)
          (by linarith [mem_Ioi.mp (by rwa [interior_Ici] at hs : s ∈ Ioi (3 / 4))])).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hmem : (3 / 4 : ℝ) < s := by rwa [interior_Ici] at hs
      rw [(hasDerivAt_gammaWeightH (by norm_num) (by linarith)).deriv]
      have : 1 / s ≤ 1 / (3 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hmem.le
      linarith
    exact hanti (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) hx
  have hlog_ub : Real.log (15 / 14 : ℝ) < 69 / 1000 := by
    have h := log_one_add_div_one_sub_le (x := (1 / 29 : ℝ)) (by norm_num) (by norm_num)
    rw [show ((1 + (1 / 29 : ℝ)) / (1 - (1 / 29 : ℝ))) = 15 / 14 by norm_num] at h
    linarith [show 2 * (1 / 29 : ℝ) + (2 / (1 - (1 / 29 : ℝ) ^ 2)) * ((1 / 29 : ℝ) ^ 3 / 3) <
      69 / 1000 by norm_num]
  have hval : gammaWeightH (3 / 4) (15 / 16) = Real.log (15 / 14 : ℝ) - 1 / 12 := by
    unfold gammaWeightH; norm_num; ring
  linarith

/-- **Theorem 2 (Appendix B.1):** `H_θ(x) < -1/4 = -0.25` for all `θ ∈ [1/4, 3/4]` and `0 < x ≤ 0.02`. -/
theorem gammaWeightH_low_lt {θ x : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hx0 : 0 < x) (hx : x ≤ 2 / 100) :
    gammaWeightH θ x < -(1 / 4 : ℝ) := by
  have hθ_step : gammaWeightH θ x ≤ gammaWeightH (1 / 4) x := by
    unfold gammaWeightH
    have hpos : 0 ≤ (7 / 8 : ℝ) - x := by linarith
    have hinv : θ⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hθ1
    have hdiv : ((7 / 8 : ℝ) - x) / θ ≤ ((7 / 8 : ℝ) - x) / (1 / 4) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hpos
    linarith
  have hx_step : gammaWeightH (1 / 4) x ≤ gammaWeightH (1 / 4) (2 / 100) := by
    have hmono : MonotoneOn (gammaWeightH (1 / 4)) (Ioc 0 (1 / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 4))
        (fun s hs => (hasDerivAt_gammaWeightH (by norm_num) hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hasDerivAt_gammaWeightH (by norm_num)
          (by rwa [interior_Ioc] at hs : s ∈ Ioo (0 : ℝ) (1 / 4)).1).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hmem : s ∈ Ioo (0 : ℝ) (1 / 4) := by rwa [interior_Ioc] at hs
      rw [(hasDerivAt_gammaWeightH (by norm_num) hmem.1).deriv]
      have : 1 / (1 / 4 : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hmem.1 hmem.2.le
      linarith
    exact hmono ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx
  have hlog_lb : (367 / 100 : ℝ) < Real.log (175 / 4 : ℝ) := by
    have hsplit : Real.log (175 / 4 : ℝ) = 5 * Real.log 2 + Real.log (175 / 128 : ℝ) := by
      have : (175 / 4 : ℝ) = (2 : ℝ) ^ 5 * (175 / 128 : ℝ) := by norm_num
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    have h1 : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : (31 / 100 : ℝ) < Real.log (175 / 128 : ℝ) := by
      have h := log_ge_two_mul_partial_sum (show (1 : ℝ) < 175 / 128 by norm_num) 1
      dsimp only at h
      have hval : (31 / 100 : ℝ) <
          2 * ∑ k ∈ Finset.range 1, (((175 / 128 : ℝ) - 1) / ((175 / 128 : ℝ) + 1)) ^ (2 * k + 1) /
            (2 * (k : ℝ) + 1) := by
        norm_num [Finset.sum_range_succ]
      linarith
    linarith
  have hval : gammaWeightH (1 / 4) (2 / 100) = -Real.log (175 / 4 : ℝ) + 342 / 100 := by
    unfold gammaWeightH
    rw [show ((2 / 100 : ℝ) / (7 / 8 : ℝ)) = (175 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num
  linarith

/-- **Theorem 2 (Appendix B.2, Cauchy–Hermite Perturbation Margin):**
    For `q = 5 / 1000`, `3 * e * q / (1 - q)^2 < 5 / 100` and `1 - 2 * (5/100) - (5/100)^2 > 89 / 100`. -/
theorem cauchy_hermite_margin_certified :
    3 * Real.exp 1 * (5 / 1000 : ℝ) / (1 - 5 / 1000 : ℝ) ^ 2 < 5 / 100 ∧
    (89 / 100 : ℝ) < 1 - 2 * (5 / 100 : ℝ) - (5 / 100 : ℝ) ^ 2 := by
  constructor
  · have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  · norm_num

/-! ## 3. Theorem 3: Positivity & Certified Lower Bound on `c(∞)` -/

/-- The limiting integrand of Theorem 3 (eq. (20)):
    `ξ ↦ √(2 · 10^{-3} · H_{ξ^2}(ξ^2))` for `ξ ∈ [1/2, √3/2]`. -/
noncomputable def theorem3Integrand (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ ^ 2) (ξ ^ 2))

/-- The limiting constant `c(∞) = (1 / π) ∫_{1/2}^{√3/2} √(2 · 10^{-3} H_{ξ^2}(ξ^2)) dξ`
    of Theorem 3 (eq. (20)). -/
noncomputable def theorem3ConstInf : ℝ :=
  (1 / Real.pi) * ∫ ξ in (1 / 2 : ℝ)..(Real.sqrt 3 / 2), theorem3Integrand ξ

/-- **Theorem 3 (Strict Positivity & Elementary Lower Bound on `c(∞)`):**
    `0.00057 < theorem3ConstInf` (and hence `theorem3ConstInf > 0`). -/
theorem theorem3ConstInf_pos : (57 / 100000 : ℝ) < theorem3ConstInf := by
  have hba : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hcont : ContinuousOn theorem3Integrand (uIcc (1 / 2) (Real.sqrt 3 / 2)) := by
    rw [uIcc_of_le hba]
    intro ξ hξ
    have hξ0 : 0 < ξ ^ 2 := by nlinarith [hξ.1]
    have hξdiv : ξ ^ 2 / (7 / 8 : ℝ) ≠ 0 := ne_of_gt (div_pos hξ0 (by norm_num))
    unfold theorem3Integrand gammaWeightH
    refine (ContinuousAt.sqrt ?_).continuousWithinAt
    refine continuousAt_const.mul ?_
    have h1 : ContinuousAt (fun t : ℝ => Real.log (t ^ 2 / (7 / 8 : ℝ))) ξ :=
      ((continuousAt_id.pow 2).div_const _).log hξdiv
    have h2 : ContinuousAt (fun t : ℝ => ((7 / 8 : ℝ) - t ^ 2) / t ^ 2) ξ :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).div (continuousAt_id.pow 2) hξ0.ne'
    exact h1.add h2
  have hpt : ∀ ξ ∈ Icc (1 / 2 : ℝ) (Real.sqrt 3 / 2), (5 / 1000 : ℝ) ≤ theorem3Integrand ξ := by
    intro ξ hξ
    have h1 : (1 / 4 : ℝ) ≤ ξ ^ 2 := by nlinarith [hξ.1]
    have h2 : ξ ^ 2 ≤ 3 / 4 := by
      have : ξ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by nlinarith [hξ.1, hξ.2]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this
      linarith
    have hH := gammaWeightH_diag_gt_00125 h1 h2
    unfold theorem3Integrand
    rw [show (5 / 1000 : ℝ) = Real.sqrt (25 / 1000000) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 1000)]; norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hint : ∫ ξ in (1 / 2 : ℝ)..(Real.sqrt 3 / 2), (5 / 1000 : ℝ) ≤
      ∫ ξ in (1 / 2 : ℝ)..(Real.sqrt 3 / 2), theorem3Integrand ξ := by
    refine intervalIntegral.integral_mono_on hba intervalIntegrable_const
      (hcont.intervalIntegrable (μ := volume)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hsqrt3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  unfold theorem3ConstInf
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ Real.pi_pos]
  nlinarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
