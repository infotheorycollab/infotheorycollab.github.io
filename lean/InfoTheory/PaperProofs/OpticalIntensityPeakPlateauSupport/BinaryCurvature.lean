import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Binary
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.UniquenessAndAtomZero
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Theorem 1: Curvature Unimodality, Universal Binary Region, and Scalar Criterion (H3)

For every binary input `P_{x₁, p} = (1 - p) δ₀ + p δ_{x₁}` (`x₁ > 0`, `p ∈ (0, 1/2]`):
- `binCenter x₁ p = x₁ / 2 + (1 / x₁) * ln ((1 - p) / p) ≥ x₁ / 2`
- `binLambda x₁ p = (i(x₁) - i(0)) / x₁`
- `binExcess x₁ p x = i(x) - binLambda x₁ p * x - i(0)`
- `hasDerivAt_binExcess`: `h'(x) = x - x₁ E[σ(x₁(x - c + Z))] - λ`
- `hasDerivAt_binExcessDeriv`: `h''(x) = 1 - (x₁²/4) E[sech²((x₁/2)(x - c + Z))]`
- Unimodality of `h''` around `c`, `curvGamma` strict monotonicity & `< √(2t/π)`, unique `A_conv > √(2π)`
- Theorem 1(1): `modelB_universal_binary_optimal`
- Theorem 1(2): `modelB_binary_scalar_criterion`
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Logistic sigmoid `σ(t) = (1 + e^{-t})⁻¹`. -/
def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Hyperbolic secant `sech(t) = (cosh t)⁻¹`. -/
def sech (t : ℝ) : ℝ := (Real.cosh t)⁻¹

/-- Center of the binary curvature `c(x₁, p) = x₁ / 2 + (1 / x₁) ln((1 - p) / p)`. -/
def binCenter (x₁ p : ℝ) : ℝ := x₁ / 2 + Real.log ((1 - p) / p) / x₁

/-- Marginal information density `i(x; P_{x₁, p})`. -/
def binInfoDens (x₁ p x : ℝ) : ℝ := divergence (twoDensity x₁ p) x

/-- Slope `λ(x₁, p) = (i(x₁) - i(0)) / x₁`. -/
def binLambda (x₁ p : ℝ) : ℝ := (binInfoDens x₁ p x₁ - binInfoDens x₁ p 0) / x₁

/-- KKT excess function `h_{x₁, p}(x) = i(x) - λ x - i(0)`. -/
def binExcess (x₁ p x : ℝ) : ℝ :=
  binInfoDens x₁ p x - binLambda x₁ p * x - binInfoDens x₁ p 0

/-- First derivative of `h_{x₁, p}`: `x - x₁ E[σ(x₁(x - c + Z))] - λ`. -/
def binExcessDeriv (x₁ p x : ℝ) : ℝ :=
  x - x₁ * (∫ z, sigmoid (x₁ * (x - binCenter x₁ p + z)) ∂noise) - binLambda x₁ p

/-- Second derivative of `h_{x₁, p}`: `1 - (x₁²/4) E[sech²((x₁/2)(x - c + Z))]`. -/
def binExcessDeriv2 (x₁ p x : ℝ) : ℝ :=
  1 - (x₁ ^ 2 / 4) * (∫ z, sech ((x₁ / 2) * (x - binCenter x₁ p + z)) ^ 2 ∂noise)

/-- Curvature amplitude `γ(t) = t E[sech²(√t Z)]`. -/
def curvGamma (t : ℝ) : ℝ := t * ∫ z, sech (Real.sqrt t * z) ^ 2 ∂noise

/-! ## Elementary properties of `sigmoid` and `sech` -/

lemma sigmoid_pos (t : ℝ) : 0 < sigmoid t := by unfold sigmoid; positivity

lemma sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  unfold sigmoid; rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos (-t)]

lemma sigmoid_le_one (t : ℝ) : sigmoid t ≤ 1 := (sigmoid_lt_one t).le

lemma continuous_sigmoid : Continuous sigmoid :=
  (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
    (fun t => (by positivity : 0 < 1 + Real.exp (-t)).ne')

lemma sech_pos (t : ℝ) : 0 < sech t := inv_pos.mpr (Real.cosh_pos t)

lemma continuous_sech : Continuous sech :=
  Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne')

lemma one_le_cosh' (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  linarith

lemma sech_le_one (t : ℝ) : sech t ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh' t)

lemma sech_neg (t : ℝ) : sech (-t) = sech t := by unfold sech; rw [Real.cosh_neg]

lemma sech_sq_le_one (t : ℝ) : sech t ^ 2 ≤ 1 := by
  have h0 := (sech_pos t).le; have h1 := sech_le_one t; nlinarith

lemma sech_sq_eq_exp (t : ℝ) :
    sech t ^ 2 = 4 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2 := by
  unfold sech
  rw [Real.cosh_eq]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have he' : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have he2 : Real.exp (-2 * t) = (Real.exp t)⁻¹ ^ 2 := by
    rw [show -2 * t = -(t + t) by ring, Real.exp_neg, Real.exp_add, mul_inv, sq]
  rw [he', he2]
  have hden1 : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by positivity
  have hden2 : 1 + (Real.exp t)⁻¹ ^ 2 ≠ 0 := by positivity
  field_simp [he, hden1, hden2]
  ring

lemma sech_sq_le_four_exp (u : ℝ) : sech u ^ 2 ≤ 4 * Real.exp (-2 * |u|) := by
  have hle : sech |u| ^ 2 = sech u ^ 2 := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, sech_neg]
  rw [← hle, sech_sq_eq_exp |u|]
  exact div_le_self (by positivity) (by have := Real.exp_pos (-2 * |u|); nlinarith)

lemma integrable_exp_neg_two_abs : Integrable (fun u : ℝ => Real.exp (-2 * |u|)) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-2 * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (2 * u)) (Iic 0) :=
    integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0
  have hsplit : (fun u : ℝ => Real.exp (-2 * |u|)) =
      (Ioi 0).indicator (fun u => Real.exp (-2 * u)) +
      (Iic 0).indicator (fun u => Real.exp (2 * u)) := by
    ext u
    by_cases hu : 0 < u
    · simp only [Pi.add_apply, indicator_of_mem (show u ∈ Ioi 0 from hu),
        indicator_of_notMem (show u ∉ Iic 0 from not_le.mpr hu), add_zero, abs_of_pos hu]
    · have hle : u ≤ 0 := le_of_not_gt hu
      simp only [Pi.add_apply, indicator_of_notMem (show u ∉ Ioi 0 from hu),
        indicator_of_mem (show u ∈ Iic 0 from hle), zero_add, abs_of_nonpos hle]
      ring_nf
  rw [hsplit]
  exact (h1.integrable_indicator measurableSet_Ioi).add (h2.integrable_indicator measurableSet_Iic)

lemma integrable_sech_sq : Integrable (fun u : ℝ => sech u ^ 2) :=
  Integrable.mono' (integrable_exp_neg_two_abs.const_mul 4)
    (continuous_sech.pow 2).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sech_sq_le_four_exp u)

lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun s => Real.log (1 + Real.exp s)) (sigmoid t) t := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have h2 := h1.log (by positivity : 1 + Real.exp t ≠ 0)
  refine h2.congr_deriv ?_
  unfold sigmoid
  have he := Real.exp_ne_zero t
  rw [Real.exp_neg]
  field_simp [he, show 1 + Real.exp t ≠ 0 by positivity]
  ring

lemma hasDerivAt_sigmoid (t : ℝ) : HasDerivAt sigmoid (sech (t / 2) ^ 2 / 4) t := by
  unfold sigmoid
  have h1 : HasDerivAt (fun s => 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa using this.const_add 1
  have h2 := h1.inv (by positivity : 1 + Real.exp (-t) ≠ 0)
  refine h2.congr_deriv ?_
  rw [sech_sq_eq_exp (t / 2), show -2 * (t / 2) = -t by ring]
  ring

lemma hasDerivAt_sech_sq (t : ℝ) :
    HasDerivAt (fun s => sech s ^ 2) (-2 * Real.sinh t * sech t ^ 3) t := by
  have h1 : HasDerivAt sech (-Real.sinh t / Real.cosh t ^ 2) t := by
    unfold sech
    exact (Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne'
  have h2 := h1.pow 2
  refine h2.congr_deriv ?_
  unfold sech
  have hc := (Real.cosh_pos t).ne'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hc]

lemma abs_sinh_mul_sech_cube_le_one (u : ℝ) : |Real.sinh u * sech u ^ 3| ≤ 1 := by
  have hsinh : |Real.sinh u| ≤ Real.cosh u := by
    rw [abs_le]
    have h1 := Real.cosh_sq_sub_sinh_sq u
    have hc := (Real.cosh_pos u).le
    constructor <;> nlinarith [sq_nonneg (Real.sinh u)]
  have h1 : |Real.sinh u| * sech u ≤ 1 := by
    unfold sech; rw [← div_eq_mul_inv, div_le_one (Real.cosh_pos u)]; exact hsinh
  rw [abs_mul, abs_pow, abs_of_pos (sech_pos u)]
  have : |Real.sinh u| * sech u ^ 3 = (|Real.sinh u| * sech u) * sech u ^ 2 := by ring
  rw [this]
  calc (|Real.sinh u| * sech u) * sech u ^ 2 ≤ 1 * sech u ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = sech u ^ 2 := one_mul _
    _ ≤ 1 := sech_sq_le_one u

lemma integral_sech_sq : ∫ u : ℝ, sech u ^ 2 = 2 := by
  have hd : ∀ u : ℝ, HasDerivAt Real.tanh (sech u ^ 2) u := fun u => by
    have h1 : Real.tanh = fun s => Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
    rw [h1]
    have h2 := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
    refine h2.congr_deriv ?_
    unfold sech
    have hid := Real.cosh_sq_sub_sinh_sq u
    field_simp [(Real.cosh_pos u).ne']
    linarith
  have htop : Tendsto Real.tanh atTop (𝓝 1) := by
    have h1 : ∀ u : ℝ, Real.tanh u = (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
      intro u
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have he := Real.exp_ne_zero u
      have he2 : Real.exp (-2 * u) = (Real.exp u)⁻¹ ^ 2 := by
        rw [show -2 * u = -(u + u) by ring, Real.exp_neg, Real.exp_add, mul_inv, sq]
      rw [he2, Real.exp_neg]
      field_simp [he, show Real.exp u + (Real.exp u)⁻¹ ≠ 0 by positivity,
        show 1 + (Real.exp u)⁻¹ ^ 2 ≠ 0 by positivity]
    rw [show Real.tanh = fun u => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) from funext h1]
    have hexp : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hnum : Tendsto (fun u : ℝ => 1 - Real.exp (-2 * u)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
      rwa [sub_zero] at this
    have hden : Tendsto (fun u : ℝ => 1 + Real.exp (-2 * u)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add hexp
      rwa [add_zero] at this
    have hdiv := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  have hbot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have := htop.neg.comp tendsto_neg_atBot_atTop
    exact this.congr fun u => by simp [Function.comp_apply, Real.tanh_neg]
  have h := integral_of_hasDerivAt_of_tendsto hd integrable_sech_sq hbot htop
  linarith

/-! ## Binary information density and its two derivatives -/

lemma binCenter_ge_half {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    x₁ / 2 ≤ binCenter x₁ p := by
  unfold binCenter
  have h1 : 1 ≤ (1 - p) / p := by rw [le_div_iff₀ hp0]; linarith
  linarith [div_nonneg (Real.log_nonneg h1) hx₁.le]

lemma twoDensity_eq_normalPdf_mul {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1) (y : ℝ) :
    twoDensity x₁ p y =
      normalPdf y * ((1 - p) * (1 + Real.exp (x₁ * (y - binCenter x₁ p)))) := by
  unfold twoDensity binCenter
  have hratio : normalPdf (y - x₁) = normalPdf y * Real.exp (x₁ * y - x₁ ^ 2 / 2) := by
    rw [normalPdf_formula, normalPdf_formula, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hexp : Real.exp (x₁ * (y - (x₁ / 2 + Real.log ((1 - p) / p) / x₁))) =
      (p / (1 - p)) * Real.exp (x₁ * y - x₁ ^ 2 / 2) := by
    have h1 : x₁ * (y - (x₁ / 2 + Real.log ((1 - p) / p) / x₁)) =
        -Real.log ((1 - p) / p) + (x₁ * y - x₁ ^ 2 / 2) := by
      field_simp [hx₁.ne']; ring
    rw [h1, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (by linarith) hp0), inv_div]
  rw [hratio, hexp]
  have h1p : 1 - p ≠ 0 := by linarith
  field_simp [h1p]

lemma integrable_log_one_add_exp_noise {x₁ : ℝ} (hx₁ : 0 < x₁) (s : ℝ) :
    Integrable (fun z => Real.log (1 + Real.exp (x₁ * (s + z)))) noise := by
  have hcont : Continuous (fun z : ℝ => Real.log (1 + Real.exp (x₁ * (s + z)))) :=
    Continuous.log (continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_id))))
      (fun z => by positivity)
  refine Integrable.mono'
    ((integrable_const (Real.log 2)).add ((integrable_noise_ramp s).const_mul x₁))
    hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hpos : 0 ≤ Real.log (1 + Real.exp (x₁ * (s + z))) :=
    Real.log_nonneg (by linarith [Real.exp_pos (x₁ * (s + z))])
  rw [Real.norm_of_nonneg hpos]
  set t := x₁ * (s + z)
  rcases le_total t 0 with ht | ht
  · have h1 : Real.log (1 + Real.exp t) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr ht])
    have h2 : 0 ≤ x₁ * max (s + z) 0 := mul_nonneg hx₁.le (le_max_right _ _)
    change Real.log (1 + Real.exp t) ≤ Real.log 2 + x₁ * max (s + z) 0
    linarith
  · have h1 : Real.log (1 + Real.exp t) ≤ Real.log 2 + t := by
      have := Real.log_le_log (by positivity) (show 1 + Real.exp t ≤ 2 * Real.exp t by
        linarith [Real.one_le_exp ht])
      rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp] at this
      exact this
    have hsz : 0 ≤ s + z := nonneg_of_mul_nonneg_right ht hx₁
    have hmax : max (s + z) 0 = s + z := max_eq_left hsz
    change Real.log (1 + Real.exp t) ≤ Real.log 2 + x₁ * max (s + z) 0
    rw [hmax]
    exact h1

lemma binInfoDens_eq {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    binInfoDens x₁ p x =
      x ^ 2 / 2 - Real.log (1 - p) -
        ∫ z, Real.log (1 + Real.exp (x₁ * (x - binCenter x₁ p + z))) ∂noise := by
  unfold binInfoDens divergence
  have hlog : ∀ z : ℝ, Real.log (normalPdf z) - Real.log (twoDensity x₁ p (x + z)) =
      (x ^ 2 / 2 - Real.log (1 - p) + x * z) -
        Real.log (1 + Real.exp (x₁ * (x - binCenter x₁ p + z))) := by
    intro z
    rw [twoDensity_eq_normalPdf_mul hx₁ hp0 hp1 (x + z),
      Real.log_mul (normalPdf_pos _).ne' (by positivity),
      Real.log_mul (by linarith) (by positivity),
      log_normalPdf, log_normalPdf]
    have : x + z - binCenter x₁ p = x - binCenter x₁ p + z := by ring
    rw [this]; ring
  simp_rw [hlog]
  have hint_lin : Integrable (fun z => x ^ 2 / 2 - Real.log (1 - p) + x * z) noise :=
    (integrable_const _).add (integrable_noise_id.const_mul x)
  rw [integral_sub hint_lin (integrable_log_one_add_exp_noise hx₁ (x - binCenter x₁ p)),
    integral_add (integrable_const _) (integrable_noise_id.const_mul x),
    integral_const_mul, integral_noise_id]
  simp

lemma hasDerivAt_binInfoDens {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    HasDerivAt (binInfoDens x₁ p)
      (x - x₁ * ∫ z, sigmoid (x₁ * (x - binCenter x₁ p + z)) ∂noise) x := by
  have heq : binInfoDens x₁ p = fun t =>
      t ^ 2 / 2 - Real.log (1 - p) -
        ∫ z, Real.log (1 + Real.exp (x₁ * (t - binCenter x₁ p + z))) ∂noise :=
    funext fun t => binInfoDens_eq hx₁ hp0 hp1 t
  rw [heq]
  have hquad : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - Real.log (1 - p)) x x := by
    convert ((hasDerivAt_pow 2 x).div_const 2).sub_const (Real.log (1 - p)) using 1; ring
  have hint_deriv : HasDerivAt
      (fun t => ∫ z, Real.log (1 + Real.exp (x₁ * (t - binCenter x₁ p + z))) ∂noise)
      (∫ z, x₁ * sigmoid (x₁ * (x - binCenter x₁ p + z)) ∂noise) x := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := noise)
      (F := fun t z => Real.log (1 + Real.exp (x₁ * (t - binCenter x₁ p + z))))
      (F' := fun t z => x₁ * sigmoid (x₁ * (t - binCenter x₁ p + z)))
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun t => (integrable_log_one_add_exp_noise hx₁ (t - binCenter x₁ p)).aestronglyMeasurable)
      (integrable_log_one_add_exp_noise hx₁ (x - binCenter x₁ p))
      (continuous_const.mul (continuous_sigmoid.comp
        (continuous_const.mul (continuous_const.add continuous_id)))).aestronglyMeasurable
      (bound := fun _ => x₁)
      (ae_of_all _ fun z t _ => by
        rw [Real.norm_of_nonneg (mul_nonneg hx₁.le (sigmoid_pos _).le)]
        exact mul_le_of_le_one_right hx₁.le (sigmoid_le_one _))
      (integrable_const x₁)
      (ae_of_all _ fun z t _ => by
        have hlin : HasDerivAt (fun s => x₁ * (s - binCenter x₁ p + z)) x₁ t := by
          simpa only [mul_one] using (((hasDerivAt_id' t).sub_const (binCenter x₁ p)).add_const z).const_mul x₁
        have hcomp := (hasDerivAt_log_one_add_exp (x₁ * (t - binCenter x₁ p + z))).comp t hlin
        exact hcomp.congr_deriv (mul_comm _ _))
    exact h.2
  rw [integral_const_mul] at hint_deriv
  exact hquad.sub hint_deriv

/-- First derivative of the KKT excess `h_{x₁, p}`. -/
theorem hasDerivAt_binExcess {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    HasDerivAt (binExcess x₁ p) (binExcessDeriv x₁ p x) x := by
  unfold binExcess binExcessDeriv
  have h1 := hasDerivAt_binInfoDens hx₁ hp0 hp1 x
  have h2 : HasDerivAt (fun t => binLambda x₁ p * t) (binLambda x₁ p) x := by
    simpa using (hasDerivAt_id x).const_mul (binLambda x₁ p)
  exact (h1.sub h2).sub_const (binInfoDens x₁ p 0)

/-- **Theorem 1 (Exact `sech²` curvature formula).** -/
theorem hasDerivAt_binExcessDeriv {x₁ p : ℝ} (hx₁ : 0 < x₁) (x : ℝ) :
    HasDerivAt (binExcessDeriv x₁ p) (binExcessDeriv2 x₁ p x) x := by
  unfold binExcessDeriv binExcessDeriv2
  have hsig_meas : ∀ t : ℝ, AEStronglyMeasurable (fun z => sigmoid (x₁ * (t - binCenter x₁ p + z))) noise :=
    fun t => (continuous_sigmoid.comp (continuous_const.mul (continuous_const.add continuous_id))).aestronglyMeasurable
  have hint_deriv : HasDerivAt
      (fun t => ∫ z, sigmoid (x₁ * (t - binCenter x₁ p + z)) ∂noise)
      (∫ z, (x₁ / 4) * sech ((x₁ / 2) * (x - binCenter x₁ p + z)) ^ 2 ∂noise) x := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := noise)
      (F := fun t z => sigmoid (x₁ * (t - binCenter x₁ p + z)))
      (F' := fun t z => (x₁ / 4) * sech ((x₁ / 2) * (t - binCenter x₁ p + z)) ^ 2)
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall hsig_meas)
      (Integrable.mono' (integrable_const (1 : ℝ)) (hsig_meas x)
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (sigmoid_pos _).le]; exact sigmoid_le_one _))
      (continuous_const.mul ((continuous_sech.comp
        (continuous_const.mul (continuous_const.add continuous_id))).pow 2)).aestronglyMeasurable
      (bound := fun _ => x₁ / 4)
      (ae_of_all _ fun z t _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        exact mul_le_of_le_one_right (by positivity) (sech_sq_le_one _))
      (integrable_const (x₁ / 4))
      (ae_of_all _ fun z t _ => by
        have hlin : HasDerivAt (fun s => x₁ * (s - binCenter x₁ p + z)) x₁ t := by
          simpa only [mul_one] using (((hasDerivAt_id' t).sub_const (binCenter x₁ p)).add_const z).const_mul x₁
        have hcomp := (hasDerivAt_sigmoid (x₁ * (t - binCenter x₁ p + z))).comp t hlin
        refine hcomp.congr_deriv ?_
        have : x₁ * (t - binCenter x₁ p + z) / 2 = x₁ / 2 * (t - binCenter x₁ p + z) := by ring
        rw [this]; ring)
    exact h.2
  rw [integral_const_mul] at hint_deriv
  have h := ((hasDerivAt_id x).sub (hint_deriv.const_mul x₁)).sub_const (binLambda x₁ p)
  exact h.congr_deriv (by ring)

/-! ## Unimodality of `h''_{x₁, p}` around `c` -/

/-- Shifted `sech²` convolution `g_a(s) = E[sech²(a (s + Z))]`. -/
def sechConv (a s : ℝ) : ℝ := ∫ z, sech (a * (s + z)) ^ 2 ∂noise

lemma sechConv_eq_integral (a s : ℝ) :
    sechConv a s = ∫ v, sech (a * v) ^ 2 * normalPdf (v - s) := by
  unfold sechConv
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsub := integral_add_right_eq_self (μ := volume) (fun v => sech (a * v) ^ 2 * normalPdf (v - s)) s
  rw [← hsub]
  congr 1; funext z
  simp only [normalPdf, smul_eq_mul, add_sub_cancel_right]
  rw [show s + z = z + s by ring, mul_comm]

lemma sechConv_neg (a s : ℝ) : sechConv a (-s) = sechConv a s := by
  unfold sechConv
  have hneg : noise.map (fun z : ℝ => -z) = noise := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hmeas : AEStronglyMeasurable (fun z : ℝ => sech (a * (-s + z)) ^ 2) noise :=
    ((continuous_sech.comp (continuous_const.mul (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable
  conv_lhs => rw [← hneg]
  rw [integral_map (measurable_neg (G := ℝ)).aemeasurable (by rwa [hneg])]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [show a * (-s + -z) = -(a * (s + z)) by ring, sech_neg]

lemma sechConv_strictAnti_nonneg {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (sechConv a) (Ici 0) := by
  let f : ℝ → ℝ := fun v => -2 * a * Real.sinh (a * v) * sech (a * v) ^ 3
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun v => Real.sinh (a * v)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun v => sech (a * v) ^ 3) :=
      (continuous_sech.comp (continuous_const.mul continuous_id)).pow 3
    exact ((continuous_const.mul h1).mul h2)
  have hf_bound : ∀ v, |f v| ≤ 2 * a := fun v => by
    simp only [f]
    rw [show -2 * a * Real.sinh (a * v) * sech (a * v) ^ 3 =
        (-(2 * a)) * (Real.sinh (a * v) * sech (a * v) ^ 3) by ring,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * a)]
    exact mul_le_of_le_one_right (by positivity) (abs_sinh_mul_sech_cube_le_one _)
  have hf_odd : ∀ v, f (-v) = -f v := fun v => by
    simp only [f, mul_neg, Real.sinh_neg, sech_neg]; ring
  have hd : ∀ s : ℝ, HasDerivAt (sechConv a) (∫ v, f v * normalPdf (v - s)) s := by
    intro s
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := noise)
      (F := fun t z => sech (a * (t + z)) ^ 2)
      (F' := fun t z => f (t + z))
      (s := Metric.ball s 1) (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun t =>
        ((continuous_sech.comp (continuous_const.mul (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable)
      (Integrable.mono' (integrable_const (1 : ℝ))
        ((continuous_sech.comp (continuous_const.mul (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sech_sq_le_one _))
      (hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (bound := fun _ => 2 * a)
      (ae_of_all _ fun z t _ => by rw [Real.norm_eq_abs]; exact hf_bound (t + z))
      (integrable_const (2 * a))
      (ae_of_all _ fun z t _ => by
        have hlin : HasDerivAt (fun r => a * (r + z)) a t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).add_const z).const_mul a
        have hcomp := (hasDerivAt_sech_sq (a * (t + z))).comp t hlin
        exact hcomp.congr_deriv (by simp only [f]; ring))
    refine h.2.congr_deriv ?_
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hsub := integral_add_right_eq_self (μ := volume) (fun v => f v * normalPdf (v - s)) s
    rw [← hsub]
    congr 1; funext z
    simp only [normalPdf, smul_eq_mul, add_sub_cancel_right]
    rw [show s + z = z + s by ring, mul_comm]
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
  intro s hs
  rw [interior_Ici] at hs
  rw [(hd s).deriv]
  have hint1 : Integrable (fun v => f v * normalPdf (v - s)) :=
    Integrable.mono' ((integrable_normalPdf.comp_sub_right s).const_mul (2 * a))
      (hf_cont.mul (continuous_normalPdf.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (normalPdf_pos _)]
        exact mul_le_mul_of_nonneg_right (hf_bound v) (normalPdf_pos _).le)
  have hint2 : Integrable (fun v => (-f v) * normalPdf (v + s)) :=
    Integrable.mono' ((integrable_normalPdf.comp_add_right s).const_mul (2 * a))
      (hf_cont.neg.mul (continuous_normalPdf.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (normalPdf_pos _)]
        exact mul_le_mul_of_nonneg_right (hf_bound v) (normalPdf_pos _).le)
  have hsplit := (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint1).symm
  rw [compl_Ioi] at hsplit
  have hneg_part : ∫ v in Iic 0, f v * normalPdf (v - s) =
      ∫ v in Ioi 0, (-f v) * normalPdf (v + s) := by
    rw [show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
    simp only [neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [hf_odd, show -v - s = -(v + s) by ring, normalPdf_neg]
  rw [hsplit, hneg_part, ← integral_add hint1.integrableOn hint2.integrableOn]
  have hfold : ∀ v, f v * normalPdf (v - s) + (-f v) * normalPdf (v + s) =
      -((-f v) * (normalPdf (v - s) - normalPdf (v + s))) := fun v => by ring
  simp_rw [hfold, integral_neg]
  have hs0 : 0 < s := hs
  have hpos_on : ∀ v > 0, 0 < (-f v) * (normalPdf (v - s) - normalPdf (v + s)) := by
    intro v hv
    have hfv : 0 < -f v := by
      simp only [f, neg_mul, neg_neg]
      have := Real.sinh_pos_iff.mpr (mul_pos ha hv)
      have := sech_pos (a * v)
      positivity
    have hφ : normalPdf (v + s) < normalPdf (v - s) := by
      rw [normalPdf_formula, normalPdf_formula]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      nlinarith
    exact mul_pos hfv (sub_pos.mpr hφ)
  have hint_pos : IntegrableOn (fun v => (-f v) * (normalPdf (v - s) - normalPdf (v + s))) (Ioi 0) :=
    (hint1.integrableOn.add hint2.integrableOn).neg.congr_fun
      (fun v _ => by simp only [Pi.neg_apply, Pi.add_apply]; ring) measurableSet_Ioi
  have hpos : 0 < ∫ v in Ioi (0 : ℝ), (-f v) * (normalPdf (v - s) - normalPdf (v + s)) := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hint_pos]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 ∩ Function.support
          (fun v => (-f v) * (normalPdf (v - s) - normalPdf (v + s))) :=
        fun v hv => ⟨hv.1, (hpos_on v hv.1).ne'⟩
      have hm := measure_mono (μ := volume.restrict (Ioi 0)) (fun v hv => (hsub hv).2)
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (fun v hv => (hsub hv).1), Real.volume_Ioo] at hm
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hm
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun v hv => (hpos_on v hv).le
  linarith

lemma binExcessDeriv2_eq_sechConv (x₁ p x : ℝ) :
    binExcessDeriv2 x₁ p x = 1 - (x₁ ^ 2 / 4) * sechConv (x₁ / 2) (x - binCenter x₁ p) := rfl

lemma binExcessDeriv2_symm (x₁ p s : ℝ) :
    binExcessDeriv2 x₁ p (binCenter x₁ p - s) = binExcessDeriv2 x₁ p (binCenter x₁ p + s) := by
  rw [binExcessDeriv2_eq_sechConv, binExcessDeriv2_eq_sechConv,
    show binCenter x₁ p - s - binCenter x₁ p = -s by ring,
    show binCenter x₁ p + s - binCenter x₁ p = s by ring, sechConv_neg]

lemma binExcessDeriv2_strictMono_right {x₁ : ℝ} (hx₁ : 0 < x₁) (p : ℝ) :
    StrictMonoOn (binExcessDeriv2 x₁ p) (Ici (binCenter x₁ p)) := by
  intro x hx y hy hxy
  rw [binExcessDeriv2_eq_sechConv, binExcessDeriv2_eq_sechConv]
  have h := sechConv_strictAnti_nonneg (show 0 < x₁ / 2 by linarith)
    (show 0 ≤ x - binCenter x₁ p by linarith [mem_Ici.mp hx])
    (show 0 ≤ y - binCenter x₁ p by linarith [mem_Ici.mp hy])
    (by linarith)
  have hpos : 0 < x₁ ^ 2 / 4 := by positivity
  nlinarith

lemma binExcessDeriv2_strictAnti_left {x₁ : ℝ} (hx₁ : 0 < x₁) (p : ℝ) :
    StrictAntiOn (binExcessDeriv2 x₁ p) (Iic (binCenter x₁ p)) := by
  intro x hx y hy hxy
  have h := binExcessDeriv2_strictMono_right hx₁ p
    (show binCenter x₁ p ≤ binCenter x₁ p + (binCenter x₁ p - y) by linarith [mem_Iic.mp hy])
    (show binCenter x₁ p ≤ binCenter x₁ p + (binCenter x₁ p - x) by linarith [mem_Iic.mp hx])
    (by linarith)
  rw [← binExcessDeriv2_symm, ← binExcessDeriv2_symm] at h
  simpa only [sub_sub_cancel] using h

lemma binExcessDeriv2_at_center {x₁ : ℝ} (hx₁ : 0 < x₁) (p : ℝ) :
    binExcessDeriv2 x₁ p (binCenter x₁ p) = 1 - curvGamma (x₁ ^ 2 / 4) := by
  unfold binExcessDeriv2 curvGamma
  have hsq : Real.sqrt (x₁ ^ 2 / 4) = x₁ / 2 := by
    rw [show x₁ ^ 2 / 4 = (x₁ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  simp only [sub_self, zero_add, hsq]

lemma binExcessDeriv2_ge_at_center {x₁ : ℝ} (hx₁ : 0 < x₁) (p x : ℝ) :
    1 - curvGamma (x₁ ^ 2 / 4) ≤ binExcessDeriv2 x₁ p x := by
  rw [← binExcessDeriv2_at_center hx₁ p]
  rcases le_total x (binCenter x₁ p) with h | h
  · exact (binExcessDeriv2_strictAnti_left hx₁ p).antitoneOn h (mem_Iic.mpr le_rfl) h
  · exact (binExcessDeriv2_strictMono_right hx₁ p).monotoneOn (mem_Ici.mpr le_rfl) h h

/-! ## Properties of `curvGamma` and universal threshold `A_conv > √(2π)` -/

lemma integrable_sech_sq_mul_exp {t : ℝ} (ht : 0 < t) :
    Integrable (fun u : ℝ => sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t)))) := by
  refine Integrable.mono' (integrable_sech_sq.mul_const (Real.sqrt t))
    ((continuous_sech.pow 2).mul (continuous_const.mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const (2 * t))))).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-u ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [div_nonpos_iff]; right; exact ⟨by nlinarith [sq_nonneg u], by linarith⟩)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp) (sq_nonneg _)

lemma curvGamma_eq_integral {t : ℝ} (ht : 0 < t) :
    curvGamma t = peakDensity * ∫ u, sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t))) := by
  unfold curvGamma
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hchg := Measure.integral_comp_mul_left (fun u => sech u ^ 2 * normalPdf (u / Real.sqrt t)) (Real.sqrt t)
  rw [abs_of_pos (inv_pos.mpr hst), smul_eq_mul] at hchg
  have h1 : ∫ z, gaussianPDFReal 0 1 z • sech (Real.sqrt t * z) ^ 2 =
      ∫ z, sech (Real.sqrt t * z) ^ 2 * normalPdf (Real.sqrt t * z / Real.sqrt t) := by
    congr 1; funext z
    rw [mul_div_cancel_left₀ z hst.ne', smul_eq_mul, mul_comm]; rfl
  rw [h1, hchg]
  have h2 : t * ((Real.sqrt t)⁻¹ * ∫ u, sech u ^ 2 * normalPdf (u / Real.sqrt t)) =
      Real.sqrt t * ∫ u, sech u ^ 2 * normalPdf (u / Real.sqrt t) := by
    have hts : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
      rw [← div_eq_mul_inv, div_eq_iff hst.ne', Real.mul_self_sqrt ht.le]
    rw [← mul_assoc, hts]
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [normalPdf_formula]
  unfold peakDensity
  rw [div_pow, Real.sq_sqrt ht.le, show -(1 / 2 : ℝ) * (u ^ 2 / t) = -u ^ 2 / (2 * t) by ring]
  ring

lemma curvGamma_lt_sqrt {t : ℝ} (ht : 0 < t) :
    curvGamma t < Real.sqrt (2 * t / Real.pi) := by
  rw [curvGamma_eq_integral ht]
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hident : Real.sqrt (2 * t / Real.pi) = peakDensity * (2 * Real.sqrt t) := by
    unfold peakDensity
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.sqrt t), ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [mul_pow, Real.sq_sqrt ht.le]
    field_simp [Real.pi_pos.ne']
  rw [hident]
  refine mul_lt_mul_of_pos_left ?_ peakDensity_pos
  have h2 : 2 * Real.sqrt t = ∫ u : ℝ, sech u ^ 2 * Real.sqrt t := by
    rw [integral_mul_const, integral_sech_sq]
  rw [h2]
  have hint1 := integrable_sech_sq_mul_exp ht
  have hint2 : Integrable (fun u : ℝ => sech u ^ 2 * Real.sqrt t) :=
    integrable_sech_sq.mul_const (Real.sqrt t)
  have hint_sub : Integrable (fun u : ℝ => sech u ^ 2 * Real.sqrt t -
      sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t)))) := hint2.sub hint1
  have hdiff_pos : 0 < ∫ u : ℝ, (sech u ^ 2 * Real.sqrt t -
      sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t)))) := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hint_sub]
    · have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support (fun u : ℝ => sech u ^ 2 * Real.sqrt t -
          sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t)))) := by
        intro u hu
        have hu0 : 0 < u ^ 2 := sq_pos_of_pos (by linarith [hu.1])
        have hexp : Real.exp (-u ^ 2 / (2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by
          rw [div_neg_iff]; right; exact ⟨by linarith, by linarith⟩)
        have hpos : 0 < sech u ^ 2 * Real.sqrt t * (1 - Real.exp (-u ^ 2 / (2 * t))) := by
          have := sech_pos u; positivity
        exact (by linarith : sech u ^ 2 * Real.sqrt t -
          sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t))) ≠ 0)
      have hm := measure_mono (μ := volume) hsub
      rw [Real.volume_Ioo] at hm
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hm
    · refine ae_of_all _ fun u => ?_
      have hexp : Real.exp (-u ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [div_nonpos_iff]; right; exact ⟨by nlinarith [sq_nonneg u], by linarith⟩)
      have : 0 ≤ sech u ^ 2 * Real.sqrt t * (1 - Real.exp (-u ^ 2 / (2 * t))) := by
        have := sech_pos u; exact mul_nonneg (by positivity) (by linarith)
      show 0 ≤ sech u ^ 2 * Real.sqrt t - sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t)))
      linarith
  rw [integral_sub hint2 hint1] at hdiff_pos
  linarith

lemma curvGamma_strictMono : StrictMonoOn curvGamma (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : 0 < t₂ := ht₂
  rw [curvGamma_eq_integral ht₁', curvGamma_eq_integral ht₂']
  refine mul_lt_mul_of_pos_left ?_ peakDensity_pos
  have hst1 : 0 < Real.sqrt t₁ := Real.sqrt_pos.mpr ht₁'
  have hst2 : 0 < Real.sqrt t₂ := Real.sqrt_pos.mpr ht₂'
  have hst_lt : Real.sqrt t₁ < Real.sqrt t₂ := Real.sqrt_lt_sqrt ht₁'.le hlt
  have hint1 := integrable_sech_sq_mul_exp ht₁'
  have hint2 := integrable_sech_sq_mul_exp ht₂'
  have hint_sub : Integrable (fun u : ℝ =>
      sech u ^ 2 * (Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂))) -
      sech u ^ 2 * (Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁)))) := hint2.sub hint1
  have hdiff_pos : 0 < ∫ u : ℝ,
      (sech u ^ 2 * (Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂))) -
       sech u ^ 2 * (Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁)))) := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hint_sub]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun u : ℝ =>
          sech u ^ 2 * (Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂))) -
          sech u ^ 2 * (Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁)))) := by
        intro u _
        have hexp : Real.exp (-u ^ 2 / (2 * t₁)) ≤ Real.exp (-u ^ 2 / (2 * t₂)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
        have hlt_u : Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁)) <
            Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂)) :=
          (mul_lt_mul_of_pos_right hst_lt (Real.exp_pos _)).trans_le
            (mul_le_mul_of_nonneg_left hexp hst2.le)
        have hpos : 0 < sech u ^ 2 * (Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂)) -
            Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁))) :=
          mul_pos (sq_pos_of_pos (sech_pos u)) (sub_pos.mpr hlt_u)
        exact (by linarith : sech u ^ 2 * (Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂))) -
          sech u ^ 2 * (Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁))) ≠ 0)
      have hm := measure_mono (μ := volume) hsub
      rw [Real.volume_Ioo] at hm
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hm
    · refine ae_of_all _ fun u => ?_
      have hexp : Real.exp (-u ^ 2 / (2 * t₁)) ≤ Real.exp (-u ^ 2 / (2 * t₂)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
      have hle_u : Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁)) ≤
          Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂)) :=
        mul_le_mul hst_lt.le hexp (Real.exp_pos _).le hst2.le
      have := mul_le_mul_of_nonneg_left hle_u (sq_nonneg (sech u))
      show 0 ≤ sech u ^ 2 * (Real.sqrt t₂ * Real.exp (-u ^ 2 / (2 * t₂))) -
        sech u ^ 2 * (Real.sqrt t₁ * Real.exp (-u ^ 2 / (2 * t₁)))
      linarith
  rw [integral_sub hint2 hint1] at hdiff_pos
  linarith

lemma curvGamma_continuous : Continuous curvGamma := by
  unfold curvGamma
  refine continuous_id.mul ?_
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun t => ((continuous_sech.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable)
    (fun t => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sech_sq_le_one _)
    (integrable_const 1) (ae_of_all _ fun z =>
      (continuous_sech.comp (Real.continuous_sqrt.mul continuous_const)).pow 2)

/-- **Theorem 1 (Existence and uniqueness of `A_conv > √(2π)`).** -/
theorem existsUnique_Aconv :
    ∃! A_conv : ℝ, 0 < A_conv ∧ curvGamma (A_conv ^ 2 / 4) = 1 ∧
      Real.sqrt (2 * Real.pi) < A_conv := by
  have hlow : curvGamma ((Real.sqrt (2 * Real.pi)) ^ 2 / 4) < 1 := by
    have h1 := curvGamma_lt_sqrt (t := (Real.sqrt (2 * Real.pi)) ^ 2 / 4) (by positivity)
    rw [Real.sq_sqrt (by positivity)] at h1 ⊢
    have h2 : 2 * (2 * Real.pi / 4) / Real.pi = 1 := by field_simp [Real.pi_pos.ne']; ring
    rw [h2, Real.sqrt_one] at h1
    exact h1
  have hhigh : ∃ B : ℝ, Real.sqrt (2 * Real.pi) < B ∧ 1 < curvGamma (B ^ 2 / 4) := by
    set c₀ := peakDensity * (2 * (sech 1 ^ 2 * Real.exp (-(1 / 2 : ℝ))))
    have hc₀ : 0 < c₀ := by have := peakDensity_pos; have := sech_pos 1; positivity
    set B := max (Real.sqrt (2 * Real.pi) + 1) (max 4 (4 / c₀))
    have hB1 : Real.sqrt (2 * Real.pi) < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hB4 : 4 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hBc : 4 / c₀ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    set t := B ^ 2 / 4
    have ht1 : 1 ≤ t := by simp only [t]; nlinarith
    have ht0 : 0 < t := by linarith
    have hst : Real.sqrt t = B / 2 := by
      simp only [t, show B ^ 2 / 4 = (B / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith)
    refine ⟨B, hB1, ?_⟩
    rw [curvGamma_eq_integral ht0]
    have hint_full := integrable_sech_sq_mul_exp ht0
    have hlow_int : 2 * (sech 1 ^ 2 * (Real.sqrt t * Real.exp (-(1 / 2 : ℝ)))) ≤
        ∫ u, sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t))) := by
      have h1 : ∫ _ in Icc (-1 : ℝ) 1, (sech 1 ^ 2 * (Real.sqrt t * Real.exp (-(1 / 2 : ℝ)))) ≤
          ∫ u in Icc (-1 : ℝ) 1, sech u ^ 2 * (Real.sqrt t * Real.exp (-u ^ 2 / (2 * t))) := by
        refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          hint_full.integrableOn measurableSet_Icc fun u hu => ?_
        have hcosh : Real.cosh u ≤ Real.cosh 1 := by
          have : |u| ≤ 1 := abs_le.mpr hu
          rw [← Real.cosh_abs u]
          exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg (abs_nonneg u), abs_of_pos zero_lt_one])
        have hsq_ge : sech 1 ^ 2 ≤ sech u ^ 2 :=
          pow_le_pow_left₀ (sech_pos 1).le (inv_anti₀ (Real.cosh_pos u) hcosh) 2
        have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-u ^ 2 / (2 * t)) := by
          apply Real.exp_le_exp.mpr
          have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact mul_le_mul hsq_ge (mul_le_mul_of_nonneg_left hexp_ge (Real.sqrt_nonneg _))
          (by positivity) (sq_nonneg _)
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at h1
      have h2 := setIntegral_le_integral (s := Icc (-1 : ℝ) 1) hint_full (ae_of_all _ fun u => by positivity)
      linarith
    have hprod : 2 ≤ peakDensity * (2 * (sech 1 ^ 2 * (Real.sqrt t * Real.exp (-(1 / 2 : ℝ))))) := by
      rw [hst]
      have : peakDensity * (2 * (sech 1 ^ 2 * (B / 2 * Real.exp (-(1 / 2 : ℝ))))) = c₀ * (B / 2) := by
        simp only [c₀]; ring
      rw [this]
      have h4 : 4 ≤ c₀ * B := by rwa [div_le_iff₀ hc₀, mul_comm] at hBc
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlow_int peakDensity_pos.le
    linarith
  obtain ⟨B, hBgt, hBval⟩ := hhigh
  let F := fun A : ℝ => curvGamma (A ^ 2 / 4)
  have hF_cont : Continuous F := curvGamma_continuous.comp ((continuous_pow 2).div_const 4)
  have hF_mono : StrictMonoOn F (Ioi 0) := fun a ha b hb hab =>
    curvGamma_strictMono (mem_Ioi.mpr (div_pos (sq_pos_of_pos ha) (by norm_num)))
      (mem_Ioi.mpr (div_pos (sq_pos_of_pos hb) (by norm_num))) (by nlinarith [mem_Ioi.mp ha])
  obtain ⟨A₀, ⟨hA₀_ge, _⟩, hA₀_eq⟩ := intermediate_value_Icc hBgt.le hF_cont.continuousOn
    ⟨hlow.le, hBval.le⟩
  have hA₀_gt : Real.sqrt (2 * Real.pi) < A₀ :=
    lt_of_le_of_ne hA₀_ge (fun h => by rw [← h] at hA₀_eq; exact hlow.ne hA₀_eq)
  have hA₀_pos : 0 < A₀ := (Real.sqrt_pos.mpr (by positivity)).trans hA₀_gt
  refine ⟨A₀, ⟨hA₀_pos, hA₀_eq, hA₀_gt⟩, ?_⟩
  rintro A ⟨hA_pos, hA_eq, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hF_mono hA_pos hA₀_pos hlt).ne (hA_eq.trans hA₀_eq.symm)
  · exact (hF_mono hA₀_pos hA_pos hgt).ne (hA₀_eq.trans hA_eq.symm)

/-! ## Binary symmetry and positive slope `λ(x₁, p) ≥ 0` -/

lemma binInfoDens_symm (x₁ p x : ℝ) :
    binInfoDens x₁ (1 - p) (x₁ - x) = binInfoDens x₁ p x := by
  unfold binInfoDens divergence twoDensity
  have hneg : noise.map (fun z : ℝ => -z) = noise := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hdens : ∀ y : ℝ, (1 - (1 - p)) * normalPdf y + (1 - p) * normalPdf (y - x₁) =
      (1 - p) * normalPdf (x₁ - y) + p * normalPdf (x₁ - y - x₁) := fun y => by
    rw [show x₁ - y - x₁ = -y by ring, normalPdf_neg,
      show y - x₁ = -(x₁ - y) by ring, normalPdf_neg]; ring
  have hfun : ∀ z : ℝ, Real.log (normalPdf (-z)) -
      Real.log ((1 - (1 - p)) * normalPdf (x₁ - x + -z) + (1 - p) * normalPdf (x₁ - x + -z - x₁)) =
      Real.log (normalPdf z) -
      Real.log ((1 - p) * normalPdf (x + z) + p * normalPdf (x + z - x₁)) := fun z => by
    rw [normalPdf_neg, hdens (x₁ - x + -z), show x₁ - (x₁ - x + -z) = x + z by ring]
  have hmeas : AEStronglyMeasurable
      (fun z => Real.log (normalPdf z) -
        Real.log ((1 - (1 - p)) * normalPdf (x₁ - x + z) + (1 - p) * normalPdf (x₁ - x + z - x₁)))
      noise := by
    have hmp : Measurable normalPdf := continuous_normalPdf.measurable
    have hm : Measurable (fun z => Real.log (normalPdf z) -
        Real.log ((1 - (1 - p)) * normalPdf (x₁ - x + z) + (1 - p) * normalPdf (x₁ - x + z - x₁))) := by
      fun_prop
    exact hm.aestronglyMeasurable
  conv_lhs => rw [← hneg]
  rw [integral_map (measurable_neg (G := ℝ)).aemeasurable (by rwa [hneg])]
  exact integral_congr_ae (ae_of_all _ hfun)

lemma binLambda_half (x₁ : ℝ) : binLambda x₁ (1 / 2) = 0 := by
  unfold binLambda
  have h := binInfoDens_symm x₁ (1 / 2) 0
  norm_num at h
  rw [h, sub_self, zero_div]

/-- For `0 < p < 1/2` and `x₁ > 0`, the slope `λ(x₁, p) > 0`. -/
lemma binLambda_pos {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < binLambda x₁ p := by
  have hpos : 0 < binInfoDens x₁ p x₁ - binInfoDens x₁ p 0 := by
    unfold binInfoDens divergence
    have hl0 := log_twoDensity_integrable (a := x₁) hp0.le (by linarith) 0
    have hl1 := log_twoDensity_integrable (a := x₁) hp0.le (by linarith) x₁
    have hint0 : Integrable (fun z => Real.log (normalPdf z) - Real.log (twoDensity x₁ p (0 + z))) noise :=
      integrable_log_normalPdf.sub hl0
    have hint1 : Integrable (fun z => Real.log (normalPdf z) - Real.log (twoDensity x₁ p (x₁ + z))) noise :=
      integrable_log_normalPdf.sub hl1
    rw [← integral_sub hint1 hint0]
    have hsimp : ∀ z, (Real.log (normalPdf z) - Real.log (twoDensity x₁ p (x₁ + z))) -
        (Real.log (normalPdf z) - Real.log (twoDensity x₁ p (0 + z))) =
        Real.log (twoDensity x₁ p z) - Real.log (twoDensity x₁ p (x₁ + z)) := fun z => by
      rw [zero_add]; ring
    simp_rw [hsimp]
    have hneg : noise.map (fun z : ℝ => -z) = noise := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hl0' : Integrable (fun z => Real.log (twoDensity x₁ p z)) noise := by simpa using hl0
    rw [integral_sub hl0' hl1]
    have hint_two_vol : ∀ x : ℝ, Integrable (fun z => Real.log (twoDensity x₁ p (x + z)) * normalPdf z) := by
      intro x
      have hbd : ∀ z : ℝ, |Real.log (twoDensity x₁ p (x + z))| ≤
          (|Real.log peakDensity| + |Real.log (1 - p)| + |Real.log (2 * Real.pi) / 2| + x ^ 2) +
            (2 * |x|) * |z| + 1 * z ^ 2 := by
        intro z
        have hu : Real.log (twoDensity x₁ p (x + z)) ≤ Real.log peakDensity :=
          Real.log_le_log (twoDensity_pos hp0.le (by linarith) _) (twoDensity_le hp0.le (by linarith) _)
        have hl : Real.log (1 - p) + Real.log (normalPdf (x + z)) ≤ Real.log (twoDensity x₁ p (x + z)) := by
          rw [← Real.log_mul (by linarith) (normalPdf_pos _).ne']
          refine Real.log_le_log (mul_pos (by linarith) (normalPdf_pos _)) ?_
          unfold twoDensity; linarith [mul_nonneg hp0.le (normalPdf_pos (x + z - x₁)).le]
        rw [log_normalPdf] at hl
        have hsq : (x + z) ^ 2 / 2 ≤ x ^ 2 + 2 * |x| * |z| + z ^ 2 := by
          have : x * z ≤ |x| * |z| := by rw [← abs_mul]; exact le_abs_self _
          nlinarith [sq_nonneg (x + z), sq_nonneg x, sq_nonneg z]
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log (1 - p)), le_abs_self (Real.log (2 * Real.pi) / 2),
            abs_nonneg (Real.log peakDensity)]
        · nlinarith [le_abs_self (Real.log peakDensity), abs_nonneg (Real.log (1 - p)),
            abs_nonneg (Real.log (2 * Real.pi) / 2), sq_nonneg x, sq_nonneg z, mul_nonneg (abs_nonneg x) (abs_nonneg z)]
      have hdom : Integrable (fun z : ℝ =>
          ((|Real.log peakDensity| + |Real.log (1 - p)| + |Real.log (2 * Real.pi) / 2| + x ^ 2 + |x| ^ 2) +
            0 * z + 2 * z ^ 2) * normalPdf z) := integrable_normal_quadratic _ _ _
      refine Integrable.mono' hdom
        (((twoDensity_measurable.comp (measurable_const_add x)).log.mul continuous_normalPdf.measurable).aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (normalPdf_pos z)]
      refine mul_le_mul_of_nonneg_right ?_ (normalPdf_pos z).le
      have h2xz : 2 * |x| * |z| ≤ |x| ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (|x| - |z|), sq_abs z]
      linarith [hbd z]
    have h0' : Integrable (fun z => Real.log (twoDensity x₁ p z) * normalPdf z) := by
      simpa using hint_two_vol 0
    have h1_orig : Integrable (fun z => Real.log (twoDensity x₁ p (x₁ + z)) * normalPdf z) :=
      hint_two_vol x₁
    have h1' : Integrable (fun z => Real.log (twoDensity x₁ p (x₁ - z)) * normalPdf z) := by
      have := h1_orig.comp_neg
      exact this.congr (ae_of_all _ fun z => by
        simp only [normalPdf_neg, ← sub_eq_add_neg])
    have hflip : ∫ z, Real.log (twoDensity x₁ p (x₁ + z)) ∂noise =
        ∫ z, Real.log (twoDensity x₁ p (x₁ - z)) * normalPdf z := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      have hstep : ∫ x, gaussianPDFReal 0 1 x • Real.log (twoDensity x₁ p (x₁ + x)) =
          ∫ x, Real.log (twoDensity x₁ p (x₁ + x)) * normalPdf x :=
        integral_congr_ae (ae_of_all _ fun x => by simp [normalPdf, smul_eq_mul, mul_comm])
      rw [hstep, ← integral_neg_eq_self
        (fun z : ℝ => Real.log (twoDensity x₁ p (x₁ + z)) * normalPdf z) volume]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [normalPdf_neg, ← sub_eq_add_neg]
    have h0_vol : ∫ z, Real.log (twoDensity x₁ p z) ∂noise =
        ∫ z, Real.log (twoDensity x₁ p z) * normalPdf z := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [normalPdf, smul_eq_mul, mul_comm]
    rw [h0_vol, hflip, ← integral_sub h0' h1']
    let g : ℝ → ℝ := fun u =>
      Real.log (twoDensity x₁ p (x₁ / 2 - u)) - Real.log (twoDensity x₁ p (x₁ / 2 + u))
    have hg_odd : ∀ u, g (-u) = -g u := fun u => by
      simp only [g, sub_neg_eq_add, show x₁ / 2 + -u = x₁ / 2 - u by ring]; ring
    have hshift : ∫ z, (Real.log (twoDensity x₁ p z) * normalPdf z -
          Real.log (twoDensity x₁ p (x₁ - z)) * normalPdf z) =
        ∫ u, g u * normalPdf (x₁ / 2 - u) := by
      have h1 := integral_sub_left_eq_self (μ := volume) (fun z =>
        (Real.log (twoDensity x₁ p z) * normalPdf z -
          Real.log (twoDensity x₁ p (x₁ - z)) * normalPdf z)) (x₁ / 2)
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [g, show x₁ - (x₁ / 2 - u) = x₁ / 2 + u by ring]
      ring
    rw [hshift]
    have hint_g : Integrable (fun u => g u * normalPdf (x₁ / 2 - u)) :=
      ((h0'.sub h1').comp_sub_left (x₁ / 2)).congr (ae_of_all _ fun u => by
        simp only [Pi.sub_apply, g, show x₁ - (x₁ / 2 - u) = x₁ / 2 + u by ring]; ring)
    have hsp := (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_g).symm
    rw [compl_Ioi] at hsp
    have hneg_g : ∫ u in Iic 0, g u * normalPdf (x₁ / 2 - u) =
        ∫ u in Ioi 0, (-g u) * normalPdf (x₁ / 2 + u) := by
      rw [show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
      simp only [neg_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [hg_odd, sub_neg_eq_add]
    have hint_g2 : IntegrableOn (fun u => (-g u) * normalPdf (x₁ / 2 + u)) (Ioi 0) := by
      have h1 := (integrableOn_Iic_iff_integrableOn_Iio (μ := volume) (by finiteness)).mp
        (hint_g.integrableOn (s := Iic 0))
      have h3 := h1.comp_neg
      rw [Set.neg_Iio, neg_zero] at h3
      exact h3.congr_fun (fun u _ => by simp only [hg_odd, sub_neg_eq_add]) measurableSet_Ioi
    rw [hsp, hneg_g, ← integral_add hint_g.integrableOn hint_g2]
    have hfold : ∀ u, g u * normalPdf (x₁ / 2 - u) + (-g u) * normalPdf (x₁ / 2 + u) =
        g u * (normalPdf (x₁ / 2 - u) - normalPdf (x₁ / 2 + u)) := fun u => by ring
    simp_rw [hfold]
    have hpos_on : ∀ u > 0, 0 < g u * (normalPdf (x₁ / 2 - u) - normalPdf (x₁ / 2 + u)) := by
      intro u hu
      have hφ : normalPdf (x₁ / 2 + u) < normalPdf (x₁ / 2 - u) := by
        rw [normalPdf_formula, normalPdf_formula]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
        nlinarith
      have hq : twoDensity x₁ p (x₁ / 2 + u) < twoDensity x₁ p (x₁ / 2 - u) := by
        unfold twoDensity
        rw [show x₁ / 2 - u - x₁ = -(x₁ / 2 + u) by ring, normalPdf_neg,
          show x₁ / 2 + u - x₁ = -(x₁ / 2 - u) by ring, normalPdf_neg]
        nlinarith
      exact mul_pos (sub_pos.mpr (Real.log_lt_log (twoDensity_pos hp0.le (by linarith) _) hq))
        (sub_pos.mpr hφ)
    have hint_fold : IntegrableOn (fun u => g u * (normalPdf (x₁ / 2 - u) - normalPdf (x₁ / 2 + u))) (Ioi 0) :=
      (hint_g.integrableOn.add hint_g2).congr_fun
        (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    rw [integral_pos_iff_support_of_nonneg_ae _ hint_fold]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 ∩ Function.support
          (fun u => g u * (normalPdf (x₁ / 2 - u) - normalPdf (x₁ / 2 + u))) :=
        fun u hu => ⟨hu.1, (hpos_on u hu.1).ne'⟩
      have hm := measure_mono (μ := volume.restrict (Ioi 0)) (fun u hu => (hsub hu).2)
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (fun u hu => (hsub hu).1), Real.volume_Ioo] at hm
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hm
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hpos_on u hu).le
  exact div_pos hpos hx₁

lemma binLambda_nonneg {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 ≤ binLambda x₁ p := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · rw [binLambda_half]
  · exact (binLambda_pos hx₁ hp0 hlt).le

lemma binExcess_zero (x₁ p : ℝ) : binExcess x₁ p 0 = 0 := by unfold binExcess; ring

lemma binExcess_at_x₁ {x₁ : ℝ} (hx₁ : x₁ ≠ 0) (p : ℝ) : binExcess x₁ p x₁ = 0 := by
  unfold binExcess binLambda; field_simp [hx₁]; ring

lemma binInfoDens_nonneg {x₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) :
    0 ≤ binInfoDens x₁ p x := by
  have := law_twoDensity_prob (a := x₁) hp0 hp1.le
  exact divergence_nonneg twoDensity_measurable (twoDensity_pos hp0 hp1) x
    (log_twoDensity_integrable hp0 hp1 x)

lemma info_twoLevel_eq_affine {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    info (twoLevel x₁ p) =
      ENNReal.ofReal (binInfoDens x₁ p 0 + binLambda x₁ p * (p * x₁)) := by
  rw [info_twoLevel hp0 hp1]
  have h0 : 0 ≤ divergence (twoDensity x₁ p) 0 := binInfoDens_nonneg hp0 hp1 0
  have h1 : 0 ≤ divergence (twoDensity x₁ p) x₁ := binInfoDens_nonneg hp0 hp1 x₁
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) h0) (mul_nonneg hp0 h1)]
  congr 1
  unfold binLambda binInfoDens
  field_simp [hx₁.ne']
  ring

lemma dens_twoLevel {x₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℝ) :
    dens (twoLevel x₁ p) y = twoDensity x₁ p y := by
  unfold dens twoDensity
  rw [twoLevel_integral hp0 hp1 (fun x => normalPdf (y - x)), sub_zero]

/-- Helper: if `h'' ≥ 0` on `[a, b]`, then `h` is convex on `[a, b]`. -/
lemma binExcess_convexOn_of_deriv2_nonneg {x₁ p a b : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1)
    (h2 : ∀ x ∈ Icc a b, 0 ≤ binExcessDeriv2 x₁ p x) :
    ConvexOn ℝ (Icc a b) (binExcess x₁ p) := by
  have hd1 : ∀ x, HasDerivAt (binExcess x₁ p) (binExcessDeriv x₁ p x) x :=
    fun x => hasDerivAt_binExcess hx₁ hp0 hp1 x
  have hd1_eq : deriv (binExcess x₁ p) = binExcessDeriv x₁ p := funext fun t => (hd1 t).deriv
  have hd2 : ∀ x, HasDerivAt (binExcessDeriv x₁ p) (binExcessDeriv2 x₁ p x) x :=
    fun x => hasDerivAt_binExcessDeriv hx₁ x
  apply convexOn_of_deriv2_nonneg (convex_Icc a b)
  · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
  · rw [hd1_eq]
    exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1_eq, (hd2 x).deriv]
    exact h2 x (interior_subset hx)

/-! ## Theorem 1(1): Universal binary optimality for `A ≤ A_conv` -/

/-- **Theorem 1(1) (Universal binary region).** Whenever `0 < A` satisfies `γ(A²/4) ≤ 1`
(i.e. `A ≤ A_conv`), for every `α ∈ (0, 1]`, `twoLevel A (min α (1/2))` is the unique
capacity-achieving distribution for Model B `(A, α A)`. -/
theorem modelB_universal_binary_optimal {A α : ℝ} (hA : 0 < A)
    (hγ : curvGamma (A ^ 2 / 4) ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsUniqueOptimal (Icc 0 A) (α * A) (twoLevel A (min α (1 / 2))) := by
  set p := min α (1 / 2)
  have hp0 : 0 < p := lt_min hα0 (by norm_num)
  have hp_le_half : p ≤ 1 / 2 := min_le_right _ _
  have hp_lt_one : p < 1 := by linarith
  have hp_le_α : p ≤ α := min_le_left _ _
  have hfeas : Feasible (Icc 0 A) (α * A) (twoLevel A p) :=
    twoLevel_feasible hp0.le hp_lt_one.le ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩
      (mul_le_mul_of_nonneg_right hp_le_α hA.le)
  have ha : 0 ≤ binInfoDens A p 0 := binInfoDens_nonneg hp0.le hp_lt_one 0
  have hl : 0 ≤ binLambda A p := binLambda_nonneg hA hp0 hp_le_half
  have hconv : ConvexOn ℝ (Icc 0 A) (binExcess A p) :=
    binExcess_convexOn_of_deriv2_nonneg hA hp0 hp_lt_one fun x _ => by
      linarith [binExcessDeriv2_ge_at_center hA p x]
  have hle : ∀ x ∈ Icc 0 A, divergence (dens (twoLevel A p)) x ≤
      binInfoDens A p 0 + binLambda A p * x := by
    intro x hx
    rw [show dens (twoLevel A p) = twoDensity A p from funext (dens_twoLevel hp0.le hp_lt_one.le)]
    set t := x / A
    have ht0 : 0 ≤ t := div_nonneg hx.1 hA.le
    have ht1 : t ≤ 1 := (div_le_one hA).mpr hx.2
    have hcx : (1 - t) * 0 + t * A = x := by simp only [t]; field_simp [hA.ne']; ring
    have hle0 := hconv.2 ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hle0
    rw [hcx, binExcess_zero, binExcess_at_x₁ hA.ne'] at hle0
    have hle1 : binInfoDens A p x - binLambda A p * x - binInfoDens A p 0 ≤ 0 := by
      unfold binExcess at hle0
      linarith
    change binInfoDens A p x ≤ binInfoDens A p 0 + binLambda A p * x
    linarith
  have hI : info (twoLevel A p) =
      ENNReal.ofReal (binInfoDens A p 0 + binLambda A p * (α * A)) := by
    rw [info_twoLevel_eq_affine hA hp0.le hp_lt_one]
    congr 1
    rcases le_total α (1 / 2) with h | h
    · simp only [p, min_eq_left h]
    · simp only [p, min_eq_right h, binLambda_half, zero_mul]
  exact unique_optimal_of_affine (S := Icc 0 A) (fun _ hx => hx.1) hfeas ha hl hle hI

/-! ## Theorem 1(2): Scalar boundary criterion when `h''_{A, α}(A) ≤ 0` -/

/-- Helper for Theorem 1(2): if `h''_{A, α}(A) ≤ 0` and `h'_{A, α}(A) ≥ 0`, then `h_{A, α} ≤ 0` on `[0, A]`. -/
lemma binExcess_nonpos_of_deriv2_nonpos {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hcurv : binExcessDeriv2 A α A ≤ 0) (hderivA : 0 ≤ binExcessDeriv A α A) :
    ∀ x ∈ Icc 0 A, binExcess A α x ≤ 0 := by
  have hα_lt1 : α < 1 := by linarith
  have hc_ge : A / 2 ≤ binCenter A α := binCenter_ge_half hA hα0 hα1
  have hd1 : ∀ x, HasDerivAt (binExcess A α) (binExcessDeriv A α x) x :=
    fun x => hasDerivAt_binExcess hA hα0 hα_lt1 x
  have hd2 : ∀ x, HasDerivAt (binExcessDeriv A α) (binExcessDeriv2 A α x) x :=
    fun x => hasDerivAt_binExcessDeriv hA x
  by_cases hcase : binExcessDeriv2 A α A = 0 ∧ A ≤ binCenter A α
  · have hconv : ConvexOn ℝ (Icc 0 A) (binExcess A α) :=
      binExcess_convexOn_of_deriv2_nonneg hA hα0 hα_lt1 fun x hx => by
        have := (binExcessDeriv2_strictAnti_left hA α).antitoneOn
          (show x ≤ binCenter A α by linarith [hx.2, hcase.2]) hcase.2 hx.2
        linarith [hcase.1]
    intro x hx
    set t := x / A
    have ht0 : 0 ≤ t := div_nonneg hx.1 hA.le
    have ht1 : t ≤ 1 := (div_le_one hA).mpr hx.2
    have hcx : (1 - t) * 0 + t * A = x := by simp only [t]; field_simp [hA.ne']; ring
    have h := hconv.2 ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at h
    rw [hcx, binExcess_zero, binExcess_at_x₁ hA.ne'] at h
    linarith
  · have hlt_c : binExcessDeriv2 A α (binCenter A α) < 0 := by
      rcases lt_or_eq_of_le hcurv with hlt | heq
      · exact lt_of_le_of_lt (by
          rw [binExcessDeriv2_at_center hA α]
          exact binExcessDeriv2_ge_at_center hA α A) hlt
      · have hAgt : binCenter A α < A := lt_of_not_ge fun h => hcase ⟨heq, h⟩
        have := binExcessDeriv2_strictMono_right hA α (mem_Ici.mpr le_rfl) hAgt.le hAgt
        linarith
    have h0_pos : 0 < binExcessDeriv2 A α 0 := by
      by_contra h0_le
      push Not at h0_le
      have hnonpos : ∀ x ∈ Icc 0 A, binExcessDeriv2 A α x ≤ 0 := fun x hx => by
        rcases le_total x (binCenter A α) with hxc | hxc
        · exact ((binExcessDeriv2_strictAnti_left hA α).antitoneOn
            (show (0 : ℝ) ≤ binCenter A α by linarith) hxc hx.1).trans h0_le
        · exact ((binExcessDeriv2_strictMono_right hA α).monotoneOn hxc
            (hxc.trans hx.2) hx.2).trans hcurv
      have hanti' : AntitoneOn (binExcessDeriv A α) (Icc 0 A) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 A)
          (fun x _ => (hd2 x).continuousAt.continuousWithinAt)
          (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
        intro x hx; rw [(hd2 x).deriv]; exact hnonpos x (interior_subset hx)
      have hstrict_d : StrictAntiOn (binExcessDeriv A α) (Icc 0 (A / 2)) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 (A / 2))
          (fun x _ => (hd2 x).continuousAt.continuousWithinAt)
        intro x hx
        rw [interior_Icc] at hx
        rw [(hd2 x).deriv]
        exact (binExcessDeriv2_strictAnti_left hA α (show (0 : ℝ) ≤ binCenter A α by linarith)
          (show x ≤ binCenter A α by linarith [hx.2, hc_ge]) hx.1).trans_le h0_le
      have hmono_h : MonotoneOn (binExcess A α) (Icc 0 A) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 A)
          (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
          (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
        intro x hx
        rw [(hd1 x).deriv]
        exact hderivA.trans (hanti' (interior_subset hx) ⟨hA.le, le_rfl⟩ (interior_subset hx).2)
      have hstrict_h : StrictMonoOn (binExcess A α) (Icc 0 (A / 2)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 (A / 2))
          (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
        intro x hx
        rw [interior_Icc] at hx
        rw [(hd1 x).deriv]
        exact lt_of_le_of_lt (hderivA.trans (hanti' ⟨by linarith, by linarith⟩ ⟨hA.le, le_rfl⟩ (by linarith)))
          (hstrict_d ⟨hx.1.le, hx.2.le⟩ ⟨by linarith, le_rfl⟩ hx.2)
      have h1 := hstrict_h ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (0 : ℝ) < A / 2)
      have h2 := hmono_h ⟨by linarith, by linarith⟩ ⟨hA.le, le_rfl⟩ (by linarith : A / 2 ≤ A)
      rw [binExcess_zero] at h1
      rw [binExcess_at_x₁ hA.ne'] at h2
      linarith
    have hcont2 : Continuous (binExcessDeriv2 A α) := by
      unfold binExcessDeriv2
      refine continuous_const.sub (continuous_const.mul ?_)
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun x => ((continuous_sech.comp (continuous_const.mul (continuous_const.add continuous_id))).pow 2).aestronglyMeasurable)
        (fun x => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sech_sq_le_one _)
        (integrable_const 1) (ae_of_all _ fun z =>
          (continuous_sech.comp (continuous_const.mul ((continuous_id.sub continuous_const).add continuous_const))).pow 2)
    obtain ⟨a, ⟨ha0, hac⟩, ha_eq⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ binCenter A α by linarith)
      hcont2.continuousOn ⟨hlt_c.le, h0_pos.le⟩
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 (fun h => by rw [← h] at ha_eq; linarith)
    have ha_lt_c : a < binCenter A α := lt_of_le_of_ne hac (fun h => by rw [h] at ha_eq; linarith)
    have ha_le_A : a ≤ A := by
      by_contra hgt; push Not at hgt
      have := binExcessDeriv2_strictAnti_left hA α (hgt.le.trans ha_lt_c.le) ha_lt_c.le hgt
      linarith
    have hle_right : ∀ x ∈ Icc a A, binExcess A α x ≤ 0 := by
      have hnonpos : ∀ y ∈ Icc a A, binExcessDeriv2 A α y ≤ 0 := fun y hy => by
        rcases le_total y (binCenter A α) with hyc | hyc
        · exact ((binExcessDeriv2_strictAnti_left hA α).antitoneOn ha_lt_c.le hyc hy.1).trans ha_eq.le
        · exact ((binExcessDeriv2_strictMono_right hA α).monotoneOn hyc (hyc.trans hy.2) hy.2).trans hcurv
      have hanti' : AntitoneOn (binExcessDeriv A α) (Icc a A) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a A)
          (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
          (fun y _ => (hd2 y).differentiableAt.differentiableWithinAt)
        intro y hy; rw [(hd2 y).deriv]; exact hnonpos y (interior_subset hy)
      have hmono_h : MonotoneOn (binExcess A α) (Icc a A) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a A)
          (fun y _ => (hd1 y).continuousAt.continuousWithinAt)
          (fun y _ => (hd1 y).differentiableAt.differentiableWithinAt)
        intro y hy
        rw [(hd1 y).deriv]
        exact hderivA.trans (hanti' (interior_subset hy) ⟨ha_le_A, le_rfl⟩ (interior_subset hy).2)
      intro x hx
      have := hmono_h hx ⟨ha_le_A, le_rfl⟩ hx.2
      rwa [binExcess_at_x₁ hA.ne'] at this
    have hconv_left : ConvexOn ℝ (Icc 0 a) (binExcess A α) :=
      binExcess_convexOn_of_deriv2_nonneg hA hα0 hα_lt1 fun y hy => by
        have := (binExcessDeriv2_strictAnti_left hA α).antitoneOn
          (hy.2.trans ha_lt_c.le) ha_lt_c.le hy.2
        linarith
    intro x hx
    rcases le_total x a with hxa | hax
    · set t := x / a
      have ht0 : 0 ≤ t := div_nonneg hx.1 ha_pos.le
      have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hxa
      have hcx : (1 - t) * 0 + t * a = x := by simp only [t]; field_simp [ha_pos.ne']; ring
      have h := hconv_left.2 ⟨le_rfl, ha_pos.le⟩ ⟨ha_pos.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul] at h
      rw [hcx, binExcess_zero] at h
      linarith [mul_nonpos_of_nonneg_of_nonpos ht0 (hle_right a ⟨le_rfl, ha_le_A⟩)]
    · exact hle_right x ⟨hax, hx.2⟩

/-- **Theorem 1(2) (Scalar criterion).** For any `A > 0` and `α ∈ (0, 1/2]` with
`h''_{A, α}(A) ≤ 0`, `twoLevel A α` achieves `capPeak A (α * A)` if and only if
`h'_{A, α}(A) ≥ 0`. -/
theorem modelB_binary_scalar_criterion {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hcurv : binExcessDeriv2 A α A ≤ 0) :
    info (twoLevel A α) = capPeak A (α * A) ↔ 0 ≤ binExcessDeriv A α A := by
  have hα_lt1 : α < 1 := by linarith
  have hfeas : Feasible (Icc 0 A) (α * A) (twoLevel A α) :=
    twoLevel_feasible hα0.le hα_lt1.le ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩ le_rfl
  have hdens : dens (twoLevel A α) = twoDensity A α := funext (dens_twoLevel hα0.le hα_lt1.le)
  constructor
  · intro hopt
    have hle_near : ∀ z ∈ Ioo (α * A) A, binExcess A α z ≤ 0 := by
      intro z hz
      have hz0 : 0 < z := (mul_pos hα0 hA).trans hz.1
      set q := α * A / z
      have hq0 : 0 < q := div_pos (mul_pos hα0 hA) hz0
      have hq1 : q < 1 := (div_lt_one hz0).mpr hz.1
      have hQfeas : Feasible (Icc 0 A) (α * A) (twoLevel z q) :=
        twoLevel_feasible hq0.le hq1.le ⟨le_rfl, hA.le⟩ ⟨hz0.le, hz.2.le⟩
          (by simp only [q]; rw [div_mul_cancel₀ _ hz0.ne'])
      have hkkt := kkt_necessary hfeas hQfeas hopt.ge
        (by rw [hopt]; exact capPeak_ne_top A (α * A))
      rw [twoLevel_lintegral, hdens, info_twoLevel_eq_affine hA hα0.le hα_lt1] at hkkt
      have h0 : 0 ≤ divergence (twoDensity A α) 0 := binInfoDens_nonneg hα0.le hα_lt1 0
      have hz_nn : 0 ≤ divergence (twoDensity A α) z := binInfoDens_nonneg hα0.le hα_lt1 z
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0.le,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) h0) (mul_nonneg hq0.le hz_nn)] at hkkt
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by
        have h0' : 0 ≤ binInfoDens A α 0 := h0
        have := binLambda_nonneg hA hα0 hα1; nlinarith [mul_pos hα0 hA])).mp hkkt
      have hqz : q * z = α * A := div_mul_cancel₀ _ hz0.ne'
      have hdiff : q * binExcess A α z ≤ 0 := by
        unfold binExcess binInfoDens at *
        have h1 : (1 - q) * divergence (twoDensity A α) 0 + q * divergence (twoDensity A α) z ≤
            divergence (twoDensity A α) 0 + binLambda A α * (q * z) := by
          rw [hqz]; exact hreal
        nlinarith
      exact nonpos_of_mul_nonpos_right hdiff hq0
    have hd := hasDerivAt_binExcess hA hα0 hα_lt1 A
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hmem : Ioo (α * A) A ∈ 𝓝[<] A := Ioo_mem_nhdsLT (by nlinarith)
    have hslope_nn : ∀ᶠ z in 𝓝[<] A, 0 ≤ slope (binExcess A α) A z := by
      filter_upwards [hmem] with z hz
      rw [slope_def_field, binExcess_at_x₁ hA.ne']
      exact div_nonneg_of_nonpos (by linarith [hle_near z hz]) (by linarith [hz.2])
    exact ge_of_tendsto (hd.mono_left (nhdsLT_le_nhdsNE A)) hslope_nn
  · intro hderivA
    have ha : 0 ≤ binInfoDens A α 0 := binInfoDens_nonneg hα0.le hα_lt1 0
    have hl : 0 ≤ binLambda A α := binLambda_nonneg hA hα0 hα1
    have hle_zero := binExcess_nonpos_of_deriv2_nonpos hA hα0 hα1 hcurv hderivA
    have hopt := unique_optimal_of_affine (S := Icc 0 A) (fun _ hx => hx.1) hfeas ha hl
      (fun x hx => by
        rw [hdens]
        have h1 : binInfoDens A α x - binLambda A α * x - binInfoDens A α 0 ≤ 0 := hle_zero x hx
        change binInfoDens A α x ≤ binInfoDens A α 0 + binLambda A α * x
        linarith)
      (info_twoLevel_eq_affine hA hα0.le hα_lt1)
    exact hopt.2.1

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
