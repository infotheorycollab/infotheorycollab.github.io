import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryDef
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Airy-Squared Laplace Transform, Abel Identity, and Half-Line Positivity

This module proves Parts 1 and 2 of **Lemma 1** (`lem:heat`) of the manuscript:
1. `airy_sq_laplace` (`eq:ai2-laplace`): for all `u, v ∈ ℝ` and `w ∈ ℂ` with `0 < w.re`,
   `∫_{-∞}^∞ e^{w τ} Ai(τ + u) Ai(τ + v) dτ = (2 √(π w))⁻¹ exp(-(u+v)w/2 + w^3/12 - (u-v)^2/(4w))`.
2. `airy_sq_abel` (`eq:abel-ai2`): for all `x ∈ ℝ`,
   `Ai(x)^2 = (4^{1/3} / (2π)) ∫_0^∞ Ai(4^{1/3} (x + s)) / √s ds`.
3. `Ai_pos_of_nonneg`: `Ai(x) > 0` for all `x ≥ 0` (used for the spectral theory in
   `AiryZerosAndHeat.lean`).
-/

open MeasureTheory Complex Real Filter Topology
open scoped FourierTransform RealInnerProductSpace

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Global growth/decay bounds and integrability of `e^{w τ} Ai(τ)` -/

/-- For `x ≥ 1`, `|Ai(x)| ≤ exp(-(2/3) * x * √x)`. -/
lemma abs_Ai_le_exp_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    |Ai x| ≤ Real.exp (-(2 / 3 : ℝ) * x * Real.sqrt x) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsup := abs_Ai_le_superexp hx0
  have h1 : (2 * Real.sqrt Real.pi)⁻¹ ≤ 1 := by
    have hpi : 1 ≤ Real.sqrt Real.pi := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    exact inv_le_one_of_one_le₀ (by linarith)
  have h2 : (Real.sqrt x)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
    have hsr : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    have hinv : (Real.sqrt x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsr
    exact Real.rpow_le_one (by positivity) hinv (by norm_num)
  have h12 : (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt x)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
    mul_le_one₀ h1 (Real.rpow_nonneg (by positivity) _) h2
  exact le_trans hsup (mul_le_of_le_one_left (Real.exp_pos _).le h12)

/-- `|Ai(x)|` is globally bounded on `ℝ` by a constant `M > 0`. -/
lemma exists_bound_abs_Ai : ∃ M > 0, ∀ x : ℝ, |Ai x| ≤ M := by
  obtain ⟨C, hC, hWKB⟩ := airy_wkb_bound
  have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max M0 (Real.sqrt C + 1)) 2, by positivity, fun x => ?_⟩
  by_cases h1 : x ≤ -1
  · have hr : 1 ≤ -x := by linarith
    have hsq := (hWKB (-x) hr).1
    have hneg : -(-x) = x := neg_neg x
    rw [hneg] at hsq
    have hsr : 1 ≤ Real.sqrt (-x) := by simpa using Real.sqrt_le_sqrt hr
    have hinv : (Real.sqrt (-x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsr
    have hle : Ai x ^ 2 ≤ C := le_trans hsq (by nlinarith)
    have habs : |Ai x| ≤ Real.sqrt C := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
    exact le_trans habs (le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _)))
  · by_cases h2 : x ≤ 1
    · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, h2⟩
      have := hM0 x hmem
      rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hx1 : 1 ≤ x := by linarith
      have hsup := abs_Ai_le_exp_of_one_le hx1
      have hsr : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
      have hexp : Real.exp (-(2 / 3 : ℝ) * x * Real.sqrt x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hle : |Ai x| ≤ 1 := le_trans hsup hexp
      exact le_trans hle (le_trans (by norm_num) (le_max_right _ _))

/-- For any `c > 0`, `exp(c * τ) * |Ai τ|` is bounded by `C * exp(-c * |τ|)` up to a constant,
hence integrable on `ℝ`. -/
lemma integrable_exp_mul_abs_Ai {c : ℝ} (hc : 0 < c) :
    Integrable (fun τ : ℝ => Real.exp (c * τ) * |Ai τ|) volume := by
  obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
  -- Split into `τ ≤ R` and `τ > R` where `R = max 1 (9 * c^2)` so `(2/3) √τ ≥ 2 c` for `τ ≥ R`
  let R : ℝ := max 1 (9 * c ^ 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hdom : Integrable (fun τ : ℝ => (M * Real.exp (2 * c * R) + 1) * Real.exp (-c * |τ|)) volume := by
    have h1 : IntegrableOn (fun τ : ℝ => Real.exp (-c * τ)) (Set.Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
    have h2 : IntegrableOn (fun τ : ℝ => Real.exp (c * τ)) (Set.Iic 0) volume := by
      simpa using integrableOn_exp_mul_Iic (a := c) hc 0
    have hpos : IntegrableOn (fun τ : ℝ => Real.exp (-c * |τ|)) (Set.Ioi 0) volume :=
      h1.congr_fun (fun τ hτ => by rw [abs_of_pos hτ]) measurableSet_Ioi
    have hneg : IntegrableOn (fun τ : ℝ => Real.exp (-c * |τ|)) (Set.Iic 0) volume :=
      h2.congr_fun (fun τ hτ => by rw [abs_of_nonpos hτ]; ring_nf) measurableSet_Iic
    have hall : Integrable (fun τ : ℝ => Real.exp (-c * |τ|)) volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hneg.union hpos
    exact hall.const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont.abs).aestronglyMeasurable
  · filter_upwards with τ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    by_cases hτ : τ ≤ R
    · by_cases h0 : τ ≤ 0
      · rw [abs_of_nonpos h0]
        have heq : -c * -τ = c * τ := by ring
        rw [heq]
        have h1 : M ≤ M * Real.exp (2 * c * R) + 1 := by
          have : 1 ≤ Real.exp (2 * c * R) := Real.one_le_exp (by positivity)
          nlinarith
        exact le_trans (mul_le_mul_of_nonneg_left (hAi τ) (Real.exp_pos _).le)
          (by nlinarith [Real.exp_pos (c * τ)])
      · push_neg at h0
        rw [abs_of_pos h0]
        have hexp : Real.exp (c * τ) ≤ Real.exp (2 * c * R) * Real.exp (-c * τ) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          Real.exp (c * τ) * |Ai τ| ≤ (Real.exp (2 * c * R) * Real.exp (-c * τ)) * M :=
            mul_le_mul hexp (hAi τ) (abs_nonneg _) (by positivity)
          _ ≤ (M * Real.exp (2 * c * R) + 1) * Real.exp (-c * τ) := by
            nlinarith [Real.exp_pos (-c * τ)]
    · push_neg at hτ
      have hτ0 : 0 < τ := lt_trans hR0 hτ
      rw [abs_of_pos hτ0]
      have hτ1 : 1 ≤ τ := le_trans hR1 hτ.le
      have hsup := abs_Ai_le_exp_of_one_le hτ1
      have hsr : 3 * c ≤ Real.sqrt τ := by
        have h9 : (3 * c) ^ 2 ≤ τ := by
          have : 9 * c ^ 2 ≤ R := le_max_right _ _
          nlinarith
        calc
          3 * c = Real.sqrt ((3 * c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt h9
      have hAi_le : |Ai τ| ≤ Real.exp (-(2 * c * τ)) :=
        le_trans hsup (Real.exp_le_exp.mpr (by nlinarith))
      calc
        Real.exp (c * τ) * |Ai τ| ≤ Real.exp (c * τ) * Real.exp (-(2 * c * τ)) :=
          mul_le_mul_of_nonneg_left hAi_le (Real.exp_pos _).le
        _ = Real.exp (-c * τ) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (M * Real.exp (2 * c * R) + 1) * Real.exp (-c * τ) := by
          have : 0 ≤ M * Real.exp (2 * c * R) := by positivity
          nlinarith [Real.exp_pos (-c * τ)]

/-- For every `w ∈ ℂ` with `0 < w.re`, `τ ↦ exp(w * τ) * Ai(τ)` is integrable on `ℝ`. -/
lemma integrable_cexp_mul_Ai {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun τ : ℝ => Complex.exp (w * (τ : ℂ)) * (Ai τ : ℂ)) volume := by
  refine (integrable_exp_mul_abs_Ai hw).mono' ?_ ?_
  · have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hcont)).aestronglyMeasurable
  · filter_upwards with τ
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
    rw [hre]

/-! ### Bilateral Laplace transform of `Ai` via Fourier inversion -/

set_option maxHeartbeats 400000 in
/-- Bilateral Laplace transform of `Ai`: for all `w ∈ ℂ` with `0 < w.re`,
`∫_{-∞}^∞ e^{w τ} Ai(τ) dτ = exp(w^3 / 3)`. -/
theorem integral_cexp_mul_Ai {w : ℂ} (hw : 0 < w.re) :
    ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai τ : ℂ) = Complex.exp (w ^ 3 / 3) := by
  let c : ℝ := w.re
  have hc : 0 < c := hw
  -- Define `g(v) := exp(I * (2π v + I c)^3 / 3)`, so `𝓕⁻ g x = e^{c x} Ai(x)`!
  let g : ℝ → ℂ := fun v =>
    Complex.exp (Complex.I * (((2 * Real.pi * v : ℝ) : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)
  have hg_cont : Continuous g := by
    unfold g
    refine Complex.continuous_exp.comp (((continuous_const.mul
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).add continuous_const).pow 3))).div_const 3)
  have hg_norm : ∀ v : ℝ, ‖g v‖ = Real.exp (c ^ 3 / 3 - c * (2 * Real.pi * v) ^ 2) := by
    intro v
    unfold g
    rw [Complex.norm_exp]
    congr 1
    have h1 := airyExponent_re c 0 (2 * Real.pi * v)
    simp only [mul_zero, zero_add, Complex.zero_re, Complex.zero_im] at h1
    have h2 : (Complex.I * (((2 * Real.pi * v : ℝ) : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3).re =
        -(c * (2 * Real.pi * v) ^ 2) + c ^ 3 / 3 := by
      simpa [mul_div_assoc] using h1
    linarith
  have hg_int : Integrable g volume := by
    have hgauss : Integrable (fun v : ℝ => Real.exp (c ^ 3 / 3) * Real.exp (-(c * (2 * Real.pi) ^ 2) * v ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < c * (2 * Real.pi) ^ 2)).const_mul _
    refine hgauss.mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards with v
    rw [hg_norm v, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  -- Show `𝓕⁻ g x = e^{c x} Ai(x)` using `AiC_eq_shifted hc`!
  have hfinv : ∀ x : ℝ, 𝓕⁻ g x = ((Real.exp (c * x) * Ai x : ℝ) : ℂ) := by
    intro x
    rw [Real.fourierInv_eq']
    have hAi := AiC_eq_shifted hc (x : ℂ)
    rw [← ofReal_Ai] at hAi
    have hmul : ((Real.exp (c * x) * Ai x : ℝ) : ℂ) =
        Complex.exp ((c * x : ℝ) : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, airyIntegrand c (x : ℂ) t) := by
      rw [← hAi, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hmul, ← mul_assoc, ← integral_const_mul]
    -- Substitute `t = 2π v` in `∫ t, ...`
    have hsub : ∫ v : ℝ, Complex.exp ((2 * Real.pi * ⟪v, x⟫ : ℝ) * Complex.I) • g v =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
          Complex.exp ((t * x : ℝ) * Complex.I) *
            Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3) := by
      have hcomp := Measure.integral_comp_mul_left
        (fun t : ℝ => Complex.exp ((t * x : ℝ) * Complex.I) *
          Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)) (2 * Real.pi)
      have hpi : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ :=
        abs_of_pos (inv_pos.mpr (by positivity))
      simp only [hpi, Complex.real_smul] at hcomp
      rw [← hcomp]
      congr 1; ext v
      simp only [smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      unfold g; congr 2; push_cast; ring
    rw [hsub]
    rw [show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
        Complex.exp ((t * x : ℝ) * Complex.I) *
          Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
          Complex.exp ((t * x : ℝ) * Complex.I) *
            Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3) by
      push_cast; rfl]
    rw [← integral_const_mul]
    congr 1; ext t
    unfold airyIntegrand
    have hexp_mul : Complex.exp ((c * x : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I) +
          ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)) =
        Complex.exp ((t * x : ℝ) * Complex.I) *
          Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [← hexp_mul, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹]
  -- Integrability of `𝓕 g` (since `𝓕 g x = 𝓕⁻ g (-x)`)
  have hfg_int : Integrable (𝓕 g) volume := by
    have hneg_eq : 𝓕 g = fun x => ((Real.exp (c * (-x)) * Ai (-x) : ℝ) : ℂ) := by
      ext x
      rw [← neg_neg x, ← Real.fourierInv_eq_fourier_neg, neg_neg, hfinv (-x)]
    rw [hneg_eq]
    have hint := (integrable_exp_mul_abs_Ai hc).comp_neg
    refine hint.mono' ?_ ?_
    · have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
      exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_neg)).mul
        (hcont.comp continuous_neg))).aestronglyMeasurable
    · filter_upwards with x
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  -- Apply `Continuous.fourier_fourierInv_eq`: `𝓕 (𝓕⁻ g) = g`!
  have hinv := hg_cont.fourier_fourierInv_eq hg_int hfg_int
  have hval := congrFun hinv (-(w.im / (2 * Real.pi)))
  rw [Real.fourier_eq'] at hval
  have hlhs : ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai τ : ℂ) =
      ∫ v : ℝ, Complex.exp ((-2 * Real.pi * ⟪v, -(w.im / (2 * Real.pi))⟫ : ℝ) * Complex.I) • 𝓕⁻ g v := by
    congr 1; ext τ
    rw [hfinv τ, smul_eq_mul]
    simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    have hcoeff : -2 * Real.pi * (-(w.im / (2 * Real.pi)) * τ) = w.im * τ := by
      field_simp [Real.pi_ne_zero]
    rw [hcoeff]
    have hsplit : Complex.exp (w * (τ : ℂ)) =
        Complex.exp (((w.im * τ : ℝ) : ℂ) * Complex.I) * ((Real.exp (c * τ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hw_eq : w = (c : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      conv_lhs => rw [hw_eq]
      push_cast; ring
    rw [hsplit]; push_cast; ring
  rw [hlhs, hval]
  unfold g
  congr 1
  have hw_eq : w = (c : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have harg : ((2 * Real.pi * -(w.im / (2 * Real.pi)) : ℝ) : ℂ) + (c : ℂ) * Complex.I = Complex.I * w := by
    have h1 : 2 * Real.pi * -(w.im / (2 * Real.pi)) = -w.im := by field_simp [Real.pi_ne_zero]
    rw [h1]
    conv_rhs => rw [hw_eq]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [harg]
  calc
    Complex.I * (Complex.I * w) ^ 3 / 3 = (Complex.I ^ 4) * w ^ 3 / 3 := by ring
    _ = w ^ 3 / 3 := by
      have : Complex.I ^ 4 = 1 := by
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [this, one_mul]

/-! ### Lemma 1(1): Airy-Squared Bilateral Laplace Transform (`eq:ai2-laplace`) -/

/-- Integrability of `τ ↦ exp(w * τ) * Ai(τ + u) * Ai(τ + v)` for `0 < w.re`. -/
lemma integrable_cexp_mul_Ai_mul_Ai {w : ℂ} (hw : 0 < w.re) (u v : ℝ) :
    Integrable (fun τ : ℝ => Complex.exp (w * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ)) volume := by
  obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
  have hshift : Integrable (fun τ : ℝ => M * Real.exp (-(w.re * u)) * (Real.exp (w.re * (τ + u)) * |Ai (τ + u)|)) volume :=
    ((integrable_exp_mul_abs_Ai hw).comp_add_right u).const_mul _
  refine hshift.mono' ?_ ?_
  · have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.add continuous_const)))).mul
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
  · filter_upwards with τ
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
    rw [hre]
    have hexp : Real.exp (w.re * τ) = Real.exp (-(w.re * u)) * Real.exp (w.re * (τ + u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hnn : 0 ≤ Real.exp (-(w.re * u)) * Real.exp (w.re * (τ + u)) * |Ai (τ + u)| := by positivity
    have hle := mul_le_mul_of_nonneg_left (hAi (τ + v)) hnn
    linarith

set_option maxHeartbeats 600000 in
/-- Real-`w` case of Lemma 1(1): for all `w > 0` and `u, v ∈ ℝ`,
`∫ e^{w τ} Ai(τ + u) Ai(τ + v) dτ = (2 √(π w))⁻¹ exp(-(u+v)w/2 + w^3/12 - (u-v)^2/(4w))`. -/
lemma airy_sq_laplace_real {w : ℝ} (hw : 0 < w) (u v : ℝ) :
    ∫ τ : ℝ, Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ) =
      (1 / (2 * ((Real.pi : ℂ) * (w : ℂ)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(((u + v : ℝ) : ℂ) / 2) * (w : ℂ) + (w : ℂ) ^ 3 / 12 -
          (((u - v : ℝ) : ℂ) ^ 2) / (4 * (w : ℂ))) := by
  let m : ℝ := (u + v) / 2
  let b : ℝ := (u - v) / 2
  let c : ℝ := w / 2
  have hc : 0 < c := by positivity
  -- Step 1: shift `τ ↦ τ - m`
  have hshift : ∫ τ : ℝ, Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ) =
      Complex.exp (-((m : ℂ) * (w : ℂ))) *
        ∫ τ : ℝ, Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai (τ + b) : ℂ) * (Ai (τ - b) : ℂ) := by
    rw [← integral_const_mul, ← integral_sub_right_eq_self _ m]
    congr 1; ext τ
    have h1 : τ - m + u = τ + b := by unfold m b; ring
    have h2 : τ - m + v = τ - b := by unfold m b; ring
    rw [h1, h2, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  rw [hshift]
  -- Step 2: expand `Ai(τ - b)` via `AiC_eq_shifted hc` and apply Fubini!
  let f1 : ℝ → ℂ := fun τ => Complex.exp ((c : ℂ) * (τ : ℂ)) * (Ai (τ + b) : ℂ)
  let g1 : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)
  have hf1_int : Integrable f1 volume := by
    have h := (integrable_cexp_mul_Ai (w := (c : ℂ)) (by simpa using hc)).comp_add_right b
    have hmul := h.const_mul (Complex.exp (-((c : ℂ) * (b : ℂ))))
    refine hmul.congr (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only [Function.comp_def, f1]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hg1_int : Integrable g1 volume := by
    have hgauss : Integrable (fun t : ℝ => Real.exp (c ^ 3 / 3) * Real.exp (-c * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hc).const_mul _
    refine hgauss.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp (((continuous_const.mul
        ((Complex.continuous_ofReal.add continuous_const).pow 3))).div_const 3)).aestronglyMeasurable
    · filter_upwards with t
      unfold g1
      rw [Complex.norm_exp, ← Real.exp_add]
      have h1 := airyExponent_re c 0 t
      simp only [mul_zero, zero_add, Complex.zero_re, Complex.zero_im] at h1
      have h2 : (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3).re =
          c ^ 3 / 3 + -c * t ^ 2 := by
        have h1' : (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3).re = -(c * t ^ 2) + c ^ 3 / 3 := by
          simpa [mul_div_assoc] using h1
        linarith
      exact le_of_eq (congrArg Real.exp h2)
  have hprod_int : Integrable (Function.uncurry fun τ t : ℝ =>
      f1 τ * Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) * g1 t) (volume.prod volume) := by
    have hnorm_prod : Integrable (Function.uncurry fun τ t : ℝ => ‖f1 τ‖ * ‖g1 t‖) (volume.prod volume) :=
      hf1_int.norm.mul_prod hg1_int.norm
    refine hnorm_prod.mono' ?_ ?_
    · have hcont : Continuous (fun p : ℝ × ℝ =>
          f1 p.1 * Complex.exp (Complex.I * ((p.1 - b : ℝ) : ℂ) * (p.2 : ℂ)) * g1 p.2) := by
        have hAi : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
        have hf1c : Continuous f1 :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_ofReal.comp (hAi.comp (continuous_id.add continuous_const)))
        have hg1c : Continuous g1 :=
          Complex.continuous_exp.comp (((continuous_const.mul
            ((Complex.continuous_ofReal.add continuous_const).pow 3))).div_const 3)
        exact ((hf1c.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const))).mul
            (Complex.continuous_ofReal.comp continuous_snd)))).mul (hg1c.comp continuous_snd)
      exact hcont.aestronglyMeasurable
    · filter_upwards with p
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (Complex.I * ((p.1 - b : ℝ) : ℂ) * (p.2 : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
  -- Rewrite the `τ`-integral as `(1/(2π)) * exp(c b) * ∫ τ, ∫ t, ...`
  have hinner : ∀ τ : ℝ, Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai (τ + b) : ℂ) * (Ai (τ - b) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * Complex.exp ((c : ℂ) * (b : ℂ)) *
        ∫ t : ℝ, f1 τ * Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) * g1 t := by
    intro τ
    have hAi := AiC_eq_shifted hc ((τ - b : ℝ) : ℂ)
    rw [← ofReal_Ai] at hAi
    have hconst : Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai (τ + b) : ℂ) *
        ((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, airyIntegrand c ((τ - b : ℝ) : ℂ) t) =
        ∫ t : ℝ, Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai (τ + b) : ℂ) *
          (1 / (2 * (Real.pi : ℂ))) * airyIntegrand c ((τ - b : ℝ) : ℂ) t := by
      rw [← mul_assoc, ← integral_const_mul, ← one_div]
    rw [hAi, hconst, ← integral_const_mul]
    congr 1; ext t
    unfold airyIntegrand f1 g1
    have hexp_eq : Complex.exp ((w : ℂ) * (τ : ℂ)) *
        Complex.exp (Complex.I * (((τ - b : ℝ) : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I) +
          ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)) =
        Complex.exp ((c : ℂ) * (b : ℂ)) *
          (Complex.exp ((c : ℂ) * (τ : ℂ)) *
            Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hw2 : (w : ℂ) = 2 * (c : ℂ) := by unfold c; push_cast; ring
      rw [hw2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    let A0 : ℂ := Complex.exp ((w : ℂ) * (τ : ℂ))
    let A1 : ℂ := (Ai (τ + b) : ℂ)
    let A2 : ℂ := 1 / (2 * (Real.pi : ℂ))
    let A3 : ℂ := Complex.exp (Complex.I * (((τ - b : ℝ) : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I) +
      ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3))
    let B0 : ℂ := Complex.exp ((c : ℂ) * (b : ℂ))
    let B1 : ℂ := Complex.exp ((c : ℂ) * (τ : ℂ))
    let B2 : ℂ := Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ))
    let B3 : ℂ := Complex.exp (Complex.I * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)
    change A0 * A1 * A2 * A3 = A2 * B0 * (B1 * A1 * B2 * B3)
    have hAB : A0 * A3 = B0 * (B1 * B2 * B3) := hexp_eq
    clear_value A0 A1 A2 A3 B0 B1 B2 B3
    calc
      A0 * A1 * A2 * A3 = A2 * A1 * (A0 * A3) := by ring
      _ = A2 * A1 * (B0 * (B1 * B2 * B3)) := by rw [hAB]
      _ = A2 * B0 * (B1 * A1 * B2 * B3) := by ring
  simp_rw [hinner]
  rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_int]
  -- Evaluate the inner `τ`-integral for each `t : ℝ` via `integral_cexp_mul_Ai`!
  have htau : ∀ t : ℝ,
      ∫ τ : ℝ, f1 τ * Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) * g1 t =
        Complex.exp (-((c : ℂ) * (b : ℂ)) - 2 * Complex.I * (b : ℂ) * (t : ℂ) +
          (w : ℂ) ^ 3 / 12 - (w : ℂ) * (t : ℂ) ^ 2) := by
    intro t
    have hre : 0 < ((c : ℂ) + Complex.I * (t : ℂ)).re := by simp [hc]
    have hAi_lap := integral_cexp_mul_Ai hre
    have hshift_b := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun τ : ℝ => Complex.exp (((c : ℂ) + Complex.I * (t : ℂ)) * (τ : ℂ)) * (Ai τ : ℂ)) b
    rw [hAi_lap] at hshift_b
    have hfactor : ∫ τ : ℝ, f1 τ * Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) * g1 t =
        (Complex.exp (-((c : ℂ) * (b : ℂ)) - 2 * Complex.I * (b : ℂ) * (t : ℂ)) * g1 t) *
          ∫ τ : ℝ, Complex.exp (((c : ℂ) + Complex.I * (t : ℂ)) * ((τ + b : ℝ) : ℂ)) * (Ai (τ + b) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      unfold f1
      have hexp : Complex.exp ((c : ℂ) * (τ : ℂ)) * Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (-((c : ℂ) * (b : ℂ)) - 2 * Complex.I * (b : ℂ) * (t : ℂ)) *
            Complex.exp (((c : ℂ) + Complex.I * (t : ℂ)) * ((τ + b : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        Complex.exp ((c : ℂ) * (τ : ℂ)) * (Ai (τ + b) : ℂ) *
            Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ)) * g1 t
            = (Complex.exp ((c : ℂ) * (τ : ℂ)) *
                Complex.exp (Complex.I * ((τ - b : ℝ) : ℂ) * (t : ℂ))) * ((Ai (τ + b) : ℂ) * g1 t) := by ring
        _ = (Complex.exp (-((c : ℂ) * (b : ℂ)) - 2 * Complex.I * (b : ℂ) * (t : ℂ)) *
              Complex.exp (((c : ℂ) + Complex.I * (t : ℂ)) * ((τ + b : ℝ) : ℂ))) * ((Ai (τ + b) : ℂ) * g1 t) := by rw [hexp]
        _ = Complex.exp (-((c : ℂ) * (b : ℂ)) - 2 * Complex.I * (b : ℂ) * (t : ℂ)) * g1 t *
              (Complex.exp (((c : ℂ) + Complex.I * (t : ℂ)) * ((τ + b : ℝ) : ℂ)) * (Ai (τ + b) : ℂ)) := by ring
    rw [hfactor, hshift_b]
    unfold g1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hw2 : (w : ℂ) = 2 * (c : ℂ) := by unfold c; push_cast; ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; ring_nf; rw [hI2]; ring
    rw [hw2]; ring_nf; simp only [hI2, hI3, hI4]; ring
  simp_rw [htau]
  -- Evaluate the Gaussian `t`-integral via `integral_cexp_neg_mul_sq_add_real_mul_I`!
  have hgauss_t : ∫ t : ℝ, Complex.exp (-((c : ℂ) * (b : ℂ)) - 2 * Complex.I * (b : ℂ) * (t : ℂ) +
      (w : ℂ) ^ 3 / 12 - (w : ℂ) * (t : ℂ) ^ 2) =
      Complex.exp (-((c : ℂ) * (b : ℂ)) + (w : ℂ) ^ 3 / 12 - (b : ℂ) ^ 2 / (w : ℂ)) *
        ((Real.pi : ℂ) / (w : ℂ)) ^ (1 / 2 : ℂ) := by
    have hshift_g := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (w : ℂ)) (by simpa using hw) (b / w)
    rw [← hshift_g, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    push_cast; field_simp [hw_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [hgauss_t]
  -- Simplify algebraic factors
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcpow_simp : (1 / (2 * (Real.pi : ℂ))) * ((Real.pi : ℂ) / (w : ℂ)) ^ (1 / 2 : ℂ) =
      1 / (2 * ((Real.pi : ℂ) * (w : ℂ)) ^ (1 / 2 : ℂ)) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_cpow (by positivity),
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hreal : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / w) = 1 / (2 * Real.sqrt (Real.pi * w)) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
      have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      field_simp [Real.pi_ne_zero, hsp, hsw]
      nlinarith [hsq]
    exact_mod_cast hreal
  have hexp_comb : Complex.exp (-((m : ℂ) * (w : ℂ))) *
      (Complex.exp ((c : ℂ) * (b : ℂ)) *
        Complex.exp (-((c : ℂ) * (b : ℂ)) + (w : ℂ) ^ 3 / 12 - (b : ℂ) ^ 2 / (w : ℂ))) =
      Complex.exp (-(((u + v : ℝ) : ℂ) / 2) * (w : ℂ) + (w : ℂ) ^ 3 / 12 -
        (((u - v : ℝ) : ℂ) ^ 2) / (4 * (w : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold m b; push_cast; field_simp [hw_ne]; ring
  calc
    Complex.exp (-((m : ℂ) * (w : ℂ))) *
        (1 / (2 * (Real.pi : ℂ)) * Complex.exp ((c : ℂ) * (b : ℂ)) *
          (Complex.exp (-((c : ℂ) * (b : ℂ)) + (w : ℂ) ^ 3 / 12 - (b : ℂ) ^ 2 / (w : ℂ)) *
            ((Real.pi : ℂ) / (w : ℂ)) ^ (1 / 2 : ℂ)))
        = ((1 / (2 * (Real.pi : ℂ))) * ((Real.pi : ℂ) / (w : ℂ)) ^ (1 / 2 : ℂ)) *
            (Complex.exp (-((m : ℂ) * (w : ℂ))) *
              (Complex.exp ((c : ℂ) * (b : ℂ)) *
                Complex.exp (-((c : ℂ) * (b : ℂ)) + (w : ℂ) ^ 3 / 12 - (b : ℂ) ^ 2 / (w : ℂ)))) := by ring
    _ = (1 / (2 * ((Real.pi : ℂ) * (w : ℂ)) ^ (1 / 2 : ℂ))) *
          Complex.exp (-(((u + v : ℝ) : ℂ) / 2) * (w : ℂ) + (w : ℂ) ^ 3 / 12 -
            (((u - v : ℝ) : ℂ) ^ 2) / (4 * (w : ℂ))) := by rw [hcpow_simp, hexp_comb]

/-- Holomorphicity of the LHS of Lemma 1(1) on `{w : ℂ | 0 < w.re}`. -/
lemma differentiableOn_airy_sq_laplace (u v : ℝ) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ))
      {w : ℂ | 0 < w.re} := by
  intro w0 hw0
  have hre0 : 0 < w0.re := hw0
  let r : ℝ := w0.re / 2
  have hr_def : r = w0.re / 2 := rfl
  have hr : 0 < r := by positivity
  let F : ℂ → ℝ → ℂ := fun w τ => Complex.exp (w * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w τ => (τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ)
  -- Dominating function for `‖F' w τ‖` on `w ∈ ball w0 r`: `w.re ∈ (w0.re/2, 3 w0.re/2)`.
  obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
  let c1 : ℝ := w0.re / 4
  let c2 : ℝ := 2 * w0.re
  have hc1_def : c1 = w0.re / 4 := rfl
  have hc2_def : c2 = 2 * w0.re := rfl
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  -- Bound `|τ| * exp(w.re * τ) ≤ C * (exp(c1 * τ) + exp(c2 * τ))` for `w.re ∈ [w0.re/2, 3 w0.re/2]`!
  have htau_bd : ∀ τ : ℝ, ∀ w ∈ Metric.ball w0 r,
      |τ| * Real.exp (w.re * τ) ≤ (4 / w0.re) * (Real.exp (c1 * τ) + Real.exp (c2 * τ)) := by
    intro τ w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hre_diff : |w.re - w0.re| < r := lt_of_le_of_lt (Complex.abs_re_le_norm (w - w0)) hw
    have hre_lo : w0.re / 2 ≤ w.re := by linarith [(abs_lt.mp hre_diff).1]
    have hre_hi : w.re ≤ 3 * w0.re / 2 := by linarith [(abs_lt.mp hre_diff).2]
    by_cases hτ : 0 ≤ τ
    · rw [abs_of_nonneg hτ]
      -- `τ * exp(w.re * τ) ≤ (2 / w0.re) * exp((w.re + w0.re/2) * τ) ≤ (4 / w0.re) * exp(c2 * τ)`
      have hexp1 : (w0.re / 2) * τ ≤ Real.exp ((w0.re / 2) * τ) := by
        linarith [Real.add_one_le_exp ((w0.re / 2) * τ)]
      have h1 : τ * Real.exp (w.re * τ) ≤ (2 / w0.re) * Real.exp ((w.re + w0.re / 2) * τ) := by
        rw [add_mul, Real.exp_add]
        have hm := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (w.re * τ)).le
        have hrew : τ * Real.exp (w.re * τ) = (2 / w0.re) * ((w0.re / 2) * τ * Real.exp (w.re * τ)) := by
          field_simp [hre0.ne']
        rw [hrew]
        have : (2 / w0.re) * (Real.exp (w.re * τ) * Real.exp (w0.re / 2 * τ)) =
            (2 / w0.re) * (Real.exp (w0.re / 2 * τ) * Real.exp (w.re * τ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
      have h2 : Real.exp ((w.re + w0.re / 2) * τ) ≤ Real.exp (c2 * τ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : 0 ≤ Real.exp (c1 * τ) := (Real.exp_pos _).le
      have h4 : (2 / w0.re) * Real.exp ((w.re + w0.re / 2) * τ) ≤ (4 / w0.re) * (Real.exp (c1 * τ) + Real.exp (c2 * τ)) := by
        have hpos : 0 ≤ 2 / w0.re := by positivity
        have h4a : (2 / w0.re) * Real.exp ((w.re + w0.re / 2) * τ) ≤ (2 / w0.re) * Real.exp (c2 * τ) :=
          mul_le_mul_of_nonneg_left h2 hpos
        have h4b : (2 / w0.re) * Real.exp (c2 * τ) ≤ (4 / w0.re) * Real.exp (c2 * τ) := by
          have : 2 / w0.re ≤ 4 / w0.re := div_le_div_of_nonneg_right (by norm_num) hre0.le
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        have h4c : 0 ≤ (4 / w0.re) * Real.exp (c1 * τ) := by positivity
        linarith
      linarith
    · push_neg at hτ
      rw [abs_of_neg hτ]
      -- `(-τ) * exp(w.re * τ) ≤ (4 / w0.re) * exp((w.re - w0.re/4) * τ) ≤ (4 / w0.re) * exp(c1 * τ)`
      have hexp1 : (w0.re / 4) * (-τ) ≤ Real.exp ((w0.re / 4) * (-τ)) := by
        linarith [Real.add_one_le_exp ((w0.re / 4) * (-τ))]
      have h1 : (-τ) * Real.exp (w.re * τ) ≤ (4 / w0.re) * Real.exp ((w.re - w0.re / 4) * τ) := by
        have hinv := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (w.re * τ)).le
        have heq_e : Real.exp ((w0.re / 4) * (-τ)) * Real.exp (w.re * τ) =
            Real.exp ((w.re - w0.re / 4) * τ) := by rw [← Real.exp_add]; congr 1; ring
        rw [heq_e] at hinv
        have hrew : (-τ) * Real.exp (w.re * τ) = (4 / w0.re) * ((w0.re / 4) * (-τ) * Real.exp (w.re * τ)) := by
          field_simp [hre0.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have h2 : Real.exp ((w.re - w0.re / 4) * τ) ≤ Real.exp (c1 * τ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : 0 ≤ Real.exp (c2 * τ) := (Real.exp_pos _).le
      have h4 : (4 / w0.re) * Real.exp ((w.re - w0.re / 4) * τ) ≤ (4 / w0.re) * (Real.exp (c1 * τ) + Real.exp (c2 * τ)) := by
        have hpos : 0 ≤ 4 / w0.re := by positivity
        nlinarith [Real.exp_pos (c1 * τ)]
      linarith
  let bound : ℝ → ℝ := fun τ =>
    M * (4 / w0.re) * (Real.exp (-(c1 * u)) * (Real.exp (c1 * (τ + u)) * |Ai (τ + u)|) +
      Real.exp (-(c2 * u)) * (Real.exp (c2 * (τ + u)) * |Ai (τ + u)|))
  have hbound_int : Integrable bound volume :=
    ((((integrable_exp_mul_abs_Ai hc1).comp_add_right u).const_mul _).add
      (((integrable_exp_mul_abs_Ai hc2).comp_add_right u).const_mul _)).const_mul _
  have hmeas_F : ∀ᶠ w in nhds w0, AEStronglyMeasurable (F w) volume := by
    refine Filter.Eventually.of_forall fun w => ?_
    have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.add continuous_const)))).mul
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' w0) volume := by
    have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    exact (((Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.add continuous_const)))).mul
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w0 hr)
    hmeas_F (integrable_cexp_mul_Ai_mul_Ai hre0 u v) hmeas_F'
    (Filter.Eventually.of_forall fun τ w hw => by
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
      rw [hre]
      have h1 := htau_bd τ w hw
      have h2 := hAi (τ + v)
      have he1 : Real.exp (c1 * τ) = Real.exp (-(c1 * u)) * Real.exp (c1 * (τ + u)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (c2 * τ) = Real.exp (-(c2 * u)) * Real.exp (c2 * (τ + u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, he2] at h1
      calc
        |τ| * Real.exp (w.re * τ) * |Ai (τ + u)| * |Ai (τ + v)|
            ≤ ((4 / w0.re) * (Real.exp (-(c1 * u)) * Real.exp (c1 * (τ + u)) +
                Real.exp (-(c2 * u)) * Real.exp (c2 * (τ + u)))) * |Ai (τ + u)| * M := by
              have hle1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Ai (τ + u)))
              exact mul_le_mul hle1 h2 (abs_nonneg _) (by positivity)
        _ = M * (4 / w0.re) * (Real.exp (-(c1 * u)) * (Real.exp (c1 * (τ + u)) * |Ai (τ + u)|) +
              Real.exp (-(c2 * u)) * (Real.exp (c2 * (τ + u)) * |Ai (τ + u)|)) := by ring)
    hbound_int
    (Filter.Eventually.of_forall fun τ w _ => by
      dsimp only [F, F']
      have h1 : HasDerivAt (fun z : ℂ => z * (τ : ℂ)) (τ : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (τ : ℂ)
      have h2 := ((h1.cexp.mul_const (Ai (τ + u) : ℂ)).mul_const (Ai (τ + v) : ℂ))
      convert h2 using 1; ring)).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-- **Lemma 1(1) (`eq:ai2-laplace`):** For all `u, v ∈ ℝ` and all `w ∈ ℂ` with `0 < w.re`,
`∫_{-∞}^∞ e^{w τ} Ai(τ + u) Ai(τ + v) dτ = (2 √(π w))⁻¹ exp(-(u+v)w/2 + w^3/12 - (u-v)^2/(4w))`. -/
theorem airy_sq_laplace (u v : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ) =
      (1 / (2 * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(((u + v : ℝ) : ℂ) / 2) * w + w ^ 3 / 12 -
          (((u - v : ℝ) : ℂ) ^ 2) / (4 * w)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change 0 < x.re at hx
      change 0 < y.re at hy
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx, hy]
    exact hconv.isPreconnected
  let f : ℂ → ℂ := fun z => ∫ τ : ℝ, Complex.exp (z * (τ : ℂ)) * (Ai (τ + u) : ℂ) * (Ai (τ + v) : ℂ)
  let g : ℂ → ℂ := fun z =>
    (1 / (2 * ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ))) *
      Complex.exp (-(((u + v : ℝ) : ℂ) / 2) * z + z ^ 3 / 12 -
        (((u - v : ℝ) : ℂ) ^ 2) / (4 * z))
  have hf_an : AnalyticOnNhd ℂ f U :=
    (differentiableOn_airy_sq_laplace u v).analyticOnNhd hU_open
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    change 0 < z.re at hz
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have hpiz_slit : (Real.pi : ℂ) * z ∈ Complex.slitPlane := by
      left; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos Real.pi_pos hz
    have hpiz_ne : ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz_ne)]
      exact Complex.exp_ne_zero _
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ)) z :=
      (((hasDerivAt_id z).const_mul (Real.pi : ℂ)).cpow_const hpiz_slit (c := (1 / 2 : ℂ))).differentiableAt
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ => 1 / (2 * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ))) z := by
      have hinv := (h1.const_mul 2).inv (mul_ne_zero two_ne_zero hpiz_ne)
      have heq : (fun ζ : ℂ => 1 / (2 * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ))) =
          fun ζ : ℂ => (2 * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ))⁻¹ := by ext ζ; rw [one_div]
      rw [heq]; exact hinv
    have h3 : DifferentiableAt ℂ (fun ζ : ℂ =>
        -(((u + v : ℝ) : ℂ) / 2) * ζ + ζ ^ 3 / 12 - (((u - v : ℝ) : ℂ) ^ 2) / (4 * ζ)) z := by
      have h3a : DifferentiableAt ℂ (fun ζ : ℂ => -(((u + v : ℝ) : ℂ) / 2) * ζ + ζ ^ 3 / 12) z :=
        (differentiableAt_id.const_mul _).add ((differentiableAt_id.pow 3).div_const 12)
      have h3b : DifferentiableAt ℂ (fun ζ : ℂ => (((u - v : ℝ) : ℂ) ^ 2) / (4 * ζ)) z := by
        have hinv := ((differentiableAt_id (𝕜 := ℂ)).const_mul (4 : ℂ)).inv (mul_ne_zero (by norm_num) hz_ne)
        have heq : (fun ζ : ℂ => (((u - v : ℝ) : ℂ) ^ 2) / (4 * ζ)) =
            fun ζ => (((u - v : ℝ) : ℂ) ^ 2) * (4 * ζ)⁻¹ := by ext ζ; rw [div_eq_mul_inv]
        rw [heq]; exact (differentiableAt_const (𝕜 := ℂ) (((u - v : ℝ) : ℂ) ^ 2)).mul hinv
      exact h3a.sub h3b
    exact (h2.mul h3.cexp).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by change 0 < (1 : ℂ).re; norm_num
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, f z = g z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨t, ht_open, h1t, hsub⟩ := hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht_open 1 h1t
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, airy_sq_laplace_real (by positivity : (0 : ℝ) < 1 + ε / 2) u v⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub1 : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · intro heq
      have hre := congrArg Complex.re heq
      simp at hre; linarith
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn h1_mem hfreq hw

/-! ### Lemma 1(2): Abel Fractional-Integral Representation of `Ai(x)^2` (`eq:abel-ai2`) -/

/-- Complex half-line Gamma(1/2) integral: for `0 < w.re`,
`∫_{s > 0} s^{-1/2} e^{-w s} ds = (π / w)^{1/2}`. -/
lemma integral_inv_sqrt_mul_cexp {w : ℂ} (hw : 0 < w.re) :
    ∫ s in Set.Ioi (0 : ℝ), ((Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ))) =
      ((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) := by
  -- Substitute `s = u^2` on `u ∈ Ioi 0`, `ds = 2 u du`, so `s^{-1/2} ds = 2 du`!
  have hgam_w : IntegrableOn (fun s : ℝ => (Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ))) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).1
    have h1' : IntegrableOn (fun s : ℝ => (Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ))) (Set.Ioc 0 1) volume := by
      refine h1.mono' ?_ ?_
      · exact ((ContinuousOn.inv₀ (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
          fun s (hs : s ∈ Set.Ioc (0 : ℝ) 1) => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs.1).ne').mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hs.1),
          Complex.norm_exp, Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]
        have hre : (-w * (s : ℂ)).re = -w.re * s := by simp
        rw [hre]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have h2' : IntegrableOn (fun s : ℝ => (Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ))) (Set.Ioi 1) volume := by
      refine (integrableOn_exp_mul_Ioi (a := -w.re) (by linarith) 1).mono' ?_ ?_
      · exact ((ContinuousOn.inv₀ (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
          fun s (hs : s ∈ Set.Ioi (1 : ℝ)) => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_trans zero_lt_one hs)).ne').mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (lt_trans zero_lt_one hs)), Complex.norm_exp]
        have hre : (-w * (s : ℂ)).re = -w.re * s := by simp
        rw [hre]
        have hsr : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt (Set.mem_Ioi.mp hs).le
        exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hsr)
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1'.union h2'
  have himg_Ioi : (fun u : ℝ => u ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext s; constructor
    · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos (Set.mem_Ioi.mp hu)
    · intro hs; exact ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
  have himg_Ici : (fun u : ℝ => u ^ 2) '' Set.Ici 0 = Set.Ici 0 := by
    ext s; constructor
    · rintro ⟨u, _, rfl⟩; exact sq_nonneg u
    · intro hs; exact ⟨Real.sqrt s, Real.sqrt_nonneg s, Real.sq_sqrt hs⟩
  have hsub := MeasureTheory.integral_deriv_smul_comp_Ioi
    (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
    (g := fun s : ℝ => (Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ)))
    (a := 0)
    (continuous_pow 2).continuousOn
    (tendsto_pow_atTop (by norm_num))
    (fun u _ => by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt)
    (by
      rw [himg_Ioi]
      exact (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
        fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne').mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    (by rw [himg_Ici]; exact (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hgam_w)
    (by
      have hg2 : IntegrableOn (fun u : ℝ => (2 : ℂ) * Complex.exp (-w * (u : ℂ) ^ 2)) (Set.Ioi 0) volume :=
        ((integrable_cexp_neg_mul_sq hw).const_mul 2).integrableOn
      have hg2' : IntegrableOn (fun u : ℝ =>
          (2 * u) • ((Real.sqrt (u ^ 2) : ℂ)⁻¹ * Complex.exp (-w * ((u ^ 2 : ℝ) : ℂ)))) (Set.Ioi 0) volume := by
        refine hg2.congr_fun (fun u hu => ?_) measurableSet_Ioi
        rw [Real.sqrt_sq hu.le, Complex.real_smul]
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        push_cast; field_simp [hu_ne]
      exact (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hg2')
  simp only [zero_pow (by norm_num : 2 ≠ 0), Function.comp_def] at hsub
  rw [← hsub]
  have hcongr : ∫ u in Set.Ioi (0 : ℝ),
      (2 * u) • ((Real.sqrt (u ^ 2) : ℂ)⁻¹ * Complex.exp (-w * ((u ^ 2 : ℝ) : ℂ))) =
      2 * ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-w * (u : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [Real.sqrt_sq hu.le, Complex.real_smul]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast; field_simp [hu_ne]
  rw [hcongr, integral_gaussian_complex_Ioi hw]
  ring

set_option maxHeartbeats 600000 in
/-- **Lemma 1(2) (`eq:abel-ai2`):** For every `x ∈ ℝ`,
`Ai(x)^2 = (4^{1/3} / (2π)) ∫_0^∞ Ai(4^{1/3}(x + s)) / √s ds`. -/
theorem airy_sq_abel (x : ℝ) :
    Ai x ^ 2 = ((4 : ℝ) ^ (1 / 3 : ℝ) / (2 * Real.pi)) *
      ∫ s in Set.Ioi (0 : ℝ), Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (x + s)) / Real.sqrt s := by
  let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα3 : α ^ 3 = 4 := by
    unfold α
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  -- Define `f₁(y) := e^y Ai(y)^2` and `f₂(y) := e^y * (α/(2π)) ∫_{s>0} Ai(α(y+s)) / √s ds` as `ℝ → ℂ`
  let f₁ : ℝ → ℂ := fun y => ((Real.exp y * Ai y ^ 2 : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun y =>
    ((Real.exp y * ((α / (2 * Real.pi)) *
      ∫ s in Set.Ioi (0 : ℝ), Ai (α * (y + s)) / Real.sqrt s) : ℝ) : ℂ)
  -- Helper: `∫_{s>0} s^{-1/2} e^{-s} ds` is finite!
  have hgam_int : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * Real.exp (-s)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * Real.exp (-s)) (Set.Ioc 0 1) volume := by
      have hpow : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).1
      refine hpow.mono' ?_ ?_
      · exact ((ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun s (hs : s ∈ Set.Ioc (0 : ℝ) 1) =>
          (Real.sqrt_pos.mpr hs.1).ne').mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    have h2 : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹ * Real.exp (-s)) (Set.Ioi 1) volume := by
      have hexp : IntegrableOn (fun s : ℝ => Real.exp (-1 * s)) (Set.Ioi 1) volume :=
        integrableOn_exp_mul_Ioi (by norm_num) 1
      refine hexp.mono' ?_ ?_
      · exact ((ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun s hs =>
          (Real.sqrt_pos.mpr (lt_trans zero_lt_one hs)).ne').mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_one_mul]
        have hsr : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt (Set.mem_Ioi.mp hs).le
        exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hsr)
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]; exact h1.union h2
  -- Helper: `y ↦ e^y |Ai(α y)|` is integrable on `ℝ`
  have hAiα_int : Integrable (fun y : ℝ => Real.exp y * |Ai (α * y)|) volume := by
    have h := (integrable_exp_mul_abs_Ai (inv_pos.mpr hα_pos)).comp_mul_left' hα_pos.ne'
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Function.comp_def]
    congr 1; field_simp [hα_pos.ne']
  -- Product integrability on `ℝ × Ioi 0` for `(y, s) ↦ e^y * |Ai(α(y+s))| / √s`
  have hprod_abs : Integrable (Function.uncurry fun y s : ℝ =>
      Real.exp y * (|Ai (α * (y + s))| / Real.sqrt s)) (volume.prod (volume.restrict (Set.Ioi 0))) := by
    -- Change of variables `(y, s) ↦ (y + s, s)` preserves `volume.prod (volume.restrict (Ioi 0))`!
    have hprod0 : Integrable (Function.uncurry fun u s : ℝ =>
        (Real.exp u * |Ai (α * u)|) * ((Real.sqrt s)⁻¹ * Real.exp (-s)))
        (volume.prod (volume.restrict (Set.Ioi 0))) :=
      hAiα_int.mul_prod hgam_int
    -- Shear `(y, s) ↦ (y + s, s)` is a measure-preserving measurable equivalence!
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp
        measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
    have hmp : MeasurePreserving e
        (volume.prod (volume.restrict (Set.Ioi 0))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
      refine MeasurePreserving.mk e.measurable ?_
      ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply (hs.preimage e.measurable),
        Measure.prod_apply hs]
      have hswap1 : ∫⁻ x : ℝ, (volume.restrict (Set.Ioi 0)) (Prod.mk x ⁻¹' (e ⁻¹' s)) =
          ∫⁻ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' (e ⁻¹' s)) ∂(volume.restrict (Set.Ioi 0)) := by
        rw [← Measure.prod_apply (hs.preimage e.measurable), Measure.prod_apply_symm (hs.preimage e.measurable)]
      have hswap2 : ∫⁻ x : ℝ, (volume.restrict (Set.Ioi 0)) (Prod.mk x ⁻¹' s) =
          ∫⁻ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' s) ∂(volume.restrict (Set.Ioi 0)) := by
        rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs]
      rw [hswap1, hswap2]
      refine lintegral_congr fun y => ?_
      have hpre : (fun x : ℝ => (x, y)) ⁻¹' (e ⁻¹' s) =
          (fun x : ℝ => x + y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
      rw [hpre, measure_preimage_add_right volume y _]
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod0
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_def, Function.uncurry, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have hexp : Real.exp (p.1 + p.2) * Real.exp (-p.2) = Real.exp p.1 := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (p.1 + p.2) * |Ai (α * (p.1 + p.2))| * ((Real.sqrt p.2)⁻¹ * Real.exp (-p.2))
          = (Real.exp (p.1 + p.2) * Real.exp (-p.2)) * (|Ai (α * (p.1 + p.2))| * (Real.sqrt p.2)⁻¹) := by ring
      _ = Real.exp p.1 * (|Ai (α * (p.1 + p.2))| / Real.sqrt p.2) := by rw [hexp, div_eq_mul_inv]
  -- Continuity and integrability of `f₁` and `f₂`
  have hf1_cont : Continuous f₁ := by
    have hAi : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.mul (hAi.pow 2))
  have hf1_int : Integrable f₁ volume := by
    have h := integrable_cexp_mul_Ai_mul_Ai (w := (1 : ℂ)) (by norm_num) 0 0
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [f₁, sq, Complex.ofReal_exp]; ring
  have hf2_cont : Continuous f₂ := by
    -- `y ↦ ∫_{s>0} Ai(α(y+s))/√s ds` is continuous by dominated convergence!
    have hAi_c : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
    have hI_cont : Continuous (fun y : ℝ => ∫ s in Set.Ioi (0 : ℝ), Ai (α * (y + s)) / Real.sqrt s) := by
      rw [continuous_iff_continuousAt]
      intro y0
      -- On `|y - y0| ≤ 1`, `|Ai(α(y+s))| / √s ≤ C * exp(-s) / √s`!
      obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
      let S0 : ℝ := max 1 (|y0| + 1 + 9 / α ^ 3)
      have hdom : IntegrableOn (fun s : ℝ =>
          ((M + 1) * Real.exp S0) * ((Real.sqrt s)⁻¹ * Real.exp (-s)))
          (Set.Ioi 0) volume := hgam_int.const_mul _
      apply MeasureTheory.continuousAt_of_dominated
        (bound := fun s => ((M + 1) * Real.exp S0) * ((Real.sqrt s)⁻¹ * Real.exp (-s)))
      · refine Filter.Eventually.of_forall fun y => ?_
        exact ((hAi_c.comp (continuous_const.mul (continuous_const.add continuous_id))).continuousOn.div
          Real.continuous_sqrt.continuousOn fun s hs => (Real.sqrt_pos.mpr hs).ne').aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [Metric.closedBall_mem_nhds y0 zero_lt_one] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hs), div_eq_mul_inv]
        have hy_bd : |y| ≤ |y0| + 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq] at hy
          linarith [abs_sub_abs_le_abs_sub y y0]
        by_cases hs0 : s ≤ S0
        · have he1 : 1 ≤ Real.exp (S0 - s) := Real.one_le_exp (by linarith)
          have h1 : |Ai (α * (y + s))| ≤ M * Real.exp S0 * Real.exp (-s) := by
            have : Real.exp S0 * Real.exp (-s) = Real.exp (S0 - s) := by rw [← Real.exp_add]; congr 1
            rw [mul_assoc, this]
            exact le_trans (hAi _) (by nlinarith)
          have hpos_f : 0 < (Real.sqrt s)⁻¹ * Real.exp (-s) :=
            mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (Real.exp_pos (-s))
          have hpos_e : 0 < Real.exp S0 := Real.exp_pos S0
          calc
            |Ai (α * (y + s))| * (Real.sqrt s)⁻¹
                ≤ (M * Real.exp S0 * Real.exp (-s)) * (Real.sqrt s)⁻¹ :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (M * Real.exp S0) * ((Real.sqrt s)⁻¹ * Real.exp (-s)) := by ring
            _ ≤ ((M + 1) * Real.exp S0) * ((Real.sqrt s)⁻¹ * Real.exp (-s)) := by
                  exact mul_le_mul_of_nonneg_right (by linarith) hpos_f.le
        · push_neg at hs0
          have hys : 9 / α ^ 3 ≤ y + s := by
            have : |y0| + 1 + 9 / α ^ 3 ≤ S0 := le_max_right _ _
            linarith [(abs_le.mp hy_bd).1]
          have hα_ge1 : 1 ≤ α := by
            unfold α; exact Real.one_le_rpow (by norm_num) (by norm_num)
          have harg_ge1 : 1 ≤ α * (y + s) := by
            have h9 : 1 ≤ 9 / α ^ 2 := by
              have : α ^ 2 ≤ 4 := by nlinarith [hα3, hα_ge1]
              rw [le_div_iff₀ (sq_pos_of_pos hα_pos)]; nlinarith
            have h1 : 9 / α ^ 2 = α * (9 / α ^ 3) := by field_simp [hα_pos.ne']
            nlinarith [mul_le_mul_of_nonneg_left hys hα_pos.le]
          have hsup := abs_Ai_le_exp_of_one_le harg_ge1
          have hsr_ge : 3 / α ≤ Real.sqrt (α * (y + s)) := by
            have hsq : (3 / α) ^ 2 ≤ α * (y + s) := by
              have : (3 / α) ^ 2 = α * (9 / α ^ 3) := by field_simp [hα_pos.ne']; ring
              rw [this]; exact mul_le_mul_of_nonneg_left hys hα_pos.le
            calc 3 / α = Real.sqrt ((3 / α) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt (α * (y + s)) := Real.sqrt_le_sqrt hsq
          have hexp_le : |Ai (α * (y + s))| ≤ Real.exp S0 * Real.exp (-s) := by
            have h2 : -(2 / 3 : ℝ) * (α * (y + s)) * Real.sqrt (α * (y + s)) ≤ -2 * (y + s) := by
              have hm := mul_le_mul_of_nonneg_left hsr_ge (by positivity : 0 ≤ (2 / 3 : ℝ) * (α * (y + s)))
              have hsimp : (2 / 3 : ℝ) * (α * (y + s)) * (3 / α) = 2 * (y + s) := by field_simp [hα_pos.ne']
              linarith
            have h3 : -2 * (y + s) ≤ S0 + (-s) := by
              have : |y0| + 1 + 9 / α ^ 3 ≤ S0 := le_max_right _ _
              have : -y ≤ |y0| + 1 := by linarith [(abs_le.mp hy_bd).1]
              have : 0 ≤ 9 / α ^ 3 := by positivity
              linarith
            rw [← Real.exp_add]
            exact le_trans hsup (Real.exp_le_exp.mpr (le_trans h2 h3))
          have hpos_f : 0 < (Real.sqrt s)⁻¹ * Real.exp (-s) :=
            mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (Real.exp_pos (-s))
          have hpos_e : 0 < Real.exp S0 := Real.exp_pos S0
          calc
            |Ai (α * (y + s))| * (Real.sqrt s)⁻¹
                ≤ (Real.exp S0 * Real.exp (-s)) * (Real.sqrt s)⁻¹ :=
                  mul_le_mul_of_nonneg_right hexp_le (by positivity)
            _ = Real.exp S0 * ((Real.sqrt s)⁻¹ * Real.exp (-s)) := by ring
            _ ≤ ((M + 1) * Real.exp S0) * ((Real.sqrt s)⁻¹ * Real.exp (-s)) := by
                  exact mul_le_mul_of_nonneg_right (by nlinarith) hpos_f.le
      · exact hdom
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact ((hAi_c.comp (continuous_const.mul (continuous_id.add continuous_const))).div_const _).continuousAt
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.mul (continuous_const.mul hI_cont))
  have hf2_int : Integrable f₂ volume := by
    have h1 := hprod_abs.integral_prod_left
    refine (h1.const_mul (α / (2 * Real.pi))).mono' hf2_cont.aestronglyMeasurable ?_
    filter_upwards with y
    dsimp only [f₂]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y), abs_mul,
      abs_of_pos (by positivity : 0 < α / (2 * Real.pi))]
    have htri : |∫ s in Set.Ioi (0 : ℝ), Ai (α * (y + s)) / Real.sqrt s| ≤
        ∫ s in Set.Ioi (0 : ℝ), |Ai (α * (y + s)) / Real.sqrt s| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi 0))
        (fun s : ℝ => Ai (α * (y + s)) / Real.sqrt s)
    calc
      Real.exp y * (α / (2 * Real.pi) * |∫ s in Set.Ioi (0 : ℝ), Ai (α * (y + s)) / Real.sqrt s|)
          ≤ Real.exp y * (α / (2 * Real.pi) * ∫ s in Set.Ioi (0 : ℝ), |Ai (α * (y + s)) / Real.sqrt s|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (Real.exp_pos _).le
      _ = α / (2 * Real.pi) * ∫ s in Set.Ioi (0 : ℝ), Real.exp y * (|Ai (α * (y + s))| / Real.sqrt s) := by
            rw [mul_left_comm, ← integral_const_mul]
            congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
            rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hs)]
  -- Compute `𝓕 f₁ ξ = 𝓕 f₂ ξ` for EVERY `ξ : ℝ`!
  have hf_eq : 𝓕 f₁ = 𝓕 f₂ := by
    ext ξ
    let w : ℂ := 1 - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hw_re : 0 < w.re := by unfold w; simp
    -- LHS: `𝓕 f₁ ξ = (2 √(π w))⁻¹ exp(w^3 / 12)` by `airy_sq_laplace`
    have hL : 𝓕 f₁ ξ = (1 / (2 * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ))) * Complex.exp (w ^ 3 / 12) := by
      rw [Real.fourier_eq']
      have hcongr : ∫ y : ℝ, Complex.exp ((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) • f₁ y =
          ∫ y : ℝ, Complex.exp (w * (y : ℂ)) * (Ai (y + 0) : ℂ) * (Ai (y + 0) : ℂ) := by
        congr 1; ext y
        simp only [f₁, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          RCLike.re_to_real, add_zero]
        have hexp : Complex.exp ((-2 * Real.pi * (ξ * y) : ℝ) * Complex.I) * ((Real.exp y : ℝ) : ℂ) =
            Complex.exp (w * (y : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; unfold w; push_cast; ring
        calc
          Complex.exp ((-2 * Real.pi * (ξ * y) : ℝ) * Complex.I) * ((Real.exp y * Ai y ^ 2 : ℝ) : ℂ)
              = (Complex.exp ((-2 * Real.pi * (ξ * y) : ℝ) * Complex.I) * ((Real.exp y : ℝ) : ℂ)) *
                  (Ai y : ℂ) * (Ai y : ℂ) := by push_cast; ring
          _ = Complex.exp (w * (y : ℂ)) * (Ai y : ℂ) * (Ai y : ℂ) := by rw [hexp]
      rw [hcongr, airy_sq_laplace 0 0 hw_re]
      simp
    -- RHS: `𝓕 f₂ ξ = (2 √(π w))⁻¹ exp(w^3 / 12)` by Fubini!
    have hR : 𝓕 f₂ ξ = (1 / (2 * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ))) * Complex.exp (w ^ 3 / 12) := by
      rw [Real.fourier_eq']
      have hprod_c : Integrable (Function.uncurry fun y s : ℝ =>
          Complex.exp (w * (y : ℂ)) * ((Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ)))
          (volume.prod (volume.restrict (Set.Ioi 0))) := by
        refine hprod_abs.mono' ?_ ?_
        · have hAi_c : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
          have hcont : ContinuousOn (fun p : ℝ × ℝ =>
              Complex.exp (w * (p.1 : ℂ)) * ((Ai (α * (p.1 + p.2)) : ℂ) / (Real.sqrt p.2 : ℂ)))
              (Set.univ ×ˢ Set.Ioi 0) := by
            refine ContinuousOn.mul
              (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
              (ContinuousOn.div
                (Complex.continuous_ofReal.comp (hAi_c.comp (continuous_const.mul (continuous_fst.add continuous_snd)))).continuousOn
                (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_snd)).continuousOn
                fun p hp => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp.2).ne')
          have hmeas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
            (MeasurableSet.univ (α := ℝ)).prod measurableSet_Ioi
          have h1 := hcont.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) hmeas
          have hprod_eq : ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
              ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
              (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
            rw [← Measure.prod_restrict, Measure.restrict_univ]
          rw [← hprod_eq]
          exact h1
        · filter_upwards [Measure.quasiMeasurePreserving_snd (α := ℝ) (β := ℝ)
            (μ := (volume : Measure ℝ)) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
            |>.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
          dsimp only [Function.uncurry]
          rw [norm_mul, Complex.norm_exp, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hp)]
          have hre : (w * (p.1 : ℂ)).re = p.1 := by unfold w; simp
          rw [hre]
      have hrew : ∫ y : ℝ, Complex.exp ((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) • f₂ y =
          ((α / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ y : ℝ, ∫ s in Set.Ioi (0 : ℝ),
              Complex.exp (w * (y : ℂ)) * ((Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ)) := by
        rw [← integral_const_mul]
        congr 1; ext y
        simp only [f₂, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        have hcast_int : ((∫ s in Set.Ioi (0 : ℝ), Ai (α * (y + s)) / Real.sqrt s : ℝ) : ℂ) =
            ∫ s in Set.Ioi (0 : ℝ), (Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ) := by
          have hfn : (fun s : ℝ => (Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ)) =
              fun s => ((Ai (α * (y + s)) / Real.sqrt s : ℝ) : ℂ) := by ext s; push_cast; rfl
          rw [hfn]; exact integral_ofReal.symm
        have hexp : Complex.exp (((-2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * ((Real.exp y : ℝ) : ℂ) =
            Complex.exp (w * (y : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; unfold w; push_cast; ring
        have hf2_cast : ((Real.exp y * ((α / (2 * Real.pi)) *
            ∫ s in Set.Ioi (0 : ℝ), Ai (α * (y + s)) / Real.sqrt s) : ℝ) : ℂ) =
            ((Real.exp y : ℝ) : ℂ) * (((α / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ s in Set.Ioi (0 : ℝ), (Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ)) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul, hcast_int]
        rw [hf2_cast]
        have hpull : Complex.exp (((-2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) *
            (((Real.exp y : ℝ) : ℂ) * (((α / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ s in Set.Ioi (0 : ℝ), (Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ))) =
            ((α / (2 * Real.pi) : ℝ) : ℂ) *
              ((Complex.exp (((-2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * ((Real.exp y : ℝ) : ℂ)) *
                ∫ s in Set.Ioi (0 : ℝ), (Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ)) := by ring
        rw [hpull, hexp, ← integral_const_mul]
      rw [hrew, MeasureTheory.integral_integral_swap hprod_c]
      -- For each `s > 0`, shift `y ↦ y - s` and scale `z = α y`!
      have hinner : ∀ s ∈ Set.Ioi (0 : ℝ),
          ∫ y : ℝ, Complex.exp (w * (y : ℂ)) * ((Ai (α * (y + s)) : ℂ) / (Real.sqrt s : ℂ)) =
            ((α : ℂ)⁻¹ * Complex.exp (w ^ 3 / 12)) * ((Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ))) := by
        intro s _
        rw [← integral_sub_right_eq_self _ s]
        have h1 : ∫ y : ℝ, Complex.exp (w * ((y - s : ℝ) : ℂ)) * ((Ai (α * (y - s + s)) : ℂ) / (Real.sqrt s : ℂ)) =
            ((Real.sqrt s : ℂ)⁻¹ * Complex.exp (-w * (s : ℂ))) *
              ∫ y : ℝ, Complex.exp (w * (y : ℂ)) * (Ai (α * y) : ℂ) := by
          rw [← integral_const_mul]
          congr 1; ext y
          rw [sub_add_cancel]
          have hexp : Complex.exp (w * ((y - s : ℝ) : ℂ)) =
              Complex.exp (-w * (s : ℂ)) * Complex.exp (w * (y : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
        rw [h1]
        -- Scale `z = α y` (`y = z / α`)
        have hscale : ∫ y : ℝ, Complex.exp (w * (y : ℂ)) * (Ai (α * y) : ℂ) =
            (α : ℂ)⁻¹ * ∫ z : ℝ, Complex.exp ((w / (α : ℂ)) * (z : ℂ)) * (Ai z : ℂ) := by
          have hcomp := Measure.integral_comp_mul_left
            (fun z : ℝ => Complex.exp ((w / (α : ℂ)) * (z : ℂ)) * (Ai z : ℂ)) α
          have hα_abs : |α⁻¹| = α⁻¹ := abs_of_pos (inv_pos.mpr hα_pos)
          simp only [hα_abs, Complex.real_smul, Complex.ofReal_inv] at hcomp
          rw [← hcomp]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
          have harg : w * (y : ℂ) = (w / (α : ℂ)) * ((α * y : ℝ) : ℂ) := by
            push_cast; field_simp [hα_ne]
          rw [harg]
        rw [hscale, integral_cexp_mul_Ai (by
          have : (w / (α : ℂ)).re = w.re / α := by
            rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
          rw [this]; positivity)]
        have hcube : (w / (α : ℂ)) ^ 3 / 3 = w ^ 3 / 12 := by
          have hα3c : (α : ℂ) ^ 3 = 4 := by exact_mod_cast hα3
          rw [div_pow, hα3c]; ring
        rw [hcube]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
        integral_inv_sqrt_mul_cexp hw_re]
      -- Simplify `(α / (2π)) * (α⁻¹ * exp(w^3/12)) * (π / w)^{1/2} = (2 (π w)^{1/2})⁻¹ * exp(w^3/12)`!
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hw_ne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
      have hcpow_id : ((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) / (Real.pi : ℂ) =
          1 / ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ) := by
        have hmul_cpow : ((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
          have harg1 : |((Real.pi : ℂ) / w).arg| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by
              rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                Complex.inv_re]
              exact mul_pos Real.pi_pos (div_pos hw_re (Complex.normSq_pos.mpr hw_ne))))
          have harg2 : |((Real.pi : ℂ) * w).arg| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              exact mul_pos Real.pi_pos hw_re))
          rw [Complex.cpow_def_of_ne_zero (div_ne_zero hpi_ne hw_ne),
            Complex.cpow_def_of_ne_zero (mul_ne_zero hpi_ne hw_ne), ← Complex.exp_add, ← add_mul]
          have hlog_add : Complex.log ((Real.pi : ℂ) / w) + Complex.log ((Real.pi : ℂ) * w) =
              Complex.log (((Real.pi : ℂ) / w) * ((Real.pi : ℂ) * w)) :=
            (Complex.log_mul (div_ne_zero hpi_ne hw_ne) (mul_ne_zero hpi_ne hw_ne)
              ⟨by linarith [(abs_lt.mp harg1).1, (abs_lt.mp harg2).1],
               by linarith [(abs_lt.mp harg1).2, (abs_lt.mp harg2).2]⟩).symm
          rw [hlog_add]
          have hprod : ((Real.pi : ℂ) / w) * ((Real.pi : ℂ) * w) = ((Real.pi ^ 2 : ℝ) : ℂ) := by
            push_cast; field_simp [hw_ne]
          rw [hprod, ← Complex.ofReal_log (sq_nonneg Real.pi), Real.log_pow]
          have h2 : (((2 : ℕ) * Real.log Real.pi : ℝ) : ℂ) * (1 / 2 : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) := by
            push_cast; ring
          rw [h2, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
        have hpiz_ne : ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hpi_ne hw_ne)]; exact Complex.exp_ne_zero _
        rw [div_eq_div_iff hpi_ne hpiz_ne, one_mul, hmul_cpow]
      calc
        ((α / (2 * Real.pi) : ℝ) : ℂ) * ((α : ℂ)⁻¹ * Complex.exp (w ^ 3 / 12) * ((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ))
            = (1 / 2) * (((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) / (Real.pi : ℂ)) * Complex.exp (w ^ 3 / 12) := by
              push_cast; field_simp [hα_ne, hpi_ne]
        _ = (1 / 2) * (1 / ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ)) * Complex.exp (w ^ 3 / 12) := by rw [hcpow_id]
        _ = (1 / (2 * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ))) * Complex.exp (w ^ 3 / 12) := by ring
    rw [hL, hR]
  -- Integrability of `𝓕 f₁` (and hence `𝓕 f₂`): `‖𝓕 f₁ ξ‖ ≤ (2 √π)⁻¹ exp(1/12 - π^2 ξ^2)`!
  have hFf1_int : Integrable (𝓕 f₁) volume := by
    have hgauss : Integrable (fun ξ : ℝ => (1 / (2 * Real.sqrt Real.pi)) * Real.exp (1 / 12) *
        Real.exp (-(Real.pi ^ 2) * ξ ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (sq_pos_of_pos Real.pi_pos)).const_mul _
    refine hgauss.mono' ?_ ?_
    · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf1_int).aestronglyMeasurable
    · filter_upwards with ξ
      let w : ℂ := 1 - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
      have hw_re : 0 < w.re := by unfold w; simp
      have hL : 𝓕 f₁ ξ = (1 / (2 * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ))) * Complex.exp (w ^ 3 / 12) := by
        rw [Real.fourier_eq']
        have hcongr : ∫ y : ℝ, Complex.exp ((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) • f₁ y =
            ∫ y : ℝ, Complex.exp (w * (y : ℂ)) * (Ai (y + 0) : ℂ) * (Ai (y + 0) : ℂ) := by
          congr 1; ext y
          simp only [f₁, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
            RCLike.re_to_real, add_zero]
          have hexp : Complex.exp ((-2 * Real.pi * (ξ * y) : ℝ) * Complex.I) * ((Real.exp y : ℝ) : ℂ) =
              Complex.exp (w * (y : ℂ)) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; unfold w; push_cast; ring
          calc
            Complex.exp ((-2 * Real.pi * (ξ * y) : ℝ) * Complex.I) * ((Real.exp y * Ai y ^ 2 : ℝ) : ℂ)
                = (Complex.exp ((-2 * Real.pi * (ξ * y) : ℝ) * Complex.I) * ((Real.exp y : ℝ) : ℂ)) *
                    (Ai y : ℂ) * (Ai y : ℂ) := by push_cast; ring
            _ = Complex.exp (w * (y : ℂ)) * (Ai y : ℂ) * (Ai y : ℂ) := by rw [hexp]
        rw [hcongr, airy_sq_laplace 0 0 hw_re]; simp
      rw [hL, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      have hre3 : (w ^ 3 / 12).re = 1 / 12 - Real.pi ^ 2 * ξ ^ 2 := by
        unfold w
        have h3 : (1 - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 3 =
            ((1 - 12 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) +
              ((8 * Real.pi ^ 3 * ξ ^ 3 - 6 * Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring
        rw [h3, div_eq_mul_inv, show (12 : ℂ)⁻¹ = ((12⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        ring
      have hnorm_w : Real.sqrt Real.pi ≤ ‖((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ)‖ := by
        have hw_ne : (Real.pi : ℂ) * w ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp [w] at this
        rw [Complex.norm_cpow_of_ne_zero hw_ne]
        have h12_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        have h12_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
        rw [h12_re, h12_im, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]
        apply Real.sqrt_le_sqrt
        have hre_le : Real.pi ≤ ((Real.pi : ℂ) * w).re := by simp [w]
        exact le_trans hre_le (Complex.re_le_norm _)
      rw [hre3, show 1 / 12 - Real.pi ^ 2 * ξ ^ 2 = 1 / 12 + -(Real.pi ^ 2) * ξ ^ 2 by ring, Real.exp_add]
      have hdiv : 1 / (2 * ‖((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ)‖) ≤ 1 / (2 * Real.sqrt Real.pi) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hm := mul_le_mul_of_nonneg_right hdiv
        (mul_nonneg (Real.exp_pos (1 / 12 : ℝ)).le (Real.exp_pos (-(Real.pi ^ 2) * ξ ^ 2)).le)
      linarith
  have hFf2_int : Integrable (𝓕 f₂) volume := hf_eq ▸ hFf1_int
  -- By Fourier inversion: `f₁ = 𝓕⁻ (𝓕 f₁) = 𝓕⁻ (𝓕 f₂) = f₂`!
  have hinv1 := hf1_cont.fourierInv_fourier_eq hf1_int hFf1_int
  have hinv2 := hf2_cont.fourierInv_fourier_eq hf2_int hFf2_int
  have hEq : f₁ = f₂ := by rw [← hinv1, hf_eq, hinv2]
  have hAt := congrFun hEq x
  simp only [f₁, f₂, Complex.ofReal_inj] at hAt
  exact mul_left_cancel₀ (Real.exp_pos x).ne' hAt

/-! ### Positivity of `Ai(x)` on `[0, ∞)` -/

/-- `Ai(x) > 0` for all `x ≥ 0`. -/
theorem Ai_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < Ai x := by
  -- Step 1: `Ai` has no zero on `[0, ∞)`.
  have hno_zero : ∀ x0 : ℝ, 0 ≤ x0 → Ai x0 ≠ 0 := by
    intro x0 hx0 hAi0
    -- Energy identity: `d/dt (Ai(t) Ai'(t)) = Ai'(t)^2 + t Ai(t)^2 ≥ 0` on `[x0, ∞)`.
    -- First show `Ai(t) Ai'(t) → 0` as `t → +∞`? Even simpler: `Ai(t) * Ai'(t)` is increasing on `[x0, ∞)`!
    -- If `Ai'(x0) = 0`, then `Ai` is identically 0 by ODE uniqueness (`AiC` analytic + derivatives at `x0` all 0).
    -- Wait: if `Ai(x0) = 0` and `Ai'(x0) ≠ 0`, then `Ai(t) * Ai'(t)` is strictly increasing on `(x0, ∞)`,
    -- so for `t > x0`, `Ai(t) * Ai'(t) > 0`, which implies `Ai(t)^2` is strictly increasing on `[x0, ∞)`,
    -- contradicting `Ai(t) → 0` as `t → +∞`!!
    have hprod_mono : MonotoneOn (fun t => Ai t * Ai' t) (Set.Ici x0) := by
      have hAi_c : Continuous Ai := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Ai t).continuousAt
      have hAi'_c : Continuous Ai' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Ai' t).continuousAt
      apply monotoneOn_of_deriv_nonneg (convex_Ici x0)
      · exact (hAi_c.mul hAi'_c).continuousOn
      · intro t _
        exact ((hasDerivAt_Ai t).mul (hasDerivAt_Ai' t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd : deriv (fun u => Ai u * Ai' u) t = Ai' t * Ai' t + Ai t * (t * Ai t) :=
          ((hasDerivAt_Ai t).mul (hasDerivAt_Ai' t)).deriv
        rw [hd]
        have ht0 : 0 ≤ t := le_trans hx0 ht.le
        nlinarith [sq_nonneg (Ai' t), sq_nonneg (Ai t)]
    -- Thus for all `t ≥ x0`, `0 = Ai x0 * Ai' x0 ≤ Ai t * Ai' t`, so `d/dt (Ai(t)^2) = 2 Ai(t) Ai'(t) ≥ 0`!
    have hsq_mono : MonotoneOn (fun t => Ai t ^ 2) (Set.Ici x0) := by
      have hAi_c : Continuous Ai := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Ai t).continuousAt
      apply monotoneOn_of_deriv_nonneg (convex_Ici x0)
      · exact (hAi_c.pow 2).continuousOn
      · intro t _
        exact ((hasDerivAt_Ai t).pow 2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd : deriv (fun u => Ai u ^ 2) t = 2 * Ai t ^ 1 * Ai' t :=
          ((hasDerivAt_Ai t).pow 2).deriv
        rw [hd]
        have hge := hprod_mono Set.self_mem_Ici (Set.mem_Ici.mpr (le_of_lt ht)) (le_of_lt ht)
        dsimp only at hge
        rw [hAi0, zero_mul] at hge
        linarith
    -- Since `Ai(t) → 0` as `t → +∞` (by `abs_Ai_le_superexp`), `Ai(t)^2 = 0` for all `t ≥ x0`!
    have hAi_zero_on : ∀ t ≥ x0, Ai t = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < Ai t ^ 2 := sq_pos_of_ne_zero hne
      -- Choose `T > max t 1` so large that `|Ai T| < |Ai t|`
      have hlim : Tendsto (fun u : ℝ => Ai u ^ 2) atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun u => Real.exp (-(2 / 3 : ℝ) * u)) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsup := abs_Ai_le_exp_of_one_le hu
          have hsr1 : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
          have habs : |Ai u| ≤ Real.exp (-(1 / 3 : ℝ) * u) :=
            le_trans hsup (Real.exp_le_exp.mpr (by nlinarith))
          have hsq2 : Ai u ^ 2 ≤ Real.exp (-(1 / 3 : ℝ) * u) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc
            Ai u ^ 2 ≤ Real.exp (-(1 / 3 : ℝ) * u) ^ 2 := hsq2
            _ = Real.exp (-(2 / 3 : ℝ) * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
        · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(2 / 3 : ℝ) < 0))
      have hev := hlim.eventually (Iio_mem_nhds hpos)
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
      let u := max T t
      have hu_ge_t : t ≤ u := le_max_right _ _
      have hu_ge_T : T ≤ u := le_max_left _ _
      have h1 : Ai t ^ 2 ≤ Ai u ^ 2 := hsq_mono ht (le_trans ht hu_ge_t) hu_ge_t
      have h2 : Ai u ^ 2 < Ai t ^ 2 := hT u hu_ge_T
      linarith
    -- Now `AiC` vanishes on `[x0, ∞)`, hence `AiC ≡ 0` on `ℂ` by the identity theorem!
    have hAiC_zero : ∀ z : ℂ, AiC z = 0 := by
      have hfreq : ∃ᶠ z in nhdsWithin ((x0 + 1 : ℝ) : ℂ) {((x0 + 1 : ℝ) : ℂ)}ᶜ, AiC z = (0 : ℂ) := by
        rw [Filter.frequently_iff]
        intro s hs
        rw [mem_nhdsWithin] at hs
        obtain ⟨t, ht_open, h1t, hsub⟩ := hs
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht_open _ h1t
        refine ⟨((x0 + 1 + ε / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Complex.dist_eq]
          have hsub1 : ((x0 + 1 + ε / 2 : ℝ) : ℂ) - ((x0 + 1 : ℝ) : ℂ) = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hsub1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
        · intro heq; have hre := congrArg Complex.re heq; simp at hre; linarith
        · rw [← ofReal_Ai, hAi_zero_on (x0 + 1 + ε / 2) (by linarith), Complex.ofReal_zero]
      have hAn : AnalyticOnNhd ℂ AiC Set.univ := differentiable_AiC.differentiableOn.analyticOnNhd isOpen_univ
      have hEq := hAn.eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const isPreconnected_univ (Set.mem_univ _) hfreq
      exact fun z => hEq (Set.mem_univ z)
    -- Contradicts `∫ e^τ Ai(τ) dτ = exp(1/3) ≠ 0`!
    have hlap := integral_cexp_mul_Ai (w := (1 : ℂ)) (by norm_num)
    have hzero : ∫ τ : ℝ, Complex.exp ((1 : ℂ) * (τ : ℂ)) * (Ai τ : ℂ) = 0 := by
      have hAi0' : ∀ τ : ℝ, (Ai τ : ℂ) = 0 := fun τ => by rw [ofReal_Ai, hAiC_zero]
      simp [hAi0']
    rw [hzero] at hlap
    exact Complex.exp_ne_zero _ hlap.symm
  -- Step 2: `Ai` is positive at some `x1 ≥ 0` (since `∫ e^{w τ} Ai(τ) dτ = e^{w^3/3} → ∞` while `∫_{-∞}^0 ≤ M/w`)
  have hex_pos : ∃ x1 ≥ 0, 0 < Ai x1 := by
    by_contra hall
    push_neg at hall
    obtain ⟨M, hM, hAi⟩ := exists_bound_abs_Ai
    -- Take `w = M + 2` (so `w > 0` and `e^{w^3/3} > M / w`)
    let w : ℝ := M + 2
    have hw : 0 < w := by positivity
    have hlap := integral_cexp_mul_Ai (w := (w : ℂ)) (by simpa using hw)
    have hlap_re := congrArg Complex.re hlap
    have hlhs_re : (∫ τ : ℝ, Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai τ : ℂ)).re =
        ∫ τ : ℝ, Real.exp (w * τ) * Ai τ := by
      have hfn : (fun τ : ℝ => Complex.exp ((w : ℂ) * (τ : ℂ)) * (Ai τ : ℂ)) =
          fun τ : ℝ => ((Real.exp (w * τ) * Ai τ : ℝ) : ℂ) := by
        ext τ; rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
      rw [hfn, show (∫ τ : ℝ, ((Real.exp (w * τ) * Ai τ : ℝ) : ℂ)) =
          ((∫ τ : ℝ, Real.exp (w * τ) * Ai τ : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]
    have hrhs_re : (Complex.exp ((w : ℂ) ^ 3 / 3)).re = Real.exp (w ^ 3 / 3) := by
      have : (w : ℂ) ^ 3 / 3 = ((w ^ 3 / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hlhs_re, hrhs_re] at hlap_re
    -- Upper bound `∫_{-∞}^∞ e^{w τ} Ai(τ) dτ ≤ ∫_{-∞}^0 e^{w τ} M dτ = M / w`!
    have hint_real : Integrable (fun τ : ℝ => Real.exp (w * τ) * Ai τ) volume := by
      refine (integrable_exp_mul_abs_Ai hw).mono' ?_ ?_
      · have hcont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont).aestronglyMeasurable
      · filter_upwards with τ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [← integral_add_compl measurableSet_Iic hint_real] at hlap_re
    have hpos_part : ∫ τ in (Set.Iic (0 : ℝ))ᶜ, Real.exp (w * τ) * Ai τ ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with τ hτ
      rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hτ
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hall τ hτ.le)
    have hneg_part : ∫ τ in Set.Iic (0 : ℝ), Real.exp (w * τ) * Ai τ ≤ M / w := by
      have hdom : IntegrableOn (fun τ : ℝ => M * Real.exp (w * τ)) (Set.Iic 0) volume :=
        (integrableOn_exp_mul_Iic hw 0).const_mul M
      have hle := setIntegral_mono_on hint_real.integrableOn hdom measurableSet_Iic fun τ _ => by
        have h1 : Ai τ ≤ M := le_trans (le_abs_self _) (hAi τ)
        nlinarith [Real.exp_pos (w * τ)]
      rw [integral_const_mul, integral_exp_mul_Iic hw 0, mul_zero, Real.exp_zero, mul_one_div] at hle
      exact hle
    have hMw : M / w < Real.exp (w ^ 3 / 3) := by
      have h1 : M / w ≤ 1 := (div_le_one hw).mpr (by unfold w; linarith)
      have h2 : 1 < Real.exp (w ^ 3 / 3) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    linarith
  -- Step 3: Intermediate value theorem on `[0, ∞)` gives `Ai x > 0` for all `x ≥ 0`!
  obtain ⟨x1, hx1, hpos1⟩ := hex_pos
  by_contra hle
  push_neg at hle
  have hneg : Ai x < 0 := lt_of_le_of_ne hle (hno_zero x hx)
  have hAi_c : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
  by_cases hxx1 : x ≤ x1
  · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hxx1 hAi_c.continuousOn ⟨hneg.le, hpos1.le⟩
    exact hno_zero c (le_trans hx hc_mem.1) hc0
  · push_neg at hxx1
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hxx1.le hAi_c.continuousOn ⟨hneg.le, hpos1.le⟩
    exact hno_zero c (le_trans hx1 hc_mem.1) hc0

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
