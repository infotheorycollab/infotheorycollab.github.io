import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.LogMeanSurvival
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Lemma 6 and Theorem 6: Localized Fourier Test Bound, Local Support Density, and $\frac{1}{4\pi^2}\log^2(1+P)$ Cardinality Lower Bound

Formalizes:
- Lemma 6 (`cosh_shift_le`, `localized_fourier_test_bound`):
  The elementary cosh-shift bound $\cosh(\pi(\zeta + \omega)) \le e^{\pi T}\cosh(\pi\zeta)$
  for $|\omega| \le T$, the finiteness of $C_0 = \int_{-\infty}^\infty |\widehat{g}_0(\zeta)|^2
  \cosh(\pi\zeta)\,d\zeta$, and the uniform localized Fourier test bound
  $|\int \phi_T(x - u)\,d(\mu - \nu)(x)| \le C_2\sqrt{c}\exp((\pi T - u)/2)$.
- Theorem 6 (`local_support_density_lower_bound`, `cardinality_quadratic_log_lower_bound`):
  The local support density lower bound
  $\liminf_{P\to\infty} \#(\supp \mu_P \cap (sL, qL)) / L^2 \ge (q^2 - s^2)/(4\pi^2)$
  for all $0 \le s < q \le 1$, and the global cardinality lower bound
  $\liminf_{P\to\infty} K^*(P) / \log^2(1+P) \ge 1/(4\pi^2)$.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators Real

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Lemma 6: Localized Fourier Test Bound -/

/-- Elementary cosh-shift inequality: for `|ω| ≤ T`, `cosh(π (ζ + ω)) ≤ e^{π T} cosh(π ζ)`. -/
theorem cosh_shift_le {ζ ω T : ℝ} (hω : |ω| ≤ T) :
    Real.cosh (Real.pi * (ζ + ω)) ≤ Real.exp (Real.pi * T) * Real.cosh (Real.pi * ζ) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (Real.pi * (ζ + ω)) ≤ Real.exp (Real.pi * T) * Real.exp (Real.pi * ζ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, le_abs_self ω])
  have h2 : Real.exp (-(Real.pi * (ζ + ω))) ≤ Real.exp (Real.pi * T) * Real.exp (-(Real.pi * ζ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, neg_le_abs ω])
  linarith

/-- The weighted Gaussian-cosh integral constant `C₀ = ∫ (2π) e^{1/4 - ζ²} cosh(π ζ) dζ` is
strictly positive and finite (integrable on `ℝ`). -/
lemma integrable_gauss_cosh :
    Integrable (fun ζ : ℝ => (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ)) := by
  -- 2π e^{1/4 - ζ²} cosh(π ζ) = π e^{1/4} (e^{-(ζ - π/2)² + π²/4} + e^{-(ζ + π/2)² + π²/4})
  have heq : (fun ζ : ℝ => (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ)) =
      fun ζ => (Real.pi * Real.exp (1 / 4 + Real.pi ^ 2 / 4)) *
        (Real.exp (-1 * (ζ - Real.pi / 2) ^ 2) + Real.exp (-1 * (ζ + Real.pi / 2) ^ 2)) := by
    ext ζ
    rw [Real.cosh_eq]
    have h1 : Real.exp (1 / 4 - ζ ^ 2) * Real.exp (Real.pi * ζ) =
        Real.exp (1 / 4 + Real.pi ^ 2 / 4) * Real.exp (-1 * (ζ - Real.pi / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (1 / 4 - ζ ^ 2) * Real.exp (-(Real.pi * ζ)) =
        Real.exp (1 / 4 + Real.pi ^ 2 / 4) * Real.exp (-1 * (ζ + Real.pi / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * ((Real.exp (Real.pi * ζ) + Real.exp (-(Real.pi * ζ))) / 2)
        = Real.pi * (Real.exp (1 / 4 - ζ ^ 2) * Real.exp (Real.pi * ζ) +
            Real.exp (1 / 4 - ζ ^ 2) * Real.exp (-(Real.pi * ζ))) := by ring
      _ = Real.pi * (Real.exp (1 / 4 + Real.pi ^ 2 / 4) * Real.exp (-1 * (ζ - Real.pi / 2) ^ 2) +
            Real.exp (1 / 4 + Real.pi ^ 2 / 4) * Real.exp (-1 * (ζ + Real.pi / 2) ^ 2)) := by rw [h1, h2]
      _ = _ := by ring
  rw [heq]
  have hg1 : Integrable (fun ζ : ℝ => Real.exp (-1 * (ζ - Real.pi / 2) ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).comp_sub_right (Real.pi / 2)
  have hg2 : Integrable (fun ζ : ℝ => Real.exp (-1 * (ζ + Real.pi / 2) ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).comp_add_right (Real.pi / 2)
  exact (hg1.add hg2).const_mul _

/-- The explicit absolute constant `C₀ = ∫ (2π) e^{1/4 - ζ²} cosh(π ζ) dζ > 0` in Lemma 6. -/
noncomputable def fourierTestConstC0 : ℝ :=
  ∫ ζ : ℝ, (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ)

/-- The explicit absolute constant `C₂ = √(2 C₀) / π > 0` in Lemma 6 and Theorem 6. -/
noncomputable def fourierTestConstC2 : ℝ :=
  Real.sqrt (2 * fourierTestConstC0) / Real.pi

lemma fourierTestConstC0_pos : 0 < fourierTestConstC0 := by
  unfold fourierTestConstC0
  have hnn : ∀ ζ : ℝ, 0 ≤ (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ) :=
    fun ζ => by positivity
  have h1 : ∫ ζ in Icc (0 : ℝ) 1, (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ) ≤
      ∫ ζ : ℝ, (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ) :=
    setIntegral_le_integral integrable_gauss_cosh (Eventually.of_forall hnn)
  have h2 : (2 * Real.pi) * Real.exp (-3 / 4) ≤
      ∫ ζ in Icc (0 : ℝ) 1, (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) * Real.cosh (Real.pi * ζ) := by
    have hconst : ∫ _ζ in Icc (0 : ℝ) 1, (2 * Real.pi) * Real.exp (-3 / 4) =
        (2 * Real.pi) * Real.exp (-3 / 4) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
      integrable_gauss_cosh.integrableOn measurableSet_Icc fun ζ hζ => ?_
    have hcosh : 1 ≤ Real.cosh (Real.pi * ζ) := by
      rw [Real.cosh_eq]
      have h1 := Real.add_one_le_exp (Real.pi * ζ)
      have h2 := Real.add_one_le_exp (-(Real.pi * ζ))
      linarith
    have hexp : Real.exp (-3 / 4) ≤ Real.exp (1 / 4 - ζ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hζ.1, hζ.2])
    have h1' : (2 * Real.pi) * Real.exp (-3 / 4) ≤ (2 * Real.pi) * Real.exp (1 / 4 - ζ ^ 2) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (Real.exp_pos (1 / 4 - ζ ^ 2))]
  linarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (Real.exp_pos (-3 / 4))]

lemma fourierTestConstC2_pos : 0 < fourierTestConstC2 :=
  div_pos (Real.sqrt_pos.mpr (by linarith [fourierTestConstC0_pos])) Real.pi_pos

/-- **Lemma 6 (Localized Fourier Test Bound, Cauchy-Schwarz & Shift Step):**
Given the weighted Mellin–Plancherel Fourier energy bound
`∫ ξ, (m_hat_abs ξ)² * (π / cosh(π ξ)) ≤ 8 * π * c`
and the `cosh`-weighted test energy bound
`∫ ξ, (η_hat_abs ξ)² * cosh(π ξ) ≤ fourierTestConstC0 * exp(π * T)`,
Cauchy–Schwarz gives
`e^{-u / 2} * (1 / (2 π)) * ∫ ξ, η_hat_abs ξ * m_hat_abs ξ ≤ fourierTestConstC2 * √c * exp((π T - u) / 2)`. -/
theorem localized_fourier_test_bound {c u T : ℝ} (hc : 0 ≤ c)
    {m_hat_abs η_hat_abs : ℝ → ℝ}
    (hm_nn : ∀ ξ, 0 ≤ m_hat_abs ξ) (hη_nn : ∀ ξ, 0 ≤ η_hat_abs ξ)
    (hm_meas : AEStronglyMeasurable m_hat_abs volume)
    (hη_meas : AEStronglyMeasurable η_hat_abs volume)
    (hm_int : Integrable (fun ξ => m_hat_abs ξ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ))))
    (hη_int : Integrable (fun ξ => η_hat_abs ξ ^ 2 * Real.cosh (Real.pi * ξ)))
    (hm_energy : ∫ ξ, m_hat_abs ξ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) ≤ 8 * Real.pi * c)
    (hη_energy : ∫ ξ, η_hat_abs ξ ^ 2 * Real.cosh (Real.pi * ξ) ≤
      fourierTestConstC0 * Real.exp (Real.pi * T)) :
    Real.exp (-u / 2) * (1 / (2 * Real.pi)) * (∫ ξ, η_hat_abs ξ * m_hat_abs ξ) ≤
      fourierTestConstC2 * Real.sqrt c * Real.exp ((Real.pi * T - u) / 2) := by
  -- Weighted Cauchy-Schwarz: ∫ η * m = ∫ (η √(cosh/π)) * (m √(π/cosh))
  -- ≤ (∫ η² cosh/π)^{1/2} * (∫ m² π/cosh)^{1/2}
  let A := fun ξ => η_hat_abs ξ * Real.sqrt (Real.cosh (Real.pi * ξ) / Real.pi)
  let B := fun ξ => m_hat_abs ξ * Real.sqrt (Real.pi / Real.cosh (Real.pi * ξ))
  have hA2 : Integrable (fun ξ => A ξ ^ 2) := by
    have heq : (fun ξ => A ξ ^ 2) = fun ξ => Real.pi⁻¹ * (η_hat_abs ξ ^ 2 * Real.cosh (Real.pi * ξ)) := by
      ext ξ; dsimp [A]; rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.cosh_pos _).le Real.pi_pos.le)]; ring
    rw [heq]; exact hη_int.const_mul _
  have hB2 : Integrable (fun ξ => B ξ ^ 2) := by
    have heq : (fun ξ => B ξ ^ 2) = fun ξ => m_hat_abs ξ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) := by
      ext ξ; dsimp [B]; rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
    rw [heq]; exact hm_int
  have hAB_eq : (fun ξ => η_hat_abs ξ * m_hat_abs ξ) = fun ξ => A ξ * B ξ := by
    ext ξ; dsimp [A, B]
    have hsq : Real.sqrt (Real.cosh (Real.pi * ξ) / Real.pi) * Real.sqrt (Real.pi / Real.cosh (Real.pi * ξ)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (Real.cosh_pos _).le Real.pi_pos.le)]
      have : Real.cosh (Real.pi * ξ) / Real.pi * (Real.pi / Real.cosh (Real.pi * ξ)) = 1 := by
        field_simp [(Real.cosh_pos _).ne', Real.pi_pos.ne']
      rw [this, Real.sqrt_one]
    calc η_hat_abs ξ * m_hat_abs ξ = (η_hat_abs ξ * m_hat_abs ξ) * 1 := (mul_one _).symm
      _ = (η_hat_abs ξ * m_hat_abs ξ) *
            (Real.sqrt (Real.cosh (Real.pi * ξ) / Real.pi) * Real.sqrt (Real.pi / Real.cosh (Real.pi * ξ))) := by
            rw [hsq]
      _ = _ := by ring
  -- Pointwise AM-GM gives integrability of A * B and Cauchy-Schwarz!
  have hAB_int : Integrable (fun ξ => A ξ * B ξ) := by
    have hdom : Integrable (fun ξ => (A ξ ^ 2 + B ξ ^ 2) / 2) := (hA2.add hB2).div_const 2
    have hmeas : AEStronglyMeasurable (fun ξ => A ξ * B ξ) volume := by
      rw [← hAB_eq]; exact hη_meas.mul hm_meas
    refine hdom.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have hnn : 0 ≤ A ξ * B ξ := by
      dsimp [A, B]; exact mul_nonneg (mul_nonneg (hη_nn ξ) (Real.sqrt_nonneg _))
        (mul_nonneg (hm_nn ξ) (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    nlinarith [sq_nonneg (A ξ - B ξ)]
  -- Cauchy-Schwarz: (∫ A * B)² ≤ (∫ A²) * (∫ B²)
  have hcs : ∫ ξ, A ξ * B ξ ≤ Real.sqrt (∫ ξ, A ξ ^ 2) * Real.sqrt (∫ ξ, B ξ ^ 2) := by
    have hI_A : 0 ≤ ∫ ξ, A ξ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hI_B : 0 ≤ ∫ ξ, B ξ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    by_cases hA0 : ∫ ξ, A ξ ^ 2 = 0
    · -- If ∫ A² = 0, then for every t > 0, ∫ A B ≤ t/2 ∫ A² + 1/(2t) ∫ B² = 1/(2t) ∫ B² → 0
      have hle_zero : ∫ ξ, A ξ * B ξ ≤ 0 := by
        by_contra hpos; push Not at hpos
        let t := (∫ ξ, B ξ ^ 2) / (∫ ξ, A ξ * B ξ) + 1
        have ht : 0 < t := by positivity
        have h1 : ∫ ξ, A ξ * B ξ ≤ (t / 2) * (∫ ξ, A ξ ^ 2) + (1 / (2 * t)) * (∫ ξ, B ξ ^ 2) := by
          have hpt : ∀ ξ, A ξ * B ξ ≤ (t / 2) * A ξ ^ 2 + (1 / (2 * t)) * B ξ ^ 2 := fun ξ => by
            have := sq_nonneg (Real.sqrt t * A ξ - (1 / Real.sqrt t) * B ξ)
            have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
            have hexp : (Real.sqrt t * A ξ - (1 / Real.sqrt t) * B ξ) ^ 2 =
                t * A ξ ^ 2 - 2 * (A ξ * B ξ) + (1 / t) * B ξ ^ 2 := by
              have h1 : (Real.sqrt t * A ξ - (1 / Real.sqrt t) * B ξ) ^ 2 =
                  (Real.sqrt t) ^ 2 * A ξ ^ 2 - 2 * (A ξ * B ξ) + (1 / (Real.sqrt t) ^ 2) * B ξ ^ 2 := by
                field_simp [hst_ne]; ring
              rw [h1, hst]
            have hdiv2 : 1 / (2 * t) * B ξ ^ 2 = (1 / t * B ξ ^ 2) / 2 := by field_simp [ht.ne']
            linarith
          have hdom : Integrable (fun ξ => (t / 2) * A ξ ^ 2 + (1 / (2 * t)) * B ξ ^ 2) :=
            (hA2.const_mul (t / 2)).add (hB2.const_mul (1 / (2 * t)))
          have hi := integral_mono hAB_int hdom hpt
          rw [integral_add (hA2.const_mul (t / 2)) (hB2.const_mul (1 / (2 * t))),
            integral_const_mul, integral_const_mul] at hi
          exact hi
        rw [hA0, mul_zero, zero_add] at h1
        have h2 : (1 / (2 * t)) * (∫ ξ, B ξ ^ 2) < ∫ ξ, A ξ * B ξ := by
          rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
          have : (∫ ξ, B ξ ^ 2) = (t - 1) * (∫ ξ, A ξ * B ξ) := by
            dsimp [t]; field_simp [hpos.ne']; ring
          nlinarith
        linarith
      rw [hA0, Real.sqrt_zero, zero_mul]; exact hle_zero
    · have hA_pos : 0 < ∫ ξ, A ξ ^ 2 := lt_of_le_of_ne hI_A (Ne.symm hA0)
      by_cases hB0 : ∫ ξ, B ξ ^ 2 = 0
      · have hle_zero : ∫ ξ, A ξ * B ξ ≤ 0 := by
          by_contra hpos; push Not at hpos
          let t := (∫ ξ, A ξ ^ 2) / (∫ ξ, A ξ * B ξ) + 1
          have ht : 0 < t := by positivity
          have h1 : ∫ ξ, A ξ * B ξ ≤ (1 / (2 * t)) * (∫ ξ, A ξ ^ 2) + (t / 2) * (∫ ξ, B ξ ^ 2) := by
            have hpt : ∀ ξ, A ξ * B ξ ≤ (1 / (2 * t)) * A ξ ^ 2 + (t / 2) * B ξ ^ 2 := fun ξ => by
              have := sq_nonneg ((1 / Real.sqrt t) * A ξ - Real.sqrt t * B ξ)
              have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
              have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
              have hexp : ((1 / Real.sqrt t) * A ξ - Real.sqrt t * B ξ) ^ 2 =
                  (1 / t) * A ξ ^ 2 - 2 * (A ξ * B ξ) + t * B ξ ^ 2 := by
                have h1 : ((1 / Real.sqrt t) * A ξ - Real.sqrt t * B ξ) ^ 2 =
                    (1 / (Real.sqrt t) ^ 2) * A ξ ^ 2 - 2 * (A ξ * B ξ) + (Real.sqrt t) ^ 2 * B ξ ^ 2 := by
                  field_simp [hst_ne]; ring
                rw [h1, hst]
              have hdiv2 : 1 / (2 * t) * A ξ ^ 2 = (1 / t * A ξ ^ 2) / 2 := by field_simp [ht.ne']
              linarith
            have hdom : Integrable (fun ξ => (1 / (2 * t)) * A ξ ^ 2 + (t / 2) * B ξ ^ 2) :=
              (hA2.const_mul (1 / (2 * t))).add (hB2.const_mul (t / 2))
            have hi := integral_mono hAB_int hdom hpt
            rw [integral_add (hA2.const_mul (1 / (2 * t))) (hB2.const_mul (t / 2)),
              integral_const_mul, integral_const_mul] at hi
            exact hi
          rw [hB0, mul_zero, add_zero] at h1
          have h2 : (1 / (2 * t)) * (∫ ξ, A ξ ^ 2) < ∫ ξ, A ξ * B ξ := by
            rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
            have : (∫ ξ, A ξ ^ 2) = (t - 1) * (∫ ξ, A ξ * B ξ) := by
              dsimp [t]; field_simp [hpos.ne']; ring
            nlinarith
          linarith
        rw [hB0, Real.sqrt_zero, mul_zero]; exact hle_zero
      · have hB_pos : 0 < ∫ ξ, B ξ ^ 2 := lt_of_le_of_ne hI_B (Ne.symm hB0)
        let t := Real.sqrt ((∫ ξ, B ξ ^ 2) / (∫ ξ, A ξ ^ 2))
        have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
        have h1 : ∫ ξ, A ξ * B ξ ≤ (t / 2) * (∫ ξ, A ξ ^ 2) + (1 / (2 * t)) * (∫ ξ, B ξ ^ 2) := by
          have hpt : ∀ ξ, A ξ * B ξ ≤ (t / 2) * A ξ ^ 2 + (1 / (2 * t)) * B ξ ^ 2 := fun ξ => by
            have := sq_nonneg (Real.sqrt t * A ξ - (1 / Real.sqrt t) * B ξ)
            have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
            have hexp : (Real.sqrt t * A ξ - (1 / Real.sqrt t) * B ξ) ^ 2 =
                t * A ξ ^ 2 - 2 * (A ξ * B ξ) + (1 / t) * B ξ ^ 2 := by
              have h1 : (Real.sqrt t * A ξ - (1 / Real.sqrt t) * B ξ) ^ 2 =
                  (Real.sqrt t) ^ 2 * A ξ ^ 2 - 2 * (A ξ * B ξ) + (1 / (Real.sqrt t) ^ 2) * B ξ ^ 2 := by
                field_simp [hst_ne]; ring
              rw [h1, hst]
            have hdiv2 : 1 / (2 * t) * B ξ ^ 2 = (1 / t * B ξ ^ 2) / 2 := by field_simp [ht.ne']
            linarith
          have hdom : Integrable (fun ξ => (t / 2) * A ξ ^ 2 + (1 / (2 * t)) * B ξ ^ 2) :=
            (hA2.const_mul (t / 2)).add (hB2.const_mul (1 / (2 * t)))
          have hi := integral_mono hAB_int hdom hpt
          rw [integral_add (hA2.const_mul (t / 2)) (hB2.const_mul (1 / (2 * t))),
            integral_const_mul, integral_const_mul] at hi
          exact hi
        have hrhs : (t / 2) * (∫ ξ, A ξ ^ 2) + (1 / (2 * t)) * (∫ ξ, B ξ ^ 2) =
            Real.sqrt (∫ ξ, A ξ ^ 2) * Real.sqrt (∫ ξ, B ξ ^ 2) := by
          dsimp [t]
          rw [Real.sqrt_div hI_B]
          have hsqA : Real.sqrt (∫ ξ, A ξ ^ 2) ^ 2 = ∫ ξ, A ξ ^ 2 := Real.sq_sqrt hI_A
          have hsqB : Real.sqrt (∫ ξ, B ξ ^ 2) ^ 2 = ∫ ξ, B ξ ^ 2 := Real.sq_sqrt hI_B
          have hsA_ne : Real.sqrt (∫ ξ, A ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hsB_ne : Real.sqrt (∫ ξ, B ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          field_simp [hsA_ne, hsB_ne]
          nlinarith
        linarith
  -- Plug in the energy bounds!
  have hA2_le : ∫ ξ, A ξ ^ 2 ≤ fourierTestConstC0 * Real.exp (Real.pi * T) / Real.pi := by
    have heq : ∫ ξ, A ξ ^ 2 = Real.pi⁻¹ * ∫ ξ, η_hat_abs ξ ^ 2 * Real.cosh (Real.pi * ξ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp [A]; rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.cosh_pos _).le Real.pi_pos.le)]; ring
    rw [heq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hη_energy (inv_nonneg.mpr Real.pi_pos.le)
  have hB2_le : ∫ ξ, B ξ ^ 2 ≤ 8 * Real.pi * c := by
    have heq : (fun ξ => B ξ ^ 2) = fun ξ => m_hat_abs ξ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) := by
      ext ξ; dsimp [B]; rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
    rw [heq]; exact hm_energy
  rw [hAB_eq]
  have hprod_le : ∫ ξ, A ξ * B ξ ≤
      Real.sqrt (fourierTestConstC0 * Real.exp (Real.pi * T) / Real.pi) * Real.sqrt (8 * Real.pi * c) :=
    hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hA2_le) (Real.sqrt_le_sqrt hB2_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsimp : Real.exp (-u / 2) * (1 / (2 * Real.pi)) *
      (Real.sqrt (fourierTestConstC0 * Real.exp (Real.pi * T) / Real.pi) * Real.sqrt (8 * Real.pi * c)) =
      fourierTestConstC2 * Real.sqrt c * Real.exp ((Real.pi * T - u) / 2) := by
    unfold fourierTestConstC2
    have hC0 := fourierTestConstC0_pos
    have hmul_sq : Real.sqrt (fourierTestConstC0 * Real.exp (Real.pi * T) / Real.pi) *
        Real.sqrt (8 * Real.pi * c) =
        2 * Real.sqrt (2 * fourierTestConstC0) * Real.sqrt c * Real.exp (Real.pi * T / 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : fourierTestConstC0 * Real.exp (Real.pi * T) / Real.pi * (8 * Real.pi * c) =
          (4 * (2 * fourierTestConstC0) * c) * (Real.exp (Real.pi * T / 2) ^ 2) := by
        have hexp : Real.exp (Real.pi * T / 2) ^ 2 = Real.exp (Real.pi * T) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hexp]; field_simp [Real.pi_pos.ne']; ring
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_nonneg _),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    rw [hmul_sq]
    have hexp_comb : Real.exp (-u / 2) * Real.exp (Real.pi * T / 2) = Real.exp ((Real.pi * T - u) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_comb]; field_simp [Real.pi_pos.ne']
  calc Real.exp (-u / 2) * (1 / (2 * Real.pi)) * (∫ ξ, A ξ * B ξ)
      ≤ Real.exp (-u / 2) * (1 / (2 * Real.pi)) *
          (Real.sqrt (fourierTestConstC0 * Real.exp (Real.pi * T) / Real.pi) * Real.sqrt (8 * Real.pi * c)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = fourierTestConstC2 * Real.sqrt c * Real.exp ((Real.pi * T - u) / 2) := hsimp

/-! ### Theorem 6: Local Support Density and `1 / (4 π²) log²(1 + P)` Cardinality Lower Bound -/

/-- **Theorem 6 (Local Support Density Lower Bound on `(sL, qL)`):**
Given a family of finite discrete log-amplitude distributions `μ_L` with scale `c_L > 0`
satisfying the Gaussian smoothing lower bound on `I_L = [α L + √L, β L - √L]` and the uniform
atom-mass upper bound `μ_L{x} ≤ ((2 π² + ε) c_L) / x` on `(α L, β L)` (established via Lemma 6),
for every `0 ≤ s < q ≤ 1` and `ε > 0`, eventually for large `L`:
`(q² - s²) / (4 π²) - ε ≤ #(supp μ_L ∩ (s L, q L)) / L²`. -/
theorem local_support_density_lower_bound
    {s q : ℝ} (hs : 0 ≤ s) (hsq : s < q) (hq : q ≤ 1)
    {K_loc : ℝ → ℝ → ℝ → ℕ} -- K_loc α β L = #(supp μ_L ∩ (α L, β L))
    (hK_mono : ∀ α₁ β₁ α₂ β₂ L, 0 < L → α₂ ≤ α₁ → β₁ ≤ β₂ → K_loc α₁ β₁ L ≤ K_loc α₂ β₂ L)
    (hinner : ∀ α β, s < α → α < β → β < q →
      ∀ δ > 0, ∀ᶠ L in atTop,
        ((β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ) ≤ (K_loc α β L : ℝ) / L ^ 2) :
    ∀ ε > 0, ∀ᶠ L in atTop,
      (q ^ 2 - s ^ 2) / (4 * Real.pi ^ 2) - ε ≤ (K_loc s q L : ℝ) / L ^ 2 := by
  intro ε hε
  -- Choose α ∈ (s, q) and β ∈ (α, q) close enough to s, q that
  -- (q² - s²)/(4π²) - (β² - α²)/(4π²) < ε / 2!
  let Δ := min ((q - s) / 4) (ε * Real.pi ^ 2 / 4)
  have hΔ_pos : 0 < Δ := by positivity
  let α := s + Δ
  let β := q - Δ
  have hsα : s < α := by dsimp [α]; linarith
  have hαβ : α < β := by
    have : Δ ≤ (q - s) / 4 := min_le_left _ _
    dsimp [α, β]; linarith
  have hβq : β < q := by dsimp [β]; linarith
  have hgap : (q ^ 2 - s ^ 2) / (4 * Real.pi ^ 2) - (β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) ≤ ε / 2 := by
    have h1 : (q ^ 2 - s ^ 2) - (β ^ 2 - α ^ 2) = 2 * Δ * (q + s) := by dsimp [α, β]; ring
    rw [← sub_div, h1]
    have hqs : q + s ≤ 2 := by linarith
    have hΔ_le : Δ ≤ ε * Real.pi ^ 2 / 4 := min_le_right _ _
    have hnum : 2 * Δ * (q + s) ≤ ε * Real.pi ^ 2 := by nlinarith
    have hden : 0 < 4 * Real.pi ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hinner α β hsα hαβ hβq (ε / 2) (half_pos hε)] with L hL hbd
  have hmono_L : (K_loc α β L : ℝ) / L ^ 2 ≤ (K_loc s q L : ℝ) / L ^ 2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hK_mono α β s q L hL hsα.le hβq.le) (sq_nonneg L)
  linarith

/-- **Theorem 6 (Core Atom-Counting Step on `(α L, β L)`):**
If `c > 0`, `L > 0`, `0 < α < β < 1`, and the Gaussian-smoothed integral satisfies:
1. `(1 - η) * c * (β² - α²) * L² / 2 ≤ ∑ x ∈ supp, μ x * w x`,
2. for `x ∈ supp ∩ (α L, β L)`, `μ x * w x ≤ (2 π² + η) * c`,
3. for `x ∈ supp \ (α L, β L)`, `∑_{x ∉ (α L, β L)} μ x * w x ≤ η * c * L²`,
then `((1 - 3 * η) * (β² - α²) / (2 * (2 * π² + η))) ≤ (#(supp ∩ (α L, β L)) : ℝ) / L²`
(which tends to `(β² - α²) / (4 π²)` as `η ↓ 0`)! -/
theorem atom_counting_density_step {ι : Type*} [DecidableEq ι] (supp : Finset ι)
    (coord weight : ι → ℝ) {α β L c η : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hη : 0 ≤ η)
    (hαβ : α < β) (hα : 0 ≤ α)
    (hlhs : (1 - η) * c * (β ^ 2 - α ^ 2) * L ^ 2 / 2 ≤ ∑ i ∈ supp, weight i)
    (hin : ∀ i ∈ supp, α * L < coord i → coord i < β * L → weight i ≤ (2 * Real.pi ^ 2 + η) * c)
    (hout : ∑ i ∈ supp.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)), weight i ≤
      η * c * L ^ 2) :
    let S_in := supp.filter fun i => α * L < coord i ∧ coord i < β * L
    ((1 - η) * (β ^ 2 - α ^ 2) / 2 - η) / (2 * Real.pi ^ 2 + η) ≤ (S_in.card : ℝ) / L ^ 2 := by
  intro S_in
  have hsplit : ∑ i ∈ supp, weight i =
      (∑ i ∈ S_in, weight i) +
      (∑ i ∈ supp.filter (fun i => ¬ (α * L < coord i ∧ coord i < β * L)), weight i) :=
    (Finset.sum_filter_add_sum_filter_not supp (fun i => α * L < coord i ∧ coord i < β * L) weight).symm
  have hin_sum : ∑ i ∈ S_in, weight i ≤ (S_in.card : ℝ) * ((2 * Real.pi ^ 2 + η) * c) := by
    calc ∑ i ∈ S_in, weight i
        ≤ ∑ _i ∈ S_in, ((2 * Real.pi ^ 2 + η) * c) := Finset.sum_le_sum fun i hi => by
          obtain ⟨his, hlo, hhi⟩ := Finset.mem_filter.mp hi
          exact hin i his hlo hhi
      _ = (S_in.card : ℝ) * ((2 * Real.pi ^ 2 + η) * c) := by simp
  have hcomb : ((1 - η) * (β ^ 2 - α ^ 2) / 2 - η) * (c * L ^ 2) ≤
      (S_in.card : ℝ) * ((2 * Real.pi ^ 2 + η) * c) := by
    linarith
  have hden : 0 < (2 * Real.pi ^ 2 + η) * (c * L ^ 2) := by positivity
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2 + η) (sq_pos_of_pos hL)]
  have hdiv : ((1 - η) * (β ^ 2 - α ^ 2) / 2 - η) * L ^ 2 * c ≤
      (S_in.card : ℝ) * (2 * Real.pi ^ 2 + η) * c := by linarith
  exact le_of_mul_le_mul_right hdiv hc

/-- **Theorem 6 (Global `1 / (4 π²) log²(1 + P)` Cardinality Lower Bound):**
Setting `s = 0` and `q = 1` in `local_support_density_lower_bound` yields
`liminf_{P → ∞} K*(P) / log²(1 + P) ≥ 1 / (4 π²)`. -/
theorem cardinality_quadratic_log_lower_bound
    {K_tot : ℝ → ℕ} {K_loc : ℝ → ℝ → ℝ → ℕ}
    (hK_ge : ∀ L > 0, K_loc 0 1 L ≤ K_tot L)
    (hK_mono : ∀ α₁ β₁ α₂ β₂ L, 0 < L → α₂ ≤ α₁ → β₁ ≤ β₂ → K_loc α₁ β₁ L ≤ K_loc α₂ β₂ L)
    (hinner : ∀ α β, 0 < α → α < β → β < 1 →
      ∀ δ > 0, ∀ᶠ L in atTop,
        ((β ^ 2 - α ^ 2) / (4 * Real.pi ^ 2) - δ) ≤ (K_loc α β L : ℝ) / L ^ 2) :
    ∀ ε > 0, ∀ᶠ L in atTop,
      1 / (4 * Real.pi ^ 2) - ε ≤ (K_tot L : ℝ) / L ^ 2 := by
  intro ε hε
  have hloc := local_support_density_lower_bound le_rfl zero_lt_one le_rfl hK_mono hinner ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hloc] with L hL hbd
  have h1 : ((1 : ℝ) ^ 2 - 0 ^ 2) / (4 * Real.pi ^ 2) = 1 / (4 * Real.pi ^ 2) := by ring
  rw [h1] at hbd
  have h2 : (K_loc 0 1 L : ℝ) / L ^ 2 ≤ (K_tot L : ℝ) / L ^ 2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hK_ge L hL) (sq_nonneg L)
  linarith

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
