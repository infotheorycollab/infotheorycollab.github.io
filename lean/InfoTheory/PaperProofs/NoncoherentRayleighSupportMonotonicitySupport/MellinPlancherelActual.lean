import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.OptimalKKT
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.LogMeanSurvival
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Item 7 (Part A): Theorem 5 for Actual Optimal Laws and the Mellin–Plancherel Energy Bound

Closes the first half of Handover Item 7:
- **Theorem 5 (`uniform_l2_survival_bound_actual`):** For every `P > 0` with `λ = C'(P) ≤ 1`,
  proves `c = (optScaleM opt P)⁻¹ < 1` and invokes `uniform_l2_survival_bound` to obtain
  `∫₀^∞ [S(t) - c E₁(λ t)]² dt ≤ 4 c` for the actual optimal input law `opt.law P hP`.
- **Cosh-Fourier kernel identity (`integral_cexp_div_cosh`, `inv_add_eq_mellin_integral`):**
  Proves `1 / (a + b) = (1 / (2 π)) ∫_{-∞}^∞ a^{-1/2 + i ξ} b^{-1/2 - i ξ} (π / cosh(π ξ)) dξ`
  for all `a, b > 0` via `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.Gamma_mul_Gamma_one_sub`,
  and `Continuous.fourierInv_fourier_eq`.
- **Mellin–Plancherel energy bound (`mellin_plancherel_energy_bound_actual`):**
  Via direct Fubini expansion of `∫₀^∞ [S(t) - c E₁(λ t)]² dt`, proves
  `∫_{-∞}^∞ ‖mHat μ c lam ξ‖² (π / cosh(π ξ)) dξ ≤ 8 π c` for the actual optimal law.
-/

open Filter MeasureTheory Set Complex
open scoped Topology BigOperators Real FourierTransform RealInnerProductSpace

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Theorem 5 for the Actual Optimal Law -/

/-- For every `P > 0` with `deriv rayleighCapacity P ≤ 1`, the scale `c = (optScaleM opt P)⁻¹`
satisfies `0 < c ≤ 1` (in fact `c ≤ e^{-γ} < 1`). -/
lemma inv_optScaleM_le_one (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (hlam1 : deriv rayleighCapacity P ≤ 1) :
    (optScaleM opt P)⁻¹ ≤ 1 := by
  -- Concavity of C on [0, ∞) gives (C(P) - C(0)) / P ≥ C'(P), i.e. -C'(P) ≤ J(P)
  have hconc : rayleighCapacity 0 ≤ rayleighCapacity P + deriv rayleighCapacity P * (0 - P) := by
    have hsec : ∀ Q ∈ Ioo (0 : ℝ) P,
        (rayleighCapacity P - rayleighCapacity Q) / (P - Q) ≤
          (rayleighCapacity P - rayleighCapacity 0) / (P - 0) := by
      intro Q hQ
      have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x => -rayleighCapacity x) :=
        rayleighCapacity_concaveOn.neg
      have h1 := hconv.secant_mono
        (Set.mem_Ici.mpr hP.le) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hQ.1.le)
        (ne_of_lt hP) (ne_of_lt hQ.2) hQ.1.le
      have hrew1 : (-rayleighCapacity 0 - -rayleighCapacity P) / (0 - P) =
          -((rayleighCapacity P - rayleighCapacity 0) / (P - 0)) := by
        rw [show (0 : ℝ) - P = -(P - 0) by ring]; ring
      have hrew2 : (-rayleighCapacity Q - -rayleighCapacity P) / (Q - P) =
          -((rayleighCapacity P - rayleighCapacity Q) / (P - Q)) := by
        rw [show Q - P = -(P - Q) by ring, div_neg]; ring
      rw [hrew1, hrew2] at h1
      linarith
    have hlim : Tendsto (fun Q => (rayleighCapacity P - rayleighCapacity Q) / (P - Q))
        (𝓝[<] P) (𝓝 (deriv rayleighCapacity P)) := by
      have hd := hasDerivAt_rayleighCapacity opt hP
      rw [hd.deriv]
      have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono P (show Iio P ⊆ {P}ᶜ from fun x hx => ne_of_lt hx))
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Q hQ
      rw [slope_def_field, show Q - P = -(P - Q) by ring, div_neg]; ring
    have hle : deriv rayleighCapacity P ≤ (rayleighCapacity P - rayleighCapacity 0) / (P - 0) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hP] with Q hQ
      exact hsec Q hQ
    rw [sub_zero, le_div_iff₀ hP] at hle
    linarith
  have hJ_ge : -deriv rayleighCapacity P ≤ optDualJ opt P := by
    rw [rayleighCapacity_zero] at hconc
    unfold optDualJ
    linarith
  have hpos : 0 ≤ rayleighH + optDualJ opt P := by
    unfold rayleighH
    linarith [eulerLogConstant_pos]
  unfold optScaleM
  rw [inv_le_one_iff₀]
  exact Or.inr (Real.one_le_exp hpos)

/-- **Theorem 5 (Actual Optimal Law — Uniform $L^2$ Survival-Function Approximation):**
For every `P > 0` with `deriv rayleighCapacity P ≤ 1`, the optimal output survival function
`S(t) = finiteSurvival (opt.law P hP).toFiniteRateInput t` and scale `c = (optScaleM opt P)⁻¹`
satisfy `∫₀^∞ [S(t) - c E₁(λ t)]² dt ≤ 4 c`. -/
theorem uniform_l2_survival_bound_actual (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (hlam1 : deriv rayleighCapacity P ≤ 1) :
    let μ := (opt.law P hP).toFiniteRateInput
    let lam := deriv rayleighCapacity P
    let c := (optScaleM opt P)⁻¹
    ∫ t in Ioi (0 : ℝ), (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2 ≤ 4 * c := by
  intro μ lam c
  have : NeZero (opt.card P) := ⟨by have := optimal_card_ge_two opt hP; omega⟩
  have hlam0 : 0 < lam := deriv_rayleighCapacity_pos opt hP
  have hc0 : 0 < c := inv_pos.mpr (Real.exp_pos _)
  have hc1 : c ≤ 1 := inv_optScaleM_le_one opt hP hlam1
  have hkkt := optimal_contactLaplace_kkt opt hP
  -- Bridge ∫ p_z log(f / g) = z * L(z)
  have hbridge : ∀ z > 0,
      ∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (finiteOutputPdf μ t / kktRefDensity c lam t) =
        z * contactLaplace (optCoeffs opt hP) (opt.law P hP).r lam z := by
    intro z hz
    have heq : ∀ t ∈ Ioi (0 : ℝ),
        expChannelPdf z t * Real.log (finiteOutputPdf μ t / kktRefDensity c lam t) =
          z * (Real.exp (-z * t) * contactIntegrand (optCoeffs opt hP) (opt.law P hP).r lam t) := by
      intro t ht
      have ht' : 0 < t := ht
      have hM_pos : 0 < optScaleM opt P := Real.exp_pos _
      have hf_eq : finiteOutputPdf μ t / kktRefDensity c lam t =
          t * exponentialMixture (optCoeffs opt hP) (opt.law P hP).r t * Real.exp (lam * t) := by
        unfold finiteOutputPdf kktRefDensity exponentialMixture expChannelPdf optCoeffs c μ
        have hsum : ∑ i, (opt.law P hP).p i * ((opt.law P hP).r i * Real.exp (-(opt.law P hP).r i * t)) =
            (optScaleM opt P)⁻¹ * ∑ i, optScaleM opt P * ((opt.law P hP).p i * (opt.law P hP).r i) *
              Real.exp (-(opt.law P hP).r i * t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hM_pos.ne']
        rw [hsum, show -lam * t = -(lam * t) by ring, Real.exp_neg]
        field_simp [hM_pos.ne', ht'.ne', (Real.exp_pos (lam * t)).ne']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show -(t * (opt.law P hP).r i) = -(opt.law P hP).r i * t by ring]; ring
      rw [hf_eq, Real.log_mul (mul_pos ht' (exponentialMixture_pos (optCoeffs_pos opt hP) t)).ne'
          (Real.exp_pos _).ne', Real.log_exp]
      unfold expChannelPdf contactIntegrand; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
    rfl
  refine uniform_l2_survival_bound μ hc0 hc1 hlam0 hlam1 ?_ ?_ ?_
  · intro i
    rw [hbridge _ ((opt.law P hP).hr_pos i), hkkt.2.1 i, mul_zero]
  · intro r hr
    rw [hbridge r (lt_of_lt_of_le hlam0 hr.1)]
    exact mul_nonneg (lt_of_lt_of_le hlam0 hr.1).le (hkkt.1 r ⟨lt_of_lt_of_le hlam0 hr.1, hr.2⟩)
  · rw [hbridge 1 one_pos]
    have h0 := hkkt.2.1 ⟨0, by have := optimal_card_ge_two opt hP; omega⟩
    rw [(opt.law P hP).hr_zero_atom (by have := optimal_card_ge_two opt hP; omega)] at h0
    rw [h0, mul_zero]

/-! ### Cosh-Fourier Kernel Identity via Beta/Gamma Reflection and Fourier Inversion -/

/-- Elementary `cosh` lower bound: `exp(|x|) / 2 ≤ cosh x`. -/
lemma half_exp_abs_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_neg hx]; linarith [Real.exp_pos x]

/-- Integrability of `x ↦ (Real.cosh (a * x))⁻¹` on `ℝ` for `a > 0`. -/
lemma integrable_inv_cosh {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (Real.cosh (a * x))⁻¹) := by
  have hpos : IntegrableOn (fun x : ℝ => 2 * Real.exp (-a * x)) (Ioi (0 : ℝ)) :=
    (integrable_exp_rate ha).const_mul 2
  have hneg : IntegrableOn (fun x : ℝ => 2 * Real.exp (-a * |x|)) (Iio (0 : ℝ)) := by
    have h1 : IntegrableOn (fun x : ℝ => 2 * Real.exp (-a * |-x|)) (Ioi (0 : ℝ)) :=
      hpos.congr_fun (fun x hx => by rw [abs_neg, abs_of_pos hx]) measurableSet_Ioi
    simpa [Set.neg_Ioi] using h1.comp_neg
  have hdom : Integrable (fun x : ℝ => 2 * Real.exp (-a * |x|)) := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hneg, (hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm⟩
  refine hdom.mono' (by fun_prop : Measurable (fun x : ℝ => (Real.cosh (a * x))⁻¹)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
  have h1 := half_exp_abs_le_cosh (a * x)
  rw [abs_mul, abs_of_pos ha] at h1
  have h2 : (Real.cosh (a * x))⁻¹ ≤ (Real.exp (a * |x|) / 2)⁻¹ :=
    inv_anti₀ (by positivity) h1
  calc (Real.cosh (a * x))⁻¹ ≤ (Real.exp (a * |x|) / 2)⁻¹ := h2
    _ = 2 * Real.exp (-a * |x|) := by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; congr 1; ring

/-- Fourier transform of `y ↦ (2 * cosh (y / 2))⁻¹` equals `π / cosh (π * ξ)` at frequency `ξ`:
`∫ y : ℝ, cexp (-I * ξ * y) * (2 * Real.cosh (y / 2))⁻¹ = π / Real.cosh (π * ξ)`. -/
lemma integral_cexp_neg_div_two_cosh (ξ : ℝ) :
    ∫ y : ℝ, Complex.exp (-I * ξ * y) * ((2 * Real.cosh (y / 2) : ℝ) : ℂ)⁻¹ =
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
  -- Change of variables x = σ(y) = exp(y) / (1 + exp(y)) : ℝ → Ioo 0 1
  let σ : ℝ → ℝ := fun y => Real.exp y / (1 + Real.exp y)
  have hσ_deriv : ∀ y : ℝ, HasDerivAt σ (Real.exp y / (1 + Real.exp y) ^ 2) y := by
    intro y
    have h1 := Real.hasDerivAt_exp y
    have h2 : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp y) y := by
      have h2' := (hasDerivAt_const y (1 : ℝ)).add h1
      rwa [zero_add] at h2'
    have hdiv := h1.div h2 (by positivity : 1 + Real.exp y ≠ 0)
    have hval : (Real.exp y * (1 + Real.exp y) - Real.exp y * Real.exp y) / (1 + Real.exp y) ^ 2 =
        Real.exp y / (1 + Real.exp y) ^ 2 := by ring
    rwa [hval] at hdiv
  have hσ_inj : Set.InjOn σ Set.univ := by
    intro y₁ _ y₂ _ heq
    dsimp only [σ] at heq
    have h1 : Real.exp y₁ * (1 + Real.exp y₂) = Real.exp y₂ * (1 + Real.exp y₁) := by
      field_simp [(by positivity : 0 < 1 + Real.exp y₁).ne', (by positivity : 0 < 1 + Real.exp y₂).ne'] at heq
      linarith
    exact Real.exp_injective (by linarith)
  have hσ_img : σ '' Set.univ = Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and, mem_Ioo]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨div_pos (Real.exp_pos y) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨Real.log (x / (1 - x)), ?_⟩
      dsimp only [σ]
      rw [Real.exp_log (div_pos hx0 (sub_pos.mpr hx1))]
      field_simp [(sub_pos.mpr hx1).ne']; ring
  let s : ℂ := 1 / 2 - I * ξ
  let t : ℂ := 1 / 2 + I * ξ
  have hs_re : 0 < s.re := by simp [s]
  have ht_re : 0 < t.re := by simp [t]
  -- Evaluate the Beta integral via Gamma reflection
  have hbeta_val : Complex.betaIntegral s t = ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re ht_re
    have hst : s + t = 1 := by dsimp [s, t]; ring
    rw [hst, Complex.Gamma_one, one_mul] at hG
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have h1s : 1 - s = t := by dsimp [s, t]; ring
    rw [h1s] at hrefl
    rw [← hG, hrefl]
    have hsin : Complex.sin (Real.pi * s) = Complex.cosh (Real.pi * ξ) := by
      have harg : (Real.pi : ℂ) * s = Real.pi / 2 - I * (Real.pi * ξ) := by dsimp [s]; ring
      rw [harg, Complex.sin_pi_div_two_sub, mul_comm I, Complex.cos_mul_I]
    rw [hsin]; push_cast; rfl
  -- Transform betaIntegral s t = ∫ x in Ioo 0 1, ... to ∫ y : ℝ, ...
  have hbeta_Ioo : Complex.betaIntegral s t =
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (t - 1) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← hbeta_val, hbeta_Ioo, ← hσ_img]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun y _ => (hσ_deriv y).hasDerivWithinAt) hσ_inj]
  rw [setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hσ_pos : 0 < σ y := div_pos (Real.exp_pos y) (by positivity)
  have h1σ_pos : 0 < 1 - σ y := by
    have : 1 - σ y = 1 / (1 + Real.exp y) := by dsimp [σ]; field_simp [(by positivity : 0 < 1 + Real.exp y).ne']; ring
    rw [this]; positivity
  have h1σ_eq : (1 - (σ y : ℂ)) = ((1 + Real.exp y : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
    congr 1; dsimp only [σ]; field_simp [(by positivity : 0 < 1 + Real.exp y).ne']; ring
  have hσ_eq : (σ y : ℂ) = (Real.exp y : ℂ) * ((1 + Real.exp y : ℝ) : ℂ)⁻¹ := by
    dsimp only [σ]; push_cast; rw [div_eq_mul_inv]
  have hd_pos : 0 < Real.exp y / (1 + Real.exp y) ^ 2 := by positivity
  dsimp only
  rw [abs_of_pos hd_pos, Complex.real_smul]
  -- Simplify (exp y / (1 + exp y)²) * (σ y)^(s-1) * (1 - σ y)^(t-1) = exp(-I * ξ * y) * (2 cosh(y/2))⁻¹
  have hcpow_σ : (σ y : ℂ) ^ (s - 1) =
      Complex.exp ((s - 1) * y) * ((1 + Real.exp y : ℝ) : ℂ) ^ (-(s - 1)) := by
    rw [hσ_eq, ← Complex.ofReal_inv, mul_cpow_ofReal_nonneg (Real.exp_pos y).le (inv_nonneg.mpr (by positivity))]
    congr 1
    · rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
      rw [Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]
    · rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
      have harg : (((1 + Real.exp y : ℝ) : ℂ)).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
      rw [if_neg harg, Complex.cpow_neg]
  have hcpow_1σ : (1 - (σ y : ℂ)) ^ (t - 1) = ((1 + Real.exp y : ℝ) : ℂ) ^ (-(t - 1)) := by
    rw [h1σ_eq, Complex.inv_cpow_eq_ite]
    have harg : (((1 + Real.exp y : ℝ) : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
    rw [if_neg harg, Complex.cpow_neg]
  rw [hcpow_σ, hcpow_1σ]
  have hbase_ne : ((1 + Real.exp y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + Real.exp y).ne'
  have hsum_exp : -(s - 1) + -(t - 1) = 1 := by dsimp [s, t]; ring
  have hcombine : ((1 + Real.exp y : ℝ) : ℂ) ^ (-(s - 1)) * ((1 + Real.exp y : ℝ) : ℂ) ^ (-(t - 1)) =
      ((1 + Real.exp y : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hbase_ne, hsum_exp, Complex.cpow_one]
  have hcosh_eq : ((2 * Real.cosh (y / 2) : ℝ) : ℂ)⁻¹ =
      Complex.exp ((1 / 2 : ℂ) * y) * ((1 + Real.exp y : ℝ) : ℂ)⁻¹ := by
    have hr : (2 * Real.cosh (y / 2))⁻¹ = Real.exp (y / 2) * (1 + Real.exp y)⁻¹ := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
      field_simp [(by positivity : 0 < 1 + Real.exp y).ne', (by positivity : 0 < Real.exp (y / 2) + Real.exp (-(y / 2))).ne']
      linarith
    rw [← Complex.ofReal_inv, hr, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hcosh_eq]
  have hexp_mul : ((Real.exp y : ℂ)) * Complex.exp ((s - 1) * y) =
      Complex.exp (-I * ξ * y) * Complex.exp ((1 / 2 : ℂ) * y) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [s]; ring
  symm
  calc ((Real.exp y / (1 + Real.exp y) ^ 2 : ℝ) : ℂ) *
        (Complex.exp ((s - 1) * y) * ((1 + Real.exp y : ℝ) : ℂ) ^ (-(s - 1)) *
          ((1 + Real.exp y : ℝ) : ℂ) ^ (-(t - 1)))
      = ((Real.exp y : ℂ) * Complex.exp ((s - 1) * y)) *
          (((1 + Real.exp y : ℝ) : ℂ) ^ (-(s - 1)) * ((1 + Real.exp y : ℝ) : ℂ) ^ (-(t - 1))) /
          ((1 + Real.exp y : ℝ) : ℂ) ^ 2 := by push_cast; ring
    _ = (Complex.exp (-I * ξ * y) * Complex.exp ((1 / 2 : ℂ) * y)) * ((1 + Real.exp y : ℝ) : ℂ) /
          ((1 + Real.exp y : ℝ) : ℂ) ^ 2 := by rw [hexp_mul, hcombine]
    _ = Complex.exp (-I * ξ * y) * (Complex.exp ((1 / 2 : ℂ) * y) * ((1 + Real.exp y : ℝ) : ℂ)⁻¹) := by
          field_simp [hbase_ne]

/-- Fourier inversion of `integral_cexp_neg_div_two_cosh`:
`(2 * π)⁻¹ * ∫ ξ : ℝ, exp(I * y * ξ) * (π / cosh(π * ξ)) = (2 * cosh(y / 2))⁻¹`. -/
lemma integral_cexp_div_cosh (y : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (I * y * ξ) * ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ((2 * Real.cosh (y / 2) : ℝ) : ℂ)⁻¹ := by
  let f : ℝ → ℂ := fun t => ((2 * Real.cosh (t / 2) : ℝ) : ℂ)⁻¹
  have hf_cont : Continuous f := by
    dsimp [f]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2)))).inv₀
      fun t => by dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]; exact_mod_cast (mul_pos two_pos (Real.cosh_pos _)).ne'
  have hf_int : Integrable f := by
    have h1 : Integrable (fun t : ℝ => (2 : ℝ)⁻¹ * (Real.cosh ((1 / 2 : ℝ) * t))⁻¹) :=
      (integrable_inv_cosh (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have h2 : Integrable (fun t : ℝ => (2 * Real.cosh (t / 2))⁻¹) :=
      h1.congr (Eventually.of_forall fun t => by
        dsimp only; rw [mul_inv, show (1 / 2 : ℝ) * t = t / 2 by ring])
    refine h2.ofReal.congr (Eventually.of_forall fun t => ?_)
    simp [f]
  have hFf : ∀ w : ℝ, 𝓕 f w = ((Real.pi / Real.cosh (Real.pi * (2 * Real.pi * w)) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_eq]
    have heq : (fun t : ℝ => Real.fourierChar (-⟪t, w⟫) • f t) =
        fun t : ℝ => Complex.exp (-I * (2 * Real.pi * w : ℝ) * t) * ((2 * Real.cosh (t / 2) : ℝ) : ℂ)⁻¹ := by
      ext t
      rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply]
      simp only [conj_trivial]
      dsimp only [f]; congr 2; push_cast; ring
    rw [heq, integral_cexp_neg_div_two_cosh (2 * Real.pi * w)]
  have hFf_int : Integrable (𝓕 f) := by
    have h1 : Integrable (fun w : ℝ => Real.pi * (Real.cosh ((2 * Real.pi ^ 2) * w))⁻¹) :=
      (integrable_inv_cosh (by positivity : 0 < 2 * Real.pi ^ 2)).const_mul Real.pi
    refine h1.ofReal.congr (Eventually.of_forall fun w => ?_)
    rw [hFf w]
    have hreal : Real.pi * (Real.cosh (2 * Real.pi ^ 2 * w))⁻¹ =
        Real.pi / Real.cosh (Real.pi * (2 * Real.pi * w)) := by
      rw [div_eq_mul_inv]; congr 2; congr 1; ring
    exact congrArg (fun x : ℝ => (x : ℂ)) hreal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) y
  rw [Real.fourierInv_eq] at hinv
  have hsub : ∫ w : ℝ, Real.fourierChar (⟪w, y⟫) • 𝓕 f w =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, Complex.exp (I * y * ξ) * ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
    have hscale := Measure.integral_comp_mul_left (g := fun ξ : ℝ =>
      Complex.exp (I * y * ξ) * ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ)) (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), Complex.real_smul, Complex.ofReal_inv] at hscale
    rw [← hscale]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [hFf w, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply]
    simp only [conj_trivial]
    congr 2; push_cast; ring
  rw [← hsub, hinv]

/-- **Mellin–Plancherel Kernel Identity:**
For all `a, b > 0`,
`(a + b)⁻¹ = (2 π)⁻¹ * ∫ ξ : ℝ, a^{-1/2 + i ξ} * b^{-1/2 - i ξ} * (π / cosh(π ξ)) dξ`. -/
theorem inv_add_eq_mellin_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a + b : ℝ) : ℂ)⁻¹ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, (a : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) * (b : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) *
          ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
  have h1 := integral_cexp_div_cosh (Real.log (a / b))
  have hcosh : ((2 * Real.cosh (Real.log (a / b) / 2) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt a * Real.sqrt b / (a + b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]
    congr 1
    rw [Real.cosh_eq]
    have he1 : Real.exp (Real.log (a / b) / 2) = Real.sqrt a / Real.sqrt b := by
      have hsq : Real.exp (Real.log (a / b) / 2) ^ 2 = a / b := by
        rw [sq, ← Real.exp_add, add_halves, Real.exp_log (div_pos ha hb)]
      have hsq2 : (Real.sqrt a / Real.sqrt b) ^ 2 = a / b := by
        rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
      nlinarith [Real.exp_pos (Real.log (a / b) / 2), Real.sqrt_pos.mpr ha, Real.sqrt_pos.mpr hb,
        div_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)]
    have he2 : Real.exp (-(Real.log (a / b) / 2)) = Real.sqrt b / Real.sqrt a := by
      rw [Real.exp_neg, he1, inv_div]
    rw [he1, he2]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    field_simp [hsa, hsb, (add_pos ha hb).ne']
    nlinarith
  rw [hcosh] at h1
  -- Multiply both sides by (√a * √b)⁻¹
  have hmul := congrArg (fun z : ℂ => ((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹ * z) h1
  have hrhs : ((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹ * ((Real.sqrt a * Real.sqrt b / (a + b) : ℝ) : ℂ) =
      ((a + b : ℝ) : ℂ)⁻¹ := by
    push_cast
    have hne : (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr ha).ne') (by exact_mod_cast (Real.sqrt_pos.mpr hb).ne')
    have hab_ne : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast (add_pos ha hb).ne'
    field_simp [hne, hab_ne]; exact div_self hne
  rw [hrhs] at hmul
  rw [← hmul, ← mul_assoc, mul_comm ((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have ha_pow : (a : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) = ((Real.sqrt a : ℝ) : ℂ)⁻¹ * Complex.exp (I * Real.log a * ξ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le,
      mul_add, Complex.exp_add]
    congr 1
    · rw [show (Real.log a : ℂ) * -(1 / 2 : ℂ) = ((-(Real.log a / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_neg, ← Complex.ofReal_inv]
      congr 2
      rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log ha]
    · congr 1; ring
  have hb_pow : (b : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) = ((Real.sqrt b : ℝ) : ℂ)⁻¹ * Complex.exp (-I * Real.log b * ξ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne'), ← Complex.ofReal_log hb.le,
      mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    congr 1
    · rw [show (Real.log b : ℂ) * -(1 / 2 : ℂ) = ((-(Real.log b / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_neg, ← Complex.ofReal_inv]
      congr 2
      rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log hb]
    · congr 1; ring
  dsimp only
  rw [ha_pow, hb_pow, Real.log_div ha.ne' hb.ne']
  have hexp : Complex.exp (I * (Real.log a - Real.log b : ℝ) * ξ) =
      Complex.exp (I * Real.log a * ξ) * Complex.exp (-I * Real.log b * ξ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

/-! ### Mellin–Plancherel Identity and Weighted Fourier Energy Bound -/

/-- The Fourier–Mellin transform of `dm(x) = e^{x/2} d(μ - ν)(x)` (where `μ = ∑ p_i δ_{-log r_i}`
and `dν(x) = c 1_{(-∞, log(1/λ)]}(x) dx`, i.e., `dν(r) = c 1_{[λ, ∞)}(r) dr / r`):
`mHat μ c lam ξ = ∑ i, p_i r_i^{-1/2 + i ξ} - c ∫_λ^∞ r^{-3/2 + i ξ} dr`. -/
noncomputable def mHat {m : ℕ} (μ : FiniteRateInput m) (c lam ξ : ℝ) : ℂ :=
  (∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ)) -
    (c : ℂ) * ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)

/-- Elementary `rpow` integrability on `Ioi lam` (`lam > 0`) for `Re s < -1`. -/
lemma integrableOn_cpow_Ioi {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)) (Ioi lam) := by
  have hreal : IntegrableOn (fun r : ℝ => r ^ (-(3 / 2 : ℝ))) (Ioi lam) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam
  refine hreal.mono' (by fun_prop : Measurable (fun r : ℝ => (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr_pos : 0 < r := lt_trans hlam hr
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]
  simp only [add_re, neg_re, div_ofNat_re, mul_re, I_re, ofReal_re, zero_mul, I_im,
    ofReal_im, mul_zero, sub_self, add_zero]
  exact le_rfl

/-- `∫ r in Ioi lam, r^{-3/2} dr = 2 / √lam`. -/
lemma integral_rpow_neg_three_halves {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi lam, r ^ (-(3 / 2 : ℝ)) = 2 * lam ^ (-(1 / 2 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam]
  have h1 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
  rw [h1]; ring

/-- Uniform bound `‖mHat μ c lam ξ‖ ≤ (∑ i, p_i / √r_i) + 2 c / √lam` (independent of `ξ`). -/
lemma norm_mHat_le {m : ℕ} (μ : FiniteRateInput m) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ξ : ℝ) :
    ‖mHat μ c lam ξ‖ ≤ (∑ i : Fin m, μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ))) + 2 * c * lam ^ (-(1 / 2 : ℝ)) := by
  unfold mHat
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.hp_pos i).le,
      Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i)]
    simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hbd : ‖∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)‖ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : ∀ r ∈ Ioi lam, ‖(r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)‖ = r ^ (-(3 / 2 : ℝ)) := fun r hr => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hlam hr)]; simp
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_rpow_neg_three_halves hlam]
    calc c * ‖∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)‖
        ≤ c * (2 * lam ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hbd hc.le
      _ = 2 * c * lam ^ (-(1 / 2 : ℝ)) := by ring

private lemma integrable_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma ae_prod_Ioi {a b : ℝ} :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi a)).prod (volume.restrict (Ioi b))),
      p.1 ∈ Ioi a ∧ p.2 ∈ Ioi b := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma ae_prod_univ_Ioi {b : ℝ} :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi b))), p.2 ∈ Ioi b := by
  have h1 : (volume : Measure ℝ) = volume.restrict Set.univ := Measure.restrict_univ.symm
  rw [h1, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
  exact hp.2

private lemma ae_prod_univ_Ioi_Ioi {b : ℝ} :
    ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(volume.prod ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi b)))),
      q.2.1 ∈ Ioi b ∧ q.2.2 ∈ Ioi b := by
  have h1 : (volume : Measure ℝ) = volume.restrict Set.univ := Measure.restrict_univ.symm
  rw [Measure.prod_restrict, h1, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with q hq
  exact hq.2

private lemma mellin_term1 {m : ℕ} [NeZero m] (μ : FiniteRateInput m) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, (∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ)) *
        (∑ j : Fin m, (μ.p j : ℂ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m, ((μ.p i * μ.p j / (μ.r i + μ.r j) : ℝ) : ℂ) := by
  have hterm_int : ∀ i j : Fin m, Integrable (fun ξ : ℝ =>
      (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
      ((μ.p j : ℂ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ)) := fun i j => by
    have hdom : Integrable (fun ξ : ℝ =>
        (μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ)) * (μ.p j * (μ.r j) ^ (-(1 / 2 : ℝ))) * Real.pi) *
          (Real.cosh (Real.pi * ξ))⁻¹) := (integrable_inv_cosh Real.pi_pos).const_mul _
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (μ.hp_pos i).le, Real.norm_of_nonneg (μ.hp_pos j).le,
      Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i),
      Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos j)]
    simp only [add_re, sub_re, neg_re, div_ofNat_re, one_re, mul_re, I_re, ofReal_re, zero_mul,
      I_im, ofReal_im, mul_zero, sub_self, add_zero, sub_zero]
    rw [div_eq_mul_inv]; ring_nf; exact le_rfl
  have hexpand : ∀ ξ : ℝ,
      (∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ)) *
      (∑ j : Fin m, (μ.p j : ℂ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
        ((μ.p j : ℂ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := fun ξ => by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
  simp_rw [hexpand]
  rw [integral_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hterm_int i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum' _ fun j _ => hterm_int i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpull : ∫ ξ : ℝ, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
      ((μ.p j : ℂ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ((μ.p i : ℂ) * (μ.p j : ℂ)) *
        ∫ ξ : ℝ, (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) *
          ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ξ => by ring)
  rw [hpull, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc,
    ← inv_add_eq_mellin_integral (μ.hr_pos i) (μ.hr_pos j)]
  push_cast; rw [div_eq_mul_inv]

private lemma mellin_term2 {m : ℕ} [NeZero m] (μ : FiniteRateInput m) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin m) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
        (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ((∫ r' in Ioi lam, (r' * (μ.r i + r'))⁻¹ : ℝ) : ℂ) := by
  have hFub : Integrable (Function.uncurry fun (ξ : ℝ) (r' : ℝ) =>
      (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) * (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ))
      (volume.prod (volume.restrict (Ioi lam))) := by
    have h1 : Integrable (fun ξ : ℝ => (μ.r i) ^ (-(1 / 2 : ℝ)) * (Real.pi / Real.cosh (Real.pi * ξ))) :=
      ((integrable_inv_cosh Real.pi_pos).const_mul ((μ.r i) ^ (-(1 / 2 : ℝ)) * Real.pi)).congr
        (Eventually.of_forall fun ξ => by dsimp only; ring)
    have hprod : Integrable (fun p : ℝ × ℝ =>
        ((μ.r i) ^ (-(1 / 2 : ℝ)) * (Real.pi / Real.cosh (Real.pi * p.1))) * (p.2 ^ (-(3 / 2 : ℝ))))
        (volume.prod (volume.restrict (Ioi lam))) :=
      h1.mul_prod (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam)
    refine hprod.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_prod_univ_Ioi] with p hp
    have hr' : 0 < p.2 := lt_trans hlam hp
    have hre1 : (-(1 / 2 : ℂ) + I * p.1).re = -(1 / 2 : ℝ) := by simp
    have hre2 : (-(3 / 2 : ℂ) - I * p.1).re = -(3 / 2 : ℝ) := by simp
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i),
      Complex.norm_cpow_eq_rpow_re_of_pos hr', hre1, hre2]
    ring_nf; exact le_rfl
  have heq_in : ∀ ξ : ℝ, (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
      (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ∫ r' in Ioi lam, (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) * (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := fun ξ => by
    rw [← integral_const_mul, ← integral_mul_const]
  simp_rw [heq_in]
  rw [integral_integral_swap hFub, ← integral_const_mul]
  refine (setIntegral_congr_fun measurableSet_Ioi fun r' hr' => ?_).trans integral_ofReal
  have hr'_pos : 0 < r' := lt_trans hlam hr'
  have hr'_split : ∀ ξ : ℝ, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) =
      ((r' : ℝ) : ℂ)⁻¹ * (r' : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) := fun ξ => by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (by exact_mod_cast hr'_pos.ne')]
    congr 1; ring
  simp_rw [hr'_split]
  have hpull : ∫ ξ : ℝ, (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
      ((r' : ℂ)⁻¹ * (r' : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      (r' : ℂ)⁻¹ * ∫ ξ : ℝ, (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) * (r' : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ξ => by ring)
  rw [hpull, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc,
    ← inv_add_eq_mellin_integral (μ.hr_pos i) hr'_pos]
  push_cast; rw [mul_inv]; rfl

private lemma mellin_term3 {lam : ℝ} (hlam : 0 < lam) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, (∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)) *
        (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ((∫ r in Ioi lam, ∫ r' in Ioi lam, (r * r' * (r + r'))⁻¹ : ℝ) : ℂ) := by
  have hFub1 : Integrable (Function.uncurry fun (ξ : ℝ) (p : ℝ × ℝ) =>
      (p.1 : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ) * (p.2 : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ))
      (volume.prod ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam)))) := by
    have h1 : Integrable (fun ξ : ℝ => Real.pi / Real.cosh (Real.pi * ξ)) :=
      ((integrable_inv_cosh Real.pi_pos).const_mul Real.pi).congr (Eventually.of_forall fun ξ => by ring)
    have h2 : Integrable (fun p : ℝ × ℝ => p.1 ^ (-(3 / 2 : ℝ)) * p.2 ^ (-(3 / 2 : ℝ)))
        ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam).mul_prod
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam)
    refine (h1.mul_prod h2).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_prod_univ_Ioi_Ioi] with q ⟨hq1, hq2⟩
    have hr1 : 0 < q.2.1 := lt_trans hlam hq1
    have hr2 : 0 < q.2.2 := lt_trans hlam hq2
    have hre1 : (-(3 / 2 : ℂ) + I * q.1).re = -(3 / 2 : ℝ) := by simp
    have hre2 : (-(3 / 2 : ℂ) - I * q.1).re = -(3 / 2 : ℝ) := by simp
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos hr1, Complex.norm_cpow_eq_rpow_re_of_pos hr2,
      hre1, hre2]
    ring_nf; exact le_rfl
  have heq_in : ∀ ξ : ℝ, (∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)) *
      (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) *
      ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, (p.1 : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ) * (p.2 : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ)
        ∂((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) := fun ξ => by
    rw [← integral_prod_mul, ← integral_mul_const]
  simp_rw [heq_in]
  rw [integral_integral_swap hFub1, ← integral_const_mul]
  have hprod_eval : ∫ p : ℝ × ℝ, (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, (p.1 : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ) * (p.2 : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ))
      ∂((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) =
      ∫ p : ℝ × ℝ, ((p.1 * p.2 * (p.1 + p.2))⁻¹ : ℂ)
      ∂((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_prod_Ioi] with p ⟨hp1, hp2⟩
    have hr1 : 0 < p.1 := lt_trans hlam hp1
    have hr2 : 0 < p.2 := lt_trans hlam hp2
    have hsplit1 : ∀ ξ : ℝ, (p.1 : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ) =
        (p.1 : ℂ)⁻¹ * (p.1 : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) := fun ξ => by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (by exact_mod_cast hr1.ne')]; congr 1; ring
    have hsplit2 : ∀ ξ : ℝ, (p.2 : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) =
        (p.2 : ℂ)⁻¹ * (p.2 : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) := fun ξ => by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (by exact_mod_cast hr2.ne')]; congr 1; ring
    simp_rw [hsplit1, hsplit2]
    have hpull : ∫ ξ : ℝ, (p.1 : ℂ)⁻¹ * (p.1 : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
        ((p.2 : ℂ)⁻¹ * (p.2 : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ)) *
        ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) =
        ((p.1 : ℂ)⁻¹ * (p.2 : ℂ)⁻¹) *
          ∫ ξ : ℝ, (p.1 : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) * (p.2 : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) *
            ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ξ => by ring)
    rw [hpull, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc,
      ← inv_add_eq_mellin_integral hr1 hr2]
    push_cast; rw [mul_inv, mul_inv]
  rw [hprod_eval]
  have hint_real : Integrable (fun p : ℝ × ℝ => (p.1 * p.2 * (p.1 + p.2))⁻¹)
      ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) := by
    have hdom2 : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 ^ (-(3 / 2 : ℝ)) * p.2 ^ (-(3 / 2 : ℝ))))
        ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam).mul_prod
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam)).const_mul _
    refine hdom2.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_prod_Ioi] with p ⟨hp1, hp2⟩
    have hr1 : 0 < p.1 := lt_trans hlam hp1
    have hr2 : 0 < p.2 := lt_trans hlam hp2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (mul_pos hr1 hr2) (add_pos hr1 hr2)).le)]
    have ham : 2 * (p.1 ^ (1 / 2 : ℝ) * p.2 ^ (1 / 2 : ℝ)) ≤ p.1 + p.2 := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      nlinarith [sq_nonneg (Real.sqrt p.1 - Real.sqrt p.2), Real.sq_sqrt hr1.le, Real.sq_sqrt hr2.le]
    have hmul : 2 * (p.1 ^ (3 / 2 : ℝ) * p.2 ^ (3 / 2 : ℝ)) ≤ p.1 * p.2 * (p.1 + p.2) := by
      have hp1_32 : p.1 * p.1 ^ (1 / 2 : ℝ) = p.1 ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one p.1]
        rw [← Real.rpow_add hr1]; norm_num
      have hp2_32 : p.2 * p.2 ^ (1 / 2 : ℝ) = p.2 ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one p.2]
        rw [← Real.rpow_add hr2]; norm_num
      have := mul_le_mul_of_nonneg_left ham (mul_pos hr1 hr2).le
      rw [show p.1 * p.2 * (2 * (p.1 ^ (1 / 2 : ℝ) * p.2 ^ (1 / 2 : ℝ))) =
        2 * ((p.1 * p.1 ^ (1 / 2 : ℝ)) * (p.2 * p.2 ^ (1 / 2 : ℝ))) by ring, hp1_32, hp2_32] at this
      exact this
    calc (p.1 * p.2 * (p.1 + p.2))⁻¹
        ≤ (2 * (p.1 ^ (3 / 2 : ℝ) * p.2 ^ (3 / 2 : ℝ)))⁻¹ := inv_anti₀ (by positivity) hmul
      _ = (1 / 2 : ℝ) * (p.1 ^ (-(3 / 2 : ℝ)) * p.2 ^ (-(3 / 2 : ℝ))) := by
          rw [Real.rpow_neg hr1.le, Real.rpow_neg hr2.le]; ring
  rw [show (fun p : ℝ × ℝ => ((p.1 * p.2 * (p.1 + p.2))⁻¹ : ℂ)) =
      fun p : ℝ × ℝ => (((p.1 * p.2 * (p.1 + p.2))⁻¹ : ℝ) : ℂ) by ext p; push_cast; rfl]
  exact integral_ofReal.trans (congrArg (fun x : ℝ => (x : ℂ)) (integral_prod _ hint_real))

private lemma integrable_exp_prod_Ioi {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
      Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam)))) := by
  rw [integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_prod_Ioi] with p ⟨hp1, hp2⟩
    dsimp only [Function.uncurry]
    exact (integrable_exp_rate (add_pos (lt_trans hlam hp1) (lt_trans hlam hp2))).div_const _
  · have hdom : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 ^ (-(3 / 2 : ℝ)) * p.2 ^ (-(3 / 2 : ℝ))))
        ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam).mul_prod
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hlam)).const_mul _
    refine hdom.mono' (StronglyMeasurable.integral_prod_left
      ((by fun_prop : Measurable (fun q : ℝ × (ℝ × ℝ) => ‖Real.exp (-(q.2.1 + q.2.2) * q.1) / (q.2.1 * q.2.2)‖)).stronglyMeasurable)).aestronglyMeasurable ?_
    filter_upwards [ae_prod_Ioi] with p ⟨hp1, hp2⟩
    have hr1 : 0 < p.1 := lt_trans hlam hp1
    have hr2 : 0 < p.2 := lt_trans hlam hp2
    have heval : ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2)‖ =
        (p.1 * p.2 * (p.1 + p.2))⁻¹ := by
      have h1 : ∀ t ∈ Ioi (0 : ℝ), ‖Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2)‖ =
          Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2) :=
        fun t _ => Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (mul_pos hr1 hr2).le)
      rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_div, integral_exp_rate (add_pos hr1 hr2),
        div_eq_mul_inv, ← mul_inv, mul_comm]
    change ‖∫ t in Ioi (0 : ℝ), ‖Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2)‖‖ ≤ _
    rw [heval, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (mul_pos hr1 hr2) (add_pos hr1 hr2)).le)]
    have ham : 2 * (p.1 ^ (1 / 2 : ℝ) * p.2 ^ (1 / 2 : ℝ)) ≤ p.1 + p.2 := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      nlinarith [sq_nonneg (Real.sqrt p.1 - Real.sqrt p.2), Real.sq_sqrt hr1.le, Real.sq_sqrt hr2.le]
    have hmul : 2 * (p.1 ^ (3 / 2 : ℝ) * p.2 ^ (3 / 2 : ℝ)) ≤ p.1 * p.2 * (p.1 + p.2) := by
      have hp1_32 : p.1 * p.1 ^ (1 / 2 : ℝ) = p.1 ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one p.1]
        rw [← Real.rpow_add hr1]; norm_num
      have hp2_32 : p.2 * p.2 ^ (1 / 2 : ℝ) = p.2 ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one p.2]
        rw [← Real.rpow_add hr2]; norm_num
      have := mul_le_mul_of_nonneg_left ham (mul_pos hr1 hr2).le
      rw [show p.1 * p.2 * (2 * (p.1 ^ (1 / 2 : ℝ) * p.2 ^ (1 / 2 : ℝ))) =
        2 * ((p.1 * p.1 ^ (1 / 2 : ℝ)) * (p.2 * p.2 ^ (1 / 2 : ℝ))) by ring, hp1_32, hp2_32] at this
      exact this
    calc (p.1 * p.2 * (p.1 + p.2))⁻¹
        ≤ (2 * (p.1 ^ (3 / 2 : ℝ) * p.2 ^ (3 / 2 : ℝ)))⁻¹ := inv_anti₀ (by positivity) hmul
      _ = (1 / 2 : ℝ) * (p.1 ^ (-(3 / 2 : ℝ)) * p.2 ^ (-(3 / 2 : ℝ))) := by
          rw [Real.rpow_neg hr1.le, Real.rpow_neg hr2.le]; ring

private lemma mellin_lhs_expand {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2 =
      (∑ i : Fin m, ∑ j : Fin m, μ.p i * μ.p j / (μ.r i + μ.r j)) -
        2 * c * (∑ i : Fin m, μ.p i * ∫ r' in Ioi lam, (r' * (μ.r i + r'))⁻¹) +
        c ^ 2 * ∫ r in Ioi lam, ∫ r' in Ioi lam, (r * r' * (r + r'))⁻¹ := by
  have hE1_rep : ∀ t > 0, expIntE1 (lam * t) = ∫ r in Ioi lam, Real.exp (-r * t) / r := by
    intro t ht
    unfold expIntE1
    have hcomp := integral_comp_mul_left_Ioi (g := fun v : ℝ => Real.exp (-v) / v) lam ht
    rw [smul_eq_mul] at hcomp
    have hrew : ∫ r in Ioi lam, Real.exp (-(t * r)) / (t * r) =
        t⁻¹ * ∫ r in Ioi lam, Real.exp (-r * t) / r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [mul_comm t r]; field_simp [ht.ne']
    rw [hrew] at hcomp
    rw [mul_comm lam t]
    exact (mul_left_cancel₀ (inv_ne_zero ht.ne') hcomp).symm
  have hFub_E := integrable_exp_prod_Ioi hlam
  have hS_sq : ∫ t in Ioi (0 : ℝ), finiteSurvival μ t ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, μ.p i * μ.p j / (μ.r i + μ.r j) := by
    have heq : ∀ t, finiteSurvival μ t ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (μ.p i * μ.p j) * Real.exp (-(μ.r i + μ.r j) * t) := fun t => by
      unfold finiteSurvival; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show -(μ.r i + μ.r j) * t = -μ.r i * t + -μ.r j * t by ring, Real.exp_add]; ring
    simp_rw [heq]
    rw [integral_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ =>
      (integrable_exp_rate (add_pos (μ.hr_pos i) (μ.hr_pos j))).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum' _ fun j _ => (integrable_exp_rate (add_pos (μ.hr_pos i) (μ.hr_pos j))).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_exp_rate (add_pos (μ.hr_pos i) (μ.hr_pos j)), div_eq_mul_inv]
  have hS_E1 : ∫ t in Ioi (0 : ℝ), finiteSurvival μ t * expIntE1 (lam * t) =
      ∑ i : Fin m, μ.p i * ∫ r' in Ioi lam, (r' * (μ.r i + r'))⁻¹ := by
    have heq : ∀ t ∈ Ioi (0 : ℝ), finiteSurvival μ t * expIntE1 (lam * t) =
        ∑ i : Fin m, μ.p i * ∫ r' in Ioi lam, Real.exp (-(μ.r i + r') * t) / r' := fun t ht => by
      rw [hE1_rep t ht]; unfold finiteSurvival; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r' _ => ?_
      rw [show -(μ.r i + r') * t = -μ.r i * t + -r' * t by ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hFub_i : ∀ i : Fin m, Integrable (Function.uncurry fun (t : ℝ) (r' : ℝ) => Real.exp (-(μ.r i + r') * t) / r')
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi lam))) := fun i => by
      rw [integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r' hr'
        dsimp only [Function.uncurry]
        exact (integrable_exp_rate (add_pos (μ.hr_pos i) (lt_trans hlam hr'))).div_const r'
      · have hdom : IntegrableOn (fun r' : ℝ => r' ^ (-(2 : ℝ))) (Ioi lam) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hlam
        refine hdom.mono' (StronglyMeasurable.integral_prod_left
          ((by fun_prop : Measurable (fun p : ℝ × ℝ => ‖Real.exp (-(μ.r i + p.2) * p.1) / p.2‖)).stronglyMeasurable)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r' hr'
        have hr'_pos : 0 < r' := lt_trans hlam hr'
        have heval : ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(μ.r i + r') * t) / r'‖ = (r' * (μ.r i + r'))⁻¹ := by
          have h1 : ∀ t ∈ Ioi (0 : ℝ), ‖Real.exp (-(μ.r i + r') * t) / r'‖ = Real.exp (-(μ.r i + r') * t) / r' :=
            fun t _ => Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hr'_pos.le)
          rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_div, integral_exp_rate (add_pos (μ.hr_pos i) hr'_pos),
            div_eq_mul_inv, ← mul_inv, mul_comm]
        change ‖∫ t in Ioi (0 : ℝ), ‖Real.exp (-(μ.r i + r') * t) / r'‖‖ ≤ r' ^ (-(2 : ℝ))
        rw [heval, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hr'_pos (add_pos (μ.hr_pos i) hr'_pos)).le)]
        calc (r' * (μ.r i + r'))⁻¹ ≤ (r' * r')⁻¹ := inv_anti₀ (mul_pos hr'_pos hr'_pos)
              (mul_le_mul_of_nonneg_left (by linarith [μ.hr_pos i]) hr'_pos.le)
          _ = r' ^ (-(2 : ℝ)) := by rw [← sq, Real.rpow_neg hr'_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hint_i : ∀ i : Fin m, IntegrableOn (fun t => μ.p i * ∫ r' in Ioi lam, Real.exp (-(μ.r i + r') * t) / r') (Ioi (0 : ℝ)) :=
      fun i => (hFub_i i).integral_prod_left.const_mul (μ.p i)
    rw [integral_finset_sum' _ fun i _ => hint_i i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_integral_swap (hFub_i i)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r' hr' => ?_
    rw [integral_div, integral_exp_rate (add_pos (μ.hr_pos i) (lt_trans hlam hr')), div_eq_mul_inv, ← mul_inv, mul_comm]
  have hE1_sq : ∫ t in Ioi (0 : ℝ), expIntE1 (lam * t) ^ 2 =
      ∫ r in Ioi lam, ∫ r' in Ioi lam, (r * r' * (r + r'))⁻¹ := by
    have heq : ∀ t ∈ Ioi (0 : ℝ), expIntE1 (lam * t) ^ 2 =
        ∫ p : ℝ × ℝ, Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2)
          ∂((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) := fun t ht => by
      rw [sq, hE1_rep t ht, ← integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [show -(p.1 + p.2) * t = -p.1 * t + -p.2 * t by ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_integral_swap hFub_E]
    have hinner : ∫ p : ℝ × ℝ, (∫ t in Ioi (0 : ℝ), Real.exp (-(p.1 + p.2) * t) / (p.1 * p.2))
        ∂((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) =
        ∫ p : ℝ × ℝ, (p.1 * p.2 * (p.1 + p.2))⁻¹
        ∂((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_prod_Ioi] with p ⟨hp1, hp2⟩
      rw [integral_div, integral_exp_rate (add_pos (lt_trans hlam hp1) (lt_trans hlam hp2)),
        div_eq_mul_inv, ← mul_inv, mul_comm]
    rw [hinner]
    have hint_p : Integrable (fun p : ℝ × ℝ => (p.1 * p.2 * (p.1 + p.2))⁻¹)
        ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi lam))) := by
      refine hFub_E.integral_prod_right.congr ?_
      filter_upwards [ae_prod_Ioi] with p ⟨hp1, hp2⟩
      dsimp only [Function.uncurry]
      rw [integral_div, integral_exp_rate (add_pos (lt_trans hlam hp1) (lt_trans hlam hp2)),
        div_eq_mul_inv, ← mul_inv, mul_comm]
    exact integral_prod _ hint_p
  have hS_sq_int : IntegrableOn (fun t => finiteSurvival μ t ^ 2) (Ioi (0 : ℝ)) := by
    have heq : ∀ t, finiteSurvival μ t ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (μ.p i * μ.p j) * Real.exp (-(μ.r i + μ.r j) * t) := fun t => by
      unfold finiteSurvival; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show -(μ.r i + μ.r j) * t = -μ.r i * t + -μ.r j * t by ring, Real.exp_add]; ring
    simp_rw [heq]
    exact integrable_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ =>
      (integrable_exp_rate (add_pos (μ.hr_pos i) (μ.hr_pos j))).const_mul _
  have hE1_sq_int : IntegrableOn (fun t => expIntE1 (lam * t) ^ 2) (Ioi (0 : ℝ)) := by
    refine hFub_E.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [sq, hE1_rep t ht, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [show -(p.1 + p.2) * t = -p.1 * t + -p.2 * t by ring, Real.exp_add]; ring
  have hSE_int : IntegrableOn (fun t => finiteSurvival μ t * expIntE1 (lam * t)) (Ioi (0 : ℝ)) := by
    have hE1_ae : AEStronglyMeasurable (fun t => expIntE1 (lam * t)) (volume.restrict (Ioi (0 : ℝ))) := by
      have hm : StronglyMeasurable (fun t : ℝ => ∫ r in Ioi lam, Real.exp (-r * t) / r) :=
        StronglyMeasurable.integral_prod_right
          ((by fun_prop : Measurable (fun p : ℝ × ℝ => Real.exp (-p.2 * p.1) / p.2)).stronglyMeasurable)
      exact hm.aestronglyMeasurable.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hE1_rep t ht).symm)
    have hS_ae : AEStronglyMeasurable (fun t => finiteSurvival μ t) (volume.restrict (Ioi (0 : ℝ))) :=
      (by unfold finiteSurvival; fun_prop : Measurable _).aestronglyMeasurable
    refine ((hS_sq_int.add hE1_sq_int).div_const 2).mono' (hS_ae.mul hE1_ae) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ finiteSurvival μ t * expIntE1 (lam * t) :=
      mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp_pos i).le (Real.exp_nonneg _))
        (expIntE1_nonneg (mul_pos hlam ht))
    rw [Real.norm_of_nonneg hnn]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (finiteSurvival μ t - expIntE1 (lam * t))]
  have hsq : (fun t => (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2) =
      fun t => finiteSurvival μ t ^ 2 - (2 * c) * (finiteSurvival μ t * expIntE1 (lam * t)) +
        c ^ 2 * expIntE1 (lam * t) ^ 2 := by ext t; ring
  have hsub : IntegrableOn (fun t => finiteSurvival μ t ^ 2 -
      (2 * c) * (finiteSurvival μ t * expIntE1 (lam * t))) (Ioi (0 : ℝ)) :=
    hS_sq_int.sub (hSE_int.const_mul _)
  rw [hsq, integral_add hsub (hE1_sq_int.const_mul _),
    integral_sub hS_sq_int (hSE_int.const_mul _), integral_const_mul, integral_const_mul,
    hS_sq, hS_E1, hE1_sq]

/-- **Mellin–Plancherel Identity (Direct Fubini Proof):**
For any `μ : FiniteRateInput m`, `c > 0`, `lam > 0`,
`∫₀^∞ [S(t) - c E₁(λ t)]² dt = (1 / (2 π)) * ∫_{-∞}^∞ ‖mHat μ c lam ξ‖² * (π / cosh(π ξ)) dξ`. -/
theorem mellin_plancherel_identity {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Integrable (fun ξ : ℝ => ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ))) ∧
      ∫ t in Ioi (0 : ℝ), (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2 =
        (1 / (2 * Real.pi)) *
          ∫ ξ : ℝ, ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) := by
  let B := (∑ i : Fin m, μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ))) + 2 * c * lam ^ (-(1 / 2 : ℝ))
  have hB_nn : 0 ≤ B := add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp_pos i).le (Real.rpow_nonneg (μ.hr_pos i).le _))
    (mul_nonneg (mul_nonneg zero_le_two hc.le) (Real.rpow_nonneg hlam.le _))
  have hmHat_meas : Measurable (mHat μ c lam) := by
    unfold mHat
    have h1 : Measurable (fun ξ : ℝ => ∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ)) := by
      fun_prop
    have h2 : Measurable (fun ξ : ℝ => ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)) :=
      (StronglyMeasurable.integral_prod_right
        ((by fun_prop : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-(3 / 2 : ℂ) + I * p.1))).stronglyMeasurable)).measurable
    exact h1.sub (measurable_const.mul h2)
  have hRHS_int : Integrable (fun ξ : ℝ => ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ))) := by
    have hdom : Integrable (fun ξ : ℝ => (B ^ 2 * Real.pi) * (Real.cosh (Real.pi * ξ))⁻¹) :=
      (integrable_inv_cosh Real.pi_pos).const_mul _
    refine hdom.mono' ((hmHat_meas.norm.pow_const 2).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hnb := norm_mHat_le μ hc hlam ξ
    calc ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ))
        ≤ B ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) :=
          mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (mHat μ c lam ξ)]) hnb) (by positivity)
      _ = (B ^ 2 * Real.pi) * (Real.cosh (Real.pi * ξ))⁻¹ := by ring
  refine ⟨hRHS_int, ?_⟩
  have hT1 := mellin_term1 μ
  have hT2 := mellin_term2 μ hlam
  have hT3 := mellin_term3 hlam
  have hLHS_exp := mellin_lhs_expand μ (c := c) hlam
  -- Now compare RHS in ℂ!
  have hRHS_eq : (((1 / (2 * Real.pi)) *
        ∫ ξ : ℝ, ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) : ℝ) : ℂ) =
      (((∑ i : Fin m, ∑ j : Fin m, μ.p i * μ.p j / (μ.r i + μ.r j)) -
        2 * c * (∑ i : Fin m, μ.p i * ∫ r' in Ioi lam, (r' * (μ.r i + r'))⁻¹) +
        c ^ 2 * ∫ r in Ioi lam, ∫ r' in Ioi lam, (r * r' * (r + r'))⁻¹ : ℝ) : ℂ) := by
    -- Express ‖mHat ξ‖² = mHat ξ * conj (mHat ξ) and expand into T1, T2, conj(T2), T3!
    let A : ℝ → ℂ := fun ξ => ∑ i : Fin m, (μ.p i : ℂ) * (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ)
    let B_int : ℝ → ℂ := fun ξ => ∫ r in Ioi lam, (r : ℂ) ^ (-(3 / 2 : ℂ) + I * ξ)
    let W : ℝ → ℂ := fun ξ => ((Real.pi / Real.cosh (Real.pi * ξ) : ℝ) : ℂ)
    have hnorm_sq : ∀ ξ : ℝ, ((‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) : ℝ) : ℂ) =
        A ξ * starRingEnd ℂ (A ξ) * W ξ - (c : ℂ) * (A ξ * starRingEnd ℂ (B_int ξ) * W ξ) -
        (c : ℂ) * (starRingEnd ℂ (A ξ * starRingEnd ℂ (B_int ξ) * W ξ)) +
        (c : ℂ) ^ 2 * (B_int ξ * starRingEnd ℂ (B_int ξ) * W ξ) := fun ξ => by
      have hm : mHat μ c lam ξ = A ξ - (c : ℂ) * B_int ξ := rfl
      have hW_conj : starRingEnd ℂ (W ξ) = W ξ := Complex.conj_ofReal _
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hm, map_sub, map_mul,
        Complex.conj_ofReal]
      have hconj_AB : starRingEnd ℂ (A ξ * starRingEnd ℂ (B_int ξ) * W ξ) =
          B_int ξ * starRingEnd ℂ (A ξ) * W ξ := by
        rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hW_conj]; ring
      rw [hconj_AB]; ring
    -- Integrability of each piece (bounded by const / cosh(π ξ))
    have hA_bd : ∀ ξ : ℝ, ‖A ξ‖ ≤ ∑ i : Fin m, μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ)) := fun ξ => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.hp_pos i).le,
        Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i)]; simp
    have hB_bd : ∀ ξ : ℝ, ‖B_int ξ‖ ≤ 2 * lam ^ (-(1 / 2 : ℝ)) := fun ξ => by
      have hre : (-(3 / 2 : ℂ) + I * ξ).re = -(3 / 2 : ℝ) := by simp
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [setIntegral_congr_fun measurableSet_Ioi fun r hr => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hlam hr), hre],
        integral_rpow_neg_three_halves hlam]
    have hA_meas : Measurable A := by dsimp [A]; fun_prop
    have hB_meas : Measurable B_int :=
      (StronglyMeasurable.integral_prod_right
        ((by fun_prop : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-(3 / 2 : ℂ) + I * p.1))).stronglyMeasurable)).measurable
    have hW_meas : Measurable W := by dsimp [W]; fun_prop
    have hint_AA : Integrable (fun ξ => A ξ * starRingEnd ℂ (A ξ) * W ξ) := by
      let M_A := ∑ i : Fin m, μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ))
      refine ((integrable_inv_cosh Real.pi_pos).const_mul (M_A ^ 2 * Real.pi)).mono'
        ((hA_meas.mul (continuous_conj.measurable.comp hA_meas)).mul hW_meas).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := hA_bd ξ
      have hnn : 0 ≤ M_A := Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp_pos i).le (Real.rpow_nonneg (μ.hr_pos i).le _)
      calc ‖A ξ‖ * ‖A ξ‖ * (Real.pi / Real.cosh (Real.pi * ξ))
          ≤ M_A * M_A * (Real.pi / Real.cosh (Real.pi * ξ)) := by gcongr
        _ = M_A ^ 2 * Real.pi * (Real.cosh (Real.pi * ξ))⁻¹ := by ring
    have hint_AB : Integrable (fun ξ => A ξ * starRingEnd ℂ (B_int ξ) * W ξ) := by
      let M_A := ∑ i : Fin m, μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ))
      let M_B := 2 * lam ^ (-(1 / 2 : ℝ))
      refine ((integrable_inv_cosh Real.pi_pos).const_mul (M_A * M_B * Real.pi)).mono'
        ((hA_meas.mul (continuous_conj.measurable.comp hB_meas)).mul hW_meas).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := hA_bd ξ; have h2 := hB_bd ξ
      have hnnA : 0 ≤ M_A := Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp_pos i).le (Real.rpow_nonneg (μ.hr_pos i).le _)
      have hnnB : 0 ≤ M_B := by positivity
      calc ‖A ξ‖ * ‖B_int ξ‖ * (Real.pi / Real.cosh (Real.pi * ξ))
          ≤ M_A * M_B * (Real.pi / Real.cosh (Real.pi * ξ)) := by gcongr
        _ = M_A * M_B * Real.pi * (Real.cosh (Real.pi * ξ))⁻¹ := by ring
    have hint_BB : Integrable (fun ξ => B_int ξ * starRingEnd ℂ (B_int ξ) * W ξ) := by
      let M_B := 2 * lam ^ (-(1 / 2 : ℝ))
      refine ((integrable_inv_cosh Real.pi_pos).const_mul (M_B ^ 2 * Real.pi)).mono'
        ((hB_meas.mul (continuous_conj.measurable.comp hB_meas)).mul hW_meas).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 := hB_bd ξ
      have hnnB : 0 ≤ M_B := by positivity
      calc ‖B_int ξ‖ * ‖B_int ξ‖ * (Real.pi / Real.cosh (Real.pi * ξ))
          ≤ M_B * M_B * (Real.pi / Real.cosh (Real.pi * ξ)) := by gcongr
        _ = M_B ^ 2 * Real.pi * (Real.cosh (Real.pi * ξ))⁻¹ := by ring
    -- Evaluate ∫ AB*W via hT2
    have hAB_eval : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, A ξ * starRingEnd ℂ (B_int ξ) * W ξ =
        ((∑ i : Fin m, μ.p i * ∫ r' in Ioi lam, (r' * (μ.r i + r'))⁻¹ : ℝ) : ℂ) := by
      have hstarB : ∀ ξ : ℝ, starRingEnd ℂ (B_int ξ) = ∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) := fun ξ => by
        dsimp [B_int]; rw [← integral_conj]
        refine setIntegral_congr_fun measurableSet_Ioi fun r' hr' => ?_
        have h := (Complex.cpow_conj (r' : ℂ) (-(3 / 2 : ℂ) + I * ξ)
          (by rw [Complex.arg_ofReal_of_nonneg (lt_trans hlam hr').le]; exact Real.pi_pos.ne)).symm
        simpa [Complex.conj_ofReal, map_ofNat, sub_eq_add_neg] using h
      have hsplit : ∀ ξ : ℝ, A ξ * starRingEnd ℂ (B_int ξ) * W ξ =
          ∑ i : Fin m, (μ.p i : ℂ) * ((μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
            (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) * W ξ) := fun ξ => by
        dsimp [A]; rw [hstarB ξ, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hsplit]
      have hint_i : ∀ i : Fin m, Integrable (fun ξ : ℝ =>
          (μ.p i : ℂ) * ((μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
            (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) * W ξ)) := fun i => by
        let M_B := 2 * lam ^ (-(1 / 2 : ℝ))
        have hmeas_i : Measurable (fun ξ : ℝ =>
            (μ.p i : ℂ) * ((μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ) *
              (∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) * W ξ)) := by
          have h1 : Measurable (fun ξ : ℝ => ∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)) :=
            (StronglyMeasurable.integral_prod_right
              ((by fun_prop : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-(3 / 2 : ℂ) - I * p.1))).stronglyMeasurable)).measurable
          have h0 : Measurable (fun ξ : ℝ => (μ.r i : ℂ) ^ (-(1 / 2 : ℂ) + I * ξ)) := by fun_prop
          exact measurable_const.mul ((h0.mul h1).mul hW_meas)
        refine ((integrable_inv_cosh Real.pi_pos).const_mul (μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ)) * M_B * Real.pi)).mono'
          hmeas_i.aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.hp_pos i).le,
          Complex.norm_cpow_eq_rpow_re_of_pos (μ.hr_pos i), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp only [add_re, neg_re, div_ofNat_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
          mul_zero, sub_self, add_zero]
        have hB' : ‖∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)‖ ≤ M_B := by
          rw [← hstarB ξ, RCLike.norm_conj]; exact hB_bd ξ
        have hpi_nn : 0 ≤ μ.p i := (μ.hp_pos i).le
        have hri_nn : 0 ≤ (μ.r i) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (μ.hr_pos i).le _
        have hW_nn : 0 ≤ Real.pi / Real.cosh (Real.pi * ξ) := by positivity
        calc μ.p i * ((μ.r i) ^ (-(1 / 2 : ℝ)) * ‖∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ)‖ *
              (Real.pi / Real.cosh (Real.pi * ξ)))
            ≤ μ.p i * ((μ.r i) ^ (-(1 / 2 : ℝ)) * M_B * (Real.pi / Real.cosh (Real.pi * ξ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hB' hri_nn) hW_nn) hpi_nn
          _ = μ.p i * (μ.r i) ^ (-(1 / 2 : ℝ)) * M_B * Real.pi * (Real.cosh (Real.pi * ξ))⁻¹ := by ring
      rw [integral_finset_sum' _ fun i _ => hint_i i, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc, hT2 i, Complex.ofReal_mul]
    have hstarA : ∀ ξ : ℝ, starRingEnd ℂ (A ξ) =
        ∑ j : Fin m, (μ.p j : ℂ) * (μ.r j : ℂ) ^ (-(1 / 2 : ℂ) - I * ξ) := fun ξ => by
      dsimp [A]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      have h := (Complex.cpow_conj (μ.r j : ℂ) (-(1 / 2 : ℂ) + I * ξ)
        (by rw [Complex.arg_ofReal_of_nonneg (μ.hr_pos j).le]; exact Real.pi_pos.ne)).symm
      simpa [Complex.conj_ofReal, map_ofNat, sub_eq_add_neg] using h
    have hstarB : ∀ ξ : ℝ, starRingEnd ℂ (B_int ξ) =
        ∫ r' in Ioi lam, (r' : ℂ) ^ (-(3 / 2 : ℂ) - I * ξ) := fun ξ => by
      dsimp [B_int]; rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun r' hr' => ?_
      have h := (Complex.cpow_conj (r' : ℂ) (-(3 / 2 : ℂ) + I * ξ)
        (by rw [Complex.arg_ofReal_of_nonneg (lt_trans hlam hr').le]; exact Real.pi_pos.ne)).symm
      simpa [Complex.conj_ofReal, map_ofNat, sub_eq_add_neg] using h
    have hlift : ((∫ ξ : ℝ, ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) : ℝ) : ℂ) =
        ∫ ξ : ℝ, ((‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, one_div, hlift]
    simp_rw [hnorm_sq]
    have hint_AB_conj : Integrable (fun ξ => starRingEnd ℂ (A ξ * starRingEnd ℂ (B_int ξ) * W ξ)) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_AB
    have hsub1 : Integrable (fun ξ => A ξ * starRingEnd ℂ (A ξ) * W ξ -
        (c : ℂ) * (A ξ * starRingEnd ℂ (B_int ξ) * W ξ)) := hint_AA.sub (hint_AB.const_mul _)
    have hsub2 : Integrable (fun ξ => A ξ * starRingEnd ℂ (A ξ) * W ξ -
        (c : ℂ) * (A ξ * starRingEnd ℂ (B_int ξ) * W ξ) -
        (c : ℂ) * starRingEnd ℂ (A ξ * starRingEnd ℂ (B_int ξ) * W ξ)) :=
      hsub1.sub (hint_AB_conj.const_mul _)
    rw [integral_add hsub2 (hint_BB.const_mul _),
      integral_sub hsub1 (hint_AB_conj.const_mul _),
      integral_sub hint_AA (hint_AB.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_conj]
    have h1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, A ξ * starRingEnd ℂ (A ξ) * W ξ =
        ((∑ i : Fin m, ∑ j : Fin m, μ.p i * μ.p j / (μ.r i + μ.r j) : ℝ) : ℂ) := by
      simp_rw [hstarA]; rw [hT1]; push_cast; rfl
    have h3 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, B_int ξ * starRingEnd ℂ (B_int ξ) * W ξ =
        ((∫ r in Ioi lam, ∫ r' in Ioi lam, (r * r' * (r + r'))⁻¹ : ℝ) : ℂ) := by
      simp_rw [hstarB]; exact hT3
    have h2_conj : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (∫ ξ : ℝ, A ξ * starRingEnd ℂ (B_int ξ) * W ξ) =
        ((∑ i : Fin m, μ.p i * ∫ r' in Ioi lam, (r' * (μ.r i + r'))⁻¹ : ℝ) : ℂ) := by
      have h := congrArg (starRingEnd ℂ) hAB_eval
      rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal] at h
      exact h
    push_cast at h1 hAB_eval h2_conj h3 ⊢
    linear_combination h1 - (c : ℂ) * hAB_eval - (c : ℂ) * h2_conj + (c : ℂ) ^ 2 * h3
  rw [hLHS_exp]
  exact (Complex.ofReal_injective hRHS_eq).symm

/-- **Weighted Mellin–Plancherel Energy Bound (eq. (37)) for the Actual Optimal Law:**
For every `P > 0` with `deriv rayleighCapacity P ≤ 1`,
`∫_{-∞}^∞ ‖mHat (opt.law P hP).toFiniteRateInput c lam ξ‖² * (π / cosh(π ξ)) dξ ≤ 8 π c`. -/
theorem mellin_plancherel_energy_bound_actual (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (hlam1 : deriv rayleighCapacity P ≤ 1) :
    let μ := (opt.law P hP).toFiniteRateInput
    let lam := deriv rayleighCapacity P
    let c := (optScaleM opt P)⁻¹
    Integrable (fun ξ : ℝ => ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ))) ∧
      ∫ ξ : ℝ, ‖mHat μ c lam ξ‖ ^ 2 * (Real.pi / Real.cosh (Real.pi * ξ)) ≤ 8 * Real.pi * c := by
  intro μ lam c
  have : NeZero (opt.card P) := ⟨by have := optimal_card_ge_two opt hP; omega⟩
  have hlam0 : 0 < lam := deriv_rayleighCapacity_pos opt hP
  have hc0 : 0 < c := inv_pos.mpr (Real.exp_pos _)
  obtain ⟨hint, hid⟩ := mellin_plancherel_identity μ hc0 hlam0
  have hl2 := uniform_l2_survival_bound_actual opt hP hlam1
  dsimp only at hl2
  refine ⟨hint, ?_⟩
  rw [hid] at hl2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul := mul_le_mul_of_nonneg_left hl2 hpi.le
  rw [← mul_assoc, one_div, mul_inv_cancel₀ hpi.ne', one_mul] at hmul
  linarith

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
