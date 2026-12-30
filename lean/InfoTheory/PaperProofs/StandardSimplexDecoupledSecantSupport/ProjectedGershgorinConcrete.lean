import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.ProjectedGershgorin
import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.IntegrabilityAndTail

/-!
# Concrete Lemma 7 (`lem:gershgorin`) Wrapper

Specializes the abstract building blocks of `ProjectedGershgorin.lean`
(`congruence_gershgorin_quadForm_le`, `projected_gram_duality`,
`radial_quadratic_from_finite_and_tail`) together with `monomial_tail_bound_L2`
(Proposition 3) to the exact objects of Lemma 7 (`lem:gershgorin`):
- active modes `I_+` represented by an injective index map `idx : Fin m → Fin N`,
- monomial basis `φ_a(x) = x ^ (idx a).1`,
- balance weight `h_ρ(x) = exp (ρ^2 * x^2)`,
- radial diagonal weight `D_sec(ρ, x) = radialDiagWeight ρ x`,
- dominating measure `ν_ρ` on `(0, ∞)`,
- integer congruence matrix `P : Matrix (Fin m) (Fin m) ℤ`,
- `λ = 1 - epsTail ρ_L ρ_U N tau_N_hi - 10⁻⁵ > 0`,
to yield `(eq:radial-goal)` directly for every `ρ ∈ [ρ_l, ρ_u]` and every
balanced `f ∈ L²(D_sec dμ)`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Finset BigOperators
open scoped Matrix

/-- Radial probability measure `dμ(x) = 2 x e^{-x²} dx` on `(0, ∞)`. -/
noncomputable def radialMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (2 * x * exp (-x ^ 2)))

private lemma measurable_radialWeight :
    Measurable (fun x : ℝ => ENNReal.ofReal (2 * x * exp (-x ^ 2))) :=
  ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x : ℝ => 2 * x * exp (-x ^ 2)).measurable

private lemma integral_radialMeasure_eq {g : ℝ → ℝ}
    (_hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ x, g x ∂radialMeasure = ∫ x in Ioi (0 : ℝ), g x * (2 * x * exp (-x ^ 2)) := by
  unfold radialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul measurable_radialWeight
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

private lemma integrable_radialMeasure_iff {g : ℝ → ℝ}
    (_hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable g radialMeasure ↔
      IntegrableOn (fun x => g x * (2 * x * exp (-x ^ 2))) (Ioi (0 : ℝ)) volume := by
  unfold radialMeasure
  rw [integrable_withDensity_iff measurable_radialWeight
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  constructor <;> intro h
  · refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [ENNReal.toReal_ofReal (by positivity)]
  · refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [ENNReal.toReal_ofReal (by positivity)]

/-- **Concrete Lemma 7 (`lem:gershgorin`):**
Specializes `congruence_gershgorin_quadForm_le`, `projected_gram_duality`,
`radial_quadratic_from_finite_and_tail`, and `monomial_tail_bound_L2` to
`φ_a(x) = x^(idx a)`, `h_ρ(x) = exp(ρ² x²)`, `D_sec(ρ, x)`, and `ν_ρ`,
concluding the radial quadratic inequality `(eq:radial-goal)` for every `ρ ∈ [ρ_l, ρ_u]`
and every balanced `f ∈ L²(D_sec dμ)`. -/
theorem lemma7_radial_quadratic_from_gershgorin
    {ρ_L ρ_l ρ ρ_u ρ_U tau_N_hi : ℝ} {N m : ℕ}
    (hρL0 : 0 < ρ_L) (hρLl : ρ_L ≤ ρ_l) (hρl : ρ_l ≤ ρ)
    (hρu : ρ ≤ ρ_u) (hρuU : ρ_u ≤ ρ_U) (hρU1 : ρ_U < 1)
    (hN_even : Even N) (hN2 : 2 ≤ N)
    (hratio : 2 / (ρ_L * (N + 1 : ℝ)) < 1)
    (htau_hi : tauCoeff N ≤ tau_N_hi)
    (hD_exp : ∀ z : ℝ, 1 ≤ z → (1 / 2 : ℝ) * exp (z ^ 2) ≤ radialDiagKernel z)
    -- Active modes `I_+` inside `{0, ..., N - 1}`:
    (idx : Fin m → Fin N)
    (hidx_inj : Function.Injective idx)
    (hidx_cover : ∀ k : Fin N, 0 < tauCoeff k.1 → ∃ a : Fin m, idx a = k)
    -- Diagonal scaling weights `S` valid up to `ρ_u`:
    (S : Fin m → ℝ)
    (hS_bound : ∀ a : Fin m,
      max (tauCoeff (idx a).1) 0 * ((2 * ρ_u) ^ (idx a).1 / ((idx a).1.factorial : ℝ)) ≤ (S a) ^ 2)
    -- Dominating measure `ν` on `ℝ` (`dμ / D_sec ≤ dν`):
    (ν : Measure ℝ)
    (hB_pos : 0 < ∫ x, (exp (ρ ^ 2 * x ^ 2)) ^ 2 ∂ν)
    (hφφ_int : ∀ a b : Fin m, Integrable (fun x => x ^ (idx a).1 * x ^ (idx b).1) ν)
    (hφh_int : ∀ a : Fin m, Integrable (fun x => x ^ (idx a).1 * exp (ρ ^ 2 * x ^ 2)) ν)
    (hhh_int : Integrable (fun x => (exp (ρ ^ 2 * x ^ 2)) ^ 2) ν)
    (hdom : ∀ (c : Fin m → ℝ) (γ : ℝ),
      let g : ℝ → ℝ := fun x => (∑ a : Fin m, c a * S a * x ^ (idx a).1) - γ * exp (ρ ^ 2 * x ^ 2)
      IntegrableOn (fun x => (g x) ^ 2 / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (g x) ^ 2 / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2)) ≤
        ∫ x, (g x) ^ 2 ∂ν)
    -- Symmetric entrywise enclosure of `S G(ρ) S` and integer congruence Gershgorin certificate:
    (G_mid G_rad : Matrix (Fin m) (Fin m) ℝ)
    (hEnc :
      let B := ∫ x, (exp (ρ ^ 2 * x ^ 2)) ^ 2 ∂ν
      let A : Fin m → ℝ := fun a => ∫ x, x ^ (idx a).1 * exp (ρ ^ 2 * x ^ 2) ∂ν
      let G : Matrix (Fin m) (Fin m) ℝ := fun a b =>
        (∫ x, x ^ (idx a).1 * x ^ (idx b).1 ∂ν) - A a * A b / B
      let SGS : Matrix (Fin m) (Fin m) ℝ := fun a b => S a * G a b * S b
      ∀ a b : Fin m, |SGS a b - G_mid a b| ≤ G_rad a b)
    (hlam_pos : 0 < 1 - epsTail ρ_L ρ_U N tau_N_hi - (1 / 100000 : ℝ))
    (P : Matrix (Fin m) (Fin m) ℤ)
    (hGersh :
      let lam : ℝ := 1 - epsTail ρ_L ρ_U N tau_N_hi - (1 / 100000 : ℝ)
      let P_R : Matrix (Fin m) (Fin m) ℝ := P.map Int.cast
      let W : Matrix (Fin m) (Fin m) ℝ := P_Rᵀ * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - G_mid) * P_R
      ∀ r : Fin m,
        0 < W r r - ∑ c ∈ univ.erase r, |W r c| -
          ∑ c : Fin m, ((matAbs P_R)ᵀ * G_rad * matAbs P_R) r c)
    -- Balanced `f ∈ L²(D_sec dμ)`:
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hDf2_int : IntegrableOn (fun x => radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume)
    (hhf_int : IntegrableOn (fun x => f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) (Ioi 0) volume)
    (hf_orth : ∫ x in Ioi (0 : ℝ), f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) = 0) :
    Summable (fun k : ℕ =>
      max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
    ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
  have hρL : ρ_L ≤ ρ := hρLl.trans hρl
  have hρU : ρ ≤ ρ_U := hρu.trans hρuU
  have hρ0 : 0 < ρ := hρL0.trans_le hρL
  set lam : ℝ := 1 - epsTail ρ_L ρ_U N tau_N_hi - (1 / 100000 : ℝ)
  set P_R : Matrix (Fin m) (Fin m) ℝ := P.map Int.cast
  set B := ∫ x, (exp (ρ ^ 2 * x ^ 2)) ^ 2 ∂ν
  set A : Fin m → ℝ := fun a => ∫ x, x ^ (idx a).1 * exp (ρ ^ 2 * x ^ 2) ∂ν
  set G : Matrix (Fin m) (Fin m) ℝ := fun a b =>
    (∫ x, x ^ (idx a).1 * x ^ (idx b).1 ∂ν) - A a * A b / B
  set SGS : Matrix (Fin m) (Fin m) ℝ := fun a b => S a * G a b * S b
  -- Step 1: Symmetry of `SGS` and operator-norm bound via `congruence_gershgorin_quadForm_le`:
  have hSGS_sym : SGS.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply]
    dsimp only [SGS, G]
    have hmul_comm : ∫ x, x ^ (idx b).1 * x ^ (idx a).1 ∂ν =
        ∫ x, x ^ (idx a).1 * x ^ (idx b).1 ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    rw [hmul_comm]; ring
  have hGram : ∀ c : Fin m → ℝ, quadForm SGS c ≤ lam * ∑ a : Fin m, (c a) ^ 2 :=
    congruence_gershgorin_quadForm_le (P := P_R) hSGS_sym hEnc hGersh
  -- Step 2: Apply `projected_gram_duality` over `radialMeasure`:
  have hD_pos_ae : ∀ᵐ x ∂radialMeasure, 0 < radialDiagWeight ρ x := by
    apply withDensity_absolutelyContinuous
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    exact (by positivity : 0 < 2 * sqrt π * wCoeff 1 * (ρ * x)).trans_le
      (radialDiagKernel_ge_linear (by positivity))
  have hφf_int : ∀ a : Fin m, Integrable (fun x => x ^ (idx a).1 * f x) radialMeasure := by
    intro a
    have hmeas_af : AEStronglyMeasurable (fun x : ℝ => x ^ (idx a).1 * f x) (volume.restrict (Ioi (0 : ℝ))) :=
      (by fun_prop : Continuous fun x : ℝ => x ^ (idx a).1).aestronglyMeasurable.mul hf_meas
    rw [integrable_radialMeasure_iff hmeas_af]
    -- By AM-GM against `D_sec` (using `radialDiagWeight ρ x ≥ 2 √π W_1 ρ x`):
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    set k := (idx a).1
    have hu_int : IntegrableOn (fun x : ℝ => (x ^ k) ^ 2 / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have hdom_u : IntegrableOn (fun x : ℝ => (1 / (sqrt π * wCoeff 1 * ρ)) * (x ^ (2 * k) * exp (-x ^ 2))) (Ioi 0) volume := by
        have hi : IntegrableOn (fun x : ℝ => x ^ (2 * k) * exp (-x ^ 2)) (Ioi 0) volume := by
          simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * k)
        exact hi.const_mul _
      refine hdom_u.mono' ?_ ?_
      · exact ((((continuous_id.pow k).pow 2).aestronglyMeasurable.aemeasurable.div
          (aestronglyMeasurable_radialDiagWeight hρ0).aemeasurable).aestronglyMeasurable.mul
          ((continuous_const.mul continuous_id).mul
            (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        have hD_lin : 2 * sqrt π * wCoeff 1 * (ρ * x) ≤ radialDiagWeight ρ x :=
          radialDiagKernel_ge_linear (by positivity)
        have hD_pos : 0 < radialDiagWeight ρ x :=
          (by positivity : 0 < 2 * sqrt π * wCoeff 1 * (ρ * x)).trans_le hD_lin
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq]
        calc x ^ (2 * k) / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2))
            ≤ x ^ (2 * k) / (2 * sqrt π * wCoeff 1 * (ρ * x)) * (2 * x * exp (-x ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lin
          _ = 1 / (sqrt π * wCoeff 1 * ρ) * (x ^ (2 * k) * exp (-x ^ 2)) := by
              field_simp [(sqrt_pos.mpr pi_pos).ne', hW1.ne', hρ0.ne', hx'.ne']
    have hdom_amgm := (hDf2_int.add hu_int).const_mul (1 / 2 : ℝ)
    refine hdom_amgm.mono' ?_ ?_
    · exact (((continuous_id.pow k).aestronglyMeasurable.mul hf_meas).mul
        ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have hDx : 0 < radialDiagWeight ρ x :=
        (by positivity : 0 < 2 * sqrt π * wCoeff 1 * (ρ * x)).trans_le
          (radialDiagKernel_ge_linear (by positivity))
      have h2x : 0 ≤ 2 * x * exp (-x ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx'.le k), abs_of_nonneg h2x]
      have hamgm : x ^ k * |f x| ≤ (1 / 2 : ℝ) * (radialDiagWeight ρ x * (f x) ^ 2 + (x ^ k) ^ 2 / radialDiagWeight ρ x) := by
        have hsq : 0 ≤ (radialDiagWeight ρ x * |f x| - x ^ k) ^ 2 / (2 * radialDiagWeight ρ x) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : (radialDiagWeight ρ x * |f x| - x ^ k) ^ 2 / (2 * radialDiagWeight ρ x) =
            (1 / 2 : ℝ) * (radialDiagWeight ρ x * (f x) ^ 2 + (x ^ k) ^ 2 / radialDiagWeight ρ x) - x ^ k * |f x| := by
          have hfsq : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
          field_simp [hDx.ne']; nlinarith [hfsq]
        linarith
      change x ^ k * |f x| * (2 * x * exp (-x ^ 2)) ≤
        (1 / 2 : ℝ) * (radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) +
          (x ^ k) ^ 2 / radialDiagWeight ρ x * (2 * x * exp (-x ^ 2)))
      linarith [mul_le_mul_of_nonneg_right hamgm h2x]
  have hhf_meas : AEStronglyMeasurable (fun x => f x * exp (ρ ^ 2 * x ^ 2)) (volume.restrict (Ioi (0 : ℝ))) :=
    hf_meas.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable
  have hDf2_meas : AEStronglyMeasurable (fun x => radialDiagWeight ρ x * (f x) ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    (aestronglyMeasurable_radialDiagWeight hρ0).mul (hf_meas.pow 2)
  have hduality := projected_gram_duality (μ := radialMeasure) (ν := ν)
    (f := f) (h := fun x => exp (ρ ^ 2 * x ^ 2)) (D := radialDiagWeight ρ)
    (φ := fun a x => x ^ (idx a).1) (S := S) (lam := lam)
    hlam_pos.le hD_pos_ae
    (by rw [integral_radialMeasure_eq hhf_meas]; exact hf_orth)
    ((integrable_radialMeasure_iff hDf2_meas).mpr hDf2_int)
    hB_pos hφf_int
    ((integrable_radialMeasure_iff hhf_meas).mpr hhf_int)
    hφφ_int hφh_int hhh_int
    (fun c γ => by
      have hg_cont : Continuous (fun x : ℝ => (∑ a : Fin m, c a * S a * x ^ (idx a).1) - γ * exp (ρ ^ 2 * x ^ 2)) := by
        fun_prop
      have hg_meas : AEStronglyMeasurable
          (fun x : ℝ => ((∑ a : Fin m, c a * S a * x ^ (idx a).1) - γ * exp (ρ ^ 2 * x ^ 2)) ^ 2 / radialDiagWeight ρ x)
          (volume.restrict (Ioi (0 : ℝ))) :=
        ((hg_cont.pow 2).aestronglyMeasurable.aemeasurable.div
          (aestronglyMeasurable_radialDiagWeight hρ0).aemeasurable).aestronglyMeasurable
      refine ⟨(integrable_radialMeasure_iff hg_meas).mpr (hdom c γ).1, ?_⟩
      rw [integral_radialMeasure_eq hg_meas]
      exact (hdom c γ).2)
    hGram
  -- Rewrite `radialMeasure` integrals back to `Ioi 0`:
  have hfin_active : ∑ a : Fin m,
      (S a * ∫ x in Ioi (0 : ℝ), x ^ (idx a).1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      lam * ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
    rw [integral_radialMeasure_eq hDf2_meas] at hduality
    have hrew : ∀ a : Fin m, ∫ x, x ^ (idx a).1 * f x ∂radialMeasure =
        ∫ x in Ioi (0 : ℝ), x ^ (idx a).1 * f x * (2 * x * exp (-x ^ 2)) := fun a =>
      integral_radialMeasure_eq ((continuous_id.pow (idx a).1).aestronglyMeasurable.mul hf_meas)
    simpa only [hrew] using hduality
  -- Step 3: Lift from active indices `Fin m` to all `Fin N` (using `hidx_inj`, `hidx_cover`, `hS_bound`):
  classical
  let S_full : Fin N → ℝ := fun k =>
    if h : ∃ a : Fin m, idx a = k then S h.choose else 0
  have hS_full : ∀ k : Fin N,
      max (tauCoeff k.1) 0 * ((2 * ρ) ^ k.1 / (k.1.factorial : ℝ)) ≤ (S_full k) ^ 2 := by
    intro k
    by_cases hpos : 0 < tauCoeff k.1
    · have hex := hidx_cover k hpos
      dsimp only [S_full]
      rw [dif_pos hex]
      set a := hex.choose
      have ha : idx a = k := hex.choose_spec
      have h1 := hS_bound a
      rw [ha] at h1
      have hρ_pow : (2 * ρ) ^ k.1 ≤ (2 * ρ_u) ^ k.1 :=
        pow_le_pow_left₀ (by positivity) (by linarith) k.1
      have hle : max (tauCoeff k.1) 0 * ((2 * ρ) ^ k.1 / (k.1.factorial : ℝ)) ≤
          max (tauCoeff k.1) 0 * ((2 * ρ_u) ^ k.1 / (k.1.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_pow (by positivity)) (le_max_right _ _)
      exact hle.trans h1
    · push Not at hpos
      rw [max_eq_right hpos, zero_mul]
      exact sq_nonneg _
  have hfin_full : ∑ k : Fin N,
      (S_full k * ∫ x in Ioi (0 : ℝ), x ^ k.1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      lam * ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
    have hsum_eq : ∑ k : Fin N,
        (S_full k * ∫ x in Ioi (0 : ℝ), x ^ k.1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 =
        ∑ a : Fin m,
          (S a * ∫ x in Ioi (0 : ℝ), x ^ (idx a).1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 := by
      have himg : ∑ k ∈ Finset.univ.image idx,
          (S_full k * ∫ x in Ioi (0 : ℝ), x ^ k.1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 =
          ∑ k : Fin N,
            (S_full k * ∫ x in Ioi (0 : ℝ), x ^ k.1 * f x * (2 * x * exp (-x ^ 2))) ^ 2 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hnot : ¬ ∃ a : Fin m, idx a = k := by
          intro ⟨a, ha⟩; exact hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
        dsimp only [S_full]; rw [dif_neg hnot]; simp
      rw [← himg, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hex : ∃ b : Fin m, idx b = idx a := ⟨a, rfl⟩
      dsimp only [S_full]; rw [dif_pos hex]
      have hch : hex.choose = a := hidx_inj hex.choose_spec
      rw [hch]
    rw [hsum_eq]; exact hfin_active
  -- Step 4: Combine with `monomial_tail_bound_L2` via `radial_quadratic_from_finite_and_tail`:
  have htail := monomial_tail_bound_L2 hρL0 hρL hρU hρU1 hN_even hN2 hratio htau_hi hD_exp hf_meas hDf2_int
  have hrhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have hx' : 0 < x := hx
      have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
      have hD_nn : 0 ≤ radialDiagWeight ρ x :=
        (by positivity : 0 ≤ 2 * sqrt π * wCoeff 1 * (ρ * x)).trans (radialDiagKernel_ge_linear (by positivity))
      positivity
  exact radial_quadratic_from_finite_and_tail hrhs_nn (by dsimp only [lam]; linarith)
    hS_full hfin_full htail.1 htail.2

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
