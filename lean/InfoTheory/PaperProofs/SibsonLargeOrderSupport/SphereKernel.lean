import InfoTheory.PaperProofs.SibsonLargeOrderSupport.SphereLaplace

/-!
# Spherical-Boundary Kernel Estimates (Lemma 3, Step B)

This file establishes Step B and all three parts of Lemma 3 (`lem:sphere`) in
`paper/sibson-large-order/main.tex` for the Euclidean ball `K = B_A` (`n ≥ 2`, `A > 0`):
1. Polar coordinate identities on `{y : E n | R < ‖y‖}` and Tonelli factorization \eqref{eq:sph-polar}.
2. Exact excess squared distance \eqref{eq:radial} and local volume `D_α(ru)`.
3. Inner (`‖x‖ < A / 2`) and outer (`‖x‖ ≥ A / 2`) bounds on the angular average `S_α(r, x; ψ)`
   (\eqref{eq:inner-s} and \eqref{eq:outer-s}).
4. Lemma 3(1) (`sphere_tail_bound`): uniform tail constant `M_sph` depending only on `n, A`.
5. Lemma 3(2) (`sphere_weak_upper_bound`): weak upper bound \eqref{eq:weak} for every
   nonnegative `ψ ∈ C(∂B_A)`.
6. Lemma 3(3) (`sphere_lower_floor_muStar`, `sphere_lower_liminf_muStar`): uniform lower floor
   `b_{0,sph} > 0` and pointwise `liminf` lower bound `1 / q(π y)` for `μ_*`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace InfoTheory.PaperProofs.SibsonLargeOrder

/-! ### 1. Polar Integration on `{y : E n | R < ‖y‖}` -/

/-- Set-level polar identity for the exterior region `{y : E n | R < ‖y‖}` (`R > 0`). -/
lemma norm_gt_eq_preimage {n : ℕ} {R : ℝ} (hR : 0 < R) :
    {y : E n | R < ‖y‖} =
      (Subtype.val : ({0}ᶜ : Set (E n)) → E n) ''
        (homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩)) := by
  ext y
  constructor
  · intro hy
    have hne : y ≠ 0 := by
      intro h0; rw [mem_ofPred_eq, h0, norm_zero] at hy; linarith
    refine ⟨⟨y, hne⟩, ⟨trivial, ?_⟩, rfl⟩
    simpa [mem_Ioi, homeomorphUnitSphereProd, homeomorphSphereProd] using hy
  · rintro ⟨⟨y, hne⟩, ⟨_, hr⟩, rfl⟩
    simpa [mem_Ioi, homeomorphUnitSphereProd, homeomorphSphereProd] using hr

/-- Polar coordinate integration on `{y : E n | R < ‖y‖}` (`R > 0`, `1 ≤ n`):
`∫_{|y| > R} F(y) dy = ∫_{r > R} r^{n-1} (∫_{u ∈ S^{n-1}} F(r • u) d(volume.toSphere)(u)) dr`. -/
lemma setIntegral_norm_gt_eq_polar {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {F : E n → ℝ} (hF : IntegrableOn F {y : E n | R < ‖y‖} volume) :
    ∫ y in {y : E n | R < ‖y‖}, F y =
      ∫ r in Ioi R, r ^ (n - 1) *
        ∫ u : Metric.sphere (0 : E n) 1, F (r • u.1) ∂(volume : Measure (E n)).toSphere := by
  haveI : Nontrivial (E n) := by
    have : 0 < Module.finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  have hmp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
  have hemb_sub : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (E n)) → E n) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have hsub_compl : {y : E n | R < ‖y‖} ⊆ ({0}ᶜ : Set (E n)) := by
    intro y hy h0; rw [mem_ofPred_eq, h0, norm_zero] at hy; linarith
  have h1 : ∫ y in {y : E n | R < ‖y‖}, F y =
      ∫ y in homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩),
        F y.1 ∂((volume : Measure (E n)).comap Subtype.val) := by
    rw [norm_gt_eq_preimage hR,
        ← Measure.restrict_restrict_of_subset (t := ({0}ᶜ : Set (E n)))
          (by rw [← norm_gt_eq_preimage hR]; exact hsub_compl),
        ← map_comap_subtype_coe (measurableSet_singleton _).compl,
        hemb_sub.setIntegral_map, Set.preimage_image_eq _ Subtype.val_injective]
  rw [h1]
  -- Pull back to `sphere 0 1 × Ioi 0` via `homeomorphUnitSphereProd`
  have hcomp_eq : ∀ y : ({0}ᶜ : Set (E n)),
      F y.1 = F (((homeomorphUnitSphereProd (E n) y).2.1) • (homeomorphUnitSphereProd (E n) y).1.1) := by
    intro y
    have hypos : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
    simp only [homeomorphUnitSphereProd, homeomorphSphereProd, Homeomorph.coe_trans,
      Function.comp_apply]
    have hsm : ‖y.1‖ • (‖y.1‖⁻¹ • y.1) = y.1 := smul_inv_smul₀ hypos.ne' y.1
    simpa using congr_arg F hsm.symm
  have h2 := hmp.setIntegral_preimage_emb (homeomorphUnitSphereProd (E n)).measurableEmbedding
    (fun p : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) => F (p.2.1 • p.1.1))
    (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩)
  have hcongr1 : (∫ y in homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩),
        F y.1 ∂((volume : Measure (E n)).comap Subtype.val)) =
      ∫ y in homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩),
        F (((homeomorphUnitSphereProd (E n) y).2.1) • (homeomorphUnitSphereProd (E n) y).1.1)
        ∂((volume : Measure (E n)).comap Subtype.val) :=
    integral_congr_ae (Filter.Eventually.of_forall hcomp_eq)
  rw [hcongr1, h2, ← Measure.prod_restrict, Measure.restrict_univ]
  -- Joint integrability on `sphere 0 1 × Ioi R`
  set s_pre : Set ({0}ᶜ : Set (E n)) :=
    homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩)
  have hint_prod : Integrable (fun p : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) => F (p.2.1 • p.1.1))
      ((volume : Measure (E n)).toSphere.prod
        ((Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)).restrict (Ioi ⟨R, mem_Ioi.mpr hR⟩))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (E n)).toSphere), Measure.prod_restrict]
    change IntegrableOn (fun p : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) => F (p.2.1 • p.1.1))
      (Set.univ ×ˢ Ioi ⟨R, mem_Ioi.mpr hR⟩)
      ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)))
    rw [← hmp.integrableOn_comp_preimage (homeomorphUnitSphereProd (E n)).measurableEmbedding]
    have hF_comap : IntegrableOn (fun y : ({0}ᶜ : Set (E n)) => F y.1) s_pre
        ((volume : Measure (E n)).comap Subtype.val) := by
      have hF' : IntegrableOn F ((Subtype.val : ({0}ᶜ : Set (E n)) → E n) '' s_pre) volume := by
        rwa [← norm_gt_eq_preimage hR]
      have hsub' : (Subtype.val : ({0}ᶜ : Set (E n)) → E n) '' s_pre ⊆ ({0}ᶜ : Set (E n)) := by
        rw [← norm_gt_eq_preimage hR]; exact hsub_compl
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub',
          ← map_comap_subtype_coe (measurableSet_singleton _).compl] at hF'
      have h := (hemb_sub.integrableOn_map_iff (f := F)
        (s := (Subtype.val : ({0}ᶜ : Set (E n)) → E n) '' s_pre)).mp hF'
      rwa [Set.preimage_image_eq _ Subtype.val_injective] at h
    exact hF_comap.congr_fun (fun y _ => hcomp_eq y)
      ((MeasurableSet.univ.prod measurableSet_Ioi).preimage (homeomorphUnitSphereProd (E n)).continuous.measurable)
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  -- Convert `volumeIoiPow (n - 1)` restricted to `Ioi ⟨R, hR⟩` to `∫ r in Ioi R, r^(n-1) * ...`
  rw [finrank_euclideanSpace_fin]
  unfold Measure.volumeIoiPow
  rw [restrict_withDensity measurableSet_Ioi]
  have hdens : ∫ r : Ioi (0 : ℝ),
      (∫ u : Metric.sphere (0 : E n) 1, F (r.1 • u.1) ∂(volume : Measure (E n)).toSphere)
      ∂(((Measure.comap Subtype.val volume).restrict (Ioi ⟨R, mem_Ioi.mpr hR⟩)).withDensity
        fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (n - 1))) =
      ∫ r in Ioi ⟨R, mem_Ioi.mpr hR⟩,
        r.1 ^ (n - 1) * (∫ u : Metric.sphere (0 : E n) 1, F (r.1 • u.1) ∂(volume : Measure (E n)).toSphere)
      ∂(Measure.comap Subtype.val volume) := by
    rw [integral_withDensity_eq_integral_toReal_smul]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _), smul_eq_mul]
    · exact ENNReal.measurable_ofReal.comp ((measurable_subtype_coe).pow_const (n - 1))
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hdens]
  -- Push forward from `Ioi (0 : ℝ)` to `ℝ` via `Subtype.val`
  have hemb_Ioi : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have himg : (Subtype.val : Ioi (0 : ℝ) → ℝ) '' Ioi ⟨R, mem_Ioi.mpr hR⟩ = Ioi R := by
    ext r; constructor
    · rintro ⟨⟨r, _⟩, hr, rfl⟩; exact hr
    · intro hr; exact ⟨⟨r, lt_trans hR hr⟩, hr, rfl⟩
  conv_rhs =>
    rw [← himg, ← Measure.restrict_restrict_of_subset (t := Ioi (0 : ℝ)) (by rw [himg]; exact Ioi_subset_Ioi hR.le),
        ← map_comap_subtype_coe measurableSet_Ioi, hemb_Ioi.setIntegral_map,
        Set.preimage_image_eq _ Subtype.val_injective]

/-- Exact polar formula for `sphereExtMass n A = ω * ∫_{r > A} r^{n-1} exp(-(r - A)^2 / 2) dr`. -/
lemma sphereExtMass_eq_polar {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A) :
    ValidSet.sphereExtMass n A =
      ValidSet.sphereArea n * ∫ r in Ioi A, r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) := by
  have hint : IntegrableOn (fun y : E n => Real.exp (-(‖y‖ - A) ^ 2 / 2)) {y : E n | A < ‖y‖} := by
    have hK := (ValidSet.ball A hA hn2).integrable_envG
    refine hK.integrableOn.congr_fun (fun y hy => ?_)
      (isOpen_lt continuous_const continuous_norm).measurableSet
    simp only [mem_ofPred_eq] at hy
    have hproj := ValidSet.proj_ball hA hn2 y
    simp only [not_le.mpr hy, ↓reduceIte] at hproj
    have hypos : 0 < ‖y‖ := lt_trans hA hy
    have hdist : ‖y - (ValidSet.ball A hA hn2).proj y‖ = ‖y‖ - A := by
      rw [hproj]
      have : y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hypos]; exact hy.le)]
      field_simp
    simp [ValidSet.envG, hdist]
  unfold ValidSet.sphereExtMass
  rw [setIntegral_norm_gt_eq_polar (by omega) hA hint]
  have hinner : ∀ r ∈ Ioi A,
      r ^ (n - 1) * (∫ u : Metric.sphere (0 : E n) 1,
        Real.exp (-(‖r • u.1‖ - A) ^ 2 / 2) ∂(volume : Measure (E n)).toSphere) =
      ValidSet.sphereArea n * (r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) := by
    intro r hr
    have hrpos : 0 < r := lt_trans hA hr
    have hcongr : (∫ u : Metric.sphere (0 : E n) 1,
        Real.exp (-(‖r • u.1‖ - A) ^ 2 / 2) ∂(volume : Measure (E n)).toSphere) =
        ∫ _ : Metric.sphere (0 : E n) 1,
          Real.exp (-(r - A) ^ 2 / 2) ∂(volume : Measure (E n)).toSphere := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
    rw [hcongr, integral_const, smul_eq_mul]
    unfold ValidSet.sphereArea; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]

/-- Exact polar formula for `∫_{|y| > R} g(y) dy` when `R ≥ A`. -/
lemma integral_envG_norm_gt_eq_polar {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {R : ℝ} (hRA : A ≤ R) :
    ∫ y in {y : E n | R < ‖y‖}, (ValidSet.ball A hA hn2).envG y =
      ValidSet.sphereArea n * ∫ r in Ioi R, r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) := by
  have hRpos : 0 < R := lt_of_lt_of_le hA hRA
  have hint := (ValidSet.ball A hA hn2).integrable_envG.integrableOn (s := {y : E n | R < ‖y‖})
  rw [setIntegral_norm_gt_eq_polar (by omega) hRpos hint]
  have hinner : ∀ r ∈ Ioi R,
      r ^ (n - 1) * (∫ u : Metric.sphere (0 : E n) 1,
        (ValidSet.ball A hA hn2).envG (r • u.1) ∂(volume : Measure (E n)).toSphere) =
      ValidSet.sphereArea n * (r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) := by
    intro r hr
    have hrA : A < r := lt_of_le_of_lt hRA hr
    have hrpos : 0 < r := lt_trans hA hrA
    have hcongr : (∫ u : Metric.sphere (0 : E n) 1,
        (ValidSet.ball A hA hn2).envG (r • u.1) ∂(volume : Measure (E n)).toSphere) =
        ∫ _ : Metric.sphere (0 : E n) 1,
          Real.exp (-(r - A) ^ 2 / 2) ∂(volume : Measure (E n)).toSphere := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hru_norm : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
      have hproj := ValidSet.proj_ball hA hn2 (r • u.1)
      simp only [hru_norm, not_le.mpr hrA, ↓reduceIte] at hproj
      have hdist : ‖r • u.1 - (ValidSet.ball A hA hn2).proj (r • u.1)‖ = r - A := by
        rw [hproj, smul_smul, div_mul_cancel₀ A hrpos.ne', ← sub_smul,
            norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
      simp [ValidSet.envG, hdist]
    rw [hcongr, integral_const, smul_eq_mul]
    unfold ValidSet.sphereArea; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]

/-- Elementary bound: for `p ≥ 0`, `c > 0`, `a : ℝ`, and `r₀ > 0`, `r^p * exp(-c * (r - a)^2)` is
uniformly bounded on `[r₀, ∞)`. -/
lemma exists_bound_rpow_mul_exp_neg_sq {p c a r₀ : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ r ≥ r₀, r ^ p * Real.exp (-c * (r - a) ^ 2) ≤ C := by
  have hlim : Tendsto (fun r : ℝ => r ^ p * Real.exp (-c * (r - a) ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ p * Real.exp (-r)) atTop (nhds 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact mul_nonneg (Real.rpow_nonneg hr p) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (max (max 0 (2 * a)) (max (2 * a + 4 / c + 1) (4 / c + 1)))] with r hr
      have hr0 : 0 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
      have hr2a : 2 * a ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
      have hr4 : 2 * a + 4 / c + 1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
      have hr4' : 4 / c + 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
      have hquad : r ≤ c * (r - a) ^ 2 := by
        have h1 : r / 2 ≤ r - a := by linarith
        have h2 : 4 / c ≤ r - a := by
          rcases le_or_gt 0 a with ha | ha <;> linarith
        have h3 : (r / 2) * (4 / c) ≤ (r - a) * (r - a) :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
        have h4 : c * ((r / 2) * (4 / c)) = 2 * r := by field_simp [hc.ne']; ring
        have h5 : c * ((r / 2) * (4 / c)) ≤ c * (r - a) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left h3 hc.le
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hr0 p)
  rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨L, hL⟩
  have hcont : ContinuousOn (fun r : ℝ => r ^ p * Real.exp (-c * (r - a) ^ 2)) (Icc r₀ (max r₀ L)) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ContinuousOn.rpow_const continuousOn_id fun r hr => Or.inl (lt_of_lt_of_le hr₀ hr.1).ne'
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨C₁, hC₁⟩
  refine ⟨max C₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun r hr => ?_⟩
  by_cases hle : r ≤ max r₀ L
  · exact le_trans (le_abs_self _)
      (le_trans (by simpa [Real.norm_eq_abs] using hC₁ r ⟨hr, hle⟩) (le_max_left _ _))
  · push Not at hle
    have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr
    have h := hL r (le_trans (le_max_right _ _) hle.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hrpos.le p) (Real.exp_pos _).le)] at h
    exact le_trans h.le (le_max_right _ _)

/-- Integrability of `r ↦ r^{n-1} exp(-(r - A)^2 / 2)` on `Ioi R` (`R ≥ A`). -/
lemma integrableOn_radial_envG {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {R : ℝ} (hRA : A ≤ R) :
    IntegrableOn (fun r : ℝ => r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) (Ioi R) := by
  have hRpos : 0 < R := lt_of_lt_of_le hA hRA
  rcases exists_bound_rpow_mul_exp_neg_sq (p := ((n - 1 : ℕ) : ℝ)) (c := (1 / 4 : ℝ)) (a := A)
    (r₀ := R) (by positivity) (by positivity) hRpos with ⟨C, hCpos, hC⟩
  have hgauss : Integrable (fun r : ℝ => C * Real.exp (-(1 / 4 : ℝ) * (r - A) ^ 2)) volume := by
    have h1 := (integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by positivity)).comp_sub_right A
    exact h1.const_mul C
  refine hgauss.integrableOn.mono' (by fun_prop : Continuous fun r : ℝ =>
      r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrpos : 0 < r := lt_trans hRpos hr
  rw [Real.norm_of_nonneg (by positivity)]
  have hsplit : Real.exp (-(r - A) ^ 2 / 2) =
      Real.exp (-(1 / 4 : ℝ) * (r - A) ^ 2) * Real.exp (-(1 / 4 : ℝ) * (r - A) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : r ^ (n - 1) = r ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast r (n - 1)).symm
  rw [hsplit, hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC r hr.le) (Real.exp_pos _).le

/-! ### 2. Exact Formulas on `E_{∂B_A}` and Angular Average `S_α(r, x; ψ)` -/

/-- Exact radial-angular decomposition \eqref{eq:radial} of `Δ(ru, x)` for `K = B_A`:
`Δ(r • u, x) = (A - ‖x‖)(2r - A - ‖x‖) + 2r(‖x‖ - ⟨u, x⟩)`. -/
lemma deltaSq_ball_polar {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {r : ℝ} (hrA : A ≤ r) {u : E n} (hu : ‖u‖ = 1) (x : E n) :
    (ValidSet.ball A hA hn2).deltaSq (r • u) x =
      (A - ‖x‖) * (2 * r - A - ‖x‖) + 2 * r * (‖x‖ - inner ℝ u x) := by
  have hrpos : 0 < r := lt_of_lt_of_le hA hrA
  have hru_norm : ‖r • u‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
  have hdist : ‖r • u - (ValidSet.ball A hA hn2).proj (r • u)‖ = r - A := by
    by_cases hlt : A < r
    · have hproj := ValidSet.proj_ball hA hn2 (r • u)
      simp only [hru_norm, not_le.mpr hlt, ↓reduceIte] at hproj
      rw [hproj, smul_smul, div_mul_cancel₀ A hrpos.ne', ← sub_smul,
          norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
    · have hreq : r = A := le_antisymm (not_lt.mp hlt) hrA
      have hproj : (ValidSet.ball A hA hn2).proj (r • u) = r • u := by
        rw [ValidSet.proj_ball hA hn2, hru_norm, if_pos hreq.le]
      rw [hproj, sub_self, norm_zero, hreq, sub_self]
  unfold ValidSet.deltaSq
  rw [hdist, norm_sub_sq_real, hru_norm, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Exact formula for `D_α(r • u)` on `E_{∂B_A}`:
`D_α(r • u) = (W / ω) * (2π / (α * r * A))^p` where `p = (n - 1) / 2`. -/
lemma DAlpha_ball_polar {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {α r : ℝ} (hα : 0 < α) (hrA : A ≤ r) {u : E n} (hu : ‖u‖ = 1) :
    (ValidSet.ball A hA hn2).DAlpha α (r • u) =
      (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) *
        (2 * Real.pi / (α * r * A)) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
  have hrpos : 0 < r := lt_of_lt_of_le hA hrA
  have hru_norm : ‖r • u‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
  let K := ValidSet.ball A hA hn2
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hmem : r • u ∈ K.fiber true := by
    rw [ValidSet.fiber_ball_sphere hA hn2, mem_ofPred_eq, hru_norm]; exact hrA
  have hdim : K.dimAt (r • u) = n - 1 := by
    unfold ValidSet.dimAt
    rw [K.faceOf_eq_of_mem (show K.proj (r • u) ∈ K.face true from hmem)]
    rfl
  have hh : K.hFun (r • u) =
      (ValidSet.sphereExtMass n A / (ValidSet.sphereArea n * A ^ (n - 1))) * (A / r) ^ p := by
    change (if ‖r • u‖ < A then 1 else K.faceWeight true * (A / ‖r • u‖) ^ p) = _
    rw [hru_norm, if_neg (not_lt.mpr hrA)]
    rfl
  unfold ValidSet.DAlpha
  rw [hdim, hh]
  have hApow : A ^ (n - 1) = (A ^ p) * (A ^ p) := by
    rw [← Real.rpow_add hA, show p + p = ((n - 1 : ℕ) : ℝ) by dsimp [p]; ring, Real.rpow_natCast]
  have h1 : (2 * Real.pi / α) ^ p * (A / r) ^ p / A ^ (n - 1) = (2 * Real.pi / (α * r * A)) ^ p := by
    rw [hApow, Real.div_rpow (by positivity) hα.le, Real.div_rpow hA.le hrpos.le,
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hA.le, Real.mul_rpow hα.le hrpos.le]
    have hAp_ne : A ^ p ≠ 0 := (Real.rpow_pos_of_pos hA p).ne'
    have hαp_ne : α ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
    have hrp_ne : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hrpos p).ne'
    field_simp [hAp_ne, hαp_ne, hrp_ne]
  have hW_split : ValidSet.sphereExtMass n A / (ValidSet.sphereArea n * A ^ (n - 1)) =
      (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) / A ^ (n - 1) := by
    rw [div_div]
  rw [hW_split]
  calc (2 * Real.pi / α) ^ p * ((ValidSet.sphereExtMass n A / ValidSet.sphereArea n) / A ^ (n - 1) * (A / r) ^ p)
      = (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) *
          ((2 * Real.pi / α) ^ p * (A / r) ^ p / A ^ (n - 1)) := by ring
    _ = (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) * (2 * Real.pi / (α * r * A)) ^ p := by
        rw [h1]

/-- The spherical angular average `S_α(r, x; ψ)` from \eqref{eq:sph-polar}. -/
noncomputable def sphereAngAvg {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    (α r : ℝ) (x : E n) (ψ : E n → ℝ) : ℝ :=
  (ValidSet.sphereArea n)⁻¹ *
    ((ValidSet.ball A hA hn2).DAlpha α (r • eLast (by omega)))⁻¹ *
    ∫ u : Metric.sphere (0 : E n) 1,
      ψ (A • u.1) * Real.exp (-α * (ValidSet.ball A hA hn2).deltaSq (r • u.1) x / 2)
      ∂(volume : Measure (E n)).toSphere

/-- Nonnegativity of `S_α(r, x; ψ)` when `ψ ≥ 0`. -/
lemma sphereAngAvg_nonneg {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {α r : ℝ} (hα : 0 < α) (x : E n) {ψ : E n → ℝ} (hψ_nn : ∀ z, 0 ≤ ψ z) :
    0 ≤ sphereAngAvg hn2 hA α r x ψ := by
  unfold sphereAngAvg
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (ValidSet.sphereArea_pos (by omega)).le)
    (inv_nonneg.mpr ((ValidSet.ball A hA hn2).DAlpha_pos hα _).le)) ?_
  exact integral_nonneg fun u => mul_nonneg (hψ_nn _) (Real.exp_pos _).le

/-- Elementary monotonicity: `t ↦ t^p * exp(-t / 8)` is bounded by `(8 * p)^p * exp(-p)` on `[0, ∞)`
and decreasing on `[8 * p, ∞)` for `p ≥ 0`. -/
lemma rpow_mul_exp_neg_div_eight_le {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    t ^ p * Real.exp (-t / 8) ≤ (8 * p) ^ p * Real.exp (-p) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [Real.exp_le_one_iff.mpr (by linarith : -t / 8 ≤ 0)]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    by_cases ht0 : t = 0
    · subst ht0; rw [Real.zero_rpow hp_pos.ne', zero_mul]; positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      -- By `log x ≤ x - 1`: `log (t / (8p)) ≤ t / (8p) - 1`, so `p log(t / (8p)) ≤ t / 8 - p`!
      have hlog : Real.log (t / (8 * p)) ≤ t / (8 * p) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ht_pos (by positivity))
      have hmul : p * Real.log (t / (8 * p)) ≤ t / 8 - p := by
        have h1 := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have h2 : p * (t / (8 * p) - 1) = t / 8 - p := by field_simp [hp_pos.ne']
        linarith
      have hexp : Real.exp (p * Real.log (t / (8 * p))) ≤ Real.exp (t / 8 - p) :=
        Real.exp_le_exp.mpr hmul
      rw [mul_comm p, ← Real.rpow_def_of_pos (div_pos ht_pos (by positivity)),
          Real.div_rpow ht_pos.le (by positivity), div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) p),
          Real.exp_sub] at hexp
      have h3 : t ^ p * Real.exp (-t / 8) ≤ (8 * p) ^ p * Real.exp (-p) := by
        have h4 : Real.exp (t / 8) * Real.exp (-t / 8) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h5 : t ^ p * Real.exp (-t / 8) ≤
            (Real.exp (t / 8) / Real.exp p * (8 * p) ^ p) * Real.exp (-t / 8) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        have h6 : (Real.exp (t / 8) / Real.exp p * (8 * p) ^ p) * Real.exp (-t / 8) =
            (8 * p) ^ p * Real.exp (-p) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos p).ne']
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        linarith
      exact h3

/-- Decreasing property of `t ↦ t^p * exp(-t / 8)` on `[8 * p, ∞)` for `p ≥ 0`. -/
lemma rpow_mul_exp_neg_div_eight_antitone {p t₁ t₂ : ℝ} (hp : 0 ≤ p)
    (ht₁ : 8 * p ≤ t₁) (h12 : t₁ ≤ t₂) :
    t₂ ^ p * Real.exp (-t₂ / 8) ≤ t₁ ^ p * Real.exp (-t₁ / 8) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Real.rpow_zero, one_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have ht₁_pos : 0 < t₁ := by linarith
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos h12
    -- `log (t₂ / t₁) ≤ t₂ / t₁ - 1`, so `p log(t₂ / t₁) ≤ p (t₂ - t₁) / t₁ ≤ (t₂ - t₁) / 8`!
    have hlog : Real.log (t₂ / t₁) ≤ t₂ / t₁ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ht₂_pos ht₁_pos)
    have hmul : p * Real.log (t₂ / t₁) ≤ (t₂ - t₁) / 8 := by
      have h1 : p * Real.log (t₂ / t₁) ≤ p * (t₂ / t₁ - 1) :=
        mul_le_mul_of_nonneg_left hlog hp_pos.le
      have h2 : p * (t₂ / t₁ - 1) = (p / t₁) * (t₂ - t₁) := by field_simp [ht₁_pos.ne']
      have h3 : p / t₁ ≤ 1 / 8 := by rw [div_le_div_iff₀ ht₁_pos (by norm_num)]; linarith
      have h4 : (p / t₁) * (t₂ - t₁) ≤ (1 / 8) * (t₂ - t₁) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
      linarith
    have hexp : Real.exp (p * Real.log (t₂ / t₁)) ≤ Real.exp ((t₂ - t₁) / 8) :=
      Real.exp_le_exp.mpr hmul
    rw [mul_comm p, ← Real.rpow_def_of_pos (div_pos ht₂_pos ht₁_pos),
        Real.div_rpow ht₂_pos.le ht₁_pos.le,
        div_le_iff₀ (Real.rpow_pos_of_pos ht₁_pos p)] at hexp
    have h5 := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t₂ / 8)).le
    have h6 : Real.exp ((t₂ - t₁) / 8) * t₁ ^ p * Real.exp (-t₂ / 8) =
        t₁ ^ p * Real.exp (-t₁ / 8) := by
      rw [mul_comm (Real.exp ((t₂ - t₁) / 8)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    linarith

/-- Inner bound \eqref{eq:inner-s} on `S_α(r, x; ψ)` for `‖x‖ < A / 2` and `r ≥ A`. -/
lemma sphereAngAvg_inner_le {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {α r : ℝ} (hα : 0 < α) (hrA : A ≤ r) {x : E n} (hx : ‖x‖ < A / 2)
    {ψ : E n → ℝ} (hψ_nn : ∀ z, 0 ≤ ψ z) {Mψ : ℝ} (hψ_bd : ∀ z ∈ Metric.sphere (0 : E n) A, ψ z ≤ Mψ) :
    sphereAngAvg hn2 hA α r x ψ ≤
      Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
        (α * r * A / (2 * Real.pi)) ^ (((n - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-α * A * r / 8) := by
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hrpos : 0 < r := lt_of_lt_of_le hA hrA
  have hMψ_nn : 0 ≤ Mψ := le_trans (hψ_nn (A • eLast (by omega)))
    (hψ_bd _ (by simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, norm_eLast]))
  have hD := DAlpha_ball_polar hn2 hA hα hrA (norm_eLast (by omega))
  have hDinv : ((ValidSet.ball A hA hn2).DAlpha α (r • eLast (by omega)))⁻¹ =
      (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
        (α * r * A / (2 * Real.pi)) ^ p := by
    rw [hD, mul_inv, inv_div, ← Real.inv_rpow (by positivity), inv_div]
  have hpt : ∀ u : Metric.sphere (0 : E n) 1,
      ψ (A • u.1) * Real.exp (-α * (ValidSet.ball A hA hn2).deltaSq (r • u.1) x / 2) ≤
      Mψ * Real.exp (-α * A * r / 8) := by
    intro u
    have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
    have hΔ := deltaSq_ball_polar hn2 hA hrA hu x
    have hcs : inner ℝ u.1 x ≤ ‖x‖ := by
      have h := real_inner_le_norm u.1 x
      rw [hu, one_mul] at h; exact h
    have hrad : A * r / 4 ≤ (A - ‖x‖) * (2 * r - A - ‖x‖) := by
      have h1 : A / 2 ≤ A - ‖x‖ := by linarith
      have h2 : r / 2 ≤ 2 * r - A - ‖x‖ := by linarith
      nlinarith
    have hΔ_ge : A * r / 4 ≤ (ValidSet.ball A hA hn2).deltaSq (r • u.1) x := by
      rw [hΔ]; nlinarith [lt_of_lt_of_le hA hrA]
    have hexp : Real.exp (-α * (ValidSet.ball A hA hn2).deltaSq (r • u.1) x / 2) ≤
        Real.exp (-α * A * r / 8) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmem : A • u.1 ∈ Metric.sphere (0 : E n) A := by
      simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hu]
    exact mul_le_mul (hψ_bd _ hmem) hexp (Real.exp_pos _).le hMψ_nn
  have hint_const : Integrable (fun _ : Metric.sphere (0 : E n) 1 => Mψ * Real.exp (-α * A * r / 8))
      (volume : Measure (E n)).toSphere := integrable_const _
  -- Note: even without assuming `ψ` continuous, if the LHS isn't integrable the integral is 0 ≤ RHS!
  unfold sphereAngAvg
  by_cases hint : Integrable (fun u : Metric.sphere (0 : E n) 1 =>
      ψ (A • u.1) * Real.exp (-α * (ValidSet.ball A hA hn2).deltaSq (r • u.1) x / 2))
      (volume : Measure (E n)).toSphere
  · have hle := integral_mono hint hint_const hpt
    rw [integral_const, smul_eq_mul] at hle
    rw [hDinv]
    have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
    have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
    have hmul := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (ValidSet.sphereArea n)⁻¹ *
        ((ValidSet.sphereArea n / ValidSet.sphereExtMass n A) * (α * r * A / (2 * Real.pi)) ^ p) by positivity)
    have hsimp : (ValidSet.sphereArea n)⁻¹ *
        ((ValidSet.sphereArea n / ValidSet.sphereExtMass n A) * (α * r * A / (2 * Real.pi)) ^ p) *
        ((volume : Measure (E n)).toSphere.real Set.univ * (Mψ * Real.exp (-α * A * r / 8))) =
        Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
          (α * r * A / (2 * Real.pi)) ^ p * Real.exp (-α * A * r / 8) := by
      change (ValidSet.sphereArea n)⁻¹ *
        ((ValidSet.sphereArea n / ValidSet.sphereExtMass n A) * (α * r * A / (2 * Real.pi)) ^ p) *
        (ValidSet.sphereArea n * (Mψ * Real.exp (-α * A * r / 8))) = _
      field_simp [hω_pos.ne', hW_pos.ne']
    linarith
  · rw [integral_undef hint, mul_zero]
    have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
    have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
    positivity

/-- Outer identity \eqref{eq:outer-s} for `S_α(r, x; ψ)` when `‖x‖ > 0` and `r ≥ A`. -/
lemma sphereAngAvg_outer_eq {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {α r : ℝ} (hα : 0 < α) (hrA : A ≤ r) {x : E n} (hx_pos : 0 < ‖x‖) (ψ : E n → ℝ) :
    sphereAngAvg hn2 hA α r x ψ =
      Real.exp (-α * (A - ‖x‖) * (2 * r - A - ‖x‖) / 2) *
        ((A / ‖x‖) ^ (((n - 1 : ℕ) : ℝ) / 2) / ValidSet.sphereExtMass n A) *
        (ψ (A • (‖x‖⁻¹ • x)) + sphereLaplaceEta n A ψ (α * r * ‖x‖) (‖x‖⁻¹ • x)) := by
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  set s := ‖x‖
  set v : E n := s⁻¹ • x
  have hrpos : 0 < r := lt_of_lt_of_le hA hrA
  have hℓpos : 0 < α * r * s := by positivity
  have hD := DAlpha_ball_polar hn2 hA hα hrA (norm_eLast (by omega))
  have hDinv : ((ValidSet.ball A hA hn2).DAlpha α (r • eLast (by omega)))⁻¹ =
      (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
        (α * r * A / (2 * Real.pi)) ^ p := by
    rw [hD, mul_inv, inv_div, ← Real.inv_rpow (by positivity), inv_div]
  have hint_eq : (∫ u : Metric.sphere (0 : E n) 1,
      ψ (A • u.1) * Real.exp (-α * (ValidSet.ball A hA hn2).deltaSq (r • u.1) x / 2)
      ∂(volume : Measure (E n)).toSphere) =
      Real.exp (-α * (A - s) * (2 * r - A - s) / 2) *
        ∫ u : Metric.sphere (0 : E n) 1,
          Real.exp (-(α * r * s) * (1 - inner ℝ u.1 v)) * ψ (A • u.1)
          ∂(volume : Measure (E n)).toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
    rw [deltaSq_ball_polar hn2 hA hrA hu x]
    have hinner : s - inner ℝ u.1 x = s * (1 - inner ℝ u.1 v) := by
      simp only [v, inner_smul_right]
      field_simp [hx_pos.ne']
    change ψ (A • u.1) * Real.exp (-α * ((A - s) * (2 * r - A - s) + 2 * r * (s - inner ℝ u.1 x)) / 2) = _
    rw [hinner, mul_comm (ψ (A • u.1)), ← mul_assoc (Real.exp (-α * (A - s) * (2 * r - A - s) / 2)),
        ← Real.exp_add]
    congr 2; ring
  unfold sphereAngAvg
  rw [hint_eq, integral_toSphere_laplace_eq ψ hℓpos v, hDinv]
  have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
  have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
  have hcancel : (α * r * A / (2 * Real.pi)) ^ p * (2 * Real.pi / (α * r * s)) ^ p =
      (A / s) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hα.ne', hrpos.ne', hx_pos.ne', Real.pi_ne_zero]
  calc (ValidSet.sphereArea n)⁻¹ *
        ((ValidSet.sphereArea n / ValidSet.sphereExtMass n A) * (α * r * A / (2 * Real.pi)) ^ p) *
        (Real.exp (-α * (A - s) * (2 * r - A - s) / 2) *
          ((2 * Real.pi / (α * r * s)) ^ p * (ψ (A • v) + sphereLaplaceEta n A ψ (α * r * s) v)))
      = Real.exp (-α * (A - s) * (2 * r - A - s) / 2) *
          (((ValidSet.sphereArea n)⁻¹ * ValidSet.sphereArea n) *
            ((α * r * A / (2 * Real.pi)) ^ p * (2 * Real.pi / (α * r * s)) ^ p) /
            ValidSet.sphereExtMass n A) *
          (ψ (A • v) + sphereLaplaceEta n A ψ (α * r * s) v) := by ring
    _ = Real.exp (-α * (A - s) * (2 * r - A - s) / 2) *
          ((A / s) ^ p / ValidSet.sphereExtMass n A) *
          (ψ (A • v) + sphereLaplaceEta n A ψ (α * r * s) v) := by
        rw [inv_mul_cancel₀ hω_pos.ne', one_mul, hcancel]

/-! ### 3. Tonelli Identity \eqref{eq:sph-polar} -/

/-- Tonelli polar identity \eqref{eq:sph-polar} for `K = B_A`:
for `R ≥ A`, `α > 0`, and nonnegative continuous `ψ` on `∂B_A`,
`∫_{|y| > R} ψ(π y) g(y) u_α(y; μ) dy = ∫_{B_A} (∫_{r > R} ω r^{n-1} e^{-(r-A)^2/2} S_α(r, x; ψ) dr) dμ(x)`. -/
lemma integral_sphere_polar_eq {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {α R : ℝ} (hα : 0 < α) (hRA : A ≤ R) (μ : ProbabilityMeasure (ValidSet.ball A hA hn2).toSet)
    {ψ : E n → ℝ} (hψ_cont : ContinuousOn ψ (Metric.sphere 0 A)) (hψ_nn : ∀ z, 0 ≤ ψ z) :
    ∫ y in {y : E n | R < ‖y‖},
        ψ ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).envG y *
          (ValidSet.ball A hA hn2).uAlpha α y μ =
      ∫ x : (ValidSet.ball A hA hn2).toSet,
        (∫ r in Ioi R, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
          sphereAngAvg hn2 hA α r x.1 ψ) ∂(μ : Measure (ValidSet.ball A hA hn2).toSet) := by
  let K := ValidSet.ball A hA hn2
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hRpos : 0 < R := lt_of_lt_of_le hA hRA
  have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
  have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
  rcases (isCompact_sphere (0 : E n) A).exists_bound_of_continuousOn hψ_cont with ⟨Mψ, hMψ⟩
  have hMψ_nn : 0 ≤ Mψ := le_trans (norm_nonneg (ψ (A • eLast (by omega))))
    (hMψ _ (by simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, norm_eLast]))
  have hψ_bd : ∀ z ∈ Metric.sphere (0 : E n) A, ψ z ≤ Mψ := fun z hz =>
    le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMψ z hz)
  -- Uniform bound on `S_α(r, x; ψ)` for `r ≥ A` and `x ∈ B_A` (for fixed `α > 0`!)
  -- Using `sphereAngAvg_inner_le` + `rpow_mul_exp_neg_div_eight_le` on `‖x‖ < A/2`
  -- and `sphereAngAvg_outer_eq` + `sphereLaplaceEta_uniform_bound` on `‖x‖ ≥ A/2`!
  rcases sphereLaplaceEta_uniform_bound (by omega) hA hψ_cont (show 0 < α * A ^ 2 / 2 by positivity)
    with ⟨B_eta, hB_eta⟩
  set C_ang : ℝ := max (Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
        (2 * Real.pi) ^ (-p) * (8 * p) ^ p * Real.exp (-p))
      ((2 ^ p / ValidSet.sphereExtMass n A) * (Mψ + B_eta))
  have hC_ang_nn : 0 ≤ C_ang := le_trans (by positivity) (le_max_left _ _)
  have hS_le : ∀ r ≥ A, ∀ x : K.toSet, sphereAngAvg hn2 hA α r x.1 ψ ≤ C_ang := by
    intro r hrA x
    have hrpos : 0 < r := lt_of_lt_of_le hA hrA
    by_cases hx : ‖x.1‖ < A / 2
    · refine le_trans (sphereAngAvg_inner_le hn2 hA hα hrA hx hψ_nn hψ_bd) (le_trans ?_ (le_max_left _ _))
      have hsplit : (α * r * A / (2 * Real.pi)) ^ p * Real.exp (-α * A * r / 8) =
          (2 * Real.pi) ^ (-p) * ((α * r * A) ^ p * Real.exp (-(α * r * A) / 8)) := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity)]; ring_nf
      have hpeak := rpow_mul_exp_neg_div_eight_le (p := p) (t := α * r * A) (by positivity) (by positivity)
      calc Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
            (α * r * A / (2 * Real.pi)) ^ p * Real.exp (-α * A * r / 8)
          = Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              ((α * r * A / (2 * Real.pi)) ^ p * Real.exp (-α * A * r / 8)) := by ring
        _ = Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              ((2 * Real.pi) ^ (-p) * ((α * r * A) ^ p * Real.exp (-(α * r * A) / 8))) := by rw [hsplit]
        _ ≤ Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              ((2 * Real.pi) ^ (-p) * ((8 * p) ^ p * Real.exp (-p))) := by gcongr
        _ = Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              (2 * Real.pi) ^ (-p) * (8 * p) ^ p * Real.exp (-p) := by ring
    · push Not at hx
      have hx_pos : 0 < ‖x.1‖ := lt_of_lt_of_le (by positivity) hx
      have hxA : ‖x.1‖ ≤ A := by simpa [K, ValidSet.toSet, Metric.mem_closedBall, dist_zero_right] using x.2
      rw [sphereAngAvg_outer_eq hn2 hA hα hrA hx_pos ψ]
      have hexp_le : Real.exp (-α * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) := mul_nonneg (by linarith) (by linarith)
          nlinarith)
      have hAs_le : (A / ‖x.1‖) ^ p ≤ 2 ^ p :=
        Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hx_pos]; linarith) (by positivity)
      have hv_norm : ‖‖x.1‖⁻¹ • x.1‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hmem : A • (‖x.1‖⁻¹ • x.1) ∈ Metric.sphere (0 : E n) A := by
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv_norm]
      have hℓ_ge : α * A ^ 2 / 2 ≤ α * r * ‖x.1‖ := by
        have h1 : A ^ 2 / 2 ≤ r * ‖x.1‖ := by nlinarith
        nlinarith
      have heta_le : |sphereLaplaceEta n A ψ (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1)| ≤ B_eta :=
        hB_eta (α * r * ‖x.1‖) hℓ_ge ⟨‖x.1‖⁻¹ • x.1, by simp [Metric.mem_sphere, dist_zero_right, hv_norm]⟩
      have hsum_le : ψ (A • (‖x.1‖⁻¹ • x.1)) + sphereLaplaceEta n A ψ (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) ≤
          Mψ + B_eta := by
        have h1 := hψ_bd _ hmem
        have h2 := le_abs_self (sphereLaplaceEta n A ψ (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))
        linarith
      have hsum_nn : 0 ≤ ψ (A • (‖x.1‖⁻¹ • x.1)) + sphereLaplaceEta n A ψ (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) := by
        -- From `sphereAngAvg_nonneg`!
        have hS_nn := sphereAngAvg_nonneg hn2 hA hα (r := r) x.1 hψ_nn
        rw [sphereAngAvg_outer_eq hn2 hA hα hrA hx_pos ψ] at hS_nn
        have hfac_pos : 0 < Real.exp (-α * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) *
            ((A / ‖x.1‖) ^ p / ValidSet.sphereExtMass n A) := by positivity
        nlinarith
      refine le_trans ?_ (le_max_right _ _)
      calc Real.exp (-α * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) *
            ((A / ‖x.1‖) ^ p / ValidSet.sphereExtMass n A) *
            (ψ (A • (‖x.1‖⁻¹ • x.1)) + sphereLaplaceEta n A ψ (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))
          ≤ 1 * (2 ^ p / ValidSet.sphereExtMass n A) * (Mψ + B_eta) := by
            gcongr
        _ = (2 ^ p / ValidSet.sphereExtMass n A) * (Mψ + B_eta) := by ring
  -- Now prove the Tonelli identity via `setIntegral_norm_gt_eq_polar` and `integral_integral_swap`!
  -- First, show LHS integrand is integrable on `{y | R < ‖y‖}` by comparing against `C_ang * envG`?
  -- Even cleaner: prove it via `lintegral` (Tonelli!) and convert to Bochner integral since both sides
  -- are nonnegative and finite (`≤ C_ang * W`)!
  -- Let's check: on `{y | R < ‖y‖}`, `ψ (K.proj y) * K.envG y * K.uAlpha α y μ` is continuous on `{R < ‖y‖}`!
  have hcont_lhs : ContinuousOn (fun y : E n => ψ (K.proj y) * K.envG y * K.uAlpha α y μ)
      {y : E n | R < ‖y‖} := by
    have hproj_c : ContinuousOn (fun y : E n => ψ (K.proj y)) {y : E n | R < ‖y‖} := by
      refine hψ_cont.comp K.continuous_proj.continuousOn fun y hy => ?_
      have hyA : A < ‖y‖ := lt_of_le_of_lt hRA hy
      have hypos : 0 < ‖y‖ := lt_trans hA hyA
      have hproj := ValidSet.proj_ball hA hn2 y
      simp only [not_le.mpr hyA, ↓reduceIte] at hproj
      rw [Metric.mem_sphere, dist_zero_right, hproj, norm_smul,
          Real.norm_of_nonneg (div_nonneg hA.le hypos.le), div_mul_cancel₀ _ hypos.ne']
    have hD_c : ContinuousOn (K.DAlpha α) {y : E n | R < ‖y‖} := by
      have hcongr : EqOn (K.DAlpha α)
          (fun y : E n => (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) *
            (2 * Real.pi / (α * ‖y‖ * A)) ^ p) {y : E n | R < ‖y‖} := by
        intro y hy
        have hyA : A < ‖y‖ := lt_of_le_of_lt hRA hy
        have hypos : 0 < ‖y‖ := lt_trans hA hyA
        have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
        have h := DAlpha_ball_polar hn2 hA hα hyA.le hu
        rwa [smul_inv_smul₀ hypos.ne'] at h
      refine ContinuousOn.congr ?_ hcongr
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.rpow_const ?_ fun y hy => Or.inl ?_
      · exact continuousOn_const.div ((continuousOn_const.mul continuous_norm.continuousOn).mul continuousOn_const)
          (fun y hy => by have : 0 < ‖y‖ := lt_trans hRpos hy; exact (mul_pos (mul_pos hα this) hA).ne')
      · have : 0 < ‖y‖ := lt_trans hRpos hy; exact (div_pos (by positivity) (mul_pos (mul_pos hα this) hA)).ne'
    have hu_c : ContinuousOn (fun y : E n => K.uAlpha α y μ) {y : E n | R < ‖y‖} := by
      unfold ValidSet.uAlpha
      refine (K.continuous_fAlpha α μ).continuousOn.div ?_ fun y _ =>
        (mul_pos (Real.rpow_pos_of_pos (K.envG_pos y) _) (K.DAlpha_pos hα y)).ne'
      exact (K.continuous_envG.continuousOn.rpow_const fun y _ => Or.inl (K.envG_pos y).ne').mul hD_c
    exact (hproj_c.mul K.continuous_envG.continuousOn).mul hu_c
  -- Radial integrability of `r ↦ ω * r^(n-1) * exp(-(r - A)^2 / 2)` on `Ioi R`
  have hrad_int : IntegrableOn (fun r : ℝ =>
      ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) (Ioi R) := by
    have h1 := integrableOn_radial_envG hn2 hA hRA
    exact (h1.const_mul (ValidSet.sphereArea n)).congr (Filter.Eventually.of_forall fun r => by ring)
  -- For fixed `r > R`, express `∫ u, ψ(A • u) * g(ru) * u_α(ru; μ)` as `ω * exp(-(r-A)^2/2) * ∫ x, S_α(r, x; ψ) dμ`
  have hslice : ∀ r ∈ Ioi R,
      ∫ u : Metric.sphere (0 : E n) 1,
        ψ (K.proj (r • u.1)) * K.envG (r • u.1) * K.uAlpha α (r • u.1) μ
        ∂(volume : Measure (E n)).toSphere =
      ValidSet.sphereArea n * Real.exp (-(r - A) ^ 2 / 2) *
        ∫ x : K.toSet, sphereAngAvg hn2 hA α r x.1 ψ ∂(μ : Measure K.toSet) := by
    intro r hr
    have hrA : A < r := lt_of_le_of_lt hRA hr
    have hrpos : 0 < r := lt_trans hA hrA
    -- Rewrite integrand in terms of `D_α(r • eLast)` and `∫ x, exp(-α Δ / 2) dμ`
    have hpt_u : ∀ u : Metric.sphere (0 : E n) 1,
        ψ (K.proj (r • u.1)) * K.envG (r • u.1) * K.uAlpha α (r • u.1) μ =
        Real.exp (-(r - A) ^ 2 / 2) * (K.DAlpha α (r • eLast (by omega)))⁻¹ *
          ∫ x : K.toSet, ψ (A • u.1) * Real.exp (-α * K.deltaSq (r • u.1) x.1 / 2)
            ∂(μ : Measure K.toSet) := by
      intro u
      have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hru_norm : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
      have hproj : K.proj (r • u.1) = A • u.1 := by
        rw [ValidSet.proj_ball hA hn2, hru_norm, if_neg (not_le.mpr hrA),
            smul_smul, div_mul_cancel₀ _ hrpos.ne']
      have hg : K.envG (r • u.1) = Real.exp (-(r - A) ^ 2 / 2) := by
        unfold ValidSet.envG
        rw [hproj, ← sub_smul, norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
      have hD_eq : K.DAlpha α (r • u.1) = K.DAlpha α (r • eLast (by omega)) := by
        rw [DAlpha_ball_polar hn2 hA hα hrA.le hu,
            DAlpha_ball_polar hn2 hA hα hrA.le (norm_eLast (by omega))]
      rw [hproj, hg, K.uAlpha_eq_integral_deltaSq, hD_eq]
      rw [mul_assoc (ψ (A • u.1)), mul_comm (ψ (A • u.1)), ← mul_assoc,
          mul_assoc (Real.exp (-(r - A) ^ 2 / 2) * (K.DAlpha α (r • eLast (by omega)))⁻¹),
          mul_comm _ (ψ (A • u.1)), ← integral_const_mul]
    simp_rw [hpt_u]
    rw [integral_const_mul]
    -- Swap `u ∈ S^{n-1}` and `x ∈ B_A` via `integral_integral_swap`
    have hjoint_cont : Continuous (fun q : Metric.sphere (0 : E n) 1 × K.toSet =>
        ψ (A • q.1.1) * Real.exp (-α * K.deltaSq (r • q.1.1) q.2.1 / 2)) := by
      have h1 : Continuous (fun q : Metric.sphere (0 : E n) 1 × K.toSet => ψ (A • q.1.1)) := by
        refine hψ_cont.comp_continuous (Continuous.const_smul (continuous_subtype_val.comp continuous_fst) A)
          fun q => ?_
        have hu : ‖q.1.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.1.2
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hu]
      have h2 : Continuous (fun q : Metric.sphere (0 : E n) 1 × K.toSet =>
          Real.exp (-α * K.deltaSq (r • q.1.1) q.2.1 / 2)) := by
        unfold ValidSet.deltaSq
        have hp_c : Continuous (fun q : Metric.sphere (0 : E n) 1 × K.toSet => K.proj (r • q.1.1)) :=
          K.continuous_proj.comp (Continuous.const_smul (continuous_subtype_val.comp continuous_fst) r)
        have hsub1 : Continuous (fun q : Metric.sphere (0 : E n) 1 × K.toSet => r • q.1.1 - q.2.1) :=
          (Continuous.const_smul (continuous_subtype_val.comp continuous_fst) r).sub
            (continuous_subtype_val.comp continuous_snd)
        have hsub2 : Continuous (fun q : Metric.sphere (0 : E n) 1 × K.toSet => r • q.1.1 - K.proj (r • q.1.1)) :=
          (Continuous.const_smul (continuous_subtype_val.comp continuous_fst) r).sub hp_c
        exact Real.continuous_exp.comp
          (((continuous_const.mul ((hsub1.norm.pow 2).sub (hsub2.norm.pow 2)))).div_const 2)
      exact h1.mul h2
    have hjoint_int : Integrable (Function.uncurry fun u : Metric.sphere (0 : E n) 1 => fun x : K.toSet =>
        ψ (A • u.1) * Real.exp (-α * K.deltaSq (r • u.1) x.1 / 2))
        ((volume : Measure (E n)).toSphere.prod (μ : Measure K.toSet)) :=
      hjoint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_integral_swap hjoint_int]
    -- Pull `(D_α)⁻¹` inside and multiply/divide by `ω`
    rw [← integral_const_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold sphereAngAvg
    field_simp [hω_pos.ne']
    ring
  -- Check integrability of the LHS on `{y | R < ‖y‖}` by using `hslice` and `hS_le`!
  -- Wait: on `{y | R < ‖y‖}`, for `y = r • u`, `ψ(π y) g(y) u_α(y)` is bounded in integral over `u` by
  -- `ω * exp(-(r-A)^2/2) * C_ang`, so `∫⁻_{|y| > R} ofReal(LHS) < ⊤`!
  -- Actually even simpler: on `{y | R < ‖y‖}`, `0 ≤ ψ (K.proj y) * K.envG y * K.uAlpha α y μ`!
  -- And `K.uAlpha α y μ` on `‖y‖ > R`: `fAlpha α y μ ≤ g(y)^α` (since `‖y-x‖ ≥ ‖y - π y‖`)!
  -- Wait: `u_α(y) ≤ (D_α(y))⁻¹ = (ω/W) * (α * ‖y‖ * A / (2π))^p` which is POLYNOMIAL in `‖y‖`, times `exp(-(‖y‖-A)^2/2)`!
  -- That proves `IntegrableOn (fun y => ψ (K.proj y) * K.envG y * K.uAlpha α y μ) {y | R < ‖y‖}` in 5 LINES!
  have hint_lhs : IntegrableOn (fun y : E n => ψ (K.proj y) * K.envG y * K.uAlpha α y μ)
      {y : E n | R < ‖y‖} volume := by
    rcases exists_bound_rpow_mul_exp_neg_sq (p := p) (c := (1 / 4 : ℝ)) (a := 2 * A) (r₀ := A)
      (by positivity) (by positivity) hA with ⟨C_r, hC_r_pos, hC_r⟩
    set C₀ : ℝ := Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
      (α * A / (2 * Real.pi)) ^ p * Real.exp (A ^ 2 / 2) * C_r
    have hdom : Integrable (fun y : E n => C₀ * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) volume :=
      (ValidSet.integrable_exp_neg_mul_norm_sq (n := n) (c := (1 / 4 : ℝ)) (by positivity)).const_mul C₀
    refine hdom.integrableOn.mono'
      (hcont_lhs.aestronglyMeasurable (isOpen_lt continuous_const continuous_norm).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
    have hyA : A < ‖y‖ := lt_of_le_of_lt hRA hy
    have hypos : 0 < ‖y‖ := lt_trans hA hyA
    have hu_nn : 0 ≤ K.uAlpha α y μ := (K.uAlpha_pos hα y μ).le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn _) (K.envG_pos y).le) hu_nn)]
    have hproj_mem : K.proj y ∈ Metric.sphere (0 : E n) A := by
      have hproj := ValidSet.proj_ball hA hn2 y
      simp only [not_le.mpr hyA, ↓reduceIte] at hproj
      rw [Metric.mem_sphere, dist_zero_right, hproj, norm_smul,
          Real.norm_of_nonneg (div_nonneg hA.le hypos.le), div_mul_cancel₀ _ hypos.ne']
    have hg_eq : K.envG y = Real.exp (-(‖y‖ - A) ^ 2 / 2) := by
      have hproj := ValidSet.proj_ball hA hn2 y
      simp only [not_le.mpr hyA, ↓reduceIte] at hproj
      have hdist : ‖y - K.proj y‖ = ‖y‖ - A := by
        rw [hproj, show y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y by rw [sub_smul, one_smul],
            norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hypos]; exact hyA.le)]
        field_simp
      simp [ValidSet.envG, hdist]
    have hu_le_Dinv : K.uAlpha α y μ ≤ (K.DAlpha α y)⁻¹ := by
      rw [K.uAlpha_eq_integral_deltaSq]
      have hle1 : ∫ x : K.toSet, Real.exp (-α * K.deltaSq y x.1 / 2) ∂(μ : Measure K.toSet) ≤ 1 := by
        calc ∫ x : K.toSet, Real.exp (-α * K.deltaSq y x.1 / 2) ∂(μ : Measure K.toSet)
            ≤ ∫ _ : K.toSet, (1 : ℝ) ∂(μ : Measure K.toSet) := by
              refine integral_mono ?_ (integrable_const 1) fun x => ?_
              · exact (Continuous.integrable_of_hasCompactSupport
                  (by unfold ValidSet.deltaSq; fun_prop) (HasCompactSupport.of_compactSpace _))
              · exact Real.exp_le_one_iff.mpr (by
                  have hΔ : 0 ≤ K.deltaSq y x.1 := le_trans (sq_nonneg _) (K.deltaSq_ge_norm_proj_sub_sq y x.2)
                  nlinarith)
          _ = 1 := by rw [integral_const, smul_eq_mul, mul_one]; simp
      calc (K.DAlpha α y)⁻¹ * ∫ x : K.toSet, Real.exp (-α * K.deltaSq y x.1 / 2) ∂(μ : Measure K.toSet)
          ≤ (K.DAlpha α y)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (K.DAlpha_pos hα y).le)
        _ = (K.DAlpha α y)⁻¹ := mul_one _
    have hDinv_eq : (K.DAlpha α y)⁻¹ =
        (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
          (α * A / (2 * Real.pi)) ^ p * ‖y‖ ^ p := by
      have hu1 : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
      have hD := DAlpha_ball_polar hn2 hA hα hyA.le hu1
      rw [smul_inv_smul₀ hypos.ne'] at hD
      rw [hD, mul_inv, inv_div, ← Real.inv_rpow (by positivity), inv_div]
      have hsplit : α * ‖y‖ * A / (2 * Real.pi) = (α * A / (2 * Real.pi)) * ‖y‖ := by ring
      rw [hsplit, Real.mul_rpow (by positivity) hypos.le]; ring
    have hexp_split : Real.exp (-(‖y‖ - A) ^ 2 / 2) =
        Real.exp (A ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * (‖y‖ - 2 * A) ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ψ (K.proj y) * K.envG y * K.uAlpha α y μ
        ≤ Mψ * Real.exp (-(‖y‖ - A) ^ 2 / 2) * (K.DAlpha α y)⁻¹ := by
          rw [← hg_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hψ_bd _ hproj_mem) (K.envG_pos y).le)
            hu_le_Dinv hu_nn (mul_nonneg hMψ_nn (K.envG_pos y).le)
      _ = Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
            (α * A / (2 * Real.pi)) ^ p * Real.exp (A ^ 2 / 2) *
            (‖y‖ ^ p * Real.exp (-(1 / 4 : ℝ) * (‖y‖ - 2 * A) ^ 2)) *
            Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
          rw [hDinv_eq, hexp_split]; ring
      _ ≤ Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
            (α * A / (2 * Real.pi)) ^ p * Real.exp (A ^ 2 / 2) * C_r *
            Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
          gcongr; exact hC_r ‖y‖ hyA.le
      _ = C₀ * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := rfl
  -- Apply `setIntegral_norm_gt_eq_polar`, rewrite inner integral with `hslice`, and swap `r` and `x`!
  rw [setIntegral_norm_gt_eq_polar (by omega) hRpos hint_lhs]
  have hcongr_r : ∀ r ∈ Ioi R,
      r ^ (n - 1) * (∫ u : Metric.sphere (0 : E n) 1,
        ψ (K.proj (r • u.1)) * K.envG (r • u.1) * K.uAlpha α (r • u.1) μ
        ∂(volume : Measure (E n)).toSphere) =
      ∫ x : K.toSet, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
        sphereAngAvg hn2 hA α r x.1 ψ ∂(μ : Measure K.toSet) := by
    intro r hr
    rw [hslice r hr, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r]
  -- Swap `r ∈ Ioi R` and `x ∈ K.toSet` via `integral_integral_swap`
  have hjoint_rx : Integrable (Function.uncurry fun r : ℝ => fun x : K.toSet =>
      ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
        sphereAngAvg hn2 hA α r x.1 ψ)
      ((volume.restrict (Ioi R)).prod (μ : Measure K.toSet)) := by
    have hdom_prod : Integrable (fun q : ℝ × K.toSet =>
        (ValidSet.sphereArea n * q.1 ^ (n - 1) * Real.exp (-(q.1 - A) ^ 2 / 2)) * C_ang)
        ((volume.restrict (Ioi R)).prod (μ : Measure K.toSet)) :=
      hrad_int.mul_prod (integrable_const C_ang)
    have hmeas_S : Measurable (fun q : ℝ × K.toSet => sphereAngAvg hn2 hA α q.1 q.2.1 ψ) := by
      unfold sphereAngAvg
      have h1 : Measurable (fun q : ℝ × K.toSet =>
          (ValidSet.sphereArea n)⁻¹ * ((ValidSet.ball A hA hn2).DAlpha α (q.1 • eLast (by omega)))⁻¹) :=
        measurable_const.mul (((K.measurable_DAlpha α).comp (measurable_fst.smul_const _)).inv)
      have h2 : Measurable (fun q : ℝ × K.toSet =>
          ∫ u : Metric.sphere (0 : E n) 1,
            ψ (A • u.1) * Real.exp (-α * K.deltaSq (q.1 • u.1) q.2.1 / 2)
            ∂(volume : Measure (E n)).toSphere) := by
        refine (StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × K.toSet) × Metric.sphere (0 : E n) 1 =>
            ψ (A • p.2.1) * Real.exp (-α * K.deltaSq (p.1.1 • p.2.1) p.1.2.1 / 2)) ?_).measurable
        have hψ_m : Measurable (fun u : Metric.sphere (0 : E n) 1 => ψ (A • u.1)) := by
          refine (hψ_cont.comp_continuous (Continuous.const_smul continuous_subtype_val A) fun u => ?_).measurable
          have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
          simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hu]
        have hΔ_m : Measurable (fun p : (ℝ × K.toSet) × Metric.sphere (0 : E n) 1 =>
            Real.exp (-α * K.deltaSq (p.1.1 • p.2.1) p.1.2.1 / 2)) := by
          unfold ValidSet.deltaSq
          have hsm : Measurable (fun p : (ℝ × K.toSet) × Metric.sphere (0 : E n) 1 => p.1.1 • p.2.1) :=
            (measurable_fst.comp measurable_fst).smul (measurable_subtype_coe.comp measurable_snd)
          have hsub1 := hsm.sub (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
          have hsub2 := hsm.sub (K.measurable_proj.comp hsm)
          exact Real.continuous_exp.measurable.comp
            ((measurable_const.mul ((hsub1.norm.pow_const 2).sub (hsub2.norm.pow_const 2))).div_const 2)
        exact ((hψ_m.comp measurable_snd).mul hΔ_m).stronglyMeasurable
      exact h1.mul h2
    refine hdom_prod.mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun q : ℝ × K.toSet =>
        ValidSet.sphereArea n * q.1 ^ (n - 1) * Real.exp (-(q.1 - A) ^ 2 / 2)).mul hmeas_S).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with q hq
      have hqA : A ≤ q.1 := le_trans hRA hq.le
      have hqpos : 0 < q.1 := lt_of_lt_of_le hA hqA
      change ‖ValidSet.sphereArea n * q.1 ^ (n - 1) * Real.exp (-(q.1 - A) ^ 2 / 2) *
          sphereAngAvg hn2 hA α q.1 q.2.1 ψ‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sphereAngAvg_nonneg hn2 hA hα q.2.1 hψ_nn))]
      exact mul_le_mul_of_nonneg_left (hS_le q.1 hqA q.2) (by positivity)
  exact MeasureTheory.integral_integral_swap hjoint_rx

/-! ### 4. Lemma 3, Part (1): Uniform Radial Tail Bound `M_sph` -/

/-- **Lemma 3 (Part 1, uniform radial tail bound):**
There exists `M_sph < ∞` (depending only on `n, A`) and `α₀ > 0` such that for all `α ≥ α₀`,
every probability measure `μ` on `B_A`, and every `R ≥ A`,
`∫_{|y| > R} g(y) u_α(y; μ) dy ≤ M_sph * ∫_{|y| > R} g(y) dy`. -/
theorem sphere_tail_bound {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A) :
    ∃ M_sph : ℝ, 0 < M_sph ∧ ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ α ≥ α₀, ∀ (μ : ProbabilityMeasure (ValidSet.ball A hA hn2).toSet),
        ∀ R ≥ A,
          ∫ y in {y : E n | R < ‖y‖},
            (ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha α y μ ≤
          M_sph * ∫ y in {y : E n | R < ‖y‖}, (ValidSet.ball A hA hn2).envG y := by
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
  have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
  set M_sph : ℝ := max ((ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
        (2 * Real.pi) ^ (-p) * (8 * p) ^ p * Real.exp (-p))
      (2 ^ (p + 1) / ValidSet.sphereExtMass n A)
  have hM_pos : 0 < M_sph := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  -- Choose `L₁` such that `sphereLaplaceEps n A (fun _ => 1) ℓ₀ ≤ 1` for `ℓ₀ ≥ L₁`
  have hlim1 := tendsto_sphereLaplaceEps_zero (by omega : 1 ≤ n) hA
    (continuousOn_const : ContinuousOn (fun _ : E n => (1 : ℝ)) (Metric.sphere 0 A))
  rcases Metric.tendsto_atTop.mp hlim1 1 zero_lt_one with ⟨L₁, hL₁⟩
  set α₀ : ℝ := max 1 (max (8 * p / A ^ 2) (2 * max L₁ 1 / A ^ 2))
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M_sph, hM_pos, α₀, hα₀_pos, fun α hα μ R hRA => ?_⟩
  have hαpos : 0 < α := lt_of_lt_of_le hα₀_pos hα
  have hℓ₀_ge : max L₁ 1 ≤ α * A ^ 2 / 2 := by
    have h1 : 2 * max L₁ 1 / A ^ 2 ≤ α :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα
    rw [div_le_iff₀ (sq_pos_of_pos hA)] at h1; linarith
  have heps_le : sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2 / 2) ≤ 1 := by
    have h1 := hL₁ (α * A ^ 2 / 2) (le_trans (le_max_left _ _) hℓ₀_ge)
    have hnn := sphereLaplaceEps_nonneg (by omega : 1 ≤ n) hA
      (continuousOn_const : ContinuousOn (fun _ : E n => (1 : ℝ)) (Metric.sphere 0 A))
      (by positivity : 0 < α * A ^ 2 / 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    exact h1.le
  -- Uniformly `S_α(r, x; 1) ≤ M_sph` for all `r ≥ A` and `x ∈ B_A`
  have hS_le : ∀ r ≥ A, ∀ x : (ValidSet.ball A hA hn2).toSet,
      sphereAngAvg hn2 hA α r x.1 (fun _ => 1) ≤ M_sph := by
    intro r hrA x
    have hrpos : 0 < r := lt_of_lt_of_le hA hrA
    by_cases hx : ‖x.1‖ < A / 2
    · refine le_trans (sphereAngAvg_inner_le hn2 hA hαpos hrA hx (fun _ => zero_le_one)
        (Mψ := 1) (fun _ _ => le_rfl)) (le_trans ?_ (le_max_left _ _))
      have hsplit : (α * r * A / (2 * Real.pi)) ^ p * Real.exp (-α * A * r / 8) =
          (2 * Real.pi) ^ (-p) * ((α * r * A) ^ p * Real.exp (-(α * r * A) / 8)) := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity)]; ring_nf
      have hpeak := rpow_mul_exp_neg_div_eight_le (p := p) (t := α * r * A) (by positivity) (by positivity)
      calc 1 * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
            (α * r * A / (2 * Real.pi)) ^ p * Real.exp (-α * A * r / 8)
          = (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              ((2 * Real.pi) ^ (-p) * ((α * r * A) ^ p * Real.exp (-(α * r * A) / 8))) := by
            rw [one_mul, mul_assoc, hsplit]
        _ ≤ (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              ((2 * Real.pi) ^ (-p) * ((8 * p) ^ p * Real.exp (-p))) := by gcongr
        _ = (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
              (2 * Real.pi) ^ (-p) * (8 * p) ^ p * Real.exp (-p) := by ring
    · push Not at hx
      have hx_pos : 0 < ‖x.1‖ := lt_of_lt_of_le (by positivity) hx
      have hxA : ‖x.1‖ ≤ A := by
        simpa [ValidSet.toSet, Metric.mem_closedBall, dist_zero_right] using x.2
      rw [sphereAngAvg_outer_eq hn2 hA hαpos hrA hx_pos (fun _ => 1)]
      have hexp_le : Real.exp (-α * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) := mul_nonneg (by linarith) (by linarith)
          nlinarith)
      have hAs_le : (A / ‖x.1‖) ^ p ≤ 2 ^ p :=
        Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hx_pos]; linarith) (by positivity)
      have hv_norm : ‖‖x.1‖⁻¹ • x.1‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have heta_le : |sphereLaplaceEta n A (fun _ => 1) (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1)| ≤ 1 :=
        le_trans (abs_sphereLaplaceEta_le_eps (by omega : 1 ≤ n) hA continuousOn_const
          (by positivity : 0 < α * A ^ 2 / 2)
          (by nlinarith [mul_le_mul hrA hx (by positivity) (by positivity)])
          ⟨‖x.1‖⁻¹ • x.1, by simp [Metric.mem_sphere, dist_zero_right, hv_norm]⟩) heps_le
      have hsum_le : 1 + sphereLaplaceEta n A (fun _ => 1) (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) ≤ 2 := by
        linarith [le_abs_self (sphereLaplaceEta n A (fun _ => 1) (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))]
      have hsum_nn : 0 ≤ 1 + sphereLaplaceEta n A (fun _ => 1) (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) := by
        linarith [neg_abs_le (sphereLaplaceEta n A (fun _ => 1) (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))]
      refine le_trans ?_ (le_max_right _ _)
      calc Real.exp (-α * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) *
            ((A / ‖x.1‖) ^ p / ValidSet.sphereExtMass n A) *
            (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))
          ≤ 1 * (2 ^ p / ValidSet.sphereExtMass n A) * 2 := by gcongr
        _ = 2 ^ (p + 1) / ValidSet.sphereExtMass n A := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  -- Apply `integral_sphere_polar_eq` with `ψ ≡ 1`
  have hpol := integral_sphere_polar_eq hn2 hA hαpos hRA μ
    (continuousOn_const : ContinuousOn (fun _ : E n => (1 : ℝ)) (Metric.sphere 0 A))
    (fun _ => zero_le_one)
  simp only [one_mul] at hpol
  rw [hpol, integral_envG_norm_gt_eq_polar hn2 hA hRA]
  have hrad_int := integrableOn_radial_envG hn2 hA hRA
  have hrad_int_M : IntegrableOn (fun r : ℝ =>
      ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) * M_sph) (Ioi R) :=
    ((hrad_int.const_mul (ValidSet.sphereArea n)).mul_const M_sph).congr
      (Filter.Eventually.of_forall fun r => by ring)
  have hinner_le : ∀ x : (ValidSet.ball A hA hn2).toSet,
      (∫ r in Ioi R, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
        sphereAngAvg hn2 hA α r x.1 (fun _ => 1)) ≤
      M_sph * (ValidSet.sphereArea n * ∫ r in Ioi R, r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) := by
    intro x
    have hint_x : IntegrableOn (fun r : ℝ =>
        ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
          sphereAngAvg hn2 hA α r x.1 (fun _ => 1)) (Ioi R) := by
      refine hrad_int_M.mono' ?_ ?_
      · have hS_m : Measurable (fun r : ℝ => sphereAngAvg hn2 hA α r x.1 (fun _ => 1)) := by
          unfold sphereAngAvg
          refine (measurable_const.mul (((ValidSet.ball A hA hn2).measurable_DAlpha α).comp
            (measurable_id.smul_const _)).inv).mul ?_
          refine (StronglyMeasurable.integral_prod_right' (f := fun q : ℝ × Metric.sphere (0 : E n) 1 =>
            (1 : ℝ) * Real.exp (-α * (ValidSet.ball A hA hn2).deltaSq (q.1 • q.2.1) x.1 / 2)) ?_).measurable
          unfold ValidSet.deltaSq
          have hsm : Measurable (fun q : ℝ × Metric.sphere (0 : E n) 1 => q.1 • q.2.1) :=
            measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)
          have hsub1 : Measurable (fun q : ℝ × Metric.sphere (0 : E n) 1 => q.1 • q.2.1 - x.1) :=
            hsm.sub measurable_const
          have hsub2 := hsm.sub ((ValidSet.ball A hA hn2).measurable_proj.comp hsm)
          exact (measurable_const.mul (Real.continuous_exp.measurable.comp
            ((measurable_const.mul ((hsub1.norm.pow_const 2).sub (hsub2.norm.pow_const 2))).div_const 2))).stronglyMeasurable
        exact ((by fun_prop : Measurable fun r : ℝ =>
          ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)).mul hS_m).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hrA : A ≤ r := le_trans hRA hr.le
        have hrpos : 0 < r := lt_of_lt_of_le hA hrA
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sphereAngAvg_nonneg hn2 hA hαpos x.1 (fun _ => zero_le_one)))]
        exact mul_le_mul_of_nonneg_left (hS_le r hrA x) (by positivity)
    calc ∫ r in Ioi R, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
            sphereAngAvg hn2 hA α r x.1 (fun _ => 1)
        ≤ ∫ r in Ioi R, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) * M_sph := by
          refine setIntegral_mono_on hint_x hrad_int_M measurableSet_Ioi fun r hr => ?_
          have hrA : A ≤ r := le_trans hRA hr.le
          have hrpos : 0 < r := lt_of_lt_of_le hA hrA
          exact mul_le_mul_of_nonneg_left (hS_le r hrA x) (by positivity)
      _ = M_sph * (ValidSet.sphereArea n * ∫ r in Ioi R, r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) := by
          rw [integral_mul_const, mul_comm _ M_sph]
          congr 1
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  calc ∫ x : (ValidSet.ball A hA hn2).toSet,
        (∫ r in Ioi R, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
          sphereAngAvg hn2 hA α r x.1 (fun _ => 1)) ∂(μ : Measure (ValidSet.ball A hA hn2).toSet)
      ≤ ∫ _ : (ValidSet.ball A hA hn2).toSet,
          (M_sph * (ValidSet.sphereArea n * ∫ r in Ioi R, r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)))
          ∂(μ : Measure (ValidSet.ball A hA hn2).toSet) := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) (Filter.Eventually.of_forall hinner_le)
        exact Filter.Eventually.of_forall fun x => setIntegral_nonneg measurableSet_Ioi fun r hr =>
          mul_nonneg (by have : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le hA hRA) hr.le; positivity)
            (sphereAngAvg_nonneg hn2 hA hαpos x.1 (fun _ => zero_le_one))
    _ = M_sph * (ValidSet.sphereArea n * ∫ r in Ioi R, r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) := by
        simp

/-! ### 5. Lemma 3, Part (2): Weak Upper Bound \eqref{eq:weak} on `∂B_A` -/

set_option maxHeartbeats 400000 in
/-- **Lemma 3 (Part 2, weak upper bound \eqref{eq:weak} on `∂B_A`):**
If `μ_α ⇒ μ` in `P(B_A)` along `α → ∞`, then for every nonnegative `ψ` continuous on `∂B_A`,
`limsup_{α → ∞} ∫_{E_{∂B_A}} ψ(π y) g(y) u_α(y; μ_α) dy ≤ ∫_{∂B_A} ψ(x) dμ(x)`. -/
theorem sphere_weak_upper_bound {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure (ValidSet.ball A hA hn2).toSet}
    {μ : ProbabilityMeasure (ValidSet.ball A hA hn2).toSet}
    (hconv : Tendsto μs l (nhds μ))
    {ψ : E n → ℝ} (hψ_cont : ContinuousOn ψ (Metric.sphere 0 A)) (hψ_nn : ∀ z, 0 ≤ ψ z) :
    limsup (fun i => ∫ y in (ValidSet.ball A hA hn2).fiber true,
      ψ ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).envG y *
        (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) l ≤
      ∫ x : (ValidSet.ball A hA hn2).toSet,
        (Metric.sphere (0 : E n) A).indicator ψ x.1 ∂(μ : Measure (ValidSet.ball A hA hn2).toSet) := by
  let K := ValidSet.ball A hA hn2
  haveI : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
  have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
  rcases (isCompact_sphere (0 : E n) A).exists_bound_of_continuousOn hψ_cont with ⟨Mψ, hMψ⟩
  have hMψ_nn : 0 ≤ Mψ := le_trans (norm_nonneg (ψ (A • eLast (by omega))))
    (hMψ _ (by simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, norm_eLast]))
  have hψ_bd : ∀ z ∈ Metric.sphere (0 : E n) A, ψ z ≤ Mψ := fun z hz =>
    le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMψ z hz)
  -- Notice `E_{∂B_A} = {y | A ≤ ‖y‖}` differs from `{y | A < ‖y‖}` by `Metric.sphere 0 A` (measure 0!)
  have hae_fiber : ((ValidSet.ball A hA hn2).fiber true : Set (E n)) =ᵐ[volume] {y : E n | A < ‖y‖} := by
    rw [ValidSet.fiber_ball_sphere hA hn2]
    have hdiff : ({y : E n | A ≤ ‖y‖} \ {y : E n | A < ‖y‖}) = Metric.sphere (0 : E n) A := by
      ext y
      simp only [mem_diff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
      · intro h; exact ⟨h.ge, h.le⟩
    have hsub : {y : E n | A < ‖y‖} ⊆ {y : E n | A ≤ ‖y‖} := fun y (hy : A < ‖y‖) =>
      show A ≤ ‖y‖ from le_of_lt hy
    rw [ae_eq_set]
    constructor
    · rw [hdiff]; exact Measure.addHaar_sphere volume (0 : E n) A
    · rw [diff_eq_empty.mpr hsub, measure_empty]
  have hfib_eq : ∀ i,
      ∫ y in (ValidSet.ball A hA hn2).fiber true,
        ψ ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).envG y *
          (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) =
      ∫ y in {y : E n | A < ‖y‖},
        ψ ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).envG y *
          (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) :=
    fun _ => setIntegral_congr_set hae_fiber
  simp_rw [hfib_eq]
  -- For any `δ ∈ (0, A / 4)`, build a continuous upper envelope `H_δ ∈ C_b(B_A)` of `ψ(A x / ‖x‖) 1_{A_δ}`
  have hstep_δ : ∀ δ : ℝ, 0 < δ → δ < A / 4 →
      limsup (fun i => ∫ y in {y : E n | A < ‖y‖},
        ψ (K.proj y) * K.envG y * K.uAlpha (α i) y (μs i)) l ≤
      (A / (A - δ)) ^ p *
        ∫ x : K.toSet,
          (if A - 2 * δ < ‖x.1‖ then
            max 0 (min 1 ((‖x.1‖ - (A - 2 * δ)) / δ)) * ψ (A • (‖x.1‖⁻¹ • x.1))
          else 0) ∂(μ : Measure K.toSet) := by
    intro δ hδ hδA
    have hAδ_pos : 0 < A - δ := by linarith
    have hA2δ_pos : 0 < A - 2 * δ := by linarith
    -- Define the continuous bounded function `H_δ : K.toSet → ℝ`
    let H_fun : K.toSet → ℝ := fun x =>
      if A - 2 * δ < ‖x.1‖ then
        max 0 (min 1 ((‖x.1‖ - (A - 2 * δ)) / δ)) * ψ (A • (‖x.1‖⁻¹ • x.1))
      else 0
    have hH_cont : Continuous H_fun := by
      -- Prove continuity at every `x : K.toSet` using open sets `{‖x‖ > A - 2δ}` and `{‖x‖ < A - δ}`
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : A - 2 * δ < ‖x.1‖
      · have hopen : IsOpen {z : K.toSet | A - 2 * δ < ‖z.1‖} :=
          isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
        have hcont_on : ContinuousOn H_fun {z : K.toSet | A - 2 * δ < ‖z.1‖} := by
          have heq : EqOn H_fun (fun z : K.toSet =>
              max 0 (min 1 ((‖z.1‖ - (A - 2 * δ)) / δ)) * ψ (A • (‖z.1‖⁻¹ • z.1)))
              {z : K.toSet | A - 2 * δ < ‖z.1‖} := fun z hz => if_pos hz
          refine ContinuousOn.congr ?_ heq
          refine ContinuousOn.mul ?_ ?_
          · exact (by fun_prop : Continuous fun z : K.toSet =>
              max 0 (min 1 ((‖z.1‖ - (A - 2 * δ)) / δ))).continuousOn
          · refine hψ_cont.comp ?_ fun z hz => ?_
            · have hnz : ∀ z ∈ {z : K.toSet | A - 2 * δ < ‖z.1‖}, ‖z.1‖ ≠ 0 :=
                fun z hz => (lt_trans hA2δ_pos hz).ne'
              exact ContinuousOn.const_smul
                ((ContinuousOn.inv₀ (continuous_norm.comp continuous_subtype_val).continuousOn hnz).smul
                  continuous_subtype_val.continuousOn) A
            · have hzpos : 0 < ‖z.1‖ := lt_trans hA2δ_pos hz
              have hv : ‖‖z.1‖⁻¹ • z.1‖ = 1 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
              simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv]
        exact hcont_on.continuousAt (hopen.mem_nhds hx)
      · -- At `‖x.1‖ ≤ A - 2δ`, `H_fun x = 0`, and near `x` we have `|H_fun z| ≤ Mψ * max 0 ((‖z.1‖ - (A - 2δ)) / δ) → 0`
        have hzero : H_fun x = 0 := if_neg hx
        rw [ContinuousAt, hzero, Metric.tendsto_nhds]
        intro ε hε
        have hnear : ∀ᶠ z : K.toSet in nhds x, ‖z.1‖ - (A - 2 * δ) < ε * δ / (Mψ + 1) := by
          have hlim_n : Tendsto (fun z : K.toSet => ‖z.1‖ - (A - 2 * δ)) (nhds x)
              (nhds (‖x.1‖ - (A - 2 * δ))) :=
            ((continuous_norm.comp continuous_subtype_val).sub continuous_const).continuousAt
          exact hlim_n.eventually (Iio_mem_nhds (by
            have : ‖x.1‖ - (A - 2 * δ) ≤ 0 := by linarith
            have : 0 < ε * δ / (Mψ + 1) := by positivity
            linarith))
        filter_upwards [hnear] with z hz
        rw [Real.dist_eq, sub_zero]
        by_cases hz2 : A - 2 * δ < ‖z.1‖
        · simp only [H_fun, if_pos hz2]
          have hzpos : 0 < ‖z.1‖ := lt_trans hA2δ_pos hz2
          have hv : ‖‖z.1‖⁻¹ • z.1‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
          have hmem : A • (‖z.1‖⁻¹ • z.1) ∈ Metric.sphere (0 : E n) A := by
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv]
          have hψz : 0 ≤ ψ (A • (‖z.1‖⁻¹ • z.1)) ∧ ψ (A • (‖z.1‖⁻¹ • z.1)) ≤ Mψ :=
            ⟨hψ_nn _, hψ_bd _ hmem⟩
          rw [abs_of_nonneg (mul_nonneg (le_max_left _ _) hψz.1)]
          have hcut_le : max 0 (min 1 ((‖z.1‖ - (A - 2 * δ)) / δ)) ≤ (‖z.1‖ - (A - 2 * δ)) / δ := by
            refine max_le (div_nonneg (by linarith) hδ.le) (min_le_right _ _)
          calc max 0 (min 1 ((‖z.1‖ - (A - 2 * δ)) / δ)) * ψ (A • (‖z.1‖⁻¹ • z.1))
              ≤ ((‖z.1‖ - (A - 2 * δ)) / δ) * Mψ :=
                mul_le_mul hcut_le hψz.2 hψz.1 (div_nonneg (by linarith) hδ.le)
            _ ≤ (ε * δ / (Mψ + 1) / δ) * Mψ := by gcongr
            _ = ε * (Mψ / (Mψ + 1)) := by field_simp [hδ.ne']
            _ < ε := by
                have : Mψ / (Mψ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
                nlinarith
        · simp only [H_fun, if_neg hz2, abs_zero]; exact hε
    let H_bcf : BoundedContinuousFunction K.toSet ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨H_fun, hH_cont⟩
    -- Weak convergence gives `∫ H_δ dμ_α → ∫ H_δ dμ`
    have hH_lim : Tendsto (fun i => ∫ x : K.toSet, H_fun x ∂(μs i : Measure K.toSet)) l
        (nhds (∫ x : K.toSet, H_fun x ∂(μ : Measure K.toSet))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) H_bcf
    -- Define the uniform error `err(α)` on `{‖x‖ < A - δ}` and angular error `ε_ψ(α A^2 / 2)`
    let errInner : ℝ → ℝ := fun a =>
      Mψ * (ValidSet.sphereArea n / (ValidSet.sphereExtMass n A * (2 * Real.pi) ^ p)) *
        (a * A ^ 2) ^ p * Real.exp (-a * A ^ 2 / 8)
    let errMid : ℝ → ℝ := fun a =>
      Real.exp (-a * δ ^ 2 / 2) * (2 ^ p / ValidSet.sphereExtMass n A) *
        (Mψ + sphereLaplaceEps n A ψ (a * A ^ 2 / 2))
    let errFun : ℝ → ℝ := fun a =>
      ValidSet.sphereExtMass n A * (errInner a + errMid a) +
        (A / (A - δ)) ^ p * sphereLaplaceEps n A ψ (a * A ^ 2 / 2)
    have herr_lim : Tendsto (fun i => errFun (α i)) l (nhds 0) := by
      have heps_lim : Tendsto (fun a : ℝ => sphereLaplaceEps n A ψ (a * A ^ 2 / 2)) atTop (nhds 0) :=
        (tendsto_sphereLaplaceEps_zero (by omega : 1 ≤ n) hA hψ_cont).comp
          (Tendsto.atTop_div_const zero_lt_two (Tendsto.atTop_mul_const (sq_pos_of_pos hA) tendsto_id))
      have hinner_lim : Tendsto errInner atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => t ^ p * Real.exp (-t / 8)) atTop (nhds 0) := by
          have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 8 : ℝ) (by positivity)
          simpa [div_eq_mul_inv, mul_comm] using this
        have h2 := (h1.comp (Tendsto.atTop_mul_const (sq_pos_of_pos hA) tendsto_id)).const_mul
          (Mψ * (ValidSet.sphereArea n / (ValidSet.sphereExtMass n A * (2 * Real.pi) ^ p)))
        simpa [errInner, mul_assoc] using h2
      have hmid_lim : Tendsto errMid atTop (nhds 0) := by
        have hexp0 : Tendsto (fun a : ℝ => Real.exp (-a * δ ^ 2 / 2)) atTop (nhds 0) := by
          have h1 : Tendsto (fun a : ℝ => -(δ ^ 2 / 2) * a) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) tendsto_id
          have h2 := Real.tendsto_exp_atBot.comp h1
          exact h2.congr fun a => by dsimp; ring_nf
        have h3 := (hexp0.mul_const (2 ^ p / ValidSet.sphereExtMass n A)).mul
          ((tendsto_const_nhds (x := Mψ)).add heps_lim)
        simpa [errMid] using h3
      have htot : Tendsto errFun atTop (nhds 0) := by
        have h1 := ((hinner_lim.add hmid_lim).const_mul (ValidSet.sphereExtMass n A)).add
          (heps_lim.const_mul ((A / (A - δ)) ^ p))
        simpa [errFun] using h1
      exact htot.comp hα_top
    -- Eventually (once `α i * A^2 ≥ 8 * p` and `α i > 0`), the integral is bounded by
    -- `(A / (A - δ))^p * ∫ H_δ dμ_{α i} + errFun (α i)`!
    have hev_le : ∀ᶠ i in l,
        (∫ y in {y : E n | A < ‖y‖}, ψ (K.proj y) * K.envG y * K.uAlpha (α i) y (μs i)) ≤
        (A / (A - δ)) ^ p * (∫ x : K.toSet, H_fun x ∂(μs i : Measure K.toSet)) + errFun (α i) := by
      filter_upwards [hα_top.eventually (eventually_ge_atTop (max 1 (8 * p / A ^ 2)))] with i hi
      have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hi)
      have hαA2 : 8 * p ≤ α i * A ^ 2 := by
        have h1 : 8 * p / A ^ 2 ≤ α i := le_trans (le_max_right _ _) hi
        rwa [div_le_iff₀ (sq_pos_of_pos hA)] at h1
      have hpol := integral_sphere_polar_eq hn2 hA hαpos le_rfl (μs i) hψ_cont hψ_nn
      rw [hpol]
      have hrad_int := integrableOn_radial_envG hn2 hA le_rfl
      have hW_polar := sphereExtMass_eq_polar hn2 hA
      have heps_nn := sphereLaplaceEps_nonneg (by omega : 1 ≤ n) hA hψ_cont
        (by positivity : 0 < α i * A ^ 2 / 2)
      -- Pointwise bound on the radial integral for each `x ∈ B_A`
      have hpt_x : ∀ x : K.toSet,
          (∫ r in Ioi A, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
            sphereAngAvg hn2 hA (α i) r x.1 ψ) ≤
          (A / (A - δ)) ^ p * H_fun x + errFun (α i) := by
        intro x
        have hS_bound : ∀ r ∈ Ioi A,
            sphereAngAvg hn2 hA (α i) r x.1 ψ ≤
              (A / (A - δ)) ^ p / ValidSet.sphereExtMass n A *
                (H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2)) +
              errInner (α i) + errMid (α i) := by
          intro r hr
          have hrA : A ≤ r := hr.le
          have hH_nn : 0 ≤ H_fun x := by
            simp only [H_fun]; split_ifs
            · exact mul_nonneg (le_max_left _ _) (hψ_nn _)
            · exact le_rfl
          have herrInner_nn : 0 ≤ errInner (α i) := by positivity
          have herrMid_nn : 0 ≤ errMid (α i) := by positivity
          by_cases hx1 : ‖x.1‖ < A / 2
          · have h1 := sphereAngAvg_inner_le hn2 hA hαpos hrA hx1 hψ_nn hψ_bd
            have hanti := rpow_mul_exp_neg_div_eight_antitone (p := p) (t₁ := α i * A ^ 2)
              (t₂ := α i * r * A) (by positivity) hαA2 (by nlinarith [mul_pos hαpos hA])
            have hrpos : 0 < r := lt_trans hA hr
            have hinner_le : sphereAngAvg hn2 hA (α i) r x.1 ψ ≤ errInner (α i) := by
              calc sphereAngAvg hn2 hA (α i) r x.1 ψ
                  ≤ Mψ * (ValidSet.sphereArea n / ValidSet.sphereExtMass n A) *
                      (α i * r * A / (2 * Real.pi)) ^ p * Real.exp (-α i * A * r / 8) := h1
                _ = Mψ * (ValidSet.sphereArea n / (ValidSet.sphereExtMass n A * (2 * Real.pi) ^ p)) *
                      ((α i * r * A) ^ p * Real.exp (-(α i * r * A) / 8)) := by
                    rw [Real.div_rpow (by positivity) (by positivity)]; ring_nf
                _ ≤ Mψ * (ValidSet.sphereArea n / (ValidSet.sphereExtMass n A * (2 * Real.pi) ^ p)) *
                      ((α i * A ^ 2) ^ p * Real.exp (-(α i * A ^ 2) / 8)) := by gcongr
                _ = errInner (α i) := by dsimp [errInner]; ring_nf
            have hterm1_nn : 0 ≤ (A / (A - δ)) ^ p / ValidSet.sphereExtMass n A *
                (H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2)) := by positivity
            linarith
          · push Not at hx1
            have hx_pos : 0 < ‖x.1‖ := lt_of_lt_of_le (by positivity) hx1
            have hxA : ‖x.1‖ ≤ A := by
              simpa [K, ValidSet.toSet, Metric.mem_closedBall, dist_zero_right] using x.2
            rw [sphereAngAvg_outer_eq hn2 hA hαpos hrA hx_pos ψ]
            have hv_norm : ‖‖x.1‖⁻¹ • x.1‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
            have hmem : A • (‖x.1‖⁻¹ • x.1) ∈ Metric.sphere (0 : E n) A := by
              simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv_norm]
            have heta_le := abs_sphereLaplaceEta_le_eps (by omega : 1 ≤ n) hA hψ_cont
              (ℓ₀ := α i * A ^ 2 / 2) (ℓ := α i * r * ‖x.1‖)
              (by positivity) (by
                have hmul : A * (A / 2) ≤ r * ‖x.1‖ :=
                  mul_le_mul hrA hx1 (by positivity) (lt_trans hA hr).le
                nlinarith)
              ⟨‖x.1‖⁻¹ • x.1, by simp [Metric.mem_sphere, dist_zero_right, hv_norm]⟩
            have hsum_nn : 0 ≤ ψ (A • (‖x.1‖⁻¹ • x.1)) +
                sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) := by
              have hS_nn := sphereAngAvg_nonneg hn2 hA hαpos (r := r) x.1 hψ_nn
              rw [sphereAngAvg_outer_eq hn2 hA hαpos hrA hx_pos ψ] at hS_nn
              have hfac_pos : 0 < Real.exp (-α i * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) *
                  ((A / ‖x.1‖) ^ p / ValidSet.sphereExtMass n A) := by positivity
              nlinarith
            by_cases hx2 : ‖x.1‖ < A - δ
            · -- Middle region `A / 2 ≤ ‖x.1‖ < A - δ`: bounded by `errMid (α i)`
              have hrad : δ ^ 2 ≤ (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) := by
                have h1 : δ ≤ A - ‖x.1‖ := by linarith
                have h2 : δ ≤ 2 * r - A - ‖x.1‖ := by linarith
                nlinarith
              have hexp_le : Real.exp (-α i * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) ≤
                  Real.exp (-α i * δ ^ 2 / 2) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have hAs_le : (A / ‖x.1‖) ^ p ≤ 2 ^ p :=
                Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hx_pos]; linarith) (by positivity)
              have hsum_le : ψ (A • (‖x.1‖⁻¹ • x.1)) +
                  sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) ≤
                  Mψ + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2) := by
                linarith [hψ_bd _ hmem, le_abs_self (sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))]
              have hmid_le : Real.exp (-α i * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) *
                  ((A / ‖x.1‖) ^ p / ValidSet.sphereExtMass n A) *
                  (ψ (A • (‖x.1‖⁻¹ • x.1)) + sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1)) ≤
                  errMid (α i) := by
                dsimp [errMid]; gcongr
              have hterm1_nn : 0 ≤ (A / (A - δ)) ^ p / ValidSet.sphereExtMass n A *
                  (H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2)) := by positivity
              linarith
            · -- Annulus `A - δ ≤ ‖x.1‖ ≤ A`: `H_fun x = ψ (A • (‖x.1‖⁻¹ • x.1))`!
              push Not at hx2
              have hH_eq : H_fun x = ψ (A • (‖x.1‖⁻¹ • x.1)) := by
                have hgt : A - 2 * δ < ‖x.1‖ := by linarith
                have hge1 : 1 ≤ (‖x.1‖ - (A - 2 * δ)) / δ := by
                  rw [le_div_iff₀ hδ]; linarith
                simp only [H_fun, if_pos hgt, min_eq_left hge1, max_eq_right zero_le_one, one_mul]
              have hexp_le : Real.exp (-α i * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by
                  have h1 : 0 ≤ (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) := mul_nonneg (by linarith) (by linarith)
                  nlinarith)
              have hAs_le : (A / ‖x.1‖) ^ p ≤ (A / (A - δ)) ^ p :=
                Real.rpow_le_rpow (by positivity)
                  (div_le_div_of_nonneg_left hA.le hAδ_pos hx2) (by positivity)
              have hsum_le : ψ (A • (‖x.1‖⁻¹ • x.1)) +
                  sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1) ≤
                  H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2) := by
                rw [hH_eq]
                linarith [le_abs_self (sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1))]
              have hann_le : Real.exp (-α i * (A - ‖x.1‖) * (2 * r - A - ‖x.1‖) / 2) *
                  ((A / ‖x.1‖) ^ p / ValidSet.sphereExtMass n A) *
                  (ψ (A • (‖x.1‖⁻¹ • x.1)) + sphereLaplaceEta n A ψ (α i * r * ‖x.1‖) (‖x.1‖⁻¹ • x.1)) ≤
                  (A / (A - δ)) ^ p / ValidSet.sphereExtMass n A *
                    (H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2)) := by
                calc _ ≤ 1 * ((A / (A - δ)) ^ p / ValidSet.sphereExtMass n A) *
                        (H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2)) := by gcongr
                  _ = _ := by ring
              linarith
        set B_x : ℝ := (A / (A - δ)) ^ p / ValidSet.sphereExtMass n A *
            (H_fun x + sphereLaplaceEps n A ψ (α i * A ^ 2 / 2)) + errInner (α i) + errMid (α i)
        have hrad_B : IntegrableOn (fun r : ℝ =>
            ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) * B_x) (Ioi A) :=
          ((hrad_int.const_mul (ValidSet.sphereArea n)).mul_const B_x).congr
            (Filter.Eventually.of_forall fun r => by ring)
        have hrad_S : IntegrableOn (fun r : ℝ =>
            ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
              sphereAngAvg hn2 hA (α i) r x.1 ψ) (Ioi A) := by
          refine hrad_B.mono' ?_ ?_
          · have hS_m : Measurable (fun r : ℝ => sphereAngAvg hn2 hA (α i) r x.1 ψ) := by
              unfold sphereAngAvg
              refine (measurable_const.mul (((K.measurable_DAlpha (α i)).comp
                (measurable_id.smul_const _)).inv)).mul ?_
              refine (StronglyMeasurable.integral_prod_right' (f := fun q : ℝ × Metric.sphere (0 : E n) 1 =>
                ψ (A • q.2.1) * Real.exp (-α i * K.deltaSq (q.1 • q.2.1) x.1 / 2)) ?_).measurable
              have hψ_m : Measurable (fun u : Metric.sphere (0 : E n) 1 => ψ (A • u.1)) := by
                refine (hψ_cont.comp_continuous (Continuous.const_smul continuous_subtype_val A) fun u => ?_).measurable
                have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
                simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hu]
              unfold ValidSet.deltaSq
              have hsm : Measurable (fun q : ℝ × Metric.sphere (0 : E n) 1 => q.1 • q.2.1) :=
                measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)
              have hsub1 : Measurable (fun q : ℝ × Metric.sphere (0 : E n) 1 => q.1 • q.2.1 - x.1) :=
            hsm.sub measurable_const
              have hsub2 := hsm.sub (K.measurable_proj.comp hsm)
              exact ((hψ_m.comp measurable_snd).mul (Real.continuous_exp.measurable.comp
                ((measurable_const.mul ((hsub1.norm.pow_const 2).sub (hsub2.norm.pow_const 2))).div_const 2))).stronglyMeasurable
            exact ((by fun_prop : Measurable fun r : ℝ =>
              ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)).mul hS_m).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            have hrpos : 0 < r := lt_trans hA hr
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sphereAngAvg_nonneg hn2 hA hαpos x.1 hψ_nn))]
            exact mul_le_mul_of_nonneg_left (hS_bound r hr) (by positivity)
        calc ∫ r in Ioi A, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
                sphereAngAvg hn2 hA (α i) r x.1 ψ
            ≤ ∫ r in Ioi A, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) * B_x :=
              setIntegral_mono_on hrad_S hrad_B measurableSet_Ioi fun r hr =>
                mul_le_mul_of_nonneg_left (hS_bound r hr) (by have : 0 < r := lt_trans hA hr; positivity)
          _ = ValidSet.sphereExtMass n A * B_x := by
              rw [integral_mul_const, hW_polar, ← integral_const_mul]
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
          _ = (A / (A - δ)) ^ p * H_fun x + errFun (α i) := by
              dsimp only [B_x, errFun]
              field_simp [hW_pos.ne']
              ring
      have hint_H : Integrable H_fun (μs i : Measure K.toSet) :=
        hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ x : K.toSet,
            (∫ r in Ioi A, ValidSet.sphereArea n * r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2) *
              sphereAngAvg hn2 hA (α i) r x.1 ψ) ∂(μs i : Measure K.toSet)
          ≤ ∫ x : K.toSet, ((A / (A - δ)) ^ p * H_fun x + errFun (α i)) ∂(μs i : Measure K.toSet) := by
            refine integral_mono_of_nonneg ?_ ((hint_H.const_mul _).add (integrable_const _))
              (Filter.Eventually.of_forall hpt_x)
            exact Filter.Eventually.of_forall fun x => setIntegral_nonneg measurableSet_Ioi fun r hr =>
              mul_nonneg (by have : 0 < r := lt_trans hA hr; positivity)
                (sphereAngAvg_nonneg hn2 hA hαpos x.1 hψ_nn)
        _ = (A / (A - δ)) ^ p * (∫ x : K.toSet, H_fun x ∂(μs i : Measure K.toSet)) + errFun (α i) := by
            rw [integral_add (hint_H.const_mul _) (integrable_const _), integral_const_mul,
                integral_const, smul_eq_mul]
            simp
    -- Take `limsup` along `l`!
    have hrhs_lim : Tendsto (fun i =>
        (A / (A - δ)) ^ p * (∫ x : K.toSet, H_fun x ∂(μs i : Measure K.toSet)) + errFun (α i)) l
        (nhds ((A / (A - δ)) ^ p * (∫ x : K.toSet, H_fun x ∂(μ : Measure K.toSet)))) := by
      simpa using (hH_lim.const_mul ((A / (A - δ)) ^ p)).add herr_lim
    have hbd_below : IsCoboundedUnder (· ≤ ·) l
        (fun i => ∫ y in {y : E n | A < ‖y‖}, ψ (K.proj y) * K.envG y * K.uAlpha (α i) y (μs i)) :=
      isCoboundedUnder_le_of_eventually_le l (x := 0) (by
        filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
        exact setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ =>
          mul_nonneg (mul_nonneg (hψ_nn _) (K.envG_pos y).le) (K.uAlpha_pos hi y (μs i)).le)
    exact (limsup_le_limsup hev_le hbd_below hrhs_lim.isBoundedUnder_le).trans_eq hrhs_lim.limsup_eq
  -- Send `δ_k = (A / 8) / (k + 1) ↓ 0` and apply dominated convergence!
  let δseq : ℕ → ℝ := fun k => (A / 8) / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k => by dsimp [δseq]; positivity
  have hδ_lt : ∀ k : ℕ, δseq k < A / 4 := fun k => by
    dsimp [δseq]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (A / 8) / ((k : ℝ) + 1) ≤ A / 8 := div_le_self (by positivity) h1
    linarith
  have hδ_lim : Tendsto δseq atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfac_lim : Tendsto (fun k : ℕ => (A / (A - δseq k)) ^ p) atTop (nhds 1) := by
    have hsub : Tendsto (fun k : ℕ => A - δseq k) atTop (nhds A) := by
      simpa using tendsto_const_nhds.sub hδ_lim
    have hdiv : Tendsto (fun k : ℕ => A / (A - δseq k)) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := A)).div hsub hA.ne'
      rw [div_self hA.ne'] at h
      exact h
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const (1 : ℝ) p (Or.inl one_ne_zero)).tendsto.comp hdiv
  have hint_lim : Tendsto (fun k : ℕ =>
      ∫ x : K.toSet,
        (if A - 2 * δseq k < ‖x.1‖ then
          max 0 (min 1 ((‖x.1‖ - (A - 2 * δseq k)) / δseq k)) * ψ (A • (‖x.1‖⁻¹ • x.1))
        else 0) ∂(μ : Measure K.toSet)) atTop
      (nhds (∫ x : K.toSet, (Metric.sphere (0 : E n) A).indicator ψ x.1 ∂(μ : Measure K.toSet))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Mψ) ?_ (integrable_const Mψ) ?_ ?_
    · intro k
      have hA2δ : 0 < A - 2 * δseq k := by linarith [hδ_lt k]
      have hmeas_open : MeasurableSet {x : K.toSet | A - 2 * δseq k < ‖x.1‖} :=
        (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).measurableSet
      have hcont_on : ContinuousOn (fun x : K.toSet =>
          max 0 (min 1 ((‖x.1‖ - (A - 2 * δseq k)) / δseq k)) * ψ (A • (‖x.1‖⁻¹ • x.1)))
          {x : K.toSet | A - 2 * δseq k < ‖x.1‖} := by
        refine ContinuousOn.mul ?_ ?_
        · exact (by fun_prop : Continuous fun x : K.toSet =>
            max 0 (min 1 ((‖x.1‖ - (A - 2 * δseq k)) / δseq k))).continuousOn
        · refine hψ_cont.comp ?_ fun z hz => ?_
          · exact ContinuousOn.const_smul
              ((ContinuousOn.inv₀ (continuous_norm.comp continuous_subtype_val).continuousOn
                (fun z hz => (lt_trans hA2δ hz).ne')).smul continuous_subtype_val.continuousOn) A
          · have hzpos : 0 < ‖z.1‖ := lt_trans hA2δ hz
            have hv : ‖‖z.1‖⁻¹ • z.1‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv]
      have haesm : AEStronglyMeasurable
          ({x : K.toSet | A - 2 * δseq k < ‖x.1‖}.indicator fun x : K.toSet =>
            max 0 (min 1 ((‖x.1‖ - (A - 2 * δseq k)) / δseq k)) * ψ (A • (‖x.1‖⁻¹ • x.1)))
          (μ : Measure K.toSet) :=
        (aestronglyMeasurable_indicator_iff hmeas_open).mpr (hcont_on.aestronglyMeasurable hmeas_open)
      exact haesm.congr (Filter.Eventually.of_forall fun x => by simp [Set.indicator])
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      split_ifs with hx
      · have hA2δ : 0 < A - 2 * δseq k := by linarith [hδ_lt k]
        have hxpos : 0 < ‖x.1‖ := lt_trans hA2δ hx
        have hv : ‖‖x.1‖⁻¹ • x.1‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
        have hmem : A • (‖x.1‖⁻¹ • x.1) ∈ Metric.sphere (0 : E n) A := by
          simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv]
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (hψ_nn _))]
        calc max 0 (min 1 ((‖x.1‖ - (A - 2 * δseq k)) / δseq k)) * ψ (A • (‖x.1‖⁻¹ • x.1))
            ≤ 1 * Mψ := mul_le_mul (max_le zero_le_one (min_le_left _ _)) (hψ_bd _ hmem) (hψ_nn _) zero_le_one
          _ = Mψ := one_mul _
      · rw [norm_zero]; exact hMψ_nn
    · refine Filter.Eventually.of_forall fun x => ?_
      have hxA : ‖x.1‖ ≤ A := by
        simpa [K, ValidSet.toSet, Metric.mem_closedBall, dist_zero_right] using x.2
      by_cases hxeq : ‖x.1‖ = A
      · have hmem : x.1 ∈ Metric.sphere (0 : E n) A := by
          simp [Metric.mem_sphere, dist_zero_right, hxeq]
        rw [indicator_of_mem hmem]
        refine tendsto_const_nhds.congr fun k => ?_
        have hgt : A - 2 * δseq k < ‖x.1‖ := by linarith [hδ_pos k]
        have hge1 : 1 ≤ (‖x.1‖ - (A - 2 * δseq k)) / δseq k := by
          rw [le_div_iff₀ (hδ_pos k)]; linarith [hδ_pos k]
        have hsm : A • (‖x.1‖⁻¹ • x.1) = x.1 := by
          rw [hxeq, smul_inv_smul₀ hA.ne']
        rw [if_pos hgt, min_eq_left hge1, max_eq_right zero_le_one, one_mul, hsm]
      · have hxlt : ‖x.1‖ < A := lt_of_le_of_ne hxA hxeq
        have hnotmem : x.1 ∉ Metric.sphere (0 : E n) A := by
          simp [Metric.mem_sphere, dist_zero_right, hxeq]
        rw [indicator_of_notMem hnotmem]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hδ_lim.eventually (Iio_mem_nhds (show 0 < (A - ‖x.1‖) / 2 by linarith))] with k hk
        have hnot : ¬ A - 2 * δseq k < ‖x.1‖ := by linarith
        exact (if_neg hnot).symm
  have hprod_lim : Tendsto (fun k : ℕ =>
      (A / (A - δseq k)) ^ p *
        ∫ x : K.toSet,
          (if A - 2 * δseq k < ‖x.1‖ then
            max 0 (min 1 ((‖x.1‖ - (A - 2 * δseq k)) / δseq k)) * ψ (A • (‖x.1‖⁻¹ • x.1))
          else 0) ∂(μ : Measure K.toSet)) atTop
      (nhds (∫ x : K.toSet, (Metric.sphere (0 : E n) A).indicator ψ x.1 ∂(μ : Measure K.toSet))) := by
    simpa using hfac_lim.mul hint_lim
  exact ge_of_tendsto hprod_lim (Filter.Eventually.of_forall fun k => hstep_δ (δseq k) (hδ_pos k) (hδ_lt k))

/-! ### 6. Lemma 3, Part (3): Spherical Lower Bound for `μ_*` -/

/-- Exact evaluation of `K.tau` restricted to `∂B_A` for `K = ValidSet.ball A hA hn2`:
`∫⁻ x : B_A, (sphere 0 A).indicator φ x ∂τ = ofReal (W / ω) * ∫⁻ u : S^{n-1}, φ (A • u) d(volume.toSphere)`. -/
lemma lintegral_tau_indicator_sphere {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    (φ : E n → ENNReal) (hφ : Measurable φ) :
    ∫⁻ x : (ValidSet.ball A hA hn2).toSet,
        (Metric.sphere (0 : E n) A).indicator φ x.1 ∂(ValidSet.ball A hA hn2).tau =
      ENNReal.ofReal (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) *
        ∫⁻ u : Metric.sphere (0 : E n) 1, φ (A • u.1) ∂(volume : Measure (E n)).toSphere := by
  set K := ValidSet.ball A hA hn2
  haveI : Nontrivial (E n) := by
    have : 0 < Module.finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
  have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
  unfold ValidSet.tau
  rw [lintegral_map (show Measurable (fun x : K.toSet => (Metric.sphere (0 : E n) A).indicator φ x.1) from
    (hφ.indicator Metric.isClosed_sphere.measurableSet).comp measurable_subtype_coe) K.measurable_projSub]
  unfold ValidSet.envLeb
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun y => ENNReal.ofReal (K.envG y)) from ENNReal.measurable_ofReal.comp K.measurable_envG)
    (show Measurable (fun y => (Metric.sphere (0 : E n) A).indicator φ (K.projSub y).1) from
      (hφ.indicator Metric.isClosed_sphere.measurableSet).comp K.measurable_proj)]
  -- The integrand vanishes on `{‖y‖ < A}`, and `{‖y‖ = A}` has Lebesgue measure 0
  have hae_eq : (fun y : E n =>
      ENNReal.ofReal (K.envG y) * (Metric.sphere (0 : E n) A).indicator φ (K.proj y)) =ᵐ[volume]
      {y : E n | A < ‖y‖}.indicator (fun y =>
        ENNReal.ofReal (Real.exp (-(‖y‖ - A) ^ 2 / 2)) * φ ((A / ‖y‖) • y)) := by
    have hnull : (volume : Measure (E n)) (Metric.sphere (0 : E n) A) = 0 :=
      Measure.addHaar_sphere volume (0 : E n) A
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    have hne : ‖y‖ ≠ A := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    by_cases hlt : A < ‖y‖
    · rw [indicator_of_mem (show y ∈ {y : E n | A < ‖y‖} from hlt)]
      have hypos : 0 < ‖y‖ := lt_trans hA hlt
      have hproj : K.proj y = (A / ‖y‖) • y := by
        rw [ValidSet.proj_ball hA hn2, if_neg (not_le.mpr hlt)]
      have hmem_s : K.proj y ∈ Metric.sphere (0 : E n) A := by
        rw [Metric.mem_sphere, dist_zero_right, hproj, norm_smul,
            Real.norm_of_nonneg (div_nonneg hA.le hypos.le), div_mul_cancel₀ _ hypos.ne']
      have hg : K.envG y = Real.exp (-(‖y‖ - A) ^ 2 / 2) := by
        unfold ValidSet.envG
        rw [hproj, show y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y by rw [sub_smul, one_smul],
            norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hypos]; exact hlt.le)]
        congr 2; field_simp
      rw [indicator_of_mem hmem_s, hproj, hg]
    · have hylt : ‖y‖ < A := lt_of_le_of_ne (not_lt.mp hlt) hne
      rw [indicator_of_notMem (show y ∉ {y : E n | A < ‖y‖} from hlt)]
      have hproj : K.proj y = y := by rw [ValidSet.proj_ball hA hn2, if_pos hylt.le]
      have hnot_s : K.proj y ∉ Metric.sphere (0 : E n) A := by
        rw [hproj, Metric.mem_sphere, dist_zero_right]; exact hne
      rw [indicator_of_notMem hnot_s, mul_zero]
  simp only [Pi.mul_apply, ValidSet.projSub]
  rw [lintegral_congr_ae hae_eq,
      lintegral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
  -- Evaluate the set lintegral on `{y | A < ‖y‖}` in polar coordinates!
  have hmp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
  have hemb_sub : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (E n)) → E n) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have hsub_compl : {y : E n | A < ‖y‖} ⊆ ({0}ᶜ : Set (E n)) := by
    intro y hy h0; rw [mem_ofPred_eq, h0, norm_zero] at hy; linarith
  have hpre_meas : MeasurableSet (homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨A, mem_Ioi.mpr hA⟩)) :=
    (MeasurableSet.univ.prod measurableSet_Ioi).preimage (homeomorphUnitSphereProd (E n)).continuous.measurable
  rw [norm_gt_eq_preimage hA,
      ← Measure.restrict_restrict_of_subset (t := ({0}ᶜ : Set (E n)))
        (by rw [← norm_gt_eq_preimage hA]; exact hsub_compl),
      ← map_comap_subtype_coe (measurableSet_singleton _).compl,
      ← lintegral_indicator (hemb_sub.measurableSet_image.mpr hpre_meas),
      hemb_sub.lintegral_map]
  have hind_comp : ∀ y : ({0}ᶜ : Set (E n)),
      ((Subtype.val : ({0}ᶜ : Set (E n)) → E n) ''
        (homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨A, mem_Ioi.mpr hA⟩))).indicator
        (fun z => ENNReal.ofReal (Real.exp (-(‖z‖ - A) ^ 2 / 2)) * φ ((A / ‖z‖) • z)) y.1 =
      (homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨A, mem_Ioi.mpr hA⟩)).indicator
        (fun y => ENNReal.ofReal (Real.exp (-(‖y.1‖ - A) ^ 2 / 2)) * φ ((A / ‖y.1‖) • y.1)) y := by
    intro y
    by_cases hy : y ∈ homeomorphUnitSphereProd (E n) ⁻¹' (Set.univ ×ˢ Ioi ⟨A, mem_Ioi.mpr hA⟩)
    · rw [indicator_of_mem (show y.1 ∈ (Subtype.val : ({0}ᶜ : Set (E n)) → E n) '' _ from ⟨y, hy, rfl⟩),
          indicator_of_mem hy]
    · rw [indicator_of_notMem (by rintro ⟨z, hz, heq⟩; exact hy (Subtype.ext heq ▸ hz)),
          indicator_of_notMem hy]
  rw [lintegral_congr hind_comp, lintegral_indicator hpre_meas]
  have hcomp_eq : ∀ y : ({0}ᶜ : Set (E n)),
      ENNReal.ofReal (Real.exp (-(‖y.1‖ - A) ^ 2 / 2)) * φ ((A / ‖y.1‖) • y.1) =
      ENNReal.ofReal (Real.exp (-((homeomorphUnitSphereProd (E n) y).2.1 - A) ^ 2 / 2)) *
        φ (A • (homeomorphUnitSphereProd (E n) y).1.1) := by
    intro y
    simp [homeomorphUnitSphereProd, homeomorphSphereProd, smul_smul, div_eq_mul_inv]
  rw [setLIntegral_congr_fun ((MeasurableSet.univ.prod measurableSet_Ioi).preimage
        (homeomorphUnitSphereProd (E n)).continuous.measurable) (fun y _ => hcomp_eq y)]
  have h2 := hmp.setLIntegral_comp_preimage_emb (homeomorphUnitSphereProd (E n)).measurableEmbedding
    (fun p : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) =>
      ENNReal.ofReal (Real.exp (-(p.2.1 - A) ^ 2 / 2)) * φ (A • p.1.1))
    (Set.univ ×ˢ Ioi ⟨A, mem_Ioi.mpr hA⟩)
  rw [h2, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas_prod : Measurable (fun p : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) =>
      ENNReal.ofReal (Real.exp (-(p.2.1 - A) ^ 2 / 2)) * φ (A • p.1.1)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (hφ.comp (Continuous.const_smul (continuous_subtype_val.comp continuous_fst) A).measurable)
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  -- Evaluate the inner radial lintegral `∫⁻ r in Ioi ⟨A, hA⟩, ofReal (exp(-(r-A)^2/2)) ∂volumeIoiPow (n-1)`
  have hrad_eval : (∫⁻ r in Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ)),
      ENNReal.ofReal (Real.exp (-(r.1 - A) ^ 2 / 2))
      ∂Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)) =
      ENNReal.ofReal (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) := by
    rw [finrank_euclideanSpace_fin]
    unfold Measure.volumeIoiPow
    rw [restrict_withDensity measurableSet_Ioi,
        lintegral_withDensity_eq_lintegral_mul _
          (show Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (n - 1))) from by fun_prop)
          (show Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.1 - A) ^ 2 / 2))) from by fun_prop)]
    have hemb_Ioi : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have himg : (Subtype.val : Ioi (0 : ℝ) → ℝ) '' Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ)) = Ioi A := by
      ext r; constructor
      · rintro ⟨⟨r, _⟩, hr, rfl⟩; exact hr
      · intro hr; exact ⟨⟨r, lt_trans hA hr⟩, hr, rfl⟩
    have hcongr_r : (∫⁻ r in Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ)),
        ENNReal.ofReal (r.1 ^ (n - 1)) * ENNReal.ofReal (Real.exp (-(r.1 - A) ^ 2 / 2))
        ∂(Measure.comap Subtype.val volume)) =
        ∫⁻ r in Ioi A, ENNReal.ofReal (r ^ (n - 1) * Real.exp (-(r - A) ^ 2 / 2)) := by
      symm
      rw [← himg, ← Measure.restrict_restrict_of_subset (t := Ioi (0 : ℝ)) (by rw [himg]; exact Ioi_subset_Ioi hA.le),
          ← map_comap_subtype_coe measurableSet_Ioi,
          ← lintegral_indicator (hemb_Ioi.measurableSet_image.mpr measurableSet_Ioi),
          hemb_Ioi.lintegral_map]
      have hind_r : ∀ r : Ioi (0 : ℝ),
          ((Subtype.val : Ioi (0 : ℝ) → ℝ) '' Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ))).indicator
            (fun x => ENNReal.ofReal (x ^ (n - 1) * Real.exp (-(x - A) ^ 2 / 2))) r.1 =
          (Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ))).indicator
            (fun r => ENNReal.ofReal (r.1 ^ (n - 1)) * ENNReal.ofReal (Real.exp (-(r.1 - A) ^ 2 / 2))) r := by
        intro r
        by_cases hr : r ∈ Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ))
        · rw [indicator_of_mem (show r.1 ∈ (Subtype.val : Ioi (0 : ℝ) → ℝ) '' _ from ⟨r, hr, rfl⟩),
              indicator_of_mem hr, ENNReal.ofReal_mul (pow_nonneg r.2.out.le _)]
        · rw [indicator_of_notMem (by rintro ⟨z, hz, heq⟩; exact hr (Subtype.ext heq ▸ hz)),
              indicator_of_notMem hr]
      rw [lintegral_congr hind_r, lintegral_indicator measurableSet_Ioi]
    simp only [Pi.mul_apply]
    rw [hcongr_r, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_radial_envG hn2 hA le_rfl)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
            mul_nonneg (pow_nonneg (lt_trans hA hr).le _) (Real.exp_pos _).le)]
    congr 1
    rw [sphereExtMass_eq_polar hn2 hA, mul_div_cancel_left₀ _ hω_pos.ne']
  have hinner : ∀ u : Metric.sphere (0 : E n) 1,
      (∫⁻ r in Ioi (⟨A, mem_Ioi.mpr hA⟩ : Ioi (0 : ℝ)),
        ENNReal.ofReal (Real.exp (-(r.1 - A) ^ 2 / 2)) * φ (A • u.1)
        ∂Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)) =
      ENNReal.ofReal (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) * φ (A • u.1) := by
    intro u
    rw [lintegral_mul_const (φ (A • u.1))
      (show Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.1 - A) ^ 2 / 2))) from by fun_prop),
      hrad_eval]
  refine (lintegral_congr hinner).trans ?_
  exact lintegral_const_mul _ (hφ.comp (Continuous.const_smul continuous_subtype_val A).measurable)

set_option maxHeartbeats 400000 in
/-- Lower bound on `u_α(y; μ_*)` for `y ∈ E_{∂B_A}` in terms of `1 - ε_1(α A^2)`. -/
lemma uAlpha_muStar_sphere_ge {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    (P : ENNReal) (hP : 0 < P) {α : ℝ} (hα : 0 < α)
    {y : E n} (hy : y ∈ (ValidSet.ball A hA hn2).fiber true) :
    (1 - sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2)) /
      (ValidSet.ball A hA hn2).qFun (by omega) P hP (A • eLast (by omega)) ≤
    (ValidSet.ball A hA hn2).uAlpha α y ((ValidSet.ball A hA hn2).muStar (by omega) P hP) := by
  let K := ValidSet.ball A hA hn2
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  set qA : ℝ := K.qFun (by omega) P hP (A • eLast (by omega))
  have hqA_pos : 0 < qA := by
    have hprops := K.optParams_props (by omega) P hP
    have hne : A • eLast (by omega : 1 ≤ n) ≠ 0 := smul_ne_zero hA.ne' (by
      intro h0; have := norm_eLast (by omega : 1 ≤ n); rw [h0, norm_zero] at this; norm_num at this)
    exact hprops.2.2.2.2.1 _ hne
  have hq_const : ∀ u : Metric.sphere (0 : E n) 1, K.qFun (by omega) P hP (A • u.1) = qA := by
    intro u
    have hu : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
    unfold qA ValidSet.qFun
    rw [norm_smul, norm_smul, hu, norm_eLast (by omega : 1 ≤ n)]
  have hyA : A ≤ ‖y‖ := by rwa [ValidSet.fiber_ball_sphere hA hn2, mem_ofPred_eq] at hy
  have hypos : 0 < ‖y‖ := lt_of_lt_of_le hA hyA
  set r := ‖y‖
  set u : Metric.sphere (0 : E n) 1 :=
    ⟨r⁻¹ • y, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le)]
      exact inv_mul_cancel₀ hypos.ne'⟩
  have hy_eq : y = r • u.1 := (smul_inv_smul₀ hypos.ne' y).symm
  have hu_norm : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
  have hω_pos : 0 < ValidSet.sphereArea n := ValidSet.sphereArea_pos (by omega)
  have hW_pos : 0 < ValidSet.sphereExtMass n A := ValidSet.sphereExtMass_pos hn2 hA
  -- Step 1: Keep only the `∂B_A` part of `μ_* ≥ (τ / q)|_{∂B_A}` in `u_α(y; μ_*)`
  have hint_mu : Integrable (fun x : K.toSet => Real.exp (-α * K.deltaSq y x.1 / 2))
      (K.muStar (by omega) P hP : Measure K.toSet) :=
    (by unfold ValidSet.deltaSq; fun_prop : Continuous fun x : K.toSet =>
      Real.exp (-α * K.deltaSq y x.1 / 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hle_enn : ENNReal.ofReal (K.DAlpha α y)⁻¹ *
      ∫⁻ x : K.toSet, (Metric.sphere (0 : E n) A).indicator
        (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun (by omega) P hP z)⁻¹))
        x.1 ∂K.tau ≤
      ENNReal.ofReal (K.uAlpha α y (K.muStar (by omega) P hP)) := by
    rw [K.uAlpha_eq_integral_deltaSq, ENNReal.ofReal_mul (inv_nonneg.mpr (K.DAlpha_pos hα y).le),
        ofReal_integral_eq_lintegral_ofReal hint_mu (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left ?_ (show (0 : ENNReal) ≤ _ from zero_le)
    unfold ValidSet.muStar
    simp only [ProbabilityMeasure.coe_mk]
    rw [lintegral_add_measure]
    refine le_add_right ?_
    rw [lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun x : K.toSet => ENNReal.ofReal ((K.qFun (by omega) P hP x.1)⁻¹)) from
        ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_const.mul
          ((measurable_norm.comp measurable_subtype_coe).pow_const 2))).inv))
      (show Measurable (fun x : K.toSet => ENNReal.ofReal (Real.exp (-α * K.deltaSq y x.1 / 2))) from
        ENNReal.measurable_ofReal.comp (by unfold ValidSet.deltaSq; fun_prop))]
    refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    by_cases hx : x.1 ∈ Metric.sphere (0 : E n) A
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (by
        have hprops := K.optParams_props (by omega) P hP
        exact inv_nonneg.mpr (add_nonneg hprops.1 (mul_nonneg hprops.2.1 (sq_nonneg _)))),
        mul_comm]
    · rw [indicator_of_notMem hx]; exact bot_le
  -- Step 2: Evaluate the LHS via `lintegral_tau_indicator_sphere` and `integral_toSphere_laplace_eq`
  rw [lintegral_tau_indicator_sphere hn2 hA
    (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun (by omega) P hP z)⁻¹))
    (show Measurable (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun (by omega) P hP z)⁻¹)) from
      ENNReal.measurable_ofReal.comp (by unfold ValidSet.deltaSq ValidSet.qFun; fun_prop))] at hle_enn
  have hD_eq : K.DAlpha α y =
      (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) * (2 * Real.pi / (α * r * A)) ^ p := by
    rw [hy_eq]; exact DAlpha_ball_polar hn2 hA hα hyA hu_norm
  have hcancel : (K.DAlpha α y)⁻¹ * (ValidSet.sphereExtMass n A / ValidSet.sphereArea n) =
      (α * r * A / (2 * Real.pi)) ^ p := by
    rw [hD_eq, mul_inv, mul_right_comm, inv_mul_cancel₀ (div_pos hW_pos hω_pos).ne', one_mul,
        ← Real.inv_rpow (by positivity), inv_div]
  have hsph_eval : ∫⁻ v : Metric.sphere (0 : E n) 1,
      ENNReal.ofReal (Real.exp (-α * K.deltaSq y (A • v.1) / 2) * (K.qFun (by omega) P hP (A • v.1))⁻¹)
      ∂(volume : Measure (E n)).toSphere =
      ENNReal.ofReal ((2 * Real.pi / (α * r * A)) ^ p *
        (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1) * qA⁻¹) := by
    have hcongr_v : ∀ v : Metric.sphere (0 : E n) 1,
        Real.exp (-α * K.deltaSq y (A • v.1) / 2) * (K.qFun (by omega) P hP (A • v.1))⁻¹ =
        Real.exp (-(α * r * A) * (1 - inner ℝ v.1 u.1)) * (1 : ℝ) * qA⁻¹ := by
      intro v
      have hv : ‖v.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using v.2
      rw [hq_const v, hy_eq, deltaSq_ball_polar hn2 hA hyA hu_norm (A • v.1),
          norm_smul, Real.norm_of_nonneg hA.le, hv, mul_one, sub_self, zero_mul, zero_add,
          inner_smul_right, real_inner_comm]
      congr 1; ring_nf
    have hint_v : Integrable (fun v : Metric.sphere (0 : E n) 1 =>
        Real.exp (-(α * r * A) * (1 - inner ℝ v.1 u.1)) * (1 : ℝ) * qA⁻¹)
        (volume : Measure (E n)).toSphere := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      have h1 : Continuous (fun v : Metric.sphere (0 : E n) 1 => inner ℝ v.1 u.1) :=
        continuous_subtype_val.inner continuous_const
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub h1))).mul
        continuous_const).mul continuous_const
    simp_rw [hcongr_v]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_v (Filter.Eventually.of_forall fun _ => by positivity),
        integral_mul_const, integral_toSphere_laplace_eq (fun _ => 1) (by positivity : 0 < α * r * A) u.1]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (K.DAlpha_pos hα y).le), hcancel, hsph_eval,
      ← ENNReal.ofReal_mul (by positivity)] at hle_enn
  have hprod_simp : (α * r * A / (2 * Real.pi)) ^ p *
      ((2 * Real.pi / (α * r * A)) ^ p * (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1) * qA⁻¹) =
      (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1) / qA := by
    rw [← mul_assoc, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (α * r * A / (2 * Real.pi)) * (2 * Real.pi / (α * r * A)) = 1 := by
      field_simp [hα.ne', hypos.ne', hA.ne', Real.pi_ne_zero]
    rw [h1, Real.one_rpow, one_mul, div_eq_mul_inv]
  rw [hprod_simp] at hle_enn
  have hle_real : (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1) / qA ≤
      K.uAlpha α y (K.muStar (by omega) P hP) := by
    by_cases hnn : 0 ≤ (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1) / qA
    · exact (ENNReal.ofReal_le_ofReal_iff (K.uAlpha_pos hα y _).le).mp hle_enn
    · exact le_trans (le_of_not_ge hnn) (K.uAlpha_pos hα y _).le
  have heta_ge : -sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2) ≤
      sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1 := by
    have h1 := abs_sphereLaplaceEta_le_eps (by omega : 1 ≤ n) hA (ψ := fun _ => 1)
      continuousOn_const (ℓ₀ := α * A ^ 2) (ℓ := α * r * A)
      (by positivity) (by nlinarith [mul_pos hα hA]) u
    exact (abs_le.mp h1).1
  calc (1 - sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2)) / qA
      ≤ (1 + sphereLaplaceEta n A (fun _ => 1) (α * r * A) u.1) / qA := by
        exact div_le_div_of_nonneg_right (by linarith) hqA_pos.le
    _ ≤ K.uAlpha α y (K.muStar (by omega) P hP) := hle_real

/-- **Lemma 3 (Part 3a, uniform lower floor for `μ_*` on `E_{∂B_A}`):**
There exist `b_{0,sph} > 0` and `α₀ > 0` such that `u_α(y; μ_*) ≥ b_{0,sph}` for all
`α ≥ α₀` and all `y ∈ E_{∂B_A}`. -/
theorem sphere_lower_floor_muStar {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    (P : ENNReal) (hP : 0 < P) :
    ∃ b₀ > 0, ∃ α₀ > 0, ∀ α ≥ α₀, ∀ y ∈ (ValidSet.ball A hA hn2).fiber true,
      b₀ ≤ (ValidSet.ball A hA hn2).uAlpha α y ((ValidSet.ball A hA hn2).muStar (by omega) P hP) := by
  set K := ValidSet.ball A hA hn2
  set qA : ℝ := K.qFun (by omega) P hP (A • eLast (by omega))
  have hqA_pos : 0 < qA := by
    have hprops := K.optParams_props (by omega) P hP
    have hne : A • eLast (by omega : 1 ≤ n) ≠ 0 := smul_ne_zero hA.ne' (by
      intro h0; have := norm_eLast (by omega : 1 ≤ n); rw [h0, norm_zero] at this; norm_num at this)
    exact hprops.2.2.2.2.1 _ hne
  have hlim1 := tendsto_sphereLaplaceEps_zero (by omega : 1 ≤ n) hA
    (continuousOn_const : ContinuousOn (fun _ : E n => (1 : ℝ)) (Metric.sphere 0 A))
  rcases Metric.tendsto_atTop.mp hlim1 (1 / 2) (by norm_num) with ⟨L₁, hL₁⟩
  set α₀ : ℝ := max 1 (max L₁ 1 / A ^ 2)
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(2 * qA)⁻¹, by positivity, α₀, hα₀_pos, fun α hα y hy => ?_⟩
  have hαpos : 0 < α := lt_of_lt_of_le hα₀_pos hα
  have hℓ_ge : L₁ ≤ α * A ^ 2 := by
    have h1 : max L₁ 1 / A ^ 2 ≤ α := le_trans (le_max_right _ _) hα
    rw [div_le_iff₀ (sq_pos_of_pos hA)] at h1
    exact le_trans (le_max_left _ _) h1
  have heps_le : sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2) ≤ 1 / 2 := by
    have h1 := hL₁ (α * A ^ 2) hℓ_ge
    have hnn := sphereLaplaceEps_nonneg (by omega : 1 ≤ n) hA (ψ := fun _ => 1)
      continuousOn_const (by positivity : 0 < α * A ^ 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    exact h1.le
  calc (2 * qA)⁻¹ = (1 - 1 / 2) / qA := by field_simp [hqA_pos.ne']; ring
    _ ≤ (1 - sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2)) / qA := by
        exact div_le_div_of_nonneg_right (by linarith) hqA_pos.le
    _ ≤ K.uAlpha α y (K.muStar (by omega) P hP) := uAlpha_muStar_sphere_ge hn2 hA P hP hαpos hy

/-- **Lemma 3 (Part 3b, pointwise `liminf` lower bound for `μ_*` on `E_{∂B_A}`):**
For every `y ∈ E_{∂B_A}` and `ε > 0`, eventually `1 / q(π y) - ε ≤ u_α(y; μ_*)` as `α → ∞`. -/
theorem sphere_lower_liminf_muStar {n : ℕ} (hn2 : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    (P : ENNReal) (hP : 0 < P) {y : E n} (hy : y ∈ (ValidSet.ball A hA hn2).fiber true) :
    ∀ ε > 0, ∀ᶠ α : ℝ in atTop,
      ((ValidSet.ball A hA hn2).qFun (by omega) P hP ((ValidSet.ball A hA hn2).proj y))⁻¹ - ε ≤
        (ValidSet.ball A hA hn2).uAlpha α y ((ValidSet.ball A hA hn2).muStar (by omega) P hP) := by
  set K := ValidSet.ball A hA hn2
  set qA : ℝ := K.qFun (by omega) P hP (A • eLast (by omega))
  have hq_eq : K.qFun (by omega) P hP (K.proj y) = qA := by
    have hyA : A ≤ ‖y‖ := by rwa [ValidSet.fiber_ball_sphere hA hn2, mem_ofPred_eq] at hy
    have hypos : 0 < ‖y‖ := lt_of_lt_of_le hA hyA
    have hnorm_proj : ‖K.proj y‖ = A := by
      by_cases hlt : A < ‖y‖
      · rw [ValidSet.proj_ball hA hn2, if_neg (not_le.mpr hlt), norm_smul,
            Real.norm_of_nonneg (div_nonneg hA.le hypos.le), div_mul_cancel₀ _ hypos.ne']
      · have hyeq : ‖y‖ = A := le_antisymm (not_lt.mp hlt) hyA
        rw [ValidSet.proj_ball hA hn2, if_pos hyeq.le, hyeq]
    unfold qA ValidSet.qFun
    rw [hnorm_proj, norm_smul, Real.norm_of_nonneg hA.le, norm_eLast (by omega : 1 ≤ n), mul_one]
  rw [hq_eq]
  intro ε hε
  have hlim1 : Tendsto (fun α : ℝ => (1 - sphereLaplaceEps n A (fun _ => 1) (α * A ^ 2)) / qA)
      atTop (nhds qA⁻¹) := by
    have h0 := (tendsto_sphereLaplaceEps_zero (by omega : 1 ≤ n) hA
      (continuousOn_const : ContinuousOn (fun _ : E n => (1 : ℝ)) (Metric.sphere 0 A))).comp
      (Tendsto.atTop_mul_const (sq_pos_of_pos hA) tendsto_id)
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const qA
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim1.eventually (Ioi_mem_nhds (show qA⁻¹ - ε < qA⁻¹ by linarith))] with α hα hgt
  exact le_trans hgt.le (uAlpha_muStar_sphere_ge hn2 hA P hP hα hy)

end InfoTheory.PaperProofs.SibsonLargeOrder
