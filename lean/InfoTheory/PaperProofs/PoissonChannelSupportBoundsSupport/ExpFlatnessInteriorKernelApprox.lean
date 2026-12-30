import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessPerturb

/-!
# Integrating local polynomial approximation of the weighted Gaussian kernel
-/

open scoped BigOperators
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The sum of the two reflected Gaussian moment kernels. -/
noncomputable def evenGaussianMomentKernel (x : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  (rootCoord u - x) ^ m * gaussPdf (x - rootCoord u) +
    (-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)

private theorem evenGaussianMomentKernel_bound (x : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |evenGaussianMomentKernel x m u| ≤ C := by
  obtain ⟨C, hC, hb⟩ := abs_pow_mul_gaussPdf_le m
  refine ⟨2 * C, by positivity, fun u => ?_⟩
  unfold evenGaussianMomentKernel
  have hgauss_nonneg (z : ℝ) : 0 ≤ gaussPdf z := by unfold gaussPdf; positivity
  have hexp_le (z : ℝ) : C * Real.exp (-(z ^ 2) / 4) ≤ C :=
    mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
  have hm : |(rootCoord u - x) ^ m * gaussPdf (x - rootCoord u)| ≤ C := by
    rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg (hgauss_nonneg _)]
    exact (hb _).trans (hexp_le _)
  have hp : |(-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)| ≤ C := by
    rw [abs_mul, abs_pow, abs_of_nonneg (hgauss_nonneg _),
      show -rootCoord u - x = -(x + rootCoord u) by ring, abs_neg]
    exact (hb _).trans (hexp_le _)
  exact (abs_add_le _ _).trans (by linarith only [hm, hp])

/-- A bound on the reflected kernel error integrates to the corresponding
pointwise error for the weighted Gaussian convolution. -/
theorem evenGaussian_polynomial_approx_of_kernel_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) (N : ℕ) (c : ℕ → ℝ)
    {U V : ℝ → ℝ} (hU : Measurable U) (hV : Measurable V) {M E : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hUbd : ∀ᵐ u ∂μ, 0 ≤ U u ∧ U u ≤ M)
    (hVbd : ∀ᵐ u ∂μ, 0 ≤ V u ∧ V u ≤ M)
    (herror : ∀ᵐ u ∂μ, |U u * evenGaussianMomentKernel x 0 u -
      V u * (∑ m ∈ Finset.range (N + 1), c m * evenGaussianMomentKernel x m u)| ≤ 2 * E) :
    let μU := μ.withDensity (fun u => ENNReal.ofReal (U u))
    let μV := μ.withDensity (fun u => ENNReal.ofReal (V u))
    |evenGaussConvMeasure 1 μU x - ∑ m ∈ Finset.range (N + 1),
      c m * evenHermiteConvMeasure m μV x| ≤ E * μ.real univ := by
  intro μU μV
  let K (m : ℕ) := evenGaussianMomentKernel x m
  let s := Finset.range (N + 1)
  have hk_meas (m : ℕ) : Measurable (K m) := by
    change Measurable (fun u => evenGaussianMomentKernel x m u)
    unfold evenGaussianMomentKernel gaussPdf rootCoord
    fun_prop
  have hint (m : ℕ) {w : ℝ → ℝ} (hw : Measurable w)
      (hwb : ∀ᵐ u ∂μ, 0 ≤ w u ∧ w u ≤ M) : Integrable (fun u => w u * K m u) μ := by
    obtain ⟨C, hC, hb⟩ := evenGaussianMomentKernel_bound x m
    refine Integrable.of_bound ((hw.mul (hk_meas m)).aestronglyMeasurable) (M * C)
      (hwb.mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul hu.2 (hb u) (abs_nonneg _) hM
  have hUeq : evenGaussConvMeasure 1 μU x = (1 / 2 : ℝ) * ∫ u, U u * K 0 u ∂μ := by
    rw [← evenHermiteConvMeasure_zero]
    change (1 / 2 : ℝ) * (∫ u, K 0 u ∂μU) = _
    rw [integral_withDensity_ofReal_mul hU (hUbd.mono fun _ h => h.1) (hk_meas 0)]
  have hVeq (m : ℕ) : evenHermiteConvMeasure m μV x =
      (1 / 2 : ℝ) * ∫ u, V u * K m u ∂μ := by
    change (1 / 2 : ℝ) * (∫ u, K m u ∂μV) = _
    rw [integral_withDensity_ofReal_mul hV (hVbd.mono fun _ h => h.1) (hk_meas m)]
  let Δ (u : ℝ) := U u * K 0 u - V u * ∑ m ∈ s, c m * K m u
  have hVsum : Integrable (fun u => V u * ∑ m ∈ s, c m * K m u) μ := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun m _ => (hint m hV hVbd).const_mul (c m) |>.congr
      (Eventually.of_forall fun _ => by ring)
  have hΔ : |∫ u, Δ u ∂μ| ≤ (2 * E) * μ.real univ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (f := Δ)
      (herror.mono fun u hu => by simpa only [Real.norm_eq_abs, Δ, K, s] using hu)
  rw [hUeq]
  simp_rw [hVeq]
  change |(1 / 2 : ℝ) * (∫ u, U u * K 0 u ∂μ) -
    ∑ m ∈ s, c m * ((1 / 2 : ℝ) * ∫ u, V u * K m u ∂μ)| ≤ _
  have hsum :
      (∑ m ∈ s, c m * ((1 / 2 : ℝ) * ∫ u, V u * K m u ∂μ)) =
        (1 / 2 : ℝ) * ∫ u, V u * ∑ m ∈ s, c m * K m u ∂μ := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun m _ => (hint m hV hVbd).const_mul (c m) |>.congr
      (Eventually.of_forall fun _ => by ring)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have heq : (∫ u, V u * (c m * K m u) ∂μ) = c m * ∫ u, V u * K m u ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [heq]
    ring
  rw [hsum, ← mul_sub, ← integral_sub (hint 0 hU hUbd) hVsum]
  change |(1 / 2 : ℝ) * (∫ u, Δ u ∂μ)| ≤ E * μ.real univ
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [hΔ]

/-- The bound for a difference of two weighted measures uses the sum of the
two total masses. -/
theorem evenGaussian_polynomial_approx_difference
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (x : ℝ) (N : ℕ) (c : ℕ → ℝ) {U V : ℝ → ℝ}
    (hU : Measurable U) (hV : Measurable V) {M E : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hU₁ : ∀ᵐ u ∂μ₁, 0 ≤ U u ∧ U u ≤ M) (hU₂ : ∀ᵐ u ∂μ₂, 0 ≤ U u ∧ U u ≤ M)
    (hV₁ : ∀ᵐ u ∂μ₁, 0 ≤ V u ∧ V u ≤ M) (hV₂ : ∀ᵐ u ∂μ₂, 0 ≤ V u ∧ V u ≤ M)
    (h₁ : ∀ᵐ u ∂μ₁, |U u * evenGaussianMomentKernel x 0 u -
      V u * (∑ m ∈ Finset.range (N + 1), c m * evenGaussianMomentKernel x m u)| ≤ 2 * E)
    (h₂ : ∀ᵐ u ∂μ₂, |U u * evenGaussianMomentKernel x 0 u -
      V u * (∑ m ∈ Finset.range (N + 1), c m * evenGaussianMomentKernel x m u)| ≤ 2 * E) :
    let μU (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (U u))
    let μV (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (V u))
    |(evenGaussConvMeasure 1 (μU μ₁) x - evenGaussConvMeasure 1 (μU μ₂) x) -
      ∑ m ∈ Finset.range (N + 1), c m *
        (evenHermiteConvMeasure m (μV μ₁) x - evenHermiteConvMeasure m (μV μ₂) x)| ≤
      E * (μ₁.real univ + μ₂.real univ) := by
  intro μU μV
  have hb₁ := evenGaussian_polynomial_approx_of_kernel_bound μ₁ x N c hU hV hM hE hU₁ hV₁ h₁
  have hb₂ := evenGaussian_polynomial_approx_of_kernel_bound μ₂ x N c hU hV hM hE hU₂ hV₂ h₂
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  let X₁ := evenGaussConvMeasure 1 (μU μ₁) x
  let X₂ := evenGaussConvMeasure 1 (μU μ₂) x
  let P₁ := ∑ m ∈ Finset.range (N + 1), c m * evenHermiteConvMeasure m (μV μ₁) x
  let P₂ := ∑ m ∈ Finset.range (N + 1), c m * evenHermiteConvMeasure m (μV μ₂) x
  change |(X₁ - X₂) - (P₁ - P₂)| ≤ _
  rw [show (X₁ - X₂) - (P₁ - P₂) = (X₁ - P₁) - (X₂ - P₂) by ring]
  exact (abs_sub _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))

/-- Bounds for the two reflected pointwise errors add before the
normalizing factor of one half in the convolution. -/
theorem evenGaussianMomentKernel_error_le_of_reflections
    (x u U V E : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    let r := rootCoord u
    let P (z : ℝ) := ∑ m ∈ Finset.range (N + 1), c m * (z - x) ^ m
    |U - V * P r| * gaussPdf (x - r) ≤ E →
    |U - V * P (-r)| * gaussPdf (x + r) ≤ E →
    |U * evenGaussianMomentKernel x 0 u -
      V * (∑ m ∈ Finset.range (N + 1), c m * evenGaussianMomentKernel x m u)| ≤ 2 * E := by
  intro r P h₁ h₂
  have hK₀ : evenGaussianMomentKernel x 0 u = gaussPdf (x - r) + gaussPdf (x + r) := by
    simp [evenGaussianMomentKernel, r]
  have hK : (∑ m ∈ Finset.range (N + 1), c m * evenGaussianMomentKernel x m u) =
      P r * gaussPdf (x - r) + P (-r) * gaussPdf (x + r) := by
    dsimp only [P]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [evenGaussianMomentKernel, r]
    ring
  have hg₁ : 0 ≤ gaussPdf (x - r) := by unfold gaussPdf; positivity
  have hg₂ : 0 ≤ gaussPdf (x + r) := by unfold gaussPdf; positivity
  rw [hK₀, hK, show U * (gaussPdf (x - r) + gaussPdf (x + r)) -
      V * (P r * gaussPdf (x - r) + P (-r) * gaussPdf (x + r)) =
    (U - V * P r) * gaussPdf (x - r) + (U - V * P (-r)) * gaussPdf (x + r) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg hg₁, abs_of_nonneg hg₂]
    linarith only [h₁, h₂])

run_cmd do
  for result in #[``evenGaussian_polynomial_approx_of_kernel_bound,
      ``evenGaussian_polynomial_approx_difference,
      ``evenGaussianMomentKernel_error_le_of_reflections] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
