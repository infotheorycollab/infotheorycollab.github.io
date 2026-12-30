import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorKernelApprox
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorPointwiseTaylor

/-!
# The reflected Gaussian approximation for the two spatial factors
-/

open scoped BigOperators
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The coefficient of the unscaled Hermite convolution at a positive spatial
coordinate. The Taylor variable is the displacement divided by that coordinate. -/
noncomputable def fractionalSpatialCoeff
    (pos : Bool) (γ : ℝ) (k m : ℕ) (x : ℝ) : ℝ :=
  let a := if pos then -(γ * x ^ 2 / 4) else γ * x ^ 2 / 4
  let b := if pos then -(γ * x ^ 2 / 8) else γ * x ^ 2 / 8
  phiCoeff pos a b k m / x ^ m

theorem fractionalSpatialCoeff_measurable (pos : Bool) (γ : ℝ) (k m : ℕ) :
    Measurable (fractionalSpatialCoeff pos γ k m) := by
  cases pos <;>
    unfold fractionalSpatialCoeff phiCoeff expQuadCoeff powBinomCoeff <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The polynomial approximation in relative displacement gives the same
coefficients as the polynomial in ordinary displacement used by the convolution. -/
theorem fractionalSpatialCoeff_sum (pos : Bool) (γ : ℝ) (k N : ℕ) (x r : ℝ) :
    let a := if pos then -(γ * x ^ 2 / 4) else γ * x ^ 2 / 4
    let b := if pos then -(γ * x ^ 2 / 8) else γ * x ^ 2 / 8
    (∑ m ∈ Finset.range (N + 1), fractionalSpatialCoeff pos γ k m x * (r - x) ^ m) =
      ∑ m ∈ Finset.range (N + 1), phiCoeff pos a b k m * ((r - x) / x) ^ m := by
  intro a b
  refine Finset.sum_congr rfl fun m _ => ?_
  change (phiCoeff pos a b k m / x ^ m) * (r - x) ^ m = _
  rw [div_pow]
  ring

theorem fractionalSpatialCoeff_zero (pos : Bool) (γ : ℝ) (k : ℕ) (x : ℝ) :
    fractionalSpatialCoeff pos γ k 0 x = 1 := by
  have hnb : ∀ n : ℕ, negBinomCoeff n 0 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [negBinomCoeff, ih]
  unfold fractionalSpatialCoeff phiCoeff expQuadCoeff powBinomCoeff
  cases pos <;> simp [hnb]

/-- The relative-displacement coefficient majorant bounds the corresponding
Hermite convolution coefficient on the same frequency band. -/
theorem fractionalSpatialCoeff_factorial_le
    (pos : Bool) {γ x Ω L q : ℝ} {k m : ℕ} (hx : 0 < x) (hΩ : 0 ≤ Ω)
    (hL : 0 ≤ L) (hq : L * Ω / x ≤ q) (hm : 1 ≤ m) (hmL : 2 * (m : ℝ) ≤ L) :
    let a := if pos then -(γ * x ^ 2 / 4) else γ * x ^ 2 / 4
    let b := if pos then -(γ * x ^ 2 / 8) else γ * x ^ 2 / 8
    |a| + |b| / 2 + 4 * (k : ℝ) ≤ L →
    |fractionalSpatialCoeff pos γ k m x| * ((m.factorial : ℝ) * Ω ^ m) ≤
      Real.exp 1 * (m : ℝ) * q ^ m := by
  intro a b hab
  have h := abs_phiCoeff_mul_factorial_le_of_majorant pos hab hm hmL
  change |phiCoeff pos a b k m / x ^ m| * ((m.factorial : ℝ) * Ω ^ m) ≤ _
  rw [abs_div, abs_of_pos (pow_pos hx _)]
  calc
    _ = (|phiCoeff pos a b k m| * (m.factorial : ℝ)) * (Ω / x) ^ m := by
      rw [div_pow]
      ring
    _ ≤ (Real.exp 1 * (m : ℝ) * L ^ m) * (Ω / x) ^ m :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = Real.exp 1 * (m : ℝ) * (L * Ω / x) ^ m := by
      rw [mul_div_assoc, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hq _) (by positivity)

/-- The two reflected approximations combine to a pointwise bound on the
Gaussian convolution of a signed input. The bound is linear in total mass. -/
theorem fractional_spatial_approx_difference
    (pos : Bool) {C γ x L K δ R U W E : ℝ} {k N : ℕ}
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hC : 0 < C) (hx : 0 < x) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hN₁ : (N : ℝ) ≤ L) (hN₂ : L ≤ 2 * ((N + 1 : ℕ) : ℝ))
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4) (hδ₂ : 2 * δ ≤ Real.exp (-(1 + 2 * K)))
    (hnear : 2 * Real.exp (W - K * L) ≤ E)
    (hfar : Real.exp (U - (δ * x) ^ 2 / 2) +
      Real.exp (W + ((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L - (δ * x) ^ 2 / 2) ≤ E)
    (hdata : ∀ᵐ u ∂(μ₁ + μ₂),
      0 ≤ u ∧ |(rootCoord u - x) / x| ≤ R ∧ |(-rootCoord u - x) / x| ≤ R) :
    let χ (u : ℝ) := gammaInputWeight C γ k u
    let w (u : ℝ) := if pos then χ u / Real.sqrt (χ (x ^ 2 / 4)) else Real.sqrt (χ (x ^ 2 / 4))
    let v (u : ℝ) := Real.sqrt (χ u)
    let a := if pos then -(γ * x ^ 2 / 4) else γ * x ^ 2 / 4
    let b := if pos then -(γ * x ^ 2 / 8) else γ * x ^ 2 / 8
    let μw (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (w u))
    let μv (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (v u))
    |a| + |b| / 2 + 4 * (k : ℝ) ≤ L →
    (∀ᵐ u ∂(μ₁ + μ₂), v u ≤ Real.exp W ∧ w u ≤ Real.exp U) →
    |(evenGaussConvMeasure 1 (μw μ₁) x - evenGaussConvMeasure 1 (μw μ₂) x) -
      ∑ m ∈ Finset.range (N + 1), fractionalSpatialCoeff pos γ k m x *
        (evenHermiteConvMeasure m (μv μ₁) x - evenHermiteConvMeasure m (μv μ₂) x)| ≤
      E * (μ₁.real univ + μ₂.real univ) := by
  intro χ w v a b μw μv hab hweights
  have hχ_meas : Measurable χ := by
    unfold χ gammaInputWeight
    fun_prop
  have hw_meas : Measurable w := by
    cases pos <;> simp only [w, Bool.false_eq_true, ↓reduceIte]
    · exact measurable_const
    · exact hχ_meas.div_const _
  have hv_meas : Measurable v := Real.continuous_sqrt.measurable.comp hχ_meas
  have hχ_nonneg (u : ℝ) : 0 ≤ χ u := by
    unfold χ gammaInputWeight
    rw [pow_mul]
    positivity
  have hw_nonneg (u : ℝ) : 0 ≤ w u := by
    cases pos
    · exact Real.sqrt_nonneg _
    · exact div_nonneg (hχ_nonneg _) (Real.sqrt_nonneg _)
  have hv_nonneg (u : ℝ) : 0 ≤ v u := Real.sqrt_nonneg _
  let M := max (Real.exp W) (Real.exp U)
  have hM : 0 ≤ M := (Real.exp_nonneg W).trans (le_max_left _ _)
  have hw : ∀ᵐ u ∂(μ₁ + μ₂), 0 ≤ w u ∧ w u ≤ M :=
    hweights.mono fun u hu => ⟨hw_nonneg u, hu.2.trans (le_max_right _ _)⟩
  have hv : ∀ᵐ u ∂(μ₁ + μ₂), 0 ≤ v u ∧ v u ≤ M :=
    hweights.mono fun u hu => ⟨hv_nonneg u, hu.1.trans (le_max_left _ _)⟩
  have herror : ∀ᵐ u ∂(μ₁ + μ₂),
      |w u * evenGaussianMomentKernel x 0 u -
        v u * (∑ m ∈ Finset.range (N + 1),
          fractionalSpatialCoeff pos γ k m x * evenGaussianMomentKernel x m u)| ≤ 2 * E := by
    filter_upwards [hdata, hweights] with u hu hwu
    have hroot : rootCoord u ^ 2 / 4 = u := by
      unfold rootCoord
      rw [mul_pow, Real.sq_sqrt hu.1]
      ring
    have hreflect (r : ℝ) (hr : r ^ 2 / 4 = u) (hrR : |(r - x) / x| ≤ R) :
        |w u - v u * (∑ m ∈ Finset.range (N + 1),
          fractionalSpatialCoeff pos γ k m x * (r - x) ^ m)| * gaussPdf (x - r) ≤ E := by
      have ht := weighted_gauss_taylor_pointwise pos (γ := γ) hC hx hK hN₁ hN₂
        hδ₀ hδ₁ hδ₂ hrR hnear hfar hab
      dsimp only at ht
      rw [hr] at ht
      change v u ≤ Real.exp W →
        |(if pos then Real.sqrt (χ u) ^ 2 / Real.sqrt (χ (x ^ 2 / 4))
          else Real.sqrt (χ (x ^ 2 / 4)))| ≤ Real.exp U → _ at ht
      have hu_eq : (if pos then Real.sqrt (χ u) ^ 2 / Real.sqrt (χ (x ^ 2 / 4))
          else Real.sqrt (χ (x ^ 2 / 4))) = w u := by
        rw [Real.sq_sqrt (hχ_nonneg u)]
      have hbound : |w u| ≤ Real.exp U := by
        rw [abs_of_nonneg (hw_nonneg u)]
        exact hwu.2
      rw [hu_eq] at ht
      have hresult := ht hwu.1 hbound
      rw [fractionalSpatialCoeff_sum pos γ k N x r]
      exact hresult
    apply evenGaussianMomentKernel_error_le_of_reflections
    · exact hreflect (rootCoord u) hroot hu.2.1
    · simpa only [sub_neg_eq_add] using
        hreflect (-rootCoord u) (by rw [neg_sq, hroot]) hu.2.2
  exact evenGaussian_polynomial_approx_difference μ₁ μ₂ x N
    (fun m => fractionalSpatialCoeff pos γ k m x) hw_meas hv_meas hM hE
    (ae_mono (Measure.le_add_right (le_refl μ₁)) hw)
    (ae_mono (Measure.le_add_left (le_refl μ₂)) hw)
    (ae_mono (Measure.le_add_right (le_refl μ₁)) hv)
    (ae_mono (Measure.le_add_left (le_refl μ₂)) hv)
    (ae_mono (Measure.le_add_right (le_refl μ₁)) herror)
    (ae_mono (Measure.le_add_left (le_refl μ₂)) herror)

run_cmd do
  for result in #[``fractionalSpatialCoeff_measurable, ``fractionalSpatialCoeff_sum,
      ``fractionalSpatialCoeff_zero, ``fractionalSpatialCoeff_factorial_le,
      ``fractional_spatial_approx_difference] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
