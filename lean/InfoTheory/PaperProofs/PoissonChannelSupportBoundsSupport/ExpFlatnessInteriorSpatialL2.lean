import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorHermite
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialNorm

/-! Integrating the polynomial approximation on a spatial window. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Constant multiplication of a density scales its Gaussian convolution. -/
theorem evenGaussConvMeasure_density_mul (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ᵐ u ∂μ, 0 ≤ w u) {c : ℝ} (hc : 0 ≤ c)
    (x : ℝ) :
    evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (c * w u))) x =
      c * evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (w u))) x := by
  let g (u : ℝ) := gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)
  have hg : Measurable g := by dsimp [g, gaussPdf, rootCoord]; fun_prop
  rw [← evenHermiteConvMeasure_zero
    (μ.withDensity (fun u => ENNReal.ofReal (c * w u))) x,
    ← evenHermiteConvMeasure_zero (μ.withDensity (fun u => ENNReal.ofReal (w u))) x]
  unfold evenHermiteConvMeasure
  simp only [pow_zero, one_mul]
  change (1 / 2 : ℝ) * (∫ u, g u ∂(μ.withDensity (fun u => ENNReal.ofReal (c * w u)))) =
    c * ((1 / 2 : ℝ) * ∫ u, g u ∂(μ.withDensity (fun u => ENNReal.ofReal (w u))))
  rw [integral_withDensity_ofReal_mul (hw.const_mul c)
    (hw₀.mono fun u hu => mul_nonneg hc hu) hg,
    integral_withDensity_ofReal_mul hw hw₀ hg]
  simp_rw [mul_assoc, integral_const_mul]
  ring

/-- Reflection changes the sign of the odd Hermite moments. -/
theorem evenHermiteConvMeasure_reflect (m : ℕ) (μ : Measure ℝ) (x : ℝ) :
    evenHermiteConvMeasure m μ (-x) = (-1 : ℝ) ^ m * evenHermiteConvMeasure m μ x := by
  unfold evenHermiteConvMeasure
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ m), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hg (z : ℝ) : gaussPdf (-z) = gaussPdf z := by
    unfold gaussPdf
    rw [neg_sq]
  rw [show rootCoord u - -x = (-1 : ℝ) * (-rootCoord u - x) by ring,
    mul_pow,
    show -rootCoord u - -x = (-1 : ℝ) * (rootCoord u - x) by ring,
    mul_pow,
    show -x - rootCoord u = -(x + rootCoord u) by ring,
    show -x + rootCoord u = -(x - rootCoord u) by ring, hg, hg]
  ring

/-- A uniform Gaussian approximation error and a small coefficient majorant
give the five-percent estimate needed by the Gaussian energy lower bound. -/
theorem spatial_l2_polynomial_error {S : Set ℝ} (hS : MeasurableSet S)
    (hvol : volume S < ∞) {Ω q E : ℝ}
    (hΩ : 0 < Ω) (hΩ_sq : 400 ≤ Ω ^ 2) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hqsmall : Real.exp 1 * (q / (1 - q) ^ 2) ≤ 1 / 100)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hmass : ((μ₁ univ).toReal + (μ₂ univ).toReal) ^ 2 *
      Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10)
    (N : ℕ) {c : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hE : 0 ≤ E)
    (hD : AEStronglyMeasurable D (volume.restrict S))
    (hc_meas : ∀ m ∈ Finset.Icc 1 N, Measurable (c m))
    (hc : ∀ m ∈ Finset.Icc 1 N, ∀ x ∈ S,
      |c m x| * ((m.factorial : ℝ) * Ω ^ m) ≤ Real.exp 1 * (m : ℝ) * q ^ m)
    (herr : ∀ x ∈ S, |D x - ∑ m ∈ Finset.Icc 1 N, c m x *
      (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x)| ≤ E) :
    IntegrableOn (fun x => D x ^ 2) S ∧
      Real.sqrt (∫ x in S, D x ^ 2) ≤ (1 / 20 : ℝ) *
        Real.sqrt (∫ x, (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) ^ 2) +
          (1 / 100 : ℝ) + E * Real.sqrt (volume.real S) := by
  let P (x : ℝ) := ∑ m ∈ Finset.Icc 1 N, c m x *
    (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x)
  let T := ∫ x, (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) ^ 2
  have hT : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have hP_meas : Measurable P := by
    dsimp only [P]
    exact Finset.measurable_fun_sum _ fun m hm => (hc_meas m hm).mul
      ((continuous_evenHermiteConvMeasure m μ₁).sub
        (continuous_evenHermiteConvMeasure m μ₂)).measurable
  have hn := hermite_polynomial_convolution_norm hΩ hΩ_sq hq hq₁ μ₁ μ₂ hmass hS N hc_meas hc
  have hPn : Real.sqrt (∫ x in S, P x ^ 2) ≤
      Real.exp 1 * (q / (1 - q) ^ 2) * Real.sqrt (9 * T + 1) := hn.2
  have hnorm := spatial_norm_of_uniform_remainder hS hvol hD hP_meas.aestronglyMeasurable
    hn.1 hE herr
  refine ⟨hnorm.1, ?_⟩
  have hsqrt : Real.sqrt (9 * T + 1) ≤ 3 * Real.sqrt T + 1 := by
    have hh := Real.sq_sqrt hT
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hh, Real.sqrt_nonneg T]
  have hn' := hPn.trans (mul_le_mul_of_nonneg_right hqsmall (Real.sqrt_nonneg (9 * T + 1)))
  have hbound := hn'.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 1 / 100))
  exact hnorm.2.trans (by linarith only [hbound, Real.sqrt_nonneg T])

run_cmd do
  for result in #[``evenGaussConvMeasure_density_mul, ``evenHermiteConvMeasure_reflect,
      ``spatial_l2_polynomial_error] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
