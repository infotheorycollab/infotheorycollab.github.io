import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialApprox
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialL2
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialParameters

/-! The spatial-window estimate for the two exact gamma-modified factors. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The two factors whose product is the unweighted and weighted Gaussian
cross product. -/
noncomputable def fractionalSpatialFactor (pos : Bool) (χ : ℝ → ℝ)
    (μ₁ μ₂ : Measure ℝ) (x : ℝ) : ℝ :=
  let w := Real.sqrt (χ (x ^ 2 / 4))
  if pos then w⁻¹ *
    (evenGaussConvMeasure 1 (μ₁.withDensity (fun u => ENNReal.ofReal (χ u))) x -
     evenGaussConvMeasure 1 (μ₂.withDensity (fun u => ENNReal.ofReal (χ u))) x)
  else w * (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x)

theorem fractionalSpatialFactor_eq_density (pos : Bool) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hχ₀ : ∀ u, 0 ≤ χ u) (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (x : ℝ) :
    let w := Real.sqrt (χ (x ^ 2 / 4))
    let v (u : ℝ) := if pos then χ u / w else w
    let μv (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (v u))
    fractionalSpatialFactor pos χ μ₁ μ₂ x =
      evenGaussConvMeasure 1 (μv μ₁) x - evenGaussConvMeasure 1 (μv μ₂) x := by
  intro w v μv
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  cases pos with
  | false =>
    have h (μ : Measure ℝ) [IsFiniteMeasure μ] :
        evenGaussConvMeasure 1 (μv μ) x = w * evenGaussConvMeasure 1 μ x := by
      simpa [μv, v] using
        evenGaussConvMeasure_density_mul μ (w := fun _ => 1) measurable_const
          (Eventually.of_forall fun _ => zero_le_one) hw x
    rw [h μ₁, h μ₂]
    simp [fractionalSpatialFactor, w, mul_sub]
  | true =>
    have h (μ : Measure ℝ) [IsFiniteMeasure μ] :
        evenGaussConvMeasure 1 (μv μ) x =
          w⁻¹ * evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (χ u))) x := by
      simpa only [μv, v, ↓reduceIte, div_eq_inv_mul] using
        evenGaussConvMeasure_density_mul μ hχ (Eventually.of_forall hχ₀) (inv_nonneg.mpr hw) x
    rw [h μ₁, h μ₂]
    simp [fractionalSpatialFactor, w, mul_sub]

theorem fractional_spatial_factor_approx
    (pos : Bool) {p θ B l D x δ K : ℝ} {k N : ℕ}
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hB : 0 < B) (hθ : 0 < θ) (hθp : θ ≤ p) (hl : 0 < l) (hD : 0 ≤ D)
    (hx : 0 < x) (hxl : l * B ≤ x ^ 2) (hxD : x ^ 2 ≤ D * B) (hK : 0 ≤ K)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4) (hδ₂ : 2 * δ ≤ Real.exp (-(1 + 2 * K)))
    (hsupp : ∀ᵐ u ∂(μ₁ + μ₂), u ∈ Icc 0 B) :
    let C := fractionalGammaNorm p θ B k
    let γ := fractionalGammaScale θ B k
    let χ := gammaInputWeight C γ k
    let L := (4 + 5 * D / (8 * θ)) * (k : ℝ)
    let R := 1 + 2 / Real.sqrt l
    let W := (k : ℝ) * (p / θ)
    let U := 2 * W + (k : ℝ) * (|Real.log ((l / 4) / p)| + (D / 4) / θ)
    let ν (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let G (m : ℕ) := evenHermiteConvMeasure m (ν μ₁) x - evenHermiteConvMeasure m (ν μ₂) x
    (N : ℝ) ≤ L → L ≤ 2 * ((N + 1 : ℕ) : ℝ) →
    2 * Real.exp (W - K * L) ≤ 1 →
    U + 2 ≤ δ ^ 2 * (l * B) / 2 →
    W + ((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L + 2 ≤ δ ^ 2 * (l * B) / 2 →
    |fractionalSpatialFactor pos χ μ₁ μ₂ x - G 0 -
      ∑ m ∈ Finset.Icc 1 N, fractionalSpatialCoeff pos γ k m x * G m| ≤
      μ₁.real univ + μ₂.real univ := by
  intro C γ χ L R W U ν G hN₁ hN₂ hnear hfar₁ hfar₂
  have hC : 0 < C := fractionalGammaNorm_pos (θ := θ) (hθ.trans_le hθp) hB k
  have hχ : Measurable χ := by
    change Measurable (fun u : ℝ => C * Real.exp (-γ * u) * u ^ (2 * k))
    fun_prop
  have hχ₀ (u : ℝ) : 0 ≤ χ u := by
    dsimp only [χ, gammaInputWeight]
    rw [pow_mul]
    positivity
  have hf := fractional_spatial_approx_difference pos μ₁ μ₂ hC hx hK
    (by norm_num : (0 : ℝ) ≤ 1) hN₁ hN₂ hδ₀ hδ₁ hδ₂ hnear
    (fractional_spatial_far_error hxl hfar₁ hfar₂)
    (hsupp.mono fun u hu => ⟨hu.1, fractional_spatial_reflection_bounds hx hl hxl hu.2⟩)
    (fractional_gamma_coefficient_majorant pos hθ hB hxD k)
    (hsupp.mono fun u hu => fractional_spatial_weight_bounds pos hB hθ hθp hl hD hxl hxD hu.1 k)
  let w := Real.sqrt (χ (x ^ 2 / 4))
  let v (u : ℝ) := if pos then χ u / w else w
  let μv (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (v u))
  change |(evenGaussConvMeasure 1 (μv μ₁) x - evenGaussConvMeasure 1 (μv μ₂) x) -
    (∑ m ∈ Finset.range (N + 1), fractionalSpatialCoeff pos γ k m x * G m)| ≤ _ at hf
  rw [← fractionalSpatialFactor_eq_density pos χ hχ hχ₀ μ₁ μ₂ x] at hf
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), fractionalSpatialCoeff_zero, one_mul, ← sub_sub] at hf
  simpa only [one_mul] using hf

run_cmd do
  for result in #[``fractionalSpatialFactor_eq_density, ``fractional_spatial_factor_approx] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
