import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorGaussianInner
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialAssembly
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialWindow

/-! The Gaussian lower bound on the matched Poisson cross energy. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_gaussian_lower_energy
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {B d p θ M A : ℝ} {η : ℕ → ℝ} (hη : ∀ y, 0 < η y) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hd : 0 < d) (hd₁ : d ≤ 1) (hθ : 0 < θ) (hθp : θ ≤ p) (k : ℕ)
    (hsmall : 2 * (k : ℝ) * (p / θ) ≤ d * B / 1200)
    (hheight : ∀ x : ℝ, 0 < x → x ≤ d → fractionalGammaHeight p θ x ≤ 0)
    (hsupp₁ : ∀ᵐ u ∂μ₁, u ∈ Icc 0 B) (hsupp₂ : ∀ᵐ u ∂μ₂, u ∈ Icc 0 B)
    (hMass : (μ₁ univ).toReal + (μ₂ univ).toReal ≤ M * B) :
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
    let ν (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let F (x : ℝ) := evenGaussConvMeasure 1 (ν μ₁) x - evenGaussConvMeasure 1 (ν μ₂) x
    let Df (pos : Bool) (x : ℝ) := fractionalSpatialFactor pos χ μ₁ μ₂ x - F x
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
      ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
      ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)
    let C := M ^ 2 * (2 * Real.sqrt d + Real.sqrt (Real.pi / (1 / 72)))
    (∀ pos : Bool, AEStronglyMeasurable (Df pos) (volume.restrict S) ∧
      IntegrableOn (fun x => Df pos x ^ 2) S ∧
      Real.sqrt (∫ x in S, Df pos x ^ 2) ≤ (1 / 20 : ℝ) * Real.sqrt (∫ x, F x ^ 2) + A) →
      (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * (∫ x, F x ^ 2) -
        Real.sqrt (4 * Real.pi) * (2 * C * B ^ 3 + 442 * A ^ 2) ≤ ∑' y, Wm y * Wp y := by
  intro S χ ν F Df Wm Wp C hD
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hS, hχ, hχbd, hFtail, hPtail⟩ := fractionalGamma_gaussian_window_tails
    μ₁ μ₂ hB hd.le hd₁ hθ hθp k hsmall hheight hsupp₁ hsupp₂ hMass
  have hμ {μ : Measure ℝ} (h : ∀ᵐ u ∂μ, u ∈ Icc 0 B) : μ (Iio 0) = 0 := by
    have hsub : Iio (0 : ℝ) ⊆ {u | ¬ u ∈ Icc 0 B} := by
      intro u hu hI
      exact (not_lt_of_ge hI.1) hu
    exact measure_mono_null hsub (ae_iff.mp h)
  have hμ₁ := hμ hsupp₁
  have hμ₂ := hμ hsupp₂
  let νfull (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (χ u))
  let P (x : ℝ) := (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) *
    (evenGaussConvMeasure 1 (νfull μ₁) x - evenGaussConvMeasure 1 (νfull μ₂) x)
  have hν {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ u ∂μ, u ∈ Icc 0 B) :
      IsFiniteMeasure (ν μ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_nonneg ((k : ℝ) * (p / θ)))
      (h.mono fun _ hu => fractionalGammaInput_sqrt_le_exp_scale hθ hθp hB₀ hu.1 k)
  have : IsFiniteMeasure (ν μ₁) := hν hsupp₁
  have : IsFiniteMeasure (ν μ₂) := hν hsupp₂
  have hν₁ : ν μ₁ (Iio 0) = 0 := withDensity_Iio_zero hμ₁ _
  have hν₂ : ν μ₂ (Iio 0) = 0 := withDensity_Iio_zero hμ₂ _
  have hF : Integrable (fun x => F x ^ 2) := by
    simpa only [F, pow_two] using (weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
      (ν μ₁) (ν μ₂) (ν μ₁) (ν μ₂) hν₁ hν₂ hν₁ hν₂).2.1
  have hFmeas : AEStronglyMeasurable F (volume.restrict S) :=
    ((continuous_evenGaussConvMeasure_one _).sub (continuous_evenGaussConvMeasure_one _)).aestronglyMeasurable
  obtain ⟨_, hP, hident⟩ := weighted_poisson_inner_eq_gauss hχ hη (Real.exp_nonneg _) hχbd
    μ₁ μ₂ hμ₁ hμ₂
  have hprod (x : ℝ) (hx : x ∈ S) : P x = (F x + Df false x) * (F x + Df true x) := by
    have hx₀ : 0 < |x| := (Real.sqrt_pos.mpr (mul_pos hd hB₀)).trans_le hx.1
    have hxne : x ≠ 0 := abs_pos.mp hx₀
    have hC : 0 < fractionalGammaNorm p θ B k :=
      fractionalGammaNorm_pos (θ := θ) (hθ.trans_le hθp) hB₀ k
    have hw : 0 < Real.sqrt (χ (x ^ 2 / 4)) := by
      apply Real.sqrt_pos.mpr
      dsimp only [χ, gammaInputWeight]
      positivity
    have hsum (pos : Bool) : F x + Df pos x = fractionalSpatialFactor pos χ μ₁ μ₂ x := by
      dsimp only [Df]
      ring
    rw [hsum, hsum]
    simp only [fractionalSpatialFactor, Bool.false_eq_true, ↓reduceIte]
    dsimp only [P, νfull]
    field_simp [hw.ne'] <;> ring
  have hlow := gaussian_window_product_lower hS hA hF hP hFmeas (hD false).2.1 (hD true).2.1
    (hD false).1 (hD true).1 hprod hFtail hPtail (hD false).2.2 (hD true).2.2
  change (89 / 100 : ℝ) * (∫ x, F x ^ 2) - (C * B ^ 3 + C * B ^ 3 + 442 * A ^ 2) ≤
    ∫ x, P x at hlow
  change (∑' y, Wm y * Wp y) = Real.sqrt (4 * Real.pi) * ∫ x, P x at hident
  rw [hident]
  calc
    _ = Real.sqrt (4 * Real.pi) *
        ((89 / 100 : ℝ) * (∫ x, F x ^ 2) - (C * B ^ 3 + C * B ^ 3 + 442 * A ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg _)

run_cmd do
  let result := ``fractional_gaussian_lower_energy
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
