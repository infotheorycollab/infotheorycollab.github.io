import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessCountBandAssembly
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorMatchedWeight
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorNorms
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessScaledNorms

/-!
# Full count norms from the matched band and the scaled Fourier estimate
-/

open scoped BigOperators
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_matched_count_norms {B d p θ : ℝ} {k : ℕ}
    (hB : 1 ≤ B) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hp : 0 < p) (hθ : 0 < θ) (hθp : θ ≤ p) (hk : 0 < k)
    {Ωsq D L M : ℝ} (hΩ : 0 ≤ Ωsq) (hD₀ : 0 ≤ D) (hD₁ : D ≤ 2) (hL : 0 ≤ L)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (Iio 0) = 0) (hμ₂ : μ₂ (Iio 0) = 0) :
    let C := fractionalGammaNorm p θ B k
    let γ := fractionalGammaScale θ B k
    let χ := gammaInputWeight C γ k
    let η := fractionalMatchedOutputWeight d p θ B k
    let ν₁ := μ₁.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let ν₂ := μ₂.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
      ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
      ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)
    let F0 := fun x => evenGaussConvMeasure 1 ν₁ x - evenGaussConvMeasure 1 ν₂ x
    let R := 2 * Real.sqrt 2 + M ^ 2 *
      (4 * B ^ 2 + ∑' y : ℕ, ((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4))
    γ ≤ 1 →
    (∀ y : ℕ, d * B ≤ (y : ℝ) → (y : ℝ) ≤ 4 * B →
      k ≤ y ∧ gammaConjugationAmplitude γ k y ^ 2 ≤ D) →
    (∀ s ∈ ({1 - γ / 2, 1 + γ / 2} : Set ℝ),
      Real.exp (max 0 (1 - s⁻¹) * Ωsq) ≤ L ∧
      D * (L / Real.sqrt s) ≤ 5 / 4 ∧
      ((ν₁ univ).toReal + (ν₂ univ).toReal) ^ 2 * Real.exp (-Ωsq / (2 * s)) ≤ 1) →
    (∀ W ∈ ({Wm, Wp} : Set (ℕ → ℝ)),
      (∀ y : ℕ, (y : ℝ) < d * B → W y ^ 2 ≤ M ^ 2 * ((y : ℝ) + 1)) ∧
      (∀ y : ℕ, 4 * B < (y : ℝ) →
        W y ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)))) →
    (∀ W ∈ ({Wm, Wp} : Set (ℕ → ℝ)), Summable (fun y => W y ^ 2) ∧
      (∑' y, W y ^ 2) ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) *
        (∫ x, F0 x ^ 2) + R) := by
  intro C γ χ η ν₁ ν₂ Wm Wp F0 R hγ₁ hwindow hfreq hboundary
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hγ₀ : 0 < γ := by
    unfold γ fractionalGammaScale
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hC : 0 < C := fractionalGammaNorm_pos (θ := θ) hp hB₀ k
  let U := Real.exp ((k : ℝ) * (p / θ))
  have hU (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (χ u) ≤ U :=
    fractionalGammaInput_sqrt_le_exp_scale hθ hθp hB₀ hu k
  have hae {μ : Measure ℝ} (h : μ (Iio 0) = 0) : ∀ᵐ u ∂μ, 0 ≤ u := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hu => by simpa using hu) h
  have : IsFiniteMeasure ν₁ :=
    withDensity_isFiniteMeasure_of_le (Real.exp_nonneg _) ((hae hμ₁).mono hU)
  have : IsFiniteMeasure ν₂ :=
    withDensity_isFiniteMeasure_of_le (Real.exp_nonneg _) ((hae hμ₂).mono hU)
  have hν₁ : ν₁ (Iio 0) = 0 := withDensity_Iio_zero hμ₁ _
  have hν₂ : ν₂ (Iio 0) = 0 := withDensity_Iio_zero hμ₂ _
  let F (s : ℝ) (y : ℕ) := weightedPoissonMeasureOp s ν₁ y - weightedPoissonMeasureOp s ν₂ y
  have henergy : (∑' y, F 1 y ^ 2) = Real.sqrt (4 * Real.pi) * ∫ x, F0 x ^ 2 := by
    simpa only [F, F0, pow_two] using
      (weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
        ν₁ ν₂ ν₁ ν₂ hν₁ hν₂ hν₁ hν₂).2.2
  have hE : 0 ≤ ∑' y, F 1 y ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hscaled {s : ℝ} (hs : s ∈ ({1 - γ / 2, 1 + γ / 2} : Set ℝ)) :
      D * (∑' y, F s y ^ 2) ≤ (5 / 4 : ℝ) * (∑' y, F 1 y ^ 2) + 2 * Real.sqrt 2 := by
    have hs₀ : 0 < s := by
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> linarith
    obtain ⟨hband, hcoef, htail⟩ := hfreq s hs
    have h := weighted_poisson_scaled_norm_le hs₀ hΩ hL ν₁ ν₂ hν₁ hν₂ hband htail
    change (∑' y, F s y ^ 2) ≤ _ at h
    calc
      _ ≤ D * ((L / Real.sqrt s) * (∑' y, F 1 y ^ 2) + Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left h hD₀
      _ = (D * (L / Real.sqrt s)) * (∑' y, F 1 y ^ 2) + D * Real.sqrt 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcoef hE)
        (mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg _))
  let mid := (Finset.range (Nat.floor (4 * B) + 1)).filter fun y : ℕ => ¬ (y : ℝ) < d * B
  have hmid (y : ℕ) (hy : y ∈ mid) : d * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ 4 * B := by
    have h := Finset.mem_filter.mp hy
    exact ⟨le_of_not_gt h.2,
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ (Finset.mem_range.mp h.1))⟩
  have hη (y : ℕ) (hy : y ∈ mid) : η y = gammaOutputWeight C γ k y := by
    obtain ⟨hl, hr⟩ := hmid y hy
    simp [η, C, γ, fractionalMatchedOutputWeight, not_lt.mpr hl, hr]
  obtain ⟨hm, hplus⟩ := gamma_conjugated_window_norms hC hγ₀ hγ₁ hk mid
    (fun y hy => (hwindow y (hmid y hy).1 (hmid y hy).2).1) hD₀
    (fun y hy => (hwindow y (hmid y hy).1 (hmid y hy).2).2)
    (Real.exp_nonneg _) hU μ₁ μ₂ hμ₁ hμ₂
  have hWm : (∑ y ∈ mid, Wm y ^ 2) ≤ D * (∑' y, F (1 - γ / 2) y ^ 2) := by
    refine (Finset.sum_congr rfl fun y hy => ?_).le.trans hm
    dsimp only [Wm]
    rw [hη y hy]
  have hWp : (∑ y ∈ mid, Wp y ^ 2) ≤ D * (∑' y, F (1 + γ / 2) y ^ 2) := by
    refine (Finset.sum_congr rfl fun y hy => ?_).le.trans hplus
    dsimp only [Wp]
    rw [hη y hy]
  intro W hW
  obtain ⟨hleft, hright⟩ := hboundary W hW
  obtain ⟨hsum, htotal⟩ := weighted_count_norm_of_window hB hd₀ hd₁ hleft hright
  have hmidnorm : (∑ y ∈ mid, W y ^ 2) ≤
      (5 / 4 : ℝ) * (∑' y, F 1 y ^ 2) + 2 * Real.sqrt 2 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact hWm.trans (hscaled (by simp))
    · exact hWp.trans (hscaled (by simp))
  refine ⟨hsum, htotal.trans ?_⟩
  change (∑ y ∈ mid, W y ^ 2) + _ ≤ _
  have h := add_le_add_right hmidnorm
    (M ^ 2 * (4 * B ^ 2 + ∑' y : ℕ, ((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)))
  rw [henergy] at h
  dsimp only [R]
  linarith only [h]

run_cmd do
  let result := ``fractional_matched_count_norms
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
