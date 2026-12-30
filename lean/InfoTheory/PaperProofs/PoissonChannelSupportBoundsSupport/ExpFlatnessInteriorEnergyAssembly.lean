import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorChannelMeasures
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountNorms
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorLowerEnergy
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorPoissonEnergy
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialScaling

/-! Combining the three Poisson and Gaussian energy estimates at one peak. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_poisson_energy_from_window (hρ : DigammaInfDivInput) {lam₀ d d₀ r p : ℝ}
    (hlam : 0 ≤ lam₀) (hd : 0 < d) (hdd : d ≤ d₀) (hd₀ : 0 < d₀)
    (hd₀₁ : d₀ ≤ 1) (hdr : d < r) (hpr : p < r) (hr : r < 1) :
    ∃ B₀ K₀ κ : ℝ, 1 ≤ B₀ ∧ 0 < K₀ ∧ 0 < κ ∧
      ∀ {A θ Ωsq : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (hθ : 0 < θ) (hθp : θ < p)
        (opt : ShamaiOptimizer lam₀ A) {k : ℕ} (hk : 0 < k) (hΩ : 0 ≤ Ωsq),
        let B := A + lam₀
        let μ₁ := rhoBulk hρ lam₀ B
        let μ₂ := opt.rescaledInput
        let M := (260 : ℝ) * B
        let C := fractionalGammaNorm p θ B k
        let γ := fractionalGammaScale θ B k
        let χ := gammaInputWeight C γ k
        let η := fractionalMatchedOutputWeight d p θ B k
        let ν (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
        let S := {x : ℝ | Real.sqrt (d₀ * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
        let F (x : ℝ) := evenGaussConvMeasure 1 (ν μ₁) x - evenGaussConvMeasure 1 (ν μ₂) x
        let Df (pos : Bool) (x : ℝ) := fractionalSpatialFactor pos χ μ₁ μ₂ x - F x
        let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
          ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
        let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
          ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)
        γ ≤ 1 →
        Real.log 2 + 2 * (k : ℝ) * (p / θ) ≤ κ * B →
        2 * (k : ℝ) * (p / θ) ≤ d₀ * B / 1200 →
        (∀ x : ℝ, 0 < x → x ≤ d₀ → fractionalGammaHeight p θ x ≤ 0) →
        Real.exp (p / θ) * (2 * (k : ℝ) / (p * B)) ≤ 1 →
        (∀ y : ℕ, d * B ≤ (y : ℝ) → (y : ℝ) ≤ 4 * B →
          2 * k ≤ y ∧ 0 < y ∧ gammaConjugationAmplitude γ k y ^ 2 ≤ 21 / 20 ∧
          (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) + ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) +
            (y : ℝ) * γ ^ 2 ≤ Real.log 2) →
        (∀ s ∈ ({1 - γ / 2, 1 + γ / 2} : Set ℝ),
          Real.exp (max 0 (1 - s⁻¹) * Ωsq) ≤ 21 / 20 ∧
          (21 / 20 : ℝ) * ((21 / 20 : ℝ) / Real.sqrt s) ≤ 5 / 4 ∧
          (((ν μ₁) univ).toReal + ((ν μ₂) univ).toReal) ^ 2 * Real.exp (-Ωsq / (2 * s)) ≤ 1) →
        (∀ W ∈ ({Wm, Wp} : Set (ℕ → ℝ)),
          (∀ y : ℕ, (y : ℝ) < d * B → W y ^ 2 ≤ M ^ 2 * ((y : ℝ) + 1)) ∧
          (∀ y : ℕ, 4 * B < (y : ℝ) →
            W y ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)))) →
        (∀ pos : Bool, AEStronglyMeasurable (Df pos) (volume.restrict S) ∧
          IntegrableOn (fun x => Df pos x ^ 2) S ∧
          Real.sqrt (∫ x in S, Df pos x ^ 2) ≤ (1 / 20 : ℝ) * Real.sqrt (∫ x, F x ^ 2) +
            ((1 / 100 : ℝ) + M * Real.sqrt (volume.real S))) →
        Summable (fun y => Wm y ^ 2) ∧ (∑' y, Wm y ^ 2) ≤ K₀ * B ^ 5 ∧
          (∫ x, F x ^ 2) ≤ K₀ * B ^ 5 := by
  obtain ⟨B₀, M_R, κ, hB₀, hMR, hκ, henergy⟩ :=
    fractional_weighted_poisson_energy hρ hlam hd hdr.le hr
  let Csp := (260 : ℝ) ^ 2 * (2 * Real.sqrt d₀ + Real.sqrt (Real.pi / (1 / 72)))
  let Aconst := 1 + 10 * (260 : ℝ) ^ 2
  let C₁ := Real.sqrt (4 * Real.pi) * (2 * Csp + 442 * Aconst)
  let T := ∑' y : ℕ, ((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)
  let C₂ := 2 * Real.sqrt 2 + (260 : ℝ) ^ 2 * (4 + T)
  let K₀ := 4 * (12 * c₀ + C₁ + C₂ + 10 * (c₀ * M_R) ^ 2)
  have hCsp : 0 ≤ Csp := by dsimp [Csp]; positivity
  have hAc : 0 ≤ Aconst := by dsimp [Aconst]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hc : 0 < c₀ := by unfold c₀; positivity
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨B₀, K₀, κ, hB₀, hK₀, hκ, ?_⟩
  intro A θ Ωsq hA hB hθ hθp opt k hk hΩ B μ₁ μ₂ M C γ χ η ν S F Df Wm Wp
    hγ hκB hsmall hheight hdamp hwindow hfreq hbdry hsp
  have hB₁ : 1 ≤ B := hB₀.trans hB
  have hB' : 0 < B := zero_lt_one.trans_le hB₁
  have hB₀' : 0 ≤ B := hB'.le
  obtain ⟨hsupp₁, hsupp₂, hmass⟩ := fractional_channel_measures hρ hlam (zero_lt_one.trans_le hA) hB₁ opt
  have : IsFiniteMeasure μ₁ := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith only [hA])
  have : IsFiniteMeasure μ₂ := rescaledInput_isFiniteMeasure opt
  have hμ₁ : μ₁ (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ₂ : μ₂ (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hγ₀ : 0 < γ := by
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    dsimp only [γ, fractionalGammaScale]
    positivity
  have hχ : Measurable χ := by
    change Measurable (fun u : ℝ => C * Real.exp (-γ * u) * u ^ (2 * k))
    fun_prop
  have hχpos : 0 < C := fractionalGammaNorm_pos (θ := θ) (hθ.trans hθp) hB' k
  have hχbd (u : ℝ) (hu : u ∈ Icc 0 B) :
      0 ≤ χ u ∧ χ u ≤ Real.exp (2 * (k : ℝ) * (p / θ)) :=
    ⟨gammaInputWeight_nonneg hχpos.le hu.1 k,
      fractionalGammaInput_le_exp_scale hθ hθp.le hB' hu.1 k⟩
  have hd₁ := hdd.trans hd₀₁
  obtain ⟨hη, hηbulk, hηbdy, hηhigh⟩ := fractionalMatchedOutputWeight_bounds
    hθ hθp hpr hr (hdr.trans hr) hB' hγ₀ hγ hκB
    (fun y hy h4 => ⟨(hwindow y hy h4).1, (hwindow y hy h4).2.1, (hwindow y hy h4).2.2.2⟩)
  have hcount := fractional_matched_count_norms hB₁ hd.le hd₁ (hθ.trans hθp) hθ hθp.le hk hΩ
    (by norm_num : (0 : ℝ) ≤ 21 / 20) (by norm_num : (21 / 20 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 21 / 20) μ₁ μ₂ hμ₁ hμ₂ hγ
    (fun y hy h4 => ⟨(show k ≤ 2 * k by omega).trans (hwindow y hy h4).1, (hwindow y hy h4).2.2.1⟩)
    hfreq hbdry
  obtain ⟨hWm, hnm⟩ := hcount Wm (by
    change Wm ∈ ({Wm, Wp} : Set (ℕ → ℝ))
    simp)
  obtain ⟨hWp, hnp⟩ := hcount Wp (by
    change Wp ∈ ({Wm, Wp} : Set (ℕ → ℝ))
    simp)
  let A_sp := (1 / 100 : ℝ) + M * Real.sqrt (volume.real S)
  have hA_sp : 0 ≤ A_sp := by dsimp [A_sp, M]; positivity
  have hlow := fractional_gaussian_lower_energy μ₁ μ₂ hη hA_sp hB₁ hd₀ hd₀₁ hθ hθp.le k
    hsmall hheight hsupp₁ hsupp₂ hmass hsp
  have hAbs : A_sp ^ 2 ≤ Aconst * B ^ 3 :=
    fractional_spatial_error_sq (d := d₀) hB₁ (by dsimp [M]; positivity) (by norm_num) le_rfl
  have hB₃ : B ^ 3 ≤ B ^ 5 := by
    rw [show B ^ 5 = B ^ 3 * B ^ 2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB₁)
  have hB₄ : B ^ 4 ≤ B ^ 5 := by
    rw [show B ^ 5 = B ^ 4 * B by ring]
    exact le_mul_of_one_le_right (by positivity) hB₁
  have hB₂ : B ^ 2 ≤ B ^ 5 := by
    rw [show B ^ 5 = B ^ 2 * B ^ 3 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB₁)
  have hB₅ : 1 ≤ B ^ 5 := one_le_pow₀ hB₁
  have hC₁B : Real.sqrt (4 * Real.pi) * (2 * Csp * B ^ 3 + 442 * A_sp ^ 2) ≤ C₁ * B ^ 5 := by
    have hAC := hAbs.trans (mul_le_mul_of_nonneg_left hB₃ hAc)
    have hC := mul_le_mul_of_nonneg_left hB₃ hCsp
    have h := mul_le_mul_of_nonneg_left
      (show 2 * Csp * B ^ 3 + 442 * A_sp ^ 2 ≤ (2 * Csp + 442 * Aconst) * B ^ 5 by
        nlinarith only [hAC, hC]) (Real.sqrt_nonneg (4 * Real.pi))
    simpa only [C₁, mul_assoc] using h
  have hC₂B : 2 * Real.sqrt 2 + M ^ 2 * (4 * B ^ 2 + T) ≤ C₂ * B ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hB₅ (show 0 ≤ 2 * Real.sqrt 2 by positivity)
    have h' := mul_le_mul_of_nonneg_left hB₂ hT
    dsimp only [M, C₂]
    nlinarith only [h, h', hB₄]
  have hF₀ : 0 ≤ ∫ x, F x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  let Fnorm := Real.sqrt (∫ x, F x ^ 2)
  have hFsq : Fnorm ^ 2 = ∫ x, F x ^ 2 := Real.sq_sqrt hF₀
  have hnm' : (∑' y, Wm y ^ 2) ≤
      (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * Fnorm ^ 2 + C₂ * B ^ 5 := by
    rw [hFsq]
    exact hnm.trans (add_le_add le_rfl hC₂B)
  have hnp' : (∑' y, Wp y ^ 2) ≤
      (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * Fnorm ^ 2 + C₂ * B ^ 5 := by
    rw [hFsq]
    exact hnp.trans (add_le_add le_rfl hC₂B)
  have hlow' : (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * Fnorm ^ 2 - C₁ * B ^ 5 ≤
      ∑' y, Wm y * Wp y := by
    rw [hFsq]
    exact (sub_le_sub_left hC₁B _).trans hlow
  obtain ⟨_, hWmBound, _, hFBound⟩ := henergy hA hB opt hχ (Real.exp_nonneg _) hη hχbd
    (fun u hu => fractionalGammaInput_mul_exp_neg_le_one (hθ.trans hθp) hθ hB' hu.1 k hdamp)
    hηbulk hηbdy (fun y hy => (hηhigh y hy).le)
    (mul_nonneg hC₁ (by positivity)) (mul_nonneg hC₂ (by positivity)) hWp hnm' hnp' hlow'
  have hpow : (B ^ (5 / 2 : ℝ)) ^ 2 = B ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB₀']
    norm_num
  have hsqrtB : Real.sqrt B ≤ B ^ 5 := by
    have h : Real.sqrt B ≤ B :=
      Real.sqrt_le_iff.mpr ⟨hB₀', by nlinarith only [hB₁, mul_nonneg (sub_nonneg.mpr hB₁) hB₀']⟩
    exact h.trans (by
      rw [show B ^ 5 = B * B ^ 4 by ring]
      exact le_mul_of_one_le_right hB₀' (one_le_pow₀ hB₁))
  have hfinal : c₀ * (12 * Real.sqrt B) + C₁ * B ^ 5 + C₂ * B ^ 5 +
      10 * (c₀ * (M_R * B ^ (5 / 2 : ℝ))) ^ 2 ≤ K₀ / 4 * B ^ 5 := by
    rw [mul_pow, mul_pow, hpow]
    dsimp only [K₀]
    have hh := mul_le_mul_of_nonneg_left hsqrtB (show 0 ≤ 12 * c₀ by positivity)
    nlinarith only [hh]
  refine ⟨hWm, ?_, ?_⟩
  · linarith only [hWmBound, hfinal]
  · rw [hFsq] at hFBound
    have hnn : 0 ≤ K₀ / 4 * B ^ 5 := by positivity
    linarith only [hFBound, hfinal, hnn]

run_cmd do
  let result := ``fractional_poisson_energy_from_window
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
