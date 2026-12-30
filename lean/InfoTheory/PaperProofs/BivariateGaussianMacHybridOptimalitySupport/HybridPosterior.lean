import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridObservationLaw

/-! The conditional covariance given the actual hybrid receiver observations. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private def hybridObservationMix (d₁ d₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; d₁, d₂, 1]

/-- Add the digital terms back to the third observation to obtain (U_1,U_2,Y). -/
def hybridReceivedRows (ρ q₁ q₂ g₁ g₂ d₁ d₂ : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  hybridObservationMix d₁ d₂ * hybridObservationRows ρ q₁ q₂ g₁ g₂

private theorem gaussianReadouts_mul {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    (M : Matrix i j ℝ) (N : Matrix j k ℝ) :
    gaussianReadouts (M * N) = fun z => M *ᵥ gaussianReadouts N z := by
  funext z
  rw [gaussianReadouts_eq_mulVec, gaussianReadouts_eq_mulVec, mulVec_mulVec]

private theorem comap_readouts_mul_le {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    (M : Matrix i j ℝ) (N : Matrix j k ℝ) :
    MeasurableSpace.comap (gaussianReadouts (M * N)) inferInstance ≤
      MeasurableSpace.comap (gaussianReadouts N) inferInstance := by
  rw [gaussianReadouts_mul]
  have hRaw : @Measurable (EuclideanSpace ℝ k) (j → ℝ)
      (MeasurableSpace.comap (gaussianReadouts N) inferInstance) inferInstance (gaussianReadouts N) :=
    Measurable.of_comap_le le_rfl
  have hMul : Measurable (fun x : j → ℝ => M *ᵥ x) :=
    Measurable.of_eval fun r =>
      Finset.measurable_sum _ fun c _ => measurable_const.mul (measurable_pi_apply c)
  exact (hMul.comp hRaw).comap_le

theorem hybrid_observation_comap (ρ q₁ q₂ g₁ g₂ d₁ d₂ : ℝ) :
    MeasurableSpace.comap (gaussianReadouts (hybridReceivedRows ρ q₁ q₂ g₁ g₂ d₁ d₂))
        inferInstance =
      MeasurableSpace.comap (gaussianReadouts (hybridObservationRows ρ q₁ q₂ g₁ g₂))
        inferInstance := by
  let N := hybridObservationRows ρ q₁ q₂ g₁ g₂
  have hInverse : hybridObservationMix (-d₁) (-d₂) * hybridObservationMix d₁ d₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hybridObservationMix, Matrix.mul_apply, Fin.sum_univ_three]
  apply le_antisymm
  · exact comap_readouts_mul_le (hybridObservationMix d₁ d₂) N
  · have h := comap_readouts_mul_le (hybridObservationMix (-d₁) (-d₂))
      (hybridReceivedRows ρ q₁ q₂ g₁ g₂ d₁ d₂)
    simpa only [hybridReceivedRows, ← Matrix.mul_assoc, hInverse, Matrix.one_mul] using h

/-- The posterior covariance in sum and difference coordinates. -/
theorem hybrid_mode_posterior {ρ p q₁ q₂ g₁ g₂ d₁ d₂ : ℝ}
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) (hh : hybridThreshold ρ ≤ p)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hK₁ : q₁ + g₁^2 = K₀ ρ p)
    (hK₂ : q₂ + g₂^2 = K₀ ρ p) (hg : g₁ * g₂ = γ ρ p) (i j : Fin 2) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let m := MeasurableSpace.comap
      (gaussianReadouts (hybridReceivedRows ρ q₁ q₂ g₁ g₂ d₁ d₂)) inferInstance
    let X := gaussianReadouts (hybridModeRows ρ)
    let R (r : Fin 2) := fun z => X z r - μ[fun z => X z r | m] z
    μ[R i * R j | m] =ᵐ[μ] fun _ => Matrix.diagonal ![a ρ / u ρ p, b ρ / tStar ρ p] i j := by
  let V := Matrix.diagonal ![a ρ / u ρ p, b ρ / tStar ρ p]
  let O := hybridObservationRows ρ q₁ q₂ g₁ g₂
  let K := V * (hybridDesign q₁ q₂ g₁ g₂)ᵀ
  have h := hybrid_observation_residual_gram h₀ h₁ hp hh hq₁ hq₂ hK₁ hK₂ hg
  have hOrthogonal : (hybridModeRows ρ - K * O) * Oᵀ = 0 := h.1
  have hGram : (hybridModeRows ρ - K * O) * (hybridModeRows ρ - K * O)ᵀ = V := h.2
  have hPosterior := gaussian_posterior_covariance (hybridModeRows ρ) O K hOrthogonal i j
  dsimp only at hPosterior ⊢
  rw [hybrid_observation_comap]
  simpa only [hGram, V] using hPosterior

/-- The mean squared reconstruction error of either source component. -/
theorem hybrid_source_posterior_distortion {ρ p q₁ q₂ g₁ g₂ d₁ d₂ : ℝ}
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) (hh : hybridThreshold ρ ≤ p)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hK₁ : q₁ + g₁^2 = K₀ ρ p)
    (hK₂ : q₂ + g₂^2 = K₀ ρ p) (hg : g₁ * g₂ = γ ρ p) (i : Fin 2) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let m := MeasurableSpace.comap
      (gaussianReadouts (hybridReceivedRows ρ q₁ q₂ g₁ g₂ d₁ d₂)) inferInstance
    let S := gaussianReadouts (modeRotation * hybridModeRows ρ)
    (∫ z, (S z i - μ[fun z => S z i | m] z) ^ 2 ∂μ) = F ρ p (tStar ρ p) := by
  let V := Matrix.diagonal ![a ρ / u ρ p, b ρ / tStar ρ p]
  let O := hybridObservationRows ρ q₁ q₂ g₁ g₂
  let K := V * (hybridDesign q₁ q₂ g₁ g₂)ᵀ
  let R := hybridModeRows ρ - K * O
  have h := hybrid_observation_residual_gram h₀ h₁ hp hh hq₁ hq₂ hK₁ hK₂ hg
  have hResidual : modeRotation * hybridModeRows ρ - (modeRotation * K) * O =
      modeRotation * R := by
    simp [R, Matrix.mul_sub, Matrix.mul_assoc]
  have hOrthogonal : (modeRotation * hybridModeRows ρ - (modeRotation * K) * O) * Oᵀ = 0 := by
    rw [hResidual, Matrix.mul_assoc, show R * Oᵀ = 0 from h.1, Matrix.mul_zero]
  have hGram : (modeRotation * R) * (modeRotation * R)ᵀ = modeRotation * V * modeRotationᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc modeRotation R,
      show R * Rᵀ = V from h.2]
  have hPosterior := gaussian_posterior_covariance (modeRotation * hybridModeRows ρ)
    O (modeRotation * K) hOrthogonal i i
  dsimp only at hPosterior ⊢
  rw [hybrid_observation_comap]
  have hIntegral := integral_congr_ae hPosterior
  have hm := (gaussianReadouts_measurable O).comap_le
  rw [integral_condExp hm, hResidual, hGram] at hIntegral
  obtain ⟨hInv, hDist, _⟩ := posterior_matrix_identities h₀ h₁ hp hh hK₁ hK₂ hg
  rw [hInv] at hDist
  simpa [pow_two, V, hDist i] using hIntegral

private theorem hybrid_half_trace_eq_value {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ ≤ p) :
    (a ρ / u ρ p + b ρ / tStar ρ p) / 2 = F ρ p (tStar ρ p) := by
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hu : 0 < u ρ p := by unfold u C; positivity
  have ht := (outer_value_high h₀ h₁ hp hh).1
  have hInterior : tStar ρ p = C ρ p / (ρ + u ρ p) := by
    unfold tStar at ht ⊢
    exact max_eq_right ((lt_max_iff.mp ht).resolve_left (lt_irrefl _)).le
  have hRel : C ρ p - ρ * tStar ρ p = u ρ p * tStar ρ p := by
    rw [hInterior]
    field_simp [(add_pos h₀ hu).ne']
    ring
  have ht₀ : tStar ρ p ≠ 0 := (zero_lt_one.trans ht).ne'
  have hCancel : a ρ * tStar ρ p / (u ρ p * tStar ρ p) = a ρ / u ρ p := by
    field_simp [hu.ne', ht₀]
  rw [F, hRel, hCancel]

/-- The posterior covariance, each terminal's distortion, and the determinant
identity in the manuscript's posterior lemma. -/
theorem hybrid_posterior_lemma {ρ p q₁ q₂ g₁ g₂ d₁ d₂ : ℝ}
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 < p) (hBand : 2 < b ρ * u ρ p)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hK₁ : q₁ + g₁^2 = K₀ ρ p)
    (hK₂ : q₂ + g₂^2 = K₀ ρ p) (hg : g₁ * g₂ = γ ρ p)
    (_hCommon : g₁ + d₁ * Real.sqrt q₁ = g₂ + d₂ * Real.sqrt q₂) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let m := MeasurableSpace.comap
      (gaussianReadouts (hybridReceivedRows ρ q₁ q₂ g₁ g₂ d₁ d₂)) inferInstance
    let G := gaussianReadouts (hybridModeRows ρ)
    let R (i : Fin 2) := fun z => G z i - μ[fun z => G z i | m] z
    let S := gaussianReadouts (modeRotation * hybridModeRows ρ)
    (∀ i j, μ[R i * R j | m] =ᵐ[μ] fun _ => Matrix.diagonal ![a ρ / u ρ p, b ρ / tStar ρ p] i j) ∧
    (∀ i, (∫ z, (S z i - μ[fun z => S z i | m] z) ^ 2 ∂μ) =
      (a ρ / u ρ p + b ρ / tStar ρ p) / 2) ∧
    (a ρ / u ρ p + b ρ / tStar ρ p) / 2 = F ρ p (tStar ρ p) ∧
    a ρ * b ρ * (posteriorPrecision ρ q₁ q₂ g₁ g₂).det = u ρ p * tStar ρ p := by
  dsimp only
  have hh := ((hybrid_branch_threshold h₀ h₁ hp.le).2.mpr hBand).le
  have hTrace := hybrid_half_trace_eq_value h₀ h₁ hp.le hh
  exact ⟨hybrid_mode_posterior h₀ h₁ hp.le hh hq₁.le hq₂.le hK₁ hK₂ hg,
    fun i => (hybrid_source_posterior_distortion h₀ h₁ hp.le hh hq₁.le hq₂.le hK₁ hK₂ hg i).trans
      hTrace.symm,
    hTrace, (posterior_matrix_identities h₀ h₁ hp.le hh hK₁ hK₂ hg).2.2⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
