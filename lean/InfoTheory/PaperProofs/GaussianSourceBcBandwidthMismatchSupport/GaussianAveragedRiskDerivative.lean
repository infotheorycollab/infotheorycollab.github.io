import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskScoreEnvelope

/-! Differentiation of the averaged posterior mean square in one gain. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd continuous_gd sqn)

theorem measurable_diagonalGaussian_likelihoodMoment {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (γ : Fin d → ℝ)
    {F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hF : Measurable F) :
    Measurable (fun y => ∫ u, F (y, u) * gd 1 (y - diagonalGaussianDrift γ u) ∂μ) := by
  have hK : Measurable (fun x : (Fin d → ℝ) × (Fin d → ℝ) =>
      gd 1 (x.1 - diagonalGaussianDrift γ x.2)) :=
    (continuous_gd (n := d) 1).measurable.comp
      (measurable_fst.sub ((diagonalGaussianDrift_measurable γ).comp measurable_snd))
  exact (hF.mul hK).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_diagonalGaussianWeightedMeanSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (γ : Fin d → ℝ) (j : Fin d) :
    Measurable (diagonalGaussianWeightedMeanSquare μ (fun u => u j) γ) := by
  have hU := (measurable_pi_apply j).comp
    (measurable_snd : Measurable (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _))
  exact ((measurable_diagonalGaussian_likelihoodMoment μ γ hU).pow_const 2).div
    (gaussianObservationEvidence_measurable μ (diagonalGaussianDrift_measurable γ) 1)

private theorem measurable_diagonalGaussianWeightedMeanSquare_score {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (γ : Fin d → ℝ) (i j : Fin d)
    (hD₂ : Integrable (fun u => sqn (diagonalGaussianDrift γ u)) μ) :
    Measurable (fun y => diagonalGaussianWeightedMeanSquare_score μ γ y i j) := by
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1
  let q := gaussianObservationPosterior μ D 1
  let X := (Fin d → ℝ) × (Fin d → ℝ)
  let f (x : X) := x.2 j
  let g (x : X) := diagonalGaussianScore γ x.1 x.2 i
  have hD : Measurable D := diagonalGaussianDrift_measurable γ
  have hp : Measurable p := gaussianObservationEvidence_measurable μ hD 1
  have hf : Measurable f := (measurable_pi_apply j).comp measurable_snd
  have hg : Measurable g := by
    have hO := (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : X → _))
    have hU := (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : X → _))
    have hM := ((measurable_pi_apply i).comp hD).comp (measurable_snd : Measurable (Prod.snd : X → _))
    exact ((hO.sub hM).mul hU).div_const _
  have hQ (F : X → ℝ) (hF : Measurable F) :
      Measurable (fun y => ∫ u, F (y, u) ∂q y) := by
    have hTilt (y : Fin d → ℝ) := gaussianObservationPosterior_integral_eq_ratio μ
      hD hD₂ zero_lt_one (fun u => F (y, u)) y
    have hEq : (fun y => ∫ u, F (y, u) ∂q y) =
        fun y => (∫ u, F (y, u) * gd 1 (y - D u) ∂μ) / p y :=
      funext hTilt
    rw [hEq]
    exact (measurable_diagonalGaussian_likelihoodMoment μ γ hF).div hp
  have hm := hQ f hf
  have hfg := hQ (f * g) (hf.mul hg)
  have hG := hQ g hg
  exact hp.mul (((hm.const_mul 2).mul hfg).sub ((hm.pow_const 2).mul hG))

/-- The averaged squared posterior mean has the integrated likelihood-score
derivative. All prior inputs for the exchange follow from their finite second
moments and a quadratic exponential moment. -/
theorem hasDerivAt_diagonalGaussian_averagedMeanSquare_score {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i j : Fin d) (hi : 0 < γ i) :
    Integrable (fun y => diagonalGaussianWeightedMeanSquare_score μ γ y i j) ∧
      HasDerivAt
        (fun r => ∫ y, diagonalGaussianWeightedMeanSquare μ (fun u => u j) (Function.update γ i r) y)
        (∫ y, diagonalGaussianWeightedMeanSquare_score μ γ y i j) (γ i) := by
  let L := (∑ l, |γ l|) + 1
  let δ := γ i / 2
  let ε := a / (a + L + 1)
  let F (r : ℝ) := diagonalGaussianWeightedMeanSquare μ (fun u => u j) (Function.update γ i r)
  let F' (r : ℝ) (y : Fin d → ℝ) :=
    diagonalGaussianWeightedMeanSquare_score μ (Function.update γ i r) y i j
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hHi : δ < γ i := by dsimp only [δ]; linarith
  have hDen : 0 < a + L + 1 := by positivity
  have hε : 0 < ε := div_pos ha hDen
  have hε₁ : ε < 1 := (div_lt_one hDen).2 (by linarith)
  have hRate : ε / (4 * (1 - ε)) * L < a := by
    have hGap : 0 < 1 - ε := sub_pos.mpr hε₁
    have hOne : 1 - ε = (L + 1) / (a + L + 1) := by
      apply (eq_div_iff hDen.ne').mpr
      dsimp only [ε]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hDen.ne']
      ring
    have hBound : ε / (4 * (1 - ε)) * L ≤ a / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hGap)]
      calc
        ε * L ≤ ε * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = (a / 4) * (4 * (1 - ε)) := by
          rw [hOne]
          dsimp only [ε]
          ring
    exact hBound.trans_lt (by linarith)
  have hTotal (l : Fin d) : γ l + 1 ≤ L := by
    have h : |γ l| ≤ ∑ m, |γ m| :=
      Finset.single_le_sum (fun m _ => abs_nonneg (γ m)) (Finset.mem_univ l)
    dsimp only [L]
    linarith only [(le_abs_self (γ l)).trans h]
  have hWindow : Ioo δ (γ i + 1) ∈ 𝓝 (γ i) := Ioo_mem_nhds hHi (by linarith)
  have hD₂ (γ₀ : Fin d → ℝ) : Integrable (fun u => sqn (diagonalGaussianDrift γ₀ u)) μ := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun l _ => ((hPrior l).const_smul (sqrt (γ₀ l))).integrable_sq
  obtain ⟨B, hB, hEnvelope⟩ := diagonalGaussianWeightedMeanSquare_score_le_envelope μ
    hPrior ha hExp hL hδ hε hε₁ hRate i j
  have hArguments {r : ℝ} (hr : r ∈ Ioo δ (γ i + 1)) :
      (∀ l, Function.update γ i r l ≤ L) ∧ δ ≤ Function.update γ i r i := by
    refine ⟨fun l => ?_, by simpa using hr.1.le⟩
    by_cases hl : l = i
    · subst l
      rw [Function.update_self]
      exact hr.2.le.trans (hTotal i)
    · rw [Function.update_of_ne hl]
      linarith only [hTotal l]
  have hMeas (r : ℝ) : AEStronglyMeasurable (F r) volume :=
    (measurable_diagonalGaussianWeightedMeanSquare μ _ j).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' (γ i)) volume :=
    (measurable_diagonalGaussianWeightedMeanSquare_score μ _ i j (hD₂ _)).aestronglyMeasurable
  have hEnv {r : ℝ} (hr : r ∈ Ioo δ (γ i + 1)) (y : Fin d → ℝ) :
      |F' r y| ≤ B y ∧ |F r y| ≤ B y := by
    obtain ⟨hγ, hγi⟩ := hArguments hr
    exact hEnvelope _ hγ hγi y
  have hInit : Integrable (F (γ i)) volume := by
    refine hB.mono' (hMeas _) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (hEnv ⟨hHi, by linarith⟩ y).2
  have hPointwise (r : ℝ) (hr : r ∈ Ioo δ (γ i + 1)) (y : Fin d → ℝ) :
      HasDerivAt (fun s => F s y) (F' r y) r := by
    have hOrd (l : Fin d) : Integrable (fun u => |u l|) μ := by
      simpa only [Real.norm_eq_abs] using ((hPrior l).integrable (by norm_num)).norm
    have hWeighted (l : Fin d) : Integrable (fun u => ‖u j‖ * |u l|) μ := by
      refine ((hPrior j).norm.integrable_mul (hPrior l).norm).congr (ae_of_all _ fun u => ?_)
      exact congrArg (fun x => ‖u j‖ * x) (Real.norm_eq_abs (u l))
    have h := hasDerivAt_diagonalGaussianWeightedMeanSquare μ
      ((hPrior j).integrable (by norm_num)) hOrd hWeighted (Function.update γ i r) y i
      (by simpa using hδ.trans hr.1) (hD₂ _)
    simpa only [F, F', diagonalGaussianWeightedMeanSquare_score, Function.update_self, Function.update_idem]
      using h
  have hAveraged := hasDerivAt_integral_of_dominated_loc_of_deriv_le hWindow
    (Eventually.of_forall hMeas) hInit hF'
    (ae_of_all _ fun y r hr => by simpa only [Real.norm_eq_abs] using (hEnv hr y).1) hB
    (ae_of_all _ fun y r hr => hPointwise r hr y)
  simpa only [F, F', Function.update_eq_self] using hAveraged

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
