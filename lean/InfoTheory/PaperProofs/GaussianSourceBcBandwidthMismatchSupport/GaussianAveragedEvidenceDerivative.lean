import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEvidenceEntropyDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEvidenceScoreEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodLogBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianAveragedRiskDerivative

/-! The first differentiation under the Gaussian output entropy integral. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd pk sqn sqn_nonneg)

/-- The integrand for the gain derivative of the expected log evidence. -/
def diagonalGaussianEvidenceEntropy_score {d : ℕ} (μ : Measure (Fin d → ℝ))
    (γ y : Fin d → ℝ) (i : Fin d) : ℝ :=
  let D := diagonalGaussianDrift γ
  let P := gaussianObservationEvidence μ D 1 y
  (∫ u, diagonalGaussianScore γ y u i * gd 1 (y - D u) ∂μ) * (1 + log P)

/-- The expected log evidence can be differentiated in any positive
coordinate, with one integrable envelope on a local SNR interval. -/
theorem hasDerivAt_diagonalGaussian_averagedEvidence_mul_log {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i : Fin d) (hi : 0 < γ i) :
    Integrable (fun y => diagonalGaussianEvidenceEntropy_score μ γ y i) ∧
      HasDerivAt (fun r => ∫ y,
        let p := gaussianObservationEvidence μ (diagonalGaussianDrift (Function.update γ i r)) 1 y
        p * log p)
        (∫ y, diagonalGaussianEvidenceEntropy_score μ γ y i) (γ i) := by
  let L := (∑ j, |γ j|) + 1
  let δ := γ i / 2
  let ε := a / (a + L + 1)
  let S := Ioo δ (γ i + 1)
  let K := 1 + |pk d 1| + L * ∫ u, sqn u ∂μ
  let P' (r : ℝ) := gaussianObservationEvidence μ (diagonalGaussianDrift (Function.update γ i r)) 1
  let F (r : ℝ) (y : Fin d → ℝ) := P' r y * log (P' r y)
  let F' (r : ℝ) (y : Fin d → ℝ) := diagonalGaussianEvidenceEntropy_score μ (Function.update γ i r) y i
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδε : δ < γ i := by dsimp only [δ]; linarith
  have hDen : 0 < a + L + 1 := by positivity
  have hε : 0 < ε := div_pos ha hDen
  have hε₁ : ε < 1 := (div_lt_one hDen).mpr (by linarith)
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
  have hU (j : Fin d) : γ j + 1 ≤ L :=
    add_le_add_left ((le_abs_self _).trans
      (Finset.single_le_sum (fun l _ => abs_nonneg (γ l)) (Finset.mem_univ j))) 1
  have hArgs {r : ℝ} (hr : r ∈ S) :
      (∀ j, Function.update γ i r j ≤ L) ∧ δ ≤ Function.update γ i r i := by
    refine ⟨fun j => ?_, by simpa using hr.1.le⟩
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hr.2.le.trans (hU i)
    · rw [Function.update_of_ne hj]
      linarith only [hU j]
  have hS : S ∈ 𝓝 (γ i) := Ioo_mem_nhds hδε (by linarith)
  have hγS : γ i ∈ S := ⟨hδε, by linarith⟩
  have hM (gains : Fin d → ℝ) : Integrable (fun u => sqn (diagonalGaussianDrift gains u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (sqrt (gains j))).integrable_sq
  have hU₂ : Integrable (fun u : Fin d → ℝ => sqn u) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => (hCoord j).integrable_sq
  have hL₀ : 0 ≤ K := by
    have hInt : 0 ≤ ∫ u, sqn u ∂μ := integral_nonneg (fun u => sqn_nonneg _)
    dsimp only [K]
    positivity
  obtain ⟨C, hC, hEnvelope⟩ := gaussianDiagonalEvidence_score_le_exp_envelope μ hExp hL hδ hε hε₁ hRate i
  let B (y : Fin d → ℝ) := C * ((K + sqn y) * exp (-(ε / 4) * sqn y))
  have hB : Integrable B := by
    have hExpY : Integrable (fun y : Fin d → ℝ => exp (-(ε / 8) * sqn y)) :=
      integrable_exp_neg_mul_sqn (show 0 < ε / 8 by positivity)
    have hY₀ : Integrable (fun y : Fin d → ℝ => exp (-(ε / 4) * sqn y)) :=
      integrable_exp_neg_mul_sqn (show 0 < ε / 4 by positivity)
    have hY₁ : Integrable (fun y : Fin d → ℝ => sqn y * exp (-(ε / 4) * sqn y)) := by
      simpa only [pow_one] using integrable_sqn_pow_mul_exp hExpY (by linarith : -(ε / 4) < -(ε / 8)) 1
    simpa only [B, add_mul, Pi.add_apply] using ((hY₀.const_mul K).add hY₁).const_mul C
  have hLog (r : ℝ) (hr : r ∈ S) (y : Fin d → ℝ) : |log (P' r y)| ≤ K - 1 + sqn y := by
    let c := Function.update γ i r
    have hDrift : (∫ u, sqn (diagonalGaussianDrift c u) ∂μ) ≤ L * ∫ u, sqn u ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hM c) (hU₂.const_mul L) (diagonalGaussianDrift_sq_le hL (hArgs hr).1)
    have h := gaussianObservation_abs_logEvidence_le μ (diagonalGaussianDrift_measurable c) (hM c) y
    change |log (P' r y)| ≤ _ at h
    dsimp only [K]
    linarith only [h, hDrift]
  have hDominated (r : ℝ) (hr : r ∈ S) (y : Fin d → ℝ) :
      ‖F r y‖ ≤ B y ∧ ‖F' r y‖ ≤ B y := by
    obtain ⟨hγ, hγi⟩ := hArgs hr
    obtain ⟨hp, hp'⟩ := hEnvelope _ hγ hγi y
    have hPos := (gaussianObservationEvidence_pos μ (diagonalGaussianDrift_measurable _)
      (hM (Function.update γ i r)) zero_lt_one y).le
    have hK : 0 ≤ K + sqn y := add_nonneg hL₀ (sqn_nonneg _)
    have hEq : (C * exp (-(ε / 4) * sqn y)) * (K + sqn y) = B y := by dsimp only [B]; ring
    constructor
    · unfold F
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPos]
      exact (mul_le_mul hp ((hLog r hr y).trans (by linarith)) (abs_nonneg _) (by positivity)).trans_eq hEq
    · unfold F' diagonalGaussianEvidenceEntropy_score
      rw [Real.norm_eq_abs, abs_mul]
      have hAbs : |1 + log (P' r y)| ≤ K + sqn y := by
        have hh := abs_add_le (1 : ℝ) (log (P' r y))
        rw [abs_one] at hh
        linarith only [hh, hLog r hr y]
      exact (mul_le_mul hp' hAbs (abs_nonneg _) (by positivity)).trans_eq hEq
  have hMeas (r : ℝ) : Measurable (F r) := by
    have hp := gaussianObservationEvidence_measurable μ
      (diagonalGaussianDrift_measurable (Function.update γ i r)) 1
    exact hp.mul (measurable_log.comp hp)
  have hp' : Measurable (F' (γ i)) := by
    let γ₀ := Function.update γ i (γ i)
    let z (p : (Fin d → ℝ) × (Fin d → ℝ)) := diagonalGaussianScore γ₀ p.1 p.2 i
    have hz : Measurable z := by unfold z diagonalGaussianScore diagonalGaussianDrift; fun_prop
    have hp := gaussianObservationEvidence_measurable μ (diagonalGaussianDrift_measurable γ₀) 1
    exact (measurable_diagonalGaussian_likelihoodMoment μ γ₀ hz).mul
      (measurable_const.add (measurable_log.comp hp))
  have hStep (r : ℝ) (hr : r ∈ S) (y : Fin d → ℝ) : HasDerivAt (fun v => F v y) (F' r y) r := by
    have hAbs (j : Fin d) : Integrable (fun u : Fin d → ℝ => |u j|) μ := by
      simpa only [Real.norm_eq_abs] using ((hCoord j).integrable (by norm_num)).norm
    have hPos : 0 < Function.update γ i r i := hδ.trans_le (hArgs hr).2
    have h := hasDerivAt_diagonalGaussianEvidence_mul_log μ hAbs (Function.update γ i r) y i hPos (hM _)
    simpa only [F, F', P', diagonalGaussianEvidenceEntropy_score, Function.update_self, Function.update_idem] using h
  have hInit : Integrable (F (γ i)) := hB.mono' (hMeas _).aestronglyMeasurable
    (ae_of_all _ fun y => (hDominated _ hγS y).1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun r => (hMeas r).aestronglyMeasurable) hInit hp'.aestronglyMeasurable
    (ae_of_all _ fun y r hr => (hDominated r hr y).2) hB (ae_of_all _ fun y r hr => hStep r hr y)
  simpa only [F, F', P', Function.update_eq_self] using h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
