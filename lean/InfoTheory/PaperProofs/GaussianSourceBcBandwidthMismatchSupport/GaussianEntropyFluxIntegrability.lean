import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEntropyRiskFlux
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMonomialMoments

/-! Integrability of the entropy flux and its posterior-risk term. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos pk sqn sqn_nonneg)

/-- A likelihood-weighted test bounded by a fixed polynomial in the input
energy has Gaussian decay in the observation. -/
theorem gaussianDiagonalLikelihood_integral_le_energyEnvelope {d m : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {a L ε : ℝ}
    (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (hL : 0 ≤ L) (hε : 0 < ε) (hε₁ : ε < 1) (hRate : ε / (2 * (1 - ε)) * L < a)
    {γ : Fin d → ℝ} (hγ : ∀ l, γ l ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (Fin d → ℝ) → ℝ,
      (∀ u, 0 ≤ f u) → (∀ u, f u ≤ (1 + sqn u) ^ m) → ∀ y,
      (∫ u, f u * gd 1 (y - diagonalGaussianDrift γ u) ∂μ) ≤ C * exp (-(ε / 2) * sqn y) := by
  let θ := ε / (2 * (1 - ε))
  let R (u : Fin d → ℝ) := (1 + sqn u) ^ m * exp ((θ * L) * sqn u)
  have hR₀ (u : Fin d → ℝ) : 0 ≤ R u :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (sqn_nonneg u)) m) (exp_pos _).le
  have hR : Integrable R μ := integrable_one_add_sqn_pow_mul_exp hExp hRate m
  let C := exp (pk d 1) * ∫ u, R u ∂μ
  refine ⟨C, mul_nonneg (exp_pos _).le (integral_nonneg hR₀), ?_⟩
  intro f hF₀ hF y
  let D := diagonalGaussianDrift γ
  let V := exp (pk d 1) * exp (-(ε / 2) * sqn y)
  have hV₀ : 0 ≤ V := by dsimp only [V]; positivity
  have hθ : 0 ≤ θ := div_nonneg hε.le (mul_nonneg (by norm_num) (sub_nonneg.mpr hε₁.le))
  have hDrift (u : Fin d → ℝ) := diagonalGaussianDrift_sq_le hL hγ u
  calc
    _ ≤ ∫ u, V * R u ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (hF₀ u) (gd_pos zero_lt_one _).le)
        (hR.const_mul V) (ae_of_all _ fun u => ?_)
      have hExpLe : exp (θ * sqn (D u)) ≤ exp ((θ * L) * sqn u) :=
        exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hDrift u) hθ)
      have hK := (gaussianLikelihood_le_exp_envelope hε.le hε₁ y (D u)).trans
        (mul_le_mul_of_nonneg_left hExpLe hV₀)
      exact (mul_le_mul (hF u) hK (gd_pos zero_lt_one _).le
        (pow_nonneg (add_nonneg zero_le_one (sqn_nonneg u)) m)).trans_eq (by dsimp [R]; ring)
    _ = _ := by rw [integral_const_mul]; dsimp only [C, V]; ring

/-- At any fixed positive selected gain, the entropy flux and the
likelihood-weighted posterior risk term are both integrable in the output. -/
theorem gaussianDiagonalEntropyFlux_and_risk_integrable {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ l : Fin d, MemLp (fun u : Fin d → ℝ => u l) 2 μ) {a : ℝ}
    (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i : Fin d) (hi : 0 < γ i) :
    Integrable (fun y => diagonalGaussianEntropyFlux μ γ y i) ∧
      Integrable (fun y => diagonalGaussianEntropyRiskExpression μ γ y i) := by
  let D := diagonalGaussianDrift γ
  let P := gaussianObservationEvidence μ D 1
  let Q := gaussianObservationPosterior μ D 1
  let M (y : Fin d → ℝ) := ∫ u, u i ∂Q y
  let N (y : Fin d → ℝ) := ∫ u, u i * gd 1 (y - D u) ∂μ
  let g := sqrt (γ i)
  let L := ∑ j, |γ j|
  let ε := a / (a + L + 1)
  let θ := ε / (2 * (1 - ε))
  let K := 1 + |pk d 1| + ∫ u, sqn (D u) ∂μ
  have hg : 0 < g := sqrt_pos.mpr hi
  have hD := diagonalGaussianDrift_measurable γ
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hγ (j : Fin d) : γ j ≤ L :=
    (le_abs_self _).trans (Finset.single_le_sum (fun l _ => abs_nonneg (γ l)) (Finset.mem_univ j))
  have hDen : 0 < a + L + 1 := by positivity
  have hε : 0 < ε := div_pos ha hDen
  have hε₁ : ε < 1 := (div_lt_one hDen).mpr (by linarith)
  have hRate : θ * L < a := by
    have hGap : 0 < 1 - ε := sub_pos.mpr hε₁
    have hOne : 1 - ε = (L + 1) / (a + L + 1) := by
      apply (eq_div_iff hDen.ne').mpr
      dsimp only [ε]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hDen.ne']
      ring
    have hBound : θ * L ≤ a / 2 := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hGap)]
      calc
        ε * L ≤ ε * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = (a / 2) * (2 * (1 - ε)) := by
          rw [hOne]
          dsimp only [ε]
          ring
    exact hBound.trans_lt (by linarith)
  have hD₂ : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (sqrt (γ j))).integrable_sq
  have hK₀ : 0 ≤ K := by
    have hInt : 0 ≤ ∫ u, sqn (D u) ∂μ := integral_nonneg (fun u => sqn_nonneg _)
    dsimp only [K]
    positivity
  obtain ⟨C, hC, hBound⟩ := gaussianDiagonalLikelihood_integral_le_energyEnvelope (m := 1)
    μ hExp hL hε hε₁ hRate hγ
  let B (y : Fin d → ℝ) := C * exp (-(ε / 2) * sqn y)
  have hAbs (y : Fin d → ℝ) : |y i| ≤ 1 + sqn y := by
    have hCoord : y i ^ 2 ≤ sqn y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    nlinarith only [sq_nonneg (|y i| - 1 / 2), sq_abs (y i), hCoord]
  have hN (y : Fin d → ℝ) : |N y| ≤ B y := by
    refine abs_integral_le_integral_abs.trans ?_
    simp_rw [abs_mul, abs_of_nonneg (gd_pos zero_lt_one _).le]
    exact hBound (fun u => |u i|) (fun _ => abs_nonneg _) (fun u => by simpa only [pow_one] using hAbs u) y
  have hTilt (y : Fin d → ℝ) : M y = N y / P y :=
    gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one (fun u => u i) y
  have hp (y : Fin d → ℝ) : 0 < P y := gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y
  have hSquare (y : Fin d → ℝ) : P y * (M y) ^ 2 ≤ B y := by
    rw [hTilt]
    have hEq : P y * (N y / P y) ^ 2 = N y ^ 2 / P y := by field_simp [(hp y).ne']
    rw [hEq]
    have hJ := gaussianObservation_mean_square_le_weighted_second μ hD hD₂ zero_lt_one
      (measurable_pi_apply i) (hCoord i).integrable_sq y
    exact hJ.trans (hBound (fun u => u i ^ 2) (fun _ => sq_nonneg _) (fun u => by
      simp only [pow_one]
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)) y)
  have hPM (y : Fin d → ℝ) : P y * M y = N y := by
    rw [hTilt, mul_comm, div_mul_cancel₀ _ (hp y).ne']
  have hNmeas : Measurable N := measurable_diagonalGaussian_likelihoodMoment μ γ
    ((measurable_pi_apply i).comp measurable_snd)
  have hpmeas : Measurable P := gaussianObservationEvidence_measurable μ hD 1
  have hMmeas : Measurable M := by
    change Measurable (fun y => M y)
    simp_rw [hTilt]
    exact hNmeas.div hpmeas
  have hBint (r : ℝ) : Integrable (fun y => (r + sqn y) * B y) := by
    have hExpY : Integrable (fun y : Fin d → ℝ => exp (-(ε / 4) * sqn y)) :=
      integrable_exp_neg_mul_sqn (show 0 < ε / 4 by positivity)
    have hY₀ : Integrable (fun y : Fin d → ℝ => exp (-(ε / 2) * sqn y)) :=
      integrable_exp_neg_mul_sqn (show 0 < ε / 2 by positivity)
    have hY₁ : Integrable (fun y : Fin d → ℝ => sqn y * exp (-(ε / 2) * sqn y)) := by
      simpa only [pow_one] using integrable_sqn_pow_mul_exp hExpY (by linarith : -(ε / 2) < -(ε / 4)) 1
    have h := ((hY₀.const_mul r).add hY₁).const_mul C
    refine h.congr (ae_of_all _ fun y => ?_)
    change C * (r * exp (-(ε / 2) * sqn y) + sqn y * exp (-(ε / 2) * sqn y)) =
      (r + sqn y) * B y
    dsimp only [B]
    ring
  constructor
  · have hMeas : Measurable (fun y => diagonalGaussianEntropyFlux μ γ y i) :=
      hNmeas.mul (measurable_const.add (measurable_log.comp hpmeas))
    refine (hBint K).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    change ‖N y * (1 + log (P y))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, mul_comm (K + sqn y)]
    have hLog := gaussianObservation_abs_logEvidence_le μ hD hD₂ y
    have hAbsLog : |1 + log (P y)| ≤ K + sqn y := by
      have h := (abs_add_le (1 : ℝ) (log (P y))).trans (add_le_add_right hLog (|1| : ℝ))
      rw [abs_one] at h
      dsimp only [K]
      linarith only [h]
    exact mul_le_mul (hN y) hAbsLog (abs_nonneg _) (by dsimp only [B]; positivity)
  · have hMeas : Measurable (fun y => diagonalGaussianEntropyRiskExpression μ γ y i) :=
      ((hpmeas.mul hMmeas).mul ((measurable_pi_apply i).sub (hMmeas.const_mul g))).div_const _
    refine ((hBint (1 + g)).div_const (2 * g)).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    change ‖P y * M y * (y i - g * M y) / (2 * g)‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * g)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hAlgebra : P y * M y * (y i - g * M y) = N y * y i - g * (P y * (M y) ^ 2) := by
      rw [← hPM y]
      ring
    rw [hAlgebra]
    refine (show |N y * y i - g * (P y * (M y) ^ 2)| ≤
      |N y * y i| + |g * (P y * (M y) ^ 2)| by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (N y * y i) (-(g * (P y * (M y) ^ 2)))).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hg.le (mul_nonneg (hp y).le (sq_nonneg _)))]
    have hB₀ : 0 ≤ B y := by dsimp only [B]; positivity
    calc
      _ ≤ B y * (1 + sqn y) + g * B y :=
        add_le_add (mul_le_mul (hN y) (hAbs y) (abs_nonneg _) hB₀)
          (mul_le_mul_of_nonneg_left (hSquare y) hg.le)
      _ = _ := by ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
