import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorPolynomial
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorProductMoment
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.PosteriorPolynomialBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodEnvelope

/-! Local Gaussian domination for arbitrary likelihood-weighted posterior polynomials. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real MvPolynomial

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos pk sqn sqn_nonneg)

private def gaussianPosteriorVariable_degree {d : ℕ} : GaussianPosteriorVariable d → ℕ
  | .moment r => ∑ i, r i
  | _ => 0

/-- On a bounded amplitude box, every likelihood-weighted posterior
polynomial has one common integrable envelope in the observed vector. -/
theorem gaussianAmplitudeWeightedPolynomial_integrable_envelope {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) :
    ∃ B : (Fin d → ℝ) → ℝ, Integrable B ∧ ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ L) →
      ∀ y, |gaussianAmplitudeWeightedPolynomial μ p c y| ≤ B y := by
  obtain ⟨t, C, hC, m, hPoly⟩ := exists_gaussianPosteriorPolynomial_abs_le p
  let M := ∑ v ∈ t, gaussianPosteriorVariable_degree v
  let ε := a / (a + L ^ 2 + 1)
  let θ := ε / (2 * (1 - ε))
  let J := ∫ u, (1 + sqn u) ^ (M * m) * exp ((θ * L ^ 2) * sqn u) ∂μ
  have hDen : 0 < a + L ^ 2 + 1 := by positivity
  have hε : 0 < ε := div_pos ha hDen
  have hε₁ : ε < 1 := (div_lt_one hDen).mpr (by nlinarith only [sq_nonneg L])
  have hGap : 0 < 1 - ε := sub_pos.mpr hε₁
  have hθ : 0 ≤ θ := div_nonneg hε.le (mul_pos (by norm_num) hGap).le
  have hRate : θ * L ^ 2 < a := by
    have hOne : 1 - ε = (L ^ 2 + 1) / (a + L ^ 2 + 1) := by
      apply (eq_div_iff hDen.ne').mpr
      dsimp only [ε]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hDen.ne']
      ring
    have hBound : θ * L ^ 2 ≤ a / 2 := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hGap)]
      calc
        ε * L ^ 2 ≤ ε * (L ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = (a / 2) * (2 * (1 - ε)) := by
          rw [hOne]
          dsimp only [ε]
          ring
    exact hBound.trans_lt (by linarith)
  have hPrior : Integrable (fun u => (1 + sqn u) ^ (M * m) *
      exp ((θ * L ^ 2) * sqn u)) μ := integrable_one_add_sqn_pow_mul_exp hExp hRate (M * m)
  have hObs : Integrable (fun y : Fin d → ℝ => (1 + sqn y) ^ m * exp (-(ε / 2) * sqn y)) :=
    integrable_one_add_sqn_pow_mul_exp (integrable_exp_neg_mul_sqn (show 0 < ε / 4 by positivity))
      (show -(ε / 2) < -(ε / 4) by linarith) m
  refine ⟨fun y => (C * (L + 3) ^ m * exp (pk d 1) * J) * ((1 + sqn y) ^ m * exp (-(ε / 2) * sqn y)),
    hObs.const_mul _, ?_⟩
  intro c hc y
  let D := amplitudeGaussianDrift c
  let P := gaussianObservationEvidence μ D 1 y
  let Q := gaussianObservationPosterior μ D 1 y
  let T := (L + 3) * (1 + sqn y)
  let F (u : Fin d → ℝ) := T * (1 + sqn u) ^ M
  have hD : Measurable D := amplitudeGaussianDrift_measurable c
  have hD₂ : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (c j)).integrable_sq
  have hP : 0 < P := gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y
  letI : IsProbabilityMeasure Q := gaussianObservationPosterior_isProbability μ hD hD₂ zero_lt_one y
  have hT₁ : 1 ≤ T := by
    refine (show 1 ≤ L + 3 by linarith).trans ?_
    exact le_mul_of_one_le_right (by linarith) (by linarith only [sqn_nonneg y])
  have hF₁ (u : Fin d → ℝ) : 1 ≤ F u :=
    hT₁.trans (le_mul_of_one_le_right (zero_le_one.trans hT₁)
      (one_le_pow₀ (by linarith only [sqn_nonneg u])))
  have hInt (r : ℕ) : Integrable (fun u : Fin d → ℝ => (1 + sqn u) ^ r) μ := by
    simpa only [zero_mul, exp_zero, mul_one] using integrable_one_add_sqn_pow_mul_exp hExp ha r
  have hF : Integrable F μ := (hInt M).const_mul T
  have hFm : Integrable (fun u => F u ^ m) μ := by
    simpa only [F, mul_pow, pow_mul] using (hInt (M * m)).const_mul (T ^ m)
  have hQF : Integrable F Q := gaussianObservationPosterior_integrable μ hD hD₂ zero_lt_one hF y
  let B := ∫ u, F u ∂Q
  have hB : 1 ≤ B := by
    simpa [B] using integral_mono (integrable_const (1 : ℝ)) hQF hF₁
  have hVar (v : GaussianPosteriorVariable d) (hv : v ∈ t) :
      |gaussianAmplitudePolynomialInput μ c y v| ≤ B := by
    cases v with
    | amplitude i =>
      have hFamp (u : Fin d → ℝ) : |c i| ≤ F u :=
        (hc i).trans ((show L ≤ L + 3 by linarith).trans
          ((le_mul_of_one_le_right (by linarith : 0 ≤ L + 3) (by linarith only [sqn_nonneg y])).trans
            (le_mul_of_one_le_right (zero_le_one.trans hT₁)
              (one_le_pow₀ (by linarith only [sqn_nonneg u])))))
      simpa [B, gaussianAmplitudePolynomialInput] using integral_mono (integrable_const (|c i|)) hQF hFamp
    | observation i =>
      have hCoord : y i ^ 2 ≤ sqn y :=
        Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      have hAbs : |y i| ≤ 1 + sqn y := by
        nlinarith only [sq_nonneg (|y i| - 1 / 2), sq_abs (y i), hCoord]
      have hFobs (u : Fin d → ℝ) : |y i| ≤ F u :=
        hAbs.trans ((le_mul_of_one_le_left (by linarith only [sqn_nonneg y] : 0 ≤ 1 + sqn y)
          (by linarith : 1 ≤ L + 3)).trans (le_mul_of_one_le_right (zero_le_one.trans hT₁)
            (one_le_pow₀ (by linarith only [sqn_nonneg u]))))
      simpa [B, gaussianAmplitudePolynomialInput] using integral_mono (integrable_const (|y i|)) hQF hFobs
    | moment r =>
      have hDeg : (∑ i, r i) ≤ M := by
        change gaussianPosteriorVariable_degree (.moment r) ≤ M
        exact Finset.single_le_sum (fun v _ => Nat.zero_le (gaussianPosteriorVariable_degree v)) hv
      have hr := gaussianObservationPosterior_integrable μ hD hD₂ zero_lt_one
        (gaussianInputMonomial_integrable ha hExp r) y
      refine abs_integral_le_integral_abs.trans (integral_mono hr.abs hQF (fun u => ?_))
      refine (gaussianInputMonomial_abs_le r u).trans
        ((pow_le_pow_right₀ (by linarith only [sqn_nonneg u]) hDeg).trans ?_)
      exact le_mul_of_one_le_left (pow_nonneg (add_nonneg zero_le_one (sqn_nonneg u)) M) hT₁
  have hPB := gaussianObservation_weightedPosteriorProduct_le μ hD hD₂ y
    (fun _ : Fin m => F) F (fun _ => hF) hF hFm (fun u => (zero_le_one.trans (hF₁ u)))
    (fun _ u => (abs_of_nonneg (zero_le_one.trans (hF₁ u))).le)
  have hPB' : P * B ^ m ≤ ∫ u, F u ^ m * gd 1 (y - D u) ∂μ := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hPB
    change |P * B ^ m| ≤ _ at hPB
    rwa [abs_of_nonneg (mul_nonneg hP.le (pow_nonneg (zero_le_one.trans hB) m))] at hPB
  have hDrift (u : Fin d → ℝ) : sqn (D u) ≤ L ^ 2 * sqn u := by
    unfold sqn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (c i * u i) ^ 2 ≤ L ^ 2 * u i ^ 2
    rw [mul_pow, ← sq_abs (c i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (sq_nonneg _)
  let V := T ^ m * exp (pk d 1) * exp (-(ε / 2) * sqn y)
  have hBound (u : Fin d → ℝ) : F u ^ m * gd 1 (y - D u) ≤
      V * ((1 + sqn u) ^ (M * m) * exp ((θ * L ^ 2) * sqn u)) := by
    have hExpLe := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hDrift u) hθ)
    have hK := (gaussianLikelihood_le_exp_envelope hε.le hε₁ y (D u)).trans
      (mul_le_mul_of_nonneg_left hExpLe (by positivity))
    refine (mul_le_mul_of_nonneg_left hK (pow_nonneg (zero_le_one.trans (hF₁ u)) _)).trans_eq ?_
    dsimp only [V, F]
    rw [mul_pow, ← pow_mul, mul_assoc θ]
    <;> ring
  have hIntBound : (∫ u, F u ^ m * gd 1 (y - D u) ∂μ) ≤ V * J := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg
      (ae_of_all _ fun u => mul_nonneg (pow_nonneg (zero_le_one.trans (hF₁ u)) _) (gd_pos zero_lt_one _).le)
      (hPrior.const_mul V) (ae_of_all _ hBound)
  unfold gaussianAmplitudeWeightedPolynomial
  change |P * eval (gaussianAmplitudePolynomialInput μ c y) p| ≤ _
  rw [abs_mul, abs_of_pos hP]
  calc
    _ ≤ P * (C * B ^ m) := mul_le_mul_of_nonneg_left (hPoly _ _ hB hVar) hP.le
    _ = C * (P * B ^ m) := by ring
    _ ≤ C * (V * J) := mul_le_mul_of_nonneg_left (hPB'.trans hIntBound) hC
    _ = _ := by dsimp only [V, T]; rw [mul_pow]; ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
