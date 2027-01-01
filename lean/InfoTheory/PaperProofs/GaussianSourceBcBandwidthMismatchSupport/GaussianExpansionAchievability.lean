import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzContinuousCodes
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRefinementCode
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRefinementParameters
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRefinementBlocklength
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMaximalError

/-! Operational achievability of the expansion corner. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Systematic analog transmission with digital Wyner--Ziv refinement
achieves the strong user's point-to-point optimum, with each weaker
receiver at its nominal uncoded distortion. -/
theorem gaussianExpansionCorner_achievable {K : ℕ} [NeZero K]
    {P b : ℝ} {N : Fin K → ℝ} (hP : 0 < P) (hN : ∀ j, 0 < N j) (hb : 1 < b) :
    (fun j : Fin K => if j = 0 then p2pLimit P (N 0) b else N j / (P + N j)) ∈
      AchievableRegionK P N b := by
  have hd : 0 < p2pLimit P (N 0) b :=
    Real.rpow_pos_of_pos (by have := div_pos hP (hN 0); positivity) _
  refine ⟨fun j => ?_, fun ε hε => ?_⟩
  · change 0 < (if j = 0 then p2pLimit P (N 0) b else N j / (P + N j))
    split_ifs
    · exact hd
    · exact div_pos (hN j) (add_pos hP (hN j))
  let d := p2pLimit P (N 0) b
  let D := d + ε / 2
  have hD : d < D := by dsimp only [D]; linarith
  obtain ⟨τ, rateS, rateC, hτ, hS, hC, hCap, hMargin, hTest, hApprox⟩ :=
    exists_gaussianRefinement_parameters hP (hN 0) hb hD
  let ν := (N 0 / P).toNNReal
  obtain ⟨B, hB, ks, hWz⟩ := gaussianWz_exists_continuous_codes ν τ hτ hTest hApprox
  let e := ε / (4 * (1 + B^2))
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨rs, hChannel⟩ := awgn_exists_maximalError_codes (hN 0) hP.le hC.le hCap he
  obtain ⟨k, r, hk, hr, hk₀, hr₀, hRatio, hRate⟩ :=
    exists_gaussianRefinement_blocklengths hb hC hMargin hε ks rs
  let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((k : ℝ) * rateS)))
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hSize : (M : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) * rateC) := by
    dsimp only [M]
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le ?_ ((Nat.floor_le (Real.rpow_pos_of_pos (by norm_num) _).le).trans ?_)
    · exact one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg r) hC.le)
    · exact rpow_le_rpow_of_exponent_le (by norm_num) hRate.le
  obtain ⟨C, hPower, hMax⟩ := hChannel r hr M hM hSize
  obtain ⟨enc, dec, hEnc, hDec, hBound, hDist⟩ := hWz k hk
  let reconstruct (z : Fin M × (Fin k → ℝ)) := dec z.1 z.2
  have hReconstruct : Measurable reconstruct := measurable_from_prod_countable_right hDec
  let μ := (awgnNoise k 1).prod (awgnNoise k (N 0))
  let pair (z : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :=
    (z.1 i, (sqrt P * z.1 i + z.2 i) / sqrt P)
  let test (z : Fin k → ℝ × ℝ) :=
    vecNormSq ((fun i => (z i).1) - dec (enc (fun i => (z i).1)) (fun i => (z i).2))
  have hPair : Measurable pair := by dsimp only [pair]; fun_prop
  have hFst : Measurable (fun z : Fin k → ℝ × ℝ => fun i => (z i).1) :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have hSnd : Measurable (fun z : Fin k → ℝ × ℝ => fun i => (z i).2) :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hTestM : Measurable test := by
    exact measurable_vecNormSq.comp (hFst.sub (hReconstruct.comp ((hEnc.comp hFst).prodMk hSnd)))
  have hMap := gaussianWz_physicalAnalogPairLaw k hP (hN 0).le
  change μ.map pair = Measure.pi (fun _ : Fin k => gaussianWzAnalogPairLaw ν) at hMap
  have hActual :
      (∫ z : (Fin k → ℝ) × (Fin k → ℝ),
        vecNormSq (z.1 - reconstruct (enc z.1, (sqrt P)⁻¹ • (sqrt P • z.1 + z.2))) ∂μ) / (k : ℝ) ≤ D := by
    have hPairSnd (z : (Fin k → ℝ) × (Fin k → ℝ)) :
        (fun i => (pair z i).2) = (sqrt P)⁻¹ • (sqrt P • z.1 + z.2) := by
      funext i
      exact div_eq_inv_mul _ _
    have hEq (z : (Fin k → ℝ) × (Fin k → ℝ)) :
        vecNormSq (z.1 - reconstruct (enc z.1, (sqrt P)⁻¹ • (sqrt P • z.1 + z.2))) =
          test (pair z) := by
      unfold test
      rw [hPairSnd]
    simp_rw [hEq]
    rw [← integral_map hPair.aemeasurable hTestM.aestronglyMeasurable, hMap]
    exact hDist
  obtain ⟨code, hStrong, hWeak⟩ := exists_gaussianRefinement_code hk₀ hP hN C hPower
    he.le hB hMax enc hEnc reconstruct hReconstruct hBound hActual
  refine ⟨k, k + r, hk₀, by omega, code, hRatio, fun j => ?_⟩
  by_cases hj : j = 0
  · subst j
    simp only [if_pos rfl]
    have hBudget : 2 * e * (1 + B^2) = ε / 2 := by
      dsimp only [e]
      field_simp [show 1 + B ^ 2 ≠ 0 by positivity]
      <;> ring
    rw [hBudget] at hStrong
    change code.distortion 0 ≤ d + ε
    exact hStrong.trans (by dsimp only [D]; linarith)
  · simp only [if_neg hj, hWeak j hj]
    linarith

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
