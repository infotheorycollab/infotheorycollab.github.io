import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalHalfPlaneRateIdentity

/-! Quantitative boundary bounds for the actual geometric rate formulas. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Any fixed linear combination of the canonical first-moment rate
sums is bounded by inverse inward distance. -/
theorem canonicalHalfPlaneRateSum_le_inv_re {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (w : Fin s → ℂ) (i : Fin s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, z ∈ RightHalfPlane →
      ‖canonicalHalfPlaneRateSum M d w i z‖ ≤ B / z.re := by
  choose B hB hBound using fun j =>
    exists_norm_geometricLaplaceSeries_le_inv_re hd (M.potential i - M.potential j)
  refine ⟨d * ∑ j, ‖w j‖ * B j, mul_nonneg hd.le (Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (hB j)), fun z hz => ?_⟩
  rw [canonicalHalfPlaneRateSum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  rw [mul_div_assoc, Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ hd.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hBound j z hz) (norm_nonneg _)

/-- Inverse inward-distance growth of the derivative yields a locally
uniform logarithmic bound at every finite imaginary coordinate. -/
theorem norm_le_log_of_horizontal_deriv_bound_uniform {F F' : ℂ → ℂ} {B : ℝ}
    (hDeriv : ∀ w, w ∈ RightHalfPlane → HasDerivAt F (F' w) w)
    (hCont : ContinuousOn F' RightHalfPlane)
    (hB : ∀ w, w ∈ RightHalfPlane → ‖F' w‖ ≤ B / w.re) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → |z.im| ≤ R →
      ‖F z‖ ≤ C + B * (-Real.log z.re) := by
  let path := fun t : ℝ => (1 : ℂ) + (t : ℂ) * I
  have hPath : Continuous path := by dsimp only [path]; fun_prop
  have hRe (t : ℝ) : (path t).re = 1 := by simp [path, Complex.add_re, Complex.mul_re]
  have hF : Continuous (fun t : ℝ => ‖F (path t)‖) := by
    apply Continuous.norm
    rw [continuous_iff_continuousAt]
    intro t
    exact (hDeriv _ (by change 0 < (path t).re; rw [hRe]; exact zero_lt_one)).continuousAt.comp hPath.continuousAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc : IsCompact (Icc (-R) R)).image hF).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun z hx hx₁ hy => ?_⟩
  have hEval : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
  have h := norm_le_log_of_horizontal_deriv_bound hDeriv hCont hB hx hx₁ z.im
  rw [hEval] at h
  exact h.trans
    (add_le_add_left ((hC ⟨z.im, abs_le.mp hy, rfl⟩).trans (le_max_left _ _)) _)

/-- The printed length derivative has logarithmic growth near every
bounded portion of the boundary. -/
theorem canonicalHalfPlaneDepth_deriv_log_bound {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i : Fin s) (R : ℝ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → |z.im| ≤ R →
      ‖deriv (canonicalHalfPlaneDepth M d i) z‖ ≤ C + B * (-Real.log z.re) := by
  let F := deriv (canonicalHalfPlaneDepth M d i)
  have hDeriv (z : ℂ) (hz : z ∈ RightHalfPlane) : HasDerivAt F (deriv F z) z :=
    (hasDerivAt_deriv_canonicalHalfPlaneDepth M hd i hz).differentiableAt.hasDerivAt
  obtain ⟨B, hB, hBound⟩ := canonicalHalfPlaneRateSum_le_inv_re M hd (fun j => (M.alphaWeight j : ℂ)) i
  have hD : DifferentiableOn ℂ (deriv F) RightHalfPlane := by
    refine (differentiableOn_canonicalHalfPlaneRateSum M hd (fun j => (M.alphaWeight j : ℂ)) i).congr ?_
    exact fun z hz => deriv2_canonicalHalfPlaneDepth M hd i hz
  obtain ⟨C, hC, hLog⟩ := norm_le_log_of_horizontal_deriv_bound_uniform hDeriv hD.continuousOn
    (fun z hz => by rw [show deriv F z = _ from deriv2_canonicalHalfPlaneDepth M hd i hz]; exact hBound z hz) R
  exact ⟨B, C, hB, hC, hLog⟩

/-- Each printed mark derivative has logarithmic growth near every
bounded portion of the boundary. -/
theorem canonicalHalfPlaneMark_deriv_log_bound {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i j : Fin s) (R : ℝ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → |z.im| ≤ R →
      ‖deriv (canonicalHalfPlaneMark M d i j) z‖ ≤ C + B * (-Real.log z.re) := by
  let F := deriv (canonicalHalfPlaneMark M d i j)
  have hDeriv (z : ℂ) (hz : z ∈ RightHalfPlane) : HasDerivAt F (deriv F z) z :=
    (hasDerivAt_deriv_canonicalHalfPlaneMark M hd i j hz).differentiableAt.hasDerivAt
  obtain ⟨B, hB, hBound⟩ := canonicalHalfPlaneRateSum_le_inv_re M hd (fun l => (M.betaWeight l j : ℂ)) i
  have hD : DifferentiableOn ℂ (deriv F) RightHalfPlane := by
    refine (differentiableOn_canonicalHalfPlaneRateSum M hd (fun l => (M.betaWeight l j : ℂ)) i).congr ?_
    exact fun z hz => deriv2_canonicalHalfPlaneMark M hd i j hz
  obtain ⟨C, hC, hLog⟩ := norm_le_log_of_horizontal_deriv_bound_uniform hDeriv hD.continuousOn
    (fun z hz => by rw [show deriv F z = _ from deriv2_canonicalHalfPlaneMark M hd i j hz]; exact hBound z hz) R
  exact ⟨B, C, hB, hC, hLog⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
