import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceComparison
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceContinuity
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceEndpoints
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceLimit

/-! Pairwise-distance dominance for the true average maximum-likelihood error
of two indexed constellations under unit Gaussian noise. -/

noncomputable section

open Filter MeasureTheory Set Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

/-- **Lemma 3.** Increasing all pairwise distances of an indexed constellation
can only decrease its average maximum-likelihood decoding error under unit
Gaussian noise. The dimensions may differ, and repeated codewords are allowed. -/
theorem lemma3_distance_dominance {L d₁ d₂ : ℕ} (hL : 1 ≤ L)
    (x : Fin L → Fin d₁ → ℝ) (y : Fin L → Fin d₂ → ℝ)
    (hdist : ∀ i j : Fin L, sqDist (x i) (x j) ≤ sqDist (y i) (y j)) :
    PeML y ≤ PeML x := by
  by_cases hDim : 0 < d₁ + d₂
  · have hSoft (β : ℝ) (hβ : 1 < β) :
        (∫ z, gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (x i) z) ∂awgnRefLaw d₁ 1) ≤
          ∫ z, gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (y i) z) ∂awgnRefLaw d₂ 1 := by
      have hβ₀ : 0 < β := zero_lt_one.trans hβ
      have hMono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
        (continuousOn_gaussianCovarianceExpectation hL hβ₀ x y)
        (by
          rw [interior_Icc]
          intro t ht
          exact (hasDerivAt_gaussianCovarianceExpectation_interior hL hβ₀ x y
            ht.1 ht.2).differentiableAt.differentiableWithinAt)
        (by
          rw [interior_Icc]
          intro t ht
          exact gaussianCovarianceExpectation_deriv_nonneg hL hDim hβ x y hdist ht.1 ht.2)
      have h01 : (0 : ℝ) ≤ 1 := zero_le_one
      simpa only [gaussianCovarianceExpectation_zero, gaussianCovarianceExpectation_one] using
        hMono (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) h01
    have hSuccess := le_of_tendsto_of_tendsto
      (tendsto_awgn_smooth_likelihood_expectation hL x)
      (tendsto_awgn_smooth_likelihood_expectation hL y)
      ((eventually_gt_atTop (1 : ℝ)).mono fun β hβ => hSoft β hβ)
    have hLPos : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h := (mul_le_mul_iff_right₀ hLPos).mp hSuccess
    linarith
  · have hd₁ : d₁ = 0 := by omega
    have hd₂ : d₂ = 0 := by omega
    subst d₁
    subst d₂
    have hxy : x = y := by
      funext i j
      exact Fin.elim0 j
    rw [hxy]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
