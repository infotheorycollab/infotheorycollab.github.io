import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalGradient
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalRegularityTransfer

/-! First-order smoothness directly from the covariance-square derivative. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set ContinuousLinearMap
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The explicit averaged covariance squares make the derivative of the
actual diagonal posterior variance continuous at positive gains. -/
theorem dualSnrDiagonal_expectedVariance_contDiffOn_one {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) (j : Fin (k + n)) :
    ContDiffOn ℝ 1 (fun γ => ∫ sample, dualSnrDiagonalCovariance code γ sample j j ∂dualSnrMeasure code)
      {γ | ∀ i, 0 < γ i} := by
  let E := Fin (k + n) → ℝ
  let V (γ : E) := ∫ sample, dualSnrDiagonalCovariance code γ sample j j ∂dualSnrMeasure code
  let D (γ : E) : E →L[ℝ] ℝ := ∑ i : Fin (k + n),
    (-(∫ sample, (dualSnrDiagonalCovariance code γ sample j i) ^ 2 ∂dualSnrMeasure code)) •
      (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)
  let ν := code.prob.map (dualSnrDiagonalInput code)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (l : Fin (k + n)) : MemLp (fun u : E => u l) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code l)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  intro γ hγ
  let L := (∑ i, |γ i|) + 1
  let S := {v : E | ∀ i, v i ∈ Ioo 0 L}
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hOpen : IsOpen S := by
    have hSet : S = ⋂ i : Fin (k + n), (fun v : E => v i) ⁻¹' Ioo 0 L := by
      ext v
      simp [S]
    rw [hSet]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have hγS : γ ∈ S := by
    intro i
    refine ⟨hγ i, ?_⟩
    have hi : γ i ≤ ∑ j, |γ j| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun l _ => abs_nonneg (γ l)) (Finset.mem_univ i))
    dsimp [L]
    linarith
  have hDer (v : E) (hv : v ∈ S) : HasFDerivAt V (D v) v :=
    hasFDerivAt_dualSnrDiagonal_expectedVariance code hP hN hρ v j (fun i => (hv i).1)
  have hCoefficient (i : Fin (k + n)) : ContinuousOn
      (fun v : E => -(∫ sample, (dualSnrDiagonalCovariance code v sample j i) ^ 2 ∂dualSnrMeasure code)) S := by
    have h := continuousOn_diagonalGaussian_expectedCovarianceSquare ν hPrior ha hL hExp i j
    refine (h.neg.mono (fun v hv i => (hv i).2.le)).congr (fun v _ => ?_)
    exact congrArg Neg.neg (dualSnrDiagonal_integral_covarianceSquare code v i j).symm
  have hCont : ContinuousOn D S := by
    unfold D
    exact continuousOn_finsetSum Finset.univ fun i _ => (hCoefficient i).smul continuousOn_const
  have hC1 : ContDiffOn ℝ 1 V S := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hOpen]
    exact ⟨fun v hv => (hDer v hv).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hCont.congr fun v hv => (hDer v hv).fderiv)⟩
  exact (hC1.contDiffAt (hOpen.mem_nhds hγS)).contDiffWithinAt

/-- The source and channel MMSEs are C¹ in positive SNR from the
first-derivative identities alone. -/
theorem dualSnrMmse_contDiffOn_one {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => dualSnrSourceMmse code p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => dualSnrChannelMmse code p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
  dualSnrMmse_contDiffOn_of_diagonal code hρ
    (dualSnrDiagonal_expectedVariance_contDiffOn_one code hP hN hρ)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
