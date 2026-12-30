import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.FiniteGainDifferentiation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianConcreteMmseDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceSquareContinuity

/-! The full gain derivative of the expected diagonal posterior variance. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set ContinuousLinearMap
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Each gain derivative of the actual posterior variance is the negative
expected covariance square, jointly in all positive gains. -/
theorem hasFDerivAt_dualSnrDiagonal_expectedVariance {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (γ : Fin (k + n) → ℝ) (j : Fin (k + n)) (hγ : ∀ i, 0 < γ i) :
    HasFDerivAt
      (fun r => ∫ ω, dualSnrDiagonalCovariance code r ω j j ∂dualSnrMeasure code)
      (∑ i : Fin (k + n),
        (-(∫ ω, (dualSnrDiagonalCovariance code γ ω j i) ^ 2 ∂dualSnrMeasure code)) •
          (ContinuousLinearMap.proj i : (Fin (k + n) → ℝ) →L[ℝ] ℝ)) γ := by
  let E := Fin (k + n) → ℝ
  let ν := code.prob.map (dualSnrDiagonalInput code)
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
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (l : Fin (k + n)) : MemLp (fun u : E => u l) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code l)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  refine hasFDerivAt_of_finite_coordinate_derivatives
    (f := fun v => ∫ ω, dualSnrDiagonalCovariance code v ω j j ∂dualSnrMeasure code)
    (D := fun v i => -(∫ ω, (dualSnrDiagonalCovariance code v ω j i) ^ 2 ∂dualSnrMeasure code))
    hOpen hγS (fun v hv i => ?_) (fun i => ?_)
  · exact hasDerivAt_dualSnrDiagonal_expectedVariance code hP hN hρ v i j (hv i).1
  · have hCont := continuousOn_diagonalGaussian_expectedCovarianceSquare ν hPrior ha hL hExp i j
    refine (hCont.neg.mono (fun v hv i => (hv i).2.le)).congr (fun v _ => ?_)
    exact congrArg Neg.neg (dualSnrDiagonal_integral_covarianceSquare code v i j).symm

/-- The derivative along a simultaneous variation in several gains is the
sum of their covariance squares weighted by the gain velocities. -/
theorem hasDerivAt_dualSnrDiagonal_expectedVariance_along {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) (j : Fin (k + n))
    {γ : ℝ → Fin (k + n) → ℝ} {v : Fin (k + n) → ℝ} {r : ℝ}
    (hγ : ∀ i, 0 < γ r i) (hPath : HasDerivAt γ v r) :
    HasDerivAt
      (fun r' => ∫ ω, dualSnrDiagonalCovariance code (γ r') ω j j ∂dualSnrMeasure code)
      (∑ i : Fin (k + n),
        (-(∫ ω, (dualSnrDiagonalCovariance code (γ r) ω j i) ^ 2 ∂dualSnrMeasure code)) * v i) r := by
  have hGradient := hasFDerivAt_dualSnrDiagonal_expectedVariance code hP hN hρ (γ r) j hγ
  have h := hGradient.comp_hasDerivAt r hPath
  simpa only [Function.comp_def, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] using h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
