import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalInformationDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.FiniteGainDifferentiation

/-! The Gaussian information derivative under simultaneous coordinate changes. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set ContinuousLinearMap

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

def diagonalGaussianJointInformation {d : ℕ} (μ : Measure (Fin d → ℝ)) (γ : Fin d → ℝ) : ℝ :=
  let J := gaussianObservationJoint μ (diagonalGaussianDrift γ) 1
  (klDiv J (μ.prod J.snd)).toReal

def diagonalGaussianExpectedVariance {d : ℕ} (μ : Measure (Fin d → ℝ)) (γ : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  let J := gaussianObservationJoint μ (diagonalGaussianDrift γ) 1
  let H := MeasurableSpace.comap (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) inferInstance
  ∫ p, (J[(fun p => (p.1 i) ^ 2) | H] p - (J[(fun p => p.1 i) | H] p) ^ 2) ∂J

/-- The gradient of mutual information in the positive diagonal SNRs
has one half of each expected posterior variance as its component. -/
theorem hasFDerivAt_diagonalGaussianJointInformation {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ i : Fin d, MemLp (fun u : Fin d → ℝ => u i) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => Real.exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (hγ : ∀ i, 0 < γ i) :
    HasFDerivAt (diagonalGaussianJointInformation μ)
      (∑ i : Fin d, (diagonalGaussianExpectedVariance μ γ i / 2) •
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) γ := by
  let L := (∑ i, |γ i|) + 1
  let S := {v : Fin d → ℝ | ∀ i, v i ∈ Ioo 0 L}
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hS : IsOpen S := by
    have hSet : S = ⋂ i : Fin d, (fun v : Fin d → ℝ => v i) ⁻¹' Ioo 0 L := by
      ext v; simp [S]
    rw [hSet]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have hγS : γ ∈ S := by
    intro i
    refine ⟨hγ i, ?_⟩
    have h : γ i ≤ ∑ j, |γ j| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun l _ => abs_nonneg (γ l)) (Finset.mem_univ i))
    dsimp only [L]
    linarith
  refine hasFDerivAt_of_finite_coordinate_derivatives
    (f := diagonalGaussianJointInformation μ)
    (D := fun v i => diagonalGaussianExpectedVariance μ v i / 2)
    hS hγS (fun v hv i => ?_) (fun i => ?_)
  · exact hasDerivAt_diagonalGaussian_jointInformation μ hPrior ha hExp v i (hv i).1
  · have hVar := (continuousOn_diagonalGaussian_expectedVariance μ i hPrior ha hL hExp).div_const 2
    exact hVar.mono (fun v hv j => (hv j).2.le)

/-- Along a differentiable path in the positive SNRs the I–MMSE derivative
pairs the coordinate variances with the instantaneous gain velocities. -/
theorem hasDerivAt_diagonalGaussianJointInformation_along {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ i : Fin d, MemLp (fun u : Fin d → ℝ => u i) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => Real.exp (a * sqn u)) μ)
    {γ : ℝ → Fin d → ℝ} {v : Fin d → ℝ} {r : ℝ}
    (hγ : ∀ i, 0 < γ r i) (hPath : HasDerivAt γ v r) :
    HasDerivAt (fun r' => diagonalGaussianJointInformation μ (γ r'))
      (∑ i : Fin d, (diagonalGaussianExpectedVariance μ (γ r) i / 2) * v i) r := by
  have hGradient := hasFDerivAt_diagonalGaussianJointInformation μ hPrior ha hExp (γ r) hγ
  have h := hGradient.comp_hasDerivAt r hPath
  simpa only [Function.comp_def, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] using h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
