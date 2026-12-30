import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSourceModes

/-! Joint independence of the difference mode and the sum/common modes. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem macLinear_dual_covariance_zero {n : ℕ} (coeff other : Fin 4 → ℝ)
    (hOrthogonal : ∑ i, coeff i * other i = 0)
    (L K : StrongDual ℝ (MacBlock n)) :
    cov[L ∘ macLinear coeff, K ∘ macLinear other; macLatentLaw n] = 0 := by
  let v := (InnerProductSpace.toDual ℝ (MacBlock n)).symm L
  let w := (InnerProductSpace.toDual ℝ (MacBlock n)).symm K
  have h := macLinear_covariance (n := n) coeff other v w
  rw [← Finset.sum_mul, hOrthogonal, zero_mul] at h
  simpa [v, w, Function.comp_def] using h

/-- The two covariances with a jointly Gaussian pair suffice for independence of the pair. -/
theorem macLinear_independent_pair {n : ℕ} (coeff second third : Fin 4 → ℝ)
    (hSecond : ∑ i, coeff i * second i = 0)
    (hThird : ∑ i, coeff i * third i = 0) :
    IndepFun (macLinear (n := n) coeff)
      (fun z => (macLinear second z, macLinear third z)) (macLatentLaw n) := by
  let T := (macLinear (n := n) coeff).prod ((macLinear second).prod (macLinear third))
  have hJoint : HasGaussianLaw
      (fun z : MacLatents n => (macLinear coeff z, (macLinear second z, macLinear third z)))
      (macLatentLaw n) := (macLatentCoordinates_gaussian n).map T
  apply hJoint.indepFun_of_covariance_strongDual
  intro L K
  let K₁ := K ∘L ContinuousLinearMap.inl ℝ (MacBlock n) (MacBlock n)
  let K₂ := K ∘L ContinuousLinearMap.inr ℝ (MacBlock n) (MacBlock n)
  have hSplit : K ∘ (fun z : MacLatents n => (macLinear second z, macLinear third z)) =
      K₁ ∘ macLinear second + K₂ ∘ macLinear third := by
    ext
    simp [K₁, K₂, -ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_inl_add_comp_inr]
  rw [hSplit, covariance_add_right
    ((macLinear_gaussian (n := n) coeff).map L).memLp_two
    ((macLinear_gaussian (n := n) second).map K₁).memLp_two
    ((macLinear_gaussian (n := n) third).map K₂).memLp_two,
    macLinear_dual_covariance_zero coeff second hSecond,
    macLinear_dual_covariance_zero coeff third hThird, zero_add]

def macCommonWeights (i : Fin 4) : ℝ := if i = 0 then 1 else 0

theorem macCommon_eq_linear {n : ℕ} (z : MacLatents n) :
    z 0 = macLinear macCommonWeights z := by
  simp [macLinear_apply, macCommonWeights]

theorem macDifferenceMode_independent_sum_common {n : ℕ} (ρ : ℝ) :
    IndepFun (macDifferenceMode (n := n) ρ) (fun z => (macSumMode ρ z, z 0))
      (macLatentLaw n) := by
  have hDiff : macDifferenceMode (n := n) ρ = macLinear (macDifferenceWeights ρ) :=
    funext (macDifferenceMode_eq_linear ρ)
  rw [hDiff]
  simp only [macSumMode_eq_linear]
  have hCommon : (fun z : MacLatents n => (macLinear (macSumWeights ρ) z, z 0)) =
      fun z => (macLinear (macSumWeights ρ) z, macLinear macCommonWeights z) :=
    funext fun z => congrArg (fun c => (macLinear (macSumWeights ρ) z, c)) (macCommon_eq_linear z)
  rw [hCommon]
  apply macLinear_independent_pair
  · simp [macSumWeights, macDifferenceWeights, macSourceWeights, macPrivateIndex,
      Fin.sum_univ_succ]
  · simp [macDifferenceWeights, macSourceWeights, macCommonWeights, Fin.sum_univ_succ]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
