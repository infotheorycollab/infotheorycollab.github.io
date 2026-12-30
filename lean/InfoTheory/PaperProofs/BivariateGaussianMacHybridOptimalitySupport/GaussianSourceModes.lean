import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSourceLaw

/-! Gaussian source covariances and the sum and difference coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

def macSourceWeights (ρ : ℝ) (i : Fin 2) (j : Fin 4) : ℝ :=
  if j = 0 then Real.sqrt ρ else if j = macPrivateIndex i then Real.sqrt (b ρ) else 0

theorem macSource_eq_linear {n : ℕ} (ρ : ℝ) (i : Fin 2) (z : MacLatents n) :
    macSource ρ i z = macLinear (macSourceWeights ρ i) z := by
  fin_cases i <;>
    simp [macSource, macLinear_apply, macSourceWeights, macPrivateIndex, Fin.sum_univ_succ]

theorem macSource_pair_gaussian {n : ℕ} (ρ : ℝ) :
    HasGaussianLaw (fun z : MacLatents n => (macSource ρ 0 z, macSource ρ 1 z))
      (macLatentLaw n) := by
  simp only [macSource_eq_linear]
  exact macLinear_pair_gaussian _ _

theorem macSource_covariance {n : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (i j : Fin 2) (v w : MacBlock n) :
    cov[fun z : MacLatents n => ⟪v, macSource ρ i z⟫_ℝ,
      fun z : MacLatents n => ⟪w, macSource ρ j z⟫_ℝ; macLatentLaw n] =
      (if i = j then 1 else ρ) * ⟪v, w⟫_ℝ := by
  simp only [macSource_eq_linear, macLinear_covariance, ← Finset.sum_mul]
  have hρ := Real.mul_self_sqrt h₀
  have hb := Real.mul_self_sqrt (show 0 ≤ b ρ by unfold b; linarith)
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [macSourceWeights, macPrivateIndex, Fin.sum_univ_succ, hρ, hb] <;> simp [b]

def macSumMode {n : ℕ} (ρ : ℝ) (z : MacLatents n) : MacBlock n :=
  (Real.sqrt 2)⁻¹ • (macSource ρ 0 z + macSource ρ 1 z)

def macDifferenceMode {n : ℕ} (ρ : ℝ) (z : MacLatents n) : MacBlock n :=
  (Real.sqrt 2)⁻¹ • (macSource ρ 0 z - macSource ρ 1 z)

def macSumWeights (ρ : ℝ) (j : Fin 4) : ℝ :=
  (Real.sqrt 2)⁻¹ * (macSourceWeights ρ 0 j + macSourceWeights ρ 1 j)

def macDifferenceWeights (ρ : ℝ) (j : Fin 4) : ℝ :=
  (Real.sqrt 2)⁻¹ * (macSourceWeights ρ 0 j - macSourceWeights ρ 1 j)

theorem macSumMode_eq_linear {n : ℕ} (ρ : ℝ) (z : MacLatents n) :
    macSumMode ρ z = macLinear (macSumWeights ρ) z := by
  simp only [macSumMode, macSource_eq_linear, macLinear_apply, macSumWeights]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, smul_smul]

theorem macDifferenceMode_eq_linear {n : ℕ} (ρ : ℝ) (z : MacLatents n) :
    macDifferenceMode ρ z = macLinear (macDifferenceWeights ρ) z := by
  simp only [macDifferenceMode, macSource_eq_linear, macLinear_apply, macDifferenceWeights]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, smul_smul]

theorem macSourceModes_independent {n : ℕ} (ρ : ℝ) :
    IndepFun (macSumMode (n := n) ρ) (macDifferenceMode ρ) (macLatentLaw n) := by
  have hA : macSumMode (n := n) ρ = macLinear (macSumWeights ρ) :=
    funext (macSumMode_eq_linear ρ)
  have hB : macDifferenceMode (n := n) ρ = macLinear (macDifferenceWeights ρ) :=
    funext (macDifferenceMode_eq_linear ρ)
  rw [hA, hB]
  apply macLinear_independent
  simp [macSumWeights, macDifferenceWeights, macSourceWeights, macPrivateIndex,
    Fin.sum_univ_succ]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
