import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianBlockEnergy
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SourceCommonMode
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianObservation

/-! The actual sum and difference marginals as isotropic Gaussian block laws. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open CascadeRateDistortion (gaussianBlock)

private theorem gaussianBlock_charFun {n : ℕ} {v : ℝ} (hv : 0 ≤ v) (x : MacBlock n) :
    charFun (gaussianBlock n v) x = Complex.exp (-((v * ‖x‖ ^ 2 : ℝ) : ℂ) / 2) := by
  unfold gaussianBlock InfoTheory.awgnNoise
  rw [MeasurableEquiv.coe_toLp, charFun_pi]
  have hAt (i : Fin n) :
      charFun (gaussianReal 0 v.toNNReal) (x i) =
        Complex.exp ((-(v * (x i) ^ 2) / 2 : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]
    have hCast : (v.toNNReal : ℂ) = (v : ℂ) := by
      exact_mod_cast (Real.coe_toNNReal v hv)
    rw [hCast]
    push_cast
    ring
  simp_rw [hAt]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum]
  have hSum : (∑ i : Fin n, -(v * (x i) ^ 2) / 2) = -(v * ‖x‖ ^ 2) / 2 := by
    rw [← Finset.sum_div]
    simp_rw [← neg_mul]
    rw [← Finset.mul_sum, neg_mul, EuclideanSpace.real_norm_sq_eq]
    ring
  rw [hSum]
  push_cast <;> ring

theorem macLinear_gaussianBlock {n : ℕ} (coeff : Fin 4 → ℝ) :
    (macLatentLaw n).map (macLinear coeff) = gaussianBlock n (∑ i, coeff i ^ 2) := by
  letI : IsProbabilityMeasure (gaussianBlock n (∑ i, coeff i ^ 2)) := by
    unfold gaussianBlock InfoTheory.awgnNoise
    infer_instance
  apply Measure.ext_of_charFun
  funext w
  have hVar :
      Var[fun z => ⟪w, macLinear coeff z⟫_ℝ; macLatentLaw n] =
        (∑ i, coeff i ^ 2) * ‖w‖ ^ 2 := by
    have hMeas : AEMeasurable (fun z => ⟪w, macLinear coeff z⟫_ℝ) (macLatentLaw n) :=
      ((macLinear_gaussian (n := n) coeff).map (innerSL ℝ w)).aemeasurable
    rw [← covariance_self hMeas, macLinear_covariance, ← Finset.sum_mul, real_inner_self_eq_norm_sq]
    simp only [pow_two]
  rw [(macLinear_gaussian (n := n) coeff).charFun_map_eq w, macLinear_inner_integral, hVar,
    gaussianBlock_charFun (Finset.sum_nonneg fun i _ => sq_nonneg (coeff i))]
  push_cast
  ring_nf

theorem macSumWeights_sq_sum {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (∑ i, macSumWeights ρ i ^ 2) = a ρ := by
  let k := (Real.sqrt (2 : ℝ))⁻¹
  have hk : k ^ 2 = 1 / 2 := by dsimp [k]; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hb : 0 ≤ b ρ := by unfold b; linarith
  calc
    _ = k ^ 2 * (4 * (Real.sqrt ρ) ^ 2 + 2 * (Real.sqrt (b ρ)) ^ 2) := by
      simp [macSumWeights, macSourceWeights, macPrivateIndex, Fin.sum_univ_succ, k] <;> ring_nf <;>
        rw [show ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 from hk] <;> ring
    _ = _ := by rw [hk, Real.sq_sqrt h₀, Real.sq_sqrt hb]; unfold a b; ring

theorem macDifferenceWeights_sq_sum {ρ : ℝ} (h₁ : ρ ≤ 1) :
    (∑ i, macDifferenceWeights ρ i ^ 2) = b ρ := by
  let k := (Real.sqrt (2 : ℝ))⁻¹
  have hk : k ^ 2 = 1 / 2 := by dsimp [k]; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hb : 0 ≤ b ρ := by unfold b; linarith
  calc
    _ = k ^ 2 * (2 * (Real.sqrt (b ρ)) ^ 2) := by
      simp [macDifferenceWeights, macSourceWeights, macPrivateIndex, Fin.sum_univ_succ, k] <;> ring_nf <;>
        rw [show ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 from hk] <;> ring
    _ = _ := by rw [hk, Real.sq_sqrt hb]; ring

theorem macSumMode_gaussianBlock {n : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (macLatentLaw n).map (macSumMode ρ) = gaussianBlock n (a ρ) := by
  rw [show macSumMode (n := n) ρ = macLinear (macSumWeights ρ) from funext (macSumMode_eq_linear ρ),
    macLinear_gaussianBlock, macSumWeights_sq_sum h₀ h₁]

theorem macDifferenceMode_gaussianBlock {n : ℕ} {ρ : ℝ} (h₁ : ρ ≤ 1) :
    (macLatentLaw n).map (macDifferenceMode ρ) = gaussianBlock n (b ρ) := by
  rw [show macDifferenceMode (n := n) ρ = macLinear (macDifferenceWeights ρ) from
    funext (macDifferenceMode_eq_linear ρ), macLinear_gaussianBlock, macDifferenceWeights_sq_sum h₁]

theorem macSumCommon_covariance {n : ℕ} (ρ : ℝ) (v w : MacBlock n) :
    cov[fun z => ⟪v, macSumMode ρ z⟫_ℝ, fun z => ⟪w, z 0⟫_ℝ; macLatentLaw n] =
      Real.sqrt (2 * ρ) * ⟪v, w⟫_ℝ := by
  simp only [macSumMode_eq_linear]
  have hCommon : (fun z : MacLatents n => ⟪w, z 0⟫_ℝ) =
      fun z => ⟪w, macLinear macCommonWeights z⟫_ℝ := by
    funext z
    exact congrArg (fun u => ⟪w, u⟫_ℝ) (macCommon_eq_linear z)
  rw [hCommon, macLinear_covariance, ← Finset.sum_mul]
  congr 1
  have hRoot : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRootNe : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hScale : (Real.sqrt (2 : ℝ))⁻¹ * (Real.sqrt ρ + Real.sqrt ρ) =
      Real.sqrt 2 * Real.sqrt ρ := by
    field_simp [hRootNe]
    nlinarith only [congrArg (fun x : ℝ => x * Real.sqrt ρ) hRoot]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← hScale]
  simp [macSumWeights, macSourceWeights, macCommonWeights]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
