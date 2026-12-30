import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalModel
import Mathlib.Probability.ConditionalExpectation

/-! Gaussian matrices acting on independent standard scalar coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

def gaussianReadouts {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) : EuclideanSpace ℝ k →L[ℝ] (i → ℝ) :=
  .pi fun j => innerSL ℝ (toLp 2 (rows j))

theorem gaussianReadouts_eval {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) (z : EuclideanSpace ℝ k) (j : i) :
    gaussianReadouts rows z j = ∑ l, rows j l * z l := by
  simp [gaussianReadouts, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem gaussianReadouts_eq_mulVec {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) (z : EuclideanSpace ℝ k) :
    gaussianReadouts rows z = rows *ᵥ z.ofLp := by
  funext j
  exact gaussianReadouts_eval rows z j

theorem gaussianReadouts_gaussian {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) :
    HasGaussianLaw (gaussianReadouts rows) (stdGaussian (EuclideanSpace ℝ k)) :=
  IsGaussian.hasGaussianLaw_id.map _

theorem gaussianReadouts_mean {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) (j : i) :
    ∫ z, gaussianReadouts rows z j ∂stdGaussian (EuclideanSpace ℝ k) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ (toLp 2 (rows j)))

theorem gaussianReadouts_covariance {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    (rows : Matrix i k ℝ) (other : Matrix j k ℝ) (a : i) (b : j) :
    cov[fun z => gaussianReadouts rows z a, fun z => gaussianReadouts other z b;
      stdGaussian (EuclideanSpace ℝ k)] = (rows * otherᵀ) a b := by
  change cov[fun z => ⟪toLp 2 (rows a), z⟫_ℝ, fun z => ⟪toLp 2 (other b), z⟫_ℝ;
    stdGaussian (EuclideanSpace ℝ k)] = _
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  simp [dotProduct, mul_comm]

theorem gaussianReadouts_independent {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    (rows : Matrix i k ℝ) (other : Matrix j k ℝ) (h : rows * otherᵀ = 0) :
    IndepFun (gaussianReadouts rows) (gaussianReadouts other)
      (stdGaussian (EuclideanSpace ℝ k)) := by
  have hJoint : HasGaussianLaw (fun z => (gaussianReadouts rows z, gaussianReadouts other z))
      (stdGaussian (EuclideanSpace ℝ k)) :=
    IsGaussian.hasGaussianLaw_id.map ((gaussianReadouts rows).prod (gaussianReadouts other))
  apply hJoint.indepFun_of_covariance_eval
  intro a b
  rw [gaussianReadouts_covariance, h, Matrix.zero_apply]

theorem gaussianReadouts_crossMoment {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    (rows : Matrix i k ℝ) (other : Matrix j k ℝ) (a : i) (b : j) :
    ∫ z, gaussianReadouts rows z a * gaussianReadouts other z b
      ∂stdGaussian (EuclideanSpace ℝ k) = (rows * otherᵀ) a b := by
  have h := covariance_eq_sub
    ((gaussianReadouts_gaussian rows).eval a).memLp_two
    ((gaussianReadouts_gaussian other).eval b).memLp_two
  rw [gaussianReadouts_covariance, gaussianReadouts_mean, gaussianReadouts_mean,
    zero_mul, sub_zero] at h
  exact h.symm

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
