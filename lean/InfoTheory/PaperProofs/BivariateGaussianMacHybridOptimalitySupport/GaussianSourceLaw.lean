import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalModel

/-! The source and noise are linear observations of four independent Gaussian blocks. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- Apply the same linear combination to the four latent blocks in each coordinate. -/
def macLinear {n : ℕ} (coeff : Fin 4 → ℝ) : MacLatents n →L[ℝ] MacBlock n :=
  ∑ i, coeff i • ContinuousLinearMap.proj i

theorem macLinear_apply {n : ℕ} (coeff : Fin 4 → ℝ) (w : MacLatents n) :
    macLinear coeff w = ∑ i, coeff i • w i := by
  simp [macLinear]

theorem macLinear_gaussian {n : ℕ} (coeff : Fin 4 → ℝ) :
    HasGaussianLaw (macLinear (n := n) coeff) (macLatentLaw n) :=
  (macLatentCoordinates_gaussian n).map (macLinear coeff)

theorem macLinear_pair_gaussian {n : ℕ} (coeff other : Fin 4 → ℝ) :
    HasGaussianLaw (fun w : MacLatents n => (macLinear coeff w, macLinear other w))
      (macLatentLaw n) :=
  (macLatentCoordinates_gaussian n).map ((macLinear coeff).prod (macLinear other))

private theorem macLatent_inner_memLp {n : ℕ} (i : Fin 4) (v : MacBlock n) :
    MemLp (fun w : MacLatents n => ⟪v, w i⟫_ℝ) 2 (macLatentLaw n) := by
  exact ((IsGaussian.hasGaussianLaw_id (μ := stdGaussian (MacBlock n))).map
    (innerSL ℝ v)).memLp_two.comp_measurePreserving (macLatentCoordinate_preserving n i)

private theorem macLatent_inner_covariance {n : ℕ} (i j : Fin 4) (v w : MacBlock n) :
    cov[fun z : MacLatents n => ⟪v, z i⟫_ℝ, fun z : MacLatents n => ⟪w, z j⟫_ℝ;
      macLatentLaw n] = if i = j then ⟪v, w⟫_ℝ else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rw [← covariance_map_fun (Z := fun z : MacLatents n => z i)
      (by fun_prop) (by fun_prop) (measurable_pi_apply i).aemeasurable,
      (macLatentCoordinate_preserving n i).map_eq,
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, innerSL_apply_apply]
  · simp only [hij, ite_false]
    exact (((macLatentCoordinates_independent n).indepFun hij).comp (by fun_prop)
      (by fun_prop)).covariance_eq_zero (macLatent_inner_memLp i v) (macLatent_inner_memLp j w)

theorem macLinear_covariance {n : ℕ} (coeff other : Fin 4 → ℝ) (v w : MacBlock n) :
    cov[fun z : MacLatents n => ⟪v, macLinear coeff z⟫_ℝ,
      fun z : MacLatents n => ⟪w, macLinear other z⟫_ℝ; macLatentLaw n] =
      ∑ i, coeff i * other i * ⟪v, w⟫_ℝ := by
  simp only [macLinear_apply, inner_sum, real_inner_smul_right]
  rw [covariance_fun_sum_fun_sum
    (fun i => (macLatent_inner_memLp i v).const_mul (coeff i))
    (fun j => (macLatent_inner_memLp j w).const_mul (other j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, macLatent_inner_covariance]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ j, other j * (coeff i * (if i = j then ⟪v, w⟫_ℝ else 0)) =
        ∑ j : Fin 4, if i = j then coeff i * other j * ⟪v, w⟫_ℝ else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    _ = coeff i * other i * ⟪v, w⟫_ℝ := by simp

theorem macLinear_independent {n : ℕ} (coeff other : Fin 4 → ℝ)
    (hOrthogonal : ∑ i, coeff i * other i = 0) :
    IndepFun (macLinear (n := n) coeff) (macLinear other) (macLatentLaw n) := by
  apply (macLinear_pair_gaussian (n := n) coeff other).indepFun_of_covariance_inner
  intro v w
  rw [macLinear_covariance, ← Finset.sum_mul, hOrthogonal, zero_mul]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
