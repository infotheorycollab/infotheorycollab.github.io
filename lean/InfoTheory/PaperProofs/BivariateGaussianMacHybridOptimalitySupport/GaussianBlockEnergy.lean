import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSourceLaw

/-! Second moments of the Gaussian blocks and their linear observations. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem macLinear_inner_integral {n : ℕ} (coeff : Fin 4 → ℝ) (v : MacBlock n) :
    ∫ z : MacLatents n, ⟪v, macLinear coeff z⟫_ℝ ∂macLatentLaw n = 0 := by
  have hCoordinate (i : Fin 4) :
      ∫ z : MacLatents n, ⟪v, z i⟫_ℝ ∂macLatentLaw n = 0 := by
    have h := integral_comp_eval (μ := fun _ : Fin 4 => stdGaussian (MacBlock n))
      (i := i) (f := fun z => ⟪v, z⟫_ℝ) (by fun_prop)
    exact h.trans (integral_strongDual_stdGaussian (innerSL ℝ v))
  simp only [macLinear_apply, inner_sum, real_inner_smul_right]
  rw [integral_finsetSum]
  · simp [integral_const_mul, hCoordinate]
  · intro i _
    have hInt := ((IsGaussian.hasGaussianLaw_id (μ := stdGaussian (MacBlock n))).map
      (innerSL ℝ v)).integrable
    exact ((macLatentCoordinate_preserving n i).integrable_comp_of_integrable hInt).const_mul _

theorem macLinear_integral_norm_sq {n : ℕ} (coeff : Fin 4 → ℝ) :
    ∫ z : MacLatents n, ‖macLinear coeff z‖ ^ 2 ∂macLatentLaw n =
      (n : ℝ) * ∑ i, coeff i ^ 2 := by
  let coordinate (i : Fin n) : MacLatents n → ℝ := fun z => macLinear coeff z i
  have hBasis (i : Fin n) : coordinate i =
      fun z => ⟪EuclideanSpace.basisFun (Fin n) ℝ i, macLinear coeff z⟫_ℝ := by
    funext z
    exact (EuclideanSpace.basisFun_inner (Fin n) ℝ _ _).symm
  have hMem (i : Fin n) : MemLp (coordinate i) 2 (macLatentLaw n) := by
    rw [hBasis]
    exact ((macLinear_gaussian (n := n) coeff).map
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i))).memLp_two
  have hEach (i : Fin n) :
      ∫ z : MacLatents n, coordinate i z ^ 2 ∂macLatentLaw n = ∑ j, coeff j ^ 2 := by
    rw [hBasis]
    let v := EuclideanSpace.basisFun (Fin n) ℝ i
    have hCov := covariance_eq_sub (hMem i) (hMem i)
    rw [hBasis i] at hCov
    change cov[fun z => ⟪v, macLinear coeff z⟫_ℝ, fun z => ⟪v, macLinear coeff z⟫_ℝ;
      macLatentLaw n] = _ at hCov
    rw [macLinear_covariance] at hCov
    have hUnit : ⟪v, v⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp [v]
    simpa only [hUnit, mul_one, pow_two, Pi.mul_apply, macLinear_inner_integral,
      mul_zero, sub_zero] using hCov.symm
  simp only [EuclideanSpace.real_norm_sq_eq]
  change ∫ z, ∑ i, coordinate i z ^ 2 ∂macLatentLaw n = _
  rw [integral_finsetSum _ (fun i _ => (hMem i).integrable_sq)]
  simp [hEach, nsmul_eq_mul]

theorem macLinear_average_energy {n : ℕ} (hn : 0 < n) (coeff : Fin 4 → ℝ) :
    (∫⁻ z : MacLatents n, ENNReal.ofReal (‖macLinear coeff z‖ ^ 2) ∂macLatentLaw n) /
      (n : ℝ≥0∞) = ENNReal.ofReal (∑ i, coeff i ^ 2) := by
  have hIntegrable : Integrable (fun z => ‖macLinear (n := n) coeff z‖ ^ 2) (macLatentLaw n) := by
    have h := (macLinear_gaussian (n := n) coeff).memLp_two.norm
    exact h.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable (Eventually.of_forall fun _ => sq_nonneg _),
    macLinear_integral_norm_sq]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
  congr 1
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
