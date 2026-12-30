import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridPosterior

/-! Powers of the actual two Gaussian hybrid encoder inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private def hybridInputRows (ρ c d₁ d₂ : ℝ) : Matrix (Fin 2) (Fin 5) ℝ :=
  let S := modeRotation * hybridModeRows ρ
  !![c * S 0 0, c * S 0 1, d₁, 0, 0;
     c * S 1 0, c * S 1 1, 0, d₂, 0]

private theorem hybridInputRows_diag (ρ c d₁ d₂ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (i : Fin 2) :
    (hybridInputRows ρ c d₁ d₂ * (hybridInputRows ρ c d₁ d₂)ᵀ) i i =
      c ^ 2 + (![d₁, d₂] i) ^ 2 := by
  have hA : 0 ≤ a ρ := by unfold a; positivity
  have hB : 0 ≤ b ρ := by unfold b; linarith
  have hInv : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hA' := Real.sq_sqrt hA
  have hB' := Real.sq_sqrt hB
  fin_cases i <;>
    simp [hybridInputRows, modeRotation, hybridModeRows, Matrix.mul_apply, Fin.sum_univ_succ,
      ← pow_two, mul_pow, hInv, hA', hB'] <;>
    unfold a b <;> ring

private theorem hybrid_input_eq_source_noise (ρ c d₁ d₂ : ℝ) (i : Fin 2)
    (z : EuclideanSpace ℝ (Fin 5)) :
    gaussianReadouts (hybridInputRows ρ c d₁ d₂) z i =
      c * gaussianReadouts (modeRotation * hybridModeRows ρ) z i +
        (![d₁, d₂] i) * z (![2, 3] i) := by
  fin_cases i <;>
    simp [gaussianReadouts_eq_mulVec, Matrix.mulVec, dotProduct, hybridInputRows,
      modeRotation, hybridModeRows, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem hybrid_input_power (ρ c d₁ d₂ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (i : Fin 2) :
    (∫ z : EuclideanSpace ℝ (Fin 5),
      (c * gaussianReadouts (modeRotation * hybridModeRows ρ) z i +
        (![d₁, d₂] i) * z (![2, 3] i)) ^ 2 ∂stdGaussian _) = c ^ 2 + (![d₁, d₂] i) ^ 2 := by
  simp_rw [← hybrid_input_eq_source_noise]
  simp only [pow_two]
  rw [gaussianReadouts_crossMoment]
  simpa only [pow_two] using hybridInputRows_diag ρ c d₁ d₂ hρ hρ₁ i

theorem scheme_actual_input_powers {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let S := gaussianReadouts (modeRotation * hybridModeRows ρ)
    let X (i : Fin 2) := fun z => c ρ p * S z i + (![d₁ ρ p, d₂ ρ p] i) * z (![2, 3] i)
    (∫ z, X 0 z ^ 2 ∂μ) = c ρ p ^ 2 + d₁ ρ p ^ 2 ∧
      (∫ z, X 1 z ^ 2 ∂μ) = c ρ p ^ 2 + d₂ ρ p ^ 2 ∧
      ((∫ z, X 0 z ^ 2 ∂μ) + (∫ z, X 1 z ^ 2 ∂μ)) / 2 = p := by
  intro μ S X
  have hFirst := hybrid_input_power ρ (c ρ p) (d₁ ρ p) (d₂ ρ p) hρ hρ₁ 0
  have hSecond := hybrid_input_power ρ (c ρ p) (d₁ ρ p) (d₂ ρ p) hρ hρ₁ 1
  change (∫ z, X 0 z ^ 2 ∂μ) = c ρ p ^ 2 + d₁ ρ p ^ 2 at hFirst
  change (∫ z, X 1 z ^ 2 ∂μ) = c ρ p ^ 2 + d₂ ρ p ^ 2 at hSecond
  exact ⟨hFirst, hSecond, by rw [hFirst, hSecond]; exact scheme_average_power hρ hρ₁ hp hh⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
