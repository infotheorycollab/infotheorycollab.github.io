import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovariancePath

/-! Finite contractions of the Gaussian path coefficients. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

private theorem weighted_coefficient_contraction {M n : ℕ} (β : ℝ)
    (d : Fin n → ℝ) (c : Fin M → Fin n → ℝ) (b : Fin M → ℝ) (i : Fin M) :
    (∑ j, d j * (β * c i j + (1 - β) * ∑ k, b k * c k j)) =
      β * innerProd d (c i) + (1 - β) * ∑ k, b k * innerProd d (c k) := by
  unfold innerProd
  calc
    _ = ∑ j, (β * (d j * c i j) + (1 - β) * ∑ k, b k * (d j * c k j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add]
      congr 1
      · ring
      · calc
          d j * ((1 - β) * ∑ k, b k * c k j) =
              (1 - β) * (d j * ∑ k, b k * c k j) := by ring
          _ = _ := by
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
    _ = β * (∑ j, d j * c i j) + (1 - β) * ∑ j, ∑ k, b k * (d j * c k j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

/-- Contracting the Hessian direction with the moving Gaussian coefficient
reduces it to a quadratic form in the difference of the two Gram matrices. -/
theorem gaussianCovarianceDerivative_weighted_contraction {M d₁ d₂ : ℕ}
    (β : ℝ) (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (b : Fin M → ℝ) (i : Fin M) :
    let c := gaussianCovarianceCoefficients x y t
    let d := gaussianCovarianceCoefficientsDeriv x y t
    (∑ j, d i j * (β * c i j + (1 - β) * ∑ k, b k * c k j)) =
      β * ((sqNorm (y i) - sqNorm (x i)) / 2) +
        (1 - β) * ∑ k, b k * ((innerProd (y i) (y k) - innerProd (x i) (x k)) / 2) := by
  dsimp only
  rw [weighted_coefficient_contraction]
  simp_rw [innerProd_gaussianCovarianceCoefficientsDeriv x y ht₀ ht₁, innerProd_self]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
