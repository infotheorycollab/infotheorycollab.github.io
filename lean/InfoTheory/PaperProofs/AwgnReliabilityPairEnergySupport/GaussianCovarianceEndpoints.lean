import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceDerivative
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianMaximumLikelihood

/-! The endpoints of the covariance path are the actual likelihood scores of
the two indexed constellations. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

private def gaussianConcatenation (d₁ d₂ : ℕ) :
    ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ᵐ (Fin (d₁ + d₂) → ℝ) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d₁ + d₂) => ℝ) finSumFinEquiv)

private theorem measurePreserving_gaussianConcatenation (d₁ d₂ : ℕ) :
    MeasurePreserving (gaussianConcatenation d₁ d₂) ((awgnRefLaw d₁ 1).prod (awgnRefLaw d₂ 1))
      (awgnRefLaw (d₁ + d₂) 1) := by
  have hSplit := measurePreserving_sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => gaussianReal 0 1)
  have hReindex := measurePreserving_piCongrLeft (fun _ : Fin (d₁ + d₂) => gaussianReal 0 1)
    finSumFinEquiv
  simpa only [gaussianConcatenation, MeasurableEquiv.coe_trans, awgnRefLaw, Real.toNNReal_one] using
    hReindex.comp hSplit.symm

private theorem gaussianConcatenation_eq_append {d₁ d₂ : ℕ}
    (z : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
    gaussianConcatenation d₁ d₂ z = Fin.append z.1 z.2 := by
  funext j
  refine Fin.addCases (motive := fun j => gaussianConcatenation d₁ d₂ z j = Fin.append z.1 z.2 j)
    ?_ ?_ j
  · intro k
    rw [Fin.append_left]
    dsimp only [gaussianConcatenation, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi]
    simp [Equiv.piCongrLeft_apply, Equiv.sumPiEquivProdPi_symm_apply]
  · intro k
    rw [Fin.append_right]
    dsimp only [gaussianConcatenation, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi]
    simp [Equiv.piCongrLeft_apply, Equiv.sumPiEquivProdPi_symm_apply]

private theorem awgnBlockLLR_one_eq_innerProd {d : ℕ} (x z : Fin d → ℝ) :
    awgnBlockLLR 1 1 x z = innerProd x z - sqNorm x / 2 := by
  simp only [awgnBlockLLR, InfoTheory.PaperProofs.AwgnZeroRateConverse.letterLLR_eq,
    innerProd, sqNorm, Finset.sum_sub_distrib, Finset.sum_div]

theorem gaussianCovarianceScores_zero {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    (z₁ : Fin d₁ → ℝ) (z₂ : Fin d₂ → ℝ) (i : Fin M) :
    gaussianCovarianceScores x y 0 (Fin.append z₁ z₂) i = awgnBlockLLR 1 1 (x i) z₁ := by
  rw [awgnBlockLLR_one_eq_innerProd]
  simp only [gaussianCovarianceScores, gaussianAffineScores, gaussianCovarianceOffset,
    gaussianCovarianceCoefficients, innerProd, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, sub_zero, Real.sqrt_zero, Real.sqrt_one, one_mul,
    zero_mul, add_zero, Finset.sum_const_zero]
  ring

theorem gaussianCovarianceScores_one {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    (z₁ : Fin d₁ → ℝ) (z₂ : Fin d₂ → ℝ) (i : Fin M) :
    gaussianCovarianceScores x y 1 (Fin.append z₁ z₂) i = awgnBlockLLR 1 1 (y i) z₂ := by
  rw [awgnBlockLLR_one_eq_innerProd]
  simp only [gaussianCovarianceScores, gaussianAffineScores, gaussianCovarianceOffset,
    gaussianCovarianceCoefficients, innerProd, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Fin.append_left, Fin.append_right, sub_self, Real.sqrt_zero, Real.sqrt_one, one_mul,
    zero_mul, zero_add, Finset.sum_const_zero]
  ring

theorem gaussianCovarianceExpectation_zero {M d₁ d₂ : ℕ}
    (β : ℝ) (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) :
    (∫ z, gaussianSoftMax β (gaussianCovarianceScores x y 0 z) ∂awgnRefLaw (d₁ + d₂) 1) =
      ∫ z, gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (x i) z) ∂awgnRefLaw d₁ 1 := by
  rw [← (measurePreserving_gaussianConcatenation d₁ d₂).integral_comp']
  have h (z : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
      gaussianCovarianceScores x y 0 (gaussianConcatenation d₁ d₂ z) =
        fun i => awgnBlockLLR 1 1 (x i) z.1 := by
    rw [gaussianConcatenation_eq_append]
    exact funext (gaussianCovarianceScores_zero x y z.1 z.2)
  simp_rw [h]
  simpa using integral_prod_mul (μ := awgnRefLaw d₁ 1) (ν := awgnRefLaw d₂ 1)
    (fun z => gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (x i) z)) (fun _ => (1 : ℝ))

theorem gaussianCovarianceExpectation_one {M d₁ d₂ : ℕ}
    (β : ℝ) (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) :
    (∫ z, gaussianSoftMax β (gaussianCovarianceScores x y 1 z) ∂awgnRefLaw (d₁ + d₂) 1) =
      ∫ z, gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (y i) z) ∂awgnRefLaw d₂ 1 := by
  rw [← (measurePreserving_gaussianConcatenation d₁ d₂).integral_comp']
  have h (z : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :
      gaussianCovarianceScores x y 1 (gaussianConcatenation d₁ d₂ z) =
        fun i => awgnBlockLLR 1 1 (y i) z.2 := by
    rw [gaussianConcatenation_eq_append]
    exact funext (gaussianCovarianceScores_one x y z.1 z.2)
  simp_rw [h]
  simpa using integral_prod_mul (μ := awgnRefLaw d₁ 1) (ν := awgnRefLaw d₂ 1)
    (fun _ => (1 : ℝ)) (fun z => gaussianSoftMax β (fun i => awgnBlockLLR 1 1 (y i) z))

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
