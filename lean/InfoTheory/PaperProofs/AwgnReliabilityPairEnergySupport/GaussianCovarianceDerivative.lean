import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovariancePath
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceSteps
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating the smooth likelihood expectation on the covariance path. -/

noncomputable section

open Finset Filter MeasureTheory Set Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

private theorem hasDerivAt_gaussianSoftMax_of_scores {M : ℕ} (hM : 1 ≤ M)
    {β : ℝ} (hβ : 0 < β) (w : ℝ → Fin M → ℝ) (dw : Fin M → ℝ) (t : ℝ)
    (hScore : ∀ i, HasDerivAt (fun s => w s i) (dw i) t) :
    HasDerivAt (fun s => gaussianSoftMax β (w s))
      (gaussianSoftMax β (w t) * gaussianSoftMaxMean β (w t) dw) t := by
  have hZ := gaussianScoreMass_pos hM β (w t)
  have hSum : HasDerivAt (fun s => ∑ i, Real.exp (β * w s i))
      (β * ∑ i, Real.exp (β * w t i) * dw i) t := by
    convert HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((hScore i).const_mul β).exp) using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold gaussianSoftMax gaussianSoftMaxMean
  convert hSum.rpow_const (p := 1 / β) (Or.inl hZ.ne') using 1
  rw [Real.rpow_sub_one hZ.ne']
  field_simp [hβ.ne', hZ.ne']

/-- The affine Gaussian scores on the interpolation path. -/
def gaussianCovarianceScores {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) (t : ℝ)
    (z : Fin (d₁ + d₂) → ℝ) : Fin M → ℝ :=
  gaussianAffineScores (gaussianCovarianceOffset x y t) (gaussianCovarianceCoefficients x y t) z

/-- The derivative of each score along the interpolation, at fixed noise. -/
def gaussianCovarianceScoresDeriv {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) (t : ℝ)
    (z : Fin (d₁ + d₂) → ℝ) : Fin M → ℝ :=
  gaussianAffineScores (fun i => -(sqNorm (y i) - sqNorm (x i)) / 2)
    (gaussianCovarianceCoefficientsDeriv x y t) z

theorem hasDerivAt_gaussianCovarianceScores {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (z : Fin (d₁ + d₂) → ℝ) (i : Fin M) :
    HasDerivAt (fun s => gaussianCovarianceScores x y s z i)
      (gaussianCovarianceScoresDeriv x y t z i) t := by
  unfold gaussianCovarianceScores gaussianCovarianceScoresDeriv gaussianAffineScores innerProd
  exact (hasDerivAt_gaussianCovarianceOffset x y t i).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_gaussianCovarianceCoefficients x y ht₀ ht₁ i j).mul_const (z j))

private theorem continuous_gaussianAffineScores_coordinate {M n : ℕ}
    (offset : Fin M → ℝ) (coeff : Fin M → Fin n → ℝ) (i : Fin M) :
    Continuous (fun z => gaussianAffineScores offset coeff z i) := by
  change Continuous (fun z : Fin n → ℝ => offset i + ∑ j, coeff i j * z j)
  have hTerm (j : Fin n) : Continuous (fun z : Fin n → ℝ => coeff i j * z j) :=
    continuous_const.mul (continuous_apply j)
  exact continuous_const.add (continuous_finsetSum Finset.univ fun j _ => hTerm j)

private theorem continuous_gaussianSoftMax_of_scores {M : ℕ} {Ω : Type*} [TopologicalSpace Ω]
    {β : ℝ} (hβ : 0 < β) {w : Ω → Fin M → ℝ} (hW : ∀ i, Continuous (fun z => w z i)) :
    Continuous (fun z => gaussianSoftMax β (w z)) :=
  (continuous_finsetSum Finset.univ fun i _ =>
    Real.continuous_exp.comp (continuous_const.mul (hW i))).rpow_const
      (fun _ => Or.inr (by positivity))

private theorem continuous_gaussianSoftMaxMean_of_scores {M : ℕ} {Ω : Type*} [TopologicalSpace Ω]
    (hM : 1 ≤ M) (β : ℝ) {w v : Ω → Fin M → ℝ}
    (hW : ∀ i, Continuous (fun z => w z i)) (hV : ∀ i, Continuous (fun z => v z i)) :
    Continuous (fun z => gaussianSoftMaxMean β (w z) (v z)) := by
  have hExp (i : Fin M) : Continuous (fun z => Real.exp (β * w z i)) :=
    Real.continuous_exp.comp (continuous_const.mul (hW i))
  exact (continuous_finsetSum Finset.univ fun i _ => (hExp i).mul (hV i)).div
    (continuous_finsetSum Finset.univ fun i _ => hExp i)
    (fun z => (gaussianScoreMass_pos hM β (w z)).ne')

/-- Differentiation of the smooth likelihood expectation under an integrable
local bound on the pointwise derivatives of the covariance path. -/
theorem hasDerivAt_gaussianCovarianceExpectation {M d₁ d₂ : ℕ}
    (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t) (hInterior : U ⊆ Ioo 0 1)
    (bound : (Fin (d₁ + d₂) → ℝ) → ℝ)
    (hBoundInt : Integrable bound (awgnRefLaw (d₁ + d₂) 1))
    (hValueInt : Integrable (fun z => gaussianSoftMax β (gaussianCovarianceScores x y t z))
      (awgnRefLaw (d₁ + d₂) 1))
    (hBound : ∀ᵐ z ∂awgnRefLaw (d₁ + d₂) 1, ∀ s ∈ U,
      ‖gaussianSoftMax β (gaussianCovarianceScores x y s z) *
        gaussianSoftMaxMean β (gaussianCovarianceScores x y s z)
          (gaussianCovarianceScoresDeriv x y s z)‖ ≤ bound z) :
    HasDerivAt (fun s => ∫ z, gaussianSoftMax β (gaussianCovarianceScores x y s z)
        ∂awgnRefLaw (d₁ + d₂) 1)
      (∫ z, gaussianSoftMax β (gaussianCovarianceScores x y t z) *
        gaussianSoftMaxMean β (gaussianCovarianceScores x y t z)
          (gaussianCovarianceScoresDeriv x y t z) ∂awgnRefLaw (d₁ + d₂) 1) t := by
  let F (s : ℝ) (z : Fin (d₁ + d₂) → ℝ) := gaussianSoftMax β (gaussianCovarianceScores x y s z)
  let F' (s : ℝ) (z : Fin (d₁ + d₂) → ℝ) := F s z *
    gaussianSoftMaxMean β (gaussianCovarianceScores x y s z) (gaussianCovarianceScoresDeriv x y s z)
  have hCont (s : ℝ) : Continuous (F s) :=
    continuous_gaussianSoftMax_of_scores hβ (fun i => continuous_gaussianAffineScores_coordinate _ _ i)
  have hDCont : Continuous (F' t) := (hCont t).mul
    (continuous_gaussianSoftMaxMean_of_scores hM β
      (fun i => continuous_gaussianAffineScores_coordinate _ _ i)
      (fun i => continuous_gaussianAffineScores_coordinate _ _ i))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hU
    (Filter.Eventually.of_forall fun s => (hCont s).aestronglyMeasurable)
    hValueInt hDCont.aestronglyMeasurable hBound hBoundInt ?_).2
  exact Filter.Eventually.of_forall fun z s hs =>
    hasDerivAt_gaussianSoftMax_of_scores hM hβ (fun s => gaussianCovarianceScores x y s z)
      (gaussianCovarianceScoresDeriv x y s z) s
      (fun i => hasDerivAt_gaussianCovarianceScores x y (hInterior hs).1 (hInterior hs).2 z i)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
