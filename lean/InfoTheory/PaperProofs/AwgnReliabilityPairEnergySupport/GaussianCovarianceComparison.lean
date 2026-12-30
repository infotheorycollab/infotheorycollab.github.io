import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceAlgebra
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceDomination

/-! Assembling the coordinatewise Gaussian identities along the covariance path. -/

noncomputable section

open Finset Filter MeasureTheory Set Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

private theorem weighted_affine_expansion {Ω J : Type*} [Fintype J]
    (w : Ω → ℝ) (a : ℝ) (d : J → ℝ) (f : J → Ω → ℝ) (z : Ω) :
    w z * (a + ∑ j, d j * f j z) =
      a * w z + ∑ j, d j * (w z * f j z) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem integrable_weighted_affine {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} (w : Ω → ℝ) (a : ℝ) (d : J → ℝ) (f : J → Ω → ℝ)
    (hw : Integrable w μ) (hf : ∀ j, Integrable (fun z => w z * f j z) μ) :
    Integrable (fun z => w z * (a + ∑ j, d j * f j z)) μ := by
  simp_rw [weighted_affine_expansion]
  exact (hw.const_mul a).add (integrable_finsetSum Finset.univ fun j _ => (hf j).const_mul (d j))

private theorem integral_weighted_affine {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} (w : Ω → ℝ) (a : ℝ) (d : J → ℝ) (f : J → Ω → ℝ)
    (hw : Integrable w μ) (hf : ∀ j, Integrable (fun z => w z * f j z) μ) :
    (∫ z, w z * (a + ∑ j, d j * f j z) ∂μ) =
      a * (∫ z, w z ∂μ) + ∑ j, d j * (∫ z, w z * f j z ∂μ) := by
  simp_rw [weighted_affine_expansion]
  rw [integral_add (hw.const_mul a) (integrable_finsetSum Finset.univ fun j _ => (hf j).const_mul (d j)),
    integral_const_mul, integral_finsetSum Finset.univ (fun j _ => (hf j).const_mul (d j))]
  simp_rw [integral_const_mul]

/-- Matching all coordinate integrals is enough to replace the entire finite
sum of affine test functions under the integral. -/
private theorem integral_affine_sum_congr {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] {μ : Measure Ω}
    (w : I → Ω → ℝ) (a : I → ℝ) (d : I → J → ℝ) (f g : I → J → Ω → ℝ)
    (hw : ∀ i, Integrable (w i) μ)
    (hf : ∀ i j, Integrable (fun z => w i z * f i j z) μ)
    (hg : ∀ i j, Integrable (fun z => w i z * g i j z) μ)
    (hEq : ∀ i j, (∫ z, w i z * f i j z ∂μ) = ∫ z, w i z * g i j z ∂μ) :
    (∫ z, ∑ i, w i z * (a i + ∑ j, d i j * f i j z) ∂μ) =
      ∫ z, ∑ i, w i z * (a i + ∑ j, d i j * g i j z) ∂μ := by
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_weighted_affine (w i) (a i) (d i) (f i) (hw i) (hf i)),
    integral_finsetSum Finset.univ (fun i _ =>
    integrable_weighted_affine (w i) (a i) (d i) (g i) (hw i) (hg i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_weighted_affine (w i) (a i) (d i) (f i) (hw i) (hf i),
    integral_weighted_affine (w i) (a i) (d i) (g i) (hw i) (hg i)]
  simp_rw [hEq i]

private theorem gaussianSoftMaxMean_eq_weighted_sum {M : ℕ} (β : ℝ) (w v : Fin M → ℝ) :
    gaussianSoftMaxMean β w v = ∑ i, gaussianSoftMaxWeight β w i * v i := by
  unfold gaussianSoftMaxMean gaussianSoftMaxWeight
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The covariance derivative of the expectation is the integrated
contraction of the difference of the two Gram matrices. -/
theorem hasDerivAt_gaussianCovarianceExpectation_gram {M d₁ d₂ : ℕ}
    (hM : 1 ≤ M) (hDim : 0 < d₁ + d₂) {β : ℝ} (hβ : 0 < β)
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    let u := gaussianCovarianceScores x y t
    let δ (i k : Fin M) := innerProd (y i) (y k) - innerProd (x i) (x k)
    HasDerivAt (fun s => ∫ z, gaussianSoftMax β (gaussianCovarianceScores x y s z)
      ∂awgnRefLaw (d₁ + d₂) 1)
      (∫ z, gaussianSoftMax β (u z) * ∑ i, gaussianSoftMaxWeight β (u z) i *
        ((β - 1) * (δ i i / 2) +
          (1 - β) * ∑ k, gaussianSoftMaxWeight β (u z) k * (δ i k / 2))
        ∂awgnRefLaw (d₁ + d₂) 1) t := by
  let u := gaussianCovarianceScores x y t
  let offset := gaussianCovarianceOffset x y t
  let c := gaussianCovarianceCoefficients x y t
  let a (i : Fin M) := -(sqNorm (y i) - sqNorm (x i)) / 2
  let d := gaussianCovarianceCoefficientsDeriv x y t
  let δ (i k : Fin M) := innerProd (y i) (y k) - innerProd (x i) (x k)
  let w (i : Fin M) (z : Fin (d₁ + d₂) → ℝ) :=
    gaussianSoftMax β (u z) * gaussianSoftMaxWeight β (u z) i
  let f (_i : Fin M) (j : Fin (d₁ + d₂)) (z : Fin (d₁ + d₂) → ℝ) := z j
  let g (i : Fin M) (j : Fin (d₁ + d₂)) (z : Fin (d₁ + d₂) → ℝ) :=
    β * c i j + (1 - β) * gaussianSoftMaxMean β (u z) (fun k => c k j)
  let ν := awgnRefLaw (d₁ + d₂) 1
  have hData (i : Fin M) (j : Fin (d₁ + d₂)) :=
    gaussianAffineScores_weighted_coordinate_data hM hβ offset c i j
  have hFlip (i j z) : w i z * f i j z = z j * w i z := mul_comm _ _
  have hMoment (i j) : Integrable (fun z => w i z * f i j z) ν := by
    simp_rw [hFlip i j]
    exact (hData i j).2.1
  have hEq (i j) :
      (∫ z, w i z * f i j z ∂ν) = ∫ z, w i z * g i j z ∂ν := by
    simp_rw [hFlip i j]
    exact (hData i j).2.2.2
  have hCompare := integral_affine_sum_congr (μ := ν) w a d f g
    (fun i => (hData i ⟨0, hDim⟩).1) hMoment (fun i j => (hData i j).2.2.1) hEq
  have hInput (z : Fin (d₁ + d₂) → ℝ) :
      gaussianSoftMax β (u z) * gaussianSoftMaxMean β (u z) (gaussianCovarianceScoresDeriv x y t z) =
        ∑ i, w i z * (a i + ∑ j, d i j * f i j z) := by
    rw [gaussianSoftMaxMean_eq_weighted_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change gaussianSoftMax β (u z) * (gaussianSoftMaxWeight β (u z) i *
      (a i + ∑ j, d i j * f i j z)) = _
    unfold w
    ring
  have hRow (z : Fin (d₁ + d₂) → ℝ) (i : Fin M) :
      a i + ∑ j, d i j * g i j z =
        (β - 1) * (δ i i / 2) +
          (1 - β) * ∑ k, gaussianSoftMaxWeight β (u z) k * (δ i k / 2) := by
    simp only [g, gaussianSoftMaxMean_eq_weighted_sum]
    rw [gaussianCovarianceDerivative_weighted_contraction β x y ht₀ ht₁
      (fun k => gaussianSoftMaxWeight β (u z) k)]
    simp only [a, δ, innerProd_self]
    ring
  have hOutput (z : Fin (d₁ + d₂) → ℝ) :
      (∑ i, w i z * (a i + ∑ j, d i j * g i j z)) =
        gaussianSoftMax β (u z) * ∑ i, gaussianSoftMaxWeight β (u z) i *
          ((β - 1) * (δ i i / 2) +
            (1 - β) * ∑ k, gaussianSoftMaxWeight β (u z) k * (δ i k / 2)) := by
    simp_rw [hRow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w
    ring
  change HasDerivAt (fun s => ∫ z, gaussianSoftMax β (gaussianCovarianceScores x y s z) ∂ν)
    (∫ z, gaussianSoftMax β (u z) * ∑ i, gaussianSoftMaxWeight β (u z) i *
      ((β - 1) * (δ i i / 2) +
        (1 - β) * ∑ k, gaussianSoftMaxWeight β (u z) k * (δ i k / 2)) ∂ν) t
  simp_rw [← hOutput, ← hCompare, ← hInput]
  exact hasDerivAt_gaussianCovarianceExpectation_interior hM hβ x y ht₀ ht₁


private theorem weighted_matrix_diag_le {M : ℕ} (b : Fin M → ℝ) (δ : Fin M → Fin M → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hSum : ∑ i, b i = 1)
    (hδ : ∀ i k, δ i k ≤ (δ i i + δ k k) / 2) :
    (∑ i, b i * ∑ k, b k * δ i k) ≤ ∑ i, b i * δ i i := by
  let G := ∑ i, b i * δ i i
  have hRow (i : Fin M) : (∑ k, b k * δ i k) ≤ (δ i i + G) / 2 := by
    calc
      _ ≤ ∑ k, b k * ((δ i i + δ k k) / 2) := by
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hδ i k) (hb k)
      _ = (∑ k, b k * (δ i i + δ k k)) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hSum, one_mul]
  calc
    _ ≤ ∑ i, b i * ((δ i i + G) / 2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hRow i) (hb i)
    _ = (∑ i, b i * (δ i i + G)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hSum, one_mul]
      unfold G
      ring

/-- Pairwise distance dominance makes the covariance-path derivative
nonnegative at every interior interpolation parameter. -/
theorem gaussianCovarianceExpectation_deriv_nonneg {M d₁ d₂ : ℕ}
    (hM : 1 ≤ M) (hDim : 0 < d₁ + d₂) {β : ℝ} (hβ : 1 < β)
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    (hDistance : ∀ i k, sqDist (x i) (x k) ≤ sqDist (y i) (y k))
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    0 ≤ deriv (fun s => ∫ z, gaussianSoftMax β (gaussianCovarianceScores x y s z)
      ∂awgnRefLaw (d₁ + d₂) 1) t := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  rw [(hasDerivAt_gaussianCovarianceExpectation_gram hM hDim hβ₀ x y ht₀ ht₁).deriv]
  apply integral_nonneg
  intro z
  let u := gaussianCovarianceScores x y t z
  let b := gaussianSoftMaxWeight β u
  let δ (i k : Fin M) := innerProd (y i) (y k) - innerProd (x i) (x k)
  have hδ (i k : Fin M) : δ i k ≤ (δ i i + δ k k) / 2 := by
    have h := hDistance i k
    simp only [sqDist_eq_expand] at h
    unfold δ
    simp only [innerProd_self]
    linarith
  have hB₀ (i : Fin M) : 0 ≤ b i := (gaussianSoftMaxWeight_bounds hM β u i).1
  have hB : ∑ i, b i = 1 := by
    unfold b gaussianSoftMaxWeight
    rw [← Finset.sum_div, div_self (gaussianScoreMass_pos hM β u).ne']
  have hMean := weighted_matrix_diag_le b δ hB₀ hB hδ
  have hSoft : 0 ≤ gaussianSoftMax β u := by unfold gaussianSoftMax; positivity
  change 0 ≤ gaussianSoftMax β u * ∑ i, b i *
    ((β - 1) * (δ i i / 2) + (1 - β) * ∑ k, b k * (δ i k / 2))
  apply mul_nonneg hSoft
  have hRow (i : Fin M) :
      b i * ((β - 1) * (δ i i / 2) + (1 - β) * ∑ k, b k * (δ i k / 2)) =
        ((β - 1) / 2) * (b i * δ i i) + ((1 - β) / 2) * (b i * ∑ k, b k * δ i k) := by
    have hDiv : (∑ k, b k * (δ i k / 2)) = (∑ k, b k * δ i k) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hDiv]
    ring
  have hTotal :
      (∑ i, b i * ((β - 1) * (δ i i / 2) + (1 - β) * ∑ k, b k * (δ i k / 2))) =
        ((β - 1) / 2) * ((∑ i, b i * δ i i) - (∑ i, b i * ∑ k, b k * δ i k)) := by
    simp_rw [hRow, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hTotal]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hMean)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
