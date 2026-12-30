import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A Gaussian interpolation realized on a fixed product of standard normals. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- A coefficient vector realizing the linear interpolation of the two Gram matrices. -/
def gaussianCovarianceCoefficients {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    (t : ℝ) (i : Fin M) : Fin (d₁ + d₂) → ℝ :=
  Fin.addCases (fun j => Real.sqrt (1 - t) * x i j) (fun j => Real.sqrt t * y i j)

/-- The interior derivative of the coefficient vector. -/
def gaussianCovarianceCoefficientsDeriv {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    (t : ℝ) (i : Fin M) : Fin (d₁ + d₂) → ℝ :=
  Fin.addCases (fun j => -(x i j / (2 * Real.sqrt (1 - t))))
    (fun j => y i j / (2 * Real.sqrt t))

/-- The offset is minus half the corresponding diagonal covariance. -/
def gaussianCovarianceOffset {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    (t : ℝ) (i : Fin M) : ℝ :=
  -((1 - t) * sqNorm (x i) + t * sqNorm (y i)) / 2

theorem hasDerivAt_gaussianCovarianceCoefficients {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (i : Fin M) (j : Fin (d₁ + d₂)) :
    HasDerivAt (fun s => gaussianCovarianceCoefficients x y s i j)
      (gaussianCovarianceCoefficientsDeriv x y t i j) t := by
  refine Fin.addCases (motive := fun j =>
    HasDerivAt (fun s => gaussianCovarianceCoefficients x y s i j)
      (gaussianCovarianceCoefficientsDeriv x y t i j) t) ?_ ?_ j
  · intro k
    simp only [gaussianCovarianceCoefficients, gaussianCovarianceCoefficientsDeriv, Fin.addCases_left]
    have hAffine : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    convert (hAffine.sqrt (sub_pos.mpr ht₁).ne').mul_const (x i k) using 1 <;> ring
  · intro k
    simp only [gaussianCovarianceCoefficients, gaussianCovarianceCoefficientsDeriv, Fin.addCases_right]
    convert (Real.hasDerivAt_sqrt ht₀.ne').mul_const (y i k) using 1 <;> ring

theorem hasDerivAt_gaussianCovarianceOffset {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) (t : ℝ) (i : Fin M) :
    HasDerivAt (fun s => gaussianCovarianceOffset x y s i)
      (-(sqNorm (y i) - sqNorm (x i)) / 2) t := by
  have hAffine : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa only [id_eq, zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  unfold gaussianCovarianceOffset
  convert ((hAffine.mul_const (sqNorm (x i))).fun_add
    ((hasDerivAt_id t).mul_const (sqNorm (y i)))).neg.div_const 2 using 1
  · funext s
    simp only [Pi.neg_apply, id_eq]
  · ring

/-- Inner products of the interpolated coefficients give the interpolated Gram matrix. -/
theorem innerProd_gaussianCovarianceCoefficients {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (i k : Fin M) :
    innerProd (gaussianCovarianceCoefficients x y t i) (gaussianCovarianceCoefficients x y t k) =
      (1 - t) * innerProd (x i) (x k) + t * innerProd (y i) (y k) := by
  unfold innerProd gaussianCovarianceCoefficients
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hLeft (j : Fin d₁) : (Real.sqrt (1 - t) * x i j) * (Real.sqrt (1 - t) * x k j) =
      (1 - t) * (x i j * x k j) := by
    calc
      _ = (Real.sqrt (1 - t)) ^ 2 * (x i j * x k j) := by ring
      _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr ht₁)]
  have hRight (j : Fin d₂) : (Real.sqrt t * y i j) * (Real.sqrt t * y k j) =
      t * (y i j * y k j) := by
    calc
      _ = (Real.sqrt t) ^ 2 * (y i j * y k j) := by ring
      _ = _ := by rw [Real.sq_sqrt ht₀]
  simp_rw [hLeft, hRight, ← Finset.mul_sum]

/-- In the interior the two coefficient directions contribute exactly one
half of the difference of the Gram matrices. -/
theorem innerProd_gaussianCovarianceCoefficientsDeriv {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (i k : Fin M) :
    innerProd (gaussianCovarianceCoefficientsDeriv x y t i) (gaussianCovarianceCoefficients x y t k) =
      (innerProd (y i) (y k) - innerProd (x i) (x k)) / 2 := by
  unfold innerProd gaussianCovarianceCoefficients gaussianCovarianceCoefficientsDeriv
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hLeft (j : Fin d₁) :
      -(x i j / (2 * Real.sqrt (1 - t))) * (Real.sqrt (1 - t) * x k j) =
        (-1 / 2 : ℝ) * (x i j * x k j) := by
    field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr ht₁)).ne']
  have hRight (j : Fin d₂) :
      y i j / (2 * Real.sqrt t) * (Real.sqrt t * y k j) =
        (1 / 2 : ℝ) * (y i j * y k j) := by
    field_simp [(Real.sqrt_pos.mpr ht₀).ne']
  simp_rw [hLeft, hRight, ← Finset.mul_sum]
  ring

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
