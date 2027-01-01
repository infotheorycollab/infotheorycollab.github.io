import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian likelihood moments for the quartic divergence expansion. -/

noncomputable section

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-- The independent standard Gaussian density in block coordinates. -/
def stdGaussBlock {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  ∏ j, stdGaussPDF (y j)

/-- Likelihood ratio of a Gaussian location shift with respect to standard Gaussian noise. -/
def gaussianShiftLikelihood {m : ℕ} (mean y : Fin m → ℝ) : ℝ :=
  ∏ j, Real.exp (mean j * y j - (mean j) ^ 2 / 2)

private theorem shifted_stdGaussPDF_eq (c z : ℝ) :
    stdGaussPDF (z - c) = gaussianPDFReal c 1 z := by
  simp [stdGaussPDF, gaussianPDFReal]

private theorem coordinate_shift_product {ι : Type*} [Fintype ι] (a : ι → ℝ) (y : ℝ) :
    (∏ i, Real.exp (a i * y - (a i) ^ 2 / 2)) * stdGaussPDF y =
      Real.exp (((∑ i, a i) ^ 2 / 2) - ∑ i, (a i) ^ 2 / 2) *
        stdGaussPDF (y - ∑ i, a i) := by
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  let A := ∑ i, a i
  let B := ∑ i, (a i) ^ 2 / 2
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  change Real.exp (A * y - B) * (c * Real.exp (-y ^ 2 / 2)) =
    Real.exp (A ^ 2 / 2 - B) * (c * Real.exp (-(y - A) ^ 2 / 2))
  calc
    _ = c * Real.exp (A * y - B - y ^ 2 / 2) := by
      rw [show A * y - B - y ^ 2 / 2 = (A * y - B) + (-y ^ 2 / 2) by ring,
        Real.exp_add (A * y - B)]
      ring
    _ = c * Real.exp ((A ^ 2 / 2 - B) + (-(y - A) ^ 2 / 2)) := by congr 2; ring
    _ = _ := by rw [Real.exp_add]; ring

/-- Interaction energy of a family of means, equal to the sum of the inner products over
distinct unordered pairs. -/
def gaussianShiftInteraction {k m : ℕ} (a : Fin k → Fin m → ℝ) : ℝ :=
  ∑ j, ((∑ i, a i j) ^ 2 / 2 - ∑ i, (a i j) ^ 2 / 2)

private theorem joint_shift_product {k m : ℕ} (a : Fin k → Fin m → ℝ) (y : Fin m → ℝ) :
    (∏ i, gaussianShiftLikelihood (a i) y) * stdGaussBlock y =
      ∏ j, Real.exp (((∑ i, a i j) ^ 2 / 2) - ∑ i, (a i j) ^ 2 / 2) *
        gaussianPDFReal (∑ i, a i j) 1 (y j) := by
  unfold gaussianShiftLikelihood stdGaussBlock
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [coordinate_shift_product, shifted_stdGaussPDF_eq]

theorem gaussian_shift_product_integrable {k m : ℕ} (a : Fin k → Fin m → ℝ) :
    Integrable (fun y => (∏ i, gaussianShiftLikelihood (a i) y) * stdGaussBlock y) := by
  simp_rw [joint_shift_product]
  let f (j : Fin m) (z : ℝ) : ℝ :=
    Real.exp (((∑ i, a i j) ^ 2 / 2) - ∑ i, (a i j) ^ 2 / 2) *
      gaussianPDFReal (∑ i, a i j) 1 z
  have hf (j : Fin m) : Integrable (f j) :=
    (integrable_gaussianPDFReal (∑ i, a i j) 1).const_mul _
  rw [volume_pi]
  exact Integrable.fin_nat_prod (E := fun _ => ℝ) (f := f) hf

/-- Completion of the square for independent Gaussian coordinates and any number of shifts. -/
theorem integral_gaussian_shift_product {k m : ℕ} (a : Fin k → Fin m → ℝ) :
    ∫ y, (∏ i, gaussianShiftLikelihood (a i) y) * stdGaussBlock y =
      Real.exp (gaussianShiftInteraction a) := by
  simp_rw [joint_shift_product]
  let f (j : Fin m) (z : ℝ) : ℝ :=
    Real.exp (((∑ i, a i j) ^ 2 / 2) - ∑ i, (a i j) ^ 2 / 2) *
      gaussianPDFReal (∑ i, a i j) 1 z
  change (∫ y : Fin m → ℝ, ∏ j, f j (y j)) = _
  rw [integral_fin_nat_prod_volume_eq_prod (E := fun _ => ℝ) f]
  dsimp [f]
  simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  rw [← Real.exp_sum, gaussianShiftInteraction]

/-- The standard-Gaussian likelihood ratio of a finite mixture of location shifts. -/
def gaussianMixtureLikelihood {ι : Type*} [Fintype ι] {m : ℕ}
    (p : ι → ℝ) (a : ι → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ x, p x * gaussianShiftLikelihood (a x) y

/-- Multiplying the ratio by the standard Gaussian density gives the actual mixture density. -/
theorem gaussianMixtureLikelihood_mul_stdGaussBlock {ι : Type*} [Fintype ι] {m : ℕ}
    (p : ι → ℝ) (a : ι → Fin m → ℝ) (y : Fin m → ℝ) :
    gaussianMixtureLikelihood p a y * stdGaussBlock y =
      ∑ x, p x * ∏ j, gaussianPDFReal (a x j) 1 (y j) := by
  unfold gaussianMixtureLikelihood
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc]
  congr 1
  unfold gaussianShiftLikelihood stdGaussBlock
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := coordinate_shift_product (fun (_ : Fin 1) => a x j) (y j)
  simpa [Fin.sum_univ_one, Fin.prod_univ_one, shifted_stdGaussPDF_eq] using h

/-- Exact raw likelihood moments in the quartic KL argument. In the ISI application the
component mean is the noiseless output word multiplied by the amplitude SNR. -/
theorem integral_gaussian_mixture_moment {ι : Type*} [Fintype ι] {m : ℕ} (k : ℕ)
    (p : ι → ℝ) (a : ι → Fin m → ℝ) :
    ∫ y, gaussianMixtureLikelihood p a y ^ k * stdGaussBlock y =
      ∑ x : Fin k → ι, (∏ i, p (x i)) * Real.exp (gaussianShiftInteraction (fun i => a (x i))) := by
  classical
  have hsum (y : Fin m → ℝ) :
      gaussianMixtureLikelihood p a y ^ k * stdGaussBlock y =
        ∑ x : Fin k → ι, (∏ i, p (x i)) *
          ((∏ i, gaussianShiftLikelihood (a (x i)) y) * stdGaussBlock y) := by
    unfold gaussianMixtureLikelihood
    have hp : (∏ _ : Fin k, ∑ x, p x * gaussianShiftLikelihood (a x) y) =
        (∑ x, p x * gaussianShiftLikelihood (a x) y) ^ k := by simp
    rw [← hp, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hsum]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_gaussian_shift_product]
  · intro x _
    exact (gaussian_shift_product_integrable (fun i => a (x i))).const_mul _

/-- Joint density of a word and its SNR-scaled noisy output. -/
def jointOutputDensity (α γ : ℝ) {m : ℕ} (p : BlockLaw m) (x : Fin (m + 1) → Bool)
    (y : Fin m → ℝ) : ℝ :=
  p.prob x * ∏ j, gaussianPDFReal (Real.sqrt γ * twoTapOut α x j) 1 (y j)

theorem jointOutputDensity_nonneg (α γ : ℝ) {m : ℕ} (p : BlockLaw m)
    (x : Fin (m + 1) → Bool) (y : Fin m → ℝ) : 0 ≤ jointOutputDensity α γ p x y := by
  exact mul_nonneg (p.nonneg x)
    (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ 1 (y j))

/-- Posterior conditional mean of an unscaled noiseless output coordinate. -/
def posteriorOutputMean (α γ : ℝ) {m : ℕ} (p : BlockLaw m) (t : Fin m) (y : Fin m → ℝ) : ℝ :=
  (∑ x, jointOutputDensity α γ p x y * twoTapOut α x t) / ∑ x, jointOutputDensity α γ p x y

/-- Coordinatewise posterior mean-square error in the finite Gaussian channel. -/
def coordMMSE (α γ : ℝ) {m : ℕ} (p : BlockLaw m) (t : Fin m) : ℝ :=
  ∫ y, ∑ x, jointOutputDensity α γ p x y * (twoTapOut α x t - posteriorOutputMean α γ p t y) ^ 2

theorem coordMMSE_nonneg (α γ : ℝ) {m : ℕ} (p : BlockLaw m) (t : Fin m) :
    0 ≤ coordMMSE α γ p t :=
  integral_nonneg fun y => Finset.sum_nonneg fun x _ =>
    mul_nonneg (jointOutputDensity_nonneg α γ p x y) (sq_nonneg _)

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
