import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowDual
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! Invariance under relabeling the two real Gaussian receive signs. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory
open scoped BigOperators

variable {n : ℕ}

private def flipSecond : (Fin 2 → Bool) ≃ (Fin 2 → Bool) where
  toFun y := ![y 0, !(y 1)]
  invFun y := ![y 0, !(y 1)]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

private def swapRows : (Fin 2 → Bool) ≃ (Fin 2 → Bool) where
  toFun y := ![y 1, y 0]
  invFun y := ![y 1, y 0]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

private theorem rowReadout_neg_row (a x : Fin n → ℝ) :
    rowReadout (-a) x = -rowReadout a x := by
  simp only [rowReadout, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem gaussianMimoMass_flipSecond (a₁ a₂ x : Fin n → ℝ) (y : Fin 2 → Bool) :
    gaussianMimoMass ![a₁, -a₂] x y = gaussianMimoMass ![a₁, a₂] x (flipSecond y) := by
  simp only [gaussianMimoMass, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    flipSecond, Equiv.coe_fn_mk, rowReadout_neg_row]
  rcases Bool.eq_false_or_eq_true (y 1) with hy | hy <;>
    simp only [hy, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, neg_neg] <;>
    rfl

private theorem gaussianMimoMass_swap (a₁ a₂ x : Fin n → ℝ) (y : Fin 2 → Bool) :
    gaussianMimoMass ![a₂, a₁] x y = gaussianMimoMass ![a₁, a₂] x (swapRows y) := by
  simp only [gaussianMimoMass, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    swapRows, Equiv.coe_fn_mk]
  exact mul_comm _ _

private theorem conditionalSignEntropy_relabel {H K : Fin 2 → Fin n → ℝ}
    (e : (Fin 2 → Bool) ≃ (Fin 2 → Bool))
    (he : ∀ x y, gaussianMimoMass H x y = gaussianMimoMass K x (e y)) (x : Fin n → ℝ) :
    conditionalSignEntropy H x = conditionalSignEntropy K x := by
  unfold conditionalSignEntropy
  exact Fintype.sum_equiv e _ _ (fun y => congrArg Real.negMulLog (he x y))

private theorem gaussianMimoInformation_relabel {H K : Fin 2 → Fin n → ℝ}
    (e : (Fin 2 → Bool) ≃ (Fin 2 → Bool))
    (he : ∀ x y, gaussianMimoMass H x y = gaussianMimoMass K x (e y))
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianMimoInformation H μ = gaussianMimoInformation K μ := by
  have hout (y : Fin 2 → Bool) : gaussianMimoOutputMass H μ y =
      gaussianMimoOutputMass K μ (e y) := by
    unfold gaussianMimoOutputMass
    simp_rw [he]
  have hsum : (∑ y, Real.negMulLog (gaussianMimoOutputMass H μ y)) =
      ∑ y, Real.negMulLog (gaussianMimoOutputMass K μ y) :=
    Fintype.sum_equiv e _ _ (fun y => congrArg Real.negMulLog (hout y))
  unfold gaussianMimoInformation
  simp_rw [conditionalSignEntropy_relabel e he, hsum]

/-- Reversing the second row acts by a bijective relabeling on the output,
preserving mutual information for every Borel input law. -/
theorem gaussianMimoInformation_flipSecond (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianMimoInformation ![a₁, -a₂] μ = gaussianMimoInformation ![a₁, a₂] μ :=
  gaussianMimoInformation_relabel flipSecond (gaussianMimoMass_flipSecond a₁ a₂) μ

theorem gaussianMimoCapacity_flipSecond (a₁ a₂ : Fin n → ℝ) (P : ℝ) :
    gaussianMimoCapacity ![a₁, -a₂] P = gaussianMimoCapacity ![a₁, a₂] P := by
  unfold gaussianMimoCapacity
  simp_rw [gaussianMimoInformation_flipSecond]

theorem gaussianMimoInformation_swapRows (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianMimoInformation ![a₂, a₁] μ = gaussianMimoInformation ![a₁, a₂] μ :=
  gaussianMimoInformation_relabel swapRows (gaussianMimoMass_swap a₁ a₂) μ

theorem gaussianMimoCapacity_swapRows (a₁ a₂ : Fin n → ℝ) (P : ℝ) :
    gaussianMimoCapacity ![a₂, a₁] P = gaussianMimoCapacity ![a₁, a₂] P := by
  unfold gaussianMimoCapacity
  simp_rw [gaussianMimoInformation_swapRows a₁ a₂]

private theorem conditionalCorrelation_flipSecond (a₁ a₂ x : Fin n → ℝ) :
    reconstructionMoments a₁ (-a₂) x 1 = -reconstructionMoments a₁ a₂ x 1 := by
  rw [twoRowCorrelation_eq, twoRowCorrelation_eq, rowReadout_neg_row, gaussianSignMean_odd, mul_neg]

theorem twoOutputCorrelation_flipSecond (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    twoOutputCorrelation a₁ (-a₂) μ = -twoOutputCorrelation a₁ a₂ μ := by
  simp_rw [twoOutputCorrelation_eq_integral, conditionalCorrelation_flipSecond, integral_neg]

private theorem conditionalCorrelation_swapRows (a₁ a₂ x : Fin n → ℝ) :
    reconstructionMoments a₂ a₁ x 1 = reconstructionMoments a₁ a₂ x 1 := by
  rw [twoRowCorrelation_eq, twoRowCorrelation_eq, mul_comm]

theorem twoOutputCorrelation_swapRows (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    twoOutputCorrelation a₂ a₁ μ = twoOutputCorrelation a₁ a₂ μ := by
  simp_rw [twoOutputCorrelation_eq_integral, conditionalCorrelation_swapRows a₁ a₂]

theorem twoDualPayoff_flipSecond (a₁ a₂ x : Fin n → ℝ) (b price : ℝ) :
    twoDualPayoff a₁ (-a₂) (-b) price x = twoDualPayoff a₁ a₂ b price x := by
  simp only [twoDualPayoff, conditionalCorrelation_flipSecond, twoAmplitude_eq_entropy_deficit,
    conditionalSignEntropy_relabel flipSecond (gaussianMimoMass_flipSecond a₁ a₂), neg_mul_neg]

theorem twoDualPayoff_swapRows (a₁ a₂ x : Fin n → ℝ) (b price : ℝ) :
    twoDualPayoff a₂ a₁ b price x = twoDualPayoff a₁ a₂ b price x := by
  simp only [twoDualPayoff, conditionalCorrelation_swapRows a₁ a₂, twoAmplitude_eq_entropy_deficit,
    conditionalSignEntropy_relabel swapRows (gaussianMimoMass_swap a₁ a₂)]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoInformation_flipSecond, ``gaussianMimoCapacity_flipSecond,
      ``gaussianMimoInformation_swapRows, ``gaussianMimoCapacity_swapRows,
      ``twoOutputCorrelation_flipSecond, ``twoOutputCorrelation_swapRows,
      ``twoDualPayoff_flipSecond, ``twoDualPayoff_swapRows] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
