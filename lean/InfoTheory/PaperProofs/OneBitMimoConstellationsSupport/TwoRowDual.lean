import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowReference
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityKkt

/-! Exact conditional divergence and the strong dual certificate for the two-row channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real
open scoped BigOperators

variable {n : ℕ}

/-- Conditional divergence from the exponential-family reference with parameter `b`. -/
noncomputable def twoReferenceDivergence (a₁ a₂ x : Fin n → ℝ) (b : ℝ) : ℝ :=
  ∑ y : Fin 2 → Bool, gaussianMimoMass ![a₁, a₂] x y *
    log (gaussianMimoMass ![a₁, a₂] x y / twoReferenceMass b (y 0, y 1))

private theorem gaussianMimoMass_signProduct (a₁ a₂ x : Fin n → ℝ) :
    ∑ y : Fin 2 → Bool, gaussianMimoMass ![a₁, a₂] x y * twoSignProduct (y 0, y 1) =
      reconstructionMoments a₁ a₂ x 1 := by
  rw [← twoRow_signProduct_mean]
  apply Fintype.sum_equiv (finTwoArrowEquiv Bool)
  intro y
  change gaussianMimoMass ![a₁, a₂] x y * twoSignProduct (y 0, y 1) =
    twoRowKernel a₁ a₂ x (y 0, y 1) * twoSignProduct (y 0, y 1)
  rw [← gaussianMimoMass_twoRows]
  have hy : ![y 0, y 1] = y := (finTwoArrowEquiv Bool).left_inv y
  rw [hy]

/-- The two-row divergence is its amplitude term minus the correlation term,
plus the log partition function. -/
theorem twoReferenceDivergence_eq (a₁ a₂ x : Fin n → ℝ) (b : ℝ) :
    twoReferenceDivergence a₁ a₂ x b =
      twoAmplitude a₁ a₂ x - b * reconstructionMoments a₁ a₂ x 1 + log (cosh b) := by
  let p := gaussianMimoMass ![a₁, a₂] x
  have hlog (y : Fin 2 → Bool) :
      log (twoReferenceMass b (y 0, y 1)) =
        b * twoSignProduct (y 0, y 1) - log (cosh b) - 2 * log 2 := by
    have href := log_twoReferenceMass b (y 0, y 1)
    rw [show (4 : ℝ) * twoReferenceMass b (y 0, y 1) =
        2 * (2 * twoReferenceMass b (y 0, y 1)) by ring,
      log_mul (by norm_num) (mul_ne_zero (by norm_num)
        (twoReferenceMass_pos b (y 0, y 1)).ne'),
      log_mul (by norm_num) (twoReferenceMass_pos b (y 0, y 1)).ne'] at href
    linarith only [href]
  have hterm (y : Fin 2 → Bool) :
      p y * log (p y / twoReferenceMass b (y 0, y 1)) =
        -negMulLog (p y) - b * (p y * twoSignProduct (y 0, y 1)) +
          p y * (log (cosh b) + 2 * log 2) := by
    rw [log_div (gaussianMimoMass_pos ![a₁, a₂] x y).ne'
      (twoReferenceMass_pos b (y 0, y 1)).ne', hlog, negMulLog]
    ring
  change (∑ y, p y * log (p y / twoReferenceMass b (y 0, y 1))) = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, twoAmplitude_eq_entropy_deficit]
  change -conditionalSignEntropy ![a₁, a₂] x -
    b * (∑ y, gaussianMimoMass ![a₁, a₂] x y * twoSignProduct (y 0, y 1)) +
      (∑ y, gaussianMimoMass ![a₁, a₂] x y) * (log (cosh b) + 2 * log 2) = _
  rw [gaussianMimoMass_signProduct, gaussianMimoMass_sum]
  ring

/-- The inner maximand in the two-scalar Gaussian dual. -/
noncomputable def twoDualPayoff (a₁ a₂ : Fin n → ℝ) (b price : ℝ) (x : Fin n → ℝ) : ℝ :=
  twoAmplitude a₁ a₂ x - b * reconstructionMoments a₁ a₂ x 1 - price * inputPower x

/-- At the optimal reference and any nonnegative capacity supergradient, the dual
bound holds pointwise and is attained everywhere on the optimal input support. -/
theorem twoDualPayoff_optimal (a₁ a₂ : Fin n → ℝ) {P price : ℝ} (hP : 0 ≤ P)
    (hprice₀ : 0 ≤ price) (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
    let bound := gaussianMimoCapacity ![a₁, a₂] P - price * P - log (cosh b)
    (∀ x, twoDualPayoff a₁ a₂ b price x ≤ bound) ∧
      (∀ x ∈ μ.toMeasure.support, twoDualPayoff a₁ a₂ b price x = bound) := by
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  have hkl (x : Fin n → ℝ) :
      gaussianMimoConditionalKl ![a₁, a₂] μ x = twoReferenceDivergence a₁ a₂ x b := by
    unfold gaussianMimoConditionalKl twoReferenceDivergence
    apply Finset.sum_congr rfl
    intro y _
    have hy : ![y 0, y 1] = y := (finTwoArrowEquiv Bool).left_inv y
    rw [twoReferenceMass_optimal a₁ a₂ hP hμ hCμ (y 0, y 1), hy]
  dsimp only
  constructor
  · intro x
    have h := gaussianMimo_kkt_upper ![a₁, a₂] hP hprice₀ hprice hμ hCμ x
    rw [hkl, twoReferenceDivergence_eq] at h
    change twoDualPayoff a₁ a₂ b price x ≤ _ - log (cosh b)
    unfold twoDualPayoff
    linarith only [h]
  · intro x hx
    have h := gaussianMimo_kkt_support ![a₁, a₂] hP hprice₀ hprice hμ hCμ hx
    rw [hkl, twoReferenceDivergence_eq] at h
    change twoDualPayoff a₁ a₂ b price x = _ - log (cosh b)
    unfold twoDualPayoff
    linarith only [h]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoReferenceDivergence_eq, ``twoDualPayoff_optimal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
