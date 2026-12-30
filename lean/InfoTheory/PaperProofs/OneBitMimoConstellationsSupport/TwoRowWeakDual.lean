import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowDual

/-! Weak duality from the finite-output change of reference identity. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real
open scoped BigOperators

variable {n : ℕ}

/-- The reference output mass on the finite-vector representation. -/
private noncomputable def reference (b : ℝ) (y : Fin 2 → Bool) : ℝ :=
  twoReferenceMass b (y 0, y 1)

private theorem reference_sum (b : ℝ) : ∑ y, reference b y = 1 := by
  rw [← twoReferenceMass_sum b]
  exact Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ fun _ => rfl

private theorem twoReferenceDivergence_cross (a₁ a₂ x : Fin n → ℝ) (b : ℝ) :
    twoReferenceDivergence a₁ a₂ x b =
      -conditionalSignEntropy ![a₁, a₂] x -
        ∑ y, gaussianMimoMass ![a₁, a₂] x y * log (reference b y) := by
  unfold twoReferenceDivergence conditionalSignEntropy
  simp_rw [reference, log_div (gaussianMimoMass_pos ![a₁, a₂] x _).ne'
    (twoReferenceMass_pos b _).ne', mul_sub, negMulLog, neg_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, neg_neg]

private theorem referenceCross_integrable (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (b : ℝ) :
    Integrable (fun x => ∑ y, gaussianMimoMass ![a₁, a₂] x y * log (reference b y)) μ.toMeasure :=
  integrable_finsetSum _ fun y _ =>
    (gaussianMimoMass_integrable ![a₁, a₂] μ y).mul_const (log (reference b y))

private theorem twoReferenceDivergence_integrable (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (b : ℝ) :
    Integrable (fun x => twoReferenceDivergence a₁ a₂ x b) μ.toMeasure := by
  simp_rw [twoReferenceDivergence_cross]
  exact (conditionalSignEntropy_integrable ![a₁, a₂] μ).neg.sub
    (referenceCross_integrable a₁ a₂ μ b)

private theorem finiteKl_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * log (p i / q i) := by
  have hterm i : p i - q i ≤ p i * log (p i / q i) := by
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    rw [show p i * (q i / p i - 1) = q i - p i by field_simp [(hp i).ne']] at h
    rw [log_div (hq i).ne' (hp i).ne'] at h
    rw [log_div (hp i).ne' (hq i).ne']
    linarith only [h]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ => hterm i
  rw [Finset.sum_sub_distrib, hpsum, hqsum, sub_self] at h
  exact h

/-- Changing the positive reference output adds its divergence from the actual output. -/
theorem twoReferenceDivergence_average (a₁ a₂ : Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (b : ℝ) :
    ∫ x, twoReferenceDivergence a₁ a₂ x b ∂μ.toMeasure =
      gaussianMimoInformation ![a₁, a₂] μ +
        ∑ y, gaussianMimoOutputMass ![a₁, a₂] μ y *
          log (gaussianMimoOutputMass ![a₁, a₂] μ y / reference b y) := by
  simp_rw [twoReferenceDivergence_cross]
  have hsub := integral_sub (conditionalSignEntropy_integrable ![a₁, a₂] μ).neg
    (referenceCross_integrable a₁ a₂ μ b)
  simp only [Pi.neg_apply] at hsub
  rw [hsub, integral_neg, integral_finsetSum Finset.univ
    (fun y _ => (gaussianMimoMass_integrable ![a₁, a₂] μ y).mul_const (log (reference b y)))]
  simp_rw [integral_mul_const]
  change -(∫ x, conditionalSignEntropy ![a₁, a₂] x ∂μ.toMeasure) -
    (∑ y, gaussianMimoOutputMass ![a₁, a₂] μ y * log (reference b y)) = _
  have hlog (y : Fin 2 → Bool) :
      log (gaussianMimoOutputMass ![a₁, a₂] μ y / reference b y) =
        log (gaussianMimoOutputMass ![a₁, a₂] μ y) - log (reference b y) :=
    log_div (gaussianMimoOutputMass_pos ![a₁, a₂] μ y).ne'
      ((twoReferenceMass_pos b (y 0, y 1)).ne' : reference b y ≠ 0)
  unfold gaussianMimoInformation
  simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

/-- A dual payoff bound on a set carrying the input law suffices to bound its information. -/
theorem twoDualPayoff_information_upper_ae (a₁ a₂ : Fin n → ℝ) {P price b M : ℝ}
    (hP : 0 ≤ P) (hprice : 0 ≤ price) {μ : ProbabilityMeasure (Fin n → ℝ)}
    (hμ : μ ∈ powerFeasible n P) (hM : ∀ᵐ x ∂μ.toMeasure, twoDualPayoff a₁ a₂ b price x ≤ M) :
    gaussianMimoInformation ![a₁, a₂] μ ≤ log (cosh b) + price * P + M := by
  obtain ⟨hint, hpower⟩ := (powerFeasible_iff hP μ).mp hμ
  have hD : ∀ᵐ x ∂μ.toMeasure, twoReferenceDivergence a₁ a₂ x b ≤
      log (cosh b) + price * inputPower x + M := by
    filter_upwards [hM] with x h
    rw [twoReferenceDivergence_eq]
    unfold twoDualPayoff at h
    linarith only [h]
  have hbound : (∫ x, twoReferenceDivergence a₁ a₂ x b ∂μ.toMeasure) ≤
      ∫ x, (log (cosh b) + price * inputPower x + M) ∂μ.toMeasure :=
    integral_mono_ae (twoReferenceDivergence_integrable a₁ a₂ μ b)
      (((integrable_const (log (cosh b))).add (hint.const_mul price)).add (integrable_const M)) hD
  have hsum₁ := integral_add (integrable_const (log (cosh b))) (hint.const_mul price)
  have hsum₂ := integral_add ((integrable_const (log (cosh b))).add (hint.const_mul price))
    (integrable_const M)
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [hsum₂, hsum₁, integral_const_mul] at hbound
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hbound
  rw [twoReferenceDivergence_average] at hbound
  have hkl := finiteKl_nonneg (gaussianMimoOutputMass ![a₁, a₂] μ) (reference b)
    (gaussianMimoOutputMass_pos ![a₁, a₂] μ)
    (fun y => twoReferenceMass_pos b (y 0, y 1))
    (gaussianMimoOutputMass_sum ![a₁, a₂] μ) (reference_sum b)
  linarith only [hbound, hkl, mul_le_mul_of_nonneg_left hpower hprice]

/-- Any pointwise dual payoff bound at a nonnegative price bounds capacity. -/
theorem twoDualPayoff_capacity_upper (a₁ a₂ : Fin n → ℝ) {P price b M : ℝ}
    (hP : 0 ≤ P) (hprice : 0 ≤ price) (hM : ∀ x, twoDualPayoff a₁ a₂ b price x ≤ M) :
    gaussianMimoCapacity ![a₁, a₂] P ≤ log (cosh b) + price * P + M := by
  obtain ⟨μ, hμ, hCμ⟩ := gaussianMimoCapacity_attained ![a₁, a₂] hP
  rw [← hCμ]
  exact twoDualPayoff_information_upper_ae a₁ a₂ hP hprice hμ (Filter.Eventually.of_forall hM)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoReferenceDivergence_average, ``twoDualPayoff_information_upper_ae,
      ``twoDualPayoff_capacity_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
