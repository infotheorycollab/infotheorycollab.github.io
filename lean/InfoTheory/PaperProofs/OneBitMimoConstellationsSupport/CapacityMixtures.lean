import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityAttainment

/-! Concavity of the average-power problem and uniqueness of the optimizing output law. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Set Real
open scoped ENNReal

variable {n r : ℕ}

/-- A convex combination of Borel input laws. -/
noncomputable def inputMixture {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1)
    (μ ν : ProbabilityMeasure (Fin n → ℝ)) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure, ⟨by
    simp only [add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, h, ENNReal.ofReal_one]⟩⟩

theorem integral_inputMixture {f : (Fin n → ℝ) → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1)
    (μ ν : ProbabilityMeasure (Fin n → ℝ)) (hμ : Integrable f μ.toMeasure) (hν : Integrable f ν.toMeasure) :
    (∫ x, f x ∂(inputMixture ha hb h μ ν).toMeasure) =
      a * (∫ x, f x ∂μ.toMeasure) + b * (∫ x, f x ∂ν.toMeasure) := by
  change (∫ x, f x ∂(ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure)) = _
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top) (hν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private theorem inputMixture_feasible {a b P Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {μ ν : ProbabilityMeasure (Fin n → ℝ)}
    (hμ : μ ∈ powerFeasible n P) (hν : ν ∈ powerFeasible n Q) :
    inputMixture ha hb h μ ν ∈ powerFeasible n (a * P + b * Q) := by
  obtain ⟨hμi, hμp⟩ := (powerFeasible_iff hP μ).mp hμ
  obtain ⟨hνi, hνp⟩ := (powerFeasible_iff hQ ν).mp hν
  refine (powerFeasible_iff (by positivity) _).mpr ⟨?_, ?_⟩
  · exact (hμi.smul_measure ENNReal.ofReal_ne_top).add_measure (hνi.smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_inputMixture ha hb h μ ν hμi hνi]
    exact add_le_add (mul_le_mul_of_nonneg_left hμp ha) (mul_le_mul_of_nonneg_left hνp hb)

theorem gaussianMimoOutputMass_mixture (H : Fin r → Fin n → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (μ ν : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) :
    gaussianMimoOutputMass H (inputMixture ha hb h μ ν) y =
      a * gaussianMimoOutputMass H μ y + b * gaussianMimoOutputMass H ν y :=
  integral_inputMixture ha hb h μ ν (gaussianMimoMass_integrable H μ y) (gaussianMimoMass_integrable H ν y)

private theorem outputEntropy_point_mixture (H : Fin r → Fin n → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (μ ν : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) :
    a * negMulLog (gaussianMimoOutputMass H μ y) + b * negMulLog (gaussianMimoOutputMass H ν y) ≤
      negMulLog (gaussianMimoOutputMass H (inputMixture ha hb h μ ν) y) := by
  rw [gaussianMimoOutputMass_mixture]
  have hμ := mem_Ici.mpr (gaussianMimoOutputMass_pos H μ y).le
  have hν := mem_Ici.mpr (gaussianMimoOutputMass_pos H ν y).le
  simpa only [smul_eq_mul] using strictConcaveOn_negMulLog.concaveOn.2 hμ hν ha hb h

private theorem information_mixture_ge (H : Fin r → Fin n → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (μ ν : ProbabilityMeasure (Fin n → ℝ)) :
    a * gaussianMimoInformation H μ + b * gaussianMimoInformation H ν ≤
      gaussianMimoInformation H (inputMixture ha hb h μ ν) := by
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => outputEntropy_point_mixture H ha hb h μ ν y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold gaussianMimoInformation
  rw [integral_inputMixture ha hb h μ ν (conditionalSignEntropy_integrable H μ) (conditionalSignEntropy_integrable H ν)]
  linarith only [hsum]

private theorem information_mixture_gt (H : Fin r → Fin n → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) (μ ν : ProbabilityMeasure (Fin n → ℝ))
    {y : Fin r → Bool} (hne : gaussianMimoOutputMass H μ y ≠ gaussianMimoOutputMass H ν y) :
    a * gaussianMimoInformation H μ + b * gaussianMimoInformation H ν <
      gaussianMimoInformation H (inputMixture ha.le hb.le h μ ν) := by
  have hμ := mem_Ici.mpr (gaussianMimoOutputMass_pos H μ y).le
  have hν := mem_Ici.mpr (gaussianMimoOutputMass_pos H ν y).le
  have hpoint : a * negMulLog (gaussianMimoOutputMass H μ y) + b * negMulLog (gaussianMimoOutputMass H ν y) <
      negMulLog (gaussianMimoOutputMass H (inputMixture ha.le hb.le h μ ν) y) := by
    rw [gaussianMimoOutputMass_mixture]
    simpa only [smul_eq_mul] using strictConcaveOn_negMulLog.2 hμ hν hne ha hb h
  have hsum := Finset.sum_lt_sum
    (fun z (_ : z ∈ Finset.univ) => outputEntropy_point_mixture H ha.le hb.le h μ ν z)
    ⟨y, Finset.mem_univ y, hpoint⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold gaussianMimoInformation
  rw [integral_inputMixture ha.le hb.le h μ ν (conditionalSignEntropy_integrable H μ)
    (conditionalSignEntropy_integrable H ν)]
  linarith only [hsum]

theorem gaussianMimoInformation_le_capacity (H : Fin r → Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P) :
    gaussianMimoInformation H μ ≤ gaussianMimoCapacity H P :=
  le_csSup ((isCompact_powerFeasible hP).image (continuous_gaussianMimoInformation H)).bddAbove ⟨μ, hμ, rfl⟩

theorem concaveOn_gaussianMimoCapacity (H : Fin r → Fin n → ℝ) :
    ConcaveOn ℝ (Ici 0) (gaussianMimoCapacity H) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro P hP Q hQ a b ha hb h
  obtain ⟨μ, hμ, hCμ⟩ := gaussianMimoCapacity_attained H hP
  obtain ⟨ν, hν, hCν⟩ := gaussianMimoCapacity_attained H hQ
  rw [← hCμ, ← hCν]
  apply (information_mixture_ge H ha hb h μ ν).trans
  exact gaussianMimoInformation_le_capacity H (add_nonneg (mul_nonneg ha hP) (mul_nonneg hb hQ))
    (inputMixture_feasible ha hb h hP hQ hμ hν)

/-- Capacity-achieving Borel input distributions all have the same output law. -/
theorem gaussianMimoOutput_unique (H : Fin r → Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ ν : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hν : ν ∈ powerFeasible n P) (hCμ : gaussianMimoInformation H μ = gaussianMimoCapacity H P)
    (hCν : gaussianMimoInformation H ν = gaussianMimoCapacity H P) :
    gaussianMimoOutputMass H μ = gaussianMimoOutputMass H ν := by
  funext y
  by_contra hne
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have hf := inputMixture_feasible ha.le ha.le hsum hP hP hμ hν
  rw [show (1 : ℝ) / 2 * P + 1 / 2 * P = P by ring] at hf
  have hle := gaussianMimoInformation_le_capacity H hP hf
  have hgt := information_mixture_gt H ha ha hsum μ ν hne
  rw [hCμ, hCν] at hgt
  linarith only [hle, hgt]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``concaveOn_gaussianMimoCapacity, ``gaussianMimoOutput_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
