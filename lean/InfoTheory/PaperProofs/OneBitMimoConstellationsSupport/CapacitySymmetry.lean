import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityMixtures

/-! Reflection symmetry and monotonicity of the Gaussian sign channel's optimum. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {n r : ℕ}

/-- The common reversal of every sign coordinate. -/
def reverseSigns : (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun y i := !y i
  invFun y i := !y i
  left_inv y := funext fun i => Bool.not_not (y i)
  right_inv y := funext fun i => Bool.not_not (y i)

private noncomputable def reflectInput (μ : ProbabilityMeasure (Fin n → ℝ)) :
    ProbabilityMeasure (Fin n → ℝ) := μ.map Neg.neg

private theorem gaussianMimoMass_reflect (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin r → Bool) :
    gaussianMimoMass H (-x) y = gaussianMimoMass H x (reverseSigns y) := by
  unfold gaussianMimoMass
  apply Finset.prod_congr rfl
  intro i _
  rw [rowReadout_neg]
  cases hy : y i <;> simp [reverseSigns, hy]

private theorem gaussianMimoOutputMass_reflect (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) :
    gaussianMimoOutputMass H (reflectInput μ) y = gaussianMimoOutputMass H μ (reverseSigns y) := by
  unfold gaussianMimoOutputMass
  rw [show (reflectInput μ).toMeasure = μ.toMeasure.map Neg.neg from rfl]
  rw [integral_map continuous_neg.measurable.aemeasurable
    (gaussianMimoMass_integrable H (reflectInput μ) y).aestronglyMeasurable]
  simp_rw [gaussianMimoMass_reflect]

private theorem conditionalSignEntropy_reflect (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    conditionalSignEntropy H (-x) = conditionalSignEntropy H x := by
  unfold conditionalSignEntropy
  simp_rw [gaussianMimoMass_reflect]
  exact Fintype.sum_equiv reverseSigns _ _ (fun _ => rfl)

private theorem gaussianMimoInformation_reflect (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianMimoInformation H (reflectInput μ) = gaussianMimoInformation H μ := by
  unfold gaussianMimoInformation
  simp only [gaussianMimoOutputMass_reflect]
  have hsum : (∑ y, Real.negMulLog (gaussianMimoOutputMass H μ (reverseSigns y))) =
      ∑ y, Real.negMulLog (gaussianMimoOutputMass H μ y) := Fintype.sum_equiv reverseSigns _ _ (fun _ => rfl)
  rw [hsum, show (reflectInput μ).toMeasure = μ.toMeasure.map Neg.neg from rfl,
    integral_map continuous_neg.measurable.aemeasurable
      (conditionalSignEntropy_integrable H (reflectInput μ)).aestronglyMeasurable]
  simp_rw [conditionalSignEntropy_reflect]

private theorem reflectInput_feasible {P : ℝ} {μ : ProbabilityMeasure (Fin n → ℝ)}
    (hμ : μ ∈ powerFeasible n P) : reflectInput μ ∈ powerFeasible n P := by
  have hc : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
  change (∫⁻ x, ENNReal.ofReal (inputPower x) ∂(μ.toMeasure.map Neg.neg)) ≤ ENNReal.ofReal P
  have hmap := lintegral_map (μ := μ.toMeasure) (g := (Neg.neg : (Fin n → ℝ) → Fin n → ℝ))
    (f := fun x => ENNReal.ofReal (inputPower x)) (ENNReal.continuous_ofReal.comp hc).measurable
    continuous_neg.measurable
  rw [hmap]
  simpa only [powerFeasible, mem_setOf_eq, inputPower, Pi.neg_apply, neg_sq] using hμ

/-- Every capacity-achieving output is centrally symmetric. -/
theorem gaussianMimoOutput_symmetric (H : Fin r → Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation H μ = gaussianMimoCapacity H P) (y : Fin r → Bool) :
    gaussianMimoOutputMass H μ (reverseSigns y) = gaussianMimoOutputMass H μ y := by
  rw [← gaussianMimoOutputMass_reflect]
  exact congrFun (gaussianMimoOutput_unique H hP (reflectInput_feasible hμ) hμ
    ((gaussianMimoInformation_reflect H μ).trans hCμ) hCμ) y

/-- Increasing the average power cannot decrease capacity. -/
theorem monotoneOn_gaussianMimoCapacity (H : Fin r → Fin n → ℝ) :
    MonotoneOn (gaussianMimoCapacity H) (Ici 0) := by
  intro P hP Q hQ hPQ
  obtain ⟨μ, hμ, hCμ⟩ := gaussianMimoCapacity_attained H hP
  rw [← hCμ]
  apply le_csSup ((isCompact_powerFeasible hQ).image (continuous_gaussianMimoInformation H)).bddAbove
  exact ⟨μ, hμ.trans (ENNReal.ofReal_le_ofReal hPQ), rfl⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoOutput_symmetric, ``monotoneOn_gaussianMimoCapacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
