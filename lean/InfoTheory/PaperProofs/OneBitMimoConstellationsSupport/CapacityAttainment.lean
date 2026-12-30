import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianKernel
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.PowerCompactness

/-! Existence of an optimal Borel input for the Gaussian sign channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Set

variable {n r : ℕ}

/-- Capacity in nats over all Borel input laws with the stated average power. -/
noncomputable def gaussianMimoCapacity (H : Fin r → Fin n → ℝ) (P : ℝ) : ℝ :=
  sSup (gaussianMimoInformation H '' powerFeasible n P)

theorem gaussianMimoCapacity_attained (H : Fin r → Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃ μ ∈ powerFeasible n P, gaussianMimoInformation H μ = gaussianMimoCapacity H P := by
  have hc : IsCompact (powerFeasible n P) := isCompact_powerFeasible hP
  have hn : (powerFeasible n P).Nonempty := powerFeasible_nonempty n
  obtain ⟨μ, hμ, hm⟩ := hc.exists_isMaxOn hn (continuous_gaussianMimoInformation H).continuousOn
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · apply le_csSup (hc.image (continuous_gaussianMimoInformation H)).bddAbove
    exact ⟨μ, hμ, rfl⟩
  · refine csSup_le (hn.image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact hm hν

/-- The attained power constraint is precisely integrability and the real expectation bound. -/
theorem gaussianMimoCapacity_attained_real (H : Fin r → Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃ μ : ProbabilityMeasure (Fin n → ℝ), Integrable inputPower μ.toMeasure ∧
      (∫ x, inputPower x ∂μ.toMeasure) ≤ P ∧ gaussianMimoInformation H μ = gaussianMimoCapacity H P := by
  obtain ⟨μ, hμ, he⟩ := gaussianMimoCapacity_attained H hP
  obtain ⟨hi, hp⟩ := (powerFeasible_iff hP μ).mp hμ
  exact ⟨μ, hi, hp, he⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoCapacity_attained, ``gaussianMimoCapacity_attained_real] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
