import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleNonAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CriticalAlphabetGap
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteAlphabetLowerGap
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NearOptimalAuxiliaryEntropy

/-! The complete countable non-attainment and auxiliary complexity theorem. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Theorem 4. In the subcritical regime, near-optimal discrete auxiliaries
have the stated atom decay and entropy scaling. No countable auxiliary
attains capacity, and both finite-alphabet gap bounds hold. In the critical
regime the finite-alphabet gap is strictly positive. -/
theorem theorem4_countable_auxiliary_complexity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let c := capNats q
    let a := aParam q
    (1 / 2 ≤ q → c < a) ∧
    (c < a →
      (∀ s : ℝ, 0 < s → s < sStar q →
        ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (ε : ℝ) (D : DiscreteStrategy q),
          0 < ε → ε < ε₀ → c - ε ≤ D.rate →
          D.maxAtom ≤ C * (Real.log (1 / ε)) ^ (-s)) ∧
      (∀ D : DiscreteStrategy q, D.rate < c) ∧
      (∃ L U ε₀ : ℝ, 0 < L ∧ 0 < U ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        let x := Real.log (Real.log (1 / ε))
        L * x ≤ nearOptimalMinEntropy q ε ∧ nearOptimalMinEntropy q ε ≤ U * x ∧
        ENNReal.ofReal (L * x) ≤ nearOptimalShannonEntropy q ε ∧
          nearOptimalShannonEntropy q ε ≤ ENNReal.ofReal (U * x)) ∧
      (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ m : ℕ, 1 ≤ m →
        b * Real.exp (-c * (m : ℝ) / (1 - c / a)) ≤ c - capFinite q m ∧
          c - capFinite q m ≤ B * Real.exp (-c * (m : ℝ)))) ∧
    (c = a → ∀ m : ℕ, 1 ≤ m → capFinite q m < c) := by
  intro c a
  obtain ⟨P, hP, hOpt, hUnique, hHalf, _⟩ := theorem3_optimal_output_tails hq0 hq1
  refine ⟨hHalf, fun hca => ?_, fun hca m hm => theorem4_critical_finite_alphabet_gap hq0 hq1 hca hm⟩
  refine ⟨fun s hs hStar => theorem4_subcritical_max_atom hq0 hq1 hca hs hStar,
    theorem4_subcritical_countable_non_attainment hq0 hq1 hca,
    theorem4_subcritical_entropy_scaling hq0 hq1 hca, ?_⟩
  obtain ⟨b, hb, hLower⟩ := theorem4_subcritical_finite_alphabet_lower_gap hq0 hq1 hca
  obtain ⟨B, hB, hUpper⟩ := theorem4_subcritical_finite_alphabet_upper_gap hq0 hq1 hca
  exact ⟨b, B, hb, hB, fun m hm => ⟨hLower m hm, hUpper m hm⟩⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_countable_auxiliary_complexity
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_countable_auxiliary_complexity depends on disallowed axioms: {extra}"
