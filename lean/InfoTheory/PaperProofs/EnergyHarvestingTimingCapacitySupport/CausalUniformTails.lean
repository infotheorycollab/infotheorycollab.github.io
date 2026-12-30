import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalTimingCapacity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleUniformTails

/-! Uniform exponential estimates at the causal timing capacity. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Lemma 2 of the manuscript for schedule measures attaining the causal
timing capacity. The separation hypothesis covers every pair in each
neighborhood specified in the lemma. -/
theorem lemma2_causal_uniform_exponential_bounds {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ < 1) :
    ∃ (K b : ℝ), 0 < K ∧ 0 < b ∧
      (∀ {q : ℝ}, q₁ ≤ q → q ≤ q₂ → ∀ μ : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) →
        scheduleLawRate q (μ : Measure (Continuation 0)) = causalTimingCapacity q →
        ∀ j : ℕ, 1 ≤ j →
          K⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ scheduleLawOutput q (μ : Measure (Continuation 0)) j ∧
          scheduleLawOutput q (μ : Measure (Continuation 0)) j ≤ K * Real.exp (-b * (j : ℝ))) ∧
      (∀ {η : ℝ}, η < b / 2 → ∃ K' : ℝ, 0 < K' ∧
        ∀ {q₀ q : ℝ}, q₁ ≤ q₀ → q₀ ≤ q₂ → q₁ ≤ q → q ≤ q₂ →
          |Real.log (1 - q) - Real.log (1 - q₀)| ≤ η →
          ∀ μ : ProbabilityMeasure (Continuation 0),
          ScheduleLawFiniteMean q₀ (μ : Measure (Continuation 0)) →
          scheduleLawRate q₀ (μ : Measure (Continuation 0)) = causalTimingCapacity q₀ →
          (∀ j : ℕ, 1 ≤ j →
            (K')⁻¹ * Real.exp (-(Real.log 2 + η) * (j : ℝ)) ≤
              scheduleLawOutput q (μ : Measure (Continuation 0)) j ∧
            scheduleLawOutput q (μ : Measure (Continuation 0)) j ≤
              K' * Real.exp (-(b / 2) * (j : ℝ))) ∧
          (∀ i j : ℕ, i < j →
            |deriv (fun s => edgeWeight s i j) q| ≤ K' * (j : ℝ) * edgeWeight q i j)) := by
  obtain ⟨K, b, hK, hb, hBase, hNearby⟩ :=
    lemma2_schedule_uniform_exponential_bounds hq₁ hq₁₂ hq₂
  refine ⟨K, b, hK, hb, ?_, ?_⟩
  · intro q hql hqu μ hμ hopt
    have hEq := causalTimingCapacity_eq_scheduleMixtureCapacity (hq₁.trans_le hql) (hqu.trans_lt hq₂)
    exact hBase hql hqu μ hμ (hopt.trans hEq)
  · intro η hη
    obtain ⟨K', hK', hBound⟩ := hNearby hη
    refine ⟨K', hK', ?_⟩
    intro q₀ q hq₀l hq₀u hql hqu hLog μ hμ hopt
    have hEq := causalTimingCapacity_eq_scheduleMixtureCapacity (hq₁.trans_le hq₀l) (hq₀u.trans_lt hq₂)
    exact hBound hq₀l hq₀u hql hqu hLog μ hμ (hopt.trans hEq)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``lemma2_causal_uniform_exponential_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "lemma2_causal_uniform_exponential_bounds depends on disallowed axioms: {extra}"
