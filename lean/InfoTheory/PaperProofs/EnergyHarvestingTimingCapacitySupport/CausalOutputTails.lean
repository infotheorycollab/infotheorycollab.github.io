import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalTimingCapacity

/-! The three optimal output regimes at the causal timing capacity. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Theorem 3 of the manuscript, for the output of an optimal probability
law on infinite schedules at the single-letter causal timing capacity. -/
theorem theorem3_causal_optimal_output_tails {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      scheduleLawRate q (μ : Measure (Continuation 0)) = causalTimingCapacity q ∧
      (∀ ν : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
        scheduleLawRate q (ν : Measure (Continuation 0)) = causalTimingCapacity q →
        scheduleLawOutput q (ν : Measure (Continuation 0)) =
          scheduleLawOutput q (μ : Measure (Continuation 0))) ∧
      let p := scheduleLawOutput q (μ : Measure (Continuation 0))
      let c := causalTimingCapacity q
      (1 / 2 ≤ q → c < aParam q) ∧
      (c < aParam q →
        ∃ (A C : ℝ) (t₀ : ℕ), 1 ≤ A ∧ 0 < C ∧
          ∀ t : ℕ, t₀ ≤ t →
            A * Real.exp (-c * (t : ℝ)) *
              (1 - C * (t : ℝ) * Real.exp (-(aParam q - c) * (t : ℝ))) ≤ p t ∧
            p t < A * Real.exp (-c * (t : ℝ))) ∧
      (c = aParam q →
        ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
          ∀ t : ℕ, 2 ≤ t →
            b₀ * xGrid q t ≤ p t ∧ p t ≤ B₀ * (t : ℝ) * Real.log ((t : ℝ) + 1) * xGrid q t) ∧
      (aParam q < c →
        ∃ b₀ B₀ : ℝ, 0 < b₀ ∧ b₀ ≤ B₀ ∧
          ∀ t : ℕ, 1 ≤ t → b₀ * xGrid q t ≤ p t ∧ p t ≤ B₀ * xGrid q t) := by
  obtain ⟨P, hP, hOpt, hUniq, hTails⟩ := theorem3_optimal_output_tails hq0 hq1
  obtain ⟨hμ, hOut, hm, hi⟩ := P.markovScheduleLaw_functionals hq0 hq1 hP
  let μ : ProbabilityMeasure (Continuation 0) := ⟨P.markovScheduleLaw, inferInstance⟩
  have hcap := causalTimingCapacity_eq_capNats hq0 hq1
  have hm0 : 0 < P.mean := one_pos.trans_le ((P.toDistN hq0 hq1).mean_ge_one hP)
  have hμOpt : scheduleLawRate q (μ : Measure (Continuation 0)) = causalTimingCapacity q := by
    unfold scheduleLawRate
    change scheduleLawMutualInfo q P.markovScheduleLaw / scheduleLawMean q P.markovScheduleLaw = _
    rw [hm, hi, hcap]
    exact (div_eq_iff hm0.ne').mpr (sub_eq_zero.mp hOpt)
  refine ⟨μ, hμ, hμOpt, ?_, ?_⟩
  · intro ν hν hνOpt
    let F := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
    have hF := (scheduleLawFiniteMean_iff q (ν : Measure (Continuation 0))).mp hν
    have hmF : 0 < F.mean := one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
    rw [scheduleLawRate_eq_flow hq0 hq1 _ hν, hcap] at hνOpt
    have hOptF : lagrangian q F = 0 := sub_eq_zero.mpr ((div_eq_iff hmF.ne').mp hνOpt)
    funext t
    exact (scheduleLawOutput_eq_flow q _ t).trans ((hUniq F hF hOptF t).trans (hOut t).symm)
  · have hp : scheduleLawOutput q (μ : Measure (Continuation 0)) = P.outP := funext hOut
    simpa only [hp, hcap] using hTails

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem3_causal_optimal_output_tails
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem3_causal_optimal_output_tails depends on disallowed axioms: {extra}"
