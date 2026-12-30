import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowReweighting
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow

/-! Uniform output bounds for general optimal schedule laws, and their
evaluation at a neighboring arrival probability. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma scheduleLaw_optimal_flow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Continuation 0))
    (hμ : ScheduleLawFiniteMean q (μ : Measure (Continuation 0)))
    (hopt : scheduleLawRate q (μ : Measure (Continuation 0)) = scheduleMixtureCapacity q) :
    lagrangian q (Continuation.flowOfMeasure q (μ : Measure (Continuation 0))) = 0 := by
  let F := Continuation.flowOfMeasure q (μ : Measure (Continuation 0))
  have hF := (scheduleLawFiniteMean_iff q (μ : Measure (Continuation 0))).mp hμ
  have hm : 0 < F.mean := one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
  rw [scheduleMixtureCapacity_eq_capNats hq0 hq1, scheduleLawRate_eq_flow hq0 hq1 _ hμ] at hopt
  exact sub_eq_zero.mpr ((div_eq_iff hm.ne').mp hopt)

/-- Both uniform output bounds of Lemma 2, over the optimizing probability
laws on infinite schedules. The neighborhood estimate applies to every
pair of parameters with the prescribed logarithmic separation. -/
theorem lemma2_schedule_uniform_exponential_bounds {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ < 1) :
    ∃ (K b : ℝ), 0 < K ∧ 0 < b ∧
      (∀ {q : ℝ}, q₁ ≤ q → q ≤ q₂ → ∀ μ : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) →
        scheduleLawRate q (μ : Measure (Continuation 0)) = scheduleMixtureCapacity q →
        ∀ j : ℕ, 1 ≤ j →
          K⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ scheduleLawOutput q (μ : Measure (Continuation 0)) j ∧
          scheduleLawOutput q (μ : Measure (Continuation 0)) j ≤ K * Real.exp (-b * (j : ℝ))) ∧
      (∀ {η : ℝ}, η < b / 2 → ∃ K' : ℝ, 0 < K' ∧
        ∀ {q₀ q : ℝ}, q₁ ≤ q₀ → q₀ ≤ q₂ → q₁ ≤ q → q ≤ q₂ →
          |Real.log (1 - q) - Real.log (1 - q₀)| ≤ η →
          ∀ μ : ProbabilityMeasure (Continuation 0),
          ScheduleLawFiniteMean q₀ (μ : Measure (Continuation 0)) →
          scheduleLawRate q₀ (μ : Measure (Continuation 0)) = scheduleMixtureCapacity q₀ →
          (∀ j : ℕ, 1 ≤ j →
            (K')⁻¹ * Real.exp (-(Real.log 2 + η) * (j : ℝ)) ≤
              scheduleLawOutput q (μ : Measure (Continuation 0)) j ∧
            scheduleLawOutput q (μ : Measure (Continuation 0)) j ≤
              K' * Real.exp (-(b / 2) * (j : ℝ))) ∧
          (∀ i j : ℕ, i < j →
            |deriv (fun s => edgeWeight s i j) q| ≤ K' * (j : ℝ) * edgeWeight q i j)) := by
  obtain ⟨K, b, hK, hb, hUniform⟩ := lemma2_uniform_exponential_bounds hq₁ hq₁₂ hq₂
  have hBase {q : ℝ} (hql : q₁ ≤ q) (hqu : q ≤ q₂)
      (F : DAGFlow q) (hF : F.FiniteMean) (hopt : lagrangian q F = 0) :
      ∀ j : ℕ, 1 ≤ j →
        K⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ F.outP j ∧ F.outP j ≤ K * Real.exp (-b * (j : ℝ)) := by
    obtain ⟨P, _, _, hUnique, hPos, hZ, _, _, _, _, _, hSlack, _, hTight, _, _, _, _⟩ :=
      lemma1_optimal_bellman_potential (hq₁.trans_le hql) (hqu.trans_lt hq₂)
    have hp : F.outP = P.outP := funext (hUnique F hF hopt)
    let V := bellmanV q (zPotential (capNats q) P.outP)
    refine hUniform q hql hqu F V hF hopt ?_ ?_ ?_ ?_
    · simpa only [hp] using hPos
    · simpa only [hp] using hZ
    · simpa only [hp] using hSlack
    · simpa only [hp] using hTight F hF hopt
  refine ⟨K, b, hK, hb, ?_, ?_⟩
  · intro q hql hqu μ hμ hopt j hj
    rw [scheduleLawOutput_eq_flow]
    exact hBase hql hqu _ ((scheduleLawFiniteMean_iff q _).mp hμ)
      (scheduleLaw_optimal_flow (hq₁.trans_le hql) (hqu.trans_lt hq₂) μ hμ hopt) j hj
  · intro η hη
    obtain ⟨K', hK', hNearby⟩ := reweighted_output_exponential_bounds hq₁ hq₂ hK hη
    refine ⟨K', hK', ?_⟩
    intro q₀ q hq₀l hq₀u hql hqu hLog μ hμ hopt
    let F := Continuation.flowOfMeasure q₀ (μ : Measure (Continuation 0))
    have hF := (scheduleLawFiniteMean_iff q₀ (μ : Measure (Continuation 0))).mp hμ
    have hOptF := scheduleLaw_optimal_flow (hq₁.trans_le hq₀l) (hq₀u.trans_lt hq₂) μ hμ hopt
    have h := hNearby hq₀l hq₀u hql hqu hLog F (hBase hq₀l hq₀u F hF hOptF)
    have heq (j : ℕ) : (F.atParameter q).outP j =
        scheduleLawOutput q (μ : Measure (Continuation 0)) j := by
      rw [scheduleLawOutput_eq_flow]
      rfl
    simpa only [heq] using h

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``lemma2_schedule_uniform_exponential_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "lemma2_schedule_uniform_exponential_bounds depends on disallowed axioms: {extra}"
