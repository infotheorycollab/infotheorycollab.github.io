import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow

/-! A positive lower bound on the timing rate gives a common mean bound. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The geometric entropy bound controls the mean uniformly over flows with
rate at least a fixed positive amount. -/
theorem exists_dagFlow_mean_bound_of_rate {q γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hγ : 0 < γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : DAGFlow q, F.FiniteMean → γ ≤ F.rate → F.mean ≤ M := by
  let x := γ / 2
  let K := -Real.log (1 - Real.exp (-x))
  have hx : 0 < x := half_pos hγ
  have hK : 0 < K := neg_pos.mpr (Real.log_neg
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))) (by linarith [Real.exp_pos (-x)]))
  refine ⟨K / x, div_pos hK hx, fun F hF hRate => ?_⟩
  let P := F.toDistN hq0 hq1
  have hSurv : P.surv 0 = 1 := by rw [P.surv_eq_one_sub_sum]; simp [P.zero_eq]
  have hEnt := P.entropy_sub_cost_le_censor hF 0 hx (hSurv.symm ▸ zero_lt_one)
  simp only [hSurv, Finset.sum_range_one, P.zero_eq, negMulLog_zero, negMulLog_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, sub_zero, one_mul, mul_one, zero_add] at hEnt
  have hEnt' : F.margEnt - x * F.mean ≤ -x + K := by
    change P.entropy - x * P.mean ≤ _
    simpa only [K, sub_eq_add_neg, zero_add] using hEnt
  have hm : 0 < F.mean := one_pos.trans_le (P.mean_ge_one hF)
  have hLo : γ * F.mean ≤ F.margEnt - F.condEnt := (le_div_iff₀ hm).mp hRate
  have hCond : 0 ≤ F.condEnt := tsum_nonneg (fun j => Finset.sum_nonneg (fun i hi =>
    mul_nonneg (F.nonneg i j) (negMulLog_nonneg
      (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le
      (edgeWeight_lt_one hq0 hq1 (Finset.mem_range.mp hi)).le)))
  apply (le_div_iff₀ hx).mpr
  dsimp only [x] at hEnt' ⊢
  linarith only [hLo, hEnt', hCond, hγ]

/-- The same bound applies to every actual finite-mean schedule probability law. -/
theorem exists_scheduleLaw_mean_bound_of_rate {q γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hγ : 0 < γ) : ∃ M : ℝ, 0 < M ∧ ∀ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) →
      γ ≤ scheduleLawRate q (μ : Measure (Continuation 0)) →
      scheduleLawMean q (μ : Measure (Continuation 0)) ≤ M := by
  obtain ⟨M, hM, h⟩ := exists_dagFlow_mean_bound_of_rate hq0 hq1 hγ
  refine ⟨M, hM, fun μ hμ hRate => ?_⟩
  rw [scheduleLawRate_eq_flow hq0 hq1 _ hμ] at hRate
  rw [scheduleLawMean_eq_flow]
  exact h _ ((scheduleLawFiniteMean_iff q _).mp hμ) hRate

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``exists_dagFlow_mean_bound_of_rate, ``exists_scheduleLaw_mean_bound_of_rate] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
