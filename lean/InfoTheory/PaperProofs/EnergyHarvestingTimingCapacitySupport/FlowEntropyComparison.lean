import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment

/-! Entropy concavity for the conditional output of a unit attempt flow. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A finite entropy column is at most the entropy of its marginal mass.
Visit mass below one contributes the missing weight at the value zero. -/
theorem DAGFlow.condEnt_column_le_margEnt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (j : ℕ) :
    (∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)) ≤ negMulLog (F.outP j) := by
  by_cases hz : F.outP j = 0
  · rw [hz, negMulLog_zero]
    apply Finset.sum_nonpos
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    have hp : F.pi i j * edgeWeight q i j ≤ F.outP j :=
      Finset.single_le_sum (fun k hk => mul_nonneg (F.nonneg k j)
        (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hk)).le) hi
    rw [hz] at hp
    have hpi : F.pi i j = 0 := le_antisymm (nonpos_of_mul_nonpos_left hp
      (edgeWeight_pos hq0 hq1 hij)) (F.nonneg _ _)
    rw [hpi, zero_mul]
  · let p := F.outP j
    have hp : 0 < p := lt_of_le_of_ne (F.outP_nonneg hq0 hq1 j) (Ne.symm hz)
    have hj : 1 ≤ j := by
      by_contra! h
      have h0 : j = 0 := by omega
      subst j
      exact hz F.outP_zero
    have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
        negMulLog (edgeWeight q i j) ≤
          edgeWeight q i j * (-Real.log p) - edgeWeight q i j + p := by
      have hw := edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)
      have hb := bregman_nonneg hw.le hp
      rw [bregman, ite_eq_right hw.ne', Real.log_div hw.ne' hp.ne'] at hb
      unfold negMulLog
      linarith
    have hsum := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hterm i hi) (F.nonneg i j))
    simp_rw [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      at hsum
    change _ ≤ p * (-Real.log p) - p + (∑ i ∈ Finset.range j, F.pi i j) * p at hsum
    rw [F.in_sum j hj] at hsum
    have hr := mul_le_of_le_one_left hp.le (F.rho_le_one j)
    change _ ≤ -(p * Real.log p)
    linarith

theorem DAGFlow.condEnt_le_margEnt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (hF : F.FiniteMean) : F.condEnt ≤ F.margEnt := by
  exact (F.condEnt_summable hq0 hq1 hF).tsum_le_tsum (F.condEnt_column_le_margEnt hq0 hq1)
    ((F.toDistN hq0 hq1).summable_entropy hF)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.condEnt_le_margEnt
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.condEnt_le_margEnt depends on disallowed axioms: {extra}"
