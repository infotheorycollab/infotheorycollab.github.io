import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowApproximation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedAvailability
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowMarkovLaw

/-! Realizing an arbitrary censored unit flow by an infinite Markov schedule with
unit-step continuation after the sink. -/

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {N : ℕ}

private def extendPi (F : CensoredFlow q N) (i j : ℕ) : ℝ :=
  if i ≤ N then F.pi i j else if j = i + 1 then F.rho (N + 1) else 0

private theorem sinkRho_nonneg (F : CensoredFlow q N) : 0 ≤ F.rho (N + 1) := by
  rw [← F.in_sum _ (by omega) le_rfl]
  exact Finset.sum_nonneg (fun i _ => F.nonneg i _)

/-- Complete a finite clipped flow by taking every consecutive edge at and after
its sink. The extension has the same finite prefix. -/
def extend (F : CensoredFlow q N) : DAGFlow q where
  pi := F.extendPi
  rho i := if i ≤ N then F.rho i else F.rho (N + 1)
  nonneg i j := by
    unfold extendPi
    split_ifs
    · exact F.nonneg i j
    · exact F.sinkRho_nonneg
    · exact le_rfl
  upper i j hj := by
    by_cases hi : i ≤ N
    · simpa only [extendPi, hi, ↓reduceIte] using F.upper i j hj
    · simp [extendPi, hi, show j ≠ i + 1 by omega]
  rho_zero := by simp [F.rho_zero]
  out_sum i := by
    by_cases hi : i ≤ N
    · simp only [extendPi, hi, ↓reduceIte]
      rw [← F.out_sum i hi]
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      simp only [Finset.mem_Icc, not_and_or, Nat.not_le] at hj
      rcases hj with h | h
      · exact F.upper i j (by omega)
      · exact F.bound i j h
    · simpa only [extendPi, hi, ↓reduceIte] using hasSum_ite_eq (i + 1) (F.rho (N + 1))
  in_sum j hj := by
    by_cases hjs : j ≤ N + 1
    · have heq : (∑ i ∈ Finset.range j, F.extendPi i j) = ∑ i ∈ Finset.range j, F.pi i j :=
        Finset.sum_congr rfl (fun i hi => by
          have h := Finset.mem_range.mp hi
          simp [extendPi, show i ≤ N by omega])
      rw [heq, F.in_sum j hj hjs]
      split_ifs with hjn
      · rfl
      · rw [show j = N + 1 by omega]
    · have hpred : N < j - 1 := by omega
      have hstep : j = (j - 1) + 1 := by omega
      rw [Finset.sum_eq_single (j - 1)]
      · simp [extendPi, not_le_of_gt hpred, ← hstep, show ¬ j ≤ N by omega]
      · intro i _ hi
        by_cases hiN : i ≤ N
        · simp [extendPi, hiN, F.bound i j (by omega)]
        · simp [extendPi, hiN, show j ≠ i + 1 by omega]
      · simp [Finset.mem_range, show j - 1 < j by omega]

/-- Completing and censoring preserves every finite edge entry. -/
theorem extend_censor_pi (F : CensoredFlow q N) (i j : ℕ) :
    (F.extend.censor N).pi i j = F.pi i j := by
  by_cases hj : j ≤ N
  · by_cases hi : i ≤ N
    · simp [DAGFlow.censor, extend, extendPi, hj, hi]
    · have hz := F.upper i j (by omega)
      simp [DAGFlow.censor, extend, extendPi, hj, hi, hz, show j ≠ i + 1 by omega]
  · by_cases hjs : j ≤ N + 1
    · have heq : j = N + 1 := by omega
      subst j
      by_cases hi : i ≤ N
      · have hsum : (∑ j ∈ Finset.range (N + 1), F.pi i j) + F.pi i (N + 1) = F.rho i := by
          have heq : Finset.range (N + 2) = Finset.range (i + 1) ∪ Finset.Icc (i + 1) (N + 1) := by
            ext j
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
            omega
          rw [← Finset.sum_range_succ, heq, Finset.sum_union (by
                rw [Finset.disjoint_left]
                intro j hj1 hj2
                exact (Nat.not_lt_of_ge (Finset.mem_Icc.mp hj2).1) (Finset.mem_range.mp hj1)),
            Finset.sum_eq_zero (fun j hj => F.upper i j (by have := Finset.mem_range.mp hj; omega)),
            zero_add, F.out_sum i hi]
        simp only [DAGFlow.censor, extend, extendPi, hj, hi, ↓reduceIte, and_true]
        linarith
      · rw [F.upper i (N + 1) (by omega)]
        simp [DAGFlow.censor, hj, hi]
    · rw [F.bound i j (by omega)]
      simp [DAGFlow.censor, hj, show j ≠ N + 1 by omega]

/-- Beyond the cutoff the completed flow follows the original geometric law. -/
theorem extend_outP_tail (F : CensoredFlow q N) {j : ℕ} (hj : N + 1 < j) :
    F.extend.outP j = F.rho (N + 1) * geomPMF q j := by
  unfold DAGFlow.outP
  rw [Finset.sum_eq_single (j - 1)]
  · have hN : ¬j - 1 ≤ N := by omega
    have hstep : (j - 1) + 1 = j := by omega
    simp only [extend, extendPi, hN, hstep, ↓reduceIte]
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp only [edgeWeight, xGrid, geomPMF, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
      pow_succ]
    ring
  · intro i _ hi
    change F.extendPi i j * edgeWeight q i j = 0
    unfold extendPi
    split_ifs with hiN hstep
    · rw [F.bound i j hj, zero_mul]
    · omega
    · exact zero_mul _
  · simp [Finset.mem_range, show j - 1 < j by omega]

/-- The Markov completion of a finite prefix always has finite physical mean. -/
theorem extend_finiteMean (F : CensoredFlow q N) (hq0 : 0 < q) (hq1 : q < 1) : F.extend.FiniteMean := by
  let f (j : ℕ) := if j ≤ N + 1 then (j : ℝ) * F.extend.outP j else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := Finset.range (N + 2)) (fun j hj => by
    have h := Finset.mem_range.not.mp hj
    simp [f, show ¬ j ≤ N + 1 by omega])
  have hg := (geomPMF_mean_hasSum hq0 hq1).summable.mul_left (F.rho (N + 1))
  let g (j : ℕ) := if N + 1 < j then F.rho (N + 1) * ((j : ℝ) * geomPMF q j) else 0
  have hgs : Summable g := hg.of_nonneg_of_le
    (fun j => by
      unfold g
      split_ifs
      · exact mul_nonneg F.sinkRho_nonneg (mul_nonneg (Nat.cast_nonneg _) (geomPMF_nonneg hq0 hq1 _))
      · exact le_rfl)
    (fun j => by
      unfold g
      split_ifs
      · exact le_rfl
      · exact mul_nonneg F.sinkRho_nonneg (mul_nonneg (Nat.cast_nonneg _) (geomPMF_nonneg hq0 hq1 _)))
  apply (hf.add hgs).congr
  intro j
  by_cases hj : j ≤ N + 1
  · simp [f, g, hj, not_lt_of_ge hj]
  · simp [f, g, hj, lt_of_not_ge hj, F.extend_outP_tail (lt_of_not_ge hj)]
    ring

/-- The Markov schedule extension realizes each ordinary edge and each
transition to the terminal cutoff with the prescribed probability. -/
theorem extend_markovScheduleLaw_edges (F : CensoredFlow q N) (i j : ℕ) (hj : j ≤ N + 1) :
    (F.extend.markovScheduleLaw (Continuation.traverses i j)).toReal = F.pi i j := by
  change (Continuation.flowOfMeasure q F.extend.markovScheduleLaw).pi i j = F.pi i j
  rw [F.extend.markovScheduleLaw_flow]
  by_cases hi : i ≤ N
  · simp [extend, extendPi, hi]
  · rw [F.upper i j (by omega), F.extend.upper i j (by omega)]

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``CensoredFlow.extend_censor_pi, ``CensoredFlow.extend_finiteMean,
      ``CensoredFlow.extend_markovScheduleLaw_edges] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
