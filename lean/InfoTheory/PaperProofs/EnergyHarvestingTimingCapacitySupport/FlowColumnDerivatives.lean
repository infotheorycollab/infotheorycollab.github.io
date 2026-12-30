import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowReweighting
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Derivatives of the destination columns of a graph flow when its arrival
parameter changes and its edge probabilities remain fixed. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

variable {q₀ : ℝ}

/-- Differentiate the finite incoming weighted sum at one destination. -/
theorem hasDerivAt_outP_atParameter (F : DAGFlow q₀) (q : ℝ) (j : ℕ) :
    HasDerivAt (fun s => (F.atParameter s).outP j)
      (∑ i ∈ Finset.range j, F.pi i j * deriv (fun s => edgeWeight s i j) q) q :=
  HasDerivAt.fun_sum fun i _ => by
    rw [(hasDerivAt_edgeWeight i j q).deriv]
    exact (hasDerivAt_edgeWeight i j q).const_mul (F.pi i j)

/-- For a fixed time cost, the destination contribution to the Lagrangian
has derivative given by the weighted logarithmic ratios in its incoming column. -/
theorem hasDerivAt_lagrangian_column (F : DAGFlow q₀) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c : ℝ) (j : ℕ) (hp : 0 < (F.atParameter q).outP j) :
    HasDerivAt (fun s =>
      negMulLog ((F.atParameter s).outP j) -
        (∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight s i j)) -
        c * ((j : ℝ) * (F.atParameter s).outP j))
      (∑ i ∈ Finset.range j, F.pi i j * deriv (fun s => edgeWeight s i j) q *
        (Real.log (edgeWeight q i j) - Real.log ((F.atParameter q).outP j) - c * j)) q := by
  have hP := F.hasDerivAt_outP_atParameter q j
  have hmarg : HasDerivAt (fun s => negMulLog ((F.atParameter s).outP j))
      ((-Real.log ((F.atParameter q).outP j) - 1) *
        ∑ i ∈ Finset.range j, F.pi i j * deriv (fun s => edgeWeight s i j) q) q := by
    simpa only [Real.negMulLog_eq_neg, negMulLog, Function.comp_def] using
      (Real.hasDerivAt_negMulLog hp.ne').comp q hP
  have hcond : HasDerivAt
      (fun s => ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight s i j))
      (∑ i ∈ Finset.range j, F.pi i j *
        ((-Real.log (edgeWeight q i j) - 1) * deriv (fun s => edgeWeight s i j) q)) q := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hw := (hasDerivAt_edgeWeight i j q)
    rw [hw.deriv]
    simpa only [Real.negMulLog_eq_neg, negMulLog, Function.comp_apply] using
      ((Real.hasDerivAt_negMulLog (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).ne').comp q
        hw).const_mul (F.pi i j)
  convert (hmarg.sub hcond).sub ((hP.const_mul (j : ℝ)).const_mul c) using 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.hasDerivAt_outP_atParameter, ``DAGFlow.hasDerivAt_lagrangian_column] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
