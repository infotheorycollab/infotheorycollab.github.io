import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! The BEC(1/2), lambda(z)=z, rho(z)=z^2 density-evolution recursion
is a counterexample to a strict stability condition being necessary. -/

namespace InfoTheory.PaperProofs.UncoupledLdpcStabilityCounterexample

/-- Exact erasure-probability recursion for the specified degree pair. -/
noncomputable def erasure : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => erasure n - (erasure n)^2 / 2

theorem erasure_bounds (n : ℕ) : 0 ≤ erasure n ∧ erasure n ≤ 1 / 2 := by
  induction n with
  | zero => norm_num [erasure]
  | succ n ih =>
    rw [erasure]
    constructor <;> nlinarith [sq_nonneg (erasure n),
      mul_nonneg ih.1 (show (0 : ℝ) ≤ 1 - erasure n by linarith)]

theorem erasure_decodes : Filter.Tendsto erasure Filter.atTop (nhds 0) := by
  have ha : Antitone erasure := antitone_nat_of_succ_le fun n => by
    rw [erasure]
    nlinarith [sq_nonneg (erasure n)]
  let l := ⨅ n, erasure n
  have hl : Filter.Tendsto erasure Filter.atTop (nhds l) :=
    tendsto_atTop_ciInf ha ⟨0, Set.forall_mem_range.mpr fun n => (erasure_bounds n).1⟩
  have hs : Filter.Tendsto (fun n => erasure (n + 1)) Filter.atTop (nhds l) :=
    hl.comp (Filter.tendsto_add_atTop_nat 1)
  have ht : Filter.Tendsto (fun n => erasure n - erasure n ^ 2 / 2)
      Filter.atTop (nhds (l - l ^ 2 / 2)) := hl.sub ((hl.pow 2).div_const 2)
  have he : l = l - l ^ 2 / 2 := tendsto_nhds_unique hs (by simpa only [erasure] using ht)
  have hz : l = 0 := by nlinarith [sq_nonneg l]
  simpa [hz] using hl

/-- The BEC Bhattacharyya value, variable derivative and check derivative
multiply to one, while the exact density-evolution recursion converges to zero. -/
theorem equality_stability_decodes :
    (1 / 2 : ℝ) * 1 * 2 = 1 ∧
      Filter.Tendsto erasure Filter.atTop (nhds 0) := by
  exact ⟨by norm_num, erasure_decodes⟩

end InfoTheory.PaperProofs.UncoupledLdpcStabilityCounterexample

open Lean InfoTheory.PaperProofs.UncoupledLdpcStabilityCounterexample in
run_cmd do
  for result in [``erasure_bounds, ``erasure_decodes, ``equality_stability_decodes] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
