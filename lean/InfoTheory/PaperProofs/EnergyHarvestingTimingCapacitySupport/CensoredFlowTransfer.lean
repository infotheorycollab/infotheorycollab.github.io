import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowApproximation

/-! Transferring censored flow comparisons to the uncensored model. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The noncrossing rule is preserved even when the later edge is collapsed
into the terminal sink. -/
theorem DAGFlow.censor_nonCrossing {q : ℝ} (F : DAGFlow q) (hF : F.NonCrossing) (n : ℕ)
    {i h j k : ℕ} (hih : i < h) (hhj : h < j) (hjk : j < k) (hk : k ≤ n + 1) :
    (F.censor n).pi i k = 0 ∨ (F.censor n).pi h j = 0 := by
  have hj : j ≤ n := by omega
  have hcol : (F.censor n).pi h j = F.pi h j := by simp [DAGFlow.censor, hj]
  rw [hcol]
  by_cases hkn : k ≤ n
  · simpa [DAGFlow.censor, hkn] using hF i h j k hih hhj hjk
  have hkEq : k = n + 1 := by omega
  subst k
  by_cases hz : F.pi h j = 0
  · exact Or.inr hz
  left
  have hs (r : ℕ) (hr : r ∉ Finset.range (n + 1)) : F.pi i r = 0 :=
    (hF i h j r hih hhj (by simp only [Finset.mem_range] at hr; omega)).resolve_right hz
  have hSum : (∑' r : ℕ, F.pi i r) = ∑ r ∈ Finset.range (n + 1), F.pi i r := tsum_eq_sum hs
  rw [(F.out_sum i).tsum_eq] at hSum
  simp [DAGFlow.censor, show i ≤ n by omega, hSum]

/-- Uniform finite-cutoff entropy gaps survive the limit. For equal output
laws they are also gaps in mutual information, with the sign reversed. -/
theorem DAGFlow.mutualInfo_gap_of_censor_gap {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F G : DAGFlow q) (hF : F.FiniteMean) (hG : G.FiniteMean)
    (hp : ∀ t, F.outP t = G.outP t) {δ : ℝ}
    (hδ : ∀ᶠ n in atTop, δ ≤ (G.censor n).condEnt - (F.censor n).condEnt) :
    δ ≤ F.mutualInfo - G.mutualInfo := by
  have hT : Tendsto (fun n => (G.censor n).condEnt - (F.censor n).condEnt)
      atTop (𝓝 (G.condEnt - F.condEnt)) :=
    (G.censor_condEnt_tendsto hq0 hq1 hG).sub (F.censor_condEnt_tendsto hq0 hq1 hF)
  have hle : δ ≤ G.condEnt - F.condEnt := le_of_tendsto_of_tendsto tendsto_const_nhds hT hδ
  have hEnt : F.margEnt = G.margEnt := tsum_congr (fun t => congrArg negMulLog (hp t))
  unfold DAGFlow.mutualInfo
  linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.censor_nonCrossing, ``DAGFlow.mutualInfo_gap_of_censor_gap] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
