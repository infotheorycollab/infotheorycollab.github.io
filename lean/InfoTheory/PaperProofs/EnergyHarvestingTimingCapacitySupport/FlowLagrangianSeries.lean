import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowColumnDerivatives
import Mathlib.Analysis.Calculus.SmoothSeries

/-! For a fixed attempt flow and a fixed time cost, the Lagrangian is a
series over destinations. A summable bound charges its parameter derivative
one destination at a time. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

variable {q₀ : ℝ}

/-- The contribution of destination `j` to information minus time cost. -/
def lagrangianColumn (F : DAGFlow q₀) (c q : ℝ) (j : ℕ) : ℝ :=
  negMulLog ((F.atParameter q).outP j) -
    (∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)) -
    c * ((j : ℝ) * (F.atParameter q).outP j)

/-- The partial derivative of the Lagrangian contribution with respect to
the arrival parameter, with fixed timing cost and fixed edge probabilities. -/
def lagrangianColumnSlope (F : DAGFlow q₀) (c q : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, F.pi i j * deriv (fun s => edgeWeight s i j) q *
    (Real.log (edgeWeight q i j) - Real.log ((F.atParameter q).outP j) - c * j)

private theorem lagrangianColumn_summable (F : DAGFlow q₀) (c : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hF : (F.atParameter q).FiniteMean) :
    Summable (F.lagrangianColumn c q) := by
  let D := F.atParameter q
  have hm := (D.toDistN hq0 hq1).summable_entropy hF
  have hc := D.condEnt_summable hq0 hq1 hF
  exact (hm.sub hc).sub (hF.mul_left c)

/-- The destination decomposition of the mutual information minus time cost. -/
theorem tsum_lagrangianColumn (F : DAGFlow q₀) (c : ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hF : (F.atParameter q).FiniteMean) :
    (∑' j, F.lagrangianColumn c q j) =
      (F.atParameter q).mutualInfo - c * (F.atParameter q).mean := by
  let D := F.atParameter q
  have hm := (D.toDistN hq0 hq1).summable_entropy hF
  have hc := D.condEnt_summable hq0 hq1 hF
  change Summable (fun j : ℕ => negMulLog (D.outP j)) at hm
  have ht : Summable (fun j : ℕ => c * ((j : ℝ) * D.outP j)) := hF.mul_left c
  calc
    _ = (∑' j : ℕ, (negMulLog (D.outP j) -
        ∑ i ∈ Finset.range j, D.pi i j * negMulLog (edgeWeight q i j))) -
        (∑' j : ℕ, c * ((j : ℝ) * D.outP j)) := (hm.sub hc).tsum_sub ht
    _ = _ := by
      rw [hm.tsum_sub hc, tsum_mul_left]
      rfl

/-- Differentiate the full Lagrangian on an open interval where the positive
output probabilities have a summable bound on their cost column derivatives. -/
theorem hasDerivAt_lagrangian_of_dominated (F : DAGFlow q₀) (c : ℝ)
    {a b q : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hq : q ∈ Set.Ioo a b)
    (hF : ∀ s ∈ Set.Ioo a b, (F.atParameter s).FiniteMean)
    (hP : ∀ s ∈ Set.Ioo a b, ∀ j : ℕ, 1 ≤ j → 0 < (F.atParameter s).outP j)
    (u : ℕ → ℝ) (hu : Summable u)
    (hBound : ∀ j s, s ∈ Set.Ioo a b → |F.lagrangianColumnSlope c s j| ≤ u j) :
    HasDerivAt (fun s => (F.atParameter s).mutualInfo - c * (F.atParameter s).mean)
      (∑' j, F.lagrangianColumnSlope c q j) q := by
  have hDeriv (j : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      HasDerivAt (fun t => F.lagrangianColumn c t j) (F.lagrangianColumnSlope c s j) s := by
    cases j with
    | zero =>
      simpa only [lagrangianColumn, lagrangianColumnSlope, outP_zero, negMulLog_zero,
        Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, Nat.cast_zero] using
        hasDerivAt_const s (0 : ℝ)
    | succ j =>
      exact F.hasDerivAt_lagrangian_column (ha.trans_lt hs.1) (hs.2.trans_le hb) c _ (hP s hs _ (by omega))
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo a b).isPreconnected
    hDeriv (fun j s hs => by simpa only [Real.norm_eq_abs] using hBound j s hs)
    hq (F.lagrangianColumn_summable c (ha.trans_lt hq.1) (hq.2.trans_le hb) (hF q hq)) hq
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hq] with s hs
  exact (F.tsum_lagrangianColumn c (ha.trans_lt hs.1) (hs.2.trans_le hb) (hF s hs)).symm

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.tsum_lagrangianColumn, ``DAGFlow.hasDerivAt_lagrangian_of_dominated] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
