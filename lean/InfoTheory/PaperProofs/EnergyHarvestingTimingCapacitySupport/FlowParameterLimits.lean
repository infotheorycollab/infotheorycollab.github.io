import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowLagrangianSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Coordinatewise limits of the timing flow columns when both the edge
probabilities and the arrival parameter vary. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A polynomial times a decaying exponential on the slot index is summable. -/
theorem summable_nat_pow_mul_exp_neg {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * Real.exp (-b * (j : ℝ))) := by
  have h : ‖Real.exp (-b)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  convert summable_pow_mul_geometric_of_norm_lt_one k h using 1
  ext j
  rw [mul_comm (-b), Real.exp_nat_mul]

namespace DAGFlow

variable {α : Type*} {l : Filter α} {q₀ q : ℝ}
  {F : α → DAGFlow q₀} {P : DAGFlow q₀} {param : α → ℝ}

/-- Uniform exponential output decay gives finite mean and an explicit bound
suitable for bounded-mean flow compactness. -/
theorem finiteMean_of_exponential_bound (D : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1)
    {K b : ℝ} (hb : 0 < b)
    (hBound : ∀ j : ℕ, 1 ≤ j → D.outP j ≤ K * Real.exp (-b * (j : ℝ))) :
    D.FiniteMean ∧ D.mean ≤ K * ∑' j : ℕ, (j : ℝ) * Real.exp (-b * (j : ℝ)) := by
  have hs : Summable (fun j : ℕ => K * ((j : ℝ) * Real.exp (-b * (j : ℝ)))) := by
    simpa only [pow_one] using (summable_nat_pow_mul_exp_neg hb 1).mul_left K
  have h (j : ℕ) : (j : ℝ) * D.outP j ≤ K * ((j : ℝ) * Real.exp (-b * (j : ℝ))) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hBound _ (Nat.succ_pos j)) (Nat.cast_nonneg _)
  have hm := Summable.of_nonneg_of_le
    (fun j : ℕ => mul_nonneg (Nat.cast_nonneg j) (D.outP_nonneg hq0 hq1 j)) h hs
  refine ⟨hm, ?_⟩
  unfold mean
  rw [← tsum_mul_left]
  exact hm.tsum_le_tsum h hs

/-- Edge limits and an arrival parameter limit determine each output
coordinate by its finite incoming sum. -/
theorem tendsto_outP_atParameter (hParam : Tendsto param l (𝓝 q))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j))) (j : ℕ) :
    Tendsto (fun z => ((F z).atParameter (param z)).outP j) l (𝓝 ((P.atParameter q).outP j)) := by
  apply tendsto_finset_sum
  intro i _
  exact (hEdge i j).mul ((hasDerivAt_edgeWeight i j q).continuousAt.tendsto.comp hParam)

/-- Each Lagrangian column is continuous when its individual edge
probabilities, arrival parameter, and time cost converge. -/
theorem tendsto_lagrangianColumn {cost : α → ℝ} {c : ℝ}
    (hParam : Tendsto param l (𝓝 q)) (hCost : Tendsto cost l (𝓝 c))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j))) (j : ℕ) :
    Tendsto (fun z => (F z).lagrangianColumn (cost z) (param z) j) l
      (𝓝 (P.lagrangianColumn c q j)) := by
  have hP := tendsto_outP_atParameter hParam hEdge j
  have hNegLog : Continuous negMulLog := by
    change Continuous (fun x : ℝ => -(x * Real.log x))
    simpa only [Real.negMulLog_eq_neg] using Real.continuous_negMulLog
  have hM := (hNegLog.continuousAt.tendsto.comp hP)
  have hC : Tendsto (fun z => ∑ i ∈ Finset.range j,
      (F z).pi i j * negMulLog (edgeWeight (param z) i j)) l
      (𝓝 (∑ i ∈ Finset.range j, P.pi i j * negMulLog (edgeWeight q i j))) := by
    apply tendsto_finset_sum
    intro i _
    exact (hEdge i j).mul (hNegLog.continuousAt.tendsto.comp
      ((hasDerivAt_edgeWeight i j q).continuousAt.tendsto.comp hParam))
  exact (hM.sub hC).sub (hCost.mul (hP.const_mul (j : ℝ)))

/-- Each derivative column is continuous at a flow with full support and
an interior arrival parameter. Only the logarithms at the limit need positivity. -/
theorem tendsto_lagrangianColumnSlope {cost : α → ℝ} {c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hParam : Tendsto param l (𝓝 q)) (hCost : Tendsto cost l (𝓝 c))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j)))
    (hP : ∀ j : ℕ, 1 ≤ j → 0 < (P.atParameter q).outP j) (j : ℕ) :
    Tendsto (fun z => (F z).lagrangianColumnSlope (cost z) (param z) j) l
      (𝓝 (P.lagrangianColumnSlope c q j)) := by
  apply tendsto_finset_sum
  intro i hi
  have hij := Finset.mem_range.mp hi
  have hCostTerm := hCost.mul_const (j : ℝ)
  have hPL := (Real.continuousAt_log (hP j (by omega)).ne').tendsto.comp
    (tendsto_outP_atParameter hParam hEdge j)
  have hWL := (Real.continuousAt_log (edgeWeight_pos hq0 hq1 hij).ne').tendsto.comp
    ((hasDerivAt_edgeWeight i j q).continuousAt.tendsto.comp hParam)
  have hPoly : Continuous (fun s : ℝ => -(i : ℝ) * (1 - s) ^ (i - 1) +
      (j : ℝ) * (1 - s) ^ (j - 1)) := by fun_prop
  have hFormula (s : ℝ) := (hasDerivAt_edgeWeight i j s).deriv
  have hDeriv : Tendsto (fun z => deriv (fun s => edgeWeight s i j) (param z)) l
      (𝓝 (deriv (fun s => edgeWeight s i j) q)) := by
    simpa only [hFormula, Function.comp_def] using hPoly.continuousAt.tendsto.comp hParam
  exact ((hEdge i j).mul hDeriv).mul ((hWL.sub hPL).sub hCostTerm)


/-- Convergence of the full Lagrangian under a common summable bound for
the individual destination contributions. -/
theorem tendsto_lagrangian_atParameter {cost : α → ℝ} {c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hParam : Tendsto param l (𝓝 q)) (hCost : Tendsto cost l (𝓝 c))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j)))
    (hP : (P.atParameter q).FiniteMean)
    (hF : ∀ᶠ z in l, 0 < param z ∧ param z < 1 ∧ ((F z).atParameter (param z)).FiniteMean)
    {bound : ℕ → ℝ} (hSum : Summable bound)
    (hBound : ∀ᶠ z in l, ∀ j, |(F z).lagrangianColumn (cost z) (param z) j| ≤ bound j) :
    Tendsto (fun z => ((F z).atParameter (param z)).mutualInfo -
      cost z * ((F z).atParameter (param z)).mean) l
      (𝓝 ((P.atParameter q).mutualInfo - c * (P.atParameter q).mean)) := by
  have h := tendsto_tsum_of_dominated_convergence hSum (tendsto_lagrangianColumn hParam hCost hEdge)
    (by simpa only [Real.norm_eq_abs] using hBound)
  rw [P.tsum_lagrangianColumn c hq0 hq1 hP] at h
  apply h.congr'
  filter_upwards [hF] with z hz
  exact (F z).tsum_lagrangianColumn (cost z) hz.1 hz.2.1 hz.2.2

/-- A common summable bound on the derivative columns allows the limits
of the edge and parameter sequences to pass through their infinite sum. -/
theorem tendsto_tsum_lagrangianColumnSlope {cost : α → ℝ} {c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hParam : Tendsto param l (𝓝 q)) (hCost : Tendsto cost l (𝓝 c))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j)))
    (hP : ∀ j : ℕ, 1 ≤ j → 0 < (P.atParameter q).outP j)
    {bound : ℕ → ℝ} (hSum : Summable bound)
    (hBound : ∀ᶠ z in l, ∀ j, |(F z).lagrangianColumnSlope (cost z) (param z) j| ≤ bound j) :
    Tendsto (fun z => ∑' j, (F z).lagrangianColumnSlope (cost z) (param z) j) l
      (𝓝 (∑' j, P.lagrangianColumnSlope c q j)) :=
  tendsto_tsum_of_dominated_convergence hSum
    (tendsto_lagrangianColumnSlope hq0 hq1 hParam hCost hEdge hP)
    (by simpa only [Real.norm_eq_abs] using hBound)

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``summable_nat_pow_mul_exp_neg, ``DAGFlow.finiteMean_of_exponential_bound,
      ``DAGFlow.tendsto_outP_atParameter, ``DAGFlow.tendsto_lagrangianColumn,
      ``DAGFlow.tendsto_lagrangianColumnSlope, ``DAGFlow.tendsto_lagrangian_atParameter,
      ``DAGFlow.tendsto_tsum_lagrangianColumnSlope] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
