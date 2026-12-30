import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowLagrangianSeries

/-! On the active edges of an optimal flow, the logarithmic ratio in the
Lagrangian derivative is the Bellman secant slope. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A tight Bellman edge has the secant coefficient in the printed
capacity derivative identity. -/
theorem secantSlope_eq_logRatio_of_tight {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (V p : ℕ → ℝ) {i j : ℕ} (hij : i < j)
    (htight : edgeSlack q V (zPotential c p) i j = 0) :
    secantSlope q V i j = Real.log (edgeWeight q i j) - Real.log (p j) - c * j := by
  unfold secantSlope
  apply (div_eq_iff (edgeWeight_pos hq0 hq1 hij).ne').mpr
  change V i - (V j + edgeWeight q i j * (Real.log (edgeWeight q i j) + zPotential c p j)) = 0
    at htight
  unfold zPotential at htight
  nlinarith

/-- For an actual optimizing flow, the derivative of each destination
column is a finite sum of edge derivatives times the active secants. -/
theorem DAGFlow.optimal_lagrangianColumnSlope {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (V : ℕ → ℝ)
    (hTight : ∀ i j, i < j → 0 < F.pi i j →
      edgeSlack q V (zPotential (capNats q) F.outP) i j = 0) (j : ℕ) :
    F.lagrangianColumnSlope (capNats q) q j =
      ∑ i ∈ Finset.range j, F.pi i j *
        (((j : ℝ) * (1 - q) ^ (j - 1)) - ((i : ℝ) * (1 - q) ^ (i - 1))) *
        secantSlope q V i j := by
  unfold lagrangianColumnSlope
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Finset.mem_range.mp hi
  rcases (F.nonneg i j).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul]
  · have h := secantSlope_eq_logRatio_of_tight hq0 hq1 V F.outP hij (hTight i j hij hpos)
    change F.pi i j * deriv (fun s => edgeWeight s i j) q *
      (Real.log (edgeWeight q i j) - Real.log (F.outP j) - capNats q * j) = _
    rw [← h, (hasDerivAt_edgeWeight i j q).deriv]
    ring

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``secantSlope_eq_logRatio_of_tight, ``DAGFlow.optimal_lagrangianColumnSlope] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
