import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowColumnDomination
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowLagrangianSeries

/-! The derivative of each Lagrangian column is bounded by the product of
a quadratic in its destination index and the corresponding output mass. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A logarithmic edge-to-output ratio minus a time cost is bounded
by a linear function of its destination index. -/
theorem abs_logRatio_sub_cost_le {q₁ q₂ q p K B c : ℝ}
    (hq₁ : 0 < q₁) (hql : q₁ ≤ q) (hqu : q ≤ q₂) (hq₂ : q₂ < 1)
    {i j : ℕ} (hij : i < j) (hK : 0 < K) (hp : p ≤ 1)
    (hLower : K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ p) :
    |Real.log (edgeWeight q i j) - Real.log p - c * j| ≤
      (|Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + |c|) * (j : ℝ) := by
  have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hj0 := zero_le_one.trans hj
  have hP := abs_log_probability_le (b := B * (j : ℝ)) hK hp
    (by simpa only [neg_mul] using hLower)
  have hW := abs_log_edgeWeight_le hq₁ hql hqu hq₂ hij
  have hTri := (abs_sub (Real.log (edgeWeight q i j) - Real.log p) (c * (j : ℝ))).trans
    (add_le_add_left (abs_sub (Real.log (edgeWeight q i j)) (Real.log p)) _)
  rw [abs_mul, abs_of_nonneg hj0] at hTri
  refine hTri.trans ?_
  nlinarith [hW, hP, (neg_le_abs (Real.log q₁)).trans
      (le_mul_of_one_le_right (abs_nonneg (Real.log q₁)) hj),
    (le_abs_self (Real.log K)).trans (le_mul_of_one_le_right (abs_nonneg (Real.log K)) hj),
    mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (1 - q₂))) hj0,
    mul_le_mul_of_nonneg_right (le_abs_self B) hj0]

/-- The objective column equals the weighted sum of its logarithmic ratios. -/
theorem DAGFlow.lagrangianColumn_eq_logRatio_sum {q₀ : ℝ} (F : DAGFlow q₀) (c q : ℝ) (j : ℕ) :
    F.lagrangianColumn c q j =
      ∑ i ∈ Finset.range j, F.pi i j * edgeWeight q i j *
        (Real.log (edgeWeight q i j) - Real.log ((F.atParameter q).outP j) - c * j) := by
  unfold lagrangianColumn
  let p := (F.atParameter q).outP j
  change negMulLog p - _ - c * ((j : ℝ) * p) = _
  have hMul (z : ℝ) : z * p = ∑ i ∈ Finset.range j, z * (F.pi i j * edgeWeight q i j) :=
    Finset.mul_sum _ _ _
  simp only [negMulLog]
  rw [show -(p * Real.log p) = (-Real.log p) * p by ring,
    ← mul_assoc c, hMul (-Real.log p), hMul (c * j)]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = F.pi i j * edgeWeight q i j *
    (Real.log (edgeWeight q i j) - Real.log p - c * j)
  ring

/-- The objective column is bounded by a linear function of the destination
index times the output mass. -/
theorem DAGFlow.abs_lagrangianColumn_le {q₀ q₁ q₂ q : ℝ} (F : DAGFlow q₀)
    (hq₁ : 0 < q₁) (hql : q₁ ≤ q) (hqu : q ≤ q₂) (hq₂ : q₂ < 1)
    {K B : ℝ} (hK : 0 < K) (c : ℝ)
    (hLower : ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ (F.atParameter q).outP j)
    (j : ℕ) :
    let U := |Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + |c|
    |F.lagrangianColumn c q j| ≤ U * (j : ℝ) * (F.atParameter q).outP j := by
  rw [F.lagrangianColumn_eq_logRatio_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [DAGFlow.outP, DAGFlow.atParameter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hij := Finset.mem_range.mp hi
  have hq0 := hq₁.trans_le hql
  have hq1 := hqu.trans_lt hq₂
  have hWeight := mul_nonneg (F.nonneg i j) (edgeWeight_pos hq0 hq1 hij).le
  rw [abs_mul, abs_of_nonneg hWeight, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_logRatio_sub_cost_le hq₁ hql hqu hq₂ hij hK
      (((F.atParameter q).toDistN hq0 hq1).le_one j) (hLower j (by omega))) hWeight

/-- The local exponential lower bound on the output controls the logarithmic
ratios in the destination derivative. The derivative bound can then be
summed whenever the output also has the local exponential upper bound. -/
theorem DAGFlow.abs_lagrangianColumnSlope_le {q₀ q₁ q₂ q : ℝ} (F : DAGFlow q₀)
    (hq₁ : 0 < q₁) (hql : q₁ ≤ q) (hqu : q ≤ q₂) (hq₂ : q₂ < 1)
    {K B : ℝ} (hK : 0 < K) (c : ℝ)
    (hLower : ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ (F.atParameter q).outP j)
    (j : ℕ) :
    let U := |Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + |c|
    |F.lagrangianColumnSlope c q j| ≤
      (1 / ((1 - q₂) * q₁)) * U * (j : ℝ) ^ 2 * (F.atParameter q).outP j := by
  let U := |Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + |c|
  let C := 1 / ((1 - q₂) * q₁)
  change _ ≤ C * U * (j : ℝ) ^ 2 * (F.atParameter q).outP j
  have hq0 := hq₁.trans_le hql
  have hq1 := hqu.trans_lt hq₂
  by_cases hjz : j = 0
  · simp [hjz, lagrangianColumnSlope]
  have hScore (i : ℕ) (hij : i < j) :
      |Real.log (edgeWeight q i j) - Real.log ((F.atParameter q).outP j) - c * j| ≤
        U * (j : ℝ) :=
    abs_logRatio_sub_cost_le hq₁ hql hqu hq₂ hij hK
      (((F.atParameter q).toDistN hq0 hq1).le_one j) (hLower j (by omega))
  change |∑ i ∈ Finset.range j, F.pi i j * deriv (fun s => edgeWeight s i j) q *
    (Real.log (edgeWeight q i j) - Real.log ((F.atParameter q).outP j) - c * j)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [DAGFlow.outP, DAGFlow.atParameter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hij := Finset.mem_range.mp hi
  have hd : |deriv (fun s => edgeWeight s i j) q| ≤ C * (j : ℝ) * edgeWeight q i j := by
    rw [(hasDerivAt_edgeWeight i j q).deriv]
    exact abs_deriv_edgeWeight_le hq₁ hql hqu hq₂ hij
  have hnonneg := (abs_nonneg _).trans hd
  simp only [abs_mul, abs_of_nonneg (F.nonneg i j)]
  calc
    _ ≤ F.pi i j * (C * (j : ℝ) * edgeWeight q i j * (U * (j : ℝ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hd (hScore i hij) (abs_nonneg _) hnonneg)
        (F.nonneg i j)
    _ = _ := by ring

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``abs_logRatio_sub_cost_le, ``DAGFlow.lagrangianColumn_eq_logRatio_sum, ``DAGFlow.abs_lagrangianColumn_le,
      ``DAGFlow.abs_lagrangianColumnSlope_le] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
