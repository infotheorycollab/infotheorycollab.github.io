import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowRateRegularity

/-! Convergence of the partial rate derivative under the local output
bounds, allowing the flow and evaluation parameters to vary together. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

/-- The common output bounds dominate the derivative columns by a summable
quadratic-exponential sequence. -/
theorem tendsto_rateSlope_of_local_output_bounds {α : Type*} {l : Filter α}
    {q₀ q₁ q₂ q : ℝ} (hq₁ : 0 < q₁) (hq₂ : q₂ < 1) (hql : q₁ ≤ q) (hqu : q ≤ q₂)
    {F : α → DAGFlow q₀} {P : DAGFlow q₀} {param : α → ℝ}
    (hParam : Tendsto param l (𝓝 q))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j)))
    (hP : (P.atParameter q).FiniteMean)
    (hPos : ∀ j : ℕ, 1 ≤ j → 0 < (P.atParameter q).outP j)
    {K B d : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hLocal : ∀ᶠ z in l, q₁ ≤ param z ∧ param z ≤ q₂ ∧ ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ ((F z).atParameter (param z)).outP j ∧
        ((F z).atParameter (param z)).outP j ≤ K * Real.exp (-d * (j : ℝ))) :
    Tendsto (fun z => (F z).rateSlope (param z)) l (𝓝 (P.rateSlope q)) := by
  let cost (z : α) := ((F z).atParameter (param z)).rate
  let c := (P.atParameter q).rate
  let C := 1 / ((1 - q₂) * q₁)
  let U := |Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + (|c| + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hq0 := hq₁.trans_le hql
  have hq1 := hqu.trans_lt hq₂
  have hCost : Tendsto cost l (𝓝 c) :=
    tendsto_rate_of_local_output_bounds hq₁ hq₂ hql hqu hParam hEdge hP hK hd hLocal
  have hCostBound : ∀ᶠ z in l, |cost z| ≤ |c| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hCost (1 : ℝ) zero_lt_one] with z hz
    have ht : |cost z - c| < 1 := by simpa only [Real.dist_eq] using hz
    calc
      _ = |cost z - c + c| := by rw [sub_add_cancel]
      _ ≤ |cost z - c| + |c| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hUpper : ∀ᶠ z in l, ∀ j : ℕ,
      ((F z).atParameter (param z)).outP j ≤ K * Real.exp (-d * (j : ℝ)) := by
    filter_upwards [hLocal] with z hz j
    cases j with
    | zero => simp only [outP_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; exact hK.le
    | succ j => exact (hz.2.2 _ (Nat.succ_pos j)).2
  have hMean := tendsto_mean_of_exponential_bound hParam hEdge
    (hLocal.mono (fun _ hz => ⟨hq₁.trans_le hz.1, hz.2.1.trans_lt hq₂⟩)) hd hUpper
  have hSum := (summable_nat_pow_mul_exp_neg hd 2).mul_left (C * U * K)
  have hBound : ∀ᶠ z in l, ∀ j : ℕ, |(F z).lagrangianColumnSlope (cost z) (param z) j| ≤
      (C * U * K) * ((j : ℝ) ^ 2 * Real.exp (-d * (j : ℝ))) := by
    filter_upwards [hLocal, hUpper, hCostBound] with z hz hUp hc j
    let V := |Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + |cost z|
    have hV0 : 0 ≤ V := by unfold V; positivity
    have hV : V ≤ U := by dsimp [V, U]; linarith
    have hAbs := (F z).abs_lagrangianColumnSlope_le hq₁ hz.1 hz.2.1 hq₂ hK (cost z)
      (fun j hj => (hz.2.2 j hj).1) j
    have p0 := ((F z).atParameter (param z)).outP_nonneg (hq₁.trans_le hz.1)
      (hz.2.1.trans_lt hq₂) j
    calc
      _ ≤ C * V * (j : ℝ) ^ 2 * ((F z).atParameter (param z)).outP j := hAbs
      _ ≤ C * U * (j : ℝ) ^ 2 * ((F z).atParameter (param z)).outP j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hC)
          (sq_nonneg _)) p0
      _ ≤ C * U * (j : ℝ) ^ 2 * (K * Real.exp (-d * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hUp j) (mul_nonneg (mul_nonneg hC (hV0.trans hV)) (sq_nonneg _))
      _ = _ := by ring
  have hSlope := tendsto_tsum_lagrangianColumnSlope hq0 hq1 hParam hCost hEdge hPos hSum hBound
  have hMean0 := zero_lt_one.trans_le (((P.atParameter q).toDistN hq0 hq1).mean_ge_one hP)
  exact hSlope.div hMean hMean0.ne'

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.tendsto_rateSlope_of_local_output_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.tendsto_rateSlope_of_local_output_bounds depends on disallowed axioms: {extra}"
