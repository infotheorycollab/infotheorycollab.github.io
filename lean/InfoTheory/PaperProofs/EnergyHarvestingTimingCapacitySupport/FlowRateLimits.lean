import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowLagrangianDomination
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowParameterLimits

/-! The local exponential estimates give convergence of the achieved rate
when both the flow coordinates and its evaluation parameter converge. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

/-- A common exponential upper bound justifies passing through the mean
when the edge probabilities and arrival parameter converge. -/
theorem tendsto_mean_of_exponential_bound {α : Type*} {l : Filter α}
    {q₀ q : ℝ} {F : α → DAGFlow q₀} {P : DAGFlow q₀} {param : α → ℝ}
    (hParam : Tendsto param l (𝓝 q))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j)))
    (hInterior : ∀ᶠ z in l, 0 < param z ∧ param z < 1) {K d : ℝ} (hd : 0 < d)
    (hUpper : ∀ᶠ z in l, ∀ j : ℕ,
      ((F z).atParameter (param z)).outP j ≤ K * Real.exp (-d * (j : ℝ))) :
    Tendsto (fun z => ((F z).atParameter (param z)).mean) l
      (𝓝 ((P.atParameter q).mean)) := by
  have hSum : Summable (fun j : ℕ => K * ((j : ℝ) * Real.exp (-d * (j : ℝ)))) := by
    simpa only [pow_one] using (summable_nat_pow_mul_exp_neg hd 1).mul_left K
  refine tendsto_tsum_of_dominated_convergence hSum
    (fun j => (tendsto_outP_atParameter hParam hEdge j).const_mul (j : ℝ)) ?_
  filter_upwards [hInterior, hUpper] with z hz hUp j
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j)
    (((F z).atParameter (param z)).outP_nonneg hz.1 hz.2 j)), mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hUp j) (Nat.cast_nonneg _)

/-- The timing rate is continuous along varying flows and arrival
parameters with the common upper and lower output bounds of Lemma 2. -/
theorem tendsto_rate_of_local_output_bounds {α : Type*} {l : Filter α}
    {q₀ q₁ q₂ q : ℝ} (hq₁ : 0 < q₁) (hq₂ : q₂ < 1)
    (hql : q₁ ≤ q) (hqu : q ≤ q₂) {F : α → DAGFlow q₀} {P : DAGFlow q₀}
    {param : α → ℝ} (hParam : Tendsto param l (𝓝 q))
    (hEdge : ∀ i j, Tendsto (fun z => (F z).pi i j) l (𝓝 (P.pi i j)))
    (hP : (P.atParameter q).FiniteMean) {K B d : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hLocal : ∀ᶠ z in l, q₁ ≤ param z ∧ param z ≤ q₂ ∧ ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ ((F z).atParameter (param z)).outP j ∧
        ((F z).atParameter (param z)).outP j ≤ K * Real.exp (-d * (j : ℝ))) :
    Tendsto (fun z => ((F z).atParameter (param z)).rate) l (𝓝 ((P.atParameter q).rate)) := by
  let U := |Real.log q₁| + |Real.log (1 - q₂)| + |Real.log K| + |B| + |(0 : ℝ)|
  have hq0 := hq₁.trans_le hql
  have hq1 := hqu.trans_lt hq₂
  have hU0 : 0 ≤ U := by unfold U; positivity
  have hUpper : ∀ᶠ z in l, ∀ j : ℕ,
      ((F z).atParameter (param z)).outP j ≤ K * Real.exp (-d * (j : ℝ)) := by
    filter_upwards [hLocal] with z hz j
    cases j with
    | zero => simp only [outP_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; exact hK.le
    | succ j => exact (hz.2.2 _ (Nat.succ_pos j)).2
  have hF : ∀ᶠ z in l, 0 < param z ∧ param z < 1 ∧ ((F z).atParameter (param z)).FiniteMean := by
    filter_upwards [hLocal, hUpper] with z hz hUp
    have h0 := hq₁.trans_le hz.1
    have h1 := hz.2.1.trans_lt hq₂
    exact ⟨h0, h1, (((F z).atParameter (param z)).finiteMean_of_exponential_bound
      h0 h1 hd (fun j _ => hUp j)).1⟩
  have hSum : Summable (fun j : ℕ => (j : ℝ) * Real.exp (-d * (j : ℝ))) := by
    simpa only [pow_one] using summable_nat_pow_mul_exp_neg hd 1
  have hMean := tendsto_mean_of_exponential_bound hParam hEdge
    (hF.mono (fun _ hz => ⟨hz.1, hz.2.1⟩)) hd hUpper
  have hColBound : ∀ᶠ z in l, ∀ j : ℕ, |(F z).lagrangianColumn 0 (param z) j| ≤
      (U * K) * ((j : ℝ) * Real.exp (-d * (j : ℝ))) := by
    filter_upwards [hLocal, hUpper] with z hz hUp j
    have h := (F z).abs_lagrangianColumn_le hq₁ hz.1 hz.2.1 hq₂ hK 0
      (fun j hj => (hz.2.2 j hj).1) j
    calc
      _ ≤ U * (j : ℝ) * ((F z).atParameter (param z)).outP j := h
      _ ≤ U * (j : ℝ) * (K * Real.exp (-d * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hUp j) (mul_nonneg hU0 (Nat.cast_nonneg _))
      _ = _ := by ring
  have hI : Tendsto (fun z => ((F z).atParameter (param z)).mutualInfo) l
      (𝓝 ((P.atParameter q).mutualInfo)) := by
    simpa only [zero_mul, sub_zero] using
      tendsto_lagrangian_atParameter hq0 hq1 hParam (tendsto_const_nhds (x := (0 : ℝ)))
        hEdge hP hF (hSum.mul_left (U * K)) hColBound
  have hMean0 := zero_lt_one.trans_le (((P.atParameter q).toDistN hq0 hq1).mean_ge_one hP)
  exact hI.div hMean hMean0.ne'

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.tendsto_mean_of_exponential_bound, ``DAGFlow.tendsto_rate_of_local_output_bounds] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
