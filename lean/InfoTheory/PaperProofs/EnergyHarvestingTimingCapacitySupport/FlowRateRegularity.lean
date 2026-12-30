import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowRateDerivative
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowRateLimits

/-! Uniform local output estimates justify differentiating the full rate
with the attempt probabilities held fixed. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

/-- The partial derivative of the achieved rate under the uniform output
bounds of Lemma 2. The cost in the derivative column is frozen at the
achieved rate at the evaluation point. -/
theorem hasDerivAt_rate_of_local_output_bounds {q₀ a b q K B d : ℝ} (F : DAGFlow q₀)
    (ha : 0 < a) (hb : b < 1) (hq : q ∈ Set.Ioo a b) (hK : 0 < K) (hd : 0 < d)
    (hLocal : ∀ s ∈ Set.Ioo a b, ∀ j : ℕ, 1 ≤ j →
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ (F.atParameter s).outP j ∧
        (F.atParameter s).outP j ≤ K * Real.exp (-d * (j : ℝ))) :
    HasDerivAt (fun s => (F.atParameter s).rate)
      (F.rateSlope q) q := by
  let c := (F.atParameter q).rate
  let C := 1 / ((1 - b) * a)
  let U := |Real.log a| + |Real.log (1 - b)| + |Real.log K| + |B| + |c|
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hUpper (s : ℝ) (hs : s ∈ Set.Ioo a b) (j : ℕ) :
      (F.atParameter s).outP j ≤ K * Real.exp (-d * (j : ℝ)) := by
    cases j with
    | zero => simp only [outP_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; exact hK.le
    | succ j => exact (hLocal s hs _ (Nat.succ_pos j)).2
  have hF (s : ℝ) (hs : s ∈ Set.Ioo a b) : (F.atParameter s).FiniteMean :=
    ((F.atParameter s).finiteMean_of_exponential_bound (ha.trans hs.1) (hs.2.trans hb)
      hd (fun j _ => hUpper s hs j)).1
  have hP (s : ℝ) (hs : s ∈ Set.Ioo a b) (j : ℕ) (hj : 1 ≤ j) :
      0 < (F.atParameter s).outP j :=
    (mul_pos (inv_pos.mpr hK) (Real.exp_pos _)).trans_le (hLocal s hs j hj).1
  have hSum := summable_nat_pow_mul_exp_neg hd 2
  have hMeanBound (j : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      |(j : ℝ) * deriv (fun t => (F.atParameter t).outP j) s| ≤
        (C * K) * ((j : ℝ) ^ 2 * Real.exp (-d * (j : ℝ))) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    calc
      _ ≤ (j : ℝ) * (C * (j : ℝ) * (F.atParameter s).outP j) :=
        mul_le_mul_of_nonneg_left
          (F.abs_deriv_outP_atParameter_le ha hs.1.le hs.2.le hb j) (Nat.cast_nonneg _)
      _ = C * (j : ℝ) ^ 2 * (F.atParameter s).outP j := by ring
      _ ≤ C * (j : ℝ) ^ 2 * (K * Real.exp (-d * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hUpper s hs j) (mul_nonneg hC (sq_nonneg _))
      _ = _ := by ring
  have hLagBound (j : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      |F.lagrangianColumnSlope c s j| ≤ (C * U * K) * ((j : ℝ) ^ 2 * Real.exp (-d * (j : ℝ))) := by
    have hBound := F.abs_lagrangianColumnSlope_le ha hs.1.le hs.2.le hb hK c
      (fun j hj => (hLocal s hs j hj).1) j
    calc
      _ ≤ C * U * (j : ℝ) ^ 2 * (F.atParameter s).outP j := hBound
      _ ≤ C * U * (j : ℝ) ^ 2 * (K * Real.exp (-d * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hUpper s hs j) (mul_nonneg (mul_nonneg hC hU) (sq_nonneg _))
      _ = _ := by ring
  have hMean := F.hasDerivAt_mean_of_dominated hq (hF q hq) _ (hSum.mul_left (C * K)) hMeanBound
  have hLag := F.hasDerivAt_lagrangian_of_dominated c ha.le hb.le hq hF hP _
    (hSum.mul_left (C * U * K)) hLagBound
  have hMean0 := zero_lt_one.trans_le (((F.atParameter q).toDistN (ha.trans hq.1)
    (hq.2.trans hb)).mean_ge_one (hF q hq))
  exact F.hasDerivAt_rate_of_lagrangian hMean0.ne' hMean hLag

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.hasDerivAt_rate_of_local_output_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.hasDerivAt_rate_of_local_output_bounds depends on disallowed axioms: {extra}"
