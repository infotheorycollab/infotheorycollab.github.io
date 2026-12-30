import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedRelaxation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowApproximation

/-! The optimal geometric continuation bound for the entropy of the tail after censoring. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The tail above the prefix has the total mass of the censored sink. -/
theorem DistN.surv_hasSum (d : DistN) (N : ℕ) : HasSum (fun k => d.p (k + (N + 1))) (d.surv N) := by
  simpa only [d.surv_eq_one_sub_sum] using (hasSum_nat_add_iff' (N + 1)).mpr d.hasSum_one

/-- Entropy cannot increase when the timing tail is collapsed to the sink. -/
theorem DistN.censored_entropy_le (d : DistN) (hd : d.FiniteMean) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), negMulLog (d.p j)) + negMulLog (d.surv N) ≤ d.entropy := by
  let v (k : ℕ) := d.p (k + (N + 1))
  let s := d.surv N
  have hv := d.surv_hasSum N
  have ht := (hasSum_nat_add_iff' (N + 1)).mpr (d.summable_entropy hd).hasSum
  have hterm (k : ℕ) : v k * (-Real.log s) ≤ negMulLog (v k) := by
    by_cases hz : v k = 0
    · simp [hz, negMulLog_zero]
    have hp : 0 < v k := lt_of_le_of_ne (d.nonneg _) (Ne.symm hz)
    have hle : v k ≤ s := by
      change v k ≤ d.surv N
      rw [← hv.tsum_eq]
      exact hv.summable.le_tsum k (fun i _ => d.nonneg _)
    have hlog := Real.log_le_log hp hle
    unfold negMulLog
    nlinarith [mul_le_mul_of_nonneg_left hlog hp.le]
  have hl := hv.mul_right (-Real.log s)
  have h := hl.summable.tsum_le_tsum hterm ht.summable
  rw [hl.tsum_eq, ht.tsum_eq] at h
  change s * (-Real.log s) ≤ d.entropy - _ at h
  change (∑ j ∈ Finset.range (N + 1), negMulLog (d.p j)) + -(s * Real.log s) ≤ d.entropy
  linarith

/-- For fixed prefix masses the tail contribution to entropy minus linear waiting
cost is bounded by the value of the geometric continuation. -/
theorem DistN.entropy_sub_cost_le_censor (d : DistN) (hd : d.FiniteMean) (N : ℕ)
    {x : ℝ} (hx : 0 < x) (hs : 0 < d.surv N) :
    d.entropy - x * d.mean ≤
      (∑ j ∈ Finset.range (N + 1), (negMulLog (d.p j) - x * ((j : ℝ) * d.p j))) +
      (negMulLog (d.surv N) - x * ((N + 1 : ℕ) : ℝ) * d.surv N -
        d.surv N * Real.log (1 - Real.exp (-x))) := by
  let m := N + 1
  let s := d.surv N
  let u := 1 - Real.exp (-x)
  let v (k : ℕ) := d.p (k + m)
  let z (k : ℕ) := (s * u) * Real.exp (-x * (k : ℝ))
  let f (j : ℕ) := negMulLog (d.p j) - x * ((j : ℝ) * d.p j)
  let C := - x * (m : ℝ) - Real.log (s * u)
  have hu : 0 < u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hz (k : ℕ) : 0 < z k := mul_pos (mul_pos hs hu) (Real.exp_pos _)
  have hv : HasSum v s := d.surv_hasSum N
  have hzsum : HasSum z s := by
    have h : HasSum (fun k : ℕ => Real.exp (-x * (k : ℝ))) (1 - Real.exp (-x))⁻¹ := by
      simpa only [Real.exp_nat_mul, mul_comm (-x)] using
        hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
    convert h.mul_left (s * u) using 1
    change s = (s * u) * u⁻¹
    field_simp [hu.ne']
  have hf : HasSum f (d.entropy - x * d.mean) := by
    exact ((d.summable_entropy hd).hasSum).sub (hd.hasSum.mul_left x)
  have hftail := (hasSum_nat_add_iff' m).mpr hf
  have hbound (k : ℕ) : f (k + m) ≤ (C * v k + z k) - v k := by
    have hb := bregman_nonneg (d.nonneg (k + m)) (hz k)
    have hlog : Real.log (z k) = Real.log (s * u) - x * (k : ℝ) := by
      unfold z
      rw [Real.log_mul (mul_pos hs hu).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    change negMulLog (v k) - x * (((k + m : ℕ) : ℝ) * v k) ≤ _
    by_cases h0 : v k = 0
    · simp only [h0, mul_zero, sub_zero, zero_add, negMulLog_zero]
      exact (hz k).le
    · change 0 ≤ bregman (v k) (z k) at hb
      rw [bregman, ite_eq_right h0, Real.log_div h0 (hz k).ne', hlog] at hb
      rw [Nat.cast_add]
      unfold negMulLog C
      linarith only [show 0 ≤ v k * (Real.log (v k) - (Real.log (s * u) - x * (k : ℝ))) - v k + z k from hb]
  have hsumR := ((hv.mul_left C).add hzsum).sub hv
  have hle := hftail.summable.tsum_le_tsum hbound hsumR.summable
  rw [hftail.tsum_eq, hsumR.tsum_eq] at hle
  change d.entropy - x * d.mean - (∑ j ∈ Finset.range m, f j) ≤ C * s + s - s at hle
  have hvalue : C * s + s - s = negMulLog s - x * (m : ℝ) * s - s * Real.log u := by
    unfold C negMulLog
    rw [Real.log_mul hs.ne' hu.ne']
    ring
  rw [hvalue] at hle
  linarith

/-- The censored marginal entropy and slot cost give the terminal Gibbs bound on
an uncensored flow at the same waiting penalty. -/
theorem DAGFlow.margEnt_sub_cost_le_censor {q : ℝ} (F : DAGFlow q) (hF : F.FiniteMean)
    (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) {x : ℝ} (hx : 0 < x)
    (hs : 0 < (F.toDistN hq0 hq1).surv N) :
    F.margEnt - x * F.mean ≤
      (F.censor N).margEnt - x * (F.censor N).meanCost -
        (F.censor N).survMass * Real.log (1 - Real.exp (-x)) := by
  let P := F.toDistN hq0 hq1
  let G := F.censor N
  have h := P.entropy_sub_cost_le_censor hF N hx hs
  have hsets : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
  have hpref : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsink : G.outP (N + 1) = P.surv N := F.censor_outP_sink hq0 hq1 N
  have hp (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : G.outP j = P.p j :=
    F.censor_outP_eq (Finset.mem_Icc.mp hj).2
  have hent : G.margEnt = negMulLog (P.surv N) + ∑ j ∈ Finset.Icc 1 N, negMulLog (P.p j) := by
    unfold CensoredFlow.margEnt
    rw [hsets, Finset.sum_insert hmem, hsink]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => congrArg negMulLog (hp j hj))
  have hmean : G.meanCost = ((N + 1 : ℕ) : ℝ) * P.surv N + ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * P.p j := by
    unfold CensoredFlow.meanCost
    rw [hsets, Finset.sum_insert hmem, hsink]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => congrArg ((j : ℝ) * ·) (hp j hj))
  have hsurv : G.survMass = P.surv N := hsink
  rw [hpref, Finset.sum_insert (by simp), P.zero_eq, negMulLog_zero, mul_zero, mul_zero, sub_zero, zero_add,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  change F.margEnt - x * F.mean ≤ G.margEnt - x * G.meanCost - G.survMass * _
  rw [hent, hmean, hsurv, mul_add]
  exact h.trans_eq (by ring)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DistN.censored_entropy_le, ``DistN.entropy_sub_cost_le_censor,
      ``DAGFlow.margEnt_sub_cost_le_censor] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
