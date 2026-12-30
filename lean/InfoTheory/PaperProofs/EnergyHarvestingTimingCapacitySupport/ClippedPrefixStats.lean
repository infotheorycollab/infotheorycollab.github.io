import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy

/-! Finite prefix output statistics determine the marginal Lagrangian when the
remainder of the output has the geometric law that attains the Gibbs bound. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

variable {q : ℝ} {N : ℕ}

theorem DistN.prefixEntropy_eq (d : DistN) (F : CensoredFlow q N)
    (hp : ∀ j, j ≤ N → F.outP j = d.p j) (hs : F.outP (N + 1) = d.surv N) :
    (∑ j ∈ Finset.range (N + 1), negMulLog (d.p j)) + negMulLog (d.surv N) = F.margEnt := by
  have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp), d.zero_eq, negMulLog_zero, zero_add, CensoredFlow.margEnt,
    hI, Finset.sum_insert (by simp), hs, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => congrArg negMulLog (hp j (Finset.mem_Icc.mp hj).2).symm)

theorem DistN.prefixMean_eq (d : DistN) (F : CensoredFlow q N)
    (hp : ∀ j, j ≤ N → F.outP j = d.p j) (hs : F.outP (N + 1) = d.surv N) :
    (∑ j ∈ Finset.range (N + 1), (j : ℝ) * d.p j) + ((N + 1 : ℕ) : ℝ) * d.surv N = F.meanCost := by
  have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add, CensoredFlow.meanCost,
    hI, Finset.sum_insert (by simp), hs, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => congrArg ((j : ℝ) * ·) (hp j (Finset.mem_Icc.mp hj).2).symm)

theorem DistN.prefixSink_eq (d : DistN) (F : CensoredFlow q N)
    (hp : ∀ j, j ≤ N → F.outP j = d.p j) : F.outP (N + 1) = d.surv N := by
  have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h := F.outP_sum_one
  rw [hI, Finset.sum_insert (by simp)] at h
  rw [d.surv_eq_one_sub_sum, hr, Finset.sum_insert (by simp), d.zero_eq, zero_add]
  have hsum : (∑ j ∈ Finset.Icc 1 N, F.outP j) = ∑ j ∈ Finset.Icc 1 N, d.p j :=
    Finset.sum_congr rfl (fun j hj => hp j (Finset.mem_Icc.mp hj).2)
  rw [hsum] at h
  linarith

/-- A geometric continuation attains the terminal entropy-minus-waiting-cost
bound, including the finite prefix cost and entropy. -/
theorem DistN.geometricTail_lagrangian_eq (d : DistN) (hd : d.FiniteMean) (F : CensoredFlow q N)
    (hp : ∀ j, j ≤ N → F.outP j = d.p j) {x : ℝ} (hx : 0 < x) (hs : 0 < d.surv N)
    (htail : ∀ k : ℕ, d.p (k + (N + 1)) =
      d.surv N * (1 - Real.exp (-x)) * Real.exp (-x * (k : ℝ))) :
    d.entropy - x * d.mean = F.margEnt - x * F.meanCost - F.survMass * Real.log (1 - Real.exp (-x)) := by
  let m := N + 1
  let s := d.surv N
  let u := 1 - Real.exp (-x)
  let f (t : ℕ) := negMulLog (d.p t) - x * ((t : ℝ) * d.p t)
  let K := -x * (m : ℝ) - Real.log s - Real.log u
  have hu : 0 < u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have heq (k : ℕ) : f (k + m) = K * d.p (k + m) := by
    have hlog : Real.log (d.p (k + m)) = Real.log s + Real.log u - x * (k : ℝ) := by
      rw [htail, Real.log_mul (mul_pos hs hu).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul hs.ne' hu.ne']
      ring
    unfold f K negMulLog
    rw [hlog, Nat.cast_add]
    ring
  have hf : HasSum f (d.entropy - x * d.mean) := ((d.summable_entropy hd).hasSum).sub (hd.hasSum.mul_left x)
  have ht := (hasSum_nat_add_iff' m).mpr hf
  have h := ht.unique ((((d.surv_hasSum N).mul_left K).congr_fun heq))
  change d.entropy - x * d.mean - (∑ j ∈ Finset.range m, f j) = K * s at h
  have hS := d.prefixSink_eq F hp
  have hSurv : F.survMass = s := hS
  have hE := d.prefixEntropy_eq F hp hS
  have hM := d.prefixMean_eq F hp hS
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [hSurv]
  change _ = _ - _ - s * Real.log u
  unfold K at h
  have hEs : negMulLog s = -(s * Real.log s) := rfl
  change (∑ j ∈ Finset.range m, negMulLog (d.p j)) + negMulLog s = F.margEnt at hE
  change (∑ j ∈ Finset.range m, (j : ℝ) * d.p j) + (m : ℝ) * s = F.meanCost at hM
  rw [hEs] at hE
  linarith [congrArg (x * ·) hM]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DistN.prefixSink_eq, ``DistN.geometricTail_lagrangian_eq] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
