import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanSchedule

/-! The Bellman potential at an optimal output. The root is bounded above by
testing deterministic schedules and below by summing against the optimal flow. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

variable {q : ℝ}

private lemma summable_abs_bellmanV (hq0 : 0 < q) (hq1 : q < 1) {c C₀ : ℝ} {z : ℕ → ℝ}
    (hc : 0 < c) (hzlo : ∀ j : ℕ, 1 ≤ j → -c * (j : ℝ) ≤ z j)
    (hzhi : ∀ j : ℕ, 1 ≤ j → z j ≤ C₀) : Summable fun i => |bellmanV q z i| := by
  obtain ⟨K, hK, hb⟩ := bellmanV_abs_le hq0 hq1 hc hzlo hzhi
  have hx := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - q)
    (by linarith : 1 - q < 1)).summable
  have hix := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖1 - q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)).summable
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) hb
  convert (hx.add hix).mul_left K using 1
  ext i
  simp only [xGrid]
  ring

private lemma Continuation.hasSum_slack (hq0 : 0 < q) (hq1 : q < 1)
    {c C₀ : ℝ} {z : ℕ → ℝ} (hc : 0 < c) (hzlo : ∀ j : ℕ, 1 ≤ j → -c * (j : ℝ) ≤ z j)
    (hzhi : ∀ j : ℕ, 1 ≤ j → z j ≤ C₀) {i : ℕ} (C : Continuation i) (hC : C.FiniteMean q) :
    HasSum (fun k => edgeSlack q (bellmanV q z) z (C.s k) (C.s (k + 1)))
      (bellmanV q z i - C.reward q z) := by
  let V := bellmanV q z
  have hdecay : Tendsto V atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using (summable_abs_bellmanV hq0 hq1 hc hzlo hzhi).tendsto_atTop_zero
  have hzero : Tendsto (fun n => V (C.s n)) atTop (𝓝 0) :=
    hdecay.comp C.strictMono.tendsto_atTop
  have hpartial (n : ℕ) :
      (∑ k ∈ Finset.range n, edgeSlack q V z (C.s k) (C.s (k + 1))) =
        V i - V (C.s n) - ∑ k ∈ Finset.range n, edgeReward q z (C.s k) (C.s (k + 1)) := by
    induction n with
    | zero => simp [C.start_eq]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        change _ + (V (C.s n) - (V (C.s (n + 1)) + edgeReward q z (C.s n) (C.s (n + 1)))) = _
        ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k =>
    bellmanV_slack_nonneg hq0 hq1 hc hzlo hzhi (C.strictMono (Nat.lt_succ_self k)))]
  change Tendsto (fun n => ∑ k ∈ Finset.range n, edgeSlack q V z (C.s k) (C.s (k + 1)))
    atTop (𝓝 (V i - C.reward q z))
  simp_rw [hpartial]
  have hR : Tendsto (fun n => ∑ k ∈ Finset.range n, edgeReward q z (C.s k) (C.s (k + 1)))
      atTop (𝓝 (C.reward q z)) :=
    (continuation_reward_summable hq0 hq1 hc hzlo hzhi C hC).hasSum.tendsto_sum_nat
  simpa only [sub_zero] using (tendsto_const_nhds.sub hzero).sub hR

/-- Every node of a full-support optimizing flow has an active outgoing edge. -/
lemma DAGFlow.exists_outgoing_of_full_support (hq0 : 0 < q) (hq1 : q < 1) (P : DAGFlow q)
    (hp : ∀ j, 1 ≤ j → 0 < P.outP j) (i : ℕ) : ∃ j, i < j ∧ 0 < P.pi i j := by
  have hr : 0 < P.rho i := by
    cases i with
    | zero => rw [P.rho_zero]; norm_num
    | succ i =>
      have hout : P.outP (i + 1) ≤ P.rho (i + 1) := by
        rw [DAGFlow.outP, ← P.in_sum (i + 1) (by omega)]
        exact Finset.sum_le_sum (fun k hk => mul_le_of_le_one_right (P.nonneg k _)
          (edgeWeight_lt_one hq0 hq1 (Finset.mem_range.mp hk)).le)
      exact (hp (i + 1) (by omega)).trans_le hout
  have hsome : ∃ j, 0 < P.pi i j := by
    by_contra! h
    have hz (j : ℕ) : P.pi i j = 0 := le_antisymm (h j) (P.nonneg i j)
    have hs := (P.out_sum i).tsum_eq
    simp [hz] at hs
    linarith
  obtain ⟨j, hj⟩ := hsome
  exact ⟨j, lt_of_not_ge (fun h => (ne_of_gt hj) (P.upper i j h)), hj⟩

/-- Bellman Lemma 1(1) at an optimizing flow, given Proposition 2's full support,
potential bound, and variational inequality. Every positive edge and every
node is covered, including node zero. -/
theorem lemma1_bellman_value_at_optimum (hq0 : 0 < q) (hq1 : q < 1)
    (P : DAGFlow q) (hP : P.FiniteMean) (hopt : lagrangian q P = 0)
    (hp : ∀ j : ℕ, 1 ≤ j → 0 < P.outP j)
    (hupper : ∃ C₀ : ℝ, ∀ j : ℕ, 1 ≤ j → zPotential (capNats q) P.outP j ≤ C₀)
    (hvar : ∀ F : DAGFlow q, F.FiniteMean →
      (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) ≤ -lagrangian q F) :
    let z := zPotential (capNats q) P.outP
    let V := bellmanV q z
    (∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, |V i| ≤ K * ((1 : ℝ) + i) * xGrid q i) ∧
      V 0 = 0 ∧
      (∀ i, V i = sSup {v : ℝ | ∃ j : ℕ, i < j ∧ v = branchF q V z j (xGrid q i)}) ∧
      (∀ i j, i < j → 0 ≤ edgeSlack q V z i j) ∧
      (∀ F : DAGFlow q, F.FiniteMean →
        HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V z i j)
          (capNats q * F.mean - F.mutualInfo - (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1))) ∧
      (∀ F : DAGFlow q, F.FiniteMean → lagrangian q F = 0 →
        ∀ i j, i < j → 0 < F.pi i j → edgeSlack q V z i j = 0) ∧
      (∀ i, ∃ j, i < j ∧ edgeSlack q V z i j = 0) := by
  dsimp only
  let c := capNats q
  let z := zPotential c P.outP
  let V := bellmanV q z
  obtain ⟨C₀, hzhi⟩ := hupper
  have hc : 0 < c :=
    (div_pos (Real.log_pos (by norm_num)) (by positivity : 0 < 1 / q + 1)).trans_le
      (capNats_bounds hq0 hq1).1
  have hzlo (j : ℕ) (_ : 1 ≤ j) : -c * (j : ℝ) ≤ z j := by
    have := Real.log_nonpos (P.outP_nonneg hq0 hq1 j) ((P.toDistN hq0 hq1).le_one j)
    unfold z zPotential
    linarith
  have hV := summable_abs_bellmanV hq0 hq1 hc hzlo hzhi
  have hslack (i j : ℕ) (hij : i < j) : 0 ≤ edgeSlack q V z i j :=
    bellmanV_slack_nonneg hq0 hq1 hc hzlo hzhi hij
  have hflow (F : DAGFlow q) (hF : F.FiniteMean) :
      HasSum (fun j => ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V z i j)
        (V 0 + c * F.mean - F.mutualInfo - (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1)) :=
    flow_hasSum_slack hq0 hq1 F P hF hp hV hzhi
  have hsum_nonnegative (F : DAGFlow q) (j : ℕ) :
      0 ≤ ∑ i ∈ Finset.range j, F.pi i j * edgeSlack q V z i j :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (F.nonneg i j) (hslack i j (Finset.mem_range.mp hi)))
  have hkl0 : (P.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) = 0 := by
    unfold DistN.klDiv
    have heq (j : ℕ) : bregman (P.outP j) (P.outP j) = 0 := by
      cases j with
      | zero => simp [P.outP_zero, bregman]
      | succ j => exact (bregman_eq_zero_iff (P.outP_nonneg hq0 hq1 _) (hp _ (by omega))).2 rfl
    change (∑' j, bregman (P.outP j) (P.outP j)) = 0
    simp [heq]
  have hbalance : c * P.mean - P.mutualInfo = 0 := by
    unfold lagrangian at hopt
    linarith
  have hPsum : HasSum (fun j => ∑ i ∈ Finset.range j, P.pi i j * edgeSlack q V z i j) (V 0) := by
    convert hflow P hP using 1
    rw [hkl0, add_sub_assoc, hbalance, add_zero, sub_zero]
  have hroot_nonnegative : 0 ≤ V 0 := by
    rw [← hPsum.tsum_eq]
    exact tsum_nonneg (hsum_nonnegative P)
  have hroot_nonpositive : V 0 ≤ 0 := by
    apply csSup_le
    · exact ⟨_, Continuation.unitStep 0, (Continuation.unitStep_mean_hasSum hq0 hq1 0).summable, rfl⟩
    · rintro _ ⟨C, hC, rfl⟩
      let F := C.pathFlow q
      have hF := C.pathFlow_finiteMean q hC
      have htest := hvar F hF
      have hmi : F.mutualInfo = 0 := C.pathFlow_mutualInfo q
      have hfs := (C.pathFlow_sum_slack q V z _).mp (hflow F hF)
      have hps := C.hasSum_slack hq0 hq1 hc hzlo hzhi hC
      have heq := hfs.unique hps
      unfold lagrangian at htest
      linarith
  have hroot : V 0 = 0 := le_antisymm hroot_nonpositive hroot_nonnegative
  have htight (F : DAGFlow q) (hF : F.FiniteMean) (hfopt : lagrangian q F = 0)
      (i j : ℕ) (hij : i < j) (hpi : 0 < F.pi i j) : edgeSlack q V z i j = 0 := by
    have hkl_nonneg : 0 ≤ (F.toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) := by
      apply tsum_nonneg
      intro k
      cases k with
      | zero => simp [DAGFlow.toDistN, F.outP_zero, P.outP_zero, bregman]
      | succ k => exact bregman_nonneg (F.outP_nonneg hq0 hq1 _) (hp _ (by omega))
    have hkl_nonpos := hvar F hF
    rw [hfopt, neg_zero] at hkl_nonpos
    have hfs := hflow F hF
    rw [le_antisymm hkl_nonpos hkl_nonneg, hroot, zero_add, sub_zero,
      show c * F.mean - F.mutualInfo = 0 by
        unfold lagrangian at hfopt
        linarith] at hfs
    have hterm := Finset.single_le_sum
      (fun k hk => mul_nonneg (F.nonneg k j) (hslack k j (Finset.mem_range.mp hk)))
      (Finset.mem_range.mpr hij)
    have hle := hfs.summable.le_tsum j (fun k _ => hsum_nonnegative F k)
    rw [hfs.tsum_eq] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right (hterm.trans hle) hpi) (hslack i j hij)
  refine ⟨bellmanV_abs_le hq0 hq1 hc hzlo hzhi, hroot, bellmanV_recursion hq0 hq1 hc hzlo hzhi,
    hslack, fun F hF => ?_, htight, fun i => ?_⟩
  · have h := hflow F hF
    simpa only [hroot, zero_add] using h
  · obtain ⟨j, hij, hpi⟩ := P.exists_outgoing_of_full_support hq0 hq1 hp i
    exact ⟨j, hij, htight P hP hopt i j hij hpi⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [``Continuation.pathFlow_finiteMean, ``Continuation.pathFlow_mutualInfo,
      ``DAGFlow.exists_outgoing_of_full_support, ``lemma1_bellman_value_at_optimum] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
