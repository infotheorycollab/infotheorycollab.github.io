import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirst
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Output preservation and entropy convergence for finite censoring. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

variable {q : ℝ}

private def cutResidual (F : DAGFlow q) (n i : ℕ) : ℝ :=
  F.rho i - ∑ j ∈ Finset.range (n + 1), F.pi i j

private lemma censor_pi_before_sink (F : DAGFlow q) {n j : ℕ} (i : ℕ) (hj : j ≤ n) :
    (F.censor n).pi i j = F.pi i j := by
  simp [DAGFlow.censor, hj]

private lemma censor_pi_sink (F : DAGFlow q) (n i : ℕ) (hi : i ≤ n) :
    (F.censor n).pi i (n + 1) = F.cutResidual n i := by
  simp [DAGFlow.censor, cutResidual, hi]

private lemma censoredWeight_before_sink {n j : ℕ} (i : ℕ) (hij : i < j) (hj : j ≤ n) :
    censoredWeight q n i j = edgeWeight q i j := by
  simp [censoredWeight, censoredGrid, edgeWeight, hj, hij.le.trans hj]

private lemma censoredWeight_sink (n i : ℕ) (hi : i ≤ n) :
    censoredWeight q n i (n + 1) = xGrid q i := by
  simp [censoredWeight, censoredGrid, hi]

/-- Censoring preserves every output probability before the sink. -/
theorem censor_outP_eq (F : DAGFlow q) {n j : ℕ} (hj : j ≤ n) : (F.censor n).outP j = F.outP j := by
  unfold CensoredFlow.outP DAGFlow.outP
  exact Finset.sum_congr rfl (fun i hi => by
    rw [F.censor_pi_before_sink i hj, censoredWeight_before_sink i (Finset.mem_range.mp hi) hj])

private lemma weighted_cutResidual (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), F.cutResidual n i * xGrid q i) = (F.toDistN hq0 hq1).surv n := by
  let p := F.toDistN hq0 hq1
  induction n with
  | zero => simp [cutResidual, xGrid, F.rho_zero, F.upper 0 0 le_rfl, DistN.surv_zero]
  | succ n ih =>
    have hlast : F.cutResidual (n + 1) (n + 1) = F.rho (n + 1) := by
      unfold cutResidual
      rw [Finset.sum_eq_zero (fun j hj => F.upper (n + 1) j (by
        have := Finset.mem_range.mp hj
        omega)), sub_zero]
    have hreduce : (∑ i ∈ Finset.range (n + 1), F.cutResidual (n + 1) i * xGrid q i) =
        (∑ i ∈ Finset.range (n + 1), F.cutResidual n i * xGrid q i) -
        ∑ i ∈ Finset.range (n + 1), F.pi i (n + 1) * xGrid q i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold cutResidual
      rw [Finset.sum_range_succ]
      ring
    have hOut : p.p (n + 1) = (∑ i ∈ Finset.range (n + 1), F.pi i (n + 1) * xGrid q i) -
        F.rho (n + 1) * xGrid q (n + 1) := by
      change F.outP (n + 1) = _
      simp only [DAGFlow.outP, edgeWeight, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        F.in_sum (n + 1) (by omega)]
    rw [Finset.sum_range_succ, hlast, hreduce, ih]
    linarith [p.surv_sub_succ n]

/-- The sink carries exactly the output survival probability at the cutoff. -/
theorem censor_outP_sink (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (F.censor n).outP (n + 1) = (F.toDistN hq0 hq1).surv n := by
  unfold CensoredFlow.outP
  calc
    _ = ∑ i ∈ Finset.range (n + 1), F.cutResidual n i * xGrid q i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [F.censor_pi_sink n i hi', censoredWeight_sink n i hi']
    _ = _ := F.weighted_cutResidual hq0 hq1 n

private def sinkEntropy (F : DAGFlow q) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (F.censor n).pi i (n + 1) * negMulLog (xGrid q i)

private lemma sinkEntropy_nonneg (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 ≤ F.sinkEntropy n :=
  Finset.sum_nonneg (fun i _ => mul_nonneg ((F.censor n).nonneg i (n + 1))
    (negMulLog_nonneg (xGrid_pos hq1 i).le (xGrid_le_one hq0 hq1 i)))

private lemma sinkEntropy_le (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    F.sinkEntropy n ≤ negMulLog ((F.toDistN hq0 hq1).surv n) := by
  let G := F.censor n
  have hsum : (∑ i ∈ Finset.range (n + 1), G.pi i (n + 1)) = 1 := by
    rw [G.in_sum (n + 1) (by omega) le_rfl]
    simp [G, DAGFlow.censor, show ¬n + 1 ≤ n by omega]
  have hJ := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.range (n + 1)) (w := fun i => G.pi i (n + 1)) (p := xGrid q)
    (fun i _ => G.nonneg i (n + 1)) hsum (fun i _ => (xGrid_pos hq1 i).le)
  have hW : (∑ i ∈ Finset.range (n + 1), G.pi i (n + 1) * xGrid q i) = (F.toDistN hq0 hq1).surv n := by
    rw [← F.censor_outP_sink hq0 hq1 n]
    unfold CensoredFlow.outP
    exact Finset.sum_congr rfl (fun i hi => by rw [censoredWeight_sink _ _
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))])
  simpa only [smul_eq_mul, Real.negMulLog, sinkEntropy, negMulLog, neg_mul, G, hW] using hJ

private lemma censor_condEnt_eq (F : DAGFlow q) (n : ℕ) :
    (F.censor n).condEnt =
      (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)) +
      F.sinkEntropy n := by
  let f (j : ℕ) := ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)
  have hn : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hprefix : (∑ j ∈ Finset.Icc 1 n, f j) = ∑ j ∈ Finset.range (n + 1), f j := by
    rw [← Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ n + 1)]
    have hsets : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hsets]
    simp [f]
  have hsink : (∑ i ∈ Finset.range (n + 1), (F.censor n).pi i (n + 1) *
        negMulLog (censoredWeight q n i (n + 1))) = F.sinkEntropy n :=
    Finset.sum_congr rfl (fun i hi => by rw [censoredWeight_sink _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))])
  unfold CensoredFlow.condEnt
  rw [hn, Finset.sum_insert (by simp), hsink, add_comm, ← hprefix]
  refine congrArg (· + F.sinkEntropy n) (Finset.sum_congr rfl (fun j hj => ?_))
  exact Finset.sum_congr rfl (fun i hi => by
    rw [F.censor_pi_before_sink i (Finset.mem_Icc.mp hj).2,
      censoredWeight_before_sink i (Finset.mem_range.mp hi) (Finset.mem_Icc.mp hj).2])

/-- The finite censored conditional entropies converge to the full cost. -/
theorem censor_condEnt_tendsto (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1)
    (hF : F.FiniteMean) : Tendsto (fun n => (F.censor n).condEnt) atTop (𝓝 F.condEnt) := by
  have hS : Tendsto (fun n => negMulLog ((F.toDistN hq0 hq1).surv n)) atTop (𝓝 0) := by
    have h := (Real.continuous_negMulLog.tendsto 0).comp (F.toDistN hq0 hq1).surv_tendsto_zero
    simpa [Function.comp_def, Real.negMulLog, negMulLog] using h
  have hSink : Tendsto F.sinkEntropy atTop (𝓝 0) :=
    squeeze_zero (F.sinkEntropy_nonneg hq0 hq1) (F.sinkEntropy_le hq0 hq1) hS
  have hSum := ((F.condEnt_summable hq0 hq1 hF).hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  simp_rw [F.censor_condEnt_eq]
  simpa only [Function.comp_apply, DAGFlow.condEnt, add_zero] using hSum.add hSink

private lemma negMulLog_split_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < negMulLog a + negMulLog b - negMulLog (a + b) := by
  have ha' := mul_lt_mul_of_pos_left (Real.log_lt_log ha (lt_add_of_pos_right a hb)) ha
  have hb' := mul_lt_mul_of_pos_left (Real.log_lt_log hb (lt_add_of_pos_left b ha)) hb
  unfold negMulLog
  rw [add_mul]
  linarith

/-- Revealing one more slot splits precisely the terminal probabilities
on edges that enter that slot. -/
theorem censor_condEnt_succ_sub (F : DAGFlow q) (n : ℕ) :
    (F.censor (n + 1)).condEnt - (F.censor n).condEnt =
      ∑ i ∈ Finset.range (n + 1), F.pi i (n + 1) *
        (negMulLog (edgeWeight q i (n + 1)) + negMulLog (xGrid q (n + 1)) - negMulLog (xGrid q i)) := by
  rw [F.censor_condEnt_eq, F.censor_condEnt_eq, Finset.sum_range_succ (n := n + 1)]
  have hcut (i : ℕ) :
      F.cutResidual (n + 1) i = F.cutResidual n i - F.pi i (n + 1) := by
    unfold cutResidual
    rw [Finset.sum_range_succ]
    ring
  have hlast : F.cutResidual (n + 1) (n + 1) = F.rho (n + 1) := by
    unfold cutResidual
    rw [Finset.sum_eq_zero (fun j hj => F.upper (n + 1) j (by
      have := Finset.mem_range.mp hj
      omega)), sub_zero]
  have hsplit : F.sinkEntropy (n + 1) =
      F.sinkEntropy n - (∑ i ∈ Finset.range (n + 1), F.pi i (n + 1) * negMulLog (xGrid q i)) +
        ∑ i ∈ Finset.range (n + 1), F.pi i (n + 1) * negMulLog (xGrid q (n + 1)) := by
    unfold sinkEntropy
    rw [Finset.sum_range_succ (n := n + 1), F.censor_pi_sink _ _ le_rfl, hlast,
      ← F.in_sum (n + 1) (by omega), Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [F.censor_pi_sink _ _ (by omega), F.censor_pi_sink _ _ (by omega), hcut, sub_mul]
  rw [hsplit]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem censor_split_pos (hq0 : 0 < q) (hq1 : q < 1) {i n : ℕ} (hi : i < n + 1) :
    0 < negMulLog (edgeWeight q i (n + 1)) + negMulLog (xGrid q (n + 1)) - negMulLog (xGrid q i) := by
  have hsplit := negMulLog_split_pos (edgeWeight_pos hq0 hq1 hi) (xGrid_pos hq1 (n + 1))
  rwa [show edgeWeight q i (n + 1) + xGrid q (n + 1) = xGrid q i by unfold edgeWeight; ring] at hsplit

/-- Censoring at a later slot only increases the conditional entropy. -/
theorem censor_condEnt_mono (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) :
    Monotone (fun n => (F.censor n).condEnt) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  rw [F.censor_condEnt_succ_sub]
  exact Finset.sum_nonneg (fun i hi =>
    mul_nonneg (F.nonneg i (n + 1)) (censor_split_pos hq0 hq1 (Finset.mem_range.mp hi)).le)

/-- A positive output mass immediately after censoring makes the conditional
entropy loss strictly positive. -/
theorem censor_condEnt_lt (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1) (hF : F.FiniteMean)
    (n : ℕ) (hOut : 0 < F.outP (n + 1)) : (F.censor n).condEnt < F.condEnt := by
  have hstep : (F.censor n).condEnt < (F.censor (n + 1)).condEnt := by
    apply sub_pos.mp
    rw [F.censor_condEnt_succ_sub]
    obtain ⟨i, hi, hpi⟩ : ∃ i ∈ Finset.range (n + 1), 0 < F.pi i (n + 1) := by
      by_contra! h
      have hz (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : F.pi i (n + 1) = 0 :=
        le_antisymm (h i hi) (F.nonneg i (n + 1))
      have heq : F.outP (n + 1) = 0 := by
        unfold DAGFlow.outP
        exact Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
      linarith
    exact Finset.sum_pos' (fun i hi =>
      mul_nonneg (F.nonneg i (n + 1)) (censor_split_pos hq0 hq1 (Finset.mem_range.mp hi)).le)
      ⟨i, hi, mul_pos hpi (censor_split_pos hq0 hq1 (Finset.mem_range.mp hi))⟩
  exact hstep.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds (F.censor_condEnt_tendsto hq0 hq1 hF)
    ((eventually_ge_atTop (n + 1)).mono (fun _ hk => F.censor_condEnt_mono hq0 hq1 hk)))

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.censor_outP_eq, ``DAGFlow.censor_outP_sink, ``DAGFlow.censor_condEnt_tendsto,
      ``DAGFlow.censor_condEnt_succ_sub, ``DAGFlow.censor_condEnt_mono, ``DAGFlow.censor_condEnt_lt] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
