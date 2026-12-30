import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowCompactness

/-! The optimization over finite-mean unit DAG flows has an actual optimizer.
An adjustable geometric entropy comparison bounds the means of a maximizing
sequence. The nonnegative cost is lower semicontinuous after taking an
edgewise convergent subsequence. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma DistN.entropy_le_affine_mean (P : DistN) (hP : P.FiniteMean)
    {d : ℝ} (hd : 0 < d) :
    P.entropy ≤ d * P.mean + 1 / (1 - Real.exp (-d)) := by
  have hgeo : HasSum (fun j : ℕ => Real.exp (-d * (j : ℝ))) (1 / (1 - Real.exp (-d))) := by
    simpa only [Real.exp_nat_mul, mul_comm (-d), one_div] using
      hasSum_geometric_of_lt_one (Real.exp_pos (-d)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have hp (j : ℕ) :
      negMulLog (P.p j) ≤ d * ((j : ℝ) * P.p j) + Real.exp (-d * (j : ℝ)) := by
    have h := bregman_nonneg (P.nonneg j) (Real.exp_pos (-d * (j : ℝ)))
    by_cases hzero : P.p j = 0
    · simp [hzero, negMulLog, (Real.exp_pos _).le]
    · rw [bregman, ite_eq_right hzero, Real.log_div hzero (Real.exp_pos _).ne', Real.log_exp] at h
      unfold negMulLog
      nlinarith [P.nonneg j]
  have h := (P.summable_entropy hP).tsum_le_tsum hp ((hP.mul_left d).add hgeo.summable)
  exact h.trans_eq (hP.hasSum.mul_left d |>.add hgeo).tsum_eq

variable {q : ℝ}

private lemma DAGFlow.condEnt_column_nonneg (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (j : ℕ) :
    0 ≤ ∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j) :=
  Finset.sum_nonneg (fun _ hi => mul_nonneg (F.nonneg _ _)
    (negMulLog_nonneg (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le
      (edgeWeight_lt_one hq0 hq1 (Finset.mem_range.mp hi)).le))

/-- The flow maximum in Proposition 2 is attained without a compactness assumption. -/
theorem capNats_attained_flow (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0 := by
  let c := capNats q
  have hc : 0 < c :=
    (div_pos (Real.log_pos (by norm_num)) (by positivity : 0 < 1 / q + 1)).trans_le
      (capNats_bounds hq0 hq1).1
  let R := {v : ℝ | ∃ F : DAGFlow q, F.FiniteMean ∧ v = F.rate}
  have hR : R.Nonempty := ⟨_, parityFlow q, (parityFlow_props hq0 hq1).1, rfl⟩
  have hRbdd : BddAbove R := ⟨Real.log 2, by
    rintro _ ⟨F, hfm, rfl⟩
    exact (F.rate_lt_log2 hq0 hq1 hfm).2.le⟩
  obtain ⟨rate, hmono, hlim, hmem⟩ := exists_seq_tendsto_sSup hR hRbdd
  have hlim' : Tendsto rate atTop (𝓝 c) := hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim'.eventually (lt_mem_nhds (show c / 2 < c by linarith)))
  change ∀ n, ∃ F : DAGFlow q, F.FiniteMean ∧ rate n = F.rate at hmem
  choose G hG hr using hmem
  let F (n : ℕ) := G (n + N)
  have hF (n : ℕ) : (F n).FiniteMean := hG (n + N)
  have hrate : Tendsto (fun n => (F n).rate) atTop (𝓝 c) := by
    simpa only [F, ← hr, Function.comp_def] using hlim'.comp (tendsto_add_atTop_nat N)
  let d := c / 4
  let M := (1 / (1 - Real.exp (-d))) / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hM (n : ℕ) : (F n).mean ≤ M := by
    have hm : 0 < (F n).mean :=
      one_pos.trans_le (((F n).toDistN hq0 hq1).mean_ge_one (hF n))
    have hlo := (le_div_iff₀ hm).mp (show c / 2 ≤ (F n).rate by
      change c / 2 ≤ (G (n + N)).rate
      rw [← hr]
      exact (hN _ (by omega)).le)
    have hent := ((F n).toDistN hq0 hq1).entropy_le_affine_mean (hF n) hd
    have hce : 0 ≤ (F n).condEnt :=
      tsum_nonneg ((F n).condEnt_column_nonneg hq0 hq1)
    change (F n).margEnt ≤ d * (F n).mean + _ at hent
    unfold DAGFlow.mutualInfo at hlo
    apply (le_div_iff₀ hd).mpr
    dsimp only [d] at *
    linarith
  obtain ⟨P, f, hf, hpi, hp⟩ := DAGFlow.exists_subsequence_of_bounded_mean hq0 hq1 F hF M hM
  let Fn (n : ℕ) := F (f n)
  have hFn (n : ℕ) := hF (f n)
  have hMn (n : ℕ) := hM (f n)
  obtain ⟨hP, _, _, hH⟩ := lemma3_tail_entropy_continuity
    (fun n => (Fn n).toDistN hq0 hq1) (P.toDistN hq0 hq1) M hp hFn hMn
  have hlog : Tendsto (fun n => (Fn n).margEnt) atTop (𝓝 P.margEnt) := hH
  have hobj : Tendsto (fun n => lagrangian q (Fn n)) atTop (𝓝 0) := by
    have hδ : Tendsto (fun n => c - (Fn n).rate) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def, Fn] using
        (tendsto_const_nhds (x := c)).sub (hrate.comp hf.tendsto_atTop)
    have hδM := hδ.const_mul M
    simp only [mul_zero] at hδM
    have hid (n : ℕ) :
        -lagrangian q (Fn n) = (c - (Fn n).rate) * (Fn n).mean := by
      have hm : (Fn n).mean ≠ 0 :=
        (one_pos.trans_le (((Fn n).toDistN hq0 hq1).mean_ge_one (hFn n))).ne'
      unfold lagrangian DAGFlow.rate
      field_simp [hm]; ring
    have hnonneg (n : ℕ) : 0 ≤ -lagrangian q (Fn n) :=
      neg_nonneg.mpr (lagrangian_nonpos hq0 hq1 _ (hFn n))
    have hle (n : ℕ) : -lagrangian q (Fn n) ≤ M * (c - (Fn n).rate) := by
      have hm : 0 < (Fn n).mean :=
        one_pos.trans_le (((Fn n).toDistN hq0 hq1).mean_ge_one (hFn n))
      have hδn : 0 ≤ c - (Fn n).rate := by
        have h := hnonneg n
        rwa [hid n, mul_nonneg_iff_of_pos_right hm] at h
      rw [hid n, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hMn n) hδn
    simpa only [neg_neg, neg_zero] using (squeeze_zero hnonneg hle hδM).neg
  let cost (F : DAGFlow q) (j : ℕ) :=
    (∑ i ∈ Finset.range j, F.pi i j * negMulLog (edgeWeight q i j)) + c * ((j : ℝ) * F.outP j)
  have hcost_nonneg (F : DAGFlow q) (j : ℕ) : 0 ≤ cost F j :=
    add_nonneg (F.condEnt_column_nonneg hq0 hq1 j)
      (mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) (F.outP_nonneg hq0 hq1 _)))
  have hcost_sum (F : DAGFlow q) (hF : F.FiniteMean) :
      HasSum (cost F) (F.margEnt - lagrangian q F) := by
    convert ((F.condEnt_summable hq0 hq1 hF).hasSum.add (hF.hasSum.mul_left c)) using 1
    unfold lagrangian DAGFlow.mutualInfo DAGFlow.condEnt DAGFlow.mean
    dsimp [c]
    ring
  have hbound (K : ℕ) : ∑ j ∈ Finset.range K, cost P j ≤ P.margEnt := by
    have hpart (j : ℕ) : Tendsto (fun n => cost (Fn n) j) atTop (𝓝 (cost P j)) := by
      apply Tendsto.add (tendsto_finset_sum _ (fun i _ => (hpi i j).mul_const _))
      exact ((hp j).const_mul (j : ℝ)).const_mul c
    have hlim := tendsto_finset_sum (Finset.range K) (fun j _ => hpart j)
    apply le_of_tendsto_of_tendsto hlim (by simpa only [sub_zero] using hlog.sub hobj)
    refine Eventually.of_forall (fun n => ?_)
    have hn := hcost_sum (Fn n) (hFn n)
    have hle := hn.summable.sum_le_tsum (Finset.range K) (fun j _ => hcost_nonneg (Fn n) j)
    rwa [hn.tsum_eq] at hle
  have hcost := (hcost_sum P hP).tendsto_sum_nat
  have hlower := le_of_tendsto hcost (Eventually.of_forall hbound)
  exact ⟨P, hP, le_antisymm (lagrangian_nonpos hq0 hq1 P hP) (by linarith)⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
