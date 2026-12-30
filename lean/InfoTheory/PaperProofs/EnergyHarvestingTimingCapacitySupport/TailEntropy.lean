import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs

/-!
# Appendix A, Lemma 3: Uniform Tail-Entropy Continuity

This file proves Lemma 3 (`lem:tail-ent`) from Appendix A of the paper:
if `(p^(n))` are probability distributions on `ℕ≥1` converging coordinatewise to `p`
with uniformly bounded means `sup_n ∑ t p^(n)_t ≤ M₀ < ∞`, then `H(p^(n)) → H(p) < ∞`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### Elementary Calculus Helpers for Lemma 3 -/

/-- `u ↦ -u ln u` is monotone increasing on `[0, e⁻¹]`. -/
lemma negMulLog_monoOn : MonotoneOn negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn negMulLog (Set.Icc x y) := by
      unfold negMulLog
      exact (Real.continuous_mul_log.neg).continuousOn
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt negMulLog (-Real.log z - 1) z := by
      intro z hz
      have hz0 : z ≠ 0 := by linarith [hx.1, hz.1]
      have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log z + z * z⁻¹) z :=
        (hasDerivAt_id z).mul (Real.hasDerivAt_log hz0)
      have h2 : HasDerivAt negMulLog (-(1 * Real.log z + z * z⁻¹)) z := h1.neg
      convert h2 using 1
      field_simp [hz0]
      ring
    have hnonneg : ∀ z ∈ Set.Ioo x y, 0 ≤ -Real.log z - 1 := by
      intro z hz
      have hzpos : 0 < z := lt_of_le_of_lt hx.1 hz.1
      have hzle : z ≤ Real.exp (-1) := le_trans hz.2.le hy.2
      have hlog : Real.log z ≤ -1 := by
        calc Real.log z ≤ Real.log (Real.exp (-1)) := Real.log_le_log hzpos hzle
          _ = -1 := Real.log_exp (-1)
      linarith
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) hcont
      (fun z hz => (hderiv z (by simpa [interior_Icc] using hz)).hasDerivWithinAt)
      (fun z hz => hnonneg z (by simpa [interior_Icc] using hz))
      (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

/-- `t ↦ (ln t) / t` is antitone on `[e, ∞)`. -/
lemma log_div_self_antiOn : AntitoneOn (fun t : ℝ => Real.log t / t) (Set.Ici (Real.exp 1)) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hcont : ContinuousOn (fun t : ℝ => Real.log t / t) (Set.Icc x y) := by
      refine ContinuousOn.div (Real.continuousOn_log.mono ?_) continuousOn_id ?_
      · intro z hz; exact (lt_of_lt_of_le hxpos hz.1).ne'
      · intro z hz; exact (lt_of_lt_of_le hxpos hz.1).ne'
    have hderiv : ∀ z ∈ Set.Ioo x y,
        HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log z) / z ^ 2) z := by
      intro z hz
      have hz0 : z ≠ 0 := (lt_of_lt_of_le hxpos hz.1.le).ne'
      have h1 := (Real.hasDerivAt_log hz0).div (hasDerivAt_id z) hz0
      have heq : (fun t => Real.log t / t) = Real.log / id := rfl
      rw [heq]
      convert h1 using 1
      simp only [id_eq]
      field_simp [hz0]
    have hnonpos : ∀ z ∈ Set.Ioo x y, (1 - Real.log z) / z ^ 2 ≤ 0 := by
      intro z hz
      have hze : Real.exp 1 ≤ z := le_trans hx hz.1.le
      have hlog : 1 ≤ Real.log z := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log z := Real.log_le_log (Real.exp_pos 1) hze
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg z)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y) hcont
      (fun z hz => (hderiv z (by simpa [interior_Icc] using hz)).hasDerivWithinAt)
      (fun z hz => hnonpos z (by simpa [interior_Icc] using hz))
      (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

/-- Telescoping tail bound `∑_{t > N} 1/t^2 ≤ 1/N` for `N ≥ 1`. -/
lemma inv_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    ∀ M : ℕ, ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  intro M
  have hstep : ∀ t : ℕ, N + 1 ≤ t →
      (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := by omega
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have htm1pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht1]; simp
    rw [hcast]
    have h1 : 1 / ((t : ℝ) - 1) - 1 / (t : ℝ) = 1 / ((t : ℝ) * ((t : ℝ) - 1)) := by
      field_simp [htpos.ne', (show (t : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [h1]
    have hdenom : (t : ℝ) * ((t : ℝ) - 1) ≤ (t : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (mul_pos htpos (by linarith)) hdenom
  have hsum_le : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 : ℝ) / (t : ℝ) ^ 2 ≤
      ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ)) :=
    Finset.sum_le_sum (fun t ht => hstep t (Finset.mem_Ico.mp ht).1)
  have htele : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ)) =
      1 / (N : ℝ) - 1 / ((N + M : ℕ) : ℝ) := by
    clear hsum_le hstep
    induction M with
    | zero => simp
    | succ k ih =>
      have hrange : Finset.Ico (N + 1) (N + 1 + (k + 1)) =
          insert (N + 1 + k) (Finset.Ico (N + 1) (N + 1 + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp), ih]
      have hsub : N + 1 + k - 1 = N + k := by omega
      have hadd : N + (k + 1) = N + 1 + k := by omega
      rw [hsub, hadd]
      ring
  have hpos : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
  linarith

/-- Markov tail bound: for any `d : DistN` with finite mean, `d.surv N ≤ d.mean / N`. -/
lemma DistN.surv_le_mean_div (d : DistN) (hm : d.FiniteMean) {N : ℕ} (hN : 1 ≤ N) :
    d.surv N ≤ d.mean / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [le_div_iff₀ hNpos]
  unfold DistN.surv DistN.mean
  have hs1 : Summable (fun j => if N < j then d.p j else 0) :=
    d.hasSum_one.summable.of_nonneg_of_le (fun j => by split_ifs; exacts [d.nonneg j, le_rfl])
      (fun j => by split_ifs; exacts [le_rfl, d.nonneg j])
  rw [← tsum_mul_right]
  refine (hs1.mul_right (N : ℝ)).tsum_le_tsum (fun j => ?_) hm
  split_ifs with hj
  · have hle : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.le
    nlinarith [d.nonneg j]
  · simp [mul_nonneg (Nat.cast_nonneg j) (d.nonneg j)]

/-- Uniform tail-entropy upper bound on finite partial sums above `N`. -/
lemma DistN.tail_entropy_partial_le (d : DistN) (hm : d.FiniteMean) {M₀ : ℝ}
    (hM₀ : 0 < M₀) (hmean : d.mean ≤ M₀) {N : ℕ} (hN3 : 3 ≤ N)
    (hNM : Real.exp 1 * M₀ ≤ (N : ℝ)) (M : ℕ) :
    ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), negMulLog (d.p t) ≤
      (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  have he3 : Real.exp 1 ≤ (N : ℝ) := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  set sN := d.surv N
  have hsN_nonneg : 0 ≤ sN := d.surv_nonneg N
  have hsN_le : sN ≤ M₀ / (N : ℝ) := le_trans (d.surv_le_mean_div hm hN1)
    (div_le_div_of_nonneg_right hmean hNpos.le)
  have hMN_le_einv : M₀ / (N : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hNpos]
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have := mul_le_mul_of_nonneg_left hNM (inv_nonneg.mpr hepos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hepos.ne', one_mul] at this
    linarith
  rcases hsN_nonneg.eq_or_lt with hs0 | hspos
  · have hzero : ∀ t ∈ Finset.Ico (N + 1) (N + 1 + M), d.p t = 0 := by
      intro t ht
      have hNt : N < t := (Finset.mem_Ico.mp ht).1
      have hle : d.p t ≤ sN := by
        unfold sN DistN.surv
        have hs1 : Summable (fun j => if N < j then d.p j else 0) :=
          d.hasSum_one.summable.of_nonneg_of_le (fun j => by split_ifs; exacts [d.nonneg j, le_rfl])
            (fun j => by split_ifs; exacts [le_rfl, d.nonneg j])
        have := hs1.le_tsum t (fun j _ => by split_ifs; exacts [d.nonneg j, le_rfl])
        simpa [hNt] using this
      linarith [d.nonneg t]
    have hsum0 : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), negMulLog (d.p t) = 0 := by
      refine Finset.sum_eq_zero (fun t ht => ?_)
      rw [hzero t ht, negMulLog_zero]
    rw [hsum0]
    have hlog1 : 0 ≤ Real.log ((N : ℝ) / M₀) := by
      apply Real.log_nonneg
      rw [one_le_div hM₀]
      have : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hlog2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    positivity
  · -- sN > 0: apply Bregman inequality against w_t = sN / t^2
    have hpt : ∀ t ∈ Finset.Ico (N + 1) (N + 1 + M),
        negMulLog (d.p t) ≤
          d.p t * (-Real.log sN) + 2 * (d.p t * Real.log (t : ℝ)) + sN * (1 / (t : ℝ) ^ 2) - d.p t := by
      intro t ht
      have htpos : (0 : ℝ) < (t : ℝ) := by
        have := (Finset.mem_Ico.mp ht).1
        exact_mod_cast (by omega : 0 < t)
      set w := sN / (t : ℝ) ^ 2
      have hwpos : 0 < w := div_pos hspos (sq_pos_of_pos htpos)
      have hb := bregman_nonneg (d.nonneg t) hwpos
      unfold bregman at hb
      unfold negMulLog
      by_cases hp0 : d.p t = 0
      · simp [hp0]; positivity
      · simp only [hp0, ↓reduceIte] at hb
        have hppos : 0 < d.p t := lt_of_le_of_ne (d.nonneg t) (Ne.symm hp0)
        have hlogw : Real.log (d.p t / w) = Real.log (d.p t) - Real.log sN + 2 * Real.log (t : ℝ) := by
          rw [Real.log_div hppos.ne' hwpos.ne']
          have hwlog : Real.log w = Real.log sN - 2 * Real.log (t : ℝ) := by
            unfold w
            rw [Real.log_div hspos.ne' (sq_pos_of_pos htpos).ne', Real.log_pow]
            ring
          linarith
        rw [hlogw] at hb
        have hw_eq : w = sN * (1 / (t : ℝ) ^ 2) := by unfold w; ring
        linarith
    have hsum1 := Finset.sum_le_sum hpt
    set S_p := ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), d.p t
    have hSp_le_sN : S_p ≤ sN := by
      unfold S_p sN DistN.surv
      have hs1 : Summable (fun j => if N < j then d.p j else 0) :=
        d.hasSum_one.summable.of_nonneg_of_le (fun j => by split_ifs; exacts [d.nonneg j, le_rfl])
          (fun j => by split_ifs; exacts [le_rfl, d.nonneg j])
      have h1 : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), d.p t =
          ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (if N < t then d.p t else 0) := by
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hNt : N < t := (Finset.mem_Ico.mp ht).1
        simp [hNt]
      rw [h1]
      exact hs1.sum_le_tsum _ (fun j _ => by split_ifs; exacts [d.nonneg j, le_rfl])
    -- Bound the log t sum: for t > N ≥ 3, log t / t ≤ log N / N
    have hlogt_sum : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), d.p t * Real.log (t : ℝ) ≤
        (Real.log (N : ℝ) / (N : ℝ)) * M₀ := by
      have h1 : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), d.p t * Real.log (t : ℝ) ≤
          ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (Real.log (N : ℝ) / (N : ℝ)) * ((t : ℝ) * d.p t) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have hNt : (N : ℝ) ≤ (t : ℝ) := by
          have h1 : N ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
          exact_mod_cast h1
        have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le hNpos hNt
        have hanti := log_div_self_antiOn he3 (le_trans he3 hNt) hNt
        have hmul : Real.log (t : ℝ) ≤ (Real.log (N : ℝ) / (N : ℝ)) * (t : ℝ) := by
          have := (div_le_iff₀ htpos).mp hanti
          linarith
        nlinarith [d.nonneg t]
      rw [← Finset.mul_sum] at h1
      have h2 : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (t : ℝ) * d.p t ≤ d.mean := by
        unfold DistN.mean
        exact hm.sum_le_tsum _ (fun j _ => mul_nonneg (Nat.cast_nonneg j) (d.nonneg j))
      have hcoeff : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) hNpos.le
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hmean) hcoeff)
    -- Bound the 1/t^2 sum ≤ 1/N ≤ 1
    have hinv_le : ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
      inv_sq_tail_le hN1 M
    -- Notice: S_p * (-log sN) - S_p + sN * (1/N) ≤ sN * (-log sN) since -log sN ≥ 1 and 1/N ≤ 1?
    -- Wait: S_p * (-log sN - 1) + sN * (1/N) ≤ sN * (-log sN - 1) + sN = sN * (-log sN)!
    have hlogsN : 1 ≤ -Real.log sN := by
      have hsle : sN ≤ Real.exp (-1) := le_trans hsN_le hMN_le_einv
      have hlog := Real.log_le_log hspos hsle
      rw [Real.log_exp] at hlog
      linarith
    have hN_inv_le_one : (1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast hN1
    have hneg_sN : negMulLog sN ≤ negMulLog (M₀ / (N : ℝ)) :=
      negMulLog_monoOn ⟨hsN_nonneg, le_trans hsN_le hMN_le_einv⟩
        ⟨by positivity, hMN_le_einv⟩ hsN_le
    have hneg_MN : negMulLog (M₀ / (N : ℝ)) = (M₀ / (N : ℝ)) * Real.log ((N : ℝ) / M₀) := by
      unfold negMulLog
      rw [Real.log_div hM₀.ne' hNpos.ne', Real.log_div hNpos.ne' hM₀.ne']
      ring
    -- Combine all terms!
    have hsum_split :
        ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M),
          (d.p t * (-Real.log sN) + 2 * (d.p t * Real.log (t : ℝ)) + sN * (1 / (t : ℝ) ^ 2) - d.p t) =
        S_p * (-Real.log sN - 1) +
        2 * (∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), d.p t * Real.log (t : ℝ)) +
        sN * (∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 : ℝ) / (t : ℝ) ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      unfold S_p; ring
    rw [hsum_split] at hsum1
    have hterm1 : S_p * (-Real.log sN - 1) ≤ sN * (-Real.log sN - 1) :=
      mul_le_mul_of_nonneg_right hSp_le_sN (by linarith)
    have hterm3 : sN * (∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), (1 : ℝ) / (t : ℝ) ^ 2) ≤ sN := by
      have := mul_le_mul_of_nonneg_left (le_trans hinv_le hN_inv_le_one) hsN_nonneg
      linarith
    have hcomb : sN * (-Real.log sN - 1) + sN = negMulLog sN := by unfold negMulLog; ring
    have hrhs : (M₀ / (N : ℝ)) * Real.log ((N : ℝ) / M₀) + 2 * ((Real.log (N : ℝ) / (N : ℝ)) * M₀) =
        (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ)) := by ring
    linarith

/-- Every finite-mean distribution on `ℕ≥1` has summable (hence finite) Shannon entropy. -/
lemma DistN.summable_entropy (d : DistN) (hm : d.FiniteMean) :
    Summable (fun t : ℕ => negMulLog (d.p t)) := by
  set M₀ := max 1 d.mean
  have hM₀ : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmean : d.mean ≤ M₀ := le_max_right _ _
  set N := max 3 (Nat.ceil (Real.exp 1 * M₀))
  have hN3 : 3 ≤ N := le_max_left _ _
  have hNM : Real.exp 1 * M₀ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 3 _)
  set B := (∑ t ∈ Finset.range (N + 1), negMulLog (d.p t)) +
      (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ))
  refine summable_of_sum_range_le (c := B) (fun t => negMulLog_nonneg (d.nonneg t) (d.le_one t)) (fun n => ?_)
  by_cases hn : n ≤ N + 1
  · have hsub : Finset.range n ⊆ Finset.range (N + 1) := Finset.range_mono hn
    have h1 : ∑ t ∈ Finset.range n, negMulLog (d.p t) ≤
        ∑ t ∈ Finset.range (N + 1), negMulLog (d.p t) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t _ _ => negMulLog_nonneg (d.nonneg t) (d.le_one t))
    have h2 : 0 ≤ (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ)) := by
      have htail := d.tail_entropy_partial_le hm hM₀ hmean hN3 hNM 0
      simpa using htail
    linarith
  · push_neg at hn
    set M := n - (N + 1)
    have hn_eq : n = N + 1 + M := by omega
    rw [hn_eq]
    have hsplit : ∑ t ∈ Finset.range (N + 1 + M), negMulLog (d.p t) =
        (∑ t ∈ Finset.range (N + 1), negMulLog (d.p t)) +
        (∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), negMulLog (d.p t)) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ N + 1 + M)]
    rw [hsplit]
    have htail := d.tail_entropy_partial_le hm hM₀ hmean hN3 hNM M
    linarith

/-- Tail sum of entropy above `N` satisfies the uniform bound of Appendix A, Lemma 3. -/
lemma DistN.tail_entropy_le (d : DistN) (hm : d.FiniteMean) {M₀ : ℝ}
    (hM₀ : 0 < M₀) (hmean : d.mean ≤ M₀) {N : ℕ} (hN3 : 3 ≤ N)
    (hNM : Real.exp 1 * M₀ ≤ (N : ℝ)) :
    d.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (d.p t) ≤
      (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ)) := by
  have hs := d.summable_entropy hm
  have htend : Tendsto (fun M => ∑ t ∈ Finset.range (N + 1 + M), negMulLog (d.p t))
      atTop (𝓝 d.entropy) := by
    have h1 := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (N + 1))
    refine h1.congr (fun M => ?_)
    dsimp; rw [Nat.add_comm]
  have htend_sub : Tendsto
      (fun M => ∑ t ∈ Finset.Ico (N + 1) (N + 1 + M), negMulLog (d.p t))
      atTop (𝓝 (d.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (d.p t))) := by
    have h1 := htend.sub (tendsto_const_nhds (x := ∑ t ∈ Finset.range (N + 1), negMulLog (d.p t)))
    refine h1.congr (fun M => ?_)
    have hsplit := Finset.sum_range_add_sum_Ico (fun t => negMulLog (d.p t))
      (by omega : N + 1 ≤ N + 1 + M)
    linarith
  exact le_of_tendsto htend_sub (Eventually.of_forall (fun M =>
    d.tail_entropy_partial_le hm hM₀ hmean hN3 hNM M))

/-- The tail bound `(M₀ / N) * (ln(N / M₀) + 2 ln N)` vanishes as `N → ∞`. -/
lemma tail_bound_tendsto_zero {M₀ : ℝ} (hM₀ : 0 < M₀) :
    Tendsto (fun N : ℕ => (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hinvN : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hcomb : Tendsto (fun N : ℕ =>
      3 * M₀ * (Real.log (N : ℝ) / (N : ℝ)) - M₀ * Real.log M₀ * ((1 : ℝ) / (N : ℝ)))
      atTop (𝓝 (3 * M₀ * 0 - M₀ * Real.log M₀ * 0)) :=
    (hlogN.const_mul (3 * M₀)).sub (hinvN.const_mul (M₀ * Real.log M₀))
  simp only [mul_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.log_div hNpos.ne' hM₀.ne']
  field_simp [hNpos.ne']
  ring

/-- **Appendix A, Lemma 3 (`lem:tail-ent`): Uniform Tail-Entropy Continuity.**
If `(p^(n))` are probability distributions on `ℕ≥1` converging coordinatewise to `p`
with uniformly bounded means `sup_n E[p^(n)] ≤ M₀ < ∞`, then `p` has finite mean `≤ M₀`,
`H(p)` is summable, and `H(p^(n)) → H(p)`. -/
theorem lemma3_tail_entropy_continuity
    (pn : ℕ → DistN) (p : DistN) (M₀ : ℝ)
    (hconv : ∀ t : ℕ, Tendsto (fun n => (pn n).p t) atTop (𝓝 (p.p t)))
    (hfin : ∀ n, (pn n).FiniteMean)
    (hmean : ∀ n, (pn n).mean ≤ M₀) :
    p.FiniteMean ∧ p.mean ≤ M₀ ∧ Summable (fun t => negMulLog (p.p t)) ∧
      Tendsto (fun n => (pn n).entropy) atTop (𝓝 p.entropy) := by
  have hM₀_ge1 : 1 ≤ M₀ := le_trans ((pn 0).mean_ge_one (hfin 0)) (hmean 0)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le one_pos hM₀_ge1
  -- Fatou for the limit mean: for every K, ∑_{t < K} t p_t ≤ M₀
  have hpart_le : ∀ K : ℕ, ∑ t ∈ Finset.range K, (t : ℝ) * p.p t ≤ M₀ := by
    intro K
    have htend : Tendsto (fun n => ∑ t ∈ Finset.range K, (t : ℝ) * (pn n).p t)
        atTop (𝓝 (∑ t ∈ Finset.range K, (t : ℝ) * p.p t)) :=
      tendsto_finset_sum _ (fun t _ => (hconv t).const_mul (t : ℝ))
    refine le_of_tendsto htend (Eventually.of_forall (fun n => ?_))
    have hle : ∑ t ∈ Finset.range K, (t : ℝ) * (pn n).p t ≤ (pn n).mean :=
      (hfin n).sum_le_tsum _ (fun t _ => mul_nonneg (Nat.cast_nonneg t) ((pn n).nonneg t))
    exact le_trans hle (hmean n)
  have hp_fin : p.FiniteMean :=
    summable_of_sum_range_le (fun t => mul_nonneg (Nat.cast_nonneg t) (p.nonneg t)) hpart_le
  have hp_mean : p.mean ≤ M₀ :=
    le_of_tendsto hp_fin.hasSum.tendsto_sum_nat (Eventually.of_forall hpart_le)
  have hp_ent_sum : Summable (fun t => negMulLog (p.p t)) := p.summable_entropy hp_fin
  refine ⟨hp_fin, hp_mean, hp_ent_sum, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail0 := (Metric.tendsto_atTop.mp (tail_bound_tendsto_zero hM₀)) (ε / 3) (by linarith)
  obtain ⟨N₁, hN₁⟩ := htail0
  set N := max (max N₁ 3) (Nat.ceil (Real.exp 1 * M₀))
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNM : Real.exp 1 * M₀ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hbound_lt : (M₀ / (N : ℝ)) * (Real.log ((N : ℝ) / M₀) + 2 * Real.log (N : ℝ)) < ε / 3 := by
    have h := hN₁ N hN_ge_N₁
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  -- Finite prefix converges by continuity of negMulLog
  have hfin_tend : Tendsto (fun n => ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t))
      atTop (𝓝 (∑ t ∈ Finset.range (N + 1), negMulLog (p.p t))) := by
    refine tendsto_finset_sum _ (fun t _ => ?_)
    have hcont : Continuous negMulLog := Real.continuous_mul_log.neg
    exact (hcont.tendsto (p.p t)).comp (hconv t)
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hfin_tend) (ε / 3) (by linarith)
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hpref := hn₀ n hn
  rw [Real.dist_eq] at hpref
  have htail_n_nonneg : 0 ≤ (pn n).entropy - ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t) := by
    have hs := (pn n).summable_entropy (hfin n)
    have := hs.sum_le_tsum (Finset.range (N + 1))
      (fun t _ => negMulLog_nonneg ((pn n).nonneg t) ((pn n).le_one t))
    unfold DistN.entropy; linarith
  have htail_p_nonneg : 0 ≤ p.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t) := by
    have := hp_ent_sum.sum_le_tsum (Finset.range (N + 1))
      (fun t _ => negMulLog_nonneg (p.nonneg t) (p.le_one t))
    unfold DistN.entropy; linarith
  have htail_n_le := (pn n).tail_entropy_le (hfin n) hM₀ (hmean n) hN3 hNM
  have htail_p_le := p.tail_entropy_le hp_fin hM₀ hp_mean hN3 hNM
  have hdiff : (pn n).entropy - p.entropy =
      (∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t) -
        ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t)) +
      ((pn n).entropy - ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t)) -
      (p.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t)) := by ring
  rw [hdiff]
  have habs : |(∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t) -
        ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t)) +
      ((pn n).entropy - ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t)) -
      (p.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t))| ≤
      |∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t) -
        ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t)| +
      |((pn n).entropy - ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t))| +
      |(p.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t))| := by
    have h1 := abs_sub
      ((∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t) -
        ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t)) +
      ((pn n).entropy - ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t)))
      (p.entropy - ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t))
    have h2 := abs_add_le
      (∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t) -
        ∑ t ∈ Finset.range (N + 1), negMulLog (p.p t))
      ((pn n).entropy - ∑ t ∈ Finset.range (N + 1), negMulLog ((pn n).p t))
    linarith
  rw [abs_of_nonneg htail_n_nonneg, abs_of_nonneg htail_p_nonneg] at habs
  linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
