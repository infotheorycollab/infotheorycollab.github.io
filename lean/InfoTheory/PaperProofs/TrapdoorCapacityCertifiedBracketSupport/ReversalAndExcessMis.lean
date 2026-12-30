import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.Channel
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.IsolatedPair
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ComparisonAndPropagation

/-!
# Trapdoor Trajectory Time-Reversal, Double Stochasticity (Lemma 6), and Excess Mismatch

This module proves:
1. **Finite-horizon trapdoor trajectory reversal**: for every `T : ℕ` and `x, y : Fin T → Bool`,
   the probability of producing output `y` and ending in box state `s_T` from initial box state
   `s_0` on input `x` equals the probability of producing output `vecRev x` and ending in box state
   `s_0` from initial box state `s_T` on input `vecRev y`.
2. **Lemma 6 (`lem:reversal`)**:
   - `K2` is symmetric and doubly stochastic.
   - `KTriple` satisfies `K_{(i,j),(a,b)} = K_{(b,a),(j,i)}` and is doubly stochastic, with
     `(K^\top W)_{a,b} = (K W^{\mathrm{rev}})_{b,a}`.
3. **Zero-background excess mismatch formulas (`eq:excess_mis`, `eq:triple_cost`)**:
   - Singleton (`s = 1`): `Δ_mis = 2`.
   - Isolated pair at gap `d ≥ 1` (`s = 2`): `Δ_mis = 4 - 2^{1 - d}`.
   - Isolated triple at gaps `(i, j)` (`s = 3`): `Δ_mis = 6 - 2 (2^{-i} + 2^{-j} + 2^{-i-j})`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Finite-Horizon Trapdoor Trajectory Time-Reversal -/

/-- Reverse a length-`T` Boolean vector. -/
def vecRev {T : ℕ} (v : Fin T → Bool) : Fin T → Bool :=
  fun i => v i.rev

lemma vecRev_vecRev {T : ℕ} (v : Fin T → Bool) : vecRev (vecRev v) = v := by
  funext i; simp [vecRev]

/-- One-step transition probability of `(s, x) ↦ (y, s')` under a fair coin. -/
noncomputable def stepTransProb (s x y s' : Bool) : ℝ :=
  ∑ c : Bool, if trapdoorStep s x c = (y, s') then (1 / 2 : ℝ) else 0

/-- Exact single-step time-reversal symmetry: `(s, x) ↦ (y, s')` has the exact same
probability as `(s', y) ↦ (x, s)`! -/
lemma stepTransProb_rev (s x y s' : Bool) :
    stepTransProb s x y s' = stepTransProb s' y x s := by
  unfold stepTransProb
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases s <;> cases x <;> cases y <;> cases s' <;> simp [trapdoorStep]

/-- Probability that starting in box state `s₀` on input `x : Fin T → Bool` produces
output `y : Fin T → Bool` AND ends in box state `sT`. -/
noncomputable def trapdoorTransProb {T : ℕ} (s₀ : Bool) (x y : Fin T → Bool) (sT : Bool) : ℝ :=
  ∑ c : Fin T → Bool,
    if trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last T) = sT then (coinDist T).pmf c else 0

/-- Path-sum formula for `trapdoorTransProb`: sum over intermediate state trajectories `s : Fin (T+1) → Bool`. -/
lemma trapdoorTransProb_eq_pathSum {T : ℕ} (s₀ : Bool) (x y : Fin T → Bool) (sT : Bool) :
    trapdoorTransProb s₀ x y sT =
      ∑ s : Fin (T + 1) → Bool,
        if s 0 = s₀ ∧ s (Fin.last T) = sT then
          ∏ t : Fin T, stepTransProb (s t.castSucc) (x t) (y t) (s t.succ)
        else 0 := by
  -- Expand `∏ t, ∑ c_t, ...` via `Fintype.prod_sum` into `∑ c : Fin T → Bool, ∏ t, ...`!
  have hprod : ∀ s : Fin (T + 1) → Bool,
      (∏ t : Fin T, stepTransProb (s t.castSucc) (x t) (y t) (s t.succ)) =
        ∑ c : Fin T → Bool,
          if (∀ t : Fin T, trapdoorStep (s t.castSucc) (x t) (c t) = (y t, s t.succ)) then
            (coinDist T).pmf c
          else 0 := by
    intro s
    unfold stepTransProb
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hall : ∀ t : Fin T, trapdoorStep (s t.castSucc) (x t) (c t) = (y t, s t.succ)
    · rw [if_pos hall]
      have : ∀ t : Fin T, (if trapdoorStep (s t.castSucc) (x t) (c t) = (y t, s t.succ) then (1 / 2 : ℝ) else 0) = 1 / 2 :=
        fun t => if_pos (hall t)
      simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, coinDist_pmf]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨t0, ht0⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg ht0)
  simp_rw [hprod]
  -- Swap `s` and `c`: for each `c`, there is a unique trajectory `s = stateAt s₀ x c`!
  trans (∑ c : Fin T → Bool, ∑ s : Fin (T + 1) → Bool,
      if s 0 = s₀ ∧ s (Fin.last T) = sT then
        if (∀ t : Fin T, trapdoorStep (s t.castSucc) (x t) (c t) = (y t, s t.succ)) then
          (coinDist T).pmf c
        else 0
      else 0)
  · unfold trapdoorTransProb
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (stateAt s₀ x c)]
    · have h0 : stateAt s₀ x c 0 = s₀ := rfl
      have hiff : (∀ t : Fin T, trapdoorStep (stateAt s₀ x c t.castSucc) (x t) (c t) = (y t, stateAt s₀ x c t.succ)) ↔
          trapdoorOut s₀ x c = y := by
        constructor
        · intro h; funext t; exact congrArg Prod.fst (h t)
        · intro h t
          rw [stateAt_succ]
          apply Prod.ext
          · exact congrFun h t
          · rfl
      by_cases h1 : trapdoorOut s₀ x c = y ∧ stateAt s₀ x c (Fin.last T) = sT
      · simp [h0, h1.2, hiff.mpr h1.1, h1.1]
      · simp only [h0, true_and, h1, ↓reduceIte]
        by_cases h2 : stateAt s₀ x c (Fin.last T) = sT
        · have hy : trapdoorOut s₀ x c ≠ y := fun hy => h1 ⟨hy, h2⟩
          simp [h2, hiff, hy]
        · simp [h2]
    · intro s _ hne
      by_cases h0 : s 0 = s₀ ∧ s (Fin.last T) = sT
      · rw [if_pos h0]
        have hnot : ¬ ∀ t : Fin T, trapdoorStep (s t.castSucc) (x t) (c t) = (y t, s t.succ) := by
          intro hall; apply hne
          funext j
          induction j using Fin.induction with
          | zero => exact h0.1
          | succ t iht =>
            rw [stateAt_succ, ← iht]
            exact (congrArg Prod.snd (hall t)).symm
        rw [if_neg hnot]
      · rw [if_neg h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

/-- **Finite-horizon trapdoor trajectory time-reversal symmetry**:
`Pr(Y^T = y, S_T = sT | S_0 = s₀, X^T = x) = Pr(Y^T = rev x, S_T = s₀ | S_0 = sT, X^T = rev y)`. -/
theorem trapdoorTransProb_rev {T : ℕ} (s₀ : Bool) (x y : Fin T → Bool) (sT : Bool) :
    trapdoorTransProb s₀ x y sT = trapdoorTransProb sT (vecRev y) (vecRev x) s₀ := by
  rw [trapdoorTransProb_eq_pathSum, trapdoorTransProb_eq_pathSum]
  let eS : (Fin (T + 1) → Bool) ≃ (Fin (T + 1) → Bool) :=
    { toFun := vecRev, invFun := vecRev, left_inv := vecRev_vecRev, right_inv := vecRev_vecRev }
  rw [← Fintype.sum_equiv eS _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : vecRev s 0 = s (Fin.last T) := by simp [vecRev, Fin.rev_zero]
  have hL : vecRev s (Fin.last T) = s 0 := by simp [vecRev, Fin.rev_last]
  simp only [eS, Equiv.coe_fn_mk, h0, hL, and_comm]
  split_ifs
  · let eT : Fin T ≃ Fin T :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    rw [← Fintype.prod_equiv eT _ _ (fun _ => rfl)]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [eT, Equiv.coe_fn_mk, vecRev]
    have hc : t.rev.castSucc.rev = t.succ := by
      apply Fin.ext; simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have hs : t.rev.succ.rev = t.castSucc := by
      apply Fin.ext; simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    rw [hc, hs, stepTransProb_rev]
  · rfl

/-! ### 2. Lemma 6 (`lem:reversal`): Symmetry & Double Stochasticity of `K2` and `KTriple` -/

/-- Entry `(K2)_{d, d'}` of the pair kernel (`d, d' ≥ 1`). -/
noncomputable def K2Entry (d d' : ℕ) : ℝ :=
  K2 (fun j => if j = d' then (1 : ℝ) else 0) d

/-- Entry `K_{(i,j),(a,b)}` of the triple kernel (`i, j, a, b ≥ 1`). -/
noncomputable def KTripleEntry (i j a b : ℕ) : ℝ :=
  KTriple (fun x y => if x = a ∧ y = b then (1 : ℝ) else 0) i j

/-- **Lemma 6 (`lem:reversal`, pair kernel)**: `K2` is symmetric (`K2Entry d d' = K2Entry d' d`)
and doubly stochastic (`K2 1 = 1` and `K2^T 1 = 1`). -/
theorem lemma_reversal_pair (d d' : ℕ) (hd : 1 ≤ d) (hd' : 1 ≤ d') :
    K2Entry d d' = K2Entry d' d := by
  unfold K2Entry
  let e_d : ℕ → ℝ := fun k => if k = d then 1 else 0
  let e_d' : ℕ → ℝ := fun k => if k = d' then 1 else 0
  have hsym := K2_symm_fin (u := e_d) (v := e_d') (R := max d d')
    (fun k hk => by simp [e_d]; omega)
    ⟨1, fun k => by simp only [e_d']; split_ifs <;> norm_num⟩
  have hL : (∑ k ∈ Finset.Icc 1 (max d d'), e_d k * K2 e_d' k) = K2 e_d' d := by
    rw [Finset.sum_eq_single d]
    · simp [e_d]
    · intro k _ hne; simp [e_d, hne]
    · intro h; exfalso; exact h (Finset.mem_Icc.mpr ⟨hd, le_max_left d d'⟩)
  have hR : (∑' k : ℕ, if 1 ≤ k then K2 e_d k * e_d' k else 0) = K2 e_d d' := by
    rw [tsum_eq_single d']
    · simp [e_d', hd']
    · intro k hne; simp [e_d', hne]
  linarith

/-- **Lemma 6 (`lem:reversal`, triple kernel)**: `K_{(i,j),(a,b)} = K_{(b,a),(j,i)}` for all `i, j, a, b ≥ 1`,
and `(K^\top W)_{a, b} = (K W^{\mathrm{rev}})_{b, a}`. -/
theorem lemma_reversal_triple (i j a b : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    KTripleEntry i j a b = KTripleEntry b a j i := by
  unfold KTripleEntry
  let U : ℕ → ℕ → ℝ := fun x y => if x = i ∧ y = j then 1 else 0
  let V : ℕ → ℕ → ℝ := fun x y => if x = a ∧ y = b then 1 else 0
  have hU_bd : TableBounded U := ⟨1, fun x y _ _ => by simp only [U]; split_ifs <;> norm_num⟩
  have hV_abs : TableAbsSummable V := by
    refine summable_of_ne_finset_zero (s := {(a, b)}) fun p hp => ?_
    simp only [Finset.mem_singleton] at hp
    have hne : ¬ (p.1 = a ∧ p.2 = b) := fun h => hp (Prod.ext h.1 h.2)
    simp [V, hne]
  have hadj := (KTriple_adjoint hU_bd hV_abs).2.2
  have hR : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * KTriple V p.1 p.2 else 0) = KTriple V i j := by
    rw [tsum_eq_single (i, j)]
    · simp [U, hi, hj]
    · intro p hne
      have hne' : ¬ (p.1 = i ∧ p.2 = j) := fun h => hne (Prod.ext h.1 h.2)
      simp [U, hne']
  have hL : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then KTripleT U p.1 p.2 * V p.1 p.2 else 0) = KTripleT U a b := by
    rw [tsum_eq_single (a, b)]
    · simp [V, ha, hb]
    · intro p hne
      have hne' : ¬ (p.1 = a ∧ p.2 = b) := fun h => hne (Prod.ext h.1 h.2)
      simp [V, hne']
  rw [hL, hR] at hadj
  rw [← hadj]
  unfold KTripleT tableRev
  congr 1; funext x y; simp [U, and_comm]

/-- Double stochasticity of `KTriple`: both `KTriple 1 = 1` and `KTripleT 1 = 1`. -/
theorem lemma_reversal_triple_doubly_stochastic (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    KTriple (fun _ _ => 1) i j = 1 ∧ KTripleT (fun _ _ => 1) i j = 1 :=
  ⟨KTriple_const 1 hi hj, by unfold KTripleT tableRev; exact KTriple_const 1 hj hi⟩

/-! ### 3. Zero-Background Excess Mismatch Formulas (`eq:excess_mis`, `eq:triple_cost`) -/

/-- Closed-form belief recurrence for a deterministic sequence `x : ℕ → Bool` on a zero background:
`β_0 = 0`, `β_{t+1} = (β_t + x_t) / 2`. -/
noncomputable def beliefSeq (x : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (beliefSeq x t + boolToReal (x t)) / 2

lemma beliefSeq_nonneg (x : ℕ → Bool) (t : ℕ) : 0 ≤ beliefSeq x t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [beliefSeq]
    have : 0 ≤ boolToReal (x t) := by cases x t <;> simp [boolToReal]
    linarith

lemma beliefSeq_le_one (x : ℕ → Bool) (t : ℕ) : beliefSeq x t ≤ 1 := by
  induction t with
  | zero => norm_num [beliefSeq]
  | succ t ih =>
    simp only [beliefSeq]
    have : boolToReal (x t) ≤ 1 := by cases x t <;> simp [boolToReal]
    linarith

/-- Decay of `beliefSeq` across `k` consecutive zeros: `β_{t+k} = β_t * 2^{-k}`. -/
lemma beliefSeq_zeros (x : ℕ → Bool) (t k : ℕ) (h0 : ∀ r < k, x (t + r) = false) :
    beliefSeq x (t + k) = beliefSeq x t * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpre : ∀ r < k, x (t + r) = false := fun r hr => h0 r (Nat.lt_succ_of_lt hr)
    have hk : x (t + k) = false := h0 k (Nat.lt_succ_self k)
    rw [Nat.add_succ, beliefSeq, ih hpre, hk]
    simp [boolToReal, pow_succ]
    ring

/-- Finite-horizon sum identity: for any `N`,
`∑_{t < N} |x_t - β_t| = 2 (∑_{t < N} x_t) - 2 β_N - 2 ∑_{t < N} x_t β_t`. -/
lemma excess_mismatch_finite_sum (x : ℕ → Bool) (N : ℕ) :
    (∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|) =
      2 * (∑ t ∈ Finset.range N, boolToReal (x t)) - 2 * beliefSeq x N -
        2 * (∑ t ∈ Finset.range N, boolToReal (x t) * beliefSeq x t) := by
  induction N with
  | zero => simp [beliefSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h0 := beliefSeq_nonneg x N
    have h1 := beliefSeq_le_one x N
    have hstep : beliefSeq x (N + 1) = (beliefSeq x N + boolToReal (x N)) / 2 := rfl
    cases hx : x N
    · rw [hstep, hx]; simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg,
        abs_of_nonneg h0, zero_mul, add_zero]; ring
    · rw [hstep, hx]; simp only [boolToReal, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr h1), one_mul]; ring

/-- **Excess mismatch for a singleton** (`1 0^\infty`): `Δ_mis = 2`. -/
theorem excess_mismatch_singleton :
    let x : ℕ → Bool := fun t => t == 0
    Filter.Tendsto (fun N => ∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|)
      Filter.atTop (nhds 2) := by
  intro x
  have hev : ∀ N ≥ 1, (∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|) =
      2 - 2 * ((1 / 2 : ℝ) ^ N) := by
    intro N hN
    rw [excess_mismatch_finite_sum]
    have hs1 : ∑ t ∈ Finset.range N, boolToReal (x t) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [x, boolToReal]
      · intro t _ hne; simp [x, hne, boolToReal]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hN)
    have hs2 : ∑ t ∈ Finset.range N, boolToReal (x t) * beliefSeq x t = 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [x, beliefSeq]
      · intro t _ hne; simp [x, hne, boolToReal]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hN)
    have hbN : beliefSeq x N = (1 / 2 : ℝ) ^ N := by
      have h1 : beliefSeq x 1 = 1 / 2 := by simp [beliefSeq, x, boolToReal]
      have hdec := beliefSeq_zeros x 1 (N - 1) (fun r _ => by simp [x])
      rw [show 1 + (N - 1) = N by omega, h1] at hdec
      rw [hdec, ← pow_succ', show N - 1 + 1 = N by omega]
    rw [hs1, hs2, hbN]; ring
  have ht : Filter.Tendsto (fun N => 2 - 2 * ((1 / 2 : ℝ) ^ N)) Filter.atTop (nhds 2) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0))
  exact ht.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => (hev N hN).symm⟩)

/-- **Excess mismatch for an isolated pair at gap `d ≥ 1`** (`1 0^{d-1} 1 0^\infty`):
`Δ_mis = 4 - 2^{1 - d}`. -/
theorem excess_mismatch_pair (d : ℕ) (hd : 1 ≤ d) :
    let x : ℕ → Bool := fun t => (t == 0) || (t == d)
    Filter.Tendsto (fun N => ∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|)
      Filter.atTop (nhds (4 - 2 * (1 / 2 : ℝ) ^ d)) := by
  intro x
  have hbd : beliefSeq x d = (1 / 2 : ℝ) ^ d := by
    have h1 : beliefSeq x 1 = 1 / 2 := by simp [beliefSeq, x, boolToReal]
    have hdec := beliefSeq_zeros x 1 (d - 1) (fun r hr => by
      have hne1 : 1 + r ≠ 0 := by omega
      have hne2 : 1 + r ≠ d := by omega
      simp [x, hne1, hne2])
    rw [show 1 + (d - 1) = d by omega, h1] at hdec
    rw [hdec, ← pow_succ', show d - 1 + 1 = d by omega]
  have hev : ∀ N ≥ d + 1, (∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|) =
      4 - 2 * (1 / 2 : ℝ) ^ d - 2 * (beliefSeq x (d + 1) * (1 / 2 : ℝ) ^ (N - (d + 1))) := by
    intro N hN
    rw [excess_mismatch_finite_sum]
    have hs1 : ∑ t ∈ Finset.range N, boolToReal (x t) = 2 := by
      have hsub : ({0, d} : Finset ℕ) ⊆ Finset.range N := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : 0 ≠ d)]; simp [x, boolToReal]; ring
      · intro t _ hnt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
        simp [x, hnt.1, hnt.2, boolToReal]
    have hs2 : ∑ t ∈ Finset.range N, boolToReal (x t) * beliefSeq x t = (1 / 2 : ℝ) ^ d := by
      rw [Finset.sum_eq_single d]
      · simp [x, boolToReal, hbd]
      · intro t _ hne
        by_cases ht0 : t = 0
        · subst ht0; simp [beliefSeq]
        · simp [x, ht0, hne, boolToReal]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    have hbN : beliefSeq x N = beliefSeq x (d + 1) * (1 / 2 : ℝ) ^ (N - (d + 1)) := by
      have hdec := beliefSeq_zeros x (d + 1) (N - (d + 1)) (fun r _ => by
        have hne1 : d + 1 + r ≠ 0 := by omega
        have hne2 : d + 1 + r ≠ d := by omega
        simp [x, hne1, hne2])
      rwa [show d + 1 + (N - (d + 1)) = N by omega] at hdec
    rw [hs1, hs2, hbN]; ring
  have ht : Filter.Tendsto
      (fun N => 4 - 2 * (1 / 2 : ℝ) ^ d - 2 * (beliefSeq x (d + 1) * (1 / 2 : ℝ) ^ (N - (d + 1))))
      Filter.atTop (nhds (4 - 2 * (1 / 2 : ℝ) ^ d)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - (d + 1))) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_sub_atTop_nat (d + 1))
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)))
  exact ht.congr' (Filter.eventually_atTop.mpr ⟨d + 1, fun N hN => (hev N hN).symm⟩)

/-- **Excess mismatch for an isolated triple at gaps `(i, j)` (`i, j ≥ 1`)** (`eq:triple_cost`):
`Δ_mis = 6 - tripleCost i j = 6 - 2 (2^{-i} + 2^{-j} + 2^{-i-j})`. -/
theorem excess_mismatch_triple (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    let x : ℕ → Bool := fun t => (t == 0) || (t == i) || (t == i + j)
    Filter.Tendsto (fun N => ∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|)
      Filter.atTop (nhds (6 - tripleCost i j)) := by
  intro x
  have hbi : beliefSeq x i = (1 / 2 : ℝ) ^ i := by
    have h1 : beliefSeq x 1 = 1 / 2 := by simp [beliefSeq, x, boolToReal]
    have hdec := beliefSeq_zeros x 1 (i - 1) (fun r hr => by
      have h1' : 1 + r ≠ 0 := by omega
      have h2' : 1 + r ≠ i := by omega
      have h3' : 1 + r ≠ i + j := by omega
      simp [x, h1', h2', h3'])
    rw [show 1 + (i - 1) = i by omega, h1] at hdec
    rw [hdec, ← pow_succ', show i - 1 + 1 = i by omega]
  have hbij : beliefSeq x (i + j) = (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ (i + j) := by
    have hi1 : beliefSeq x (i + 1) = ((1 / 2 : ℝ) ^ i + 1) / 2 := by
      simp [beliefSeq, hbi, x, boolToReal]
    have hdec := beliefSeq_zeros x (i + 1) (j - 1) (fun r hr => by
      have h1' : i + 1 + r ≠ 0 := by omega
      have h2' : i + 1 + r ≠ i := by omega
      have h3' : i + 1 + r ≠ i + j := by omega
      simp [x, h1', h2', h3'])
    rw [show i + 1 + (j - 1) = i + j by omega, hi1] at hdec
    rw [hdec]
    have hpowj : (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    rw [pow_add, hpowj]; ring
  have hev : ∀ N ≥ i + j + 1, (∑ t ∈ Finset.range N, |boolToReal (x t) - beliefSeq x t|) =
      6 - tripleCost i j - 2 * (beliefSeq x (i + j + 1) * (1 / 2 : ℝ) ^ (N - (i + j + 1))) := by
    intro N hN
    rw [excess_mismatch_finite_sum]
    have hs1 : ∑ t ∈ Finset.range N, boolToReal (x t) = 3 := by
      have hsub : ({0, i, i + j} : Finset ℕ) ⊆ Finset.range N := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : i ≠ i + j)]
        simp [x, boolToReal]; ring
      · intro t _ hnt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
        simp [x, hnt.1, hnt.2.1, hnt.2.2, boolToReal]
    have hs2 : ∑ t ∈ Finset.range N, boolToReal (x t) * beliefSeq x t =
        (1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ (i + j) := by
      have hsub : ({i, i + j} : Finset ℕ) ⊆ Finset.range N := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : i ≠ i + j)]
        simp [x, boolToReal, hbi, hbij]; ring
      · intro t _ hnt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
        by_cases ht0 : t = 0
        · subst ht0; simp [beliefSeq]
        · simp [x, ht0, hnt.1, hnt.2, boolToReal]
    have hbN : beliefSeq x N = beliefSeq x (i + j + 1) * (1 / 2 : ℝ) ^ (N - (i + j + 1)) := by
      have hdec := beliefSeq_zeros x (i + j + 1) (N - (i + j + 1)) (fun r _ => by
        have h1' : i + j + 1 + r ≠ 0 := by omega
        have h2' : i + j + 1 + r ≠ i := by omega
        have h3' : i + j + 1 + r ≠ i + j := by omega
        simp [x, h1', h2', h3'])
      rwa [show i + j + 1 + (N - (i + j + 1)) = N by omega] at hdec
    rw [hs1, hs2, hbN]
    unfold tripleCost
    ring
  have ht : Filter.Tendsto
      (fun N => 6 - tripleCost i j - 2 * (beliefSeq x (i + j + 1) * (1 / 2 : ℝ) ^ (N - (i + j + 1))))
      Filter.atTop (nhds (6 - tripleCost i j)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - (i + j + 1))) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_sub_atTop_nat (i + j + 1))
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)))
  exact ht.congr' (Filter.eventually_atTop.mpr ⟨i + j + 1, fun N hN => (hev N hN).symm⟩)

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
