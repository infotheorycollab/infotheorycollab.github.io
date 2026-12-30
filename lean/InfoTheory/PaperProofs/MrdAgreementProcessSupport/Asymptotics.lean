import InfoTheory.PaperProofs.MrdAgreementProcessSupport.GeneratingFunc

/-!
# Threshold and Window Asymptotics (Theorem 2 and Corollary 2)

This module proves:
- **Theorem 2** (`thm:threshold`, `theorem2_threshold`): for fixed `q` and integer `c`,
  along any admissible sequence of MRD codes with `m = t(n - t) + c` and `n → ∞`,
  `d_TV(X, Y) → 0 ↔ t = o(n)`.
- **Corollary 2** (`cor:window`):
  1. `corollary2_critical_covering`: at `m = t(n - t)`, every MRD code with `t ≤ n / 64`
     has covering radius `n - k`.
  2. `corollary2_log_window`: for fixed `q` and `t = o(n)`, uniformly over all MRD codes
     and heights `m ≥ t(n - t) - log_q(n / t) + 7`, `e^λ p_C → 1`.
  3. `corollary2_limiting_density`: if also `t → ∞` and `m = t(n - t) + c`, then
     `p_C → exp(-q^{-c} / ∏'_{i : ℕ} (1 - q^{-(i + 1)}))`.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace InfoTheory.PaperProofs.MrdAgreementProcess

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section Helpers

/-- `etaR R → 0` as `R → ∞`. -/
lemma tendsto_etaR_zero : Tendsto etaR atTop (nhds 0) := by
  unfold etaR
  -- `3 * (4/5)^R → 0` and `(3R + 128R^2) * (3/8)^R → 0`.
  have h1 : Tendsto (fun R : ℕ => 3 * (4 / 5 : ℝ) ^ R) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)
    simpa using h.const_mul 3
  have h2 : Tendsto (fun R : ℕ => (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R) atTop (nhds 0) := by
    -- Bound `(3*R + 128*R^2) * (3/8)^R ≤ 131 * (R^2 * (3/8)^R)` and use `(3/4)^R`:
    -- Elementary: for `R ≥ 1`, `R ≤ 2^R`, so `R^2 ≤ 4^R`, Wait: `4 * 3/8 = 3/2 > 1`.
    -- Better: `(R : ℝ) ^ 2 * (3 / 8)^R = (R^2 * (3/4)^R) * (1/2)^R`, or use `(3/8)^R ≤ (1/2)^R`?
    -- Actually `tendsto_pow_const_mul_const_pow_of_lt_one` or `isLittleO_pow_exp`!
    -- Simplest elementary bound: for all `R`, `R ≤ 2 * (5/4)^R`? Wait: `(4/3)^R ≥ 1 + R/3 + R(R-1)/18`!
    -- Even simpler: `(2 : ℝ)^R ≥ R * (R - 1) / 2`? No, we need base `< 8/3`, e.g., `2 < 8/3`!
    -- Wait: `(2 : ℝ)^R` has `2 * (3/8) = 3/4 < 1`!!
    -- And for `R ≥ 10`, `3*R + 128*R^2 ≤ 2^R`? Let's check: for `R ≥ 20`, `2^20 = 1048576 > 128 * 400 + 60 = 51260`!
    -- Even better: for ALL `R : ℕ`, `R^2 ≤ 16 * (3/2)^R`? Let's just prove by induction:
    -- `∀ R : ℕ, 3 * (R : ℝ) + 128 * (R : ℝ) ^ 2 ≤ 100000 * (2 : ℝ) ^ R`!
    -- Wait: `R = 0`: `0 ≤ 100000`.
    -- Wait: `(2 : ℝ) ^ R ≥ R^2 / 10` for all `R`? For `R = 4`, `16 ≥ 1.6`; `R = 5`, `32 ≥ 2.5`;
    -- Induction: `(R + 1)^2 ≤ 2 * R^2` for `R ≥ 3`! So `∀ R, (R : ℝ)^2 ≤ 9 * (2 : ℝ)^R`!
    have hsq_le : ∀ R : ℕ, (R : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ R := by
      intro R
      induction R with
      | zero => norm_num
      | succ R ih =>
        rcases lt_or_ge R 3 with hR3 | hR3
        · interval_cases R <;> norm_num
        · have hR_r : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
          have hstep : ((R + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (R : ℝ) ^ 2 := by push_cast; nlinarith
          calc ((R + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (R : ℝ) ^ 2 := hstep
            _ ≤ 2 * (9 * (2 : ℝ) ^ R) := by linarith
            _ = 9 * (2 : ℝ) ^ (R + 1) := by rw [pow_succ']; ring
    have hdom : ∀ R : ℕ, (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R ≤
        1179 * (3 / 4 : ℝ) ^ R := by
      intro R
      have h1' : (R : ℝ) ≤ (R : ℝ) ^ 2 + 1 := by
        have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        nlinarith [sq_nonneg ((R : ℝ) - 1)]
      have h2' : 3 * (R : ℝ) + 128 * (R : ℝ) ^ 2 ≤ 1179 * (2 : ℝ) ^ R := by
        have hsq := hsq_le R
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        nlinarith
      calc (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R
          ≤ (1179 * (2 : ℝ) ^ R) * (3 / 8 : ℝ) ^ R :=
            mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = 1179 * (3 / 4 : ℝ) ^ R := by rw [mul_assoc, ← mul_pow]; norm_num
    have h34 : Tendsto (fun R : ℕ => 1179 * (3 / 4 : ℝ) ^ R) atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)
      simpa using h.const_mul 1179
    exact squeeze_zero (fun R => by positivity) hdom h34
  simpa using h1.add h2

/-- Total mass of `lawX (t := t) C` is `1`. -/
lemma tsum_lawX_eq_one {n m t : ℕ} (C : Finset (LinMap F n m)) :
    (∑' x : PairIndex t C → ℕ, lawX (t := t) C x) = 1 := by
  let I := PairIndex t C
  let S : Finset (I → ℕ) := Finset.univ.image (agreementProcess C)
  have hsupp : ∀ x : I → ℕ, x ∉ S → lawX (t := t) C x = 0 := by
    intro x hx
    unfold lawX
    have hempty : Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A _ heq
      exact hx (Finset.mem_image.mpr ⟨A, Finset.mem_univ A, heq⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [tsum_eq_sum hsupp]
  unfold lawX
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hpart : ∑ x ∈ S, (Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x)).card =
      Fintype.card (LinMap F n m) := by
    rw [← Finset.card_biUnion]
    · have hunion : S.biUnion (fun x => Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x)) =
          Finset.univ := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨agreementProcess C A, Finset.mem_image.mpr ⟨A, Finset.mem_univ A, rfl⟩, rfl⟩
      rw [hunion, Finset.card_univ]
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  have hpos : (Fintype.card (LinMap F n m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hpos

/-- Event lower bound for `tvDist`: if `p, q` are probability distributions (`≥ 0`, total sum `1`)
and `p x = 0` on `E`, then `∑'_{x : E x} q x ≤ tvDist p q`. -/
lemma event_le_tvDist_of_zero {α : Type*} (p q : α → ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp1 : ∑' x, p x = 1) (hq1 : ∑' x, q x = 1)
    (E : α → Prop) [DecidablePred E] (hpE : ∀ x, E x → p x = 0) :
    (∑' x : α, if E x then q x else 0) ≤ tvDist p q := by
  have hqE_s : Summable (fun x => if E x then q x else 0) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hq_nn x; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact hq_nn x]) hq_sum
  have hqEc_s : Summable (fun x => if ¬ E x then q x else 0) :=
    Summable.of_nonneg_of_le (fun x => by by_cases h : E x <;> simp [h, hq_nn x])
      (fun x => by by_cases h : E x <;> simp [h, hq_nn x]) hq_sum
  have hpEc_s : Summable (fun x => if ¬ E x then p x else 0) :=
    Summable.of_nonneg_of_le (fun x => by by_cases h : E x <;> simp [h, hp_nn x])
      (fun x => by by_cases h : E x <;> simp [h, hp_nn x]) hp_sum
  have hq_split : (∑' x, if E x then q x else 0) + (∑' x, if ¬ E x then q x else 0) = 1 := by
    rw [← hqE_s.tsum_add hqEc_s]
    have hpt : ∀ x, (if E x then q x else 0) + (if ¬ E x then q x else 0) = q x := fun x => by
      by_cases h : E x <;> simp [h]
    simp_rw [hpt]; exact hq1
  have hp_Ec : (∑' x, if ¬ E x then p x else 0) = 1 := by
    have hpt : ∀ x, (if ¬ E x then p x else 0) = p x := fun x => by
      by_cases h : E x
      · simp [h, hpE x h]
      · simp [h]
    simp_rw [hpt]; exact hp1
  -- So `2 * ∑_{E} q = ∑_{E} (q - p) + ∑_{E^c} (p - q) ≤ ∑ |p - q| = 2 * tvDist p q`!
  have h2eq : 2 * (∑' x, if E x then q x else 0) =
      ∑' x, ((if E x then q x else 0) + ((if ¬ E x then p x else 0) - (if ¬ E x then q x else 0))) := by
    rw [hqE_s.tsum_add (hpEc_s.sub hqEc_s), hpEc_s.tsum_sub hqEc_s, hp_Ec]
    linarith
  have habs_s : Summable (fun x => |p x - q x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (p x) (q x)
      rwa [abs_of_nonneg (hp_nn x), abs_of_nonneg (hq_nn x)] at this) (hp_sum.add hq_sum)
  have hle_pt : ∀ x,
      (if E x then q x else 0) + ((if ¬ E x then p x else 0) - (if ¬ E x then q x else 0)) ≤ |p x - q x| := by
    intro x
    by_cases h : E x
    · simp only [h, ↓reduceIte, not_true_eq_false, sub_self, add_zero, hpE x h, zero_sub, abs_neg,
        abs_of_nonneg (hq_nn x), le_rfl]
    · simp only [h, ↓reduceIte, not_false_eq_true, zero_add]
      exact le_abs_self (p x - q x)
  have hle_sum := Summable.tsum_le_tsum hle_pt (hqE_s.add (hpEc_s.sub hqEc_s)) habs_s
  unfold tvDist
  linarith

set_option maxHeartbeats 800000 in
/-- Lower bound on `tvDist (lawX (t := t) C) (lawY (t := t) C)` using the support-size bound `|supp X| ≤ Q^n`
on `j`-atom configurations (used in Theorem 2). -/
lemma tvDist_ge_support_bound {n m k : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (j : ℕ) :
    let t := k + 1
    let lam := lambdaParam F n m t
    let Q : ℝ := (Fintype.card F : ℝ) ^ m
    Real.exp (-lam) * (lam ^ j / (Nat.factorial j : ℝ) - Q ^ ((n : ℝ) - (t : ℝ) * (j : ℝ))) ≤
      tvDist (lawX (t := t) C) (lawY (t := t) C) := by
  intro t lam Q
  let I := PairIndex t C
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hQ_pos : (0 : ℝ) < Q := by positivity
  let rate : ℝ := 1 / Q ^ t
  have hrate_nn : 0 ≤ rate := by positivity
  have hI_rate : (Fintype.card I : ℝ) * rate = lam := by
    dsimp only [I, rate, Q, lam]; rw [mul_one_div]; exact card_pairIndex_div_Q_pow hC
  let SuppX : Finset (I → ℕ) := Finset.univ.image (agreementProcess C)
  let E : (I → ℕ) → Prop := fun x => (∑ i : I, x i) = j ∧ x ∉ SuppX
  have hp_nn : ∀ x, 0 ≤ lawX (t := t) C x := fun x => by unfold lawX; positivity
  have hY_eq : lawY (t := t) C = poissonProb (I := I) rate := by
    have hrate_eq : ((Fintype.card F : ℝ) ^ m)⁻¹ ^ t = rate := by
      dsimp only [rate, Q]; rw [one_div, inv_pow]
    funext x
    unfold lawY poissonProb
    exact Finset.prod_congr (by ext i; simp) (fun i _ => by rw [hrate_eq])
  have hq_nn : ∀ x, 0 ≤ lawY (t := t) C x := fun x => by
    rw [hY_eq]; unfold poissonProb; exact Finset.prod_nonneg fun _ _ => by positivity
  have hp_sum : Summable (lawX (t := t) C) := by
    refine summable_of_ne_finset_zero (s := SuppX) fun x hx => ?_
    unfold lawX
    have hempty : Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A _ heq
      exact hx (Finset.mem_image.mpr ⟨A, Finset.mem_univ A, heq⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hq_sum : Summable (lawY (t := t) C) := by
    rw [hY_eq]
    exact Summable.of_abs (summable_poissonProb (I := I) rate hrate_nn)
  have hY1 : (∑' x : I → ℕ, lawY (t := t) C x) = 1 := by
    rw [hY_eq]
    exact tsum_poissonProb_eq_one (I := I) rate hrate_nn
  have hpE : ∀ x, E x → lawX (t := t) C x = 0 := by
    intro x ⟨_, hx⟩
    unfold lawX
    have hempty : Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A _ heq
      exact hx (Finset.mem_image.mpr ⟨A, Finset.mem_univ A, heq⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hev := event_le_tvDist_of_zero (lawX (t := t) C) (lawY (t := t) C) hp_nn hq_nn hp_sum hq_sum
    (tsum_lawX_eq_one C) hY1 E hpE
  -- Split `∑_{∑ x = j} lawY x = ∑_{E} lawY x + ∑_{∑ x = j ∧ x ∈ SuppX} lawY x`.
  have hsplit : (∑' x : I → ℕ, if (∑ i : I, x i) = j then lawY (t := t) C x else 0) =
      (∑' x : I → ℕ, if E x then lawY (t := t) C x else 0) +
      (∑' x : I → ℕ, if (∑ i : I, x i) = j ∧ x ∈ SuppX then lawY (t := t) C x else 0) := by
    have hs1 : Summable (fun x : I → ℕ => if E x then lawY (t := t) C x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hq_nn x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hq_nn x]) hq_sum
    have hs2 : Summable (fun x : I → ℕ => if (∑ i : I, x i) = j ∧ x ∈ SuppX then lawY (t := t) C x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hq_nn x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hq_nn x]) hq_sum
    rw [← hs1.tsum_add hs2]
    congr 1; funext x
    by_cases h1 : (∑ i : I, x i) = j <;> by_cases h2 : x ∈ SuppX <;> simp [E, h1, h2]
  -- Evaluate the LHS of `hsplit` as `poissonScalar lam j`.
  have htotal_j : (∑' x : I → ℕ, if (∑ i : I, x i) = j then lawY (t := t) C x else 0) =
      Real.exp (-lam) * lam ^ j / (Nat.factorial j : ℝ) := by
    rw [hY_eq]
    have hsub : (∑' x : I → ℕ, if (∑ i : I, x i) = j then poissonProb (I := I) rate x else 0) =
        ∑' x : { x : I → ℕ // (∑ i : I, x i) = j }, poissonProb (I := I) rate x.1 := by
      symm
      exact (tsum_subtype {x : I → ℕ | (∑ i : I, x i) = j} (poissonProb (I := I) rate)).trans (by
        congr 1; funext x; by_cases h : (∑ i : I, x i) = j <;> simp [Set.indicator, h])
    rw [hsub]
    have h := tsum_poissonProb_sum_eq (I := I) rate hrate_nn j
    rw [hI_rate] at h
    exact h
  -- Upper bound the second term of `hsplit` by `Real.exp (-lam) * Q^(n - t*j)`.
  have hpt_Y : ∀ x : I → ℕ, (∑ i : I, x i) = j → lawY (t := t) C x ≤ Real.exp (-lam) * Q ^ (-(t : ℝ) * (j : ℝ)) := by
    intro x hxj
    rw [hY_eq]
    unfold poissonProb
    have hprod_le : ∏ i : I, Real.exp (-rate) * rate ^ (x i) / (Nat.factorial (x i) : ℝ) ≤
        ∏ i : I, (Real.exp (-rate) * rate ^ (x i)) := by
      have hle_s : ∀ s : Finset I,
          ∏ i ∈ s, (Real.exp (-rate) * rate ^ (x i) / (Nat.factorial (x i) : ℝ)) ≤
          ∏ i ∈ s, (Real.exp (-rate) * rate ^ (x i)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hfac1 : (1 : ℝ) ≤ (Nat.factorial (x a) : ℝ) := by exact_mod_cast Nat.factorial_pos (x a)
          have ha_le : Real.exp (-rate) * rate ^ (x a) / (Nat.factorial (x a) : ℝ) ≤
              Real.exp (-rate) * rate ^ (x a) := div_le_self (by positivity) hfac1
          exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      exact hle_s Finset.univ
    refine le_trans hprod_le (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul,
      Finset.prod_pow_eq_pow_sum, hxj]
    have hexp_eq : (Fintype.card I : ℝ) * -rate = -lam := by rw [mul_neg, hI_rate]
    rw [hexp_eq]
    congr 1
    dsimp only [rate]
    rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hQ_pos)]
    congr 1
    push_cast; ring
  have hsupp_bound :
      (∑' x : I → ℕ, if (∑ i : I, x i) = j ∧ x ∈ SuppX then lawY (t := t) C x else 0) ≤
      Real.exp (-lam) * Q ^ ((n : ℝ) - (t : ℝ) * (j : ℝ)) := by
    rw [tsum_eq_sum (s := SuppX) (fun x hx => by simp [hx])]
    calc ∑ x ∈ SuppX, (if (∑ i : I, x i) = j ∧ x ∈ SuppX then lawY (t := t) C x else 0)
        ≤ ∑ _x ∈ SuppX, Real.exp (-lam) * Q ^ (-(t : ℝ) * (j : ℝ)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          by_cases hxj : (∑ i : I, x i) = j
          · simp only [hxj, hx, and_self, ↓reduceIte]
            exact hpt_Y x hxj
          · simp only [hxj, false_and, ↓reduceIte]; positivity
      _ = (SuppX.card : ℝ) * (Real.exp (-lam) * Q ^ (-(t : ℝ) * (j : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (LinMap F n m) : ℝ) * (Real.exp (-lam) * Q ^ (-(t : ℝ) * (j : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast le_trans Finset.card_image_le (by simp)
      _ = Real.exp (-lam) * Q ^ ((n : ℝ) - (t : ℝ) * (j : ℝ)) := by
          have hcard : (Fintype.card (LinMap F n m) : ℝ) = Q ^ (n : ℝ) := by
            rw [card_linMap, Real.rpow_natCast]
            dsimp only [Q]; push_cast; rw [← pow_mul]
          rw [hcard, mul_left_comm, ← Real.rpow_add hQ_pos]
          congr 2; ring
  have hE_ge : Real.exp (-lam) * (lam ^ j / (Nat.factorial j : ℝ) - Q ^ ((n : ℝ) - (t : ℝ) * (j : ℝ))) ≤
      ∑' x : I → ℕ, if E x then lawY (t := t) C x else 0 := by
    rw [mul_sub, ← mul_div_assoc]
    linarith [hsplit, htotal_j, hsupp_bound]
  exact le_trans hE_ge hev

end Helpers

section Theorem2

set_option maxHeartbeats 400000 in
/-- **Theorem 2** (`thm:threshold`): Fix `q = |F|` and an integer `c`. Along any sequence of
admissible MRD codes `(n_r, m_r, k_r, C_r)` with `m_r = t_r(n_r - t_r) + c` (where `t_r = k_r + 1`)
and `n_r → ∞`, we have `d_TV(X, Y) → 0 ↔ t_r / n_r → 0`. -/
theorem theorem2_threshold (c : ℤ)
    (n m k : ℕ → ℕ)
    (C : ∀ r : ℕ, Finset (LinMap F (n r) (m r)))
    (hC : ∀ r, IsMRDCode (k r) (C r))
    (hk1 : ∀ r, 1 ≤ k r)
    (hk : ∀ r, k r < n r)
    (hmn : ∀ r, n r ≤ m r)
    (hm : ∀ r, (m r : ℤ) = ((k r + 1 : ℕ) : ℤ) * ((n r - (k r + 1) : ℕ) : ℤ) + c)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun r => tvDist (lawX (t := k r + 1) (C r)) (lawY (t := k r + 1) (C r))) atTop (nhds 0) ↔
    Tendsto (fun r => ((k r + 1 : ℕ) : ℝ) / (n r : ℝ)) atTop (nhds 0) := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  -- Uniform bounds `q^{-c} ≤ λ_r < 4 q^{-c}` for every `r`!
  have hlam_bounds : ∀ r,
      (q : ℝ) ^ (-(c : ℝ)) ≤ lambdaParam F (n r) (m r) (k r + 1) ∧
      lambdaParam F (n r) (m r) (k r + 1) < 4 * (q : ℝ) ^ (-(c : ℝ)) := by
    intro r
    have h := lambdaParam_bounds (F := F) (n := n r) (m := m r) (t := k r + 1) (hk r)
    have hexp : (((k r + 1) * (n r - (k r + 1)) : ℕ) : ℤ) - (m r : ℤ) = -c := by
      have h1 := hm r
      push_cast at h1 ⊢
      linarith
    rw [hexp] at h
    have hz : (Fintype.card F : ℝ) ^ (-c) = (q : ℝ) ^ (-(c : ℝ)) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [hz] at h
    exact h
  constructor
  · -- Necessity (`→`): if `t_r / n_r ↛ 0`, extract a frequent `a > 0` and apply `tvDist_ge_support_bound`.
    intro htv
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    -- So `∀ N, ∃ r ≥ N, ε ≤ |(t_r : ℝ) / n_r - 0| = t_r / n_r`!
    have hfreq : ∀ N : ℕ, ∃ r ≥ N, ε ≤ ((k r + 1 : ℕ) : ℝ) / (n r : ℝ) := by
      intro N
      obtain ⟨r, hrN, hrge⟩ := hnot N
      refine ⟨r, hrN, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrge
      exact hrge
    -- Pick integer `j` with `1 / ε < j` (so `ε * j > 1`).
    let j : ℕ := Nat.floor (1 / ε) + 1
    have hεj : 1 < ε * (j : ℝ) := by
      have h1 : 1 / ε < (j : ℝ) := by dsimp only [j]; push_cast; exact Nat.lt_floor_add_one (1 / ε)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    -- Uniform positive lower bound `c₀ := exp(-4 q^{-c}) * (q^{-c})^j / j!`.
    let c₀ : ℝ := Real.exp (-(4 * (q : ℝ) ^ (-(c : ℝ)))) *
      (((q : ℝ) ^ (-(c : ℝ))) ^ j / (Nat.factorial j : ℝ))
    have hc₀_pos : 0 < c₀ := by positivity
    -- Since `tvDist → 0`, eventually `tvDist < c₀ / 2`.
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htv) (c₀ / 2) (by positivity)
    -- Since `n_r → ∞`, eventually `n_r` is large enough that `Q_r^{n_r - t_r * j} ≤ (1/2) * (q^{-c})^j / j!`.
    have hQ_small : ∃ M : ℕ, ∀ r, M ≤ n r → ε ≤ ((k r + 1 : ℕ) : ℝ) / (n r : ℝ) →
        ((q : ℝ) ^ (m r)) ^ ((n r : ℝ) - ((k r + 1 : ℕ) : ℝ) * (j : ℝ)) ≤
          ((q : ℝ) ^ (-(c : ℝ))) ^ j / (Nat.factorial j : ℝ) / 2 := by
      -- Since `m r ≥ n r ≥ 1` and `n_r - t_r * j ≤ -(ε * j - 1) * n_r`,
      -- `Q_r^{n_r - t_r * j} ≤ q^{-(ε * j - 1) * n_r} → 0`!
      have htend : Tendsto (fun M : ℕ => (q : ℝ) ^ (-(ε * (j : ℝ) - 1) * (M : ℝ))) atTop (nhds 0) := by
        have hbase : (q : ℝ) ^ (-(ε * (j : ℝ) - 1)) < 1 := by
          rw [Real.rpow_neg (le_of_lt hq_pos)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by linarith))
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
          (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) hbase
        convert hpow using 1
        funext M
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend)
        (((q : ℝ) ^ (-(c : ℝ))) ^ j / (Nat.factorial j : ℝ) / 2) (by positivity)
      refine ⟨max M₀ 1, fun r hrM hεr => ?_⟩
      have hn_pos : (0 : ℝ) < (n r : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M₀ 1) hrM))
      have hntj : (n r : ℝ) - ((k r + 1 : ℕ) : ℝ) * (j : ℝ) ≤ -(ε * (j : ℝ) - 1) * (n r : ℝ) := by
        have h1 : ε * (n r : ℝ) ≤ ((k r + 1 : ℕ) : ℝ) := (le_div_iff₀ hn_pos).mp hεr
        nlinarith
      have hm1 : (1 : ℝ) ≤ (m r : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_right M₀ 1) hrM) (hmn r)
      have hQ_le : ((q : ℝ) ^ (m r)) ^ ((n r : ℝ) - ((k r + 1 : ℕ) : ℝ) * (j : ℝ)) ≤
          (q : ℝ) ^ (-(ε * (j : ℝ) - 1) * (n r : ℝ)) := by
        rw [← Real.rpow_natCast (q : ℝ) (m r), ← Real.rpow_mul (le_of_lt hq_pos)]
        refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) ?_
        have hneg : -(ε * (j : ℝ) - 1) * (n r : ℝ) ≤ 0 := by nlinarith
        nlinarith
      have hM0_bound := hM₀ (n r) (le_trans (le_max_left M₀ 1) hrM)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos _))] at hM0_bound
      exact le_trans hQ_le (le_of_lt hM0_bound)
    obtain ⟨M, hM⟩ := hQ_small
    obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp hn) M |>.exists_forall_of_atTop
    obtain ⟨r, hrN, hεr⟩ := hfreq (max N₁ N₂)
    have hnrM : M ≤ n r := hN₂ r (le_trans (le_max_right N₁ N₂) hrN)
    have htv_lt := hN₁ r (le_trans (le_max_left N₁ N₂) hrN)
    have htv_nn : 0 ≤ tvDist (lawX (t := k r + 1) (C r)) (lawY (t := k r + 1) (C r)) := by
      unfold tvDist; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nn] at htv_lt
    have htv_ge := tvDist_ge_support_bound (hC r) j
    have hsmall := hM r hnrM hεr
    have ⟨hlam_lo, hlam_hi⟩ := hlam_bounds r
    have hexp_ge : Real.exp (-(4 * (q : ℝ) ^ (-(c : ℝ)))) ≤
        Real.exp (-lambdaParam F (n r) (m r) (k r + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow_ge : ((q : ℝ) ^ (-(c : ℝ))) ^ j / (Nat.factorial j : ℝ) ≤
        (lambdaParam F (n r) (m r) (k r + 1)) ^ j / (Nat.factorial j : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlam_lo j) (by positivity)
    have hdiff_ge : ((q : ℝ) ^ (-(c : ℝ))) ^ j / (Nat.factorial j : ℝ) / 2 ≤
        (lambdaParam F (n r) (m r) (k r + 1)) ^ j / (Nat.factorial j : ℝ) -
        ((q : ℝ) ^ (m r)) ^ ((n r : ℝ) - ((k r + 1 : ℕ) : ℝ) * (j : ℝ)) := by linarith
    have hprod_ge : c₀ / 2 ≤
        Real.exp (-lambdaParam F (n r) (m r) (k r + 1)) *
        ((lambdaParam F (n r) (m r) (k r + 1)) ^ j / (Nat.factorial j : ℝ) -
         ((q : ℝ) ^ (m r)) ^ ((n r : ℝ) - ((k r + 1 : ℕ) : ℝ) * (j : ℝ))) := by
      dsimp only [c₀]
      have h1 : Real.exp (-(4 * (q : ℝ) ^ (-(c : ℝ)))) *
          (((q : ℝ) ^ (-(c : ℝ))) ^ j / (Nat.factorial j : ℝ) / 2) ≤
          Real.exp (-lambdaParam F (n r) (m r) (k r + 1)) *
          ((lambdaParam F (n r) (m r) (k r + 1)) ^ j / (Nat.factorial j : ℝ) -
           ((q : ℝ) ^ (m r)) ^ ((n r : ℝ) - ((k r + 1 : ℕ) : ℝ) * (j : ℝ))) :=
        mul_le_mul hexp_ge hdiff_ge (by positivity) (by positivity)
      linarith
    linarith
  · -- Sufficiency (`←`): `t_r / n_r → 0 ⇒ R_r → ∞`, apply `theorem1_agreement_law`!
    intro htn
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp tendsto_etaR_zero) ε hε
    -- Choose `R_req ≥ max 12 (max R₀ (⌈32 * q^{-c}⌉₊ + 1))`.
    let R_req : ℕ := max 12 (max R₀ (Nat.ceil (32 * (q : ℝ) ^ (-(c : ℝ))) + 1))
    -- Need `n r / (2 * (k r + 1)) ≥ R_req`, which holds whenever `(k r + 1) / n r < 1 / (2 * (R_req + 1))`!
    have hδ_pos : (0 : ℝ) < 1 / (2 * ((R_req + 1 : ℕ) : ℝ)) := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htn) (1 / (2 * ((R_req + 1 : ℕ) : ℝ))) hδ_pos
    refine ⟨N₀, fun r hr => ?_⟩
    have hratio := hN₀ r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hratio
    have hn_pos : (0 : ℝ) < (n r : ℝ) := by
      have : 0 < n r := lt_of_le_of_lt (Nat.zero_le _) (hk r)
      exact_mod_cast this
    have hmul : ((k r + 1 : ℕ) : ℝ) * (2 * ((R_req + 1 : ℕ) : ℝ)) < (n r : ℝ) := by
      have h1 := (div_lt_iff₀ hn_pos).mp hratio
      have hpos2 : (0 : ℝ) < 2 * ((R_req + 1 : ℕ) : ℝ) := by positivity
      have h1' : ((k r + 1 : ℕ) : ℝ) < (n r : ℝ) / (2 * ((R_req + 1 : ℕ) : ℝ)) := by
        rw [← one_div_mul_eq_div]; exact h1
      have h2 := (lt_div_iff₀' hpos2).mp h1'
      linarith
    have hR_ge : R_req ≤ n r / (2 * (k r + 1)) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hnat : R_req * (2 * (k r + 1)) ≤ n r := by
        have hreal : ((R_req * (2 * (k r + 1)) : ℕ) : ℝ) ≤ (n r : ℝ) := by
          push_cast at hmul ⊢; nlinarith
        exact_mod_cast hreal
      exact hnat
    have hR12 : 12 ≤ n r / (2 * (k r + 1)) := le_trans (le_max_left _ _) hR_ge
    have hRR₀ : R₀ ≤ n r / (2 * (k r + 1)) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_ge
    have hlam_le : lambdaParam F (n r) (m r) (k r + 1) ≤ (n r / (2 * (k r + 1)) : ℕ) / 8 := by
      have hhi := (hlam_bounds r).2
      have hceil : 32 * (q : ℝ) ^ (-(c : ℝ)) ≤ (R_req : ℝ) := by
        have h1 : Nat.ceil (32 * (q : ℝ) ^ (-(c : ℝ))) ≤ R_req :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hRr : (R_req : ℝ) ≤ ((n r / (2 * (k r + 1)) : ℕ) : ℝ) := by exact_mod_cast hR_ge
      linarith
    have hthm1 := (theorem1_agreement_law (hC r) (hk1 r) (hk r) hR12 hlam_le).1
    have htv_nn : 0 ≤ tvDist (lawX (t := k r + 1) (C r)) (lawY (t := k r + 1) (C r)) := by
      unfold tvDist; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
    have heta_lt : etaR (n r / (2 * (k r + 1))) < ε := by
      have h := hR₀ (n r / (2 * (k r + 1))) hRR₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold etaR; positivity)] at h
      exact h
    have hexp_le1 : Real.exp (-lambdaParam F (n r) (m r) (k r + 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ lambdaParam F (n r) (m r) (k r + 1) := by unfold lambdaParam; positivity
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nn]
    calc tvDist (lawX (t := k r + 1) (C r)) (lawY (t := k r + 1) (C r))
        ≤ Real.exp (-lambdaParam F (n r) (m r) (k r + 1)) * etaR (n r / (2 * (k r + 1))) := hthm1
      _ ≤ 1 * etaR (n r / (2 * (k r + 1))) :=
          mul_le_mul_of_nonneg_right hexp_le1 (by unfold etaR; positivity)
      _ = etaR (n r / (2 * (k r + 1))) := one_mul _
      _ < ε := heta_lt

end Theorem2

section Corollary2

/-- **Corollary 2, Part 1** (`cor:window`): At `m = t(n - t)`, every MRD code with `t ≤ n / 64`
has covering radius `n - k`. -/
theorem corollary2_critical_covering {n m k : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk1 : 1 ≤ k) (hk : k < n)
    (hm : m = (k + 1) * (n - (k + 1)))
    (ht_le : 64 * (k + 1) ≤ n) :
    coveringRadius C (mrd_nonempty hC) = n - k := by
  have hR32 : 32 ≤ n / (2 * (k + 1)) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    omega
  have hR12 : 12 ≤ n / (2 * (k + 1)) := by omega
  have hlam : lambdaParam F n m (k + 1) ≤ (n / (2 * (k + 1)) : ℕ) / 8 := by
    have hlt := (lambdaParam_bounds (F := F) (n := n) (m := m) (t := k + 1) hk).2
    have hlt' : lambdaParam F n m (k + 1) < 4 := by
      have h0 : (((k + 1) * (n - (k + 1)) : ℕ) : ℤ) - (m : ℤ) = 0 := by rw [hm, sub_self]
      rw [h0, zpow_zero, mul_one] at hlt; exact hlt
    have h32r : (32 : ℝ) ≤ ((n / (2 * (k + 1)) : ℕ) : ℝ) := by exact_mod_cast hR32
    linarith
  exact (theorem1_agreement_law hC hk1 hk hR12 hlam).2.2.1

/-- **Corollary 2, Part 2** (`cor:window`, eq. `eq:window`): For fixed `q = |F|` and `t = o(n)`,
uniformly over all MRD codes and heights `m ≥ t(n - t) - log_q(n / t) + 7`,
`e^λ p_C → 1` (i.e., `p_C = e^{-λ}(1 + o(1))`). -/
theorem corollary2_log_window :
    ∀ ε > 0, ∃ δ > 0,
      ∀ {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C),
        1 ≤ k → k < n →
        ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ δ →
        (m : ℝ) ≥ (((k + 1) * (n - (k + 1)) : ℕ) : ℝ) -
          Real.log ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log (Fintype.card F : ℝ) + 7 →
        |Real.exp (lambdaParam F n m (k + 1)) * deepHoleFrac k C (mrd_nonempty hC) - 1| ≤ ε := by
  intro ε hε
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp tendsto_etaR_zero) ε hε
  let R_req : ℕ := max 12 R₀
  refine ⟨1 / (4 * (R_req : ℝ)), by positivity, ?_⟩
  intro n m k C hC hk1 hk hratio hm
  set t := k + 1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.succ_pos k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hk)
  have hnt_ge : 4 * (R_req : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
    have h1 := (div_le_iff₀ hn_pos).mp hratio
    rw [le_div_iff₀ ht_pos]
    have hpos4 : (0 : ℝ) < 4 * (R_req : ℝ) := by positivity
    have h2 := (le_div_iff₀' hpos4).mp (by
      calc (t : ℝ) ≤ 1 / (4 * (R_req : ℝ)) * (n : ℝ) := h1
        _ = (n : ℝ) / (4 * (R_req : ℝ)) := by ring)
    linarith
  have hR_ge : R_req ≤ n / (2 * t) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hreal : ((R_req * (2 * t) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 := (le_div_iff₀ ht_pos).mp hnt_ge
      nlinarith
    exact_mod_cast hreal
  have hR12 : 12 ≤ n / (2 * t) := le_trans (le_max_left _ _) hR_ge
  have hRR₀ : R₀ ≤ n / (2 * t) := le_trans (le_max_right _ _) hR_ge
  -- Check `lambdaParam ≤ R / 8`:
  have hlam : lambdaParam F n m t ≤ ((n / (2 * t) : ℕ) : ℝ) / 8 := by
    have hlt := (lambdaParam_bounds (F := F) (n := n) (m := m) (t := t) hk).2
    have hexp : (((t * (n - t) : ℕ) : ℝ) - (m : ℝ)) ≤
        Real.log ((n : ℝ) / (t : ℝ)) / Real.log (q : ℝ) - 7 := by linarith
    have hrpow : (q : ℝ) ^ ((((t * (n - t) : ℕ) : ℝ) - (m : ℝ))) ≤
        ((n : ℝ) / (t : ℝ)) * (q : ℝ) ^ (-(7 : ℝ)) := by
      calc (q : ℝ) ^ ((((t * (n - t) : ℕ) : ℝ) - (m : ℝ)))
          ≤ (q : ℝ) ^ (Real.log ((n : ℝ) / (t : ℝ)) / Real.log (q : ℝ) - 7) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hexp
        _ = (q : ℝ) ^ (Real.log ((n : ℝ) / (t : ℝ)) / Real.log (q : ℝ)) * (q : ℝ) ^ (-(7 : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hq_pos]
        _ = ((n : ℝ) / (t : ℝ)) * (q : ℝ) ^ (-(7 : ℝ)) := by
            congr 1
            rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ (ne_of_gt hlogq_pos),
              Real.exp_log (div_pos hn_pos ht_pos)]
    have hq7 : (q : ℝ) ^ (-(7 : ℝ)) ≤ 1 / 128 := by
      rw [Real.rpow_neg (le_of_lt hq_pos)]
      have h27 : (128 : ℝ) ≤ (q : ℝ) ^ (7 : ℝ) := by
        calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
          _ ≤ (q : ℝ) ^ (7 : ℝ) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq2) (by norm_num)
      rw [one_div]
      exact inv_anti₀ (by norm_num) h27
    have hlam_nt : lambdaParam F n m t ≤ ((n : ℝ) / (t : ℝ)) / 32 := by
      have hlt' : lambdaParam F n m t < 4 * (q : ℝ) ^ ((((t * (n - t) : ℕ) : ℝ) - (m : ℝ))) := by
        have hz : (Fintype.card F : ℝ) ^ ((((t * (n - t) : ℕ) : ℤ) - (m : ℤ))) =
            (q : ℝ) ^ ((((t * (n - t) : ℕ) : ℝ) - (m : ℝ))) := by
          rw [← Real.rpow_intCast]; push_cast; rfl
        rwa [← hz]
      have h1 : 4 * (((n : ℝ) / (t : ℝ)) * (q : ℝ) ^ (-(7 : ℝ))) ≤ ((n : ℝ) / (t : ℝ)) / 32 := by
        have hpos : 0 ≤ (n : ℝ) / (t : ℝ) := by positivity
        nlinarith
      linarith [mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 4)]
    -- Since `n / (2t) ≥ 12`, `((n / (2t) : ℕ) : ℝ) ≥ (n / (2t)) - 1 ≥ (n / (4t))`, so `R / 8 ≥ (n / t) / 32`!
    have hdiv_ge : (n : ℝ) / (t : ℝ) / 4 ≤ ((n / (2 * t) : ℕ) : ℝ) := by
      have hmod : n < (n / (2 * t) + 1) * (2 * t) := by
        have := Nat.lt_div_mul_add (a := n) (b := 2 * t) (by positivity)
        linarith
      have hmod_r : (n : ℝ) < (((n / (2 * t) : ℕ) : ℝ) + 1) * (2 * (t : ℝ)) := by exact_mod_cast hmod
      have hR12_r : (12 : ℝ) ≤ ((n / (2 * t) : ℕ) : ℝ) := by exact_mod_cast hR12
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), div_le_iff₀ ht_pos]
      nlinarith
    linarith
  have hthm1 := (theorem1_agreement_law hC hk1 hk hR12 hlam).2.2.2
  have heta_lt : etaR (n / (2 * t)) < ε := by
    have h := hR₀ (n / (2 * t)) hRR₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold etaR; positivity)] at h
    exact h
  exact le_trans hthm1 (le_of_lt heta_lt)

/-- Auxiliary: the finite Euler product `P(t) = ∏_{i ∈ range t} (1 - q^{-(i+1)})` converges to
`∏' i : ℕ, (1 - q^{-(i+1)})`, which is strictly positive (`≥ 1/4`). -/
lemma tendsto_euler_prod (q : ℕ) (hq2 : 2 ≤ q) :
    Tendsto (fun t : ℕ => ∏ i ∈ Finset.range t, (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ)))) atTop
      (nhds (∏' i : ℕ, (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ))))) ∧
    (1 / 4 : ℝ) ≤ ∏' i : ℕ, (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  let f : ℕ → ℝ := fun i => 1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ))
  have hf_le1 : ∀ i, f i ≤ 1 := fun i => by
    dsimp only [f]; linarith [Real.rpow_pos_of_pos hq_pos (-((i + 1 : ℕ) : ℝ))]
  have hf_pos : ∀ i, 0 < f i := fun i => by
    dsimp only [f]
    have hlt : (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) < 1 := by
      rw [Real.rpow_neg (le_of_lt hq_pos)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by positivity))
    linarith
  -- Partial products `P t` are antitone and bounded below by `1 / 4`!
  let P : ℕ → ℝ := fun t => ∏ i ∈ Finset.range t, f i
  have hP_anti : Antitone P := by
    refine antitone_nat_of_succ_le fun t => ?_
    dsimp only [P]
    rw [Finset.prod_range_succ]
    have hP_nn : 0 ≤ ∏ i ∈ Finset.range t, f i := Finset.prod_nonneg fun i _ => le_of_lt (hf_pos i)
    nlinarith [hf_le1 t]
  have hP_ge : ∀ t, (1 / 4 : ℝ) ≤ P t := fun t => by
    have h := euler_prod_gt_quarter (q := q) hq2 t
    have hEq : P t = ∏ i ∈ Finset.Icc 1 t, (1 - (q : ℝ) ^ (-(i : ℤ))) := by
      dsimp only [P, f]
      refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ heq; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        congr 1
        rw [← Real.rpow_intCast]; push_cast; rfl
    rw [hEq]; exact le_of_lt h
  -- Hence `P` converges to `L = ⨅ t, P t ≥ 1/4`!
  have hbdd : BddBelow (Set.range P) := ⟨1 / 4, by rintro _ ⟨t, rfl⟩; exact hP_ge t⟩
  have htend_L : Tendsto P atTop (nhds (⨅ t, P t)) := tendsto_atTop_ciInf hP_anti hbdd
  have hL_ge : (1 / 4 : ℝ) ≤ ⨅ t, P t := le_ciInf hP_ge
  -- Show `HasProd f (⨅ t, P t)`!
  -- For any finite `s : Finset ℕ`, `∏ i ∈ s, f i` lies between `P (s.sup id + 1)` and `P m` where `range m ⊆ s`!
  have hHasProd : HasProd f (⨅ t, P t) := by
    rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_L) ε hε
    refine ⟨Finset.range N, fun s hs => ?_⟩
    -- Since `Finset.range N ⊆ s`, and `0 < f i ≤ 1`, `P (s.sup id + 1) ≤ ∏ i ∈ s, f i ≤ P N`!
    let M : ℕ := s.sup id + 1
    have hs_sub : s ⊆ Finset.range M := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hprod_le1 : ∀ t : Finset ℕ, ∏ i ∈ t, f i ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih =>
        rw [Finset.prod_insert hx]
        have ht_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i _ => le_of_lt (hf_pos i)
        nlinarith [hf_pos x, hf_le1 x]
    have hprod_le_PN : ∏ i ∈ s, f i ≤ P N := by
      have h1 : ∏ i ∈ s, f i = (∏ i ∈ Finset.range N, f i) * ∏ i ∈ s \ Finset.range N, f i := by
        rw [mul_comm, Finset.prod_sdiff hs]
      rw [h1]
      have hrest_le1 : ∏ i ∈ s \ Finset.range N, f i ≤ 1 := hprod_le1 _
      have hPN_nn : 0 ≤ P N := Finset.prod_nonneg fun i _ => le_of_lt (hf_pos i)
      nlinarith
    have hPM_le_prod : P M ≤ ∏ i ∈ s, f i := by
      have h1 : P M = (∏ i ∈ s, f i) * ∏ i ∈ Finset.range M \ s, f i := by
        dsimp only [P]; rw [mul_comm, Finset.prod_sdiff hs_sub]
      rw [h1]
      have hrest_le1 : ∏ i ∈ Finset.range M \ s, f i ≤ 1 := hprod_le1 _
      have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i _ => le_of_lt (hf_pos i)
      nlinarith
    have hL_le_PM : ⨅ t, P t ≤ P M := ciInf_le hbdd M
    have hPN_lt : P N - ⨅ t, P t < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ciInf_le hbdd N))] at h
      exact h
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  rw [hHasProd.tprod_eq]
  exact ⟨htend_L, hL_ge⟩

/-- **Corollary 2, Part 3** (`cor:window`): Fix `q = |F|` and an integer `c`. Along any sequence
of admissible MRD codes with `m_r = t_r(n_r - t_r) + c`, `t_r → ∞`, and `t_r / n_r → 0`,
the deep-hole fraction satisfies `p_{C_r} → exp(-q^{-c} / ∏'_{i : ℕ} (1 - q^{-(i + 1)}))`. -/
theorem corollary2_limiting_density (c : ℤ)
    (n m k : ℕ → ℕ)
    (C : ∀ r : ℕ, Finset (LinMap F (n r) (m r)))
    (hC : ∀ r, IsMRDCode (k r) (C r))
    (hk1 : ∀ r, 1 ≤ k r)
    (hk : ∀ r, k r < n r)
    (hm : ∀ r, (m r : ℤ) = ((k r + 1 : ℕ) : ℤ) * ((n r - (k r + 1) : ℕ) : ℤ) + c)
    (ht_inf : Tendsto (fun r => k r + 1) atTop atTop)
    (htn : Tendsto (fun r => ((k r + 1 : ℕ) : ℝ) / (n r : ℝ)) atTop (nhds 0)) :
    let q : ℕ := Fintype.card F
    Tendsto (fun r => deepHoleFrac (k r) (C r) (mrd_nonempty (hC r))) atTop
      (nhds (Real.exp (-((q : ℝ) ^ (-(c : ℝ)) /
        ∏' i : ℕ, (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ))))))) := by
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  obtain ⟨hEuler_tend, hEuler_ge⟩ := tendsto_euler_prod q hq2
  set L : ℝ := ∏' i : ℕ, (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ)))
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hEuler_ge
  -- Step 1: Show `lambdaParam F (n r) (m r) (k r + 1) → q^{-c} / L`!
  have hlam_tend : Tendsto (fun r => lambdaParam F (n r) (m r) (k r + 1)) atTop
      (nhds ((q : ℝ) ^ (-(c : ℝ)) / L)) := by
    -- Express `lambdaParam` via `card_grassmannian_eq_prod`:
    have hlam_eq : ∀ r, lambdaParam F (n r) (m r) (k r + 1) =
        (q : ℝ) ^ (-(c : ℝ)) *
          ((∏ i ∈ Finset.range (k r + 1), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)))) /
           (∏ i ∈ Finset.range (k r + 1), (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ))))) := by
      intro r
      unfold lambdaParam
      rw [card_grassmannian_eq_prod (hk r)]
      have hexp : (((k r + 1) * (n r - (k r + 1)) : ℕ) : ℝ) - (m r : ℝ) = -(c : ℝ) := by
        have h1 : ((m r : ℤ) : ℝ) = (((k r + 1 : ℕ) : ℤ) * ((n r - (k r + 1) : ℕ) : ℤ) + c : ℤ) := by
          exact_mod_cast hm r
        push_cast at h1 ⊢; linarith
      have hQ_rpow : ((q : ℝ) ^ (m r)) = (q : ℝ) ^ (m r : ℝ) := (Real.rpow_natCast _ _).symm
      have hQ_rpow1 : ((Fintype.card F : ℝ) ^ ((k r + 1) * (n r - (k r + 1)))) =
          (q : ℝ) ^ (((k r + 1) * (n r - (k r + 1)) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hQ_rpow, hQ_rpow1, mul_div_right_comm, ← Real.rpow_sub hq_pos, hexp]
      congr 1
      rw [Finset.prod_div_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; rw [← Real.rpow_intCast]; push_cast; rfl
      · refine Finset.prod_bij (fun i _ => (k r + 1) - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨(k r + 1) - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          rw [Finset.mem_range] at hi
          congr 1
          rw [← Real.rpow_intCast]
          congr 1
          push_cast
          rw [Nat.cast_sub (by omega : i ≤ k r)]
          ring
    simp_rw [hlam_eq]
    -- Numerator product tends to `1`:
    have hnum_tend : Tendsto (fun r => ∏ i ∈ Finset.range (k r + 1), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))))
        atTop (nhds 1) := by
      -- `1 - q^{t - n} / (q - 1) ≤ ∏_{i < t} (1 - q^{i - n}) ≤ 1`!
      have hnt_inf : Tendsto (fun r => (n r : ℝ) - ((k r + 1 : ℕ) : ℝ)) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htn) (1 / 2) (by norm_num)
        obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp ht_inf) (Nat.ceil (max B 0) + 1) |>.exists_forall_of_atTop
        filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with r hr
        have h1 := hN₁ r (le_trans (le_max_left _ _) hr)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        have hn_pos : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (hk r))
        have h2 : ((k r + 1 : ℕ) : ℝ) < (1 / 2) * (n r : ℝ) := (div_lt_iff₀ hn_pos).mp h1
        have h3 : Nat.ceil (max B 0) + 1 ≤ k r + 1 := hN₂ r (le_trans (le_max_right _ _) hr)
        have h4 : B ≤ ((k r + 1 : ℕ) : ℝ) :=
          le_trans (le_max_left B 0) (le_trans (Nat.le_ceil _) (by exact_mod_cast (Nat.le_of_succ_le h3)))
        linarith
      have hlow : ∀ r, 1 - (q : ℝ) ^ (((k r + 1 : ℕ) : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1) ≤
          ∏ i ∈ Finset.range (k r + 1), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) := by
        intro r
        -- By Bernoulli/induction: `∏_{i ∈ s} (1 - a_i) ≥ 1 - ∑_{i ∈ s} a_i` for `a_i ∈ [0, 1]`.
        have hbern : ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) →
            1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
          intro s a ha
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.prod_insert hx]
            have hax := ha x (Finset.mem_insert_self x s)
            have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
            have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
            nlinarith
        have h1 := hbern (Finset.range (k r + 1)) (fun i => (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) (fun i hi => by
          have hin : i < n r := lt_of_lt_of_le (Finset.mem_range.mp hi) (hk r)
          refine ⟨le_of_lt (Real.rpow_pos_of_pos hq_pos _), ?_⟩
          have hle : (i : ℝ) - (n r : ℝ) ≤ 0 := by
            have : (i : ℝ) ≤ (n r : ℝ) := by exact_mod_cast le_of_lt hin
            linarith
          exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hle) (by simp))
        refine le_trans ?_ h1
        -- Bound geometric sum `∑_{i < t} q^{i - n} ≤ q^{t - n} / (q - 1)`:
        have hgeom : ∑ i ∈ Finset.range (k r + 1), (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) ≤
            (q : ℝ) ^ (((k r + 1 : ℕ) : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1) := by
          have hrew : ∀ i ∈ Finset.range (k r + 1),
              (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) = (q : ℝ) ^ (-(n r : ℝ)) * (q : ℝ) ^ i := fun i _ => by
            rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_natCast, mul_comm]
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
          have hgs := geom_sum_mul (q : ℝ) (k r + 1)
          have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
          have hsum_eq : ∑ i ∈ Finset.range (k r + 1), (q : ℝ) ^ i = ((q : ℝ) ^ (k r + 1) - 1) / ((q : ℝ) - 1) := by
            rw [eq_div_iff (ne_of_gt hq1_pos)]; exact hgs
          rw [hsum_eq]
          have hle1 : ((q : ℝ) ^ (k r + 1) - 1) / ((q : ℝ) - 1) ≤ (q : ℝ) ^ (k r + 1) / ((q : ℝ) - 1) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hq1_pos)
          calc (q : ℝ) ^ (-(n r : ℝ)) * (((q : ℝ) ^ (k r + 1) - 1) / ((q : ℝ) - 1))
              ≤ (q : ℝ) ^ (-(n r : ℝ)) * ((q : ℝ) ^ (k r + 1) / ((q : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hle1 (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
            _ = (q : ℝ) ^ (((k r + 1 : ℕ) : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1) := by
                rw [mul_div_assoc', ← Real.rpow_natCast, ← Real.rpow_add hq_pos]
                congr 2; ring
        linarith
      have hhi : ∀ r, ∏ i ∈ Finset.range (k r + 1), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) ≤ 1 := by
        intro r
        have h01 : ∀ i ∈ Finset.range (k r + 1),
            0 ≤ 1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) ∧ 1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) ≤ 1 := by
          intro i hi
          have hin : i < n r := lt_of_lt_of_le (Finset.mem_range.mp hi) (hk r)
          have hle : (i : ℝ) - (n r : ℝ) ≤ 0 := by
            have : (i : ℝ) ≤ (n r : ℝ) := by exact_mod_cast le_of_lt hin
            linarith
          have hle1 : (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) ≤ 1 :=
            le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hle) (by simp)
          exact ⟨by linarith, by linarith [Real.rpow_pos_of_pos hq_pos ((i : ℝ) - (n r : ℝ))]⟩
        generalize Finset.range (k r + 1) = s at h01 ⊢
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx]
          have hx01 := h01 x (Finset.mem_insert_self x s)
          have hs := ih (fun i hi => h01 i (Finset.mem_insert_of_mem hi))
          have hs_nn : 0 ≤ ∏ i ∈ s, (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) :=
            Finset.prod_nonneg fun i hi => (h01 i (Finset.mem_insert_of_mem hi)).1
          nlinarith
      have hlow_tend : Tendsto (fun r => 1 - (q : ℝ) ^ (((k r + 1 : ℕ) : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1))
          atTop (nhds 1) := by
        have hq_zero : Tendsto (fun r => (q : ℝ) ^ (((k r + 1 : ℕ) : ℝ) - (n r : ℝ))) atTop (nhds 0) := by
          have h1 : Tendsto (fun x : ℝ => (q : ℝ) ^ (-x)) atTop (nhds 0) := by
            have h3 : Tendsto (fun x : ℝ => Real.exp (-(Real.log (q : ℝ) * x))) atTop (nhds 0) :=
              Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
                (Filter.Tendsto.const_mul_atTop (Real.log_pos hq_gt1) tendsto_id))
            convert h3 using 1; funext x
            rw [Real.rpow_def_of_pos hq_pos]; ring_nf
          convert h1.comp hnt_inf using 1; funext r; simp [Function.comp_apply, neg_sub]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hq_zero.div_const ((q : ℝ) - 1))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds hlow hhi
    -- Denominator product tends to `L > 0` by `hEuler_tend.comp ht_inf`!
    have hden_tend : Tendsto (fun r => ∏ i ∈ Finset.range (k r + 1), (1 - (q : ℝ) ^ (-((i + 1 : ℕ) : ℝ))))
        atTop (nhds L) := hEuler_tend.comp ht_inf
    have hdiv_tend := hnum_tend.div hden_tend (ne_of_gt hL_pos)
    simpa [div_eq_mul_inv] using hdiv_tend.const_mul ((q : ℝ) ^ (-(c : ℝ)))
  -- Step 2: By `corollary2_log_window` (or directly `theorem1_agreement_law`), `e^{λ_r} p_{C_r} → 1`!
  have hep_tend : Tendsto (fun r =>
      Real.exp (lambdaParam F (n r) (m r) (k r + 1)) * deepHoleFrac (k r) (C r) (mrd_nonempty (hC r)))
      atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp tendsto_etaR_zero) ε hε
    let R_req : ℕ := max 12 (max R₀ (Nat.ceil (32 * (q : ℝ) ^ (-(c : ℝ))) + 1))
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htn) (1 / (2 * ((R_req + 1 : ℕ) : ℝ))) (by positivity)
    refine ⟨N₀, fun r hr => ?_⟩
    have hratio := hN₀ r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hratio
    have hn_pos : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (hk r))
    have hR_ge : R_req ≤ n r / (2 * (k r + 1)) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have h1 := (div_lt_iff₀ hn_pos).mp hratio
      have hreal : ((R_req * (2 * (k r + 1)) : ℕ) : ℝ) ≤ (n r : ℝ) := by
        push_cast
        have hpos2 : (0 : ℝ) < 2 * ((R_req + 1 : ℕ) : ℝ) := by positivity
        have h1' : ((k r + 1 : ℕ) : ℝ) < (n r : ℝ) / (2 * ((R_req + 1 : ℕ) : ℝ)) := by
          rw [← one_div_mul_eq_div]; exact h1
        have h2 := (lt_div_iff₀' hpos2).mp h1'
        push_cast at h2
        nlinarith
      exact_mod_cast hreal
    have hR12 : 12 ≤ n r / (2 * (k r + 1)) := le_trans (le_max_left _ _) hR_ge
    have hRR₀ : R₀ ≤ n r / (2 * (k r + 1)) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_ge
    have hlam_le : lambdaParam F (n r) (m r) (k r + 1) ≤ (n r / (2 * (k r + 1)) : ℕ) / 8 := by
      have hlt := (lambdaParam_bounds (F := F) (n := n r) (m := m r) (t := k r + 1) (hk r)).2
      have hexp : (((k r + 1) * (n r - (k r + 1)) : ℕ) : ℤ) - (m r : ℤ) = -c := by
        have h1 := hm r; push_cast at h1 ⊢; linarith
      rw [hexp] at hlt
      have hz : (Fintype.card F : ℝ) ^ (-c) = (q : ℝ) ^ (-(c : ℝ)) := by
        rw [← Real.rpow_intCast]; push_cast; rfl
      rw [hz] at hlt
      have hceil : 32 * (q : ℝ) ^ (-(c : ℝ)) ≤ (R_req : ℝ) := by
        have h1 : Nat.ceil (32 * (q : ℝ) ^ (-(c : ℝ))) ≤ R_req :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hRr : (R_req : ℝ) ≤ ((n r / (2 * (k r + 1)) : ℕ) : ℝ) := by exact_mod_cast hR_ge
      linarith
    have hthm1 := (theorem1_agreement_law (hC r) (hk1 r) (hk r) hR12 hlam_le).2.2.2
    have heta_lt : etaR (n r / (2 * (k r + 1))) < ε := by
      have h := hR₀ (n r / (2 * (k r + 1))) hRR₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold etaR; positivity)] at h
      exact h
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hthm1 heta_lt
  -- Step 3: Multiply `e^{-λ_r} → exp(-q^{-c}/L)` by `e^{λ_r} p_{C_r} → 1`!
  have hexp_tend : Tendsto (fun r => Real.exp (-lambdaParam F (n r) (m r) (k r + 1))) atTop
      (nhds (Real.exp (-((q : ℝ) ^ (-(c : ℝ)) / L)))) :=
    (Real.continuous_exp.tendsto _).comp hlam_tend.neg
  have hprod := hexp_tend.mul hep_tend
  rw [mul_one] at hprod
  convert hprod using 1
  funext r
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Corollary2

end InfoTheory.PaperProofs.MrdAgreementProcess
