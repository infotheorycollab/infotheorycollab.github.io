import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Basics

/-!
# Theorem 3: Exact Finite-Block Minima of `A₂(Y)` and `A₃(Y)`

Formalizes Theorem 3 (`thm:run-extrema`) of the paper:
1. Exact finite-block lower bound for `𝔼[A₂(Y(p)) | X^n = x]` via a finite positive-weight
   interval-square decomposition, with equality iff `x` is alternating (`n ≥ 2`), and
   asymptotic limit `p(1-p)/(2-p)`.
2. Exact finite-block positive-weight interval-square identity for `𝔼[A₃(Y(p)) | X^n = x]`
   via 2D discrete second-difference inversion (Appendix B), exact finite-block minimum
   attained by alternating words for all `n ≥ 3` and uniquely for all `n ≥ 7`, and
   asymptotic limit `p(1-p)²/(2-p)²`.
-/

open scoped BigOperators
open Finset Filter Topology

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

/-! ### Run-substring counts `A₂` and `A₃` -/

/-- Number of contiguous equal pairs `y_t = y_{t+1}` in a binary string `y`. -/
def A2 : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a = b then 1 else 0) + A2 (b :: rest)

/-- Number of contiguous equal triples `y_t = y_{t+1} = y_{t+2}` in a binary string `y`. -/
def A3 : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | [_, _] => 0
  | a :: b :: c :: rest => (if a = b ∧ b = c then 1 else 0) + A3 (b :: c :: rest)

/-- Expected value of `A₂(Y(p))` given deterministic input `x ∈ {0,1}^n`. -/
noncomputable def expectedA2 (p : ℝ) {n : ℕ} (x : Word n) : ℝ :=
  ∑ D : Fin n → Bool, maskWeight p D * (A2 (applyMask x D) : ℝ)

/-- Expected value of `A₃(Y(p))` given deterministic input `x ∈ {0,1}^n`. -/
noncomputable def expectedA3 (p : ℝ) {n : ℕ} (x : Word n) : ℝ :=
  ∑ D : Fin n → Bool, maskWeight p D * (A3 (applyMask x D) : ℝ)

/-- Expected value of `(|Y(p)| - 2)_+` under survival probability `p`. -/
noncomputable def expectedLenSubTwo (p : ℝ) (n : ℕ) : ℝ :=
  ∑ D : Fin n → Bool, maskWeight p D *
    (((Finset.univ.filter (fun i : Fin n => D i = true)).card - 2 : ℕ) : ℝ)

/-- Sign representation `s_i = 2 x_i - 1 ∈ {-1, +1}`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

lemma eq_indicator_pair (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) = (1 + signVal a * signVal b) / 2 := by
  cases a <;> cases b <;> norm_num [signVal]

lemma eq_indicator_triple (a b c : Bool) :
    (if a = b ∧ b = c then (1 : ℝ) else 0) =
      (1 + signVal a * signVal b + signVal b * signVal c + signVal a * signVal c) / 4 := by
  cases a <;> cases b <;> cases c <;> norm_num [signVal]

/-- A binary word is alternating if adjacent entries differ. -/
def isAlternating {n : ℕ} (x : Word n) : Prop :=
  ∀ i j : Fin n, i.1 + 1 = j.1 → x i ≠ x j

/-- The two canonical alternating words of length `n`. -/
def altWord (b0 : Bool) (n : ℕ) : Word n :=
  fun i => if i.1 % 2 = 0 then b0 else !b0

lemma altWord_isAlternating (b0 : Bool) (n : ℕ) : isAlternating (altWord b0 n) := by
  intro i j hij
  unfold altWord
  by_cases hi : i.1 % 2 = 0
  · have hj : j.1 % 2 ≠ 0 := by omega
    simp [hi, hj]
  · have hj : j.1 % 2 = 0 := by omega
    simp [hi, hj]

lemma isAlternating_iff_exists_altWord {n : ℕ} (x : Word n) :
    isAlternating x ↔ ∃ b0 : Bool, x = altWord b0 n := by
  constructor
  · intro halt
    cases n with
    | zero => exact ⟨false, by funext i; exact Fin.elim0 i⟩
    | succ m =>
      refine ⟨x 0, ?_⟩
      funext i
      induction hi : i.1 generalizing i with
      | zero =>
        have : i = 0 := Fin.ext hi
        subst this; simp [altWord]
      | succ k ih =>
        have hk : k < m + 1 := by omega
        let i' : Fin (m + 1) := ⟨k, hk⟩
        have hne : x i' ≠ x i := halt i' i (by simp [i', hi])
        have hprev : x i' = altWord (x 0) (m + 1) i' := ih i' rfl
        unfold altWord at hprev ⊢
        simp only [i'] at hprev
        rw [hi]
        by_cases hke : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hke, ↓reduceIte] at hprev
          simp only [hk1, ↓reduceIte]
          rw [hprev] at hne
          cases hxi : x i <;> cases hx0 : x 0 <;> simp_all
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hke, ↓reduceIte] at hprev
          simp only [hk1, ↓reduceIte]
          rw [hprev] at hne
          cases hxi : x i <;> cases hx0 : x 0 <;> simp_all
  · rintro ⟨b0, rfl⟩
    exact altWord_isAlternating b0 n

lemma signVal_altWord (b0 : Bool) {n : ℕ} (i : Fin n) :
    signVal (altWord b0 n i) = (-1 : ℝ) ^ i.1 * signVal b0 := by
  unfold altWord
  by_cases h : i.1 % 2 = 0
  · simp only [h, ↓reduceIte]
    have hev : Even i.1 := Nat.even_iff.mpr h
    rw [hev.neg_one_pow, one_mul]
  · simp only [h, ↓reduceIte]
    have hodd : Odd i.1 := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow]
    cases b0 <;> norm_num [signVal]

lemma signVal_mul_altWord (b0 : Bool) {n : ℕ} (i j : Fin n) (hij : i.1 ≤ j.1) :
    signVal (altWord b0 n i) * signVal (altWord b0 n j) = (-1 : ℝ) ^ (j.1 - i.1) := by
  rw [signVal_altWord, signVal_altWord]
  have h1 : (-1 : ℝ) ^ i.1 * signVal b0 * ((-1 : ℝ) ^ j.1 * signVal b0) =
      (-1 : ℝ) ^ (i.1 + j.1) * (signVal b0 * signVal b0) := by ring
  rw [h1, signVal_mul_self, mul_one]
  have h2 : i.1 + j.1 = (j.1 - i.1) + 2 * i.1 := by omega
  rw [h2, pow_add, pow_mul]
  norm_num

/-! ### Consecutive-survivor indicator decompositions -/

/-- `i < j` are consecutive surviving positions under mask `D`. -/
def consecPairInd {n : ℕ} (D : Fin n → Bool) (i j : Fin n) : Prop :=
  i.1 < j.1 ∧ D i = true ∧ D j = true ∧ ∀ t : Fin n, i.1 < t.1 → t.1 < j.1 → D t = false

/-- `i < j < k` are three consecutive surviving positions under mask `D`. -/
def consecTripleInd {n : ℕ} (D : Fin n → Bool) (i j k : Fin n) : Prop :=
  i.1 < j.1 ∧ j.1 < k.1 ∧ D i = true ∧ D j = true ∧ D k = true ∧
    (∀ t : Fin n, i.1 < t.1 → t.1 < j.1 → D t = false) ∧
    (∀ t : Fin n, j.1 < t.1 → t.1 < k.1 → D t = false)

instance {n : ℕ} (D : Fin n → Bool) (i j : Fin n) : Decidable (consecPairInd D i j) := by
  unfold consecPairInd; infer_instance

instance {n : ℕ} (D : Fin n → Bool) (i j k : Fin n) : Decidable (consecTripleInd D i j k) := by
  unfold consecTripleInd; infer_instance

/-- Sorted list of retained indices for mask `D`. -/
def retainedIdx {n : ℕ} (D : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun i => D i)

lemma mem_retainedIdx {n : ℕ} (D : Fin n → Bool) (i : Fin n) :
    i ∈ retainedIdx D ↔ D i = true := by
  simp [retainedIdx, List.mem_filter, List.mem_finRange]

lemma retainedIdx_pairwise_lt {n : ℕ} (D : Fin n → Bool) :
    (retainedIdx D).Pairwise (fun a b => a.1 < b.1) := by
  unfold retainedIdx
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private lemma A2_list_eq {n : ℕ} (x : Word n) :
    ∀ (l : List (Fin n)), l.Pairwise (fun a b => a.1 < b.1) →
      (A2 (l.map x) : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n,
          if (i ∈ l ∧ j ∈ l ∧ i.1 < j.1 ∧ ∀ t ∈ l, ¬(i.1 < t.1 ∧ t.1 < j.1)) ∧ x i = x j
          then (1 : ℝ) else 0
  | [], _ => by simp [A2]
  | [a], _ => by
    simp only [List.map_cons, List.map_nil, A2, Nat.cast_zero, List.mem_singleton]
    symm
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [ite_eq_right_iff]
    rintro ⟨⟨rfl, rfl, hlt, _⟩, _⟩
    exact absurd hlt (lt_irrefl _)
  | a :: b :: rest, hpw => by
    have hpw_tail : (b :: rest).Pairwise (fun u v => u.1 < v.1) := (List.pairwise_cons.mp hpw).2
    have ha_lt : ∀ t ∈ b :: rest, a.1 < t.1 := (List.pairwise_cons.mp hpw).1
    have hab : a.1 < b.1 := ha_lt b (List.mem_cons_self ..)
    have hb_lt : ∀ t ∈ rest, b.1 < t.1 := (List.pairwise_cons.mp hpw_tail).1
    simp only [List.map_cons, A2, Nat.cast_add]
    rw [← List.map_cons, A2_list_eq x (b :: rest) hpw_tail]
    -- Split the outer sum at `i = a`
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    -- At `i = a`, only `j = b` satisfies the predicate
    have hia :
        (∑ j : Fin n,
          if (a ∈ a :: b :: rest ∧ j ∈ a :: b :: rest ∧ a.1 < j.1 ∧
              ∀ t ∈ a :: b :: rest, ¬(a.1 < t.1 ∧ t.1 < j.1)) ∧ x a = x j
          then (1 : ℝ) else 0) = (if x a = x b then (1 : ℝ) else 0) := by
      rw [Finset.sum_eq_single b]
      · have hpred : a ∈ a :: b :: rest ∧ b ∈ a :: b :: rest ∧ a.1 < b.1 ∧
            ∀ t ∈ a :: b :: rest, ¬(a.1 < t.1 ∧ t.1 < b.1) := by
          refine ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), hab, ?_⟩
          intro t ht ⟨hat, htb⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact lt_irrefl _ hat
          · rcases List.mem_cons.mp ht' with rfl | ht''
            · exact lt_irrefl _ htb
            · have := hb_lt t ht''
              omega
        by_cases hxeq : x a = x b
        · rw [if_pos ⟨hpred, hxeq⟩, if_pos hxeq]
        · rw [if_neg (fun h => hxeq h.2), if_neg hxeq]
      · intro j _ hjb
        rw [ite_eq_right_iff]
        rintro ⟨⟨_, hj, haj, hno⟩, _⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact absurd haj (lt_irrefl _)
        · rcases List.mem_cons.mp hj' with rfl | hj''
          · exact absurd rfl hjb
          · exact False.elim (hno b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ⟨hab, hb_lt j hj''⟩)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hia]
    have hfirst : ((if x a = x b then 1 else 0 : ℕ) : ℝ) = if x a = x b then 1 else 0 := by
      split_ifs <;> simp
    rw [hfirst]
    congr 1
    -- For `i ≠ a`, membership in `a :: b :: rest` is equivalent to membership in `b :: rest`
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hzero :
        (∑ j : Fin n,
          if (a ∈ b :: rest ∧ j ∈ b :: rest ∧ a.1 < j.1 ∧
              ∀ t ∈ b :: rest, ¬(a.1 < t.1 ∧ t.1 < j.1)) ∧ x a = x j
          then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [ite_eq_right_iff]
      rintro ⟨⟨ha_mem, _⟩, _⟩
      exact absurd (ha_lt a ha_mem) (lt_irrefl _)
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j _ => ?_))
    have hia' : i ≠ a := (Finset.mem_erase.mp hi).1
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨hi1, hj1, hij, hno⟩, hxeq⟩
      have hi2 : i ∈ b :: rest := (List.mem_cons.mp hi1).resolve_left hia'
      have hj2 : j ∈ b :: rest := by
        rcases List.mem_cons.mp hj1 with rfl | h
        · have := ha_lt i hi2; omega
        · exact h
      exact ⟨⟨hi2, hj2, hij, fun t ht => hno t (List.mem_cons_of_mem _ ht)⟩, hxeq⟩
    · rintro ⟨⟨hi2, hj2, hij, hno⟩, hxeq⟩
      refine ⟨⟨List.mem_cons_of_mem _ hi2, List.mem_cons_of_mem _ hj2, hij, ?_⟩, hxeq⟩
      intro t ht ⟨hit, htj⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · have := ha_lt i hi2; omega
      · exact hno t ht' ⟨hit, htj⟩

lemma A2_eq_sum_pairs {n : ℕ} (x : Word n) (D : Fin n → Bool) :
    (A2 (applyMask x D) : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n,
        if consecPairInd D i j ∧ x i = x j then (1 : ℝ) else 0 := by
  change (A2 ((retainedIdx D).map x) : ℝ) = _
  rw [A2_list_eq x (retainedIdx D) (retainedIdx_pairwise_lt D)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  congr 1
  simp only [consecPairInd, mem_retainedIdx]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨hi, hj, hij, hno⟩, hxeq⟩
    refine ⟨⟨hij, hi, hj, fun t hit htj => ?_⟩, hxeq⟩
    cases hDt : D t
    · rfl
    · exact absurd ⟨hit, htj⟩ (hno t hDt)
  · rintro ⟨⟨hij, hi, hj, hno⟩, hxeq⟩
    refine ⟨⟨hi, hj, hij, fun t ht ⟨hit, htj⟩ => ?_⟩, hxeq⟩
    have := hno t hit htj
    simp_all

private lemma A3_list_eq {n : ℕ} (x : Word n) :
    ∀ (l : List (Fin n)), l.Pairwise (fun a b => a.1 < b.1) →
      (A3 (l.map x) : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if (i ∈ l ∧ j ∈ l ∧ k ∈ l ∧ i.1 < j.1 ∧ j.1 < k.1 ∧
              (∀ t ∈ l, ¬(i.1 < t.1 ∧ t.1 < j.1)) ∧
              (∀ t ∈ l, ¬(j.1 < t.1 ∧ t.1 < k.1))) ∧ x i = x j ∧ x j = x k
          then (1 : ℝ) else 0
  | [], _ => by simp [A3]
  | [a], _ => by
    simp only [List.map_cons, List.map_nil, A3, Nat.cast_zero, List.mem_singleton]
    symm
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ =>
      Finset.sum_eq_zero (fun k _ => ?_)))
    rw [ite_eq_right_iff]
    rintro ⟨⟨rfl, rfl, _, hlt, _⟩, _⟩
    exact absurd hlt (lt_irrefl _)
  | [a, b], hpw => by
    have hab : a.1 < b.1 := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
    simp only [List.map_cons, List.map_nil, A3, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ =>
      Finset.sum_eq_zero (fun k _ => ?_)))
    rw [ite_eq_right_iff]
    rintro ⟨⟨hi, hj, hk, hij, hjk, _⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> omega
  | a :: b :: c :: rest, hpw => by
    have hpw_b : (b :: c :: rest).Pairwise (fun u v => u.1 < v.1) := (List.pairwise_cons.mp hpw).2
    have hpw_c : (c :: rest).Pairwise (fun u v => u.1 < v.1) := (List.pairwise_cons.mp hpw_b).2
    have ha_lt : ∀ t ∈ b :: c :: rest, a.1 < t.1 := (List.pairwise_cons.mp hpw).1
    have hb_lt : ∀ t ∈ c :: rest, b.1 < t.1 := (List.pairwise_cons.mp hpw_b).1
    have hc_lt : ∀ t ∈ rest, c.1 < t.1 := (List.pairwise_cons.mp hpw_c).1
    have hab : a.1 < b.1 := ha_lt b (List.mem_cons_self ..)
    have hbc : b.1 < c.1 := hb_lt c (List.mem_cons_self ..)
    simp only [List.map_cons, A3, Nat.cast_add]
    rw [← List.map_cons, ← List.map_cons, A3_list_eq x (b :: c :: rest) hpw_b]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hia :
        (∑ j : Fin n, ∑ k : Fin n,
          if (a ∈ a :: b :: c :: rest ∧ j ∈ a :: b :: c :: rest ∧ k ∈ a :: b :: c :: rest ∧
              a.1 < j.1 ∧ j.1 < k.1 ∧
              (∀ t ∈ a :: b :: c :: rest, ¬(a.1 < t.1 ∧ t.1 < j.1)) ∧
              (∀ t ∈ a :: b :: c :: rest, ¬(j.1 < t.1 ∧ t.1 < k.1))) ∧
              x a = x j ∧ x j = x k
          then (1 : ℝ) else 0) = (if x a = x b ∧ x b = x c then (1 : ℝ) else 0) := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · have hpred : a ∈ a :: b :: c :: rest ∧ b ∈ a :: b :: c :: rest ∧
              c ∈ a :: b :: c :: rest ∧ a.1 < b.1 ∧ b.1 < c.1 ∧
              (∀ t ∈ a :: b :: c :: rest, ¬(a.1 < t.1 ∧ t.1 < b.1)) ∧
              (∀ t ∈ a :: b :: c :: rest, ¬(b.1 < t.1 ∧ t.1 < c.1)) := by
            refine ⟨by simp, by simp, by simp, hab, hbc, ?_, ?_⟩
            · intro t ht ⟨hat, htb⟩
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact lt_irrefl _ hat
              · rcases List.mem_cons.mp ht' with rfl | ht''
                · exact lt_irrefl _ htb
                · have := hb_lt t ht''; omega
            · intro t ht ⟨hbt, htc⟩
              rcases List.mem_cons.mp ht with rfl | ht'
              · omega
              · rcases List.mem_cons.mp ht' with rfl | ht''
                · exact lt_irrefl _ hbt
                · rcases List.mem_cons.mp ht'' with rfl | ht'''
                  · exact lt_irrefl _ htc
                  · have := hc_lt t ht'''; omega
          by_cases hxeq : x a = x b ∧ x b = x c
          · rw [if_pos ⟨hpred, hxeq⟩, if_pos hxeq]
          · rw [if_neg (fun h => hxeq h.2), if_neg hxeq]
        · intro k _ hkc
          rw [ite_eq_right_iff]
          rintro ⟨⟨_, _, hk, _, hbk, _, hno2⟩, _⟩
          rcases List.mem_cons.mp hk with rfl | hk'
          · omega
          · rcases List.mem_cons.mp hk' with rfl | hk''
            · exact absurd hbk (lt_irrefl _)
            · rcases List.mem_cons.mp hk'' with rfl | hk'''
              · exact absurd rfl hkc
              · exact False.elim (hno2 c (by simp) ⟨hbc, hc_lt k hk'''⟩)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hjb
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rw [ite_eq_right_iff]
        rintro ⟨⟨_, hj, _, haj, _, hno1, _⟩, _⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact absurd haj (lt_irrefl _)
        · rcases List.mem_cons.mp hj' with rfl | hj''
          · exact absurd rfl hjb
          · exact False.elim (hno1 b (by simp) ⟨hab, hb_lt j hj''⟩)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hia]
    have hfirst : ((if x a = x b ∧ x b = x c then 1 else 0 : ℕ) : ℝ) =
        if x a = x b ∧ x b = x c then 1 else 0 := by
      split_ifs <;> simp
    rw [hfirst]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hzero :
        (∑ j : Fin n, ∑ k : Fin n,
          if (a ∈ b :: c :: rest ∧ j ∈ b :: c :: rest ∧ k ∈ b :: c :: rest ∧
              a.1 < j.1 ∧ j.1 < k.1 ∧
              (∀ t ∈ b :: c :: rest, ¬(a.1 < t.1 ∧ t.1 < j.1)) ∧
              (∀ t ∈ b :: c :: rest, ¬(j.1 < t.1 ∧ t.1 < k.1))) ∧
              x a = x j ∧ x j = x k
          then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
      rw [ite_eq_right_iff]
      rintro ⟨⟨ha_mem, _⟩, _⟩
      exact absurd (ha_lt a ha_mem) (lt_irrefl _)
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    have hia' : i ≠ a := (Finset.mem_erase.mp hi).1
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨hi1, hj1, hk1, hij, hjk, hno1, hno2⟩, hxeq⟩
      have hi2 : i ∈ b :: c :: rest := (List.mem_cons.mp hi1).resolve_left hia'
      have hj2 : j ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hj1 with rfl | h
        · have := ha_lt i hi2; omega
        · exact h
      have hk2 : k ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hk1 with rfl | h
        · have := ha_lt i hi2; omega
        · exact h
      exact ⟨⟨hi2, hj2, hk2, hij, hjk, fun t ht => hno1 t (List.mem_cons_of_mem _ ht),
        fun t ht => hno2 t (List.mem_cons_of_mem _ ht)⟩, hxeq⟩
    · rintro ⟨⟨hi2, hj2, hk2, hij, hjk, hno1, hno2⟩, hxeq⟩
      refine ⟨⟨List.mem_cons_of_mem _ hi2, List.mem_cons_of_mem _ hj2,
        List.mem_cons_of_mem _ hk2, hij, hjk, ?_, ?_⟩, hxeq⟩
      · intro t ht ⟨hit, htj⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · have := ha_lt i hi2; omega
        · exact hno1 t ht' ⟨hit, htj⟩
      · intro t ht ⟨hjt, htk⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · have := ha_lt j hj2; omega
        · exact hno2 t ht' ⟨hjt, htk⟩

lemma A3_eq_sum_triples {n : ℕ} (x : Word n) (D : Fin n → Bool) :
    (A3 (applyMask x D) : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if consecTripleInd D i j k ∧ x i = x j ∧ x j = x k then (1 : ℝ) else 0 := by
  change (A3 ((retainedIdx D).map x) : ℝ) = _
  rw [A3_list_eq x (retainedIdx D) (retainedIdx_pairwise_lt D)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  congr 1
  simp only [consecTripleInd, mem_retainedIdx]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨hi, hj, hk, hij, hjk, hno1, hno2⟩, hxeq⟩
    refine ⟨⟨hij, hjk, hi, hj, hk, fun t hit htj => ?_, fun t hjt htk => ?_⟩, hxeq⟩
    · cases hDt : D t
      · rfl
      · exact absurd ⟨hit, htj⟩ (hno1 t hDt)
    · cases hDt : D t
      · rfl
      · exact absurd ⟨hjt, htk⟩ (hno2 t hDt)
  · rintro ⟨⟨hij, hjk, hi, hj, hk, hno1, hno2⟩, hxeq⟩
    refine ⟨⟨hi, hj, hk, hij, hjk, fun t ht ⟨hit, htj⟩ => ?_, fun t ht ⟨hjt, htk⟩ => ?_⟩, hxeq⟩
    · have := hno1 t hit htj; simp_all
    · have := hno2 t hjt htk; simp_all

/-! ### Mask probabilities of consecutive pairs and triples -/

/-- General product-weight evaluation for a cylinder constraint `S_true` / `S_false` on `Fin n`. -/
lemma sum_maskWeight_cylinder (p : ℝ) {n : ℕ} (S_true S_false : Finset (Fin n))
    (hdisj : Disjoint S_true S_false) :
    ∑ D : Fin n → Bool,
      (if (∀ t ∈ S_true, D t = true) ∧ (∀ t ∈ S_false, D t = false) then maskWeight p D else 0) =
      p ^ S_true.card * (1 - p) ^ S_false.card := by
  let f : Fin n → Bool → ℝ := fun t b =>
    if t ∈ S_true then (if b then p else 0)
    else if t ∈ S_false then (if b then 0 else 1 - p)
    else (if b then p else 1 - p)
  have hprod : ∀ D : Fin n → Bool,
      (if (∀ t ∈ S_true, D t = true) ∧ (∀ t ∈ S_false, D t = false) then maskWeight p D else 0) =
      ∏ t : Fin n, f t (D t) := by
    intro D
    by_cases h : (∀ t ∈ S_true, D t = true) ∧ (∀ t ∈ S_false, D t = false)
    · rw [if_pos h]
      unfold maskWeight
      refine Finset.prod_congr rfl (fun t _ => ?_)
      simp only [f]
      by_cases ht1 : t ∈ S_true
      · simp [ht1, h.1 t ht1]
      · by_cases ht2 : t ∈ S_false
        · simp [ht1, ht2, h.2 t ht2]
        · simp [ht1, ht2]
    · rw [if_neg h]
      symm
      rw [Finset.prod_eq_zero_iff]
      rw [not_and_or] at h
      rcases h with h1 | h2
      · push_neg at h1
        rcases h1 with ⟨t, ht, hDt⟩
        have hDf : D t = false := Bool.eq_false_iff.mpr hDt
        exact ⟨t, Finset.mem_univ t, by simp [f, ht, hDf]⟩
      · push_neg at h2
        rcases h2 with ⟨t, ht, hDt⟩
        have hDtr : D t = true := by cases h' : D t <;> simp_all
        have ht1 : t ∉ S_true := Finset.disjoint_right.mp hdisj ht
        exact ⟨t, Finset.mem_univ t, by simp [f, ht1, ht, hDtr]⟩
  simp_rw [hprod]
  rw [← Fintype.prod_sum f]
  have hrow : ∀ t : Fin n, ∑ b : Bool, f t b =
      if t ∈ S_true then p else if t ∈ S_false then 1 - p else 1 := by
    intro t
    simp only [f, Fintype.sum_bool]
    by_cases ht1 : t ∈ S_true
    · simp [ht1]
    · by_cases ht2 : t ∈ S_false
      · simp [ht1, ht2]
      · simp [ht1, ht2]
  simp_rw [hrow]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => t ∈ S_true)]
  have h1 : ∏ t ∈ Finset.univ.filter (fun t : Fin n => t ∈ S_true),
      (if t ∈ S_true then p else if t ∈ S_false then 1 - p else 1) = p ^ S_true.card := by
    have hfilt : Finset.univ.filter (fun t : Fin n => t ∈ S_true) = S_true := by ext t; simp
    rw [hfilt]
    calc ∏ t ∈ S_true, (if t ∈ S_true then p else if t ∈ S_false then 1 - p else 1)
        = ∏ _t ∈ S_true, p := Finset.prod_congr rfl (fun t ht => by simp [ht])
      _ = p ^ S_true.card := Finset.prod_const p
  rw [h1]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter (fun t : Fin n => t ∉ S_true)) (fun t : Fin n => t ∈ S_false)]
  have h2 : Finset.filter (fun t : Fin n => t ∈ S_false)
      (Finset.univ.filter (fun t : Fin n => t ∉ S_true)) = S_false := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨Finset.disjoint_right.mp hdisj h, h⟩⟩
  have h3 : ∏ t ∈ S_false, (if t ∈ S_true then p else if t ∈ S_false then 1 - p else 1) =
      (1 - p) ^ S_false.card := by
    calc ∏ t ∈ S_false, (if t ∈ S_true then p else if t ∈ S_false then 1 - p else 1)
        = ∏ _t ∈ S_false, (1 - p) := Finset.prod_congr rfl (fun t ht => by
            have ht1 : t ∉ S_true := Finset.disjoint_right.mp hdisj ht
            simp [ht1, ht])
      _ = (1 - p) ^ S_false.card := Finset.prod_const (1 - p)
  have h4 : ∏ t ∈ Finset.filter (fun t : Fin n => t ∉ S_false)
      (Finset.univ.filter (fun t : Fin n => t ∉ S_true)),
      (if t ∈ S_true then p else if t ∈ S_false then 1 - p else 1) = 1 := by
    refine Finset.prod_eq_one (fun t ht => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht.1, ht.2]
  rw [h2, h3, h4, mul_one]

lemma prob_consecPair (p : ℝ) {n : ℕ} (i j : Fin n) (hij : i.1 < j.1) :
    ∑ D : Fin n → Bool, (if consecPairInd D i j then maskWeight p D else 0) =
      p ^ 2 * (1 - p) ^ (j.1 - i.1 - 1) := by
  let St : Finset (Fin n) := {i, j}
  let Sf : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => i.1 < t.1 ∧ t.1 < j.1)
  have hdisj : Disjoint St Sf := by
    rw [Finset.disjoint_left]
    intro t ht htf
    simp only [St, Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at htf
    rcases ht with rfl | rfl <;> omega
  have hcard_t : St.card = 2 := Finset.card_pair (fun h => by subst h; exact lt_irrefl _ hij)
  have hcard_f : Sf.card = j.1 - i.1 - 1 := by
    have hbij : Sf.card = (Finset.Ioo i.1 j.1).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ioo.mpr ht
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
        exact ⟨⟨m, lt_trans h2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
  have hcongr : ∀ D : Fin n → Bool,
      (consecPairInd D i j) ↔ (∀ t ∈ St, D t = true) ∧ (∀ t ∈ Sf, D t = false) := by
    intro D
    simp only [consecPairInd, St, Sf, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hi, hj, hno⟩
      exact ⟨fun t ht => by rcases ht with rfl | rfl <;> assumption,
        fun t ⟨h1, h2⟩ => hno t h1 h2⟩
    · rintro ⟨ht, hf⟩
      exact ⟨hij, ht i (Or.inl rfl), ht j (Or.inr rfl), fun t h1 h2 => hf t ⟨h1, h2⟩⟩
  calc ∑ D : Fin n → Bool, (if consecPairInd D i j then maskWeight p D else 0)
      = ∑ D : Fin n → Bool,
          if (∀ t ∈ St, D t = true) ∧ (∀ t ∈ Sf, D t = false) then maskWeight p D else 0 :=
        Finset.sum_congr rfl (fun D _ => by simp [hcongr D])
    _ = p ^ St.card * (1 - p) ^ Sf.card := sum_maskWeight_cylinder p St Sf hdisj
    _ = p ^ 2 * (1 - p) ^ (j.1 - i.1 - 1) := by rw [hcard_t, hcard_f]

lemma prob_consecTriple (p : ℝ) {n : ℕ} (i j k : Fin n) (hij : i.1 < j.1) (hjk : j.1 < k.1) :
    ∑ D : Fin n → Bool, (if consecTripleInd D i j k then maskWeight p D else 0) =
      p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) := by
  let St : Finset (Fin n) := {i, j, k}
  let Sf : Finset (Fin n) :=
    Finset.univ.filter (fun t : Fin n => (i.1 < t.1 ∧ t.1 < j.1) ∨ (j.1 < t.1 ∧ t.1 < k.1))
  have hdisj : Disjoint St Sf := by
    rw [Finset.disjoint_left]
    intro t ht htf
    simp only [St, Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at htf
    rcases ht with rfl | rfl | rfl <;> rcases htf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hcard_t : St.card = 3 := by
    have hij' : i ≠ j := fun h => by subst h; omega
    have hik' : i ≠ k := fun h => by subst h; omega
    have hjk' : j ≠ k := fun h => by subst h; omega
    rw [Finset.card_insert_of_notMem (by simp [hij', hik']), Finset.card_pair hjk']
  have hcard_f : Sf.card = k.1 - i.1 - 2 := by
    have hsplit : Sf = (Finset.univ.filter (fun t : Fin n => i.1 < t.1 ∧ t.1 < j.1)) ∪
        (Finset.univ.filter (fun t : Fin n => j.1 < t.1 ∧ t.1 < k.1)) := by
      ext t; simp [Sf]
    have hdisj2 : Disjoint (Finset.univ.filter (fun t : Fin n => i.1 < t.1 ∧ t.1 < j.1))
        (Finset.univ.filter (fun t : Fin n => j.1 < t.1 ∧ t.1 < k.1)) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj2]
    have hc1 : (Finset.univ.filter (fun t : Fin n => i.1 < t.1 ∧ t.1 < j.1)).card = j.1 - i.1 - 1 := by
      have hbij : (Finset.univ.filter (fun t : Fin n => i.1 < t.1 ∧ t.1 < j.1)).card =
          (Finset.Ioo i.1 j.1).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ioo.mpr ht
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
          exact ⟨⟨m, lt_trans h2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
    have hc2 : (Finset.univ.filter (fun t : Fin n => j.1 < t.1 ∧ t.1 < k.1)).card = k.1 - j.1 - 1 := by
      have hbij : (Finset.univ.filter (fun t : Fin n => j.1 < t.1 ∧ t.1 < k.1)).card =
          (Finset.Ioo j.1 k.1).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ioo.mpr ht
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
          exact ⟨⟨m, lt_trans h2 k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
    rw [hc1, hc2]; omega
  have hcongr : ∀ D : Fin n → Bool,
      (consecTripleInd D i j k) ↔ (∀ t ∈ St, D t = true) ∧ (∀ t ∈ Sf, D t = false) := by
    intro D
    simp only [consecTripleInd, St, Sf, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hi, hj, hk, hno1, hno2⟩
      exact ⟨fun t ht => by rcases ht with rfl | rfl | rfl <;> assumption,
        fun t ht => by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hno1 t h1 h2; exact hno2 t h1 h2⟩
    · rintro ⟨ht, hf⟩
      exact ⟨hij, hjk, ht i (Or.inl rfl), ht j (Or.inr (Or.inl rfl)),
        ht k (Or.inr (Or.inr rfl)), fun t h1 h2 => hf t (Or.inl ⟨h1, h2⟩),
        fun t h1 h2 => hf t (Or.inr ⟨h1, h2⟩)⟩
  calc ∑ D : Fin n → Bool, (if consecTripleInd D i j k then maskWeight p D else 0)
      = ∑ D : Fin n → Bool,
          if (∀ t ∈ St, D t = true) ∧ (∀ t ∈ Sf, D t = false) then maskWeight p D else 0 :=
        Finset.sum_congr rfl (fun D _ => by simp [hcongr D])
    _ = p ^ St.card * (1 - p) ^ Sf.card := sum_maskWeight_cylinder p St Sf hdisj
    _ = p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) := by rw [hcard_t, hcard_f]

/-! ### Part 1 of Theorem 3: Exact finite-block minimum of `A₂(Y)` -/

lemma expectedA2_formula (p : ℝ) {n : ℕ} (x : Word n) :
    expectedA2 p x =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.1 < j.1 then p ^ 2 * (1 - p) ^ (j.1 - i.1 - 1) * ((1 + signVal (x i) * signVal (x j)) / 2)
        else 0 := by
  unfold expectedA2
  simp_rw [A2_eq_sum_pairs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hij : i.1 < j.1
  · rw [if_pos hij, ← eq_indicator_pair (x i) (x j)]
    by_cases hxeq : x i = x j
    · simp only [hxeq, ↓reduceIte, mul_one, and_true]
      simpa [mul_ite] using prob_consecPair p i j hij
    · simp [hxeq]
  · rw [if_neg hij]
    refine Finset.sum_eq_zero (fun D _ => ?_)
    have hnot : ¬ consecPairInd D i j := fun h => hij h.1
    simp [hnot]

/-- Positive-weight interval-square weight for `A₂`: `β_{u,v}` on `0 ≤ u < v < n`. -/
def betaA2 (p : ℝ) (n : ℕ) (u v : Fin n) : ℝ :=
  p ^ ((if 0 < u.1 then 1 else 0) + (if v.1 + 1 < n then 1 else 0)) * (1 - p) ^ (v.1 - u.1 - 1)

lemma betaA2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (u v : Fin n) :
    0 < betaA2 p n u v := by
  unfold betaA2
  have hd : 0 < 1 - p := by linarith
  positivity

/-- Finite 2D telescoping inversion for `A₂`: for every `a < b` in `Fin n`,
`∑_{u ≤ a} ∑_{v ≥ b} β_{u,v} = (1 - p)^{b - a - 1}`. -/
lemma sum_betaA2_eq (p : ℝ) {n : ℕ} (a b : Fin n) (hab : a.1 < b.1) :
    ∑ u : Fin n, ∑ v : Fin n,
      (if u.1 ≤ a.1 ∧ b.1 ≤ v.1 then betaA2 p n u v else 0) =
      (1 - p) ^ (b.1 - a.1 - 1) := by
  set d : ℝ := 1 - p
  have hp_eq : p = 1 - d := by ring
  -- Inner sum over v ≥ b for fixed u ≤ a equals p^{1_{u > 0}} * d^{b - u - 1}
  have hinner : ∀ u : Fin n, u.1 ≤ a.1 →
      ∑ v : Fin n, (if b.1 ≤ v.1 then betaA2 p n u v else 0) =
        p ^ (if 0 < u.1 then 1 else 0) * d ^ (b.1 - u.1 - 1) := by
    intro u hua
    have hub : u.1 < b.1 := lt_of_le_of_lt hua hab
    -- Rewrite as sum over k = v.1 ∈ Ico b.1 n
    have hsum_nat :
        ∑ v : Fin n, (if b.1 ≤ v.1 then betaA2 p n u v else 0) =
        p ^ (if 0 < u.1 then 1 else 0) *
          ∑ k ∈ Finset.Ico b.1 n, (if k + 1 < n then p else 1) * d ^ (k - u.1 - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Ico.mpr ⟨hv, v.2⟩
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      · intro v _
        unfold betaA2
        rw [pow_add]
        split_ifs <;> ring
    rw [hsum_nat]
    congr 1
    -- Telescoping sum over k ∈ Ico b.1 n
    have hbn : b.1 < n := b.2
    have htel : ∀ m : ℕ, b.1 < m →
        ∑ k ∈ Finset.Ico b.1 m, (if k + 1 < m then p else 1) * d ^ (k - u.1 - 1) =
          d ^ (b.1 - u.1 - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hbm : b.1 < m
        · rw [Finset.sum_Ico_succ_top (le_of_lt hbm)]
          simp only [lt_irrefl, ↓reduceIte, one_mul]
          have hprev :
              ∑ k ∈ Finset.Ico b.1 m, (if k + 1 < m + 1 then p else 1) * d ^ (k - u.1 - 1) =
              ∑ k ∈ Finset.Ico b.1 m, (if k + 1 < m then p else 1) * d ^ (k - u.1 - 1) -
              (1 - p) * d ^ (m - 1 - u.1 - 1) := by
            have hlast : m - 1 ∈ Finset.Ico b.1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            rw [← Finset.add_sum_erase _ _ hlast, ← Finset.add_sum_erase _ _ hlast]
            have hrest :
                ∑ k ∈ (Finset.Ico b.1 m).erase (m - 1),
                  (if k + 1 < m + 1 then p else 1) * d ^ (k - u.1 - 1) =
                ∑ k ∈ (Finset.Ico b.1 m).erase (m - 1),
                  (if k + 1 < m then p else 1) * d ^ (k - u.1 - 1) := by
              refine Finset.sum_congr rfl (fun k hk => ?_)
              have hkne : k ≠ m - 1 := (Finset.mem_erase.mp hk).1
              have hkm : k < m := (Finset.mem_Ico.mp (Finset.mem_erase.mp hk).2).2
              have h1 : k + 1 < m + 1 := by omega
              have h2 : k + 1 < m := by omega
              simp [h1, h2]
            rw [hrest]
            have hlt1 : m - 1 + 1 < m + 1 := by omega
            have hlt2 : ¬ (m - 1 + 1 < m) := by omega
            simp only [hlt1, hlt2, ↓reduceIte, one_mul]
            ring
          rw [hprev, ih hbm]
          have hexp : m - u.1 - 1 = (m - 1 - u.1 - 1) + 1 := by omega
          rw [hexp, pow_succ]
          change d ^ (b.1 - u.1 - 1) - d * d ^ (m - 1 - u.1 - 1) + d ^ (m - 1 - u.1 - 1) * d = _
          ring
        · have hbm' : m = b.1 := by omega
          subst hbm'
          rw [Finset.sum_Ico_succ_top le_rfl]
          simp
    exact htel n hbn
  calc ∑ u : Fin n, ∑ v : Fin n, (if u.1 ≤ a.1 ∧ b.1 ≤ v.1 then betaA2 p n u v else 0)
      = ∑ u : Fin n, if u.1 ≤ a.1 then ∑ v : Fin n, (if b.1 ≤ v.1 then betaA2 p n u v else 0) else 0 := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : u.1 ≤ a.1 <;> simp [hu]
    _ = ∑ u : Fin n, if u.1 ≤ a.1 then p ^ (if 0 < u.1 then 1 else 0) * d ^ (b.1 - u.1 - 1) else 0 := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : u.1 ≤ a.1
        · rw [if_pos hu, if_pos hu, hinner u hu]
        · simp [hu]
    _ = ∑ k ∈ Finset.range (a.1 + 1), (if 0 < k then p else 1) * d ^ (b.1 - k - 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_range.mpr (by omega)
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k ≤ a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨⟨k, lt_of_le_of_lt hk' a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
        · intro u _
          split_ifs <;> simp
    _ = d ^ (b.1 - a.1 - 1) := by
        have htel2 : ∀ m : ℕ, m < b.1 →
            ∑ k ∈ Finset.range (m + 1), (if 0 < k then p else 1) * d ^ (b.1 - k - 1) =
              d ^ (b.1 - m - 1) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            simp only [Nat.succ_pos, ↓reduceIte]
            have hexp : b.1 - m - 1 = (b.1 - (m + 1) - 1) + 1 := by omega
            rw [hexp, pow_succ, hp_eq]
            ring
        exact htel2 a.1 hab

/-- Algebraic identity: `2 ∑_{u ≤ a < b ≤ v} s_a s_b = (∑_{i=u}^v s_i)^2 - (v - u + 1)`. -/
lemma interval_sq_identity {n : ℕ} (x : Word n) (u v : Fin n) (huv : u.1 ≤ v.1) :
    2 * (∑ a : Fin n, ∑ b : Fin n,
      if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then signVal (x a) * signVal (x b) else 0) =
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
      ((v.1 - u.1 + 1 : ℕ) : ℝ) := by
  let S := Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1)
  have hcard : S.card = v.1 - u.1 + 1 := by
    have hbij : S.card = (Finset.Icc u.1 v.1).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Icc.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact ⟨⟨m, lt_of_le_of_lt h2 v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Icc]; omega
  have hsq : (∑ i ∈ S, signVal (x i)) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, signVal (x a) * signVal (x b) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
  rw [hsq]
  -- Split ∑_{a ∈ S} ∑_{b ∈ S} into a = b, a < b, b < a
  have hsplit : ∑ a ∈ S, ∑ b ∈ S, signVal (x a) * signVal (x b) =
      (S.card : ℝ) +
      2 * (∑ a ∈ S, ∑ b ∈ S, if a.1 < b.1 then signVal (x a) * signVal (x b) else 0) := by
    have hdiag : ∀ a ∈ S, ∑ b ∈ S, signVal (x a) * signVal (x b) =
        1 + (∑ b ∈ S, if a.1 < b.1 then signVal (x a) * signVal (x b) else 0) +
        (∑ b ∈ S, if b.1 < a.1 then signVal (x a) * signVal (x b) else 0) := by
      intro a ha
      rw [add_assoc, ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ ha, signVal_mul_self]
      congr 1
      rw [← Finset.add_sum_erase _ _ ha]
      simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hne : a.1 ≠ b.1 := fun h => hba (Fin.ext h.symm)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have h2' : ¬ b.1 < a.1 := by omega
        simp [h1, h2']
      · have h1' : ¬ a.1 < b.1 := by omega
        simp [h1', h2]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsym : (∑ a ∈ S, ∑ b ∈ S, if b.1 < a.1 then signVal (x a) * signVal (x b) else 0) =
        ∑ a ∈ S, ∑ b ∈ S, if a.1 < b.1 then signVal (x a) * signVal (x b) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases h : a.1 < b.1 <;> simp [h, mul_comm]
    rw [hsym]; ring
  rw [hsplit, hcard]
  have hmatch :
      (∑ a : Fin n, ∑ b : Fin n,
        if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then signVal (x a) * signVal (x b) else 0) =
      ∑ a ∈ S, ∑ b ∈ S, if a.1 < b.1 then signVal (x a) * signVal (x b) else 0 := by
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h1 : u.1 ≤ a.1 ∧ a.1 ≤ v.1
    · rw [if_pos h1]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases h2 : u.1 ≤ b.1 ∧ b.1 ≤ v.1
      · by_cases h3 : a.1 < b.1 <;> simp [h1.1, h2, h3]
      · have hnot : ¬ (u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1) := by
          rintro ⟨ha1, hab, hbv⟩; exact h2 ⟨by omega, hbv⟩
        rw [if_neg hnot, if_neg h2]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [ite_eq_right_iff]; rintro ⟨ha1, hab, hbv⟩; exact absurd ⟨ha1, by omega⟩ h1
  rw [hmatch]; ring

/-- Parity lower bound on the squared sum of `±1` signs on an interval. -/
lemma interval_sum_sq_ge_parity {n : ℕ} (x : Word n) (u v : Fin n) (huv : u.1 ≤ v.1) :
    (if (v.1 - u.1 + 1) % 2 = 0 then (0 : ℝ) else 1) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 := by
  by_cases hev : (v.1 - u.1 + 1) % 2 = 0
  · rw [if_pos hev]; positivity
  · rw [if_neg hev]
    let S := Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1)
    let z : ℤ := ∑ i ∈ S, if x i then (1 : ℤ) else -1
    have hcast : (∑ i ∈ S, signVal (x i)) = (z : ℝ) := by
      simp only [z, Int.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases x i <;> simp [signVal]
    rw [hcast]
    have hcard : S.card = v.1 - u.1 + 1 := by
      have hbij : S.card = (Finset.Icc u.1 v.1).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Icc.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          exact ⟨⟨m, lt_of_le_of_lt h2 v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    -- z has the same parity as S.card (which is odd), hence z ≠ 0, hence z^2 ≥ 1
    have hz_odd : z % 2 ≠ 0 := by
      have hmod : (∑ i ∈ S, if x i then (1 : ℤ) else -1) % 2 = (S.card : ℤ) % 2 := by
        have hdiff : ∑ i ∈ S, ((if x i then (1 : ℤ) else -1) - 1) =
            2 * ∑ i ∈ S, (if x i then (0 : ℤ) else -1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          cases x i <;> norm_num
        have hsub : z - (S.card : ℤ) = 2 * ∑ i ∈ S, (if x i then (0 : ℤ) else -1) := by
          simpa [z, Finset.sum_sub_distrib] using hdiff
        omega
      rw [hmod, hcard]
      omega
    have hz_ne : z ≠ 0 := fun h => hz_odd (by simp [h])
    have hz_sq : (1 : ℤ) ≤ z ^ 2 := by
      have h1 : (1 : ℤ) ≤ z * z := by rcases lt_or_gt_of_ne hz_ne with h | h <;> nlinarith
      simpa [sq] using h1
    exact_mod_cast hz_sq

/-- Alternating words attain the parity lower bound on every interval. -/
lemma interval_sum_sq_altWord (b0 : Bool) {n : ℕ} (u v : Fin n) (huv : u.1 ≤ v.1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
      signVal (altWord b0 n i)) ^ 2 =
    if (v.1 - u.1 + 1) % 2 = 0 then (0 : ℝ) else 1 := by
  let S := Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1)
  have hsum : ∑ i ∈ S, signVal (altWord b0 n i) =
      signVal b0 * ∑ k ∈ Finset.Icc u.1 v.1, (-1 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Icc.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact ⟨⟨m, lt_of_le_of_lt h2 v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    · intro i _; rw [signVal_altWord, mul_comm]
  rw [hsum, mul_pow, signVal_sq, one_mul]
  have hdirect : ∀ a m : ℕ,
      ∑ k ∈ Finset.Icc a (a + m), (-1 : ℝ) ^ k =
        if (m + 1) % 2 = 0 then 0 else (-1 : ℝ) ^ a := by
    intro a m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ihm]
      by_cases hm : (m + 1) % 2 = 0
      · have hm1 : (m + 1 + 1) % 2 ≠ 0 := by omega
        have hev : Even (m + 1) := Nat.even_iff.mpr hm
        rw [if_pos hm, if_neg hm1, zero_add, show a + m + 1 = a + (m + 1) by omega,
          pow_add, hev.neg_one_pow, mul_one]
      · have hm1 : (m + 1 + 1) % 2 = 0 := by omega
        have hodd : Odd (m + 1) := Nat.odd_iff.mpr (by omega)
        rw [if_neg hm, if_pos hm1, show a + m + 1 = a + (m + 1) by omega,
          pow_add, hodd.neg_one_pow]
        ring
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  rw [hd, hdirect u.1 d]
  have hsub : u.1 + d - u.1 + 1 = d + 1 := by omega
  rw [hsub]
  by_cases h : (d + 1) % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num

/-- Exact finite-block interval-square identity for `A₂(Y)`. -/
lemma expectedA2_interval_sq (p : ℝ) {n : ℕ} (x : Word n) :
    expectedA2 p x =
      (p ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then (1 - p) ^ (j.1 - i.1 - 1) else 0) +
      (p ^ 2 / 4) * ∑ u : Fin n, ∑ v : Fin n,
        if u.1 < v.1 then
          betaA2 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
              ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0 := by
  rw [expectedA2_formula]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n,
        if i.1 < j.1 then p ^ 2 * (1 - p) ^ (j.1 - i.1 - 1) * ((1 + signVal (x i) * signVal (x j)) / 2)
        else 0) =
      (p ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then (1 - p) ^ (j.1 - i.1 - 1) else 0) +
      (p ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n,
        if i.1 < j.1 then (1 - p) ^ (j.1 - i.1 - 1) * (signVal (x i) * signVal (x j)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i.1 < j.1 <;> simp [hij] <;> ring
  rw [hsplit]
  congr 1
  -- Substitute sum_betaA2_eq and swap sums
  have hquad :
      (∑ a : Fin n, ∑ b : Fin n,
        if a.1 < b.1 then (1 - p) ^ (b.1 - a.1 - 1) * (signVal (x a) * signVal (x b)) else 0) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        if u.1 < v.1 then
          betaA2 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
              ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0 := by
    have h1 : ∀ a b : Fin n,
        (if a.1 < b.1 then (1 - p) ^ (b.1 - a.1 - 1) * (signVal (x a) * signVal (x b)) else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then
            betaA2 p n u v * (signVal (x a) * signVal (x b))
          else 0 := by
      intro a b
      by_cases hab : a.1 < b.1
      · rw [if_pos hab, ← sum_betaA2_eq p a b hab, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases h : u.1 ≤ a.1 ∧ b.1 ≤ v.1 <;> simp [hab, h]
      · rw [if_neg hab]
        symm
        refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
        simp [hab]
    simp_rw [h1]
    -- Swap (a, b) with (u, v)
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          (if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then betaA2 p n u v * (signVal (x a) * signVal (x b)) else 0)
        = ∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then betaA2 p n u v * (signVal (x a) * signVal (x b)) else 0) := by
          trans (∑ a : Fin n, ∑ u : Fin n, ∑ b : Fin n, ∑ v : Fin n,
            if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then betaA2 p n u v * (signVal (x a) * signVal (x b)) else 0)
          · exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          trans (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n,
            if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then betaA2 p n u v * (signVal (x a) * signVal (x b)) else 0)
          · exact Finset.sum_comm
          trans (∑ u : Fin n, ∑ a : Fin n, ∑ v : Fin n, ∑ b : Fin n,
            if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then betaA2 p n u v * (signVal (x a) * signVal (x b)) else 0)
          · exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
          exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          if u.1 < v.1 then
            betaA2 p n u v *
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
                ((v.1 - u.1 + 1 : ℕ) : ℝ))
          else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases huv : u.1 < v.1
          · rw [if_pos huv, ← interval_sq_identity x u v (le_of_lt huv)]
            have hpull :
                (∑ a : Fin n, ∑ b : Fin n,
                  if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1
                  then betaA2 p n u v * (signVal (x a) * signVal (x b)) else 0) =
                betaA2 p n u v *
                  ∑ a : Fin n, ∑ b : Fin n,
                    if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then signVal (x a) * signVal (x b) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              split_ifs <;> ring
            rw [hpull]; ring
          · rw [if_neg huv, mul_zero]
            refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
            rw [ite_eq_right_iff]
            rintro ⟨h1, h2, h3⟩; omega
  rw [hquad]; ring

/-- Closed-form evaluation of `expectedA2` on an alternating word. -/
lemma expectedA2_altWord (p : ℝ) (b0 : Bool) (n : ℕ) :
    expectedA2 p (altWord b0 n) =
      p ^ 2 * ∑ j ∈ (Finset.Ico 2 n).filter Even, ((n - j : ℕ) : ℝ) * (1 - p) ^ (j - 1) := by
  rw [expectedA2_formula]
  -- Group pairs (i, k) by gap j = k - i
  have hterm : ∀ i k : Fin n,
      (if i.1 < k.1 then p ^ 2 * (1 - p) ^ (k.1 - i.1 - 1) *
        ((1 + signVal (altWord b0 n i) * signVal (altWord b0 n k)) / 2) else 0) =
      if i.1 < k.1 ∧ Even (k.1 - i.1) then p ^ 2 * (1 - p) ^ (k.1 - i.1 - 1) else 0 := by
    intro i k
    by_cases hik : i.1 < k.1
    · rw [if_pos hik, signVal_mul_altWord b0 i k (le_of_lt hik)]
      by_cases hev : Even (k.1 - i.1)
      · rw [if_pos ⟨hik, hev⟩, hev.neg_one_pow]; ring
      · have hodd : Odd (k.1 - i.1) := Nat.not_even_iff_odd.mp hev
        rw [if_neg (fun h => hev h.2), hodd.neg_one_pow]; ring
    · simp [hik]
  simp_rw [hterm]
  rw [Finset.mul_sum]
  -- Reindex sum over (i, k) with i < k and Even (k - i) by gap j = k - i ∈ (Ico 2 n).filter Even
  have hsum :
      (∑ i : Fin n, ∑ k : Fin n,
        if i.1 < k.1 ∧ Even (k.1 - i.1) then p ^ 2 * (1 - p) ^ (k.1 - i.1 - 1) else 0) =
      ∑ j ∈ (Finset.Ico 2 n).filter Even,
        ∑ i : Fin n, if i.1 + j < n then p ^ 2 * (1 - p) ^ (j - 1) else 0 := by
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_filter (s := Finset.univ), ← Finset.sum_filter (s := (Finset.Ico 2 n).filter Even)]
    refine Finset.sum_bij (fun k _ => k.1 - i.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hge2 : 2 ≤ k.1 - i.1 := by
        rcases hk.2 with ⟨m, hm⟩
        omega
      exact ⟨⟨⟨hge2, by omega⟩, hk.2⟩, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      refine ⟨⟨i.1 + j, hj.2⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by simpa [Nat.add_sub_cancel_left] using hj.1.2⟩
    · intro k _; rfl
  rw [hsum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin n => i.1 + j < n)).card = n - j := by
    have hbij : (Finset.univ.filter (fun i : Fin n => i.1 + j < n)).card =
        (Finset.range (n - j)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < n - j := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]; ring

/-- **Theorem 3, Part 1 (finite-block inequality and equality characterization):**
For `p ∈ (0, 1)` and `n ≥ 2`, `𝔼[A₂(Y(p)) | X^n = x]` is minimized over `x ∈ {0,1}^n`
by alternating words, with equality iff `x` is alternating. -/
theorem thm_run_extrema_A2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 2 ≤ n)
    (x : Word n) :
    expectedA2 p x ≥
      p ^ 2 * ∑ j ∈ (Finset.Ico 2 n).filter Even, ((n - j : ℕ) : ℝ) * (1 - p) ^ (j - 1) ∧
    (expectedA2 p x =
      p ^ 2 * ∑ j ∈ (Finset.Ico 2 n).filter Even, ((n - j : ℕ) : ℝ) * (1 - p) ^ (j - 1) ↔
      isAlternating x) := by
  rw [← expectedA2_altWord p false n]
  rw [expectedA2_interval_sq p x, expectedA2_interval_sq p (altWord false n)]
  have hp4 : 0 < p ^ 2 / 4 := by positivity
  have hterm_le : ∀ u v : Fin n,
      (if u.1 < v.1 then
        betaA2 p n u v *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
            signVal (altWord false n i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
      else 0) ≤
      (if u.1 < v.1 then
        betaA2 p n u v *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
            signVal (x i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
      else 0) := by
    intro u v
    by_cases huv : u.1 < v.1
    · rw [if_pos huv, if_pos huv, interval_sum_sq_altWord false u v (le_of_lt huv)]
      have hge := interval_sum_sq_ge_parity x u v (le_of_lt huv)
      have hb := (betaA2_pos hp0 hp1 u v).le
      nlinarith
    · simp [huv]
  have hge :
      (p ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then (1 - p) ^ (j.1 - i.1 - 1) else 0) +
      (p ^ 2 / 4) * ∑ u : Fin n, ∑ v : Fin n,
        (if u.1 < v.1 then
          betaA2 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
              signVal (altWord false n i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0) ≤
      (p ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then (1 - p) ^ (j.1 - i.1 - 1) else 0) +
      (p ^ 2 / 4) * ∑ u : Fin n, ∑ v : Fin n,
        (if u.1 < v.1 then
          betaA2 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
              signVal (x i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0) := by
    gcongr
    exact hterm_le _ _
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    -- Equality implies every term (u, v) with u < v achieves the parity bound
    have hsum_eq :
        ∑ u : Fin n, ∑ v : Fin n,
          (if u.1 < v.1 then
            betaA2 p n u v *
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
                signVal (altWord false n i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
          else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          (if u.1 < v.1 then
            betaA2 p n u v *
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
                signVal (x i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
          else 0) := by nlinarith
    intro u v huv
    -- Take the length-2 interval [u, v] where v.1 = u.1 + 1
    have hpair_eq :=
      (Finset.sum_eq_sum_iff_of_le (fun u' _ => Finset.sum_le_sum (fun v' _ => hterm_le u' v'))).mp
        hsum_eq u (Finset.mem_univ u)
    have hterm_eq :=
      (Finset.sum_eq_sum_iff_of_le (fun v' _ => hterm_le u v')).mp hpair_eq v (Finset.mem_univ v)
    have hlt : u.1 < v.1 := by omega
    rw [if_pos hlt, if_pos hlt, interval_sum_sq_altWord false u v (le_of_lt hlt)] at hterm_eq
    have hbpos : 0 < betaA2 p n u v := betaA2_pos hp0 hp1 u v
    have hev2 : (v.1 - u.1 + 1) % 2 = 0 := by omega
    rw [if_pos hev2] at hterm_eq
    have hsq0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
        signVal (x i)) ^ 2 = 0 := by nlinarith
    have hfilt : Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1) = {u, v} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_pair (fun h => by subst h; omega)] at hsq0
    intro hxe
    rw [hxe] at hsq0
    cases hxv : x v <;> norm_num [hxv, signVal] at hsq0
  · intro halt
    rcases (isAlternating_iff_exists_altWord x).mp halt with ⟨b0, rfl⟩
    rw [← expectedA2_interval_sq p (altWord b0 n), ← expectedA2_interval_sq p (altWord false n),
      expectedA2_altWord, expectedA2_altWord]

/-! ### Part 2 of Theorem 3: Exact finite-block identity and minimum of `A₃(Y)` -/

/-- The positive weight `α_{u,v}` from Theorem 3(2) (0-indexed: `0 ≤ u < v < n`, `v - u ≥ 2`). -/
def alphaA3 (p : ℝ) (n : ℕ) (u v : Fin n) : ℝ :=
  ((v.1 - u.1 - 1 : ℕ) : ℝ) *
    p ^ (3 + (if 0 < u.1 then 1 else 0) + (if v.1 + 1 < n then 1 else 0)) *
    (1 - p) ^ (v.1 - u.1 - 2)

lemma alphaA3_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (u v : Fin n) (huv : 2 ≤ v.1 - u.1) :
    0 < alphaA3 p n u v := by
  unfold alphaA3
  have h1 : (0 : ℝ) < ((v.1 - u.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < v.1 - u.1 - 1 by omega)
  have hd : 0 < 1 - p := by linarith
  positivity

/-- Kernel `K₃(g) = 2 p^2 d^{g-1} + (g-1) p^3 d^{g-2} 1_{g ≥ 2}` for `g ≥ 1`. -/
def K3 (p : ℝ) (g : ℕ) : ℝ :=
  2 * p ^ 2 * (1 - p) ^ (g - 1) +
    if 2 ≤ g then ((g - 1 : ℕ) : ℝ) * p ^ 3 * (1 - p) ^ (g - 2) else 0

/-- Pair coefficient `c_{a,b} = K₃(b - a) - p^2 d^{n - 1 - a - 1} - p^2 d^{b - 1}` (0-indexed: `0 ≤ a < b < n`). -/
def cabA3 (p : ℝ) (n : ℕ) (a b : Fin n) : ℝ :=
  K3 p (b.1 - a.1) - p ^ 2 * (1 - p) ^ (n - a.1 - 2) - p ^ 2 * (1 - p) ^ (b.1 - 1)

lemma K3_diff1 (p : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    K3 p g - K3 p (g + 1) =
      p ^ 3 * (1 - p) ^ (g - 1) +
        if 2 ≤ g then ((g - 1 : ℕ) : ℝ) * p ^ 4 * (1 - p) ^ (g - 2) else 0 := by
  unfold K3
  have hg1 : 2 ≤ g + 1 := by omega
  rw [if_pos hg1]
  by_cases hg2 : 2 ≤ g
  · simp only [hg2, ↓reduceIte]
    have h1 : g + 1 - 1 = (g - 1) + 1 := by omega
    have h2 : g + 1 - 2 = (g - 2) + 1 := by omega
    have h3 : g - 1 = (g - 2) + 1 := by omega
    rw [h1, h2, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
    rw [h3, pow_succ]
    ring
  · have hg_eq : g = 1 := by omega
    subst hg_eq
    norm_num
    ring

lemma K3_diff2 (p : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    K3 p g - 2 * K3 p (g + 1) + K3 p (g + 2) =
      if 2 ≤ g then ((g - 1 : ℕ) : ℝ) * p ^ 5 * (1 - p) ^ (g - 2) else 0 := by
  have h1 := K3_diff1 p hg
  have h2 := K3_diff1 p (show 1 ≤ g + 1 by omega)
  have hcomb : K3 p g - 2 * K3 p (g + 1) + K3 p (g + 2) =
      (K3 p g - K3 p (g + 1)) - (K3 p (g + 1) - K3 p (g + 2)) := by ring
  rw [hcomb, h1, h2]
  have hg1 : 2 ≤ g + 1 := by omega
  rw [if_pos hg1]
  by_cases hg2 : 2 ≤ g
  · simp only [hg2, ↓reduceIte]
    have e1 : g + 1 - 1 = (g - 1) + 1 := by omega
    have e2 : g + 1 - 2 = (g - 2) + 1 := by omega
    have e3 : g - 1 = (g - 2) + 1 := by omega
    rw [e1, e2, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
    rw [e3, pow_succ]
    ring
  · have hg_eq : g = 1 := by omega
    subst hg_eq
    rw [if_neg (by omega)]
    norm_num
    ring

/-- **Appendix B (2D discrete second-difference inversion for `A₃`):**
For every `0 ≤ a < b < n`, `∑_{u ≤ a} ∑_{v ≥ b, v - u ≥ 2} α_{u,v} = c_{a,b}`. -/
lemma sum_alphaA3_eq (p : ℝ) {n : ℕ} (a b : Fin n) (hab : a.1 < b.1) :
    ∑ u : Fin n, ∑ v : Fin n,
      (if u.1 ≤ a.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1 then alphaA3 p n u v else 0) =
      cabA3 p n a b := by
  -- Define extended `C(u, v)` for `u, v : ℕ` with `C(0, _) = 0`, `C(_, n+1) = 0`
  -- Easier: use 1-indexed telescoping on `cExt u v = if 1 ≤ u ∧ u < v ∧ v ≤ n then cabA3 ... else 0`
  let cExt : ℕ → ℕ → ℝ := fun u v =>
    if h : 1 ≤ u ∧ u < v ∧ v ≤ n then
      K3 p (v - u) - p ^ 2 * (1 - p) ^ (n - u - 1) - p ^ 2 * (1 - p) ^ (v - 2)
    else 0
  have hcExt_eq : cExt (a.1 + 1) (b.1 + 1) = cabA3 p n a b := by
    have h : 1 ≤ a.1 + 1 ∧ a.1 + 1 < b.1 + 1 ∧ b.1 + 1 ≤ n := ⟨by omega, by omega, by omega⟩
    simp only [cExt, dif_pos h, cabA3]
    have e1 : b.1 + 1 - (a.1 + 1) = b.1 - a.1 := by omega
    have e2 : n - (a.1 + 1) - 1 = n - a.1 - 2 := by omega
    have e3 : b.1 + 1 - 2 = b.1 - 1 := by omega
    rw [e1, e2, e3]
  have hdiff : ∀ u v : ℕ, 1 ≤ u → u < v → v ≤ n →
      cExt u v - cExt (u - 1) v - cExt u (v + 1) + cExt (u - 1) (v + 1) =
        if 2 ≤ v - u then
          ((v - u - 1 : ℕ) : ℝ) *
            p ^ (3 + (if 1 < u then 1 else 0) + (if v < n then 1 else 0)) *
            (1 - p) ^ (v - u - 2)
        else 0 := by
    intro u v hu huv hvn
    have hg1 : 1 ≤ v - u := by omega
    by_cases hu1 : u = 1
    · subst hu1
      have h0v : cExt 0 v = 0 := by simp [cExt]
      have h0v1 : cExt 0 (v + 1) = 0 := by simp [cExt]
      rw [show (1 : ℕ) - 1 = 0 by rfl, h0v, h0v1, sub_zero, add_zero]
      have h1v : cExt 1 v = K3 p (v - 1) - p ^ 2 * (1 - p) ^ (n - 2) - p ^ 2 * (1 - p) ^ (v - 2) := by
        have h : 1 ≤ 1 ∧ 1 < v ∧ v ≤ n := ⟨le_rfl, huv, hvn⟩
        simp only [cExt, dif_pos h]
        have e : n - 1 - 1 = n - 2 := by omega
        rw [e]
      by_cases hvn' : v < n
      · have h1v1 : cExt 1 (v + 1) =
            K3 p (v - 1 + 1) - p ^ 2 * (1 - p) ^ (n - 2) - p ^ 2 * (1 - p) ^ (v - 1) := by
          have h : 1 ≤ 1 ∧ 1 < v + 1 ∧ v + 1 ≤ n := ⟨le_rfl, by omega, by omega⟩
          simp only [cExt, dif_pos h]
          have e1 : v + 1 - 1 = v - 1 + 1 := by omega
          have e2 : n - 1 - 1 = n - 2 := by omega
          have e3 : v + 1 - 2 = v - 1 := by omega
          rw [e1, e2, e3]
        rw [h1v, h1v1]
        have hd1 := K3_diff1 p (show 1 ≤ v - 1 by omega)
        have hexp : v - 1 = (v - 2) + 1 := by omega
        have hsub :
            (K3 p (v - 1) - p ^ 2 * (1 - p) ^ (n - 2) - p ^ 2 * (1 - p) ^ (v - 2)) -
            (K3 p (v - 1 + 1) - p ^ 2 * (1 - p) ^ (n - 2) - p ^ 2 * (1 - p) ^ (v - 1)) =
            (K3 p (v - 1) - K3 p (v - 1 + 1)) - p ^ 3 * (1 - p) ^ (v - 2) := by
          rw [hexp, pow_succ]; ring
        rw [hsub, hd1]
        have he1 : v - 1 - 1 = v - 2 := by omega
        rw [he1]
        simp only [lt_irrefl, ↓reduceIte, hvn']
        by_cases hg2 : 2 ≤ v - 1
        · simp only [hg2, ↓reduceIte]; ring
        · simp only [hg2, ↓reduceIte]; ring
      · have hveq : v = n := by omega
        subst v
        have h1n1 : cExt 1 (n + 1) = 0 := by simp [cExt]
        rw [h1v, h1n1, sub_zero]
        unfold K3
        simp only [lt_irrefl, ↓reduceIte]
        by_cases hg2 : 2 ≤ n - 1
        · simp only [hg2, ↓reduceIte]
          have he : n - 1 - 1 = n - 2 := by omega
          rw [he]; ring
        · simp only [hg2, ↓reduceIte]
          have hn2 : n = 2 := by omega
          subst hn2; norm_num; ring
    · have hu_gt : 1 < u := by omega
      have h_uv : cExt u v = K3 p (v - u) - p ^ 2 * (1 - p) ^ (n - u - 1) - p ^ 2 * (1 - p) ^ (v - 2) := by
        have h : 1 ≤ u ∧ u < v ∧ v ≤ n := ⟨hu, huv, hvn⟩
        simp only [cExt, dif_pos h]
      have h_u1v : cExt (u - 1) v =
          K3 p (v - u + 1) - p ^ 2 * (1 - p) ^ (n - u) - p ^ 2 * (1 - p) ^ (v - 2) := by
        have h : 1 ≤ u - 1 ∧ u - 1 < v ∧ v ≤ n := ⟨by omega, by omega, hvn⟩
        simp only [cExt, dif_pos h]
        have e1 : v - (u - 1) = v - u + 1 := by omega
        have e2 : n - (u - 1) - 1 = n - u := by omega
        rw [e1, e2]
      by_cases hvn' : v < n
      · have h_uv1 : cExt u (v + 1) =
            K3 p (v - u + 1) - p ^ 2 * (1 - p) ^ (n - u - 1) - p ^ 2 * (1 - p) ^ (v - 1) := by
          have h : 1 ≤ u ∧ u < v + 1 ∧ v + 1 ≤ n := ⟨hu, by omega, by omega⟩
          simp only [cExt, dif_pos h]
          have e1 : v + 1 - u = v - u + 1 := by omega
          have e2 : v + 1 - 2 = v - 1 := by omega
          rw [e1, e2]
        have h_u1v1 : cExt (u - 1) (v + 1) =
            K3 p (v - u + 2) - p ^ 2 * (1 - p) ^ (n - u) - p ^ 2 * (1 - p) ^ (v - 1) := by
          have h : 1 ≤ u - 1 ∧ u - 1 < v + 1 ∧ v + 1 ≤ n := ⟨by omega, by omega, by omega⟩
          simp only [cExt, dif_pos h]
          have e1 : v + 1 - (u - 1) = v - u + 2 := by omega
          have e2 : n - (u - 1) - 1 = n - u := by omega
          have e3 : v + 1 - 2 = v - 1 := by omega
          rw [e1, e2, e3]
        rw [h_uv, h_u1v, h_uv1, h_u1v1]
        have hcomb :
            (K3 p (v - u) - p ^ 2 * (1 - p) ^ (n - u - 1) - p ^ 2 * (1 - p) ^ (v - 2)) -
            (K3 p (v - u + 1) - p ^ 2 * (1 - p) ^ (n - u) - p ^ 2 * (1 - p) ^ (v - 2)) -
            (K3 p (v - u + 1) - p ^ 2 * (1 - p) ^ (n - u - 1) - p ^ 2 * (1 - p) ^ (v - 1)) +
            (K3 p (v - u + 2) - p ^ 2 * (1 - p) ^ (n - u) - p ^ 2 * (1 - p) ^ (v - 1)) =
            K3 p (v - u) - 2 * K3 p (v - u + 1) + K3 p (v - u + 2) := by ring
        rw [hcomb, K3_diff2 p hg1]
        simp only [hu_gt, hvn', ↓reduceIte]
      · have hveq : v = n := by omega
        subst v
        have h_uv1 : cExt u (n + 1) = 0 := by simp [cExt]
        have h_u1v1 : cExt (u - 1) (n + 1) = 0 := by simp [cExt]
        rw [h_uv, h_u1v, h_uv1, h_u1v1, sub_zero, add_zero]
        have hd1 := K3_diff1 p hg1
        have hpow : (1 - p) ^ (n - u) = (1 - p) ^ (n - u - 1) * (1 - p) := by
          rw [← pow_succ]; congr 1; omega
        have hcomb :
            (K3 p (n - u) - p ^ 2 * (1 - p) ^ (n - u - 1) - p ^ 2 * (1 - p) ^ (n - 2)) -
            (K3 p (n - u + 1) - p ^ 2 * (1 - p) ^ (n - u) - p ^ 2 * (1 - p) ^ (n - 2)) =
            (K3 p (n - u) - K3 p (n - u + 1)) - p ^ 3 * (1 - p) ^ (n - u - 1) := by
          rw [hpow]; ring
        rw [hcomb, hd1]
        simp only [hu_gt, lt_irrefl, ↓reduceIte]
        by_cases hg2 : 2 ≤ n - u
        · simp only [hg2, ↓reduceIte]; ring
        · simp only [hg2, ↓reduceIte]; ring
  -- Now telescope ∑_{u=1}^{a+1} ∑_{v=b+1}^n (cExt u v - cExt (u-1) v - cExt u (v+1) + cExt (u-1) (v+1))
  have htel :
      ∑ u ∈ Finset.Icc 1 (a.1 + 1), ∑ v ∈ Finset.Icc (b.1 + 1) n,
        (cExt u v - cExt (u - 1) v - cExt u (v + 1) + cExt (u - 1) (v + 1)) =
      cExt (a.1 + 1) (b.1 + 1) := by
    have hinner : ∀ u ∈ Finset.Icc 1 (a.1 + 1),
        ∑ v ∈ Finset.Icc (b.1 + 1) n,
          (cExt u v - cExt (u - 1) v - cExt u (v + 1) + cExt (u - 1) (v + 1)) =
        (cExt u (b.1 + 1) - cExt (u - 1) (b.1 + 1)) -
        (cExt u (n + 1) - cExt (u - 1) (n + 1)) := by
      intro u _
      let g : ℕ → ℝ := fun v => cExt u v - cExt (u - 1) v
      have hrewrite : ∀ v, cExt u v - cExt (u - 1) v - cExt u (v + 1) + cExt (u - 1) (v + 1) =
          g v - g (v + 1) := fun v => by simp [g]; ring
      simp_rw [hrewrite]
      -- Standard telescoping of ∑_{v=L}^R (g v - g (v+1)) = g L - g (R+1)
      have htel_v : ∀ L R : ℕ, L ≤ R →
          ∑ v ∈ Finset.Icc L R, (g v - g (v + 1)) = g L - g (R + 1) := by
        intro L R hLR
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLR
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep : Finset.Icc L (L + (d + 1)) = insert (L + d + 1) (Finset.Icc L (L + d)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hstep, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)]
          have hidx : L + (d + 1) + 1 = L + d + 1 + 1 := by omega
          rw [hidx]; ring
      exact htel_v (b.1 + 1) n (by omega)
    rw [Finset.sum_congr rfl hinner]
    have h0n : ∀ u, cExt u (n + 1) = 0 := fun u => by simp [cExt]
    simp_rw [h0n, sub_zero]
    -- Outer telescoping in u ∈ Icc 1 (a+1)
    have htel_u : ∀ M : ℕ,
        ∑ u ∈ Finset.Icc 1 (M + 1), (cExt u (b.1 + 1) - cExt (u - 1) (b.1 + 1)) =
          cExt (M + 1) (b.1 + 1) - cExt 0 (b.1 + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have hsub : M + 1 + 1 - 1 = M + 1 := by omega
        rw [hsub]
        ring
    rw [htel_u a.1]
    have h0b : cExt 0 (b.1 + 1) = 0 := by simp [cExt]
    rw [h0b, sub_zero]
  rw [← hcExt_eq, ← htel]
  -- Match the 0-indexed Fin n sum with the 1-indexed Icc sum
  trans (∑ u : Fin n, if u.1 ≤ a.1 then
      ∑ v : Fin n, if b.1 ≤ v.1 then
        (if 2 ≤ v.1 - u.1 then alphaA3 p n u v else 0) else 0 else 0)
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu : u.1 ≤ a.1
    · rw [if_pos hu]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hv : b.1 ≤ v.1 <;> by_cases h2 : 2 ≤ v.1 - u.1 <;> simp [hu, hv, h2]
    · rw [if_neg hu]
      refine Finset.sum_eq_zero (fun v _ => by simp [hu])
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => u.1 + 1) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro u₁ _ u₂ _ h; exact Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by dsimp only; omega⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun v _ => v.1 + 1) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro v₁ _ v₂ _ h; exact Fin.ext (by omega)
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [hdiff (u.1 + 1) (v.1 + 1) (by omega) (by omega) (by omega)]
        have hsub : v.1 + 1 - (u.1 + 1) = v.1 - u.1 := by omega
        rw [hsub]
        unfold alphaA3
        have h1 : (1 < u.1 + 1) ↔ (0 < u.1) := by omega
        by_cases h2 : 2 ≤ v.1 - u.1
        · rw [if_pos h2, if_pos h2]; simp only [h1]
        · rw [if_neg h2, if_neg h2]

/-- Expected number of consecutive triples (regardless of bit equality) equals `𝔼[(|Y| - 2)_+]`. -/
lemma sum_prob_consecTriple_eq (p : ℝ) (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if i.1 < j.1 ∧ j.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) else 0) =
    expectedLenSubTwo p n := by
  -- Use A3 on the all-false word: every consecutive triple is equal, and A3(0^m) = (m - 2)_+
  have hA3_const : ∀ (m : ℕ), A3 (List.replicate m false) = m - 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m =>
          have hstep : A3 (List.replicate (m + 3) false) = 1 + A3 (List.replicate (m + 2) false) := rfl
          rw [hstep, ih]
          omega
  have hmask_const : ∀ D : Fin n → Bool,
      applyMask (fun _ : Fin n => false) D =
        List.replicate (Finset.univ.filter (fun i : Fin n => D i = true)).card false := by
    intro D
    refine List.eq_replicate_iff.mpr ⟨length_applyMask _ D, ?_⟩
    intro b hb
    unfold applyMask at hb
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    rfl
  unfold expectedLenSubTwo
  have h1 : (∑ D : Fin n → Bool, maskWeight p D *
      (((Finset.univ.filter (fun i : Fin n => D i = true)).card - 2 : ℕ) : ℝ)) =
      expectedA3 p (fun _ : Fin n => false) := by
    unfold expectedA3
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [hmask_const D, hA3_const]
  rw [h1]
  symm
  unfold expectedA3
  simp only [A3_eq_sum_triples, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : i.1 < j.1 ∧ j.1 < k.1
  · rw [if_pos h]
    have := prob_consecTriple p i j k h.1 h.2
    simpa [mul_ite] using this
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun D _ => ?_)
    have hnot : ¬ consecTripleInd D i j k := fun hc => h ⟨hc.1, hc.2.1⟩
    simp [hnot]

/-- Exact finite-block quadratic coefficient `cabA3` equals the sum over the 3 index roles. -/
lemma cabA3_eq_sum_roles (p : ℝ) {n : ℕ} (a b : Fin n) (hab : a.1 < b.1) :
    (∑ k : Fin n, if b.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - a.1 - 2) else 0) +
    (∑ i : Fin n, if i.1 < a.1 then p ^ 3 * (1 - p) ^ (b.1 - i.1 - 2) else 0) +
    (∑ j : Fin n, if a.1 < j.1 ∧ j.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - a.1 - 2) else 0) =
    cabA3 p n a b := by
  set d := 1 - p
  have hgeom : ∀ (M : ℕ), ∑ t ∈ Finset.range M, p * d ^ t = 1 - d ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      change 1 - d ^ M + p * d ^ M = 1 - d ^ M * d
      have : p = 1 - d := by ring
      rw [this]; ring
  -- Term 1: ∑_{k > b} p^3 d^{k - a - 2} = p^2 d^{b - a - 1} - p^2 d^{n - a - 2}
  have hT1 : (∑ k : Fin n, if b.1 < k.1 then p ^ 3 * d ^ (k.1 - a.1 - 2) else 0) =
      p ^ 2 * d ^ (b.1 - a.1 - 1) - p ^ 2 * d ^ (n - a.1 - 2) := by
    rw [← Finset.sum_filter]
    have hbij :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => b.1 < k.1), p ^ 3 * d ^ (k.1 - a.1 - 2)) =
        p ^ 2 * d ^ (b.1 - a.1 - 1) * ∑ t ∈ Finset.range (n - 1 - b.1), p * d ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k.1 - b.1 - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro t ht
        have ht' : t < n - 1 - b.1 := Finset.mem_range.mp ht
        exact ⟨⟨b.1 + 1 + t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hexp : k.1 - a.1 - 2 = (b.1 - a.1 - 1) + (k.1 - b.1 - 1) := by omega
        rw [hexp, pow_add]; ring
    rw [hbij, hgeom]
    have hexp : (b.1 - a.1 - 1) + (n - 1 - b.1) = n - a.1 - 2 := by omega
    rw [mul_sub, mul_one, mul_assoc, ← pow_add, hexp]
  -- Term 2: ∑_{i < a} p^3 d^{b - i - 2} = p^2 d^{b - a - 1} - p^2 d^{b - 1}
  have hT2 : (∑ i : Fin n, if i.1 < a.1 then p ^ 3 * d ^ (b.1 - i.1 - 2) else 0) =
      p ^ 2 * d ^ (b.1 - a.1 - 1) - p ^ 2 * d ^ (b.1 - 1) := by
    rw [← Finset.sum_filter]
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < a.1), p ^ 3 * d ^ (b.1 - i.1 - 2)) =
        p ^ 2 * d ^ (b.1 - a.1 - 1) * ∑ t ∈ Finset.range a.1, p * d ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => a.1 - 1 - i.1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro t ht
        have ht' : t < a.1 := Finset.mem_range.mp ht
        exact ⟨⟨a.1 - 1 - t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hexp : b.1 - i.1 - 2 = (b.1 - a.1 - 1) + (a.1 - 1 - i.1) := by omega
        rw [hexp, pow_add]; ring
    rw [hbij, hgeom]
    have hexp : (b.1 - a.1 - 1) + a.1 = b.1 - 1 := by omega
    rw [mul_sub, mul_one, mul_assoc, ← pow_add, hexp]
  -- Term 3: ∑_{a < j < b} p^3 d^{b - a - 2} = (b - a - 1) p^3 d^{b - a - 2}
  have hT3 : (∑ j : Fin n, if a.1 < j.1 ∧ j.1 < b.1 then p ^ 3 * d ^ (b.1 - a.1 - 2) else 0) =
      if 2 ≤ b.1 - a.1 then ((b.1 - a.1 - 1 : ℕ) : ℝ) * p ^ 3 * d ^ (b.1 - a.1 - 2) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin n => a.1 < j.1 ∧ j.1 < b.1)).card = b.1 - a.1 - 1 := by
      have hbij : (Finset.univ.filter (fun j : Fin n => a.1 < j.1 ∧ j.1 < b.1)).card =
          (Finset.Ioo a.1 b.1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ioo.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
          exact ⟨⟨m, lt_trans h2 b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
    rw [hcard]
    by_cases h2 : 2 ≤ b.1 - a.1
    · rw [if_pos h2]; ring
    · have h0 : b.1 - a.1 - 1 = 0 := by omega
      rw [if_neg h2, h0]; simp
  rw [hT1, hT2, hT3]
  unfold cabA3 K3
  ring

/-- **Theorem 3, Part 2 (exact finite-block identity (405)):**
`𝔼[A₃(Y(p)) | X^n = x] = (1/4) 𝔼[(|Y(p)| - 2)_+] + (1/8) ∑_{v - u ≥ 2} α_{u,v} [(∑_{i=u}^v s_i)^2 - (v - u + 1)]`. -/
theorem thm_run_extrema_A3_identity (p : ℝ) {n : ℕ} (x : Word n) :
    expectedA3 p x =
      (1 / 4 : ℝ) * expectedLenSubTwo p n +
      (1 / 8 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        if 2 ≤ v.1 - u.1 then
          alphaA3 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
              ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0 := by
  -- Step 1: expand expectedA3 via prob_consecTriple and eq_indicator_triple
  have hexp : expectedA3 p x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i.1 < j.1 ∧ j.1 < k.1 then
          p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) *
            ((1 + signVal (x i) * signVal (x j) + signVal (x j) * signVal (x k) +
              signVal (x i) * signVal (x k)) / 4)
        else 0 := by
    unfold expectedA3
    simp only [A3_eq_sum_triples, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : i.1 < j.1 ∧ j.1 < k.1
    · rw [if_pos h, ← eq_indicator_triple (x i) (x j) (x k)]
      by_cases hxeq : x i = x j ∧ x j = x k
      · simp only [hxeq, ↓reduceIte, mul_one, and_true]
        simpa [mul_ite] using prob_consecTriple p i j k h.1 h.2
      · simp [hxeq]
    · rw [if_neg h]
      refine Finset.sum_eq_zero (fun D _ => ?_)
      have hnot : ¬ consecTripleInd D i j k := fun hc => h ⟨hc.1, hc.2.1⟩
      simp [hnot]
  rw [hexp]
  -- Split into constant term (1/4) E[(|Y|-2)_+] and quadratic term (1/4) ∑_{a < b} c_{a,b} s_a s_b
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i.1 < j.1 ∧ j.1 < k.1 then
          p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) *
            ((1 + signVal (x i) * signVal (x j) + signVal (x j) * signVal (x k) +
              signVal (x i) * signVal (x k)) / 4)
        else 0) =
      (1 / 4 : ℝ) * expectedLenSubTwo p n +
      (1 / 4 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if a.1 < b.1 then cabA3 p n a b * (signVal (x a) * signVal (x b)) else 0 := by
    rw [← sum_prob_consecTriple_eq p n]
    -- Expand cabA3 using cabA3_eq_sum_roles
    have hquad :
        (∑ a : Fin n, ∑ b : Fin n,
          if a.1 < b.1 then cabA3 p n a b * (signVal (x a) * signVal (x b)) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i.1 < j.1 ∧ j.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) * (signVal (x i) * signVal (x j)) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i.1 < j.1 ∧ j.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) * (signVal (x j) * signVal (x k)) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i.1 < j.1 ∧ j.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) * (signVal (x i) * signVal (x k)) else 0) := by
      have h1 : ∀ a b : Fin n,
          (if a.1 < b.1 then cabA3 p n a b * (signVal (x a) * signVal (x b)) else 0) =
          (∑ k : Fin n, if a.1 < b.1 ∧ b.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - a.1 - 2) * (signVal (x a) * signVal (x b)) else 0) +
          (∑ i : Fin n, if i.1 < a.1 ∧ a.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - i.1 - 2) * (signVal (x a) * signVal (x b)) else 0) +
          (∑ j : Fin n, if a.1 < j.1 ∧ j.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - a.1 - 2) * (signVal (x a) * signVal (x b)) else 0) := by
        intro a b
        by_cases hab : a.1 < b.1
        · rw [if_pos hab, ← cabA3_eq_sum_roles p a b hab, add_mul, add_mul,
            Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl (fun k _ => by by_cases h : b.1 < k.1 <;> simp [hab, h])
            · refine Finset.sum_congr rfl (fun i _ => by by_cases h : i.1 < a.1 <;> simp [hab, h])
          · refine Finset.sum_congr rfl (fun j _ => by by_cases h : a.1 < j.1 ∧ j.1 < b.1 <;> simp [h])
        · rw [if_neg hab]
          have z1 : (∑ k : Fin n, if a.1 < b.1 ∧ b.1 < k.1 then p ^ 3 * (1 - p) ^ (k.1 - a.1 - 2) * (signVal (x a) * signVal (x b)) else 0) = 0 := by
            simp [hab]
          have z2 : (∑ i : Fin n, if i.1 < a.1 ∧ a.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - i.1 - 2) * (signVal (x a) * signVal (x b)) else 0) = 0 := by
            simp [hab]
          have z3 : (∑ j : Fin n, if a.1 < j.1 ∧ j.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - a.1 - 2) * (signVal (x a) * signVal (x b)) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; omega
          rw [z1, z2, z3, add_zero, add_zero]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · congr 1
        -- Term 2: swap (a, b, i) to (i, a, b)
        calc ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n,
              (if i.1 < a.1 ∧ a.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - i.1 - 2) * (signVal (x a) * signVal (x b)) else 0)
            = ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n,
              (if i.1 < a.1 ∧ a.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - i.1 - 2) * (signVal (x a) * signVal (x b)) else 0) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              (if i.1 < a.1 ∧ a.1 < b.1 then p ^ 3 * (1 - p) ^ (b.1 - i.1 - 2) * (signVal (x a) * signVal (x b)) else 0) :=
              Finset.sum_comm
      · -- Term 3: swap (a, b, j) to (a, j, b)
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    rw [hquad, mul_add, mul_add]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    by_cases h : i < j ∧ j < k <;> simp [h] <;> ring
  rw [hsplit]
  congr 1
  -- Substitute sum_alphaA3_eq and swap sums
  have hinv :
      (∑ a : Fin n, ∑ b : Fin n,
        if a.1 < b.1 then cabA3 p n a b * (signVal (x a) * signVal (x b)) else 0) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        if 2 ≤ v.1 - u.1 then
          alphaA3 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
              ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0 := by
    have h1 : ∀ a b : Fin n,
        (if a.1 < b.1 then cabA3 p n a b * (signVal (x a) * signVal (x b)) else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1 then
            alphaA3 p n u v * (signVal (x a) * signVal (x b))
          else 0 := by
      intro a b
      by_cases hab : a.1 < b.1
      · rw [if_pos hab, ← sum_alphaA3_eq p a b hab, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases h : u.1 ≤ a.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1 <;> simp [hab, h]
      · rw [if_neg hab]
        symm
        refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
        simp [hab]
    simp_rw [h1]
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          (if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1
           then alphaA3 p n u v * (signVal (x a) * signVal (x b)) else 0)
        = ∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1
           then alphaA3 p n u v * (signVal (x a) * signVal (x b)) else 0) := by
          trans (∑ a : Fin n, ∑ u : Fin n, ∑ b : Fin n, ∑ v : Fin n,
            if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1
            then alphaA3 p n u v * (signVal (x a) * signVal (x b)) else 0)
          · exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          trans (∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n,
            if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1
            then alphaA3 p n u v * (signVal (x a) * signVal (x b)) else 0)
          · exact Finset.sum_comm
          trans (∑ u : Fin n, ∑ a : Fin n, ∑ v : Fin n, ∑ b : Fin n,
            if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1
            then alphaA3 p n u v * (signVal (x a) * signVal (x b)) else 0)
          · exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
          exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          if 2 ≤ v.1 - u.1 then
            alphaA3 p n u v *
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i)) ^ 2 -
                ((v.1 - u.1 + 1 : ℕ) : ℝ))
          else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases h2 : 2 ≤ v.1 - u.1
          · rw [if_pos h2, ← interval_sq_identity x u v (by omega)]
            have hpull :
                (∑ a : Fin n, ∑ b : Fin n,
                  if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 ∧ 2 ≤ v.1 - u.1
                  then alphaA3 p n u v * (signVal (x a) * signVal (x b)) else 0) =
                alphaA3 p n u v *
                  ∑ a : Fin n, ∑ b : Fin n,
                    if u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 then signVal (x a) * signVal (x b) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases h : u.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ v.1 <;> simp [h, h2]
            rw [hpull]; ring
          · rw [if_neg h2, mul_zero]
            refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
            simp [h2]
  rw [hinv]; ring

/-- Closed-form evaluation of `expectedA3` on an alternating word. -/
lemma expectedA3_altWord (p : ℝ) (b0 : Bool) (n : ℕ) :
    expectedA3 p (altWord b0 n) =
      p ^ 3 * ∑ g ∈ (Finset.Ico 4 n).filter Even,
        ((n - g : ℕ) : ℝ) * (((g / 2 - 1 : ℕ) : ℝ)) * (1 - p) ^ (g - 2) := by
  have hexp : expectedA3 p (altWord b0 n) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i.1 < j.1 ∧ j.1 < k.1 ∧ Even (j.1 - i.1) ∧ Even (k.1 - j.1) then
          p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2)
        else 0 := by
    unfold expectedA3
    simp only [A3_eq_sum_triples, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : i.1 < j.1 ∧ j.1 < k.1
    · have hxeq : (altWord b0 n i = altWord b0 n j ∧ altWord b0 n j = altWord b0 n k) ↔
          (Even (j.1 - i.1) ∧ Even (k.1 - j.1)) := by
        have hpair : ∀ u v : Fin n, u.1 < v.1 → (altWord b0 n u = altWord b0 n v ↔ Even (v.1 - u.1)) := by
          intro u v huv
          unfold altWord
          by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0 <;>
            simp [hu, hv, Nat.even_iff] <;> omega
        rw [hpair i j h.1, hpair j k h.2]
      by_cases hev : Even (j.1 - i.1) ∧ Even (k.1 - j.1)
      · rw [if_pos ⟨h.1, h.2, hev.1, hev.2⟩]
        have hxeq' : altWord b0 n i = altWord b0 n j ∧ altWord b0 n j = altWord b0 n k :=
          hxeq.mpr hev
        simp only [hxeq', and_true]
        simpa [mul_ite] using prob_consecTriple p i j k h.1 h.2
      · rw [if_neg (fun hc => hev ⟨hc.2.2.1, hc.2.2.2⟩)]
        have hxeq' : ¬ (altWord b0 n i = altWord b0 n j ∧ altWord b0 n j = altWord b0 n k) :=
          fun hc => hev (hxeq.mp hc)
        simp [hxeq']
    · rw [if_neg (fun hc => h ⟨hc.1, hc.2.1⟩)]
      refine Finset.sum_eq_zero (fun D _ => ?_)
      have hnot : ¬ consecTripleInd D i j k := fun hc => h ⟨hc.1, hc.2.1⟩
      simp [hnot]
  rw [hexp]
  -- Swap j and k so we sum over (i, k) first, then j between i and k
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i.1 < j.1 ∧ j.1 < k.1 ∧ Even (j.1 - i.1) ∧ Even (k.1 - j.1) then
          p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2) else 0) =
      ∑ i : Fin n, ∑ k : Fin n,
        if i.1 + 4 ≤ k.1 ∧ Even (k.1 - i.1) then
          (((k.1 - i.1) / 2 - 1 : ℕ) : ℝ) * (p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2))
        else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hik : i.1 + 4 ≤ k.1 ∧ Even (k.1 - i.1)
    · rw [if_pos hik]
      congr 1
      have hcard : (Finset.univ.filter (fun j : Fin n =>
          i.1 < j.1 ∧ j.1 < k.1 ∧ Even (j.1 - i.1) ∧ Even (k.1 - j.1))).card =
          (k.1 - i.1) / 2 - 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin n =>
            i.1 < j.1 ∧ j.1 < k.1 ∧ Even (j.1 - i.1) ∧ Even (k.1 - j.1))).card =
            (Finset.range ((k.1 - i.1) / 2 - 1)).card := by
          refine Finset.card_bij (fun j _ => (j.1 - i.1) / 2 - 1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hj.2.2.1 with ⟨m, hm⟩
            rcases hik.2 with ⟨M, hM⟩
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            rcases hj₁.2.2.1 with ⟨m₁, hm₁⟩
            rcases hj₂.2.2.1 with ⟨m₂, hm₂⟩
            exact Fin.ext (by omega)
          · intro t ht
            have ht' : t < (k.1 - i.1) / 2 - 1 := Finset.mem_range.mp ht
            rcases hik.2 with ⟨M, hM⟩
            refine ⟨⟨i.1 + 2 * (t + 1), by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by omega, by omega, ⟨t + 1, by omega⟩, ⟨M - (t + 1), by omega⟩⟩
        rw [hbij, Finset.card_range]
      rw [hcard]
    · rw [if_neg hik]
      have hemp : Finset.univ.filter (fun j : Fin n =>
          i.1 < j.1 ∧ j.1 < k.1 ∧ Even (j.1 - i.1) ∧ Even (k.1 - j.1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ ⟨h1, h2, ⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
        apply hik
        exact ⟨by omega, ⟨m₁ + m₂, by omega⟩⟩
      rw [hemp]; simp
  rw [hswap, Finset.mul_sum]
  -- Group (i, k) by gap g = k - i ∈ (Ico 4 n).filter Even
  have hgroup :
      (∑ i : Fin n, ∑ k : Fin n,
        if i.1 + 4 ≤ k.1 ∧ Even (k.1 - i.1) then
          (((k.1 - i.1) / 2 - 1 : ℕ) : ℝ) * (p ^ 3 * (1 - p) ^ (k.1 - i.1 - 2)) else 0) =
      ∑ g ∈ (Finset.Ico 4 n).filter Even,
        ∑ i : Fin n, if i.1 + g < n then
          (((g / 2 - 1 : ℕ) : ℝ)) * (p ^ 3 * (1 - p) ^ (g - 2)) else 0 := by
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_filter (s := Finset.univ), ← Finset.sum_filter (s := (Finset.Ico 4 n).filter Even)]
    refine Finset.sum_bij (fun k _ => k.1 - i.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, hk.2⟩, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact Fin.ext (by omega)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_Ico] at hg
      refine ⟨⟨i.1 + g, hg.2⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by simpa [Nat.add_sub_cancel_left] using hg.1.2⟩
    · intro k _; rfl
  rw [hgroup]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  simp only [Finset.mem_filter, Finset.mem_Ico] at hg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin n => i.1 + g < n)).card = n - g := by
    have hbij : (Finset.univ.filter (fun i : Fin n => i.1 + g < n)).card =
        (Finset.range (n - g)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < n - g := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]; ring

/-- Length-4 and length-6 zero-sum rigidity for `n ≥ 7`: if every interval of length 4 or 6
has sum 0, then `x` is alternating. -/
private lemma alternating_of_zero_window_sums {n : ℕ} (hn : 7 ≤ n) (x : Word n)
    (h4 : ∀ k : ℕ, (hk : k + 3 < n) →
      signVal (x ⟨k, by omega⟩) + signVal (x ⟨k + 1, by omega⟩) +
      signVal (x ⟨k + 2, by omega⟩) + signVal (x ⟨k + 3, hk⟩) = 0)
    (h6 : ∀ k : ℕ, (hk : k + 5 < n) →
      signVal (x ⟨k, by omega⟩) + signVal (x ⟨k + 1, by omega⟩) +
      signVal (x ⟨k + 2, by omega⟩) + signVal (x ⟨k + 3, by omega⟩) +
      signVal (x ⟨k + 4, by omega⟩) + signVal (x ⟨k + 5, hk⟩) = 0) :
    isAlternating x := by
  have hper : ∀ i : ℕ, (hi : i + 4 < n) → x ⟨i + 4, hi⟩ = x ⟨i, by omega⟩ := by
    intro i hi
    have e1 := h4 i (by omega)
    have e2 := h4 (i + 1) (by omega)
    have hseq : signVal (x ⟨i + 4, hi⟩) = signVal (x ⟨i, by omega⟩) := by linarith
    cases h1 : x ⟨i + 4, hi⟩ <;> cases h2 : x ⟨i, by omega⟩
    · rfl
    · rw [h1, h2] at hseq; norm_num [signVal] at hseq
    · rw [h1, h2] at hseq; norm_num [signVal] at hseq
    · rfl
  have h04 : x ⟨4, by omega⟩ = x ⟨0, by omega⟩ := hper 0 (by omega)
  have h15 : x ⟨5, by omega⟩ = x ⟨1, by omega⟩ := hper 1 (by omega)
  have h26 : x ⟨6, by omega⟩ = x ⟨2, by omega⟩ := hper 2 (by omega)
  have e40 := h4 0 (by omega)
  have e41 := h4 1 (by omega)
  have e60 := h6 0 (by omega)
  have e61 := h6 1 (by omega)
  have h01 : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := by
    have hs : signVal (x ⟨0, by omega⟩) + signVal (x ⟨1, by omega⟩) = 0 := by
      rw [← h04, ← h15]; linarith
    cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩ <;> simp_all [signVal]
  have h12 : x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ := by
    have hs : signVal (x ⟨1, by omega⟩) + signVal (x ⟨2, by omega⟩) = 0 := by
      rw [← h15, ← h26]; linarith
    cases h1 : x ⟨1, by omega⟩ <;> cases h2 : x ⟨2, by omega⟩ <;> simp_all [signVal]
  have h23 : x ⟨2, by omega⟩ ≠ x ⟨3, by omega⟩ := by
    have hs01 : signVal (x ⟨0, by omega⟩) + signVal (x ⟨1, by omega⟩) = 0 := by
      cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩ <;> simp_all [signVal]
    have hs23 : signVal (x ⟨2, by omega⟩) + signVal (x ⟨3, by omega⟩) = 0 := by linarith
    cases h2 : x ⟨2, by omega⟩ <;> cases h3 : x ⟨3, by omega⟩ <;> simp_all [signVal]
  have h30 : x ⟨3, by omega⟩ ≠ x ⟨0, by omega⟩ := by
    cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩ <;>
      cases h2 : x ⟨2, by omega⟩ <;> cases h3 : x ⟨3, by omega⟩ <;> simp_all
  have hmod : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = x ⟨k % 4, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hk4 : k < 4
      · congr 1; ext; exact (Nat.mod_eq_of_lt hk4).symm
      · have hprev := hper (k - 4) (by omega)
        have hkeq : (⟨k, hk⟩ : Fin n) = ⟨k - 4 + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hkeq, hprev, ih (k - 4) (by omega) (by omega)]
        congr 1; ext; dsimp only; omega
  intro i j hij
  have hi := hmod i.1 i.2
  have hj := hmod j.1 j.2
  rw [Fin.eta] at hi hj
  rw [hi, hj]
  have hm : i.1 % 4 = 0 ∨ i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · have hj' : j.1 % 4 = 1 := by omega
    simp only [h0, hj']; exact h01
  · have hj' : j.1 % 4 = 2 := by omega
    simp only [h1, hj']; exact h12
  · have hj' : j.1 % 4 = 3 := by omega
    simp only [h2, hj']; exact h23
  · have hj' : j.1 % 4 = 0 := by omega
    simp only [h3, hj']; exact h30

/-- **Theorem 3, Part 2 (finite-block inequality and uniqueness for `n ≥ 7`):**
For `p ∈ (0, 1)` and `n ≥ 3`, `𝔼[A₃(Y(p)) | X^n = x]` is minimized over `x ∈ {0,1}^n`
by alternating words, and uniquely by them for `n ≥ 7`. -/
theorem thm_run_extrema_A3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 3 ≤ n)
    (x : Word n) :
    expectedA3 p x ≥
      p ^ 3 * ∑ g ∈ (Finset.Ico 4 n).filter Even,
        ((n - g : ℕ) : ℝ) * (((g / 2 - 1 : ℕ) : ℝ)) * (1 - p) ^ (g - 2) ∧
    (7 ≤ n →
      (expectedA3 p x =
        p ^ 3 * ∑ g ∈ (Finset.Ico 4 n).filter Even,
          ((n - g : ℕ) : ℝ) * (((g / 2 - 1 : ℕ) : ℝ)) * (1 - p) ^ (g - 2) ↔
        isAlternating x)) := by
  rw [← expectedA3_altWord p false n]
  rw [thm_run_extrema_A3_identity p x, thm_run_extrema_A3_identity p (altWord false n)]
  have hterm_le : ∀ u v : Fin n,
      (if 2 ≤ v.1 - u.1 then
        alphaA3 p n u v *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
            signVal (altWord false n i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
      else 0) ≤
      (if 2 ≤ v.1 - u.1 then
        alphaA3 p n u v *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
            signVal (x i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
      else 0) := by
    intro u v
    by_cases h2 : 2 ≤ v.1 - u.1
    · rw [if_pos h2, if_pos h2, interval_sum_sq_altWord false u v (by omega)]
      have hge := interval_sum_sq_ge_parity x u v (by omega)
      have ha := (alphaA3_pos hp0 hp1 u v h2).le
      nlinarith
    · simp [h2]
  have hge :
      (1 / 4 : ℝ) * expectedLenSubTwo p n +
      (1 / 8 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        (if 2 ≤ v.1 - u.1 then
          alphaA3 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
              signVal (altWord false n i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0) ≤
      (1 / 4 : ℝ) * expectedLenSubTwo p n +
      (1 / 8 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        (if 2 ≤ v.1 - u.1 then
          alphaA3 p n u v *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
              signVal (x i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
        else 0) := by
    gcongr
    exact hterm_le _ _
  refine ⟨hge, fun hn7 => ⟨?_, ?_⟩⟩
  · intro heq
    have hsum_eq :
        ∑ u : Fin n, ∑ v : Fin n,
          (if 2 ≤ v.1 - u.1 then
            alphaA3 p n u v *
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
                signVal (altWord false n i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
          else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          (if 2 ≤ v.1 - u.1 then
            alphaA3 p n u v *
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
                signVal (x i)) ^ 2 - ((v.1 - u.1 + 1 : ℕ) : ℝ))
          else 0) := by linarith
    have hwin0 : ∀ u v : Fin n, 2 ≤ v.1 - u.1 → (v.1 - u.1 + 1) % 2 = 0 →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1), signVal (x i) = 0 := by
      intro u v h2 hev
      have hpair_eq :=
        (Finset.sum_eq_sum_iff_of_le (fun u' _ => Finset.sum_le_sum (fun v' _ => hterm_le u' v'))).mp
          hsum_eq u (Finset.mem_univ u)
      have hterm_eq :=
        (Finset.sum_eq_sum_iff_of_le (fun v' _ => hterm_le u v')).mp hpair_eq v (Finset.mem_univ v)
      rw [if_pos h2, if_pos h2, interval_sum_sq_altWord false u v (by omega), if_pos hev] at hterm_eq
      have hapos := alphaA3_pos hp0 hp1 u v h2
      have hsq0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => u.1 ≤ i.1 ∧ i.1 ≤ v.1),
          signVal (x i)) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    refine alternating_of_zero_window_sums hn7 x ?_ ?_
    · intro k hk
      have h := hwin0 ⟨k, by omega⟩ ⟨k + 3, hk⟩ (by simp) (by simp)
      have hfilt : Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 ≤ k + 3) =
          {⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨k + 3, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton] at h
      linarith
    · intro k hk
      have h := hwin0 ⟨k, by omega⟩ ⟨k + 5, hk⟩ (by simp) (by simp)
      have hfilt : Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 ≤ k + 5) =
          {⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩,
            ⟨k + 4, by omega⟩, ⟨k + 5, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton] at h
      linarith
  · intro halt
    rcases (isAlternating_iff_exists_altWord x).mp halt with ⟨b0, rfl⟩
    rw [← thm_run_extrema_A3_identity p (altWord b0 n),
      ← thm_run_extrema_A3_identity p (altWord false n),
      expectedA3_altWord, expectedA3_altWord]

/-! ### Asymptotic limits (401) and (421) -/

/-- **Theorem 3, Part 1 (asymptotic limit):**
`(1/n) min_x 𝔼[A₂(Y(p)) | X^n = x] → p(1-p)/(2-p)` as `n → ∞`. -/
theorem thm_run_extrema_A2_asymp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => expectedA2 p (altWord false n) / (n : ℝ))
      atTop (𝓝 (p * (1 - p) / (2 - p))) := by
  set d := 1 - p
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  have hd2_lt : d ^ 2 < 1 := by nlinarith
  have h1d2_pos : 0 < 1 - d ^ 2 := by linarith
  -- Rewrite expectedA2 (altWord false n) / n for n ≥ 1
  have hformula : ∀ n : ℕ, 1 ≤ n →
      expectedA2 p (altWord false n) / (n : ℝ) =
      p ^ 2 * d * (∑ k ∈ Finset.range ((n - 1) / 2), (d ^ 2) ^ k) -
      (p ^ 2 * d / (n : ℝ)) * (∑ k ∈ Finset.range ((n - 1) / 2), (2 * (k : ℝ) + 2) * (d ^ 2) ^ k) := by
    intro n hn
    rw [expectedA2_altWord]
    have hbij :
        ∑ j ∈ (Finset.Ico 2 n).filter Even, ((n - j : ℕ) : ℝ) * d ^ (j - 1) =
        ∑ k ∈ Finset.range ((n - 1) / 2), ((n : ℝ) - (2 * (k : ℝ) + 2)) * (d * (d ^ 2) ^ k) := by
      refine Finset.sum_bij (fun j _ => j / 2 - 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases hj.2 with ⟨m, hm⟩
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
        rcases hj₁.2 with ⟨m₁, hm₁⟩
        rcases hj₂.2 with ⟨m₂, hm₂⟩
        omega
      · intro k hk
        have hk' : k < (n - 1) / 2 := Finset.mem_range.mp hk
        refine ⟨2 * k + 2, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases hj.2 with ⟨m, hm⟩
        have hj_eq : j = 2 * (j / 2 - 1) + 2 := by omega
        have hsub_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (2 * ((j / 2 - 1 : ℕ) : ℝ) + 2) := by
          rw [Nat.cast_sub (le_of_lt hj.1.2)]
          have : (j : ℝ) = 2 * ((j / 2 - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast hj_eq
          linarith
        have hpow : d ^ (j - 1) = d * (d ^ 2) ^ (j / 2 - 1) := by
          rw [← pow_mul, ← pow_succ']
          congr 1; omega
        rw [hsub_cast, hpow]
    rw [hbij]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range ((n - 1) / 2), (n : ℝ) * (d * (d ^ 2) ^ k) =
        (n : ℝ) * d * ∑ k ∈ Finset.range ((n - 1) / 2), (d ^ 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    have h2 : ∑ k ∈ Finset.range ((n - 1) / 2), (2 * (k : ℝ) + 2) * (d * (d ^ 2) ^ k) =
        d * ∑ k ∈ Finset.range ((n - 1) / 2), (2 * (k : ℝ) + 2) * (d ^ 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, h2]
    field_simp [hn_ne]
  -- Main term tends to p^2 * d / (1 - d^2) = p * d / (2 - p)
  have hmain_lim : Tendsto (fun n : ℕ => p ^ 2 * d * ∑ k ∈ Finset.range ((n - 1) / 2), (d ^ 2) ^ k)
      atTop (𝓝 (p * d / (2 - p))) := by
    have hdiv_top : Tendsto (fun n : ℕ => (n - 1) / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; exact ⟨2 * b + 1, fun n hn => by omega⟩
    have hgeom := (hasSum_geometric_of_lt_one (by positivity) hd2_lt).tendsto_sum_nat.comp hdiv_top
    have hmul := hgeom.const_mul (p ^ 2 * d)
    have heq : p ^ 2 * d * (1 - d ^ 2)⁻¹ = p * d / (2 - p) := by
      have h2p : 2 - p ≠ 0 := by linarith
      have h1d2 : 1 - d ^ 2 = p * (2 - p) := by dsimp [d]; ring
      rw [h1d2]
      field_simp [hp0.ne', h2p]
    rwa [heq] at hmul
  -- Error term is O(1/n) → 0 since ∑ (2k + 2) (d^2)^k converges
  have herr_lim : Tendsto (fun n : ℕ =>
      (p ^ 2 * d / (n : ℝ)) * ∑ k ∈ Finset.range ((n - 1) / 2), (2 * (k : ℝ) + 2) * (d ^ 2) ^ k)
      atTop (𝓝 0) := by
    have hsum1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖d ^ 2‖ < 1 by rw [Real.norm_of_nonneg (by positivity)]; exact hd2_lt)
    have hsum0 := summable_geometric_of_lt_one (by positivity) hd2_lt
    have hsum : Summable (fun k : ℕ => (2 * (k : ℝ) + 2) * (d ^ 2) ^ k) := by
      have := (hsum1.mul_left 2).add (hsum0.mul_left 2)
      refine this.congr (fun k => by simp only [pow_one]; ring)
    have hbound : ∀ n : ℕ, 1 ≤ n →
        ‖(p ^ 2 * d / (n : ℝ)) * ∑ k ∈ Finset.range ((n - 1) / 2), (2 * (k : ℝ) + 2) * (d ^ 2) ^ k‖ ≤
        (p ^ 2 * d * ∑' k : ℕ, (2 * (k : ℝ) + 2) * (d ^ 2) ^ k) / (n : ℝ) := by
      intro n hn
      have hnonneg : 0 ≤ (p ^ 2 * d / (n : ℝ)) *
          ∑ k ∈ Finset.range ((n - 1) / 2), (2 * (k : ℝ) + 2) * (d ^ 2) ^ k :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => by positivity))
      rw [Real.norm_of_nonneg hnonneg, div_mul_eq_mul_div]
      gcongr
      exact hsum.sum_le_tsum _ (fun k _ => by positivity)
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, hbound⟩) ?_
    simpa using tendsto_const_div_atTop_nhds_zero_nat
      (p ^ 2 * d * ∑' k : ℕ, (2 * (k : ℝ) + 2) * (d ^ 2) ^ k)
  have hsub := hmain_lim.sub herr_lim
  rw [sub_zero] at hsub
  exact hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hformula n hn).symm⟩)

/-- **Theorem 3, Part 2 (asymptotic limit):**
`(1/n) min_x 𝔼[A₃(Y(p)) | X^n = x] → p(1-p)²/(2-p)²` as `n → ∞`. -/
theorem thm_run_extrema_A3_asymp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => expectedA3 p (altWord false n) / (n : ℝ))
      atTop (𝓝 (p * (1 - p) ^ 2 / (2 - p) ^ 2)) := by
  set d := 1 - p
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  have hd2_lt : d ^ 2 < 1 := by nlinarith
  have h1d2_pos : 0 < 1 - d ^ 2 := by linarith
  have hformula : ∀ n : ℕ, 1 ≤ n →
      expectedA3 p (altWord false n) / (n : ℝ) =
      p ^ 3 * d ^ 2 * (∑ k ∈ Finset.range ((n - 1) / 2 - 1), ((k : ℝ) + 1) * (d ^ 2) ^ k) -
      (p ^ 3 * d ^ 2 / (n : ℝ)) *
        (∑ k ∈ Finset.range ((n - 1) / 2 - 1), (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k) := by
    intro n hn
    rw [expectedA3_altWord]
    have hbij :
        ∑ g ∈ (Finset.Ico 4 n).filter Even,
          ((n - g : ℕ) : ℝ) * (((g / 2 - 1 : ℕ) : ℝ)) * d ^ (g - 2) =
        ∑ k ∈ Finset.range ((n - 1) / 2 - 1),
          ((n : ℝ) - (2 * (k : ℝ) + 4)) * ((k : ℝ) + 1) * (d ^ 2 * (d ^ 2) ^ k) := by
      refine Finset.sum_bij (fun g _ => g / 2 - 2) ?_ ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_Ico] at hg
        rcases hg.2 with ⟨m, hm⟩
        exact Finset.mem_range.mpr (by omega)
      · intro g₁ hg₁ g₂ hg₂ h
        simp only [Finset.mem_filter, Finset.mem_Ico] at hg₁ hg₂
        rcases hg₁.2 with ⟨m₁, hm₁⟩
        rcases hg₂.2 with ⟨m₂, hm₂⟩
        omega
      · intro k hk
        have hk' : k < (n - 1) / 2 - 1 := Finset.mem_range.mp hk
        refine ⟨2 * k + 4, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨k + 2, by omega⟩⟩
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_Ico] at hg
        rcases hg.2 with ⟨m, hm⟩
        have hg_eq : g = 2 * (g / 2 - 2) + 4 := by omega
        have hsub_cast : ((n - g : ℕ) : ℝ) = (n : ℝ) - (2 * ((g / 2 - 2 : ℕ) : ℝ) + 4) := by
          rw [Nat.cast_sub (le_of_lt hg.1.2)]
          have : (g : ℝ) = 2 * ((g / 2 - 2 : ℕ) : ℝ) + 4 := by exact_mod_cast hg_eq
          linarith
        have hmid_cast : ((g / 2 - 1 : ℕ) : ℝ) = ((g / 2 - 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show g / 2 - 1 = (g / 2 - 2) + 1 by omega)
        have hpow : d ^ (g - 2) = d ^ 2 * (d ^ 2) ^ (g / 2 - 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        rw [hsub_cast, hmid_cast, hpow]
    rw [hbij]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit :
        ∑ k ∈ Finset.range ((n - 1) / 2 - 1),
          ((n : ℝ) - (2 * (k : ℝ) + 4)) * ((k : ℝ) + 1) * (d ^ 2 * (d ^ 2) ^ k) =
        (n : ℝ) * d ^ 2 * (∑ k ∈ Finset.range ((n - 1) / 2 - 1), ((k : ℝ) + 1) * (d ^ 2) ^ k) -
        d ^ 2 * (∑ k ∈ Finset.range ((n - 1) / 2 - 1), (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit]
    field_simp [hn_ne]
  -- ∑_{k ≥ 0} (k + 1) r^k = 1 / (1 - r)^2
  have hsum_kp1 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * (d ^ 2) ^ k) (1 / (1 - d ^ 2) ^ 2) := by
    have h0 := hasSum_geometric_of_lt_one (by positivity) hd2_lt
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖d ^ 2‖ < 1 by rw [Real.norm_of_nonneg (by positivity)]; exact hd2_lt)
    have hadd := h1.add h0
    have hval : d ^ 2 / (1 - d ^ 2) ^ 2 + (1 - d ^ 2)⁻¹ = 1 / (1 - d ^ 2) ^ 2 := by
      field_simp [h1d2_pos.ne']
      ring
    rw [hval] at hadd
    exact hadd.congr_fun (fun k => by ring)
  have hmain_lim : Tendsto (fun n : ℕ =>
      p ^ 3 * d ^ 2 * ∑ k ∈ Finset.range ((n - 1) / 2 - 1), ((k : ℝ) + 1) * (d ^ 2) ^ k)
      atTop (𝓝 (p * d ^ 2 / (2 - p) ^ 2)) := by
    have hdiv_top : Tendsto (fun n : ℕ => (n - 1) / 2 - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; exact ⟨2 * b + 3, fun n hn => by omega⟩
    have hmul := (hsum_kp1.tendsto_sum_nat.comp hdiv_top).const_mul (p ^ 3 * d ^ 2)
    have heq : p ^ 3 * d ^ 2 * (1 / (1 - d ^ 2) ^ 2) = p * d ^ 2 / (2 - p) ^ 2 := by
      have h2p : 2 - p ≠ 0 := by linarith
      have h1d2 : 1 - d ^ 2 = p * (2 - p) := by dsimp [d]; ring
      rw [h1d2]
      field_simp [hp0.ne', h2p]
    rwa [heq] at hmul
  have herr_lim : Tendsto (fun n : ℕ =>
      (p ^ 3 * d ^ 2 / (n : ℝ)) *
        ∑ k ∈ Finset.range ((n - 1) / 2 - 1), (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k)
      atTop (𝓝 0) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
      (show ‖d ^ 2‖ < 1 by rw [Real.norm_of_nonneg (by positivity)]; exact hd2_lt)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖d ^ 2‖ < 1 by rw [Real.norm_of_nonneg (by positivity)]; exact hd2_lt)
    have h0 := summable_geometric_of_lt_one (by positivity) hd2_lt
    have hsum : Summable (fun k : ℕ => (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k) := by
      have := ((h2.mul_left 2).add (h1.mul_left 6)).add (h0.mul_left 4)
      refine this.congr (fun k => by simp only [pow_one]; ring)
    have hbound : ∀ n : ℕ, 1 ≤ n →
        ‖(p ^ 3 * d ^ 2 / (n : ℝ)) *
          ∑ k ∈ Finset.range ((n - 1) / 2 - 1), (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k‖ ≤
        (p ^ 3 * d ^ 2 * ∑' k : ℕ, (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k) / (n : ℝ) := by
      intro n hn
      have hnonneg : 0 ≤ (p ^ 3 * d ^ 2 / (n : ℝ)) *
          ∑ k ∈ Finset.range ((n - 1) / 2 - 1), (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => by positivity))
      rw [Real.norm_of_nonneg hnonneg, div_mul_eq_mul_div]
      gcongr
      exact hsum.sum_le_tsum _ (fun k _ => by positivity)
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, hbound⟩) ?_
    simpa using tendsto_const_div_atTop_nhds_zero_nat
      (p ^ 3 * d ^ 2 * ∑' k : ℕ, (2 * (k : ℝ) + 4) * ((k : ℝ) + 1) * (d ^ 2) ^ k)
  have hsub := hmain_lim.sub herr_lim
  rw [sub_zero] at hsub
  exact hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hformula n hn).symm⟩)

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
