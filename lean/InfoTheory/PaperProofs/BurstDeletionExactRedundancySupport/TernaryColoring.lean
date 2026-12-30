import Mathlib

/-!
# Ternary Interval-Transposition Coloring

Formalizes:
- Lemma 2 (`lem:suffix`): `suffix_transposition_action`, giving the exact 3-case action
  (turn switch, run insertion, run removal) of a suffix transposition on `(T, F, R)` together
  with the exact formulas and tight bounds for `ΔT` and `ΔF`.
- Theorem 1 (`thm:ternary`): `ternary_interval_transposition_separating`, proving that
  `chi M : (Fin m → Fin 3) → ZMod 3 × ZMod (5 * M + 9)` separates any two distinct equal-length
  ternary words of length `m ≤ M` differing by a single transposition on a contiguous interval.
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators

section TernaryDefs

/-- Transposition of `Fin 3` fixing `c` and swapping the other two letters. -/
def swapOther (c a : Fin 3) : Fin 3 :=
  if h : a = c then c else ⟨3 - c.val - a.val, by
    have hne : a.val ≠ c.val := fun heq => h (Fin.ext heq)
    omega⟩

lemma swapOther_involutive (c : Fin 3) : Function.Involutive (swapOther c) := by
  intro a
  fin_cases c <;> fin_cases a <;> decide

lemma swapOther_injective (c : Fin 3) : Function.Injective (swapOther c) :=
  (swapOther_involutive c).injective

lemma swapOther_self (c : Fin 3) : swapOther c c = c := by
  fin_cases c <;> decide

lemma swapOther_eq_self_iff (c a : Fin 3) : swapOther c a = a ↔ a = c := by
  fin_cases c <;> fin_cases a <;> decide

lemma swapOther_ne_of_ne {c a b : Fin 3} (h : a ≠ b) : swapOther c a ≠ swapOther c b :=
  fun heq => h (swapOther_injective c heq)

lemma swapOther_ne_fixed {c a : Fin 3} (h : a ≠ c) : swapOther c a ≠ c := by
  intro heq
  conv_rhs at heq => rw [← swapOther_self c]
  exact h (swapOther_injective c heq)

lemma swapOther_eq_or_eq {c a b : Fin 3} (ha : a ≠ c) (hb : b ≠ c) :
    b = a ∨ b = swapOther c a := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp_all [swapOther]

/-- An extended ternary sequence of length parameter `m` lives on paper positions
    `{-1, 0, 1, ..., m + 3}`, represented as `Fin (m + 5) → Fin 3` where paper position
    `p ∈ [-1, m + 3]` corresponds to Lean index `p + 1 ∈ [0, m + 4]`. -/
abbrev ExtSeq (m : ℕ) := Fin (m + 5) → Fin 3

/-- A valid sequence has virtual prefix `(z_{-1}, z_0) = (1, 0)` and tail
    `(z_{m+1}, z_{m+2}, z_{m+3})` a permutation of `{0, 1, 2}`. -/
def IsValidSeq {m : ℕ} (z : ExtSeq m) : Prop :=
  z ⟨0, by omega⟩ = 1 ∧
  z ⟨1, by omega⟩ = 0 ∧
  (∀ c : Fin 3,
    z ⟨m + 2, by omega⟩ = c ∨ z ⟨m + 3, by omega⟩ = c ∨ z ⟨m + 4, by omega⟩ = c)

/-- Extend a word `u : Fin m → Fin 3` by prefix `(1, 0)` and tail `(0, 1, 2)`. -/
def extWord {m : ℕ} (u : Fin m → Fin 3) : ExtSeq m :=
  fun k =>
    if h0 : k.val = 0 then 1
    else if h1 : k.val = 1 then 0
    else if h : k.val < m + 2 then u ⟨k.val - 2, by omega⟩
    else if k.val = m + 2 then 0
    else if k.val = m + 3 then 1
    else 2

lemma extWord_valid {m : ℕ} (u : Fin m → Fin 3) : IsValidSeq (extWord u) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [extWord]
  · simp [extWord]
  · intro c
    fin_cases c
    · left; simp [extWord]
    · right; left; simp [extWord]
    · right; right; simp [extWord]

/-- Apply transposition `swapOther c` to paper positions `r ≥ s` (Lean index `k ≥ s + 1`). -/
def suffixSwap {m : ℕ} (c : Fin 3) (s : ℕ) (z : ExtSeq m) : ExtSeq m :=
  fun k => if s + 1 ≤ k.val then swapOther c (z k) else z k

lemma suffixSwap_involutive {m : ℕ} (c : Fin 3) (s : ℕ) (z : ExtSeq m) :
    suffixSwap c s (suffixSwap c s z) = z := by
  funext k
  simp only [suffixSwap]
  split_ifs
  · exact swapOther_involutive c (z k)
  · rfl

lemma suffixSwap_valid {m : ℕ} (c : Fin 3) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m + 1)
    {z : ExtSeq m} (hz : IsValidSeq z) : IsValidSeq (suffixSwap c s z) := by
  rcases hz with ⟨h0, h1, htail⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [suffixSwap, show ¬ (s + 1 ≤ 0) by omega, ↓reduceIte]; exact h0
  · simp only [suffixSwap, show ¬ (s + 1 ≤ 1) by omega, ↓reduceIte]; exact h1
  · intro a
    rcases htail (swapOther c a) with h | h | h
    · left; simp only [suffixSwap, show s + 1 ≤ m + 2 by omega, ↓reduceIte, h]; exact swapOther_involutive c a
    · right; left; simp only [suffixSwap, show s + 1 ≤ m + 3 by omega, ↓reduceIte, h]; exact swapOther_involutive c a
    · right; right; simp only [suffixSwap, show s + 1 ≤ m + 4 by omega, ↓reduceIte, h]; exact swapOther_involutive c a

/-- Value of `z` at paper position `p ∈ [0, m + 3]` (Lean index `p + 1`). -/
def valAt {m : ℕ} (z : ExtSeq m) (p : ℕ) : Fin 3 :=
  if h : p + 1 < m + 5 then z ⟨p + 1, h⟩ else 0

/-- Position `p ∈ [1, m + 3]` is a run start of `z` if `z_p ≠ z_{p-1}`. -/
def isRunStart {m : ℕ} (z : ExtSeq m) (p : ℕ) : Bool :=
  if h : 1 ≤ p ∧ p ≤ m + 3 then
    decide (z ⟨p + 1, by omega⟩ ≠ z ⟨p, by omega⟩)
  else false

/-- Increasing list of run-start positions `1 ≤ p_1 < ... < p_R ≤ m + 3`. -/
def runStarts {m : ℕ} (z : ExtSeq m) : List ℕ :=
  ((List.range (m + 3)).map (· + 1)).filter (isRunStart z)

/-- Number of runs `R(z)` (number of run starts in `[1, m + 3]`). -/
def runCountExt {m : ℕ} (z : ExtSeq m) : ℕ :=
  (runStarts z).length

/-- Sequence of run letters `[r_0, r_1, r_2, ..., r_{R+1}] = [z_{-1}, z_0, z_{p_1}, ..., z_{p_R}]`. -/
def runLetters {m : ℕ} (z : ExtSeq m) : List (Fin 3) :=
  [z ⟨0, by omega⟩, z ⟨1, by omega⟩] ++ (runStarts z).map (valAt z)

/-- Turn indicator at 0-based index `idx` (paper ordinal `j = idx + 1`):
    `1` if `r_{idx+2} ≠ r_{idx}`, else `0`. -/
def turnBitAt (ls : List (Fin 3)) (idx : ℕ) : ℕ :=
  if ls.getD (idx + 2) 0 ≠ ls.getD idx 0 then 1 else 0

/-- 1-indexed turn indicator `t_j(z)` for `1 ≤ j ≤ R(z)`. -/
def turnBit {m : ℕ} (z : ExtSeq m) (j : ℕ) : ℕ :=
  if 1 ≤ j ∧ j ≤ (runStarts z).length then turnBitAt (runLetters z) (j - 1) else 0

/-- Total turn count `T(z) = ∑_{j=1}^R t_j`. -/
def TVal {m : ℕ} (z : ExtSeq m) : ℕ :=
  ∑ idx ∈ Finset.range (runStarts z).length, turnBitAt (runLetters z) idx

/-- Hybrid checksum `F(z) = 2 ∑_{j=1}^R p_j + ∑_{j=1}^R j t_j`. -/
def FVal {m : ℕ} (z : ExtSeq m) : ℕ :=
  2 * (runStarts z).sum +
    ∑ idx ∈ Finset.range (runStarts z).length, (idx + 1) * turnBitAt (runLetters z) idx

/-- The coloring `χ_M : {0, 1, 2}^m → ℤ_3 × ℤ_{5M + 9}`. -/
def chi (M : ℕ) {m : ℕ} (u : Fin m → Fin 3) : ZMod 3 × ZMod (5 * M + 9) :=
  ((TVal (extWord u) : ZMod 3), (FVal (extWord u) : ZMod (5 * M + 9)))

end TernaryDefs

section RunStartHelpers

lemma mem_runStarts_iff {m : ℕ} (z : ExtSeq m) (p : ℕ) :
    p ∈ runStarts z ↔ ∃ (h1 : 1 ≤ p) (h2 : p ≤ m + 3), z ⟨p + 1, by omega⟩ ≠ z ⟨p, by omega⟩ := by
  simp only [runStarts, List.mem_filter, List.mem_map, List.mem_range, isRunStart]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hcond⟩
    have h12 : 1 ≤ a + 1 ∧ a + 1 ≤ m + 3 := by omega
    rw [dif_pos h12] at hcond
    exact ⟨h12.1, h12.2, of_decide_eq_true hcond⟩
  · rintro ⟨h1, h2, hne⟩
    refine ⟨⟨p - 1, by omega, by omega⟩, ?_⟩
    rw [dif_pos ⟨h1, h2⟩]
    exact decide_eq_true hne

lemma pairwise_lt_range_map_succ (n : ℕ) :
    List.Pairwise (· < ·) ((List.range n).map (· + 1)) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => by omega)

lemma runStarts_pairwise_lt {m : ℕ} (z : ExtSeq m) :
    List.Pairwise (· < ·) (runStarts z) :=
  (pairwise_lt_range_map_succ (m + 3)).filter _

lemma pairwise_lt_getElem_add_le : ∀ (L : List ℕ), List.Pairwise (· < ·) L →
    ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≤ b →
      L[a] ≤ L[b] ∧ b - a ≤ L[b] - L[a]
  | [], _, a, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | x :: xs, hp, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at hp
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.sub_zero]
        cases b' with
        | zero =>
          have h0 : x < xs[0]'(by simpa using hb) := hp.1 _ (List.getElem_mem _)
          omega
        | succ b'' =>
          have ih := pairwise_lt_getElem_add_le xs hp.2 0 (b'' + 1) (by simp at hb; omega)
            (by simp at hb; omega) (Nat.zero_le _)
          have h0 : x < xs[0]'(by simp at hb; omega) := hp.1 _ (List.getElem_mem _)
          omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        have := pairwise_lt_getElem_add_le xs hp.2 a' b' (by simpa using ha) (by simpa using hb)
          (by omega)
        omega

lemma runStarts_index_le {m : ℕ} (z : ExtSeq m) (idx : ℕ) (hidx : idx < (runStarts z).length) :
    idx + 1 ≤ (runStarts z)[idx] := by
  have h0 : 0 < (runStarts z).length := by omega
  have hfirst : 1 ≤ (runStarts z)[0] := by
    have hmem : (runStarts z)[0] ∈ runStarts z := List.getElem_mem h0
    exact ((mem_runStarts_iff z _).mp hmem).1
  have hdiff := pairwise_lt_getElem_add_le (runStarts z) (runStarts_pairwise_lt z) 0 idx h0 hidx
    (Nat.zero_le _)
  simp only [Nat.sub_zero] at hdiff
  omega

lemma runStarts_le_end {m : ℕ} (z : ExtSeq m) (p : ℕ) (hp : p ∈ runStarts z) :
    p ≤ m + 3 :=
  ((mem_runStarts_iff z p).mp hp).2.1

/-- If `z` has no run starts in `(a, b]`, then `z_b = z_a`. -/
lemma extSeq_eq_of_no_runStarts {m : ℕ} (z : ExtSeq m) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m + 3)
    (hno : ∀ p, a < p → p ≤ b → p ∉ runStarts z) :
    z ⟨b + 1, by omega⟩ = z ⟨a + 1, by omega⟩ := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; rfl
    · have hab' : a ≤ b := by omega
      have hnb : b + 1 ∉ runStarts z := hno (b + 1) (by omega) le_rfl
      have heq : z ⟨b + 1 + 1, by omega⟩ = z ⟨b + 1, by omega⟩ := by
        by_contra hne
        exact hnb ((mem_runStarts_iff z (b + 1)).mpr ⟨by omega, hb, hne⟩)
      exact heq.trans (ih hab' (by omega) (fun p hp1 hp2 => hno p hp1 (by omega)))

/-- Splitting a strictly increasing list at a pivot `i` into `< i`, optional `i`, and `> i`. -/
lemma split_pairwise_lt (L : List ℕ) (hL : List.Pairwise (· < ·) L) (i : ℕ) :
    (i ∈ L → L = L.filter (· < i) ++ [i] ++ L.filter (i < ·)) ∧
    (i ∉ L → L = L.filter (· < i) ++ L.filter (i < ·)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    rcases ih hL.2 with ⟨ih_in, ih_out⟩
    constructor
    · intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hlt : xs.filter (· < i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp only [decide_eq_true_eq, not_lt]; have := hL.1 y hy; omega
        have hgt : xs.filter (i < ·) = xs := by
          rw [List.filter_eq_self]
          intro y hy; simp [hL.1 y hy]
        simp [hlt, hgt]
      · have hxlt : x < i := hL.1 i hmem
        have hxi : ¬ (i < x) := by omega
        simp only [List.filter_cons, hxlt, decide_true, ↓reduceIte, hxi, decide_false,
          Bool.false_eq_true, List.cons_append]
        congr 1
        exact ih_in hmem
    · intro hnmem
      simp only [List.mem_cons, not_or] at hnmem
      rcases hnmem with ⟨hxi, hxs⟩
      by_cases hlt : x < i
      · have hgt : ¬ (i < x) := by omega
        simp only [List.filter_cons, hlt, decide_true, ↓reduceIte, hgt, decide_false,
          Bool.false_eq_true, List.cons_append]
        congr 1
        exact ih_out hxs
      · have hgt : i < x := by omega
        have hfilt_lt : xs.filter (· < i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp; have := hL.1 y hy; omega
        have hfilt_gt : xs.filter (i < ·) = xs := by
          rw [List.filter_eq_self]
          intro y hy; simp; have := hL.1 y hy; omega
        simp [hlt, hgt, hfilt_lt, hfilt_gt]

/-- For any `i ∈ [1, m + 3]`, let `k = ((runStarts z).filter (· < i)).length`.
    Then `(runLetters z).getD (k + 1) 0 = z ⟨i, _⟩`, and if `z` is valid,
    `(runLetters z).getD k 0 ≠ z ⟨i, _⟩`. -/
lemma runLetters_at_split {m : ℕ} (z : ExtSeq m) (hz : IsValidSeq z) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ m + 3) :
    let k := ((runStarts z).filter (· < i)).length
    (runLetters z).getD (k + 1) 0 = z ⟨i, by omega⟩ ∧
    (runLetters z).getD k 0 ≠ z ⟨i, by omega⟩ := by
  intro k
  have hsplit : runStarts z = (runStarts z).filter (· < i) ++
      (if i ∈ runStarts z then [i] else []) ++ (runStarts z).filter (i < ·) := by
    have hsp := split_pairwise_lt (runStarts z) (runStarts_pairwise_lt z) i
    by_cases h : i ∈ runStarts z
    · rw [if_pos h]; exact hsp.1 h
    · rw [if_neg h, List.append_nil]; exact hsp.2 h
  let pre := (runStarts z).filter (· < i)
  have hk : k = pre.length := rfl
  have hpre_lt : ∀ p ∈ pre, p < i := fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have hpre_in : ∀ p ∈ pre, p ∈ runStarts z := fun p hp => (List.mem_filter.mp hp).1
  have hpre_pw : List.Pairwise (· < ·) pre := (runStarts_pairwise_lt z).filter _
  -- Show `z ⟨i, _⟩ = (runLetters z)[k + 1]` and `≠ (runLetters z)[k]`
  -- Case 1: `pre = []` (k = 0)
  cases hpre : pre with
  | nil =>
    have hk0 : k = 0 := by rw [hk, hpre]; rfl
    rw [hk0]
    have hno : ∀ p, 0 < p → p ≤ i - 1 → p ∉ runStarts z := by
      intro p hp1 hp2 hmem
      have : p ∈ pre := List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
      rw [hpre] at this; exact List.not_mem_nil this
    have hzi : z ⟨i, by omega⟩ = z ⟨1, by omega⟩ := by
      have := extSeq_eq_of_no_runStarts z (a := 0) (b := i - 1) (by omega) (by omega) hno
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨i, by omega⟩ := by ext; dsimp; omega
      rwa [hidx] at this
    rw [hzi]
    simp only [runLetters, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine ⟨trivial, ?_⟩
    rw [hz.1, hz.2.1]; decide
  | cons a rest =>
    -- Let `p_last` be the last element of `pre`
    have hne : pre ≠ [] := by rw [hpre]; simp
    let p_last := pre.getLast hne
    have hp_last_mem : p_last ∈ pre := List.getLast_mem hne
    have hp_last_lt : p_last < i := hpre_lt p_last hp_last_mem
    have hp_last_rs : p_last ∈ runStarts z := hpre_in p_last hp_last_mem
    have hp_last_1 : 1 ≤ p_last := ((mem_runStarts_iff z p_last).mp hp_last_rs).1
    have hp_last_le : p_last ≤ m + 3 := ((mem_runStarts_iff z p_last).mp hp_last_rs).2.1
    -- All elements of `pre` are `≤ p_last`, so there are no run starts in `(p_last, i - 1]`
    have hpre_le_last : ∀ p ∈ pre, p ≤ p_last := by
      intro p hp
      rw [List.mem_iff_getElem] at hp
      rcases hp with ⟨idx, hidx, rfl⟩
      have hlast_eq : p_last = pre[pre.length - 1]'(by rw [hpre]; simp) := List.getLast_eq_getElem hne
      rw [hlast_eq]
      by_cases heq : idx = pre.length - 1
      · subst heq; exact le_rfl
      · have := pairwise_lt_getElem_add_le pre hpre_pw idx (pre.length - 1) hidx (by rw [hpre]; simp) (by omega)
        omega
    have hno : ∀ p, p_last < p → p ≤ i - 1 → p ∉ runStarts z := by
      intro p hp1 hp2 hmem
      have : p ∈ pre := List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
      have := hpre_le_last p this
      omega
    have hzi : z ⟨i, by omega⟩ = z ⟨p_last + 1, by omega⟩ := by
      have := extSeq_eq_of_no_runStarts z (a := p_last) (b := i - 1) (by omega) (by omega) hno
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨i, by omega⟩ := by ext; dsimp; omega
      rwa [hidx] at this
    -- Also `(runLetters z)[k + 1] = valAt z p_last = z ⟨p_last + 1, _⟩`
    have hrl_prefix : (runLetters z) = [z ⟨0, by omega⟩, z ⟨1, by omega⟩] ++
        pre.map (valAt z) ++
        ((if i ∈ runStarts z then [i] else []) ++ (runStarts z).filter (i < ·)).map (valAt z) := by
      unfold runLetters
      conv_lhs => rw [hsplit, List.append_assoc, List.map_append, ← List.append_assoc]
    have hlen_pre : pre.length = k := rfl
    have hk_pos : 1 ≤ k := by rw [← hlen_pre, hpre]; simp
    have hget_k1 : (runLetters z).getD (k + 1) 0 = valAt z p_last := by
      rw [hrl_prefix, List.getD_eq_getElem?_getD]
      have hidx_lt : k + 1 < ([z ⟨0, by omega⟩, z ⟨1, by omega⟩] ++ pre.map (valAt z)).length := by
        simp [hlen_pre]
      rw [List.getElem?_append_left hidx_lt]
      simp only [List.cons_append, List.nil_append]
      have hk1 : k + 1 = (k - 1) + 2 := by omega
      rw [hk1, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_map]
      have hlast_eq : pre[k - 1]? = some p_last := by
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        exact (List.getLast_eq_getElem hne).symm
      rw [hlast_eq]; rfl
    have hval_last : valAt z p_last = z ⟨p_last + 1, by omega⟩ := by
      simp [valAt, show p_last + 1 < m + 5 by omega]
    have hfirst : (runLetters z).getD (k + 1) 0 = z ⟨i, by omega⟩ := by
      rw [hget_k1, hval_last, hzi]
    refine ⟨hfirst, ?_⟩
    -- Now prove `(runLetters z).getD k 0 ≠ z ⟨p_last + 1, _⟩`
    -- Notice `(runLetters z).getD k 0 = z ⟨p_last, _⟩`, and `p_last ∈ runStarts z` means
    -- `z ⟨p_last + 1, _⟩ ≠ z ⟨p_last, _⟩`!
    have hget_k : (runLetters z).getD k 0 = z ⟨p_last, by omega⟩ := by
      by_cases hk1 : k = 1
      · -- `pre = [p_last]`, so no run starts in `(0, p_last - 1]`
        have hno0 : ∀ p, 0 < p → p ≤ p_last - 1 → p ∉ runStarts z := by
          intro p hp1 hp2 hmem
          have hp_in : p ∈ pre := List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
          have hpre_sing : pre = [p_last] := by
            cases rest with
            | nil =>
              have : p_last = a := by simp [p_last, hpre]
              rw [hpre, this]
            | cons _ _ =>
              have : pre.length ≥ 2 := by rw [hpre]; simp
              omega
          rw [hpre_sing, List.mem_singleton] at hp_in
          omega
        have hz_pl : z ⟨p_last, by omega⟩ = z ⟨1, by omega⟩ := by
          have := extSeq_eq_of_no_runStarts z (a := 0) (b := p_last - 1) (by omega) (by omega) hno0
          have hidx : (⟨p_last - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨p_last, by omega⟩ := by
            ext; dsimp; omega
          rwa [hidx] at this
        rw [hk1, hz_pl]
        simp [runLetters]
      · -- `k ≥ 2`, let `p_prev = pre[k - 2]`
        have hk2 : 2 ≤ k := by omega
        let p_prev := pre[k - 2]'(by omega)
        have hp_prev_mem : p_prev ∈ pre := List.getElem_mem (by omega)
        have hp_prev_rs : p_prev ∈ runStarts z := hpre_in p_prev hp_prev_mem
        have hp_prev_lt : p_prev < p_last := by
          have hlast_eq : p_last = pre[k - 1]'(by omega) := List.getLast_eq_getElem hne
          rw [hlast_eq]
          have := pairwise_lt_getElem_add_le pre hpre_pw (k - 2) (k - 1) (by omega) (by omega)
            (by omega)
          omega
        have hno_mid : ∀ p, p_prev < p → p ≤ p_last - 1 → p ∉ runStarts z := by
          intro p hp1 hp2 hmem
          have hp_in : p ∈ pre := List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
          rw [List.mem_iff_getElem] at hp_in
          rcases hp_in with ⟨idx, hidx, rfl⟩
          by_cases hidx1 : idx ≤ k - 2
          · have := pairwise_lt_getElem_add_le pre hpre_pw idx (k - 2) hidx (by omega) hidx1
            omega
          · have hidx_eq : idx = k - 1 := by omega
            have hlast_eq : p_last = pre[k - 1]'(by omega) := List.getLast_eq_getElem hne
            have hget_last : pre[idx]'hidx = p_last := by
              rw [hlast_eq]; congr 1
            omega
        have hz_pl : z ⟨p_last, by omega⟩ = z ⟨p_prev + 1, by omega⟩ := by
          have := extSeq_eq_of_no_runStarts z (a := p_prev) (b := p_last - 1)
            (by omega) (by omega) hno_mid
          have hidx : (⟨p_last - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨p_last, by omega⟩ := by
            ext; dsimp; omega
          rwa [hidx] at this
        rw [hz_pl, hrl_prefix, List.getD_eq_getElem?_getD]
        have hidx_lt : k < ([z ⟨0, by omega⟩, z ⟨1, by omega⟩] ++ pre.map (valAt z)).length := by
          simp [hlen_pre]
        rw [List.getElem?_append_left hidx_lt]
        simp only [List.cons_append, List.nil_append]
        have hk_eq : k = (k - 2) + 2 := by omega
        rw [hk_eq, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_eq_getElem (by omega)]
        simp [valAt, p_prev, show p_prev + 1 < m + 5 by omega]
    rw [hget_k, hzi]
    exact ((mem_runStarts_iff z p_last).mp hp_last_rs).2.2.symm

end RunStartHelpers

section Lemma2

/-- First position `i ∈ [s, m + 3]` with `z_i ≠ c` (exists and satisfies `i ≤ m + 2`
    whenever `z` is valid and `s ≤ m + 1`). -/
lemma exists_first_moved {m : ℕ} (c : Fin 3) {s : ℕ} (hsm : s ≤ m + 1)
    {z : ExtSeq m} (hz : IsValidSeq z) :
    ∃ (i : ℕ) (_ : s ≤ i) (_ : i ≤ m + 2), z ⟨i + 1, by omega⟩ ≠ c ∧
      (∀ (r : ℕ) (_ : s ≤ r) (_ : r < i), z ⟨r + 1, by omega⟩ = c) := by
  have hex : ∃ i, s ≤ i ∧ i ≤ m + 2 ∧ ∃ h : i + 1 < m + 5, z ⟨i + 1, h⟩ ≠ c := by
    by_contra h
    push_neg at h
    have hm1 : z ⟨m + 2, by omega⟩ = c := h (m + 1) hsm (by omega) (by omega)
    have hm2 : z ⟨m + 3, by omega⟩ = c := h (m + 2) (by omega) le_rfl (by omega)
    have hother : ∃ a b : Fin 3, a ≠ c ∧ b ≠ c ∧ a ≠ b := by
      fin_cases c
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    rcases hother with ⟨a, b, hac, hbc, hab⟩
    rcases hz.2.2 a with ha | ha | ha
    · exact hac (hm1.symm.trans ha).symm
    · exact hac (hm2.symm.trans ha).symm
    · rcases hz.2.2 b with hb | hb | hb
      · exact hbc (hm1.symm.trans hb).symm
      · exact hbc (hm2.symm.trans hb).symm
      · exact hab (ha.symm.trans hb)
  classical
  let P : ℕ → Prop := fun i => s ≤ i ∧ i ≤ m + 2 ∧ ∃ h : i + 1 < m + 5, z ⟨i + 1, h⟩ ≠ c
  have hP : ∃ i, P i := hex
  let i := Nat.find hP
  have hi := Nat.find_spec hP
  refine ⟨i, hi.1, hi.2.1, hi.2.2.2, ?_⟩
  intro r hr1 hr2
  by_contra hne
  have hPr : P r := ⟨hr1, by omega, by omega, hne⟩
  exact Nat.find_min hP hr2 hPr

/-- Helper for finite case check in Lemma 2 Case 2 (insertion):
    given `A ≠ B`, `A ≠ D`, `A ≠ c`, `τ = swapOther c`, compare
    `t_j(z') + t_{j+1}(z') - t_j(z)` where `r_{j-1} = B`, `r_j = A`, `r_{j+1} = D` in `z`
    and `r'_{j-1} = B`, `r'_j = A`, `r'_{j+1} = τ(A)`, `r'_{j+2} = τ(D)` in `z'`. -/
lemma insertion_turn_delta (c A B D : Fin 3) (hAB : A ≠ B) (hAD : A ≠ D) (hAc : A ≠ c) :
    let tj_z : ℕ := if D ≠ B then 1 else 0
    let tj_z' : ℕ := if swapOther c A ≠ B then 1 else 0
    let tj1_z' : ℕ := if swapOther c D ≠ A then 1 else 0
    (tj_z' + tj1_z' = tj_z ∨ tj_z' + tj1_z' = tj_z + 2) := by
  fin_cases c <;> fin_cases A <;> fin_cases B <;> fin_cases D <;>
    simp_all [swapOther]

/-- Helper for finite case check in Lemma 2 Case 1 (turn switch):
    given `r_{j-1} = A ≠ c` and `r_{j+1} = D ≠ c`, flipping `D` to `swapOther c D`
    flips the indicator `D ≠ A`. -/
lemma turn_switch_flip (c A D : Fin 3) (hAc : A ≠ c) (hDc : D ≠ c) :
    (swapOther c D ≠ A) ↔ ¬ (D ≠ A) := by
  fin_cases c <;> fin_cases A <;> fin_cases D <;> simp_all [swapOther]

lemma getElem_of_split {L pre suf : List ℕ} {i : ℕ} (h : L = pre ++ [i] ++ suf) :
    pre.length < L.length ∧ L[pre.length]'(by rw [h]; simp) = i := by
  refine ⟨by rw [h]; simp, ?_⟩
  subst h
  simp

/-- **Lemma 2 (Action of a Suffix Transposition).**
    Exact 3-case characterization of `ΔT = T(z') - T(z)`, `ΔF = F(z') - F(z)`,
    `ΔR = R(z') - R(z)` for `z' = suffixSwap c s z`. -/
theorem suffix_transposition_action {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (c : Fin 3) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m + 1)
    {z : ExtSeq m} (hz : IsValidSeq z)
    {i : ℕ} (hi_ge : s ≤ i) (hi_le : i ≤ m + 2)
    (hi_ne : z ⟨i + 1, by omega⟩ ≠ c)
    (hi_min : ∀ (r : ℕ) (_ : s ≤ r) (_ : r < i), z ⟨r + 1, by omega⟩ = c) :
    let L := M + 3
    let z' := suffixSwap c s z
    let dT : ℤ := (TVal z' : ℤ) - (TVal z : ℤ)
    let dF : ℤ := (FVal z' : ℤ) - (FVal z : ℤ)
    let dR : ℤ := (runCountExt z' : ℤ) - (runCountExt z : ℤ)
    -- Case 1: Turn switch (`z_{i-1} = c`)
    (z ⟨i, by omega⟩ = c →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ L - 1 ∧
        i ∈ runStarts z ∧ i ∈ runStarts z' ∧
        j - 1 = ((runStarts z).filter (· < i)).length ∧
        dR = 0 ∧
        ((dT = 1 ∧ dF = j) ∨ (dT = -1 ∧ dF = -(j : ℤ)))) ∧
    -- Case 2: Run insertion (`z_{i-1} ≠ c ∧ z_i = z_{i-1}`)
    (z ⟨i, by omega⟩ ≠ c → z ⟨i + 1, by omega⟩ = z ⟨i, by omega⟩ →
      i = s ∧ i ≤ L - 2 ∧ dR = 1 ∧
      i ∉ runStarts z ∧ i ∈ runStarts z' ∧
      ∃ (j δ : ℕ), 1 ≤ j ∧ j ≤ i ∧
        j - 1 = ((runStarts z).filter (· < i)).length ∧
        (δ = 0 ∨ δ = 2) ∧
        dT = (δ : ℤ) ∧
        dF = (2 * i + j * δ +
          ∑ idx ∈ (Finset.range (runStarts z').length).filter (fun idx => j ≤ idx),
            turnBitAt (runLetters z') idx : ℤ) ∧
        (δ = 0 → 2 ≤ dF ∧ dF ≤ 2 * (L : ℤ) - 2) ∧
        (δ = 2 → 4 ≤ dF ∧ dF ≤ 4 * (L : ℤ) - 6)) ∧
    -- Case 3: Run removal (`z_{i-1} ≠ c ∧ z_i ≠ z_{i-1}`)
    (z ⟨i, by omega⟩ ≠ c → z ⟨i + 1, by omega⟩ ≠ z ⟨i, by omega⟩ →
      i = s ∧ i ≤ L - 2 ∧ dR = -1 ∧
      i ∈ runStarts z ∧ i ∉ runStarts z' ∧
      ∃ (j δ : ℕ), 1 ≤ j ∧ j ≤ i ∧
        j - 1 = ((runStarts z).filter (· < i)).length ∧
        (δ = 0 ∨ δ = 2) ∧
        dT = -(δ : ℤ) ∧
        dF = -((2 * i + j * δ +
          ∑ idx ∈ (Finset.range (runStarts z).length).filter (fun idx => j ≤ idx),
            turnBitAt (runLetters z) idx : ℕ) : ℤ) ∧
        (δ = 0 → -(2 * (L : ℤ) - 2) ≤ dF ∧ dF ≤ -2) ∧
        (δ = 2 → -(4 * (L : ℤ) - 6) ≤ dF ∧ dF ≤ -4)) := by
  intro L z' dT dF dR
  -- First, note that `z' k = z k` for `k ≤ i` (i.e. paper positions `< i`),
  -- and `z' k = swapOther c (z k)` for `k ≥ i + 1` (paper positions `≥ i`).
  have hz'_before : ∀ (k : ℕ) (hk : k < m + 5), k ≤ i → z' ⟨k, hk⟩ = z ⟨k, hk⟩ := by
    intro k hk hki
    simp only [z', suffixSwap]
    split_ifs with h
    · have hk1 : k - 1 < i := by omega
      have hge : s ≤ k - 1 := by omega
      have hval := hi_min (k - 1) hge hk1
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨k, hk⟩ := by ext; dsimp; omega
      rw [hidx] at hval
      rw [hval, swapOther_self]
    · rfl
  have hz'_from : ∀ (k : ℕ) (hk : k < m + 5), i + 1 ≤ k → z' ⟨k, hk⟩ = swapOther c (z ⟨k, hk⟩) := by
    intro k hk hki
    simp only [z', suffixSwap, show s + 1 ≤ k by omega, ↓reduceIte]
  have hfilt_lt : (runStarts z').filter (· < i) = (runStarts z).filter (· < i) := by
    simp only [runStarts, List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases hlt : p < i
    · simp only [hlt, decide_true, Bool.true_and]
      by_cases h1 : 1 ≤ p ∧ p ≤ m + 3
      · simp only [isRunStart, dif_pos h1]
        rw [hz'_before (p + 1) (by omega) (by omega), hz'_before p (by omega) (by omega)]
      · simp [isRunStart, dif_neg h1]
    · simp [hlt]
  have hfilt_gt : (runStarts z').filter (i < ·) = (runStarts z).filter (i < ·) := by
    simp only [runStarts, List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases hgt : i < p
    · simp only [hgt, decide_true, Bool.true_and]
      by_cases h1 : 1 ≤ p ∧ p ≤ m + 3
      · simp only [isRunStart, dif_pos h1]
        rw [hz'_from (p + 1) (by omega) (by omega), hz'_from p (by omega) (by omega)]
        exact decide_eq_decide.mpr ⟨fun h heq => h (congr_arg (swapOther c) heq), swapOther_ne_of_ne⟩
      · simp [isRunStart, dif_neg h1]
    · simp [hgt]
  -- Case 1: Turn switch
  have hCase1 : z ⟨i, by omega⟩ = c →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ L - 1 ∧
        i ∈ runStarts z ∧ i ∈ runStarts z' ∧
        j - 1 = ((runStarts z).filter (· < i)).length ∧
        dR = 0 ∧
        ((dT = 1 ∧ dF = j) ∨ (dT = -1 ∧ dF = -(j : ℤ))) := by
    intro hprev
    have hi_rs_z : i ∈ runStarts z :=
      (mem_runStarts_iff z i).mpr ⟨by omega, by omega, by rw [hprev]; exact hi_ne⟩
    have hi_rs_z' : i ∈ runStarts z' := by
      refine (mem_runStarts_iff z' i).mpr ⟨by omega, by omega, ?_⟩
      rw [hz'_from (i + 1) (by omega) le_rfl, hz'_before i (by omega) le_rfl, hprev]
      exact swapOther_ne_fixed hi_ne
    have hrs_eq : runStarts z' = runStarts z := by
      have h1 := (split_pairwise_lt (runStarts z') (runStarts_pairwise_lt z') i).1 hi_rs_z'
      have h2 := (split_pairwise_lt (runStarts z) (runStarts_pairwise_lt z) i).1 hi_rs_z
      rw [h1, h2, hfilt_lt, hfilt_gt]
    let pre := (runStarts z).filter (· < i)
    let suf := (runStarts z).filter (i < ·)
    let j := pre.length + 1
    have hj1 : 1 ≤ j := by omega
    have hsplit_z : runStarts z = pre ++ [i] ++ suf :=
      (split_pairwise_lt (runStarts z) (runStarts_pairwise_lt z) i).1 hi_rs_z
    have hpre_lt_rs : pre.length < (runStarts z).length := (getElem_of_split hsplit_z).1
    have hget_i_rs : (runStarts z)[pre.length]'hpre_lt_rs = i := (getElem_of_split hsplit_z).2
    have hj_le_i : j ≤ i := by
      have hle := runStarts_index_le z pre.length hpre_lt_rs
      rwa [hget_i_rs] at hle
    have hj_le_L : j ≤ L - 1 := by omega
    have hdR0 : dR = 0 := by simp [dR, runCountExt, hrs_eq]
    -- Compare `runLetters z'` and `runLetters z` entry-by-entry
    have hrl_len : (runLetters z').length = (runLetters z).length := by
      simp [runLetters, hrs_eq]
    have hrl_eq_before : ∀ idx, idx ≤ pre.length + 1 →
        (runLetters z').getD idx 0 = (runLetters z).getD idx 0 := by
      intro idx hidx
      have hsplit_z' := (split_pairwise_lt (runStarts z') (runStarts_pairwise_lt z') i).1 hi_rs_z'
      simp only [runLetters, List.getD_eq_getElem?_getD]
      cases idx with
      | zero =>
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.getD_some]
        exact hz'_before 0 (by omega) (by omega)
      | succ idx' =>
        cases idx' with
        | zero =>
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some]
          exact hz'_before 1 (by omega) (by omega)
        | succ idx'' =>
          have hlt : idx'' < pre.length := by omega
          have hp_lt : pre[idx''] < i :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hlt)).2
          have hget_z : (runStarts z)[idx'']? = some pre[idx''] := by
            rw [hsplit_z, List.append_assoc, List.getElem?_append_left hlt,
              List.getElem?_eq_getElem hlt]
          have hget_z' : (runStarts z')[idx'']? = some pre[idx''] := by
            rw [hsplit_z', hfilt_lt, List.append_assoc, List.getElem?_append_left hlt,
              List.getElem?_eq_getElem hlt]
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map,
            hget_z, hget_z', Option.map_some, Option.getD_some, valAt]
          have hbound : pre[idx''] + 1 < m + 5 := by
            have := runStarts_le_end z pre[idx''] (List.mem_filter.mp (List.getElem_mem hlt)).1
            omega
          simp only [dite_eq_left hbound]
          exact hz'_before (pre[idx''] + 1) hbound (by omega)
    have hrl_eq_from : ∀ idx, pre.length + 2 ≤ idx → idx < (runLetters z).length →
        (runLetters z').getD idx 0 = swapOther c ((runLetters z).getD idx 0) := by
      intro idx hidx hlen
      have hidx2 : idx = (idx - 2) + 2 := by omega
      have hlt_rs : idx - 2 < (runStarts z).length := by
        simp [runLetters] at hlen; omega
      have hp_ge : i ≤ (runStarts z)[idx - 2]'hlt_rs := by
        have hdiff := pairwise_lt_getElem_add_le (runStarts z) (runStarts_pairwise_lt z)
          pre.length (idx - 2) hpre_lt_rs hlt_rs (by omega)
        rw [hget_i_rs] at hdiff; omega
      have hp_le : (runStarts z)[idx - 2]'hlt_rs ≤ m + 3 :=
        runStarts_le_end z _ (List.getElem_mem hlt_rs)
      simp only [runLetters, List.getD_eq_getElem?_getD, hrs_eq]
      rw [hidx2]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_eq_getElem hlt_rs, Option.map_some, Option.getD_some, valAt,
        show (runStarts z)[idx - 2] + 1 < m + 5 by omega, ↓reduceDIte]
      exact hz'_from ((runStarts z)[idx - 2] + 1) (by omega) (by omega)
    have hrl_at_j := runLetters_at_split z hz (i := i) (by omega) (by omega)
    have hrl_j_eq : (runLetters z).getD (pre.length + 1) 0 = c := hrl_at_j.1.trans hprev
    have hrl_jm1_ne : (runLetters z).getD pre.length 0 ≠ c := by
      rw [← hprev]; exact hrl_at_j.2
    have hrl_jp1_eq : (runLetters z).getD (pre.length + 2) 0 = z ⟨i + 1, by omega⟩ := by
      have hget_i : (runStarts z)[pre.length]? = some i := by
        rw [List.getElem?_eq_getElem hpre_lt_rs, hget_i_rs]
      simp only [runLetters, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_map, hget_i, Option.map_some, Option.getD_some,
        valAt, show i + 1 < m + 5 by omega, ↓reduceDIte]
    have htb_ne : ∀ idx, idx < (runStarts z).length → idx ≠ pre.length →
        turnBitAt (runLetters z') idx = turnBitAt (runLetters z) idx := by
      intro idx hidx hne
      unfold turnBitAt
      by_cases hlt : idx < pre.length
      · rw [hrl_eq_before (idx + 2) (by omega), hrl_eq_before idx (by omega)]
      · have hgt : pre.length + 1 ≤ idx := by omega
        have hlen_rl : (runLetters z).length = (runStarts z).length + 2 := by simp [runLetters]
        rw [hrl_eq_from (idx + 2) (by omega) (by omega)]
        by_cases heq : idx = pre.length + 1
        · subst heq
          rw [hrl_eq_before (pre.length + 1) le_rfl, hrl_j_eq]
          exact if_congr ⟨fun h hc => by rw [hc, swapOther_self] at h; exact h rfl,
            fun h => swapOther_ne_fixed h⟩ rfl rfl
        · rw [hrl_eq_from idx (by omega) (by omega)]
          exact if_congr ⟨fun h heq => h (congr_arg (swapOther c) heq), swapOther_ne_of_ne⟩ rfl rfl
    have htb_flip : turnBitAt (runLetters z') pre.length + turnBitAt (runLetters z) pre.length = 1 := by
      have hlen_rl : (runLetters z).length = (runStarts z).length + 2 := by simp [runLetters]
      unfold turnBitAt
      rw [hrl_eq_from (pre.length + 2) le_rfl (by omega), hrl_eq_before pre.length (by omega),
        hrl_jp1_eq]
      have hfl := turn_switch_flip c ((runLetters z).getD pre.length 0) (z ⟨i + 1, by omega⟩)
        hrl_jm1_ne hi_ne
      by_cases h : z ⟨i + 1, by omega⟩ ≠ (runLetters z).getD pre.length 0
      · rw [if_pos h, if_neg (fun hc => hfl.mp hc h)]
      · rw [if_neg h, if_pos (hfl.mpr h)]
    have hpre_mem : pre.length ∈ Finset.range (runStarts z).length :=
      Finset.mem_range.mpr hpre_lt_rs
    have hT_diff : (TVal z' : ℤ) - (TVal z : ℤ) =
        (turnBitAt (runLetters z') pre.length : ℤ) - (turnBitAt (runLetters z) pre.length : ℤ) := by
      unfold TVal
      rw [hrs_eq, ← Finset.add_sum_erase _ _ hpre_mem, ← Finset.add_sum_erase _ _ hpre_mem]
      have hsum_eq : ∑ idx ∈ (Finset.range (runStarts z).length).erase pre.length,
          turnBitAt (runLetters z') idx =
        ∑ idx ∈ (Finset.range (runStarts z).length).erase pre.length,
          turnBitAt (runLetters z) idx := by
        refine Finset.sum_congr rfl fun idx hidx => ?_
        exact htb_ne idx (Finset.mem_range.mp (Finset.mem_of_mem_erase hidx))
          (Finset.ne_of_mem_erase hidx)
      rw [hsum_eq]; push_cast; ring
    have hF_diff : (FVal z' : ℤ) - (FVal z : ℤ) =
        (j : ℤ) * ((turnBitAt (runLetters z') pre.length : ℤ) -
          (turnBitAt (runLetters z) pre.length : ℤ)) := by
      unfold FVal
      rw [hrs_eq, ← Finset.add_sum_erase _ _ hpre_mem, ← Finset.add_sum_erase _ _ hpre_mem]
      have hsum_eq : ∑ idx ∈ (Finset.range (runStarts z).length).erase pre.length,
          (idx + 1) * turnBitAt (runLetters z') idx =
        ∑ idx ∈ (Finset.range (runStarts z).length).erase pre.length,
          (idx + 1) * turnBitAt (runLetters z) idx := by
        refine Finset.sum_congr rfl fun idx hidx => ?_
        rw [htb_ne idx (Finset.mem_range.mp (Finset.mem_of_mem_erase hidx))
          (Finset.ne_of_mem_erase hidx)]
      rw [hsum_eq]; push_cast; dsimp [j]; ring
    refine ⟨j, hj1, hj_le_L, hi_rs_z, hi_rs_z', rfl, hdR0, ?_⟩
    have h01 : (turnBitAt (runLetters z') pre.length = 1 ∧ turnBitAt (runLetters z) pre.length = 0) ∨
        (turnBitAt (runLetters z') pre.length = 0 ∧ turnBitAt (runLetters z) pre.length = 1) := by
      have h1 : turnBitAt (runLetters z') pre.length ≤ 1 := by unfold turnBitAt; split_ifs <;> omega
      have h2 : turnBitAt (runLetters z) pre.length ≤ 1 := by unfold turnBitAt; split_ifs <;> omega
      omega
    rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨by dsimp only [dT]; rw [hT_diff, h1, h2]; norm_num,
              by dsimp only [dF]; rw [hF_diff, h1, h2]; ring⟩
    · right
      refine ⟨by dsimp only [dT]; rw [hT_diff, h1, h2]; norm_num,
              by dsimp only [dF]; rw [hF_diff, h1, h2]; ring⟩
  -- Case 2 (factored out as a reusable helper for both insertion and removal)
  have hCase2_gen : ∀ {w : ExtSeq m} (hw : IsValidSeq w)
      {i0 : ℕ} (hi0_ge : s ≤ i0) (hi0_le : i0 ≤ m + 2)
      (hi0_ne : w ⟨i0 + 1, by omega⟩ ≠ c)
      (hi0_min : ∀ (r : ℕ) (_ : s ≤ r) (_ : r < i0), w ⟨r + 1, by omega⟩ = c),
      w ⟨i0, by omega⟩ ≠ c → w ⟨i0 + 1, by omega⟩ = w ⟨i0, by omega⟩ →
      let w' := suffixSwap c s w
      i0 = s ∧ i0 ≤ L - 2 ∧ (runCountExt w' : ℤ) - (runCountExt w : ℤ) = 1 ∧
      i0 ∉ runStarts w ∧ i0 ∈ runStarts w' ∧
      ∃ (j δ : ℕ), 1 ≤ j ∧ j ≤ i0 ∧
        j - 1 = ((runStarts w).filter (· < i0)).length ∧
        (δ = 0 ∨ δ = 2) ∧
        (TVal w' : ℤ) - (TVal w : ℤ) = (δ : ℤ) ∧
        (FVal w' : ℤ) - (FVal w : ℤ) = (2 * i0 + j * δ +
          ∑ idx ∈ (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx),
            turnBitAt (runLetters w') idx : ℤ) ∧
        (δ = 0 → 2 ≤ (FVal w' : ℤ) - (FVal w : ℤ) ∧ (FVal w' : ℤ) - (FVal w : ℤ) ≤ 2 * (L : ℤ) - 2) ∧
        (δ = 2 → 4 ≤ (FVal w' : ℤ) - (FVal w : ℤ) ∧ (FVal w' : ℤ) - (FVal w : ℤ) ≤ 4 * (L : ℤ) - 6) := by
    intro w hw i0 hi0_ge hi0_le hi0_ne hi0_min hprev_ne hsame w'
    have hw'_before : ∀ (k : ℕ) (hk : k < m + 5), k ≤ i0 → w' ⟨k, hk⟩ = w ⟨k, hk⟩ := by
      intro k hk hki
      simp only [w', suffixSwap]
      split_ifs with h
      · have hval := hi0_min (k - 1) (by omega) (by omega)
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨k, hk⟩ := by ext; dsimp; omega
        rw [hidx] at hval
        rw [hval, swapOther_self]
      · rfl
    have hw'_from : ∀ (k : ℕ) (hk : k < m + 5), i0 + 1 ≤ k → w' ⟨k, hk⟩ = swapOther c (w ⟨k, hk⟩) := by
      intro k hk hki
      simp only [w', suffixSwap, show s + 1 ≤ k by omega, ↓reduceIte]
    have hfilt_lt0 : (runStarts w').filter (· < i0) = (runStarts w).filter (· < i0) := by
      simp only [runStarts, List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases hlt : p < i0
      · simp only [hlt, decide_true, Bool.true_and]
        by_cases h1 : 1 ≤ p ∧ p ≤ m + 3
        · simp only [isRunStart, dif_pos h1]
          rw [hw'_before (p + 1) (by omega) (by omega), hw'_before p (by omega) (by omega)]
        · simp [isRunStart, dif_neg h1]
      · simp [hlt]
    have hfilt_gt0 : (runStarts w').filter (i0 < ·) = (runStarts w).filter (i0 < ·) := by
      simp only [runStarts, List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases hgt : i0 < p
      · simp only [hgt, decide_true, Bool.true_and]
        by_cases h1 : 1 ≤ p ∧ p ≤ m + 3
        · simp only [isRunStart, dif_pos h1]
          rw [hw'_from (p + 1) (by omega) (by omega), hw'_from p (by omega) (by omega)]
          exact decide_eq_decide.mpr ⟨fun h heq => h (congr_arg (swapOther c) heq), swapOther_ne_of_ne⟩
        · simp [isRunStart, dif_neg h1]
      · simp [hgt]
    have his : i0 = s := by
      by_contra hne
      have hval := hi0_min (i0 - 1) (by omega) (by omega)
      have hidx : (⟨i0 - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨i0, by omega⟩ := by ext; dsimp; omega
      rw [hidx] at hval
      exact hprev_ne hval
    have hi_L : i0 ≤ L - 2 := by omega
    have hi_not_w : i0 ∉ runStarts w := by
      rw [mem_runStarts_iff]; rintro ⟨_, _, hne⟩; exact hne hsame
    have hi_in_w' : i0 ∈ runStarts w' := by
      refine (mem_runStarts_iff w' i0).mpr ⟨by omega, by omega, ?_⟩
      rw [hw'_from (i0 + 1) (by omega) le_rfl, hw'_before i0 (by omega) le_rfl, hsame]
      intro heq
      exact hprev_ne ((swapOther_eq_self_iff c _).mp heq)
    let pre := (runStarts w).filter (· < i0)
    let suf := (runStarts w).filter (i0 < ·)
    have hsplit_w : runStarts w = pre ++ suf :=
      (split_pairwise_lt (runStarts w) (runStarts_pairwise_lt w) i0).2 hi_not_w
    have hsplit_w' : runStarts w' = pre ++ [i0] ++ suf := by
      have h := (split_pairwise_lt (runStarts w') (runStarts_pairwise_lt w') i0).1 hi_in_w'
      rwa [hfilt_lt0, hfilt_gt0] at h
    have hlen_w' : (runStarts w').length = (runStarts w).length + 1 := by
      rw [hsplit_w, hsplit_w']; simp; omega
    have hdR1 : (runCountExt w' : ℤ) - (runCountExt w : ℤ) = 1 := by simp [runCountExt, hlen_w']
    have hsuf_ne : suf ≠ [] := by
      intro hnil
      have hno : ∀ p, i0 < p → p ≤ m + 3 → p ∉ runStarts w := by
        intro p hp1 hp2 hmem
        have : p ∈ suf := List.mem_filter.mpr ⟨hmem, decide_eq_true hp1⟩
        rw [hnil] at this; exact List.not_mem_nil this
      have hm1 : w ⟨m + 2, by omega⟩ = w ⟨i0 + 1, by omega⟩ :=
        extSeq_eq_of_no_runStarts w (a := i0) (b := m + 1) (by omega) (by omega)
          (fun p hp1 hp2 => hno p hp1 (by omega))
      have hm2 : w ⟨m + 3, by omega⟩ = w ⟨i0 + 1, by omega⟩ :=
        extSeq_eq_of_no_runStarts w (a := i0) (b := m + 2) (by omega) (by omega)
          (fun p hp1 hp2 => hno p hp1 (by omega))
      have hm3 : w ⟨m + 4, by omega⟩ = w ⟨i0 + 1, by omega⟩ :=
        extSeq_eq_of_no_runStarts w (a := i0) (b := m + 3) (by omega) (by omega) hno
      have hother : ∃ a : Fin 3, a ≠ w ⟨i0 + 1, by omega⟩ := by
        generalize w ⟨i0 + 1, by omega⟩ = x
        fin_cases x
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases hother with ⟨a, ha⟩
      rcases hw.2.2 a with h | h | h
      · exact ha (h.symm.trans hm1)
      · exact ha (h.symm.trans hm2)
      · exact ha (h.symm.trans hm3)
    let j := pre.length + 1
    have hj1 : 1 ≤ j := by omega
    have hj_le_i : j ≤ i0 := by
      have hlt : pre.length < (runStarts w').length := (getElem_of_split hsplit_w').1
      have hget : (runStarts w')[pre.length]'hlt = i0 := (getElem_of_split hsplit_w').2
      have := runStarts_index_le w' pre.length hlt
      rwa [hget] at this
    have hpre_map : pre.map (valAt w') = pre.map (valAt w) := by
      refine List.map_congr_left fun p hp => ?_
      have hlt : p < i0 := of_decide_eq_true (List.mem_filter.mp hp).2
      have hle : p ≤ m + 3 := runStarts_le_end w p (List.mem_filter.mp hp).1
      simp only [valAt, show p + 1 < m + 5 by omega, ↓reduceDIte]
      exact hw'_before (p + 1) (by omega) (by omega)
    have hsuf_map : suf.map (valAt w') = (suf.map (valAt w)).map (swapOther c) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      have hgt : i0 < p := of_decide_eq_true (List.mem_filter.mp hp).2
      have hle : p ≤ m + 3 := runStarts_le_end w p (List.mem_filter.mp hp).1
      simp only [Function.comp_apply, valAt, show p + 1 < m + 5 by omega, ↓reduceDIte]
      exact hw'_from (p + 1) (by omega) (by omega)
    have hval_i : valAt w' i0 = swapOther c (w ⟨i0, by omega⟩) := by
      simp only [valAt, show i0 + 1 < m + 5 by omega, ↓reduceDIte]
      rw [hw'_from (i0 + 1) (by omega) le_rfl, hsame]
    let P := [w ⟨0, by omega⟩, w ⟨1, by omega⟩] ++ pre.map (valAt w)
    have hP_len : P.length = pre.length + 2 := by simp [P]
    have hrl_w : runLetters w = P ++ suf.map (valAt w) := by
      unfold runLetters; dsimp only [P]; rw [hsplit_w, List.map_append, List.append_assoc]
    have hrl_w' : runLetters w' = P ++
        [swapOther c (w ⟨i0, by omega⟩)] ++ (suf.map (valAt w)).map (swapOther c) := by
      unfold runLetters; dsimp only [P]
      rw [hw'_before 0 (by omega) (by omega), hw'_before 1 (by omega) (by omega),
        hsplit_w', List.map_append, List.map_append, List.map_singleton,
        hpre_map, hsuf_map, hval_i, List.append_assoc, List.append_assoc, List.append_assoc]
    let A := w ⟨i0, by omega⟩
    let B := (runLetters w).getD pre.length 0
    have hrl_at := runLetters_at_split w hw (i := i0) (by omega) (by omega)
    have hA_eq : (runLetters w).getD (pre.length + 1) 0 = A := hrl_at.1
    have hBA : A ≠ B := hrl_at.2.symm
    let q := suf.head hsuf_ne
    have hq_mem : q ∈ suf := List.head_mem hsuf_ne
    have hq_gt : i0 < q := of_decide_eq_true (List.mem_filter.mp hq_mem).2
    have hq_rs : q ∈ runStarts w := (List.mem_filter.mp hq_mem).1
    have hq_le : q ≤ m + 3 := runStarts_le_end w q hq_rs
    let D := valAt w q
    have hD_ne_A : A ≠ D := by
      have hno : ∀ p, i0 < p → p ≤ q - 1 → p ∉ runStarts w := by
        intro p hp1 hp2 hmem
        have hp_suf : p ∈ suf := List.mem_filter.mpr ⟨hmem, decide_eq_true hp1⟩
        have hsuf_pw : List.Pairwise (· < ·) suf := (runStarts_pairwise_lt w).filter _
        cases hs : suf with
        | nil => exact hsuf_ne hs
        | cons x xs =>
          have hqx : q = x := by simp [q, hs]
          rw [hs, List.pairwise_cons] at hsuf_pw
          rw [hs, List.mem_cons] at hp_suf
          rcases hp_suf with rfl | hp_xs
          · omega
          · have := hsuf_pw.1 p hp_xs; omega
      have hwq : w ⟨q, by omega⟩ = w ⟨i0 + 1, by omega⟩ := by
        have := extSeq_eq_of_no_runStarts w (a := i0) (b := q - 1) (by omega) (by omega) hno
        have hidx : (⟨q - 1 + 1, by omega⟩ : Fin (m + 5)) = ⟨q, by omega⟩ := by ext; dsimp; omega
        rwa [hidx] at this
      have hne := ((mem_runStarts_iff w q).mp hq_rs).2.2
      rw [hwq, hsame] at hne
      simp only [D, valAt, show q + 1 < m + 5 by omega, ↓reduceDIte]
      exact hne.symm
    have hget_lt : ∀ idx, idx < pre.length →
        turnBitAt (runLetters w') idx = turnBitAt (runLetters w) idx := by
      intro idx hidx
      unfold turnBitAt
      have h1 : (runLetters w').getD idx 0 = (runLetters w).getD idx 0 := by
        rw [hrl_w', hrl_w, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]; omega),
          List.getElem?_append_left (l₁ := P) (by omega),
          List.getElem?_append_left (l₁ := P) (by omega)]
      have h2 : (runLetters w').getD (idx + 2) 0 = (runLetters w).getD (idx + 2) 0 := by
        rw [hrl_w', hrl_w, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]; omega),
          List.getElem?_append_left (l₁ := P) (by omega),
          List.getElem?_append_left (l₁ := P) (by omega)]
      rw [h1, h2]
    have hget_gt : ∀ idx, pre.length + 2 ≤ idx + 1 → idx + 1 < (runStarts w').length →
        turnBitAt (runLetters w') (idx + 1) = turnBitAt (runLetters w) idx := by
      intro idx hidx hlen
      have hshift : ∀ k, pre.length + 1 ≤ k → k < (runLetters w).length →
          (runLetters w').getD (k + 1) 0 = swapOther c ((runLetters w).getD k 0) := by
        intro k hk1 hk2
        by_cases hkeq : k = pre.length + 1
        · subst hkeq
          rw [hA_eq, hrl_w', List.getD_eq_getElem?_getD,
            List.getElem?_append_left (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]),
            List.getElem?_append_right (l₁ := P) (by omega)]
          have hsub : pre.length + 1 + 1 - P.length = 0 := by omega
          rw [hsub]; rfl
        · have hk_ge : P.length ≤ k := by omega
          have hk_suf : k - P.length < suf.length := by
            rw [hrl_w, List.length_append, List.length_map] at hk2; omega
          rw [hrl_w', hrl_w, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]; omega),
            List.getElem?_append_right (l₁ := P) hk_ge]
          have hsub : k + 1 - (P ++ [swapOther c (w ⟨i0, by omega⟩)]).length = k - P.length := by
            simp [hP_len]
          rw [hsub, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk_suf)]
          rfl
      have hlen_rl : (runLetters w).length = (runStarts w).length + 2 := by simp [runLetters]
      unfold turnBitAt
      rw [hshift (idx + 2) (by omega) (by omega), hshift idx (by omega) (by omega)]
      exact if_congr ⟨fun h heq => h (congr_arg (swapOther c) heq), swapOther_ne_of_ne⟩ rfl rfl
    have htb_w_j : turnBitAt (runLetters w) pre.length = if D ≠ B then 1 else 0 := by
      unfold turnBitAt
      have h1 : (runLetters w).getD (pre.length + 2) 0 = D := by
        rw [hrl_w, List.getD_eq_getElem?_getD, List.getElem?_append_right (l₁ := P) (by omega)]
        have hsub : pre.length + 2 - P.length = 0 := by omega
        rw [hsub]
        cases hs : suf with
        | nil => exact absurd hs hsuf_ne
        | cons x xs => simp [D, q, hs]
      rw [h1]
    have htb_w'_j : turnBitAt (runLetters w') pre.length = if swapOther c A ≠ B then 1 else 0 := by
      unfold turnBitAt
      have h0 : (runLetters w').getD pre.length 0 = B := by
        dsimp [B]
        rw [hrl_w', hrl_w, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]),
          List.getElem?_append_left (l₁ := P) (by omega),
          List.getElem?_append_left (l₁ := P) (by omega)]
      have h2 : (runLetters w').getD (pre.length + 2) 0 = swapOther c A := by
        rw [hrl_w', List.getD_eq_getElem?_getD,
          List.getElem?_append_left (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]),
          List.getElem?_append_right (l₁ := P) (by omega)]
        have hsub : pre.length + 2 - P.length = 0 := by omega
        rw [hsub]; rfl
      rw [h0, h2]
    have htb_w'_j1 : turnBitAt (runLetters w') (pre.length + 1) =
        if swapOther c D ≠ A then 1 else 0 := by
      unfold turnBitAt
      have h1 : (runLetters w').getD (pre.length + 1) 0 = A := by
        rw [← hA_eq, hrl_w', hrl_w, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len]),
          List.getElem?_append_left (l₁ := P) (by omega),
          List.getElem?_append_left (l₁ := P) (by omega)]
      have h3 : (runLetters w').getD (pre.length + 3) 0 = swapOther c D := by
        rw [hrl_w', List.getD_eq_getElem?_getD,
          List.getElem?_append_right (l₁ := P ++ [swapOther c (w ⟨i0, by omega⟩)]) (by simp [hP_len])]
        have hsub : pre.length + 3 - (P ++ [swapOther c (w ⟨i0, by omega⟩)]).length = 0 := by
          simp [hP_len]
        rw [hsub]
        cases hs : suf with
        | nil => exact absurd hs hsuf_ne
        | cons x xs => simp [D, q, hs]
      rw [h1, h3]
    have hdelta_or := insertion_turn_delta c A B D hBA hD_ne_A hprev_ne
    have hdelta_nat :
        ∃ δ : ℕ, (δ = 0 ∨ δ = 2) ∧
          turnBitAt (runLetters w') pre.length + turnBitAt (runLetters w') (pre.length + 1) =
            turnBitAt (runLetters w) pre.length + δ := by
      rw [htb_w'_j, htb_w'_j1, htb_w_j]
      rcases hdelta_or with h0 | h2
      · exact ⟨0, Or.inl rfl, by omega⟩
      · exact ⟨2, Or.inr rfl, by omega⟩
    rcases hdelta_nat with ⟨δ, hδ_or, hδ_eq⟩
    have hlen_w : (runStarts w).length = pre.length + suf.length := by rw [hsplit_w]; simp
    have hsuf_pos : 1 ≤ suf.length := by
      cases hs : suf with
      | nil => exact absurd hs hsuf_ne
      | cons _ _ => simp
    have hsum_split_gen : ∀ (f : ℕ → ℕ) (a b : ℕ),
        ∑ idx ∈ Finset.range (a + b), f idx =
          (∑ idx ∈ Finset.range a, f idx) + ∑ idx ∈ Finset.range b, f (a + idx) :=
      fun f a b => Finset.sum_range_add f a b
    have hT_w : TVal w =
        (∑ idx ∈ Finset.range pre.length, turnBitAt (runLetters w) idx) +
        turnBitAt (runLetters w) pre.length +
        ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w) (pre.length + 1 + t) := by
      unfold TVal
      rw [hlen_w, hsum_split_gen]
      have hs1 : suf.length = 1 + (suf.length - 1) := by omega
      conv_lhs => rhs; rw [hs1, Finset.sum_range_add]
      simp [add_assoc]
    have hT_w' : TVal w' =
        (∑ idx ∈ Finset.range pre.length, turnBitAt (runLetters w') idx) +
        turnBitAt (runLetters w') pre.length +
        turnBitAt (runLetters w') (pre.length + 1) +
        ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w') (pre.length + 2 + t) := by
      unfold TVal
      have hlen' : (runStarts w').length = pre.length + (2 + (suf.length - 1)) := by omega
      rw [hlen', hsum_split_gen, Finset.sum_range_add]
      have h2 : ∑ x ∈ Finset.range 2, turnBitAt (runLetters w') (pre.length + x) =
          turnBitAt (runLetters w') pre.length + turnBitAt (runLetters w') (pre.length + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      rw [h2]
      have hshift_eq : ∑ x ∈ Finset.range (suf.length - 1),
          turnBitAt (runLetters w') (pre.length + (2 + x)) =
        ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w') (pre.length + 2 + t) :=
        Finset.sum_congr rfl fun t _ => by rw [add_assoc]
      rw [hshift_eq]; ring
    have hpre_T_eq : ∑ idx ∈ Finset.range pre.length, turnBitAt (runLetters w') idx =
        ∑ idx ∈ Finset.range pre.length, turnBitAt (runLetters w) idx :=
      Finset.sum_congr rfl fun idx hidx => hget_lt idx (Finset.mem_range.mp hidx)
    have hsuf_T_eq : ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w') (pre.length + 2 + t) =
        ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w) (pre.length + 1 + t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      have hidx : pre.length + 2 + t = (pre.length + 1 + t) + 1 := by omega
      rw [hidx]
      exact hget_gt (pre.length + 1 + t) (by omega) (by omega)
    have hdT_eq : (TVal w' : ℤ) - (TVal w : ℤ) = (δ : ℤ) := by
      rw [hT_w', hT_w, hpre_T_eq, hsuf_T_eq]
      omega
    have hsum_rs : (runStarts w').sum = (runStarts w).sum + i0 := by
      rw [hsplit_w, hsplit_w']; simp; omega
    have hF_w : FVal w = 2 * (runStarts w).sum +
        (∑ idx ∈ Finset.range pre.length, (idx + 1) * turnBitAt (runLetters w) idx) +
        j * turnBitAt (runLetters w) pre.length +
        ∑ t ∈ Finset.range (suf.length - 1),
          (pre.length + 2 + t) * turnBitAt (runLetters w) (pre.length + 1 + t) := by
      unfold FVal
      rw [hlen_w, hsum_split_gen]
      have hs1 : suf.length = 1 + (suf.length - 1) := by omega
      conv_lhs => rhs; rhs; rw [hs1, Finset.sum_range_add]
      simp only [Finset.sum_range_one, Nat.add_zero, j]
      have hcongr : ∑ x ∈ Finset.range (suf.length - 1),
          (pre.length + (1 + x) + 1) * turnBitAt (runLetters w) (pre.length + (1 + x)) =
        ∑ t ∈ Finset.range (suf.length - 1),
          (pre.length + 2 + t) * turnBitAt (runLetters w) (pre.length + 1 + t) := by
        refine Finset.sum_congr rfl fun t _ => by
          have h1 : pre.length + (1 + t) + 1 = pre.length + 2 + t := by omega
          have h2 : pre.length + (1 + t) = pre.length + 1 + t := by omega
          rw [h1, h2]
      rw [hcongr]; ring
    have hF_w' : FVal w' = 2 * (runStarts w).sum + 2 * i0 +
        (∑ idx ∈ Finset.range pre.length, (idx + 1) * turnBitAt (runLetters w') idx) +
        j * turnBitAt (runLetters w') pre.length +
        (j + 1) * turnBitAt (runLetters w') (pre.length + 1) +
        ∑ t ∈ Finset.range (suf.length - 1),
          (pre.length + 3 + t) * turnBitAt (runLetters w') (pre.length + 2 + t) := by
      unfold FVal
      rw [hsum_rs]
      have hlen' : (runStarts w').length = pre.length + (2 + (suf.length - 1)) := by omega
      rw [hlen', hsum_split_gen, Finset.sum_range_add]
      have h2 : ∑ x ∈ Finset.range 2, (pre.length + x + 1) * turnBitAt (runLetters w') (pre.length + x) =
          j * turnBitAt (runLetters w') pre.length +
          (j + 1) * turnBitAt (runLetters w') (pre.length + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.add_zero, j]
      rw [h2]
      have hcongr : ∑ x ∈ Finset.range (suf.length - 1),
          (pre.length + (2 + x) + 1) * turnBitAt (runLetters w') (pre.length + (2 + x)) =
        ∑ t ∈ Finset.range (suf.length - 1),
          (pre.length + 3 + t) * turnBitAt (runLetters w') (pre.length + 2 + t) := by
        refine Finset.sum_congr rfl fun t _ => by
          have h1 : pre.length + (2 + t) + 1 = pre.length + 3 + t := by omega
          have h2 : pre.length + (2 + t) = pre.length + 2 + t := by omega
          rw [h1, h2]
      rw [hcongr]; ring
    have hpre_F_eq : ∑ idx ∈ Finset.range pre.length, (idx + 1) * turnBitAt (runLetters w') idx =
        ∑ idx ∈ Finset.range pre.length, (idx + 1) * turnBitAt (runLetters w) idx :=
      Finset.sum_congr rfl fun idx hidx => by rw [hget_lt idx (Finset.mem_range.mp hidx)]
    have hsuf_F_diff :
        ∑ t ∈ Finset.range (suf.length - 1),
          (pre.length + 3 + t) * turnBitAt (runLetters w') (pre.length + 2 + t) =
        (∑ t ∈ Finset.range (suf.length - 1),
          (pre.length + 2 + t) * turnBitAt (runLetters w) (pre.length + 1 + t)) +
        ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w') (pre.length + 2 + t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      have hidx : pre.length + 2 + t = (pre.length + 1 + t) + 1 := by omega
      have htb := hget_gt (pre.length + 1 + t) (by omega) (by omega)
      rw [← hidx] at htb
      rw [htb]; ring
    have htail_sum_eq :
        turnBitAt (runLetters w') (pre.length + 1) +
        ∑ t ∈ Finset.range (suf.length - 1), turnBitAt (runLetters w') (pre.length + 2 + t) =
        ∑ idx ∈ (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx),
          turnBitAt (runLetters w') idx := by
      have hfilt_eq : (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx) =
          (Finset.range suf.length).image (fun t => pre.length + 1 + t) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, j]
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨x - (pre.length + 1), by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hfilt_eq, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hs1 : suf.length = 1 + (suf.length - 1) := by omega
      conv_rhs => rw [hs1, Finset.sum_range_add]
      simp only [Finset.sum_range_one, Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by
        have : pre.length + 1 + (1 + t) = pre.length + 2 + t := by omega
        rw [this]
    have hdF_eq : (FVal w' : ℤ) - (FVal w : ℤ) = (2 * i0 + j * δ +
        ∑ idx ∈ (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx),
          turnBitAt (runLetters w') idx : ℤ) := by
      rw [hF_w', hF_w, hpre_F_eq, hsuf_F_diff, ← htail_sum_eq]
      have hmul : j * turnBitAt (runLetters w') pre.length +
          j * turnBitAt (runLetters w') (pre.length + 1) =
          j * turnBitAt (runLetters w) pre.length + j * δ := by
        have := congr_arg (j * ·) hδ_eq
        linarith
      have hmul' : (j + 1) * turnBitAt (runLetters w') (pre.length + 1) =
          j * turnBitAt (runLetters w') (pre.length + 1) +
          turnBitAt (runLetters w') (pre.length + 1) := by ring
      omega
    have htail_le : ∑ idx ∈ (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx),
        turnBitAt (runLetters w') idx ≤ L - i0 := by
      have hcard_le : ((Finset.range (runStarts w').length).filter (fun idx => j ≤ idx)).card ≤
          suf.length := by
        have hfilt_eq : (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx) =
            (Finset.range suf.length).image (fun t => pre.length + 1 + t) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, j]
          constructor
          · rintro ⟨hx1, hx2⟩; exact ⟨x - (pre.length + 1), by omega, by omega⟩
          · rintro ⟨t, ht, rfl⟩; exact ⟨by omega, by omega⟩
        rw [hfilt_eq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      have hsuf_le : suf.length ≤ L - i0 := by
        have hpw : List.Pairwise (· < ·) suf := (runStarts_pairwise_lt w).filter _
        have hlast := pairwise_lt_getElem_add_le suf hpw 0 (suf.length - 1) (by omega) (by omega)
          (Nat.zero_le _)
        have h0_gt : i0 < suf[0]'(by omega) :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := suf) (by omega))).2
        have hlast_le : suf[suf.length - 1]'(by omega) ≤ m + 3 :=
          runStarts_le_end w _ (List.mem_filter.mp (List.getElem_mem (l := suf) (by omega))).1
        omega
      calc ∑ idx ∈ (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx),
            turnBitAt (runLetters w') idx
          ≤ ∑ _idx ∈ (Finset.range (runStarts w').length).filter (fun idx => j ≤ idx), 1 := by
            refine Finset.sum_le_sum fun idx _ => ?_
            unfold turnBitAt; split_ifs <;> omega
        _ = ((Finset.range (runStarts w').length).filter (fun idx => j ≤ idx)).card := by simp
        _ ≤ L - i0 := by omega
    refine ⟨his, hi_L, hdR1, hi_not_w, hi_in_w', j, δ, hj1, hj_le_i, rfl, hδ_or,
      hdT_eq, hdF_eq, ?_, ?_⟩
    · intro hδ0
      rw [hdF_eq, hδ0]
      constructor <;> omega
    · intro hδ2
      rw [hdF_eq, hδ2]
      constructor <;> omega
  have hCase2 := hCase2_gen hz hi_ge hi_le hi_ne hi_min
  -- Case 3: Run removal (`z_{i-1} ≠ c` and `z_i ≠ z_{i-1}`)
  -- Follows directly from `hCase2_gen` applied to `z'` (since `suffixSwap c s z' = z`)!
  have hCase3 : z ⟨i, by omega⟩ ≠ c → z ⟨i + 1, by omega⟩ ≠ z ⟨i, by omega⟩ →
      i = s ∧ i ≤ L - 2 ∧ dR = -1 ∧
      i ∈ runStarts z ∧ i ∉ runStarts z' ∧
      ∃ (j δ : ℕ), 1 ≤ j ∧ j ≤ i ∧
        j - 1 = ((runStarts z).filter (· < i)).length ∧
        (δ = 0 ∨ δ = 2) ∧
        dT = -(δ : ℤ) ∧
        dF = -((2 * i + j * δ +
          ∑ idx ∈ (Finset.range (runStarts z).length).filter (fun idx => j ≤ idx),
            turnBitAt (runLetters z) idx : ℕ) : ℤ) ∧
        (δ = 0 → -(2 * (L : ℤ) - 2) ≤ dF ∧ dF ≤ -2) ∧
        (δ = 2 → -(4 * (L : ℤ) - 6) ≤ dF ∧ dF ≤ -4) := by
    intro hprev_ne hdiff
    have hzi_eq : z ⟨i + 1, by omega⟩ = swapOther c (z ⟨i, by omega⟩) := by
      rcases swapOther_eq_or_eq hprev_ne hi_ne with h | h
      · exact absurd h hdiff
      · exact h
    have hz'_valid : IsValidSeq z' := suffixSwap_valid c hs1 hsm hz
    have hz'_ne : z' ⟨i + 1, by omega⟩ ≠ c := by
      rw [hz'_from (i + 1) (by omega) le_rfl]
      exact swapOther_ne_fixed hi_ne
    have hz'_min : ∀ (r : ℕ) (_ : s ≤ r) (_ : r < i), z' ⟨r + 1, by omega⟩ = c := by
      intro r hr1 hr2
      rw [hz'_before (r + 1) (by omega) (by omega)]
      exact hi_min r hr1 hr2
    have hz'_prev_ne : z' ⟨i, by omega⟩ ≠ c := by
      rw [hz'_before i (by omega) le_rfl]; exact hprev_ne
    have hz'_same : z' ⟨i + 1, by omega⟩ = z' ⟨i, by omega⟩ := by
      rw [hz'_from (i + 1) (by omega) le_rfl, hz'_before i (by omega) le_rfl,
        hzi_eq, swapOther_involutive]
    have hinv := hCase2_gen hz'_valid hi_ge hi_le hz'_ne hz'_min hz'_prev_ne hz'_same
    simp only [z', suffixSwap_involutive] at hinv
    rcases hinv with ⟨his, hiL, hdR_inv, hi_not_z', hi_in_z, j, δ, hj1, hji, hj_ord, hδ_or,
      hdT_inv, hdF_inv, hb0, hb2⟩
    refine ⟨his, hiL, by dsimp [dR, z']; omega, hi_in_z, hi_not_z', j, δ, hj1, hji, ?_, hδ_or,
      by dsimp [dT, z']; omega, by dsimp [dF, z']; omega, ?_, ?_⟩
    · rw [hj_ord, hfilt_lt]
    · intro hδ0; have := hb0 hδ0; dsimp [dF, z']; constructor <;> omega
    · intro hδ2; have := hb2 hδ2; dsimp [dF, z']; constructor <;> omega
  exact ⟨hCase1, hCase2, hCase3⟩

end Lemma2

section Theorem1

/-- `v` is obtained from `u` by applying transposition `swapOther c` on the contiguous
    0-indexed interval `[a, b]` (`a ≤ b < m`). -/
def IsIntervalTransposition {m : ℕ} (u v : Fin m → Fin 3) (c : Fin 3) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < m ∧ ∀ idx : Fin m,
    v idx = if a ≤ idx.val ∧ idx.val ≤ b then swapOther c (u idx) else u idx

/-- Helper: integer congruence `a ≡ b [ZMOD Q]` with `|a - b| < Q` implies `a = b`. -/
lemma eq_of_zmod_eq_of_abs_sub_lt {Q : ℕ} {a b : ℤ} (hQ : 0 < Q)
    (hmod : (a : ZMod Q) = (b : ZMod Q)) (habs : |a - b| < (Q : ℤ)) : a = b := by
  have hdvd : (Q : ℤ) ∣ (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hmod
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; omega
  have habs_k : 1 ≤ |k| := Int.one_le_abs hk0
  have h1 : (Q : ℤ) ≤ |a - b| := by
    rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hQ : (0 : ℤ) < Q)]
    nlinarith
  omega

/-- Helper: Case 2 elimination (two removals from the same valid sequence `w` at positions
    `i < k` with the same `δ` cannot have equal `ΔF`). -/
lemma no_two_equal_removals {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M)
    {w : ExtSeq m} {i k j h δ : ℕ}
    (hik : i < k)
    (hi_rs : i ∈ runStarts w) (hk_rs : k ∈ runStarts w)
    (hj : j - 1 = ((runStarts w).filter (· < i)).length)
    (hh : h - 1 = ((runStarts w).filter (· < k)).length)
    (hj1 : 1 ≤ j) (hh1 : 1 ≤ h) :
    2 * i + j * δ +
      ∑ idx ∈ (Finset.range (runStarts w).length).filter (fun idx => j ≤ idx),
        turnBitAt (runLetters w) idx <
    2 * k + h * δ +
      ∑ idx ∈ (Finset.range (runStarts w).length).filter (fun idx => h ≤ idx),
        turnBitAt (runLetters w) idx := by
  -- Both `i` and `k` are in `runStarts w` at 0-based indices `j - 1` and `h - 1`
  have hsp_i := (split_pairwise_lt (runStarts w) (runStarts_pairwise_lt w) i).1 hi_rs
  have hsp_k := (split_pairwise_lt (runStarts w) (runStarts_pairwise_lt w) k).1 hk_rs
  have hj_lt : j - 1 < (runStarts w).length := by rw [hj]; exact (getElem_of_split hsp_i).1
  have hh_lt : h - 1 < (runStarts w).length := by rw [hh]; exact (getElem_of_split hsp_k).1
  have hget_i : (runStarts w)[j - 1]'hj_lt = i := by
    have := (getElem_of_split hsp_i).2; simp only [hj]; exact this
  have hget_k : (runStarts w)[h - 1]'hh_lt = k := by
    have := (getElem_of_split hsp_k).2; simp only [hh]; exact this
  have hjh : j < h := by
    by_contra hle
    push_neg at hle
    have hdiff := pairwise_lt_getElem_add_le (runStarts w) (runStarts_pairwise_lt w)
      (h - 1) (j - 1) hh_lt hj_lt (by omega)
    rw [hget_i, hget_k] at hdiff
    omega
  have hdiff_kh : h - j ≤ k - i := by
    have hdiff := pairwise_lt_getElem_add_le (runStarts w) (runStarts_pairwise_lt w)
      (j - 1) (h - 1) hj_lt hh_lt (by omega)
    rw [hget_i, hget_k] at hdiff
    omega
  -- Split the `j ≤ idx` sum into `j ≤ idx < h` and `h ≤ idx`
  let Sj := (Finset.range (runStarts w).length).filter (fun idx => j ≤ idx)
  let Sh := (Finset.range (runStarts w).length).filter (fun idx => h ≤ idx)
  let Smid := (Finset.range (runStarts w).length).filter (fun idx => j ≤ idx ∧ idx < h)
  have hSj_eq : Sj = Smid ∪ Sh := by
    ext x
    simp only [Sj, Smid, Sh, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_cases hxh : x < h
      · left; exact ⟨hx1, hx2, hxh⟩
      · right; exact ⟨hx1, by omega⟩
    · rintro (⟨hx1, hx2, _⟩ | ⟨hx1, hx2⟩)
      · exact ⟨hx1, hx2⟩
      · exact ⟨hx1, by omega⟩
  have hdisj : Disjoint Smid Sh := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hsum_split : ∑ idx ∈ Sj, turnBitAt (runLetters w) idx =
      (∑ idx ∈ Smid, turnBitAt (runLetters w) idx) +
      ∑ idx ∈ Sh, turnBitAt (runLetters w) idx := by
    rw [hSj_eq, Finset.sum_union hdisj]
  have hmid_le : ∑ idx ∈ Smid, turnBitAt (runLetters w) idx ≤ h - j := by
    calc ∑ idx ∈ Smid, turnBitAt (runLetters w) idx
        ≤ ∑ _idx ∈ Smid, 1 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          unfold turnBitAt; split_ifs <;> omega
      _ = Smid.card := by simp
      _ ≤ (Finset.Ico j h).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Smid, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
          exact hx.2
      _ = h - j := Nat.card_Ico j h
  dsimp only [Sj, Sh] at hsum_split
  rw [hsum_split]
  have hmul_le : j * δ ≤ h * δ := Nat.mul_le_mul_right δ (by omega)
  omega

/-- **Theorem 1 (Ternary Interval-Transposition Coloring).**
    For every `M ≥ 0`, `m ≤ M`, and distinct `u, v : Fin m → Fin 3` such that `v` is obtained
    from `u` by applying a single transposition `swapOther c` throughout a contiguous interval
    `[a, b]`, we have `chi M u ≠ chi M v`. -/
theorem ternary_interval_transposition_separating {M m : ℕ} (hmM : m ≤ M)
    {u v : Fin m → Fin 3} (huv : u ≠ v)
    {c : Fin 3} {a b : ℕ} (hint : IsIntervalTransposition u v c a b) :
    chi M u ≠ chi M v := by
  intro hchi
  have hm1 : 1 ≤ m := by
    rcases hint with ⟨_, hbm, _⟩; omega
  let L := M + 3
  have hL4 : 4 ≤ L := by omega
  -- Trim `[a, b]` to the first and last differing coordinates `a' ≤ b'`
  have hex_diff : ∃ idx : Fin m, u idx ≠ v idx := by
    by_contra h; push_neg at h; exact huv (funext h)
  let diffSet : Finset (Fin m) := Finset.univ.filter (fun idx => u idx ≠ v idx)
  have hdiff_ne : diffSet.Nonempty := by
    rcases hex_diff with ⟨idx, hidx⟩
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
  let aFin := diffSet.min' hdiff_ne
  let bFin := diffSet.max' hdiff_ne
  let a' := aFin.val
  let b' := bFin.val
  have ha'_diff : u aFin ≠ v aFin := (Finset.mem_filter.mp (Finset.min'_mem diffSet hdiff_ne)).2
  have hb'_diff : u bFin ≠ v bFin := (Finset.mem_filter.mp (Finset.max'_mem diffSet hdiff_ne)).2
  have ha'_le_b' : a' ≤ b' := Finset.min'_le diffSet bFin (Finset.max'_mem diffSet hdiff_ne)
  have ha'_ge_a : a ≤ a' := by
    by_contra hlt
    have hv := hint.2.2 aFin
    rw [if_neg (show ¬ (a ≤ aFin.val ∧ aFin.val ≤ b) by dsimp [a'] at hlt; omega)] at hv
    exact ha'_diff hv.symm
  have hb'_le_b : b' ≤ b := by
    by_contra hgt
    have hv := hint.2.2 bFin
    rw [if_neg (show ¬ (a ≤ bFin.val ∧ bFin.val ≤ b) by dsimp [b'] at hgt; omega)] at hv
    exact hb'_diff hv.symm
  have huv_trimmed : ∀ idx : Fin m,
      v idx = if a' ≤ idx.val ∧ idx.val ≤ b' then swapOther c (u idx) else u idx := by
    intro idx
    by_cases h : a' ≤ idx.val ∧ idx.val ≤ b'
    · rw [if_pos h, hint.2.2 idx, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg h]
      by_contra hne
      have hmem : idx ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      have h1 : aFin ≤ idx := Finset.min'_le diffSet idx hmem
      have h2 : idx ≤ bFin := Finset.le_max' diffSet idx hmem
      exact h ⟨h1, h2⟩
  have hua'_ne_c : u aFin ≠ c := by
    intro heq
    have hv := huv_trimmed aFin
    rw [if_pos ⟨le_rfl, ha'_le_b'⟩, heq, swapOther_self] at hv
    exact ha'_diff (heq.trans hv.symm)
  -- 1-indexed paper coordinates: `a1 = a' + 1`, `b1 = b' + 1` (`1 ≤ a1 ≤ b1 ≤ m`)
  let a1 := a' + 1
  let b1 := b' + 1
  let w : ExtSeq m := suffixSwap c a1 (extWord u)
  have hw_valid : IsValidSeq w := suffixSwap_valid c (by omega) (by omega) (extWord_valid u)
  have hu_from_w : extWord u = suffixSwap c a1 w := (suffixSwap_involutive c a1 (extWord u)).symm
  have hv_from_w : extWord v = suffixSwap c (b1 + 1) w := by
    funext k
    simp only [w, suffixSwap, extWord]
    by_cases hk0 : k.val = 0
    · simp [hk0, show ¬ (b1 + 1 + 1 ≤ 0) by omega, show ¬ (a1 + 1 ≤ 0) by omega]
    · by_cases hk1 : k.val = 1
      · simp [hk0, hk1, show ¬ (b1 + 1 + 1 ≤ 1) by omega, show ¬ (a1 + 1 ≤ 1) by omega]
      · by_cases hkm : k.val < m + 2
        · simp only [hk0, hk1, hkm, ↓reduceDIte]
          have hv := huv_trimmed ⟨k.val - 2, by omega⟩
          rw [hv]; dsimp only
          by_cases hlt : k.val < a1 + 1
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · by_cases hle : k.val ≤ b1 + 1
            · simp [show ¬ (b1 + 1 + 1 ≤ k.val) by omega, show a1 + 1 ≤ k.val by omega,
                show a' ≤ k.val - 2 ∧ k.val - 2 ≤ b' by omega]
            · simp only [show (b1 + 1) + 1 ≤ k.val by omega, show a1 + 1 ≤ k.val by omega,
                show ¬ (a' ≤ k.val - 2 ∧ k.val - 2 ≤ b') by omega, ↓reduceIte]
              exact (swapOther_involutive c _).symm
        · simp only [hk0, hk1, hkm, ↓reduceDIte,
            show (b1 + 1) + 1 ≤ k.val by omega, show a1 + 1 ≤ k.val by omega, ↓reduceIte]
          exact (swapOther_involutive c _).symm
  -- First moved position of `suffixSwap c a1` on `w` is `i = a1`
  have hi_ne : w ⟨a1 + 1, by omega⟩ ≠ c := by
    simp only [w, suffixSwap, le_rfl, ↓reduceIte, extWord,
      show a1 + 1 ≠ 0 by omega, show a1 + 1 ≠ 1 by omega, show a1 + 1 < m + 2 by omega,
      ↓reduceDIte]
    have hidx : (⟨a1 + 1 - 2, by omega⟩ : Fin m) = aFin := by ext; dsimp [a1, a']; omega
    rw [hidx]
    exact swapOther_ne_fixed hua'_ne_c
  -- First moved position of `suffixSwap c (b1 + 1)` on `w` is some `k ≥ b1 + 1 > a1`
  obtain ⟨k, hk_ge, hk_le, hk_ne, hk_min⟩ := exists_first_moved c (s := b1 + 1) (by omega) hw_valid
  have hik : a1 < k := by omega
  -- Apply Lemma 2 to `w → extWord u` (at `a1`) and `w → extWord v` (at `b1 + 1`, first moved `k`)
  have hLem_u := suffix_transposition_action hm1 hmM c (s := a1) (by omega) (by omega) hw_valid
    le_rfl (by omega) hi_ne (fun r hr1 hr2 => by omega)
  have hLem_v := suffix_transposition_action hm1 hmM c (s := b1 + 1) (by omega) (by omega) hw_valid
    hk_ge hk_le hk_ne hk_min
  rw [← hu_from_w] at hLem_u
  rw [← hv_from_w] at hLem_v
  let dTu : ℤ := (TVal (extWord u) : ℤ) - (TVal w : ℤ)
  let dTv : ℤ := (TVal (extWord v) : ℤ) - (TVal w : ℤ)
  let dFu : ℤ := (FVal (extWord u) : ℤ) - (FVal w : ℤ)
  let dFv : ℤ := (FVal (extWord v) : ℤ) - (FVal w : ℤ)
  have hT_mod : (dTu : ZMod 3) = (dTv : ZMod 3) := by
    have h1 := congr_arg Prod.fst hchi
    simp only [chi] at h1
    dsimp [dTu, dTv]; push_cast; rw [h1]
  have hF_mod : (dFu : ZMod (5 * M + 9)) = (dFv : ZMod (5 * M + 9)) := by
    have h2 := congr_arg Prod.snd hchi
    simp only [chi] at h2
    dsimp [dFu, dFv]; push_cast; rw [h2]
  -- Helper: classify `(dT, dF)` into 3 residue classes mod 3 with tight interval bounds
  have hrange : ∀ (dT dF : ℤ),
      ((dT = 1 ∧ 1 ≤ dF ∧ dF ≤ (L : ℤ) - 1) ∨
       (dT = -1 ∧ -((L : ℤ) - 1) ≤ dF ∧ dF ≤ -1) ∨
       (dT = 0 ∧ 2 ≤ dF ∧ dF ≤ 2 * (L : ℤ) - 2) ∨
       (dT = 2 ∧ 4 ≤ dF ∧ dF ≤ 4 * (L : ℤ) - 6) ∨
       (dT = 0 ∧ -(2 * (L : ℤ) - 2) ≤ dF ∧ dF ≤ -2) ∨
       (dT = -2 ∧ -(4 * (L : ℤ) - 6) ≤ dF ∧ dF ≤ -4)) →
      ((dT : ZMod 3) = 0 ∧ -(2 * (L : ℤ) - 2) ≤ dF ∧ dF ≤ 2 * (L : ℤ) - 2) ∨
      ((dT : ZMod 3) = 1 ∧ -(4 * (L : ℤ) - 6) ≤ dF ∧ dF ≤ (L : ℤ) - 1) ∨
      ((dT : ZMod 3) = 2 ∧ -((L : ℤ) - 1) ≤ dF ∧ dF ≤ 4 * (L : ℤ) - 6) := by
    intro dT dF h
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
                  ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · right; left; exact ⟨by decide, by omega, h2⟩
    · right; right; exact ⟨by decide, h1, by omega⟩
    · left; exact ⟨by decide, by omega, h2⟩
    · right; right; exact ⟨by decide, by omega, h2⟩
    · left; exact ⟨by decide, h1, by omega⟩
    · right; left; exact ⟨by decide, h1, by omega⟩
  have hclass : ∀ {s0 i0 : ℕ} (hi0 : i0 + 1 < m + 5) {z0 : ExtSeq m}
      (hL_act :
        (w ⟨i0, by omega⟩ = c →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ L - 1 ∧
            i0 ∈ runStarts w ∧ i0 ∈ runStarts z0 ∧
            j - 1 = ((runStarts w).filter (· < i0)).length ∧
            (runCountExt z0 : ℤ) - (runCountExt w : ℤ) = 0 ∧
            (((TVal z0 : ℤ) - (TVal w : ℤ) = 1 ∧ (FVal z0 : ℤ) - (FVal w : ℤ) = j) ∨
             ((TVal z0 : ℤ) - (TVal w : ℤ) = -1 ∧ (FVal z0 : ℤ) - (FVal w : ℤ) = -(j : ℤ)))) ∧
        (w ⟨i0, by omega⟩ ≠ c → w ⟨i0 + 1, by omega⟩ = w ⟨i0, by omega⟩ →
          i0 = s0 ∧ i0 ≤ L - 2 ∧ (runCountExt z0 : ℤ) - (runCountExt w : ℤ) = 1 ∧
          i0 ∉ runStarts w ∧ i0 ∈ runStarts z0 ∧
          ∃ (j δ : ℕ), 1 ≤ j ∧ j ≤ i0 ∧
            j - 1 = ((runStarts w).filter (· < i0)).length ∧
            (δ = 0 ∨ δ = 2) ∧
            (TVal z0 : ℤ) - (TVal w : ℤ) = (δ : ℤ) ∧
            (FVal z0 : ℤ) - (FVal w : ℤ) = (2 * i0 + j * δ +
              ∑ idx ∈ (Finset.range (runStarts z0).length).filter (fun idx => j ≤ idx),
                turnBitAt (runLetters z0) idx : ℤ) ∧
            (δ = 0 → 2 ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ 2 * (L : ℤ) - 2) ∧
            (δ = 2 → 4 ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ 4 * (L : ℤ) - 6)) ∧
        (w ⟨i0, by omega⟩ ≠ c → w ⟨i0 + 1, by omega⟩ ≠ w ⟨i0, by omega⟩ →
          i0 = s0 ∧ i0 ≤ L - 2 ∧ (runCountExt z0 : ℤ) - (runCountExt w : ℤ) = -1 ∧
          i0 ∈ runStarts w ∧ i0 ∉ runStarts z0 ∧
          ∃ (j δ : ℕ), 1 ≤ j ∧ j ≤ i0 ∧
            j - 1 = ((runStarts w).filter (· < i0)).length ∧
            (δ = 0 ∨ δ = 2) ∧
            (TVal z0 : ℤ) - (TVal w : ℤ) = -(δ : ℤ) ∧
            (FVal z0 : ℤ) - (FVal w : ℤ) = -((2 * i0 + j * δ +
              ∑ idx ∈ (Finset.range (runStarts w).length).filter (fun idx => j ≤ idx),
                turnBitAt (runLetters w) idx : ℕ) : ℤ) ∧
            (δ = 0 → -(2 * (L : ℤ) - 2) ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ -2) ∧
            (δ = 2 → -(4 * (L : ℤ) - 6) ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ -4))),
      ((TVal z0 : ℤ) - (TVal w : ℤ) = 1 ∧ 1 ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ (L : ℤ) - 1) ∨
      ((TVal z0 : ℤ) - (TVal w : ℤ) = -1 ∧ -((L : ℤ) - 1) ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ -1) ∨
      ((TVal z0 : ℤ) - (TVal w : ℤ) = 0 ∧ 2 ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ 2 * (L : ℤ) - 2) ∨
      ((TVal z0 : ℤ) - (TVal w : ℤ) = 2 ∧ 4 ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ 4 * (L : ℤ) - 6) ∨
      ((TVal z0 : ℤ) - (TVal w : ℤ) = 0 ∧ -(2 * (L : ℤ) - 2) ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ -2) ∨
      ((TVal z0 : ℤ) - (TVal w : ℤ) = -2 ∧ -(4 * (L : ℤ) - 6) ≤ (FVal z0 : ℤ) - (FVal w : ℤ) ∧ (FVal z0 : ℤ) - (FVal w : ℤ) ≤ -4) := by
    intro s0 i0 hi0 z0 ⟨h1, h2, h3⟩
    by_cases hc : w ⟨i0, by omega⟩ = c
    · rcases h1 hc with ⟨j, hj1, hjL, _, _, _, _, ⟨ht, hf⟩ | ⟨ht, hf⟩⟩
      · left; exact ⟨ht, by omega, by omega⟩
      · right; left; exact ⟨ht, by omega, by omega⟩
    · by_cases hsame : w ⟨i0 + 1, by omega⟩ = w ⟨i0, by omega⟩
      · rcases h2 hc hsame with ⟨_, _, _, _, _, j, δ, _, _, _, hδ | hδ, ht, _, hb0, hb2⟩
        · right; right; left; exact ⟨by omega, hb0 hδ⟩
        · right; right; right; left; exact ⟨by omega, hb2 hδ⟩
      · rcases h3 hc hsame with ⟨_, _, _, _, _, j, δ, _, _, _, hδ | hδ, ht, _, hb0, hb2⟩
        · right; right; right; right; left; exact ⟨by omega, hb0 hδ⟩
        · right; right; right; right; right; exact ⟨by omega, hb2 hδ⟩
  have hru := hrange dTu dFu (hclass (by omega) hLem_u)
  have hrv := hrange dTv dFv (hclass (by omega) hLem_v)
  -- Deduce exact integer equality `dFu = dFv`!
  have hdF_eq : dFu = dFv := by
    have hQ : 5 * M + 9 = 5 * L - 6 := by omega
    have habs : |dFu - dFv| < (5 * M + 9 : ℤ) := by
      rcases hru with ⟨hu0, hulo, huhi⟩ | ⟨hu1, hulo, huhi⟩ | ⟨hu2, hulo, huhi⟩ <;>
      rcases hrv with ⟨hv0, hvlo, hvhi⟩ | ⟨hv1, hvlo, hvhi⟩ | ⟨hv2, hvlo, hvhi⟩
      · rw [abs_lt]; constructor <;> omega
      · exfalso; rw [hu0, hv1] at hT_mod; exact absurd hT_mod (by decide)
      · exfalso; rw [hu0, hv2] at hT_mod; exact absurd hT_mod (by decide)
      · exfalso; rw [hu1, hv0] at hT_mod; exact absurd hT_mod (by decide)
      · rw [abs_lt]; constructor <;> omega
      · exfalso; rw [hu1, hv2] at hT_mod; exact absurd hT_mod (by decide)
      · exfalso; rw [hu2, hv0] at hT_mod; exact absurd hT_mod (by decide)
      · exfalso; rw [hu2, hv1] at hT_mod; exact absurd hT_mod (by decide)
      · rw [abs_lt]; constructor <;> omega
    exact eq_of_zmod_eq_of_abs_sub_lt (by omega) hF_mod habs
  -- Now eliminate all 3×3 cases of `(u-case, v-case)`!
  -- Notice `dFu = dFv` forces exact same sign, hence same kind and same `dT`!
  dsimp only [dTu, dTv] at hT_mod
  by_cases huc : w ⟨a1, by omega⟩ = c
  · -- `u` is a turn switch
    rcases hLem_u.1 huc with ⟨ju, hju1, hjuL, hi_rs_w, _, hju_ord, _, hu_pm⟩
    by_cases hvc : w ⟨k, by omega⟩ = c
    · -- Case 1: both turn switches
      rcases hLem_v.1 hvc with ⟨jv, hjv1, hjvL, hk_rs_w, _, hjv_ord, _, hv_pm⟩
      have hsp_i := (split_pairwise_lt (runStarts w) (runStarts_pairwise_lt w) a1).1 hi_rs_w
      have hsp_k := (split_pairwise_lt (runStarts w) (runStarts_pairwise_lt w) k).1 hk_rs_w
      have hju_lt : ju - 1 < (runStarts w).length := by rw [hju_ord]; exact (getElem_of_split hsp_i).1
      have hjv_lt : jv - 1 < (runStarts w).length := by rw [hjv_ord]; exact (getElem_of_split hsp_k).1
      have hget_i : (runStarts w)[ju - 1]'hju_lt = a1 := by
        have := (getElem_of_split hsp_i).2; simp only [hju_ord]; exact this
      have hget_k : (runStarts w)[jv - 1]'hjv_lt = k := by
        have := (getElem_of_split hsp_k).2; simp only [hjv_ord]; exact this
      have hjuv : ju < jv := by
        by_contra hle
        push_neg at hle
        have hdiff := pairwise_lt_getElem_add_le (runStarts w) (runStarts_pairwise_lt w)
          (jv - 1) (ju - 1) hjv_lt hju_lt (by omega)
        rw [hget_i, hget_k] at hdiff; omega
      rcases hu_pm with ⟨_, hfu⟩ | ⟨_, hfu⟩ <;> rcases hv_pm with ⟨_, hfv⟩ | ⟨_, hfv⟩ <;>
        (dsimp [dFu, dFv] at hdF_eq; omega)
    · -- `v` is insertion or removal: impossible by sign + mod 3
      by_cases hvs : w ⟨k + 1, by omega⟩ = w ⟨k, by omega⟩
      · rcases hLem_v.2.1 hvc hvs with ⟨_, _, _, _, _, _, δv, _, _, _, hδv | hδv, htv, _, hb0, hb2⟩
        · have := hb0 hδv
          rcases hu_pm with ⟨htu, hfu⟩ | ⟨htu, hfu⟩
          · rw [htu, htv, hδv] at hT_mod; simp only [Int.cast_one, Int.cast_natCast, Nat.cast_zero] at hT_mod; exact absurd hT_mod (by decide)
          · dsimp [dFu, dFv] at hdF_eq; omega
        · have := hb2 hδv
          rcases hu_pm with ⟨htu, hfu⟩ | ⟨htu, hfu⟩
          · rw [htu, htv, hδv] at hT_mod; simp only [Int.cast_one, Int.cast_natCast, Nat.cast_ofNat] at hT_mod; exact absurd hT_mod (by decide)
          · dsimp [dFu, dFv] at hdF_eq; omega
      · rcases hLem_v.2.2 hvc hvs with ⟨_, _, _, _, _, _, δv, _, _, _, hδv | hδv, htv, _, hb0, hb2⟩
        · have := hb0 hδv
          rcases hu_pm with ⟨htu, hfu⟩ | ⟨htu, hfu⟩
          · dsimp [dFu, dFv] at hdF_eq; omega
          · rw [htu, htv, hδv] at hT_mod; simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_zero, neg_zero] at hT_mod; exact absurd hT_mod (by decide)
        · have := hb2 hδv
          rcases hu_pm with ⟨htu, hfu⟩ | ⟨htu, hfu⟩
          · dsimp [dFu, dFv] at hdF_eq; omega
          · rw [htu, htv, hδv] at hT_mod; simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_ofNat] at hT_mod; exact absurd hT_mod (by decide)
  · -- `u` is insertion or removal
    by_cases hus : w ⟨a1 + 1, by omega⟩ = w ⟨a1, by omega⟩
    · -- `u` is insertion (`dFu > 0`)
      rcases hLem_u.2.1 huc hus with ⟨_, _, hdRu, _, _, ju, δu, hju1, _, hju_ord, hδu_or, htu, hfu, hbu0, hbu2⟩
      have hdFu_pos : 0 < dFu := by
        rcases hδu_or with h | h
        · have := hbu0 h; dsimp [dFu]; omega
        · have := hbu2 h; dsimp [dFu]; omega
      by_cases hvc : w ⟨k, by omega⟩ = c
      · rcases hLem_v.1 hvc with ⟨jv, hjv1, _, _, _, _, _, ⟨htv, hfv⟩ | ⟨htv, hfv⟩⟩
        · rcases hδu_or with h | h
          · rw [htu, htv, h] at hT_mod; simp only [Int.cast_one, Int.cast_natCast, Nat.cast_zero] at hT_mod; exact absurd hT_mod (by decide)
          · rw [htu, htv, h] at hT_mod; simp only [Int.cast_one, Int.cast_natCast, Nat.cast_ofNat] at hT_mod; exact absurd hT_mod (by decide)
        · dsimp [dFu, dFv] at hdF_eq; omega
      · by_cases hvs : w ⟨k + 1, by omega⟩ = w ⟨k, by omega⟩
        · -- Case 3: both insertions! Form dual intermediate `w' = suffixSwap c a1 (extWord v)`
          rcases hLem_v.2.1 hvc hvs with ⟨hkb1, _, hdRv, _, _, jv, δv, hjv1, _, hjv_ord, hδv_or, htv, hfv, hbv0, hbv2⟩
          have hT_eq : TVal (extWord u) = TVal (extWord v) := by
            rcases hδu_or with hu0 | hu2 <;> rcases hδv_or with hv0 | hv2
            · omega
            · exfalso; rw [htu, htv, hu0, hv2] at hT_mod; simp only [Int.cast_natCast, Nat.cast_zero, Nat.cast_ofNat] at hT_mod; exact absurd hT_mod (by decide)
            · exfalso; rw [htu, htv, hu2, hv0] at hT_mod; simp only [Int.cast_natCast, Nat.cast_zero, Nat.cast_ofNat] at hT_mod; exact absurd hT_mod (by decide)
            · omega
          have hF_eq : FVal (extWord u) = FVal (extWord v) := by dsimp [dFu, dFv] at hdF_eq; omega
          have hR_eq : runCountExt (extWord u) = runCountExt (extWord v) := by omega
          -- Dual intermediate sequence `w' := suffixSwap c a1 (extWord v)`
          let w' : ExtSeq m := suffixSwap c a1 (extWord v)
          have hw'_valid : IsValidSeq w' :=
            suffixSwap_valid c (by omega) (by omega) (extWord_valid v)
          have hv_from_w' : extWord v = suffixSwap c a1 w' :=
            (suffixSwap_involutive c a1 (extWord v)).symm
          have hu_from_w' : extWord u = suffixSwap c (b1 + 1) w' := by
            funext idx
            rw [hu_from_w]
            simp only [w', hv_from_w, suffixSwap]
            by_cases h1 : (b1 + 1) + 1 ≤ idx.val
            · simp only [h1, show a1 + 1 ≤ idx.val by omega, ↓reduceIte]
              exact (swapOther_involutive c _).symm
            · simp [h1]
          have hw'_a1_prev : w' ⟨a1, by omega⟩ = w ⟨a1, by omega⟩ := by
            simp only [w', hv_from_w, suffixSwap, show ¬ (a1 + 1 ≤ a1) by omega,
              show ¬ ((b1 + 1) + 1 ≤ a1) by omega, ↓reduceIte]
          have hw'_a1_curr : w' ⟨a1 + 1, by omega⟩ = swapOther c (w ⟨a1 + 1, by omega⟩) := by
            simp only [w', hv_from_w, suffixSwap, le_rfl,
              show ¬ ((b1 + 1) + 1 ≤ a1 + 1) by omega, ↓reduceIte]
          have hw'_a1_ne : w' ⟨a1 + 1, by omega⟩ ≠ c := by
            rw [hw'_a1_curr]; exact swapOther_ne_fixed hi_ne
          have hw'_a1_prev_ne : w' ⟨a1, by omega⟩ ≠ c := by
            rw [hw'_a1_prev]; exact huc
          have hw'_a1_diff : w' ⟨a1 + 1, by omega⟩ ≠ w' ⟨a1, by omega⟩ := by
            rw [hw'_a1_curr, hw'_a1_prev, hus]
            intro heq; exact huc ((swapOther_eq_self_iff c _).mp heq)
          have hw'_ge_b1 : ∀ (idx : ℕ) (hidx : idx < m + 5), (b1 + 1) + 1 ≤ idx →
              w' ⟨idx, hidx⟩ = w ⟨idx, hidx⟩ := by
            intro idx hidx hge
            simp only [w', hv_from_w, suffixSwap, show a1 + 1 ≤ idx by omega, hge, ↓reduceIte]
            exact swapOther_involutive c _
          have hw'_k_ne : w' ⟨k + 1, by omega⟩ ≠ c := by
            rw [hw'_ge_b1 (k + 1) (by omega) (by omega)]; exact hk_ne
          have hw'_k_min : ∀ (r : ℕ) (_ : b1 + 1 ≤ r) (_ : r < k), w' ⟨r + 1, by omega⟩ = c := by
            intro r hr1 hr2
            rw [hw'_ge_b1 (r + 1) (by omega) (by omega)]; exact hk_min r hr1 hr2
          -- Apply Lemma 2 to `w' → extWord v` (removal at `a1`) and `w' → extWord u` (at `k`)
          have hLem'_v := suffix_transposition_action hm1 hmM c (s := a1) (by omega) (by omega)
            hw'_valid le_rfl (by omega) hw'_a1_ne (fun r hr1 hr2 => by omega)
          rw [← hv_from_w'] at hLem'_v
          rcases hLem'_v.2.2 hw'_a1_prev_ne hw'_a1_diff with
            ⟨_, _, hdRv', ha1_rs_w', _, jv', δv', hjv'1, _, hjv'_ord, hδv'_or, htv', hfv', _, _⟩
          have hLem'_u := suffix_transposition_action hm1 hmM c (s := b1 + 1) (by omega) (by omega)
            hw'_valid hk_ge hk_le hw'_k_ne hw'_k_min
          rw [← hu_from_w'] at hLem'_u
          -- Since `runCountExt (extWord u) = runCountExt (extWord v) = runCountExt w' - 1`,
          -- `w' → extWord u` MUST be a removal!
          have hw'_k_prev_ne : w' ⟨k, by omega⟩ ≠ c := by
            intro hc
            rcases hLem'_u.1 hc with ⟨_, _, _, _, _, _, hdRu', _⟩
            omega
          have hw'_k_diff : w' ⟨k + 1, by omega⟩ ≠ w' ⟨k, by omega⟩ := by
            intro hs
            rcases hLem'_u.2.1 hw'_k_prev_ne hs with ⟨_, _, hdRu', _⟩
            omega
          rcases hLem'_u.2.2 hw'_k_prev_ne hw'_k_diff with
            ⟨_, _, _, hk_rs_w', _, ju', δu', hju'1, _, hju'_ord, hδu'_or, htu', hfu', _, _⟩
          have hδ'_eq : δv' = δu' := by omega
          subst hδ'_eq
          have hlt := no_two_equal_removals hm1 hmM (w := w') (δ := δv') hik
            ha1_rs_w' hk_rs_w' hjv'_ord hju'_ord hjv'1 hju'1
          omega
        · -- `v` is removal (`dFv < 0`), contradicting `dFu = dFv > 0`
          rcases hLem_v.2.2 hvc hvs with ⟨_, _, _, _, _, _, δv, _, _, _, hδv | hδv, _, _, hb0, hb2⟩
          · have := hb0 hδv; dsimp [dFu, dFv] at hdF_eq; omega
          · have := hb2 hδv; dsimp [dFu, dFv] at hdF_eq; omega
    · -- `u` is removal (`dFu < 0`)
      rcases hLem_u.2.2 huc hus with ⟨_, _, _, hi_rs_w, _, ju, δu, hju1, _, hju_ord, hδu_or, htu, hfu, hbu0, hbu2⟩
      have hdFu_neg : dFu < 0 := by
        rcases hδu_or with h | h
        · have := hbu0 h; dsimp [dFu]; omega
        · have := hbu2 h; dsimp [dFu]; omega
      by_cases hvc : w ⟨k, by omega⟩ = c
      · rcases hLem_v.1 hvc with ⟨jv, hjv1, _, _, _, _, _, ⟨htv, hfv⟩ | ⟨htv, hfv⟩⟩
        · dsimp [dFu, dFv] at hdF_eq; omega
        · rcases hδu_or with h | h
          · rw [htu, htv, h] at hT_mod; simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_zero, neg_zero] at hT_mod; exact absurd hT_mod (by decide)
          · rw [htu, htv, h] at hT_mod; simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_ofNat] at hT_mod; exact absurd hT_mod (by decide)
      · by_cases hvs : w ⟨k + 1, by omega⟩ = w ⟨k, by omega⟩
        · rcases hLem_v.2.1 hvc hvs with ⟨_, _, _, _, _, _, δv, _, _, _, hδv | hδv, _, _, hb0, hb2⟩
          · have := hb0 hδv; dsimp [dFu, dFv] at hdF_eq; omega
          · have := hb2 hδv; dsimp [dFu, dFv] at hdF_eq; omega
        · -- Case 2: both removals!
          rcases hLem_v.2.2 hvc hvs with ⟨_, _, _, hk_rs_w, _, jv, δv, hjv1, _, hjv_ord, hδv_or, htv, hfv, _, _⟩
          have hδ_eq : δu = δv := by
            rcases hδu_or with hu0 | hu2 <;> rcases hδv_or with hv0 | hv2
            · omega
            · exfalso; rw [htu, htv, hu0, hv2] at hT_mod; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_zero, Nat.cast_ofNat, neg_zero] at hT_mod; exact absurd hT_mod (by decide)
            · exfalso; rw [htu, htv, hu2, hv0] at hT_mod; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_zero, Nat.cast_ofNat, neg_zero] at hT_mod; exact absurd hT_mod (by decide)
            · omega
          subst hδ_eq
          have hlt := no_two_equal_removals hm1 hmM (w := w) (δ := δu) hik
            hi_rs_w hk_rs_w hju_ord hjv_ord hju1 hjv1
          dsimp [dFu, dFv] at hdF_eq
          omega

end Theorem1

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
