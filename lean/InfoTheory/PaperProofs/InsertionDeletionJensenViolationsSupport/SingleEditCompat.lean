import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.ChannelBasics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact Finite-$n$ Single-Edit Compatibility Equivalence (Lemma 2)

Formalizes Lemma 2 of *Fixed-Blocklength Jensen Violations, Exact Asymptotics, and Boundary
Convexity for the Insertion--Deletion Channel*:
- `delCompat`, `insCompat`, `M_D`, `M_I`
- Contiguous interval property for both deletion and Gallager replacement
- Exact finite-$n$ distribution equivalence `M_D(j) =^d M_I(j) =^d 1 + L_{j-1} + R_{n-j}` via
  explicit triangular `F_2`-linear bijections
- `c_n = E[log2 M_D(J)] = E[log2 M_I(J)] → c = ∑_{m=1}^∞ m 2^{-(m+1)} log2 m`
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators
open InfoTheory InfoTheory.Problems.InsertionDeletionChannel

private lemma bool_xor_eq_false (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ## Single-edit output lists and compatibility sets -/

/-- Output list of deleting position `k` from `x : Fin n → Bool`. -/
def delOutList {n : ℕ} (x : Fin n → Bool) (k : Fin n) : List Bool :=
  idsOutList (List.ofFn x) (List.ofFn (Function.update (fun _ => Edit.K) k Edit.D))
    (List.ofFn (fun _ : Fin n => (false, false)))

/-- Output list of replacing position `k` in `x : Fin n → Bool` by `(b1, b2)`. -/
def insOutList {n : ℕ} (x : Fin n → Bool) (k : Fin n) (b1 b2 : Bool) : List Bool :=
  idsOutList (List.ofFn x) (List.ofFn (Function.update (fun _ => Edit.K) k Edit.I))
    (List.ofFn (fun _ : Fin n => (b1, b2)))

/-- Set of deletion positions compatible with deleting position `j` from `x`. -/
def delCompat {n : ℕ} (x : Fin n → Bool) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => delOutList x k = delOutList x j)

/-- Set of replacement positions compatible with replacing position `j` in `x` by `(b1, b2)`. -/
def insCompat {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b1 b2 : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun k => ∃ c1 c2 : Bool, insOutList x k c1 c2 = insOutList x j b1 b2)

/-- Number of compatible deletion positions `M_{D,n}(j)`. -/
def M_D (n : ℕ) (x : Fin n → Bool) (j : Fin n) : ℕ :=
  (delCompat x j).card

/-- Number of compatible replacement positions `M_{I,n}(j)`. -/
def M_I (n : ℕ) (x : Fin n → Bool) (j : Fin n) (b1 b2 : Bool) : ℕ :=
  (insCompat x j b1 b2).card

/-! ## Explicit list formulas for `delOutList` and `insOutList` -/

private lemma idsOutList_allK {n : ℕ} (x : Fin n → Bool) (r : Fin n → Bool × Bool) :
    idsOutList (List.ofFn x) (List.ofFn (fun _ : Fin n => Edit.K)) (List.ofFn r) = List.ofFn x := by
  induction n with
  | zero => simp [idsOutList]
  | succ m ih =>
    simp only [List.ofFn_succ, idsOutList, editOut, List.singleton_append]
    congr 1
    exact ih (fun i => x i.succ) (fun i => r i.succ)

lemma delOutList_eq_eraseIdx {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    delOutList x k = (List.ofFn x).eraseIdx k.val := by
  induction n with
  | zero => exact k.elim0
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [delOutList, List.ofFn_succ, idsOutList, Function.update_self, editOut,
        List.nil_append, Fin.val_zero, List.eraseIdx_zero, List.tail_cons]
      have hupd : (fun i : Fin m => Function.update (fun _ : Fin (m + 1) => Edit.K) 0 Edit.D i.succ) =
          fun _ => Edit.K := by
        ext i; simp [Function.update_of_ne (Fin.succ_ne_zero i)]
      rw [hupd, idsOutList_allK]
    | succ k' =>
      simp only [delOutList, List.ofFn_succ, idsOutList, Fin.val_succ, List.eraseIdx_cons_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero k').symm]
      simp only [editOut, List.singleton_append]
      congr 1
      have hupd : (fun i : Fin m => Function.update (fun _ : Fin (m + 1) => Edit.K) k'.succ Edit.D i.succ) =
          Function.update (fun _ : Fin m => Edit.K) k' Edit.D := by
        ext i
        by_cases hi : i = k'
        · subst hi; simp
        · rw [Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)), Function.update_of_ne hi]
      rw [hupd]
      exact ih (fun i => x i.succ) k'

lemma insOutList_eq_append {n : ℕ} (x : Fin n → Bool) (k : Fin n) (b1 b2 : Bool) :
    insOutList x k b1 b2 =
      (List.ofFn x).take k.val ++ [b1, b2] ++ (List.ofFn x).drop (k.val + 1) := by
  induction n with
  | zero => exact k.elim0
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [insOutList, List.ofFn_succ, idsOutList, Function.update_self, editOut,
        Fin.val_zero, List.take_zero, List.nil_append, List.drop_succ_cons,
        List.drop_zero, List.cons_append]
      have hupd : (fun i : Fin m => Function.update (fun _ : Fin (m + 1) => Edit.K) 0 Edit.I i.succ) =
          fun _ => Edit.K := by
        ext i; simp [Function.update_of_ne (Fin.succ_ne_zero i)]
      rw [hupd, idsOutList_allK]
    | succ k' =>
      simp only [insOutList, List.ofFn_succ, idsOutList, Fin.val_succ, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
      rw [Function.update_of_ne (Fin.succ_ne_zero k').symm]
      simp only [editOut, List.singleton_append]
      congr 1
      have hupd : (fun i : Fin m => Function.update (fun _ : Fin (m + 1) => Edit.K) k'.succ Edit.I i.succ) =
          Function.update (fun _ : Fin m => Edit.K) k' Edit.I := by
        ext i
        by_cases hi : i = k'
        · subst hi; simp
        · rw [Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)), Function.update_of_ne hi]
      rw [hupd]
      exact ih (fun i => x i.succ) k'

lemma delOutList_length {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    (delOutList x k).length = n - 1 := by
  rw [delOutList_eq_eraseIdx, List.length_eraseIdx_of_lt (by simp [k.isLt]), List.length_ofFn]

lemma delOutList_getElem {n : ℕ} (x : Fin n → Bool) (k : Fin n) (i : ℕ) (hi : i < n - 1) :
    (delOutList x k)[i]'(by rw [delOutList_length]; exact hi) =
      if h : i < k.val then x ⟨i, by omega⟩ else x ⟨i + 1, by omega⟩ := by
  have h1 : (delOutList x k)[i]'(by rw [delOutList_length]; exact hi) =
      ((List.ofFn x).eraseIdx k.val)[i]'(by rw [List.length_eraseIdx_of_lt (by simp [k.isLt]), List.length_ofFn]; exact hi) := by
    simp [delOutList_eq_eraseIdx]
  rw [h1, List.getElem_eraseIdx]
  split_ifs with h <;> simp

lemma insOutList_length {n : ℕ} (x : Fin n → Bool) (k : Fin n) (b1 b2 : Bool) :
    (insOutList x k b1 b2).length = n + 1 := by
  rw [insOutList_eq_append]
  simp only [List.length_append, List.length_take, List.length_ofFn, List.length_cons,
    List.length_nil, List.length_drop]
  have := k.isLt; omega

lemma insOutList_getElem {n : ℕ} (x : Fin n → Bool) (k : Fin n) (b1 b2 : Bool)
    (i : ℕ) (hi : i < n + 1) :
    (insOutList x k b1 b2)[i]'(by rw [insOutList_length]; exact hi) =
      if h1 : i < k.val then x ⟨i, by omega⟩
      else if h2 : i = k.val then b1
      else if h3 : i = k.val + 1 then b2
      else x ⟨i - 1, by omega⟩ := by
  have hlen_take : ((List.ofFn x).take k.val).length = k.val := by
    rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left (Nat.le_of_lt k.isLt)
  have h1 : (insOutList x k b1 b2)[i]'(by rw [insOutList_length]; exact hi) =
      ((List.ofFn x).take k.val ++ [b1, b2] ++ (List.ofFn x).drop (k.val + 1))[i]'(by
        rw [← insOutList_eq_append, insOutList_length]; exact hi) := by
    simp [insOutList_eq_append]
  rw [h1]
  by_cases c1 : i < k.val
  · simp only [c1, dite_true]
    rw [List.getElem_append_left (by simp [hlen_take]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
  · simp only [c1, dite_false]
    by_cases c2 : i = k.val
    · subst c2; simp only [dite_true]
      rw [List.getElem_append_left (by simp [hlen_take]),
        List.getElem_append_right (by omega)]
      simp [hlen_take]
    · simp only [c2, dite_false]
      by_cases c3 : i = k.val + 1
      · subst c3; simp only [dite_true]
        rw [List.getElem_append_left (by simp [hlen_take]),
          List.getElem_append_right (by omega)]
        simp [hlen_take]
      · simp only [c3, dite_false]
        rw [List.getElem_append_right (by simp [hlen_take]; omega), List.getElem_drop,
          List.getElem_ofFn]
        congr 1; apply Fin.ext; simp [hlen_take]; omega

/-! ## Leading-false run length (`zeroPrefix`) and compatibility characterizations -/

/-- Number of leading `false` entries in `v : Fin m → Bool`. -/
def zeroPrefix {m : ℕ} (v : Fin m → Bool) : ℕ :=
  match m with
  | 0 => 0
  | _ + 1 => if v 0 = false then 1 + zeroPrefix (fun i => v i.succ) else 0

lemma zeroPrefix_le {m : ℕ} (v : Fin m → Bool) : zeroPrefix v ≤ m := by
  induction m with
  | zero => simp [zeroPrefix]
  | succ k ih =>
    simp only [zeroPrefix]
    split_ifs
    · have := ih (fun i => v i.succ); omega
    · omega

lemma lt_zeroPrefix_iff {m : ℕ} (v : Fin m → Bool) (r : ℕ) :
    r ≤ zeroPrefix v ↔ r ≤ m ∧ ∀ i : Fin m, i.val < r → v i = false := by
  induction m generalizing r with
  | zero =>
    simp only [zeroPrefix, Nat.le_zero, Fin.isEmpty', IsEmpty.forall_iff, and_true]
  | succ k ih =>
    simp only [zeroPrefix]
    cases r with
    | zero =>
      split_ifs <;> simp
    | succ r' =>
      split_ifs with h0
      · rw [Nat.add_comm 1, Nat.succ_le_succ_iff, ih (fun i => v i.succ) r']
        constructor
        · rintro ⟨hr, hall⟩
          refine ⟨by omega, fun i hi => ?_⟩
          cases i using Fin.cases with
          | zero => exact h0
          | succ i' => exact hall i' (by simpa using hi)
        · rintro ⟨hr, hall⟩
          exact ⟨by omega, fun i' hi' => hall i'.succ (by simpa using hi')⟩
      · constructor
        · intro h; omega
        · rintro ⟨_, hall⟩
          exact absurd (hall 0 (Nat.zero_lt_succ r')) h0

/-- Deletion compatibility XOR bits to the left of `j`. -/
def delLeftBits {n : ℕ} (x : Fin n → Bool) (j : Fin n) : Fin j.val → Bool :=
  fun r => xor (x ⟨j.val - 1 - r.val, by omega⟩) (x ⟨j.val - r.val, by omega⟩)

/-- Deletion compatibility XOR bits to the right of `j`. -/
def delRightBits {n : ℕ} (x : Fin n → Bool) (j : Fin n) : Fin (n - 1 - j.val) → Bool :=
  fun s => xor (x ⟨j.val + 1 + s.val, by omega⟩) (x ⟨j.val + s.val, by omega⟩)

/-- Insertion compatibility XOR bits to the left of `j`. -/
def insLeftBits {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b1 b2 : Bool) : Fin j.val → Bool :=
  fun r =>
    if hr0 : r.val = 0 then xor b2 (x j)
    else if hr1 : r.val = 1 then xor (x ⟨j.val - 1, by omega⟩) b1
    else xor (x ⟨j.val - r.val, by omega⟩) (x ⟨j.val - r.val + 1, by omega⟩)

/-- Insertion compatibility XOR bits to the right of `j`. -/
def insRightBits {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b1 b2 : Bool) : Fin (n - 1 - j.val) → Bool :=
  fun s =>
    if hs0 : s.val = 0 then xor b1 (x j)
    else if hs1 : s.val = 1 then xor (x ⟨j.val + 1, by omega⟩) b2
    else xor (x ⟨j.val + s.val, by omega⟩) (x ⟨j.val + s.val - 1, by omega⟩)

lemma mem_delCompat_iff {n : ℕ} (x : Fin n → Bool) (j k : Fin n) :
    k ∈ delCompat x j ↔
      j.val - zeroPrefix (delLeftBits x j) ≤ k.val ∧
      k.val ≤ j.val + zeroPrefix (delRightBits x j) := by
  simp only [delCompat, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.ext_getElem_iff]
  simp only [delOutList_length, true_and]
  by_cases hkj : k.val ≤ j.val
  · have hright : k.val ≤ j.val + zeroPrefix (delRightBits x j) := by omega
    have hzp_le : zeroPrefix (delLeftBits x j) ≤ j.val := zeroPrefix_le _
    rw [and_iff_left hright]
    have h1 : j.val - zeroPrefix (delLeftBits x j) ≤ k.val ↔
        j.val - k.val ≤ zeroPrefix (delLeftBits x j) := by omega
    rw [h1, lt_zeroPrefix_iff]
    constructor
    · intro heq
      refine ⟨by omega, fun r hr => ?_⟩
      simp only [delLeftBits, bool_xor_eq_false]
      have hi : j.val - 1 - r.val < n - 1 := by omega
      have hget := heq (j.val - 1 - r.val) hi hi
      rw [delOutList_getElem x k _ hi, delOutList_getElem x j _ hi] at hget
      have hc1 : ¬ (j.val - 1 - r.val < k.val) := by omega
      have hc2 : j.val - 1 - r.val < j.val := by omega
      simp only [hc1, hc2, dite_false, dite_true] at hget
      have hidx : j.val - 1 - r.val + 1 = j.val - r.val := by omega
      simpa [hidx] using hget.symm
    · rintro ⟨_, hall⟩ i hi _
      rw [delOutList_getElem x k _ hi, delOutList_getElem x j _ hi]
      by_cases h1 : i < k.val
      · have h2 : i < j.val := by omega
        simp [h1, h2]
      · by_cases h2 : i < j.val
        · simp only [h1, h2, dite_false, dite_true]
          have hr : j.val - 1 - i < j.val := by omega
          have hbit := hall ⟨j.val - 1 - i, hr⟩ (by dsimp; omega)
          simp only [delLeftBits, bool_xor_eq_false] at hbit
          have ha : j.val - 1 - (j.val - 1 - i) = i := by omega
          have hb : j.val - (j.val - 1 - i) = i + 1 := by omega
          simpa [ha, hb] using hbit.symm
        · simp [h1, h2]
  · have hleft : j.val - zeroPrefix (delLeftBits x j) ≤ k.val := by omega
    rw [and_iff_right hleft]
    have h1 : k.val ≤ j.val + zeroPrefix (delRightBits x j) ↔
        k.val - j.val ≤ zeroPrefix (delRightBits x j) := by omega
    rw [h1, lt_zeroPrefix_iff]
    constructor
    · intro heq
      refine ⟨by omega, fun s hs => ?_⟩
      simp only [delRightBits, bool_xor_eq_false]
      have hi : j.val + s.val < n - 1 := by omega
      have hget := heq (j.val + s.val) hi hi
      rw [delOutList_getElem x k _ hi, delOutList_getElem x j _ hi] at hget
      have hc1 : j.val + s.val < k.val := by omega
      have hc2 : ¬ (j.val + s.val < j.val) := by omega
      simp only [hc1, hc2, dite_true, dite_false] at hget
      have hidx : j.val + s.val + 1 = j.val + 1 + s.val := by omega
      simpa [hidx] using hget.symm
    · rintro ⟨_, hall⟩ i hi _
      rw [delOutList_getElem x k _ hi, delOutList_getElem x j _ hi]
      by_cases h1 : i < j.val
      · have h2 : i < k.val := by omega
        simp [h1, h2]
      · by_cases h2 : i < k.val
        · simp only [h1, h2, dite_true, dite_false]
          have hs : i - j.val < n - 1 - j.val := by omega
          have hbit := hall ⟨i - j.val, hs⟩ (by dsimp; omega)
          simp only [delRightBits, bool_xor_eq_false] at hbit
          have ha : j.val + 1 + (i - j.val) = i + 1 := by omega
          have hb : j.val + (i - j.val) = i := by omega
          simpa [ha, hb] using hbit.symm
        · simp [h1, h2]

lemma mem_insCompat_iff {n : ℕ} (x : Fin n → Bool) (j k : Fin n) (b1 b2 : Bool) :
    k ∈ insCompat x j b1 b2 ↔
      j.val - zeroPrefix (insLeftBits x j b1 b2) ≤ k.val ∧
      k.val ≤ j.val + zeroPrefix (insRightBits x j b1 b2) := by
  simp only [insCompat, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex : (∃ c1 c2 : Bool, insOutList x k c1 c2 = insOutList x j b1 b2) ↔
      (∀ i : ℕ, (hi : i < n + 1) → i ≠ k.val → i ≠ k.val + 1 →
        (if h1 : i < k.val then x ⟨i, by omega⟩ else x ⟨i - 1, by omega⟩) =
        (insOutList x j b1 b2)[i]'(by rw [insOutList_length]; exact hi)) := by
    constructor
    · rintro ⟨c1, c2, heq⟩ i hi hne1 hne2
      have hget : (insOutList x k c1 c2)[i]'(by rw [insOutList_length]; exact hi) =
          (insOutList x j b1 b2)[i]'(by rw [insOutList_length]; exact hi) := by
        simp [heq]
      rw [insOutList_getElem x k c1 c2 i hi] at hget
      by_cases h1 : i < k.val
      · simpa [h1] using hget
      · simpa [h1, hne1, hne2] using hget
    · intro hall
      refine ⟨(insOutList x j b1 b2)[k.val]'(by rw [insOutList_length]; omega),
              (insOutList x j b1 b2)[k.val + 1]'(by rw [insOutList_length]; omega), ?_⟩
      rw [List.ext_getElem_iff]
      refine ⟨by simp [insOutList_length], fun i hi _ => ?_⟩
      rw [insOutList_length] at hi
      rw [insOutList_getElem x k _ _ i hi]
      by_cases h1 : i < k.val
      · simp only [h1, dite_true]
        simpa [h1] using hall i hi (by omega) (by omega)
      · by_cases h2 : i = k.val
        · subst h2; simp
        · by_cases h3 : i = k.val + 1
          · subst h3; simp [h1, h2]
          · simp only [h1, h2, h3, dite_false]
            simpa [h1] using hall i hi h2 h3
  rw [hex]
  by_cases hkj : k.val ≤ j.val
  · have hright : k.val ≤ j.val + zeroPrefix (insRightBits x j b1 b2) := by omega
    have hzp_le : zeroPrefix (insLeftBits x j b1 b2) ≤ j.val := zeroPrefix_le _
    rw [and_iff_left hright]
    have h1 : j.val - zeroPrefix (insLeftBits x j b1 b2) ≤ k.val ↔
        j.val - k.val ≤ zeroPrefix (insLeftBits x j b1 b2) := by omega
    rw [h1, lt_zeroPrefix_iff]
    constructor
    · intro hall
      refine ⟨by omega, fun r hr => ?_⟩
      simp only [insLeftBits]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceDIte, bool_xor_eq_false]
        have h := hall (j.val + 1) (by omega) (by omega) (by omega)
        rw [insOutList_getElem x j b1 b2 (j.val + 1) (by omega)] at h
        have hc : ¬ (j.val + 1 < k.val) := by omega
        have hc1 : ¬ (j.val + 1 < j.val) := by omega
        have hc2 : ¬ (j.val + 1 = j.val) := by omega
        simp only [hc, hc1, hc2, dite_false, dite_true, Nat.add_sub_cancel] at h
        exact h.symm
      · by_cases hr1 : r.val = 1
        · simp only [hr0, hr1, one_ne_zero, ↓reduceDIte, bool_xor_eq_false]
          have h := hall j.val (by omega) (by omega) (by omega)
          rw [insOutList_getElem x j b1 b2 j.val (by omega)] at h
          have hc : ¬ (j.val < k.val) := by omega
          have hc1 : ¬ (j.val < j.val) := by omega
          simp only [hc, hc1, dite_false, dite_true] at h
          exact h
        · simp only [hr0, hr1, ↓reduceDIte, bool_xor_eq_false]
          have h := hall (j.val - r.val + 1) (by omega) (by omega) (by omega)
          rw [insOutList_getElem x j b1 b2 (j.val - r.val + 1) (by omega)] at h
          have hc : ¬ (j.val - r.val + 1 < k.val) := by omega
          have hc1 : j.val - r.val + 1 < j.val := by omega
          simp only [hc, hc1, dite_false, dite_true] at h
          have hidx : j.val - r.val + 1 - 1 = j.val - r.val := by omega
          simpa [hidx] using h
    · rintro ⟨_, hall⟩ i hi hne1 hne2
      rw [insOutList_getElem x j b1 b2 i hi]
      by_cases h1 : i < k.val
      · have h2 : i < j.val := by omega
        simp [h1, h2]
      · simp only [h1, dite_false]
        by_cases h2 : i < j.val
        · simp only [h2, dite_true]
          have hr : j.val - i + 1 < j.val := by omega
          have hbit := hall ⟨j.val - i + 1, hr⟩ (by dsimp; omega)
          simp only [insLeftBits] at hbit
          have hr0 : ¬ (j.val - i + 1 = 0) := by omega
          have hr1 : ¬ (j.val - i + 1 = 1) := by omega
          simp only [hr0, hr1, ↓reduceDIte, bool_xor_eq_false] at hbit
          have ha : j.val - (j.val - i + 1) = i - 1 := by omega
          have hb : j.val - (j.val - i + 1) + 1 = i := by omega
          simp only [ha] at hbit
          have hsub : i - 1 + 1 = i := by omega
          simpa [hsub] using hbit
        · by_cases h3 : i = j.val
          · subst h3
            simp only [h2, dite_false, dite_true]
            have hbit := hall ⟨1, by omega⟩ (by dsimp; omega)
            simp only [insLeftBits, one_ne_zero, ↓reduceDIte, bool_xor_eq_false] at hbit
            exact hbit
          · by_cases h4 : i = j.val + 1
            · subst h4
              simp only [h2, h3, dite_false, dite_true, Nat.add_sub_cancel]
              have hbit := hall ⟨0, by omega⟩ (by dsimp; omega)
              simp only [insLeftBits, ↓reduceDIte, bool_xor_eq_false] at hbit
              exact hbit.symm
            · simp [h2, h3, h4]
  · have hleft : j.val - zeroPrefix (insLeftBits x j b1 b2) ≤ k.val := by omega
    rw [and_iff_right hleft]
    have h1 : k.val ≤ j.val + zeroPrefix (insRightBits x j b1 b2) ↔
        k.val - j.val ≤ zeroPrefix (insRightBits x j b1 b2) := by omega
    rw [h1, lt_zeroPrefix_iff]
    constructor
    · intro hall
      refine ⟨by omega, fun s hs => ?_⟩
      simp only [insRightBits]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceDIte, bool_xor_eq_false]
        have h := hall j.val (by omega) (by omega) (by omega)
        rw [insOutList_getElem x j b1 b2 j.val (by omega)] at h
        have hc : j.val < k.val := by omega
        have hc1 : ¬ (j.val < j.val) := by omega
        simp only [hc, hc1, dite_true, dite_false] at h
        exact h.symm
      · by_cases hs1 : s.val = 1
        · simp only [hs0, hs1, one_ne_zero, ↓reduceDIte, bool_xor_eq_false]
          have h := hall (j.val + 1) (by omega) (by omega) (by omega)
          rw [insOutList_getElem x j b1 b2 (j.val + 1) (by omega)] at h
          have hc : j.val + 1 < k.val := by omega
          have hc1 : ¬ (j.val + 1 < j.val) := by omega
          have hc2 : ¬ (j.val + 1 = j.val) := by omega
          simp only [hc, hc1, hc2, dite_true, dite_false] at h
          exact h
        · simp only [hs0, hs1, ↓reduceDIte, bool_xor_eq_false]
          have h := hall (j.val + s.val) (by omega) (by omega) (by omega)
          rw [insOutList_getElem x j b1 b2 (j.val + s.val) (by omega)] at h
          have hc : j.val + s.val < k.val := by omega
          have hc1 : ¬ (j.val + s.val < j.val) := by omega
          have hc2 : ¬ (j.val + s.val = j.val) := by omega
          have hc3 : ¬ (j.val + s.val = j.val + 1) := by omega
          simp only [hc, hc1, hc2, hc3, dite_true, dite_false] at h
          exact h
    · rintro ⟨_, hall⟩ i hi hne1 hne2
      rw [insOutList_getElem x j b1 b2 i hi]
      by_cases h1 : i < j.val
      · have h2 : i < k.val := by omega
        simp [h1, h2]
      · by_cases h2 : i < k.val
        · simp only [h1, h2, dite_true, dite_false]
          by_cases h3 : i = j.val
          · subst h3
            simp only [dite_true]
            have hbit := hall ⟨0, by omega⟩ (by dsimp; omega)
            simp only [insRightBits, ↓reduceDIte, bool_xor_eq_false] at hbit
            exact hbit.symm
          · by_cases h4 : i = j.val + 1
            · subst h4
              simp only [h3, dite_false, dite_true]
              have hbit := hall ⟨1, by omega⟩ (by dsimp; omega)
              simp only [insRightBits, one_ne_zero, ↓reduceDIte, bool_xor_eq_false] at hbit
              exact hbit
            · simp only [h3, h4, dite_false]
              have hbit := hall ⟨i - j.val, by omega⟩ (by dsimp; omega)
              simp only [insRightBits] at hbit
              have hs0 : ¬ (i - j.val = 0) := by omega
              have hs1 : ¬ (i - j.val = 1) := by omega
              simp only [hs0, hs1, ↓reduceDIte, bool_xor_eq_false] at hbit
              have ha : j.val + (i - j.val) = i := by omega
              have hb : j.val + (i - j.val) - 1 = i - 1 := by omega
              simpa [ha, hb] using hbit
        · have h3 : ¬ (i = j.val) := by omega
          have h4 : ¬ (i = j.val + 1) := by omega
          simp [h1, h2, h3, h4]

/-! ## Contiguous interval property and cardinality formulas -/

/-- Lemma 2 (contiguous interval property for deletion): `delCompat x j` is a contiguous interval
containing `j`. -/
theorem delCompat_interval {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    j ∈ delCompat x j ∧
    ∀ k1 k2 k3 : Fin n, k1 ∈ delCompat x j → k3 ∈ delCompat x j → k1 ≤ k2 → k2 ≤ k3 →
      k2 ∈ delCompat x j := by
  refine ⟨by rw [mem_delCompat_iff]; omega, fun k1 k2 k3 h1 h3 h12 h23 => ?_⟩
  rw [mem_delCompat_iff] at h1 h3 ⊢
  exact ⟨le_trans h1.1 h12, le_trans h23 h3.2⟩

/-- Lemma 2 (contiguous interval property for Gallager replacement): `insCompat x j b1 b2` is a
contiguous interval containing `j`. -/
theorem insCompat_interval {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b1 b2 : Bool) :
    j ∈ insCompat x j b1 b2 ∧
    ∀ k1 k2 k3 : Fin n, k1 ∈ insCompat x j b1 b2 → k3 ∈ insCompat x j b1 b2 → k1 ≤ k2 → k2 ≤ k3 →
      k2 ∈ insCompat x j b1 b2 := by
  refine ⟨by rw [mem_insCompat_iff]; omega, fun k1 k2 k3 h1 h3 h12 h23 => ?_⟩
  rw [mem_insCompat_iff] at h1 h3 ⊢
  exact ⟨le_trans h1.1 h12, le_trans h23 h3.2⟩

private lemma card_fin_interval {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b < n) :
    (Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ b)).card = b - a + 1 := by
  have himg : Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ b) =
      (Finset.Icc a b).attach.image (fun m => ⟨m.val, by have := (Finset.mem_Icc.mp m.prop).2; omega⟩) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Finset.mem_Icc, Subtype.exists]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k.val, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨m, ⟨h1, h2⟩, hm⟩; cases hm; exact ⟨h1, h2⟩
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Icc]; omega
  · intro x y h; exact Subtype.ext (congrArg Fin.val h)

lemma M_D_eq {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    M_D n x j = 1 + zeroPrefix (delLeftBits x j) + zeroPrefix (delRightBits x j) := by
  have hfilt : delCompat x j =
      Finset.univ.filter (fun k : Fin n =>
        j.val - zeroPrefix (delLeftBits x j) ≤ k.val ∧
        k.val ≤ j.val + zeroPrefix (delRightBits x j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_delCompat_iff x j k
  rw [M_D, hfilt, card_fin_interval]
  · have h1 := zeroPrefix_le (delLeftBits x j)
    omega
  · omega
  · have h2 := zeroPrefix_le (delRightBits x j)
    omega

lemma M_I_eq {n : ℕ} (x : Fin n → Bool) (j : Fin n) (b1 b2 : Bool) :
    M_I n x j b1 b2 = 1 + zeroPrefix (insLeftBits x j b1 b2) + zeroPrefix (insRightBits x j b1 b2) := by
  have hfilt : insCompat x j b1 b2 =
      Finset.univ.filter (fun k : Fin n =>
        j.val - zeroPrefix (insLeftBits x j b1 b2) ≤ k.val ∧
        k.val ≤ j.val + zeroPrefix (insRightBits x j b1 b2)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_insCompat_iff x j k b1 b2
  rw [M_I, hfilt, card_fin_interval]
  · have h1 := zeroPrefix_le (insLeftBits x j b1 b2)
    omega
  · omega
  · have h2 := zeroPrefix_le (insRightBits x j b1 b2)
    omega

/-! ## Triangular `F_2`-linear bijections -/

private def prefixXor (base : Bool) : ∀ {m : ℕ}, (Fin m → Bool) → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | _ + 1, u => Fin.cons (xor (u 0) base) (prefixXor (xor (u 0) base) (fun i => u i.succ))

private lemma prefixXor_zero {m : ℕ} (base : Bool) (u : Fin (m + 1) → Bool) :
    prefixXor base u 0 = xor (u 0) base := rfl

private lemma prefixXor_succ {m : ℕ} (base : Bool) (u : Fin (m + 1) → Bool) (i : Fin m) :
    prefixXor base u i.succ = prefixXor (xor (u 0) base) (fun k => u k.succ) i := rfl

private lemma prefixXor_xor_prev {m : ℕ} (base : Bool) (u : Fin m → Bool) (i : Fin m) :
    xor (prefixXor base u i) (if h : i.val = 0 then base else prefixXor base u ⟨i.val - 1, by omega⟩) = u i := by
  induction m generalizing base with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [prefixXor_zero, Fin.val_zero, ↓reduceDIte]
      cases u 0 <;> cases base <;> rfl
    | succ i' =>
      rw [prefixXor_succ]
      cases k with
      | zero => exact i'.elim0
      | succ k' =>
        cases i' using Fin.cases with
        | zero =>
          simp only [Fin.val_succ, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel, prefixXor_zero]
          have h0 : (⟨0, Nat.zero_lt_succ (k' + 1)⟩ : Fin (k' + 2)) = 0 := rfl
          rw [h0, prefixXor_zero]
          cases u (Fin.succ 0) <;> cases u 0 <;> cases base <;> rfl
        | succ i'' =>
          have hne : ¬ ((i''.succ.succ : Fin (k' + 2)).val = 0) := by simp
          simp only [hne, ↓reduceDIte]
          have hstep := ih (xor (u 0) base) (fun r => u r.succ) i''.succ
          have hne' : ¬ (i''.succ.val = 0) := by simp
          simp only [hne', ↓reduceDIte] at hstep
          have hprev : (⟨(i''.succ.succ : Fin (k' + 2)).val - 1, by omega⟩ : Fin (k' + 2)) =
              Fin.succ ⟨i''.succ.val - 1, by omega⟩ := by
            ext; simp
          rw [hprev, prefixXor_succ]
          exact hstep

private lemma prefixXor_unique {m : ℕ} (base : Bool) (u f : Fin m → Bool)
    (hf : ∀ i : Fin m, xor (f i) (if h : i.val = 0 then base else f ⟨i.val - 1, by omega⟩) = u i) :
    f = prefixXor base u := by
  induction m generalizing base with
  | zero => ext i; exact i.elim0
  | succ k ih =>
    have hf0 : f 0 = xor (u 0) base := by
      have h0 := hf 0
      simp only [Fin.val_zero, ↓reduceDIte] at h0
      revert h0
      cases f 0 <;> cases base <;> cases u 0 <;> decide
    ext i
    cases i using Fin.cases with
    | zero => rw [prefixXor_zero]; exact hf0
    | succ i' =>
      rw [prefixXor_succ]
      cases k with
      | zero => exact i'.elim0
      | succ k' =>
        have hrec := ih (xor (u 0) base) (fun r => u r.succ) (fun r => f r.succ) (fun r => by
          have hr := hf r.succ
          cases r using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, Nat.add_sub_cancel] at hr ⊢
            rw [← hf0]; exact hr
          | succ r' =>
            have h1 : ¬ (r'.succ.val = 0) := by simp
            have h2 : ¬ (r'.succ.succ.val = 0) := by simp
            simp only [h1, h2, ↓reduceDIte] at hr ⊢
            have hprev : (⟨r'.succ.succ.val - 1, by omega⟩ : Fin (k' + 2)) =
                Fin.succ ⟨r'.succ.val - 1, by omega⟩ := by
              ext; simp
            rw [hprev] at hr
            exact hr)
        exact congrFun hrec i'

/-- Bijection between `x : Fin n → Bool` and `(x_j, delLeftBits x j, delRightBits x j)`. -/
def delEquiv (n : ℕ) (j : Fin n) :
    (Fin n → Bool) ≃ Bool × (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool) where
  toFun x := (x j, delLeftBits x j, delRightBits x j)
  invFun p := fun i =>
    if h1 : i.val < j.val then prefixXor p.1 p.2.1 ⟨j.val - 1 - i.val, by omega⟩
    else if h2 : i.val = j.val then p.1
    else prefixXor p.1 p.2.2 ⟨i.val - j.val - 1, by omega⟩
  left_inv x := by
    ext i
    dsimp only
    by_cases h1 : i.val < j.val
    · simp only [h1, ↓reduceDIte]
      have hL : (fun r : Fin j.val => x ⟨j.val - 1 - r.val, by omega⟩) = prefixXor (x j) (delLeftBits x j) := by
        apply prefixXor_unique
        intro r
        by_cases hr : r.val = 0
        · simp only [hr, ↓reduceDIte, delLeftBits, Nat.sub_zero]
        · simp only [hr, ↓reduceDIte, delLeftBits]
          have hidx : j.val - 1 - (r.val - 1) = j.val - r.val := by omega
          simp [hidx]
      have := congrFun hL ⟨j.val - 1 - i.val, by omega⟩
      have hidx : j.val - 1 - (j.val - 1 - i.val) = i.val := by omega
      simpa [hidx] using this.symm
    · by_cases h2 : i.val = j.val
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        exact congrArg x (Fin.ext h2.symm)
      · simp only [h1, h2, ↓reduceDIte]
        have hR : (fun s : Fin (n - 1 - j.val) => x ⟨j.val + 1 + s.val, by omega⟩) =
            prefixXor (x j) (delRightBits x j) := by
          apply prefixXor_unique
          intro s
          by_cases hs : s.val = 0
          · simp only [hs, ↓reduceDIte, delRightBits, Nat.add_zero]
          · simp only [hs, ↓reduceDIte, delRightBits]
            have hidx : j.val + 1 + (s.val - 1) = j.val + s.val := by omega
            simp [hidx]
        have := congrFun hR ⟨i.val - j.val - 1, by omega⟩
        have hidx : j.val + 1 + (i.val - j.val - 1) = i.val := by omega
        simpa [hidx] using this.symm
  right_inv p := by
    rcases p with ⟨xj, uL, uR⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext r
      simp only [delLeftBits]
      have h1 : j.val - 1 - r.val < j.val := by omega
      simp only [h1, ↓reduceDIte]
      have hidx1 : j.val - 1 - (j.val - 1 - r.val) = r.val := by omega
      by_cases hr : r.val = 0
      · have h2 : ¬ (j.val - r.val < j.val) := by omega
        have h3 : j.val - r.val = j.val := by omega
        simp only [h2, h3, ↓reduceDIte]
        have hp := prefixXor_xor_prev xj uL r
        simp only [hr, ↓reduceDIte] at hp
        simpa [hidx1] using hp
      · have h2 : j.val - r.val < j.val := by omega
        simp only [h2, ↓reduceDIte]
        have hidx2 : j.val - 1 - (j.val - r.val) = r.val - 1 := by omega
        have hp := prefixXor_xor_prev xj uL r
        simp only [hr, ↓reduceDIte] at hp
        simpa [hidx1, hidx2] using hp
    · ext s
      simp only [delRightBits]
      have h1 : ¬ (j.val + 1 + s.val < j.val) := by omega
      have h2 : ¬ (j.val + 1 + s.val = j.val) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx1 : j.val + 1 + s.val - j.val - 1 = s.val := by omega
      by_cases hs : s.val = 0
      · have h3 : ¬ (j.val + s.val < j.val) := by omega
        have h4 : j.val + s.val = j.val := by omega
        simp only [h3, h4, ↓reduceDIte]
        have hp := prefixXor_xor_prev xj uR s
        simp only [hs, ↓reduceDIte] at hp
        simpa [hidx1] using hp
      · have h3 : ¬ (j.val + s.val < j.val) := by omega
        have h4 : ¬ (j.val + s.val = j.val) := by omega
        simp only [h3, h4, ↓reduceDIte]
        have hidx2 : j.val + s.val - j.val - 1 = s.val - 1 := by omega
        have hp := prefixXor_xor_prev xj uR s
        simp only [hs, ↓reduceDIte] at hp
        simpa [hidx1, hidx2] using hp

/-- Triangular `F_2`-linear bijection between `(x, (b1, b2))` and
`((x_j, extraL, extraR), insLeftBits, insRightBits)` for all `n ≥ 1` and `j : Fin n`. -/
def insEquiv (n : ℕ) (j : Fin n) :
    ((Fin n → Bool) × (Bool × Bool)) ≃
      ((Bool × Bool × Bool) × (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool)) where
  toFun p :=
    let x := p.1
    let b1 := p.2.1
    let b2 := p.2.2
    let extraL := if hL : 0 < j.val then x ⟨0, by omega⟩ else b2
    let extraR := if hR : j.val + 1 < n then x ⟨n - 1, by omega⟩ else b1
    ((x j, extraL, extraR), insLeftBits x j b1 b2, insRightBits x j b1 b2)
  invFun q :=
    let xj := q.1.1
    let extraL := q.1.2.1
    let extraR := q.1.2.2
    let uL := q.2.1
    let uR := q.2.2
    let b1 := if hR : j.val + 1 < n then xor (uR ⟨0, by omega⟩) xj else extraR
    let b2 := if hL : 0 < j.val then xor (uL ⟨0, by omega⟩) xj else extraL
    let xL : Fin (j.val - 1) → Bool := prefixXor b1 (fun r => uL ⟨r.val + 1, by omega⟩)
    let xR : Fin (n - 1 - j.val - 1) → Bool := prefixXor b2 (fun s => uR ⟨s.val + 1, by omega⟩)
    let x : Fin n → Bool := fun i =>
      if h1 : i.val = 0 ∧ 0 < j.val then extraL
      else if h2 : i.val < j.val then xL ⟨j.val - 1 - i.val, by omega⟩
      else if h3 : i.val = j.val then xj
      else if h4 : i.val = n - 1 then extraR
      else xR ⟨i.val - j.val - 1, by omega⟩
    (x, (b1, b2))
  left_inv p := by
    rcases p with ⟨x, b1, b2⟩
    dsimp only
    have hb1 : (if hR : j.val + 1 < n then xor (insRightBits x j b1 b2 ⟨0, by omega⟩) (x j)
        else if hR : j.val + 1 < n then x ⟨n - 1, by omega⟩ else b1) = b1 := by
      split_ifs with hR
      · simp only [insRightBits, ↓reduceDIte]; cases b1 <;> cases x j <;> rfl
      · rfl
    have hb2 : (if hL : 0 < j.val then xor (insLeftBits x j b1 b2 ⟨0, by omega⟩) (x j)
        else if hL : 0 < j.val then x ⟨0, by omega⟩ else b2) = b2 := by
      split_ifs with hL
      · simp only [insLeftBits, ↓reduceDIte]; cases b2 <;> cases x j <;> rfl
      · rfl
    refine Prod.ext ?_ (Prod.ext hb1 hb2)
    rw [hb1, hb2]
    ext i
    by_cases h1 : i.val = 0 ∧ 0 < j.val
    · simp only [h1, ↓reduceDIte, h1.2]
      exact congrArg x (Fin.ext h1.1.symm)
    · by_cases h2 : i.val < j.val
      · simp only [h1, h2, ↓reduceDIte]
        have hL : (fun r : Fin (j.val - 1) => x ⟨j.val - 1 - r.val, by omega⟩) =
            prefixXor b1 (fun r : Fin (j.val - 1) => insLeftBits x j b1 b2 ⟨r.val + 1, by omega⟩) := by
          apply prefixXor_unique
          intro r
          by_cases hr : r.val = 0
          · simp only [hr, ↓reduceDIte, insLeftBits, Nat.zero_add, one_ne_zero, Nat.sub_zero]
          · simp only [hr, ↓reduceDIte, insLeftBits]
            have hne0 : ¬ (r.val + 1 = 0) := by omega
            have hne1 : ¬ (r.val + 1 = 1) := by omega
            simp only [hne0, hne1, ↓reduceDIte]
            congr 1
            · exact congrArg x (Fin.ext (by dsimp; omega))
            · exact congrArg x (Fin.ext (by dsimp; omega))
        have := congrFun hL ⟨j.val - 1 - i.val, by omega⟩
        have hidx : j.val - 1 - (j.val - 1 - i.val) = i.val := by omega
        simpa [hidx] using this.symm
      · by_cases h3 : i.val = j.val
        · simp only [h1, h2, ↓reduceDIte]
          simp only [h3, ↓reduceDIte]
          exact congrArg x (Fin.ext h3.symm)
        · by_cases h4 : i.val = n - 1
          · have hR : j.val + 1 < n := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            simp only [h4, hR, ↓reduceDIte]
            exact congrArg x (Fin.ext (by simp [h4]))
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have hR : (fun s : Fin (n - 1 - j.val - 1) => x ⟨j.val + 1 + s.val, by omega⟩) =
                prefixXor b2 (fun s : Fin (n - 1 - j.val - 1) => insRightBits x j b1 b2 ⟨s.val + 1, by omega⟩) := by
              apply prefixXor_unique
              intro s
              by_cases hs : s.val = 0
              · simp only [hs, ↓reduceDIte, insRightBits, Nat.zero_add, one_ne_zero, Nat.add_zero]
              · simp only [hs, ↓reduceDIte, insRightBits]
                have hne0 : ¬ (s.val + 1 = 0) := by omega
                have hne1 : ¬ (s.val + 1 = 1) := by omega
                simp only [hne0, hne1, ↓reduceDIte]
                congr 1
                · exact congrArg x (Fin.ext (by dsimp; omega))
                · exact congrArg x (Fin.ext (by dsimp; omega))
            have := congrFun hR ⟨i.val - j.val - 1, by omega⟩
            have hidx : j.val + 1 + (i.val - j.val - 1) = i.val := by omega
            simpa [hidx] using this.symm
  right_inv q := by
    rcases q with ⟨⟨xj, extraL, extraR⟩, uL, uR⟩
    dsimp only
    set b1 := if hR : j.val + 1 < n then xor (uR ⟨0, by omega⟩) xj else extraR
    set b2 := if hL : 0 < j.val then xor (uL ⟨0, by omega⟩) xj else extraL
    set xL : Fin (j.val - 1) → Bool := prefixXor b1 (fun r => uL ⟨r.val + 1, by omega⟩)
    set xR : Fin (n - 1 - j.val - 1) → Bool := prefixXor b2 (fun s => uR ⟨s.val + 1, by omega⟩)
    set x : Fin n → Bool := fun i =>
      if h1 : i.val = 0 ∧ 0 < j.val then extraL
      else if h2 : i.val < j.val then xL ⟨j.val - 1 - i.val, by omega⟩
      else if h3 : i.val = j.val then xj
      else if h4 : i.val = n - 1 then extraR
      else xR ⟨i.val - j.val - 1, by omega⟩
    have hxj : x j = xj := by
      have h1 : ¬ (j.val = 0 ∧ 0 < j.val) := by omega
      have h2 : ¬ (j.val < j.val) := lt_irrefl _
      simp only [x, h1, h2, ↓reduceDIte]
    refine Prod.ext (Prod.ext hxj (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    · by_cases hL : 0 < j.val
      · simp only [hL, ↓reduceDIte, x, and_self]
      · simp only [hL, ↓reduceDIte, b2]
    · by_cases hR : j.val + 1 < n
      · have h1 : ¬ (n - 1 = 0 ∧ 0 < j.val) := by omega
        have h2 : ¬ (n - 1 < j.val) := by omega
        have h3 : ¬ (n - 1 = j.val) := by omega
        simp only [hR, ↓reduceDIte, x, h1, h2, h3]
      · simp only [hR, ↓reduceDIte, b1]
    · ext r
      simp only [insLeftBits]
      rw [hxj]
      by_cases hr0 : r.val = 0
      · have hL : 0 < j.val := by omega
        simp only [hr0, ↓reduceDIte, b2, hL]
        have hr_eq : (⟨0, hL⟩ : Fin j.val) = r := Fin.ext hr0.symm
        rw [hr_eq]; cases uL r <;> cases xj <;> rfl
      · by_cases hr1 : r.val = 1
        · simp only [hr0, hr1, ↓reduceDIte]
          have h1 : ¬ (j.val - 1 = 0 ∧ 0 < j.val) := by omega
          have h2 : j.val - 1 < j.val := by omega
          simp only [x, h1, h2, ↓reduceDIte]
          have hidx : j.val - 1 - (j.val - 1) = 0 := by omega
          have hp := prefixXor_xor_prev b1 (fun r' : Fin (j.val - 1) => uL ⟨r'.val + 1, by omega⟩) ⟨0, by have := r.isLt; omega⟩
          simp only [↓reduceDIte] at hp
          have hr_eq : (⟨0 + 1, by have := r.isLt; omega⟩ : Fin j.val) = r := Fin.ext (by dsimp; omega)
          simpa [xL, hidx, hr_eq] using hp
        · simp only [hr0, hr1, ↓reduceDIte]
          have h1a : ¬ (j.val - r.val = 0 ∧ 0 < j.val) := by have := r.isLt; omega
          have h2a : j.val - r.val < j.val := by have := r.isLt; omega
          have h1b : ¬ (j.val - r.val + 1 = 0 ∧ 0 < j.val) := by omega
          have h2b : j.val - r.val + 1 < j.val := by have := r.isLt; omega
          simp only [x, h1a, h2a, h1b, h2b, ↓reduceDIte]
          have hp := prefixXor_xor_prev b1 (fun r' : Fin (j.val - 1) => uL ⟨r'.val + 1, by omega⟩) ⟨r.val - 1, by have := r.isLt; omega⟩
          have hne0 : ¬ (r.val - 1 = 0) := by omega
          simp only [hne0, ↓reduceDIte] at hp
          have ha : j.val - 1 - (j.val - r.val) = r.val - 1 := by have := r.isLt; omega
          have hb : j.val - 1 - (j.val - r.val + 1) = r.val - 1 - 1 := by have := r.isLt; omega
          have hr_eq : (⟨r.val - 1 + 1, by have := r.isLt; omega⟩ : Fin j.val) = r := Fin.ext (by dsimp; omega)
          simpa [xL, ha, hb, hr_eq] using hp
    · ext s
      simp only [insRightBits]
      rw [hxj]
      by_cases hs0 : s.val = 0
      · have hR : j.val + 1 < n := by have := s.isLt; omega
        simp only [hs0, ↓reduceDIte, b1, hR]
        have hs_eq : (⟨0, by omega⟩ : Fin (n - 1 - j.val)) = s := Fin.ext hs0.symm
        rw [hs_eq]; cases uR s <;> cases xj <;> rfl
      · by_cases hs1 : s.val = 1
        · simp only [hs0, hs1, ↓reduceDIte]
          have h1 : ¬ (j.val + 1 = 0 ∧ 0 < j.val) := by omega
          have h2 : ¬ (j.val + 1 < j.val) := by omega
          have h3 : ¬ (j.val + 1 = j.val) := by omega
          have h4 : ¬ (j.val + 1 = n - 1) := by have := s.isLt; omega
          simp only [x, h1, h2, h3, h4, ↓reduceDIte]
          have hidx : j.val + 1 - j.val - 1 = 0 := by omega
          have hp := prefixXor_xor_prev b2 (fun s' : Fin (n - 1 - j.val - 1) => uR ⟨s'.val + 1, by omega⟩) ⟨0, by have := s.isLt; omega⟩
          simp only [↓reduceDIte] at hp
          have hs_eq : (⟨0 + 1, by have := s.isLt; omega⟩ : Fin (n - 1 - j.val)) = s := Fin.ext (by dsimp; omega)
          simpa [xR, hidx, hs_eq] using hp
        · simp only [hs0, hs1, ↓reduceDIte]
          have h1a : ¬ (j.val + s.val = 0 ∧ 0 < j.val) := by omega
          have h2a : ¬ (j.val + s.val < j.val) := by omega
          have h3a : ¬ (j.val + s.val = j.val) := by omega
          have h4a : ¬ (j.val + s.val = n - 1) := by have := s.isLt; omega
          have h1b : ¬ (j.val + s.val - 1 = 0 ∧ 0 < j.val) := by omega
          have h2b : ¬ (j.val + s.val - 1 < j.val) := by omega
          have h3b : ¬ (j.val + s.val - 1 = j.val) := by omega
          have h4b : ¬ (j.val + s.val - 1 = n - 1) := by have := s.isLt; omega
          simp only [x, h1a, h2a, h3a, h4a, h1b, h2b, h3b, h4b, ↓reduceDIte]
          have hp := prefixXor_xor_prev b2 (fun s' : Fin (n - 1 - j.val - 1) => uR ⟨s'.val + 1, by omega⟩) ⟨s.val - 1, by have := s.isLt; omega⟩
          have hne0 : ¬ (s.val - 1 = 0) := by omega
          simp only [hne0, ↓reduceDIte] at hp
          have ha : j.val + s.val - j.val - 1 = s.val - 1 := by omega
          have hb : j.val + s.val - 1 - j.val - 1 = s.val - 1 - 1 := by omega
          have hs_eq : (⟨s.val - 1 + 1, by have := s.isLt; omega⟩ : Fin (n - 1 - j.val)) = s := Fin.ext (by dsimp; omega)
          simpa [xR, ha, hb, hs_eq] using hp

/-! ## Truncated geometric distribution and exact distribution equivalence -/

/-- Truncated geometric distribution on `{0, ..., m}` with `Pr(G ≥ r) = 2^{-r}`. -/
noncomputable def truncGeomPMF (m : ℕ) (r : Fin (m + 1)) : ℝ :=
  if r.val < m then (1 / 2 : ℝ) ^ (r.val + 1) else (1 / 2 : ℝ) ^ m

lemma truncGeomPMF_nonneg (m : ℕ) (r : Fin (m + 1)) : 0 ≤ truncGeomPMF m r := by
  unfold truncGeomPMF; split_ifs <;> positivity

lemma truncGeomPMF_sum_one (m : ℕ) : ∑ r : Fin (m + 1), truncGeomPMF m r = 1 := by
  induction m with
  | zero => simp [truncGeomPMF]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [truncGeomPMF, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, zero_add, pow_one,
      Fin.val_succ, Nat.add_lt_add_iff_right]
    have hshift : ∑ i : Fin (k + 1), (if i.val < k then (1 / 2 : ℝ) ^ (i.val + 1 + 1) else (1 / 2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) * ∑ i : Fin (k + 1), truncGeomPMF k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [truncGeomPMF]
      split_ifs <;> ring
    rw [hshift, ih]; ring

/-- Truncated geometric `ProbDist` on `Fin (m + 1)`. -/
noncomputable def truncGeomDist (m : ℕ) : ProbDist (Fin (m + 1)) where
  pmf := truncGeomPMF m
  nonneg := truncGeomPMF_nonneg m
  sum_one := truncGeomPMF_sum_one m

lemma truncGeom_tail (m : ℕ) (r : ℕ) (hr : r ≤ m) :
    ∑ k : Fin (m + 1), (if r ≤ k.val then truncGeomPMF m k else 0) = (1 / 2 : ℝ) ^ r := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp [truncGeomPMF]
  | succ k ih =>
    cases r with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, pow_zero]
      exact truncGeomPMF_sum_one (k + 1)
    | succ r' =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_le_succ_iff]
      have h0 : ¬ (r' + 1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, zero_add]
      have hshift : ∑ x : Fin (k + 1), (if r' ≤ x.val then truncGeomPMF (k + 1) x.succ else 0) =
          (1 / 2 : ℝ) * ∑ x : Fin (k + 1), (if r' ≤ x.val then truncGeomPMF k x else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [truncGeomPMF, Fin.val_succ, Nat.add_lt_add_iff_right]
        split_ifs <;> ring
      rw [hshift, ih r' (by omega)]; ring

/-- Distribution of `zeroPrefix` under uniform `v : Fin m → Bool` is `truncGeomDist m`. -/
lemma zeroPrefix_count (m : ℕ) (r : Fin (m + 1)) :
    (∑ v : Fin m → Bool, if zeroPrefix v = r.val then (1 / 2 : ℝ) ^ m else 0) =
      truncGeomPMF m r := by
  induction m with
  | zero =>
    have hr0 : r.val = 0 := by omega
    simp [zeroPrefix, truncGeomPMF, hr0]
  | succ k ih =>
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).symm
      _ (fun p : Bool × (Fin k → Bool) =>
        if zeroPrefix (Fin.cons p.1 p.2) = r.val then (1 / 2 : ℝ) ^ (k + 1) else 0)
      (fun v => by simp)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases r using Fin.cases with
    | zero =>
      simp only [zeroPrefix, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
        Bool.true_eq_false, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and,
        Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, truncGeomPMF, Nat.zero_lt_succ, zero_add, pow_one]
      have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      exact this
    | succ r' =>
      simp only [zeroPrefix, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
        Bool.true_eq_false, ↓reduceIte, Nat.zero_ne_add_one, Finset.sum_const_zero, zero_add]
      have hrew : ∑ v : Fin k → Bool,
          (if 1 + zeroPrefix v = r'.val + 1 then (1 / 2 : ℝ) ^ (k + 1) else 0) =
          (1 / 2 : ℝ) * ∑ v : Fin k → Bool,
            (if zeroPrefix v = r'.val then (1 / 2 : ℝ) ^ k else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hiff : (1 + zeroPrefix v = r'.val + 1) ↔ (zeroPrefix v = r'.val) := by omega
        simp only [hiff]; split_ifs <;> ring
      rw [hrew, ih r']
      simp only [truncGeomPMF, Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs <;> ring

/-- Lemma 2 (exact law of `M_{D,n}(j)`): for `X ~ U_n`, `M_{D,n}(j)` has the exact law of
`1 + L_{j-1} + R_{n-j}` where `L_{j-1}, R_{n-j}` are independent truncated geometric. -/
theorem M_D_law (n : ℕ) (j : Fin n) (m : ℕ) :
    (∑ x : Fin n → Bool, if M_D n x j = m then (1 / 2 : ℝ) ^ n else 0) =
      ∑ p : Fin (j.val + 1) × Fin (n - 1 - j.val + 1),
        if 1 + p.1.val + p.2.val = m then truncGeomPMF j.val p.1 * truncGeomPMF (n - 1 - j.val) p.2 else 0 := by
  have h1 : (∑ x : Fin n → Bool, if M_D n x j = m then (1 / 2 : ℝ) ^ n else 0) =
      ∑ q : Bool × (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool),
        if 1 + zeroPrefix q.2.1 + zeroPrefix q.2.2 = m then (1 / 2 : ℝ) ^ n else 0 := by
    rw [Fintype.sum_equiv (delEquiv n j)]
    intro x
    simp [M_D_eq, delEquiv]
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
  have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j.val * (1 / 2 : ℝ) ^ (n - 1 - j.val)) := by
    rw [← pow_add, ← pow_succ']
    congr 1; have := j.isLt; omega
  have hsum2 : ∀ f : (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool) → ℝ,
      (∑ x, f x) + (∑ x, f x) = 2 * ∑ x, f x := fun _ => by ring
  rw [hsum2, Fintype.sum_prod_type]
  -- Partition by `(zeroPrefix uL, zeroPrefix uR)`
  have hpart : ∀ (uL : Fin j.val → Bool) (uR : Fin (n - 1 - j.val) → Bool),
      (if 1 + zeroPrefix uL + zeroPrefix uR = m then (1 / 2 : ℝ) ^ n else 0) =
      ∑ p : Fin (j.val + 1) × Fin (n - 1 - j.val + 1),
        if 1 + p.1.val + p.2.val = m then
          (if zeroPrefix uL = p.1.val then (1 / 2 : ℝ) ^ j.val else 0) *
          (if zeroPrefix uR = p.2.val then (1 / 2 : ℝ) ^ (n - 1 - j.val) else 0) * (1 / 2 : ℝ)
        else 0 := by
    intro uL uR
    rw [Finset.sum_eq_single (⟨zeroPrefix uL, Nat.lt_succ_of_le (zeroPrefix_le uL)⟩,
        ⟨zeroPrefix uR, Nat.lt_succ_of_le (zeroPrefix_le uR)⟩)]
    · simp only [↓reduceIte]; split_ifs <;> [rw [hpow]; rfl] <;> ring
    · intro p _ hp
      by_cases h1 : zeroPrefix uL = p.1.val
      · by_cases h2 : zeroPrefix uR = p.2.val
        · exfalso; apply hp; exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
        · simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  trans (2 * ∑ p : Fin (j.val + 1) × Fin (n - 1 - j.val + 1),
      ∑ uL : Fin j.val → Bool, ∑ uR : Fin (n - 1 - j.val) → Bool,
        if 1 + p.1.val + p.2.val = m then
          (if zeroPrefix uL = p.1.val then (1 / 2 : ℝ) ^ j.val else 0) *
          (if zeroPrefix uR = p.2.val then (1 / 2 : ℝ) ^ (n - 1 - j.val) else 0) * (1 / 2 : ℝ)
        else 0)
  · congr 1
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n - 1 - j.val) → Bool)))]
    exact Finset.sum_comm
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with hm
    · have hinner : ∀ uL : Fin j.val → Bool,
          (∑ uR : Fin (n - 1 - j.val) → Bool,
            (if zeroPrefix uL = p.1.val then (1 / 2 : ℝ) ^ j.val else 0) *
            (if zeroPrefix uR = p.2.val then (1 / 2 : ℝ) ^ (n - 1 - j.val) else 0) * (1 / 2 : ℝ)) =
          (if zeroPrefix uL = p.1.val then (1 / 2 : ℝ) ^ j.val else 0) *
          truncGeomPMF (n - 1 - j.val) p.2 * (1 / 2 : ℝ) := by
        intro uL
        rw [← Finset.sum_mul, ← Finset.mul_sum, zeroPrefix_count]
      simp_rw [hinner, ← Finset.sum_mul, zeroPrefix_count]
      ring
    · simp

/-- Lemma 2 (exact law of `M_{I,n}(j)`): for `X ~ U_n` and `(B1, B2) ~ U_2`, `M_{I,n}(j)` has the
exact same law `1 + L_{j-1} + R_{n-j}` as `M_{D,n}(j)`. -/
theorem M_I_law (n : ℕ) (j : Fin n) (m : ℕ) :
    (∑ p : (Fin n → Bool) × (Bool × Bool), if M_I n p.1 j p.2.1 p.2.2 = m then (1 / 2 : ℝ) ^ (n + 2) else 0) =
      ∑ p : Fin (j.val + 1) × Fin (n - 1 - j.val + 1),
        if 1 + p.1.val + p.2.val = m then truncGeomPMF j.val p.1 * truncGeomPMF (n - 1 - j.val) p.2 else 0 := by
  have h1 : (∑ p : (Fin n → Bool) × (Bool × Bool),
        if M_I n p.1 j p.2.1 p.2.2 = m then (1 / 2 : ℝ) ^ (n + 2) else 0) =
      ∑ q : (Bool × Bool × Bool) × (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool),
        if 1 + zeroPrefix q.2.1 + zeroPrefix q.2.2 = m then (1 / 2 : ℝ) ^ (n + 2) else 0 := by
    rw [Fintype.sum_equiv (insEquiv n j)]
    intro p
    simp [M_I_eq, insEquiv]
  rw [h1, Fintype.sum_prod_type]
  have hconst : (∑ _ : Bool × Bool × Bool, ∑ q : (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool),
        if 1 + zeroPrefix q.1 + zeroPrefix q.2 = m then (1 / 2 : ℝ) ^ (n + 2) else 0) =
      8 * ∑ q : (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool),
        if 1 + zeroPrefix q.1 + zeroPrefix q.2 = m then (1 / 2 : ℝ) ^ (n + 2) else 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by norm_num
    rw [hcard]
  rw [hconst]
  -- Reduce to `M_D_law`!
  rw [← M_D_law n j m]
  have h2 : (∑ x : Fin n → Bool, if M_D n x j = m then (1 / 2 : ℝ) ^ n else 0) =
      2 * ∑ q : (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool),
        if 1 + zeroPrefix q.1 + zeroPrefix q.2 = m then (1 / 2 : ℝ) ^ n else 0 := by
    rw [Fintype.sum_equiv (delEquiv n j) _
      (fun q : Bool × (Fin j.val → Bool) × (Fin (n - 1 - j.val) → Bool) =>
        if 1 + zeroPrefix q.2.1 + zeroPrefix q.2.2 = m then (1 / 2 : ℝ) ^ n else 0)
      (fun x => by simp [M_D_eq, delEquiv])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]; ring
  rw [h2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs <;> ring

/-- Exact expectation equality for any function `f : ℕ → ℝ` of `M_D` and `M_I`. -/
theorem expectation_M_I_eq_M_D (n : ℕ) (j : Fin n) (f : ℕ → ℝ) :
    (∑ p : (Fin n → Bool) × (Bool × Bool), (1 / 2 : ℝ) ^ (n + 2) * f (M_I n p.1 j p.2.1 p.2.2)) =
      ∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * f (M_D n x j) := by
  have hL : (∑ p : (Fin n → Bool) × (Bool × Bool), (1 / 2 : ℝ) ^ (n + 2) * f (M_I n p.1 j p.2.1 p.2.2)) =
      ∑ m ∈ Finset.range (n + 1), f m *
        (∑ p : (Fin n → Bool) × (Bool × Bool), if M_I n p.1 j p.2.1 p.2.2 = m then (1 / 2 : ℝ) ^ (n + 2) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hlt : M_I n p.1 j p.2.1 p.2.2 < n + 1 := by
      have : M_I n p.1 j p.2.1 p.2.2 ≤ n := by
        simpa [M_I] using (Finset.card_le_univ (insCompat p.1 j p.2.1 p.2.2))
      omega
    rw [Finset.sum_eq_single (M_I n p.1 j p.2.1 p.2.2)]
    · simp [mul_comm]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  have hR : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * f (M_D n x j)) =
      ∑ m ∈ Finset.range (n + 1), f m *
        (∑ x : Fin n → Bool, if M_D n x j = m then (1 / 2 : ℝ) ^ n else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hlt : M_D n x j < n + 1 := by
      have : M_D n x j ≤ n := by
        simpa [M_D] using (Finset.card_le_univ (delCompat x j))
      omega
    rw [Finset.sum_eq_single (M_D n x j)]
    · simp [mul_comm]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  rw [hL, hR]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [M_I_law, M_D_law]

/-! ## The constant `c_n` and its limit `c = ∑_{m=1}^∞ m 2^{-(m+1)} log2 m` -/

/-- `c_n = E_{U_n, J}[log2 M_{D,n}(J)]`. -/
noncomputable def c_n (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (1 / (n : ℝ)) * ∑ j : Fin n, ∑ x : Fin n → Bool,
    (1 / 2 : ℝ) ^ n * Real.logb 2 (M_D n x j : ℝ)

/-- `c_n` equals `E_{U_n, U_2, J}[log2 M_{I,n}(J)]`. -/
theorem c_n_eq_ins (n : ℕ) (hn : 0 < n) :
    c_n n = (1 / (n : ℝ)) * ∑ j : Fin n, ∑ p : (Fin n → Bool) × (Bool × Bool),
      (1 / 2 : ℝ) ^ (n + 2) * Real.logb 2 (M_I n p.1 j p.2.1 p.2.2 : ℝ) := by
  simp only [c_n, Nat.ne_of_gt hn, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (expectation_M_I_eq_M_D n j (fun m => Real.logb 2 (m : ℝ))).symm

/-- The `m`-th term (for `m = k + 1 ≥ 1`) of `c = ∑_{m=1}^∞ m 2^{-(m+1)} log2 m`. -/
noncomputable def cTerm (m : ℕ) : ℝ :=
  (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * Real.logb 2 (m : ℝ)

/-- The limiting constant `c = ∑_{m=1}^∞ m 2^{-(m+1)} log2 m`. -/
noncomputable def c_const : ℝ := ∑' m : ℕ, cTerm m

lemma cTerm_nonneg (m : ℕ) : 0 ≤ cTerm m := by
  unfold cTerm
  rcases m with _ | m'
  · simp
  · have h1 : (1 : ℝ) ≤ (m' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m'
    have hlog : 0 ≤ Real.logb 2 ((m' + 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) h1
    positivity

lemma logb_two_le_two_mul {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  rw [Real.logb]
  have hln : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hln2_pos : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hln2_pos]
  nlinarith

lemma cTerm_le_dom (m : ℕ) : cTerm m ≤ ((m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m := by
  unfold cTerm
  rcases m with _ | m'
  · simp
  · have hm : (1 : ℝ) ≤ (m' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m'
    have hlog := logb_two_le_two_mul hm
    have hpow : (1 / 2 : ℝ) ^ (m' + 1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m' + 1) := by ring
    rw [hpow]
    have hnn : 0 ≤ ((m' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m' + 1) := by positivity
    nlinarith

lemma cTerm_summable : Summable cTerm := by
  have hdom : Summable (fun m : ℕ => ((m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  exact Summable.of_nonneg_of_le cTerm_nonneg cTerm_le_dom hdom

noncomputable def E_trunc (a b : ℕ) : ℝ :=
  ∑ p : Fin (a + 1) × Fin (b + 1),
    truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)

private lemma truncGeomPMF_le_pow (m : ℕ) (r : Fin (m + 1)) :
    truncGeomPMF m r ≤ (1 / 2 : ℝ) ^ r.val := by
  unfold truncGeomPMF
  split_ifs with h
  · rw [pow_succ]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r.val := by positivity
    linarith
  · have hr : r.val = m := by omega
    rw [hr]

lemma E_trunc_nonneg (a b : ℕ) : 0 ≤ E_trunc a b := by
  refine Finset.sum_nonneg (fun p _ => ?_)
  have h1 := truncGeomPMF_nonneg a p.1
  have h2 := truncGeomPMF_nonneg b p.2
  have h3 : 0 ≤ Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 1 + p.1.val + p.2.val))
  positivity

lemma dom_tail_summable : Summable (fun k : ℕ => 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := by
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h1 := (summable_nat_add_iff 1).mpr h0
  have h2 : (fun k : ℕ => 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) =
      fun k => 4 * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
    ext k; ring
  rw [h2]
  exact h1.mul_left 4

private lemma E_trunc_split (a b M : ℕ) (hMa : M ≤ a) (hMb : M ≤ b) :
    E_trunc a b = (∑ m ∈ Finset.range (M + 1), cTerm m) +
      ∑ p : Fin (a + 1) × Fin (b + 1),
        if M < 1 + p.1.val + p.2.val then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
        else 0 := by
  unfold E_trunc
  have hsplit : ∑ p : Fin (a + 1) × Fin (b + 1),
        truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ) =
      (∑ p : Fin (a + 1) × Fin (b + 1),
        if 1 + p.1.val + p.2.val ≤ M then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
        else 0) +
      (∑ p : Fin (a + 1) × Fin (b + 1),
        if M < 1 + p.1.val + p.2.val then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : 1 + p.1.val + p.2.val ≤ M
    · have h2 : ¬ (M < 1 + p.1.val + p.2.val) := by omega
      simp [h, h2]
    · have h2 : M < 1 + p.1.val + p.2.val := by omega
      simp [h, h2]
  rw [hsplit]
  congr 1
  -- Evaluate the `≤ M` part by grouping on `m = 1 + p.1 + p.2`
  have hgroup : (∑ p : Fin (a + 1) × Fin (b + 1),
        if 1 + p.1.val + p.2.val ≤ M then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
        else 0) =
      ∑ m ∈ Finset.range (M + 1), ∑ p : Fin (a + 1) × Fin (b + 1),
        if 1 + p.1.val + p.2.val = m then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((m : ℕ) : ℝ)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : 1 + p.1.val + p.2.val ≤ M
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single (1 + p.1.val + p.2.val)]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hm' : m < M + 1 := Finset.mem_range.mp hm
      have hne : 1 + p.1.val + p.2.val ≠ m := by omega
      simp [hne]
  rw [hgroup]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  cases m with
  | zero =>
    simp only [cTerm, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    have : 1 + p.1.val + p.2.val ≠ 0 := by omega
    simp [this]
  | succ m' =>
    have hterms : ∀ p : Fin (a + 1) × Fin (b + 1),
        (if 1 + p.1.val + p.2.val = m' + 1 then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((m' + 1 : ℕ) : ℝ)
        else 0) =
        if 1 + p.1.val + p.2.val = m' + 1 then
          (1 / 2 : ℝ) ^ (m' + 2) * Real.logb 2 ((m' + 1 : ℕ) : ℝ)
        else 0 := by
      intro p
      split_ifs with hp
      · have hp1 : p.1.val < a := by omega
        have hp2 : p.2.val < b := by omega
        simp only [truncGeomPMF, hp1, hp2, ↓reduceIte]
        rw [← pow_add]
        have hexp : p.1.val + 1 + (p.2.val + 1) = m' + 2 := by omega
        rw [hexp]
      · rfl
    simp_rw [hterms, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Count pairs `(p1, p2)` with `1 + p1 + p2 = m' + 1`, i.e., `p1 + p2 = m'`
    have hcard : (Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => 1 + p.1.val + p.2.val = m' + 1)).card =
        m' + 1 := by
      have himg : Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => 1 + p.1.val + p.2.val = m' + 1) =
          (Finset.range (m' + 1)).attach.image (fun r =>
            (⟨r.val, by have := Finset.mem_range.mp r.prop; omega⟩,
             ⟨m' - r.val, by have := Finset.mem_range.mp r.prop; omega⟩)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_range, Subtype.exists]
        constructor
        · intro hp
          refine ⟨p.1.val, by omega, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
        · rintro ⟨r, hr, hp⟩
          rw [← hp]; simp only; omega
      rw [himg, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro x y h
        exact Subtype.ext (congrArg (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val) h)
    rw [hcard]
    unfold cTerm; ring

private lemma E_trunc_tail_le (a b M : ℕ) :
    (∑ p : Fin (a + 1) × Fin (b + 1),
      if M < 1 + p.1.val + p.2.val then
        truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
      else 0) ≤
    ∑' k : ℕ, 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M) := by
  -- Group by `s = p.1.val + p.2.val ∈ [M, a + b]`
  have hgroup : (∑ p : Fin (a + 1) × Fin (b + 1),
        if M < 1 + p.1.val + p.2.val then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
        else 0) ≤
      ∑ s ∈ Finset.Ico M (a + b + 1),
        2 * (((s + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ s := by
    have hrew : (∑ p : Fin (a + 1) × Fin (b + 1),
          if M < 1 + p.1.val + p.2.val then
            truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
          else 0) =
        ∑ s ∈ Finset.Ico M (a + b + 1), ∑ p : Fin (a + 1) × Fin (b + 1),
          if p.1.val + p.2.val = s then
            truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + s : ℕ) : ℝ)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases h : M < 1 + p.1.val + p.2.val
      · simp only [h, ↓reduceIte]
        rw [Finset.sum_eq_single (p.1.val + p.2.val)]
        · simp [Nat.add_assoc]
        · intro s _ hs; simp [Ne.symm hs]
        · intro hs
          exfalso; apply hs
          rw [Finset.mem_Ico]
          have := p.1.isLt; have := p.2.isLt; omega
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero (fun s hs => ?_)
        rw [Finset.mem_Ico] at hs
        have hne : p.1.val + p.2.val ≠ s := by omega
        simp [hne]
    rw [hrew]
    refine Finset.sum_le_sum (fun s _ => ?_)
    have hterm : ∀ p : Fin (a + 1) × Fin (b + 1),
        (if p.1.val + p.2.val = s then
          truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + s : ℕ) : ℝ)
        else 0) ≤
        if p.1.val + p.2.val = s then
          (1 / 2 : ℝ) ^ s * (2 * ((s + 1 : ℕ) : ℝ))
        else 0 := by
      intro p
      split_ifs with hp
      · have h1 := truncGeomPMF_le_pow a p.1
        have h2 := truncGeomPMF_le_pow b p.2
        have h3 : Real.logb 2 ((1 + s : ℕ) : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) := by
          have := logb_two_le_two_mul (x := ((1 + s : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 1 + s))
          simpa [Nat.add_comm] using this
        have hnn1 := truncGeomPMF_nonneg a p.1
        have hnn2 := truncGeomPMF_nonneg b p.2
        have hnn3 : 0 ≤ Real.logb 2 ((1 + s : ℕ) : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 1 + s))
        have hmul : truncGeomPMF a p.1 * truncGeomPMF b p.2 ≤ (1 / 2 : ℝ) ^ s := by
          calc truncGeomPMF a p.1 * truncGeomPMF b p.2
              ≤ (1 / 2 : ℝ) ^ p.1.val * (1 / 2 : ℝ) ^ p.2.val := mul_le_mul h1 h2 hnn2 (by positivity)
            _ = (1 / 2 : ℝ) ^ s := by rw [← pow_add, hp]
        exact mul_le_mul hmul h3 hnn3 (by positivity)
      · exact le_rfl
    refine le_trans (Finset.sum_le_sum (fun p _ => hterm p)) ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val + p.2.val = s)).card ≤ s + 1 := by
      have hsub : (Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val + p.2.val = s)).image
          (fun p => p.1.val) ⊆ Finset.range (s + 1) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_range]; omega
      have hinj : Set.InjOn (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val)
          (Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val + p.2.val = s)) := by
        intro p hp q hq hpq
        dsimp only at hpq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact Prod.ext (Fin.ext hpq) (Fin.ext (by omega))
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hcardR : ((Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val + p.2.val = s)).card : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ s * (2 * ((s + 1 : ℕ) : ℝ)) := by positivity
    calc ((Finset.univ.filter (fun p : Fin (a + 1) × Fin (b + 1) => p.1.val + p.2.val = s)).card : ℝ) *
          ((1 / 2 : ℝ) ^ s * (2 * ((s + 1 : ℕ) : ℝ)))
        ≤ ((s + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ s * (2 * ((s + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hcardR hnn
      _ = 2 * (((s + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ s := by ring
  refine le_trans hgroup ?_
  -- Reindex `s ∈ [M, a + b + 1)` as `k = s - M ∈ range (a + b + 1 - M)`
  have hreidx : ∑ s ∈ Finset.Ico M (a + b + 1), 2 * (((s + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ s =
      ∑ k ∈ Finset.range (a + b + 1 - M), 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M) := by
    refine Finset.sum_nbij (fun s => s - M) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
    · intro s1 hs1 s2 hs2 h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Ico] at hs1 hs2; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨k + M, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have hsm : s - M + M = s := by omega
      simp [hsm]
  rw [hreidx]
  have hsum_shift : Summable (fun k : ℕ => 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M)) :=
    (summable_nat_add_iff M).mpr dom_tail_summable
  exact hsum_shift.sum_le_tsum (Finset.range (a + b + 1 - M)) (fun k _ => by positivity)

private lemma E_trunc_le_const (a b : ℕ) :
    E_trunc a b ≤ ∑' k : ℕ, 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
  have h := E_trunc_split a b 0 (Nat.zero_le a) (Nat.zero_le b)
  rw [h]
  simp only [Finset.range_one, Finset.sum_singleton, cTerm, Nat.cast_zero, zero_mul, zero_add]
  simpa using E_trunc_tail_le a b 0

lemma E_trunc_sub_c_const_abs_le (a b M : ℕ) (hMa : M ≤ a) (hMb : M ≤ b) :
    |E_trunc a b - c_const| ≤
      (∑' k : ℕ, 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M)) +
      (∑' k : ℕ, cTerm (k + (M + 1))) := by
  have hsplit := E_trunc_split a b M hMa hMb
  have hc_split : c_const = (∑ m ∈ Finset.range (M + 1), cTerm m) + ∑' k : ℕ, cTerm (k + (M + 1)) := by
    unfold c_const
    exact (cTerm_summable.sum_add_tsum_nat_add (M + 1)).symm
  rw [hsplit, hc_split]
  have hdiff : (∑ m ∈ Finset.range (M + 1), cTerm m) +
        (∑ p : Fin (a + 1) × Fin (b + 1),
          if M < 1 + p.1.val + p.2.val then
            truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
          else 0) -
        ((∑ m ∈ Finset.range (M + 1), cTerm m) + ∑' k : ℕ, cTerm (k + (M + 1))) =
      (∑ p : Fin (a + 1) × Fin (b + 1),
          if M < 1 + p.1.val + p.2.val then
            truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
          else 0) -
        ∑' k : ℕ, cTerm (k + (M + 1)) := by ring
  rw [hdiff]
  have h1_nn : 0 ≤ ∑ p : Fin (a + 1) × Fin (b + 1),
      if M < 1 + p.1.val + p.2.val then
        truncGeomPMF a p.1 * truncGeomPMF b p.2 * Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ)
      else 0 := by
    refine Finset.sum_nonneg (fun p _ => ?_)
    split_ifs
    · have := truncGeomPMF_nonneg a p.1
      have := truncGeomPMF_nonneg b p.2
      have : 0 ≤ Real.logb 2 ((1 + p.1.val + p.2.val : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 1 + p.1.val + p.2.val))
      positivity
    · exact le_rfl
  have h2_nn : 0 ≤ ∑' k : ℕ, cTerm (k + (M + 1)) := tsum_nonneg (fun k => cTerm_nonneg _)
  have h1_le := E_trunc_tail_le a b M
  rw [abs_le]
  constructor <;> linarith

lemma c_n_eq_avg_E_trunc (n : ℕ) (hn : 0 < n) :
    c_n n = (1 / (n : ℝ)) * ∑ j : Fin n, E_trunc j.val (n - 1 - j.val) := by
  simp only [c_n, Nat.ne_of_gt hn, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hL : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * Real.logb 2 (M_D n x j : ℝ)) =
      ∑ m ∈ Finset.range (n + 1), Real.logb 2 (m : ℝ) *
        (∑ x : Fin n → Bool, if M_D n x j = m then (1 / 2 : ℝ) ^ n else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hlt : M_D n x j < n + 1 := by
      have : M_D n x j ≤ n := by simpa [M_D] using Finset.card_le_univ (delCompat x j)
      omega
    rw [Finset.sum_eq_single (M_D n x j)]
    · simp [mul_comm]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  rw [hL]
  simp_rw [M_D_law, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold E_trunc
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hlt : 1 + p.1.val + p.2.val < n + 1 := by
    have := p.1.isLt; have := p.2.isLt; have := j.isLt; omega
  rw [Finset.sum_eq_single (1 + p.1.val + p.2.val)]
  · simp [mul_comm, mul_left_comm, mul_assoc]
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact absurd (Finset.mem_range.mpr hlt) h

/-- Lemma 2 (convergence of `c_n` to `c`): `c_n → c = ∑_{m=1}^∞ m 2^{-(m+1)} log2 m` as `n → ∞`. -/
theorem c_n_tendsto : Filter.Tendsto c_n Filter.atTop (nhds c_const) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Both tails tend to 0 as `M → ∞`
  have ht1 : Filter.Tendsto (fun M : ℕ => ∑' k : ℕ, 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M))
      Filter.atTop (nhds 0) := by
    have h := tendsto_tsum_compl_atTop_zero (f := fun k : ℕ => 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k)
    -- Use `hasSum.tendsto_sum_nat` instead: `∑' k, f (k + M) = (∑' k, f k) - ∑ k ∈ range M, f k`
    have hrew : (fun M : ℕ => ∑' k : ℕ, 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M)) =
        fun M => (∑' k : ℕ, 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) -
          ∑ k ∈ Finset.range M, 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
      ext M
      have hsp := dom_tail_summable.sum_add_tsum_nat_add M
      linarith
    rw [hrew]
    have hlim := tendsto_const_nhds (x := ∑' k : ℕ, 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k)
      |>.sub dom_tail_summable.hasSum.tendsto_sum_nat
    simpa [sub_self] using hlim
  have ht2 : Filter.Tendsto (fun M : ℕ => ∑' k : ℕ, cTerm (k + (M + 1))) Filter.atTop (nhds 0) := by
    have hrew : (fun M : ℕ => ∑' k : ℕ, cTerm (k + (M + 1))) =
        fun M => (∑' k : ℕ, cTerm k) - ∑ k ∈ Finset.range (M + 1), cTerm k := by
      ext M
      have hsp := cTerm_summable.sum_add_tsum_nat_add (M + 1)
      linarith
    rw [hrew]
    have hshift := cTerm_summable.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim := tendsto_const_nhds (x := ∑' k : ℕ, cTerm k) |>.sub hshift
    simpa [sub_self] using hlim
  have ht12 := ht1.add ht2
  rw [add_zero, Metric.tendsto_atTop] at ht12
  obtain ⟨M, hM⟩ := ht12 (ε / 2) (by linarith)
  have hM_bound : (∑' k : ℕ, 2 * (((k + M + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k + M)) +
      (∑' k : ℕ, cTerm (k + (M + 1))) < ε / 2 := by
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  set C0 : ℝ := (∑' k : ℕ, 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) + c_const
  have hC0_nn : 0 ≤ C0 := by
    have h1 : 0 ≤ ∑' k : ℕ, 2 * (((k + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := tsum_nonneg (fun _ => by positivity)
    have h2 : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (M : ℝ) * C0 / (ε / 2))
  refine ⟨max (2 * M + 1) N0, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [Real.dist_eq, c_n_eq_avg_E_trunc n hn_pos]
  have havg : (1 / (n : ℝ)) * ∑ j : Fin n, E_trunc j.val (n - 1 - j.val) - c_const =
      (1 / (n : ℝ)) * ∑ j : Fin n, (E_trunc j.val (n - 1 - j.val) - c_const) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [havg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
  calc (1 / (n : ℝ)) * |∑ j : Fin n, (E_trunc j.val (n - 1 - j.val) - c_const)|
      ≤ (1 / (n : ℝ)) * ∑ j : Fin n, |E_trunc j.val (n - 1 - j.val) - c_const| := by
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ j : Fin n,
          (if M ≤ j.val ∧ M ≤ n - 1 - j.val then ε / 2 else C0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (by positivity)
        split_ifs with hj
        · exact le_trans (E_trunc_sub_c_const_abs_le j.val (n - 1 - j.val) M hj.1 hj.2) (le_of_lt hM_bound)
        · have h1 := E_trunc_nonneg j.val (n - 1 - j.val)
          have h2 := E_trunc_le_const j.val (n - 1 - j.val)
          have h3 : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
          rw [abs_le]
          constructor <;> linarith
    _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * (ε / 2) + 2 * (M : ℝ) * C0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hstep : ∑ j : Fin n, (if M ≤ j.val ∧ M ≤ n - 1 - j.val then ε / 2 else C0) ≤
            ∑ j : Fin n, ((ε / 2) + if ¬(M ≤ j.val ∧ M ≤ n - 1 - j.val) then C0 else 0) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs <;> linarith
        refine le_trans hstep ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j : Fin n => ¬(M ≤ j.val ∧ M ≤ n - 1 - j.val))).card ≤ 2 * M := by
          have hsub : Finset.univ.filter (fun j : Fin n => ¬(M ≤ j.val ∧ M ≤ n - 1 - j.val)) ⊆
              (Finset.univ.filter (fun j : Fin n => j.val < M)) ∪
              (Finset.univ.filter (fun j : Fin n => n - 1 - j.val < M)) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
            omega
          refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
          have h1 : (Finset.univ.filter (fun j : Fin n => j.val < M)).card ≤ M := by
            have himg : (Finset.univ.filter (fun j : Fin n => j.val < M)).image Fin.val ⊆ Finset.range M := by
              intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            rw [← Finset.card_image_of_injective _ Fin.val_injective]
            exact le_trans (Finset.card_le_card himg) (by simp)
          have h2 : (Finset.univ.filter (fun j : Fin n => n - 1 - j.val < M)).card ≤ M := by
            have himg : (Finset.univ.filter (fun j : Fin n => n - 1 - j.val < M)).image
                (fun j : Fin n => n - 1 - j.val) ⊆ Finset.range M := by
              intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            have hinj : Set.InjOn (fun j : Fin n => n - 1 - j.val)
                (Finset.univ.filter (fun j : Fin n => n - 1 - j.val < M)) := by
              intro j1 _ j2 _ h
              dsimp only at h
              exact Fin.ext (by have := j1.isLt; have := j2.isLt; omega)
            rw [← Finset.card_image_of_injOn hinj]
            exact le_trans (Finset.card_le_card himg) (by simp)
          omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC0_nn
    _ < ε := by
        have hnN0 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
        have hdiv : 2 * (M : ℝ) * C0 / (n : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hn_real]
          have h1 : 2 * (M : ℝ) * C0 / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN0 hnN0
          rw [div_lt_iff₀ (by linarith : 0 < ε / 2)] at h1
          linarith
        have hcalc : (1 / (n : ℝ)) * ((n : ℝ) * (ε / 2) + 2 * (M : ℝ) * C0) =
            ε / 2 + 2 * (M : ℝ) * C0 / (n : ℝ) := by field_simp
        linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
