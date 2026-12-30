import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Fibers
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Runs

/-! Landmark gaps of unique letters, and separated pairs. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

theorem copies_succ (x : Fin (n + 1) → α) (m : Fin (n + 1) → ℕ) :
    copies x m = List.replicate (m 0) (x 0) ++ copies (fun i => x i.succ) (fun i => m i.succ) := by
  simp [copies, List.ofFn_succ]

/-- Number of copies of the letter `a`. -/
def cnt (x : Fin n → α) (m : Fin n → ℕ) (a : α) : ℕ := ∑ i : Fb x a, m i

theorem cnt_eq (x : Fin n → α) (m : Fin n → ℕ) (a : α) :
    cnt x m a = ∑ i, if x i = a then m i else 0 := by
  unfold cnt
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl)

theorem cnt_copies (x : Fin n → α) (m : Fin n → ℕ) (a : α) : cnt x m a = (copies x m).count a := by
  rw [cnt_eq]
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies_succ, List.count_append, ← ih, Fin.sum_univ_succ, List.count_replicate]
    simp

/-- Copies in the landmark cells. -/
def lmk (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (i : Fin n) : ℕ := if c (x i) then m i else 0

/-- Number of copies strictly before cell `i`. -/
def before (l : Fin n → ℕ) (i : Fin n) : ℕ := ∑ j, if j < i then l j else 0

theorem before_zero (l : Fin (n + 1) → ℕ) : before l 0 = 0 := by simp [before]

theorem before_succ (l : Fin (n + 1) → ℕ) (i : Fin n) :
    before l i.succ = l 0 + before (fun j => l j.succ) i := by
  unfold before
  rw [Fin.sum_univ_succ]
  simp

/-- Number of landmark letters before the first `a`. -/
def gapOf (c : α → Bool) (a : α) (y : List α) : ℕ := (y.takeWhile fun b => b ≠ a).countP c

theorem gapOf_copies (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (a : α) (hc : c a = false)
    (h : (∑ i, if x i = a then m i else 0) = 1) :
    gapOf c a (copies x m) = ∑ i, if x i = a then m i * before (lmk x c m) i else 0 := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h ⊢
    rw [before_zero, mul_zero, ite_self, zero_add, copies_succ]
    simp only [before_succ]
    have hl : lmk x c m 0 = if c (x 0) then m 0 else 0 := rfl
    have hl2 : (fun j : Fin n => lmk x c m j.succ) =
        lmk (fun i => x i.succ) c (fun i => m i.succ) := rfl
    rw [hl, hl2]
    by_cases h0 : x 0 = a
    · rw [h0, hc]
      simp only [h0, ite_true, Bool.false_eq_true, ite_false, zero_add] at h ⊢
      rcases Nat.eq_zero_or_pos (m 0) with hm | hm
      · rw [hm] at h ⊢
        simp only [List.replicate_zero, List.nil_append]
        exact ih _ _ (by simpa using h)
      · have h1 : (∑ i : Fin n, if x i.succ = a then m i.succ else 0) = 0 := by omega
        have h2 : ∀ i : Fin n, x i.succ = a → m i.succ = 0 := fun i hi => by
          have := Finset.sum_eq_zero_iff.mp h1 i (mem_univ _)
          simpa [hi] using this
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [hk, List.replicate_succ, sum_eq_zero fun i _ => by
          by_cases hi : x i.succ = a
          · simp [hi, h2 i hi]
          · simp [hi]]
        simp [gapOf]
    · simp only [h0, ite_false, zero_add] at h
      have e : gapOf c a (List.replicate (m 0) (x 0) ++
          copies (fun i => x i.succ) (fun i => m i.succ)) =
          (if c (x 0) then m 0 else 0) + gapOf c a (copies (fun i => x i.succ) (fun i => m i.succ)) := by
        unfold gapOf
        rw [List.takeWhile_append_of_pos (by
          intro b hb; rw [(List.mem_replicate.mp hb).2]; simpa using h0), List.countP_append]
        congr 1
        by_cases hc0 : c (x 0) <;> simp [List.countP_replicate, hc0]
      rw [e, ih _ _ h]
      have e2 : ∀ i : Fin n, (if x i.succ = a then m i.succ * ((if c (x 0) then m 0 else 0) +
          before (lmk (fun i => x i.succ) c fun i => m i.succ) i) else 0) =
          (if c (x 0) then m 0 else 0) * (if x i.succ = a then m i.succ else 0) +
          if x i.succ = a then m i.succ * before (lmk (fun i => x i.succ) c fun i => m i.succ) i
            else 0 := fun i => by split <;> ring
      simp_rw [e2]
      rw [sum_add_distrib, ← mul_sum, h, mul_one]

/-- A nonempty cell of another letter separates two cells of the letter `a`. -/
def sep (x : Fin n → α) (a : α) (m : Fin n → ℕ) (i i' : Fin n) : Prop :=
  ∃ j, i < j ∧ j < i' ∧ x j ≠ a ∧ 0 < m j

/-- A nonempty landmark cell separates two cells. -/
def sepc (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) (i i' : Fin n) : Prop :=
  ∃ j, i < j ∧ j < i' ∧ c (x j) = true ∧ 0 < m j

theorem before_lt (x : Fin n → α) (c : α → Bool) (m : Fin n → ℕ) {i i' : Fin n}
    (h : sepc x c m i i') : before (lmk x c m) i < before (lmk x c m) i' := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine sum_lt_sum (fun k _ => ?_) ⟨j, mem_univ _, ?_⟩
  · by_cases hk : k < i
    · simp [hk, hk.trans (h1.trans h2)]
    · simp [hk]
  · simp [h2, not_lt.mpr h1.le, lmk, h3, h4]

/-- The first letter of the output comes from the first nonempty cell. -/
theorem copies_head (x : Fin n → α) (m : Fin n → ℕ) (b : α) (l : List α) (h : copies x m = b :: l) :
    ∃ j, 0 < m j ∧ x j = b ∧ ∀ i < j, m i = 0 := by
  induction n generalizing b l with
  | zero => simp [copies] at h
  | succ n ih =>
    rw [copies_succ] at h
    rcases Nat.eq_zero_or_pos (m 0) with hm | hm
    · rw [hm] at h
      obtain ⟨j, h1, h2, h3⟩ := ih _ _ b l (by simpa using h)
      refine ⟨j.succ, h1, h2, fun i hi => ?_⟩
      induction i using Fin.cases with
      | zero => exact hm
      | succ i => exact h3 i (by simpa using hi)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [hk, List.replicate_succ] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact ⟨0, hm, h.1, fun i hi => absurd hi (Fin.not_lt_zero i)⟩

theorem mem_copies (x : Fin n → α) (m : Fin n → ℕ) (a : α) :
    a ∈ copies x m ↔ ∃ i, x i = a ∧ 0 < m i := by
  rw [copies_eq]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2.symm, Nat.pos_of_ne_zero h1⟩,
    fun ⟨i, h1, h2⟩ => ⟨i, h2.ne', h1.symm⟩⟩

theorem runsFrom_replicate (a b : α) (p : Option α) (k : ℕ) (y : List α) :
    runsFrom a p (List.replicate (k + 1) b ++ y) =
      (if b = a ∧ p ≠ some b then 1 else 0) + runsFrom a (some b) y := by
  induction k generalizing p with
  | zero => simp [runsFrom]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, runsFrom, ih]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_add]

theorem runsFrom_other (a : α) (p : Option α) (hp : p ≠ some a) (y : List α) :
    runsFrom a p y = runsFrom a none y := by
  cases y with
  | nil => rfl
  | cons b l =>
    simp only [runsFrom]
    by_cases h : b = a
    · subst h; simp [hp]
    · simp [h]

open Classical in
/-- Pairs of nonempty cells of the letter `a` separated by another letter. -/
def pairs (x : Fin n → α) (a : α) (m : Fin n → ℕ) : ℕ :=
  ∑ i, ∑ i', if i < i' ∧ x i = a ∧ x i' = a ∧ 0 < m i ∧ 0 < m i' ∧ sep x a m i i' then 1 else 0

theorem pairs_succ (x : Fin (n + 1) → α) (a : α) (m : Fin (n + 1) → ℕ) :
    pairs (fun i => x i.succ) a (fun i => m i.succ) ≤ pairs x a m ∧
    (∀ i', x 0 = a → 0 < m 0 → x i' = a → 0 < m i' → sep x a m 0 i' →
      pairs (fun i => x i.succ) a (fun i => m i.succ) + 1 ≤ pairs x a m) := by
  classical
  have h : pairs (fun i => x i.succ) a (fun i => m i.succ) ≤
      ∑ i : Fin n, ∑ i', if i.succ < i' ∧ x i.succ = a ∧ x i' = a ∧ 0 < m i.succ ∧ 0 < m i' ∧
        sep x a m i.succ i' then 1 else 0 := by
    refine sum_le_sum fun i _ => ?_
    rw [Fin.sum_univ_succ]
    refine le_add_left (sum_le_sum fun i' _ => ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨g1, g2, g3, g4, g5, j, g6, g7, g8, g9⟩ := h1
      exact absurd ⟨by simpa using g1, g2, g3, g4, g5, j.succ, by simpa using g6,
        by simpa using g7, g8, g9⟩ h2
    · exact Nat.zero_le _
    · exact le_rfl
  have e : pairs x a m = (∑ i', if 0 < i' ∧ x 0 = a ∧ x i' = a ∧ 0 < m 0 ∧ 0 < m i' ∧
      sep x a m 0 i' then 1 else 0) + ∑ i : Fin n, ∑ i', if i.succ < i' ∧ x i.succ = a ∧
      x i' = a ∧ 0 < m i.succ ∧ 0 < m i' ∧ sep x a m i.succ i' then 1 else 0 := by
    unfold pairs; rw [Fin.sum_univ_succ]
  refine ⟨by rw [e]; omega, fun i' h1 h2 h3 h4 h5 => ?_⟩
  have h6 : 1 ≤ ∑ i', if 0 < i' ∧ x 0 = a ∧ x i' = a ∧ 0 < m 0 ∧ 0 < m i' ∧
      sep x a m 0 i' then 1 else 0 := by
    obtain ⟨j, g1, g2, g3⟩ := h5
    refine le_trans ?_ (single_le_sum (f := fun i' => if 0 < i' ∧ x 0 = a ∧ x i' = a ∧ 0 < m 0 ∧
      0 < m i' ∧ sep x a m 0 i' then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i'))
    rw [ite_eq_left ⟨g1.trans g2, h1, h3, h2, h4, j, g1, g2, g3⟩]
  rw [e]; omega

/-- Extra runs come from separated pairs. -/
theorem extra_le_pairs (x : Fin n → α) (a : α) (m : Fin n → ℕ) :
    extra a (copies x m) ≤ pairs x a m := by
  induction n with
  | zero => simp [copies, extra, runsFrom]
  | succ n ih =>
    obtain ⟨p1, p2⟩ := pairs_succ x a m
    have ih' := ih (fun i => x i.succ) (fun i => m i.succ)
    rw [copies_succ]
    rcases Nat.eq_zero_or_pos (m 0) with hm | hm
    · rw [hm]; simpa using ih'.trans p1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [hk]
      unfold extra at ih' ⊢
      rw [Nat.succ_eq_add_one, runsFrom_replicate]
      by_cases h0 : x 0 = a
      · simp only [h0, true_and, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
        rw [Nat.add_sub_cancel_left]
        cases hy : copies (fun i => x i.succ) (fun i => m i.succ) with
        | nil => simp [runsFrom]
        | cons b l =>
          rw [hy] at ih'
          by_cases hb : b = a
          · subst hb
            simp [runsFrom] at ih' ⊢
            omega
          · have e : runsFrom a (some a) (b :: l) = runsFrom a none (b :: l) := by
              simp [runsFrom, hb]
            rw [e]
            by_cases ha : a ∈ b :: l
            · rw [← hy, mem_copies] at ha
              obtain ⟨i', h1, h2⟩ := ha
              obtain ⟨j, j1, j2, j3⟩ := copies_head _ _ b l hy
              have hj : j < i' := by
                rcases lt_trichotomy j i' with h | h | h
                · exact h
                · subst h; exact absurd (j2.symm.trans h1) hb
                · have := j3 i' h; omega
              have := p2 i'.succ h0 hm h1 h2 ⟨j.succ, Fin.succ_pos _, by simpa using hj,
                by simpa [j2] using hb, j1⟩
              omega
            · rw [runsFrom_zero ha]; exact Nat.zero_le _
      · rw [runsFrom_other a (some (x 0)) (by simpa using h0)]
        simp only [h0, false_and, ite_false, zero_add]
        exact ih'.trans p1

end InfoTheory.PaperProofs.QaryDeletion
end
