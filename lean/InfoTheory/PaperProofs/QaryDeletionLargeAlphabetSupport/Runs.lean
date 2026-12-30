import Mathlib

/-! The run-length test weight: normalization and cost. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open Real Finset
open scoped Nat
namespace InfoTheory.PaperProofs.QaryDeletion

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Weight of a letter starting a new run, given the set of earlier letters. -/
def lw (w : ℝ) (S : Finset α) (b : α) : ℝ := if b ∈ S then w else (Fintype.card α : ℝ)⁻¹

/-- Weight of the remaining word when a run of `a` has reached length `j` and the letters seen so
far are `S`. A completed run of length `j` has weight `P j`. -/
def tailWeight (P : ℕ → ℝ) (w : ℝ) : Finset α → α → ℕ → List α → ℝ
  | _, _, j, [] => P j
  | S, a, j, b :: l => if b = a then tailWeight P w S a (j + 1) l
      else P j * lw w S b * tailWeight P w (insert b S) b 1 l

/-- The run-length weight of a word. -/
def runWeight (P : ℕ → ℝ) (w : ℝ) : List α → ℝ
  | [] => 1
  | a :: l => (Fintype.card α : ℝ)⁻¹ * tailWeight P w {a} a 1 l

/-- Total letter weight of `m` further runs after `d` distinct letters. -/
def fwd (q w : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, d => ((d:ℝ) - 1) * w * fwd q w m d + (q - d) / q * fwd q w m (d + 1)

/-- Renewal weight of `m` further runs. -/
def ren (P : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, j => P j
  | 0, _ + 1, _ => 0
  | k + 1, 0, j => ren P k 0 (j + 1)
  | k + 1, m + 1, j => ren P k (m + 1) (j + 1) + P j * ren P k m 1

theorem ren_big (P : ℕ → ℝ) (k m j : ℕ) (h : k < m) : ren P k m j = 0 := by
  induction k generalizing m j with
  | zero => obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rfl
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [ren, ih (m + 1) (j + 1) (by omega), ih m 1 (by omega)]

theorem ren_nonneg {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j) (k m j : ℕ) : 0 ≤ ren P k m j := by
  induction k generalizing m j with
  | zero => cases m <;> simp [ren, hP]
  | succ k ih =>
    cases m with
    | zero => exact ih _ _
    | succ m => exact add_nonneg (ih _ _) (mul_nonneg (hP _) (ih _ _))

theorem ren_sum_succ (P : ℕ → ℝ) (g : ℕ → ℝ) (k j : ℕ) :
    ∑ m ∈ range (k + 2), ren P (k + 1) m j * g m =
      ∑ m ∈ range (k + 1), ren P k m (j + 1) * g m +
        P j * ∑ m ∈ range (k + 1), ren P k m 1 * g (m + 1) := by
  rw [sum_range_succ']
  simp only [ren, add_mul, sum_add_distrib]
  have h : ∑ m ∈ range (k + 1), ren P k m (j + 1) * g m =
      ∑ m ∈ range (k + 1), ren P k (m + 1) (j + 1) * g (m + 1) + ren P k 0 (j + 1) * g 0 := by
    rw [← sum_range_succ' (fun m => ren P k m (j + 1) * g m), sum_range_succ _ (k + 1),
      ren_big P k (k + 1) _ (by omega)]
    simp
  rw [h, mul_sum]
  simp only [mul_assoc]
  ring

/-- Independent positive increments hit a level at most once. -/
theorem ren_total {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j) (h0 : P 0 = 0)
    (h1 : ∀ N, ∑ j ∈ range N, P j ≤ 1) (k j : ℕ) :
    ∑ m ∈ range (k + 1), ren P k m j ≤ 1 - ∑ i ∈ range j, P i := by
  induction k generalizing j with
  | zero => have := h1 (j + 1); rw [sum_range_succ] at this; simp [ren]; linarith
  | succ k ih =>
    have h := ren_sum_succ P (fun _ => 1) k j
    simp only [mul_one] at h
    rw [h]
    have h2 := ih (j + 1)
    have h3 := ih 1
    rw [sum_range_succ (fun i => P i) j] at h2
    simp only [sum_range_one, h0, sub_zero] at h3
    nlinarith [hP j]

theorem sum_cons (k : ℕ) (g : List α → ℝ) : ∑ y : Fin (k + 1) → α, g (List.ofFn y) =
    ∑ b : α, ∑ y : Fin k → α, g (b :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  congr 1
  simp [Fin.consEquiv, List.ofFn_succ]

theorem tailWeight_sum (P : ℕ → ℝ) (w : ℝ) (k : ℕ) (S : Finset α) (a : α) (ha : a ∈ S) (j : ℕ) :
    ∑ y : Fin k → α, tailWeight P w S a j (List.ofFn y) =
      ∑ m ∈ range (k + 1), ren P k m j * fwd (Fintype.card α) w m S.card := by
  induction k generalizing S a j with
  | zero => simp [tailWeight, ren, fwd]
  | succ k ih =>
    rw [sum_cons, ren_sum_succ]
    have e (b : α) : ∑ y : Fin k → α, tailWeight P w S a j (b :: List.ofFn y) =
        if b = a then ∑ m ∈ range (k + 1), ren P k m (j + 1) * fwd (Fintype.card α) w m S.card
        else if b ∈ S then P j * w * ∑ m ∈ range (k + 1), ren P k m 1 * fwd (Fintype.card α) w m S.card
        else P j * (Fintype.card α : ℝ)⁻¹ *
          ∑ m ∈ range (k + 1), ren P k m 1 * fwd (Fintype.card α) w m (S.card + 1) := by
      simp only [tailWeight]
      by_cases h : b = a
      · simp only [h, ite_true]; exact ih S a ha (j + 1)
      · simp only [h, ite_false, ← mul_sum, ih (insert b S) b (mem_insert_self _ _) 1, lw]
        by_cases hS : b ∈ S
        · simp [hS]
        · simp [hS, card_insert_of_notMem]
    simp_rw [e]
    set X := ∑ m ∈ range (k + 1), ren P k m (j + 1) * fwd (Fintype.card α) w m S.card
    set Y := ∑ m ∈ range (k + 1), ren P k m 1 * fwd (Fintype.card α) w m S.card with hY
    set V := ∑ m ∈ range (k + 1), ren P k m 1 * fwd (Fintype.card α) w m (S.card + 1) with hV
    have e2 (b : α) : (if b = a then X else if b ∈ S then P j * w * Y else
        P j * (Fintype.card α : ℝ)⁻¹ * V) = (if b = a then X - P j * w * Y else 0) +
        ((if b ∈ S then P j * w * Y - P j * (Fintype.card α : ℝ)⁻¹ * V else 0) +
          P j * (Fintype.card α : ℝ)⁻¹ * V) := by
      by_cases h : b = a
      · subst h; simp [ha]
      · by_cases hS : b ∈ S <;> simp [h, hS]
    simp_rw [e2]
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_mem]
    simp only [mem_univ, ite_true, univ_inter, sum_const, card_univ, nsmul_eq_mul]
    have hq : (Fintype.card α : ℝ) ≠ 0 := by
      have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
      positivity
    have e3 : ∑ m ∈ range (k + 1), ren P k m 1 * fwd (Fintype.card α) w (m + 1) S.card =
        ((S.card:ℝ) - 1) * w * Y + ((Fintype.card α : ℝ) - S.card) / Fintype.card α * V := by
      rw [hY, hV, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      simp only [fwd]; ring
    rw [e3]
    field_simp
    ring

/-- Total weight of the words of length `k + 1`. -/
theorem runWeight_sum_le {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j) (h0 : P 0 = 0)
    (h1 : ∀ N, ∑ j ∈ range N, P j ≤ 1) [Nonempty α] (w : ℝ) (k : ℕ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ m ≤ k, fwd (Fintype.card α) w m 1 ≤ M) :
    ∑ y : Fin (k + 1) → α, runWeight P w (List.ofFn y) ≤ M := by
  rw [sum_cons]
  simp only [runWeight, ← mul_sum, tailWeight_sum P w k {_} _ (mem_singleton_self _), card_singleton]
  have hq : (Fintype.card α : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hq]
  calc _ ≤ ∑ m ∈ range (k + 1), ren P k m 1 * M := sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_left (hM m (by simpa [Nat.lt_succ_iff] using hm)) (ren_nonneg hP _ _ _)
    _ = (∑ m ∈ range (k + 1), ren P k m 1) * M := by rw [sum_mul]
    _ ≤ 1 * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM0
      have := ren_total hP h0 h1 k 1
      simpa [h0] using this
    _ = M := one_mul M

/-- Zero-truncated Poisson weights. -/
def ztp (s : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else s ^ j / (j ! * (exp s - 1))

theorem ztp_nonneg {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 ≤ ztp s j := by
  unfold ztp
  have : 0 < exp s - 1 := by linarith [add_one_lt_exp hs.ne']
  split <;> positivity

theorem ztp_sum {s : ℝ} (hs : 0 < s) (N : ℕ) : ∑ j ∈ range N, ztp s j ≤ 1 := by
  have hz : 0 < exp s - 1 := by linarith [add_one_lt_exp hs.ne']
  cases N with
  | zero => simp
  | succ N =>
    have h := sum_le_exp_of_nonneg hs.le (N + 1)
    rw [sum_range_succ'] at h ⊢
    simp only [ztp, Nat.succ_ne_zero, ite_false, ite_true, add_zero]
    have e : ∑ j ∈ range N, s ^ (j + 1) / ((j + 1)! * (exp s - 1)) =
        (∑ j ∈ range N, s ^ (j + 1) / (j + 1)!) / (exp s - 1) := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by rw [div_div]
    rw [e, div_le_one hz]
    simp at h; linarith

theorem ztp_log {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ≠ 0) :
    0 < ztp s j ∧ -log (ztp s j) = log (j !) + log (exp s - 1) - j * log s := by
  have hz : 0 < exp s - 1 := by linarith [add_one_lt_exp hs.ne']
  have hf : (0:ℝ) < j ! := by positivity
  rw [ztp, ite_eq_right hj]
  refine ⟨by positivity, ?_⟩
  rw [log_div (by positivity) (by positivity), log_mul hf.ne' hz.ne', log_pow]
  ring

/-- Number of maximal runs of `a` in a word, the preceding letter being `p`. -/
def runsFrom (a : α) : Option α → List α → ℕ
  | _, [] => 0
  | p, b :: l => (if b = a ∧ p ≠ some b then 1 else 0) + runsFrom a (some b) l

/-- Maximal runs of `a` beyond the first. -/
def extra (a : α) (y : List α) : ℕ := runsFrom a none y - 1

def totRuns : Option α → List α → ℕ
  | _, [] => 0
  | p, b :: l => (if p ≠ some b then 1 else 0) + totRuns (some b) l

def newLetters : Finset α → List α → ℕ
  | _, [] => 0
  | S, b :: l => (if b ∈ S then 0 else 1) + newLetters (insert b S) l

theorem totRuns_eq (p : Option α) (y : List α) : totRuns p y = ∑ a, runsFrom a p y := by
  induction y generalizing p with
  | nil => simp [totRuns, runsFrom]
  | cons b l ih =>
    simp only [totRuns, runsFrom, sum_add_distrib, ih]
    congr 1
    by_cases h : p = some b <;> simp [h]

theorem newLetters_eq (S : Finset α) (y : List α) :
    newLetters S y = ∑ a, if a ∈ y ∧ a ∉ S then 1 else 0 := by
  induction y generalizing S with
  | nil => simp [newLetters]
  | cons b l ih =>
    have e : (if b ∈ S then 0 else 1) = ∑ a, if a = b ∧ a ∉ S then 1 else 0 := by
      rw [sum_eq_single b (fun a _ h => by simp [h]) (by simp)]
      by_cases h : b ∈ S <;> simp [h]
    simp only [newLetters, ih]
    rw [e, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a = b
    · subst h; by_cases h2 : a ∈ S <;> simp [h2]
    · by_cases h2 : a ∈ S <;> by_cases h3 : a ∈ l <;> simp [h, h2, h3]

theorem log_fact_add (a b : ℕ) : log (a !) + log (b !) ≤ log ((a + b)!) := by
  rw [← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

theorem lw_pos {w : ℝ} (hw : 0 < w) (S : Finset α) (b : α) : 0 < lw w S b := by
  unfold lw
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨b⟩
  split <;> positivity

theorem fact_base (a : α) (c : α → ℕ) (j : ℕ) : ∑ b, log ((c b)!) + log (j !) ≤
    ∑ b, log ((c b + if b = a then j else 0)!) := by
  have e : ∑ b, (if b = a then log (j !) else 0) = log (j !) := by simp
  rw [← e, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases h : b = a
  · simpa [h] using log_fact_add (c a) j
  · simp [h]

theorem tailWeight_cost {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (y : List α) (S : Finset α) (a : α)
    (ha : a ∈ S) {j : ℕ} (hj : j ≠ 0) (c : α → ℕ) :
    0 < tailWeight (ztp s) w S a j y ∧
    ∑ b, log ((c b)!) - log (tailWeight (ztp s) w S a j y) ≤
      ∑ b, log ((c b + (if b = a then j else 0) + y.count b)!) +
        log (exp s - 1) * (1 + totRuns (some a) y) - (j + y.length) * log s -
        log w * (totRuns (some a) y - newLetters S y) +
        log (Fintype.card α) * newLetters S y := by
  induction y generalizing S a j c with
  | nil =>
    obtain ⟨h1, h2⟩ := ztp_log hs hj
    refine ⟨h1, ?_⟩
    have := fact_base a c j
    simp only [tailWeight, totRuns, newLetters, List.count_nil, List.length_nil, add_zero,
      Nat.cast_zero, sub_zero, mul_zero, mul_one]
    linarith
  | cons b l ih =>
    by_cases h : b = a
    · subst h
      obtain ⟨h1, h2⟩ := ih S b ha (Nat.succ_ne_zero j) c
      simp only [tailWeight, ite_true]
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      have e : ∀ d, c d + (if d = b then j + 1 else 0) + l.count d =
          c d + (if d = b then j else 0) + (b :: l).count d := fun d => by
        by_cases hd : d = b
        · subst hd; simp; omega
        · simp [hd, List.count_cons, Ne.symm hd]
      simp only [e, totRuns, newLetters, List.length_cons, ha, insert_eq_of_mem, ne_eq,
        not_true_eq_false, ite_false, ite_true, zero_add]
      push_cast
      ring
    · obtain ⟨h1, h2⟩ := ih (insert b S) b (mem_insert_self _ _) one_ne_zero
        (fun d => c d + if d = a then j else 0)
      obtain ⟨z1, z2⟩ := ztp_log hs hj
      have hl := lw_pos hw S b
      simp only [tailWeight, h, ite_false]
      refine ⟨by positivity, ?_⟩
      rw [log_mul (mul_pos z1 hl).ne' h1.ne', log_mul z1.ne' hl.ne']
      have e : ∀ d, c d + (if d = a then j else 0) + (if d = b then 1 else 0) + l.count d =
          c d + (if d = a then j else 0) + (b :: l).count d := fun d => by
        by_cases hd : d = b
        · subst hd; simp; omega
        · simp [hd, List.count_cons, Ne.symm hd]
      simp only [e] at h2
      have hb := fact_base a c j
      have hne : some a ≠ some b := fun hh => h (Option.some.inj hh).symm
      simp only [totRuns, newLetters, List.length_cons, hne, ne_eq, not_false_eq_true, ite_true]
      push_cast at h2 ⊢
      by_cases hS : b ∈ S
      · have hlw : log (lw w S b) = log w := by simp [lw, hS]
        rw [hlw]
        simp only [hS, ite_true]
        push_cast
        linarith
      · have hlw : log (lw w S b) = -log (Fintype.card α) := by simp [lw, hS]
        rw [hlw]
        simp only [hS, ite_false]
        push_cast
        linarith

theorem runWeight_pos {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (y : List α) :
    0 < runWeight (ztp s) w y := by
  cases y with
  | nil => exact one_pos
  | cons a l =>
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    exact mul_pos (by positivity)
      (tailWeight_cost hs hw l {a} a (mem_singleton_self _) one_ne_zero (fun _ => 0)).1

theorem runsFrom_pos {a : α} {y : List α} (h : a ∈ y) : 0 < runsFrom a none y := by
  suffices H : ∀ p : Option α, p ≠ some a → 0 < runsFrom a p y from H none (by simp)
  induction y with
  | nil => simp at h
  | cons b l ih =>
    intro p hp
    by_cases hb : b = a
    · subst hb; simp [runsFrom, hp]
    · have h2 : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      have := ih h2 (some b) (by simpa using hb)
      simp only [runsFrom]; omega

theorem runsFrom_zero {a : α} {y : List α} (h : a ∉ y) (p : Option α) : runsFrom a p y = 0 := by
  induction y generalizing p with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [runsFrom, Ne.symm h.1, ih h.2]

/-- The cost of a word under the run-length weight, letter by letter. -/
theorem runWeight_cost {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (y : List α) :
    -log (runWeight (ztp s) w y) ≤ ∑ a, (log ((y.count a)!) +
      (if a ∈ y then log (Fintype.card α) + log (exp s - 1) else 0) +
      (log (exp s - 1) - log w) * extra a y) - y.length * log s := by
  cases y with
  | nil => simp [runWeight, extra, runsFrom]
  | cons a l =>
    have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    have hq' : (Fintype.card α : ℝ)⁻¹ ≠ 0 := by positivity
    obtain ⟨h1, h2⟩ := tailWeight_cost hs hw l {a} a (mem_singleton_self _) one_ne_zero (fun _ => 0)
    simp only [runWeight]
    rw [log_mul hq' h1.ne', log_inv]
    have e1 : ∀ d, 0 + (if d = a then 1 else 0) + l.count d = (a :: l).count d := fun d => by
      by_cases hd : d = a
      · subst hd; simp; omega
      · simp [hd, List.count_cons, Ne.symm hd]
    simp only [e1, Nat.factorial_zero, Nat.cast_one, log_one, sum_const_zero] at h2
    have e2 : ((1 + totRuns (some a) l : ℕ) : ℝ) = ∑ b, (runsFrom b none (a :: l) : ℝ) := by
      have : 1 + totRuns (some a) l = totRuns none (a :: l) := by simp [totRuns]
      rw [this, totRuns_eq]; push_cast; rfl
    have e3 : ((1 + newLetters {a} l : ℕ) : ℝ) = ∑ b, if b ∈ a :: l then (1:ℝ) else 0 := by
      have : 1 + newLetters {a} l = newLetters ∅ (a :: l) := by simp [newLetters]
      rw [this, newLetters_eq]; push_cast
      exact sum_congr rfl fun b _ => by simp
    have e4 : ∀ b, (extra b (a :: l) : ℝ) = runsFrom b none (a :: l) -
        if b ∈ a :: l then (1:ℝ) else 0 := fun b => by
      unfold extra
      by_cases hb : b ∈ a :: l
      · rw [ite_eq_left hb, Nat.cast_sub (runsFrom_pos hb)]; simp
      · rw [ite_eq_right hb, runsFrom_zero hb]; simp
    have e5 : ∀ b, (if b ∈ a :: l then log (Fintype.card α) + log (exp s - 1) else 0) =
        (log (Fintype.card α) + log (exp s - 1)) * if b ∈ a :: l then (1:ℝ) else 0 := fun b => by
      split <;> simp
    simp only [e4, e5]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← e2, ← e3]
    simp only [List.length_cons]
    push_cast at h2 ⊢
    linarith

/-- Total letter weight of `m`-run words with `d` distinct letters. -/
def vrec (q w : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, d => if d = 1 then 1 else 0
  | m + 2, 0 => 0
  | m + 2, d + 1 => (d:ℝ) * w * vrec q w (m + 1) (d + 1) + (q - d) / q * vrec q w (m + 1) d

/-- `W_m`, the letter weight of all consecutive-distinct `m`-run sequences. -/
def Wm (q : ℕ) (w : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1 else ∑ d ∈ Icc 1 (min m q), vrec q w m d

theorem vrec_zero (q w : ℝ) (m : ℕ) : vrec q w m 0 = 0 := by
  rcases m with _ | _ | m <;> simp [vrec]

theorem vrec_big (q w : ℝ) (m d : ℕ) (h : m < d) : vrec q w m d = 0 := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | m
    · simp only [vrec]; rw [ite_eq_right (by omega)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp [vrec, ih (d + 1) (by omega), ih d (by omega)]

theorem vrec_card (q : ℕ) (hq : 0 < q) (w : ℝ) (m d : ℕ) (h : q < d) : vrec q w m d = 0 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | m
    · simp only [vrec]; rw [ite_eq_right (by omega)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rcases Nat.lt_or_ge q d with h2 | h2
      · simp [vrec, ih (d + 1) (by omega), ih d h2]
      · have : d = q := by omega
        subst this
        simp [vrec, ih (d + 1) (by omega)]

theorem vrec_fwd (q w : ℝ) (m j : ℕ) :
    ∑ d ∈ range (j + 2), vrec q w (j + 1) d * fwd q w m d = fwd q w (m + j) 1 := by
  induction j generalizing m with
  | zero => simp [sum_range_succ, vrec, vrec_zero]
  | succ j ih =>
    rw [sum_range_succ']
    simp only [vrec, zero_mul, add_zero, add_mul, sum_add_distrib]
    have h := ih (m + 1)
    simp only [fwd, mul_add, sum_add_distrib] at h
    rw [show m + (j + 1) = m + 1 + j by omega, ← h]
    congr 1
    · rw [sum_range_succ, vrec_big _ _ _ _ (by omega), sum_range_succ' _ (j + 1)]
      simp only [vrec_zero]
      push_cast
      simp only [mul_zero, zero_mul, add_zero]
      exact sum_congr rfl fun d _ => by ring
    · exact sum_congr rfl fun d _ => by ring

theorem Wm_eq (q : ℕ) (hq : 0 < q) (w : ℝ) (m : ℕ) : Wm q w (m + 1) = fwd q w m 1 := by
  have h := vrec_fwd q w 0 m
  simp only [fwd, mul_one, zero_add] at h
  rw [← h, Wm, ite_eq_right (Nat.succ_ne_zero m)]
  refine sum_subset (fun d hd => ?_) fun d hd hd2 => ?_
  · simp at hd ⊢; omega
  · simp only [mem_range, mem_Icc, not_and] at hd hd2
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · exact vrec_zero _ _ _
    · exact vrec_card q hq w _ d (by have := hd2 h0; omega)

theorem fwd_pos {q : ℕ} (hq : 2 ≤ q) {w : ℝ} (hw : 0 < w) (m d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ q) :
    0 < fwd q w m d := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  induction m generalizing d with
  | zero => exact one_pos
  | succ m ih =>
    have hd : (1:ℝ) ≤ d := by exact_mod_cast h1
    have h3 := ih d h1 h2
    simp only [fwd]
    rcases Nat.lt_or_ge d q with h | h
    · have h4 := ih (d + 1) (by omega) h
      have h5 : (d:ℝ) < q := by exact_mod_cast h
      have : 0 ≤ ((d:ℝ) - 1) * w * fwd q w m d :=
        mul_nonneg (mul_nonneg (by linarith) hw.le) h3.le
      have := mul_pos (div_pos (sub_pos.mpr h5) hq') h4
      linarith
    · have : d = q := le_antisymm h2 h
      subst this
      have : (2:ℝ) ≤ d := by exact_mod_cast hq
      simp only [sub_self, zero_div, zero_mul, add_zero]
      exact mul_pos (mul_pos (by linarith) hw) h3

theorem fwd_le {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (m d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ q) :
    0 ≤ fwd q w m d ∧ fwd q w m d ≤ (1 + (d + m) * w) ^ m := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  induction m generalizing d with
  | zero => simp [fwd]
  | succ m ih =>
    obtain ⟨a1, a2⟩ := ih d h1 h2
    have hd : (1:ℝ) ≤ d := by exact_mod_cast h1
    have hdq : (d:ℝ) ≤ q := by exact_mod_cast h2
    have hc : 0 ≤ ((d:ℝ) - 1) * w := mul_nonneg (by linarith) hw
    have hc2 : 0 ≤ ((q:ℝ) - d) / q := div_nonneg (by linarith) hq'.le
    have hc3 : ((q:ℝ) - d) / q ≤ 1 := by rw [div_le_one hq']; linarith
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    set R : ℝ := 1 + (d + (m + 1)) * w with hR
    have hR0 : 0 ≤ R := by positivity
    have b1 : fwd q w m d ≤ R ^ m := a2.trans (pow_le_pow_left₀ (by positivity) (by rw [hR]; nlinarith) m)
    have b2 : 0 ≤ ((q:ℝ) - d) / q * fwd q w m (d + 1) ∧
        ((q:ℝ) - d) / q * fwd q w m (d + 1) ≤ R ^ m := by
      rcases Nat.lt_or_ge d q with h | h
      · obtain ⟨c1, c2⟩ := ih (d + 1) (by omega) h
        refine ⟨mul_nonneg hc2 c1, ?_⟩
        have : fwd q w m (d + 1) ≤ R ^ m := c2.trans (le_of_eq (by rw [hR]; push_cast; ring))
        calc _ ≤ 1 * fwd q w m (d + 1) := mul_le_mul_of_nonneg_right hc3 c1
          _ ≤ _ := by linarith
      · have : (d:ℝ) = q := by exact_mod_cast le_antisymm h2 h
        rw [this]; simp; positivity
    simp only [fwd]
    refine ⟨add_nonneg (mul_nonneg hc a1) b2.1, ?_⟩
    push_cast
    rw [← hR, pow_succ]
    have b3 := mul_le_mul_of_nonneg_left b1 hc
    have : ((d:ℝ) - 1) * w + 1 ≤ R := by rw [hR]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (pow_nonneg hR0 m)]

/-- `G*(k) = max_{m ≤ k} ln W_m`. -/
def Gst (q : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  (range (k + 1)).sup' nonempty_range_add_one fun m => log (Wm q w m)

theorem Wm_pos {q : ℕ} (hq : 2 ≤ q) {w : ℝ} (hw : 0 < w) (m : ℕ) : 0 < Wm q w m := by
  cases m with
  | zero => simp [Wm]
  | succ m => rw [Wm_eq q (by omega)]; exact fwd_pos hq hw m 1 le_rfl (by omega)

theorem Gst_nonneg (q : ℕ) (w : ℝ) (k : ℕ) : 0 ≤ Gst q w k := by
  have := le_sup' (fun m => log (Wm q w m)) (mem_range.mpr (Nat.succ_pos k))
  have e : log (Wm q w 0) = 0 := by simp [Wm]
  rw [← e]; exact this

theorem Wm_le_Gst {q : ℕ} (hq : 2 ≤ q) {w : ℝ} (hw : 0 < w) {m k : ℕ} (h : m ≤ k) :
    Wm q w m ≤ exp (Gst q w k) := by
  rw [← log_le_iff_le_exp (Wm_pos hq hw m)]
  exact le_sup' (fun m => log (Wm q w m)) (mem_range.mpr (by omega))

theorem Gst_le {q : ℕ} (hq : 2 ≤ q) {w : ℝ} (hw : 0 < w) (k : ℕ) : Gst q w k ≤ k ^ 2 * w := by
  refine sup'_le _ _ fun m hm => ?_
  have hmk : m ≤ k := by simpa [Nat.lt_succ_iff] using hm
  have hk : (m:ℝ) ≤ k := by exact_mod_cast hmk
  cases m with
  | zero => simp [Wm]; positivity
  | succ m =>
    rw [Wm_eq q (by omega)]
    obtain ⟨h0, h1⟩ := fwd_le (q := q) (by omega) hw.le m 1 le_rfl (by omega)
    have hp := fwd_pos hq hw m 1 le_rfl (by omega)
    push_cast at h1 hk
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hx : (0:ℝ) < 1 + (1 + m) * w := by positivity
    calc log (fwd q w m 1) ≤ log ((1 + (1 + m) * w) ^ m) := log_le_log hp h1
      _ = m * log (1 + (1 + m) * w) := log_pow _ _
      _ ≤ m * ((1 + m) * w) := mul_le_mul_of_nonneg_left
        (by linarith [log_le_sub_one_of_pos hx]) hm0
      _ ≤ k ^ 2 * w := by nlinarith [mul_nonneg hm0 hw.le, mul_nonneg (sub_nonneg.mpr hk) hw.le]

theorem W_two {q : ℕ} (hq : 2 ≤ q) (w : ℝ) : Wm q w 2 = (q - 1) / q := by
  rw [Wm_eq q (by omega)]; simp [fwd]

end InfoTheory.PaperProofs.QaryDeletion
end
