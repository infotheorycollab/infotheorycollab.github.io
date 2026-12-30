import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Ent2

/-! # The binary random insertion channel

A history site is `none` (the insertion is missing, `A = 1`, weight `q = 1 - p`) or `some z`
(the fair bit `z` is inserted after the input bit, weight `p / 2`). -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- Weight of one history site. -/
def sw (p : ℝ) : Option Bool → ℝ
  | none => 1 - p
  | some _ => p / 2

/-- Prior weight of a history. -/
def hw (p : ℝ) {n : ℕ} (h : Fin n → Option Bool) : ℝ := ∏ i, sw p (h i)

/-- Emission of a list of input bits under a list of history sites. -/
def emitL : List Bool → List (Option Bool) → List Bool
  | b :: x, s :: h => b :: (s.toList ++ emitL x h)
  | _, _ => []

/-- Channel output of the word `x` under the history `h`. -/
def out {n : ℕ} (x : Fin n → Bool) (h : Fin n → Option Bool) : List Bool :=
  emitL (List.ofFn x) (List.ofFn h)

/-- The mask: `true` when the insertion after the bit is missing. -/
def mask {n : ℕ} (h : Fin n → Option Bool) : Fin n → Bool := fun i => (h i).isNone

/-- Emission length of a site. -/
def ell (s : Option Bool) : ℕ := s.toList.length + 1

section Weights
variable {p : ℝ}

theorem sw_pos (hp : 0 < p) (hp1 : p < 1) (s : Option Bool) : 0 < sw p s := by
  cases s <;> simp [sw] <;> linarith

theorem sum_sw (p : ℝ) : ∑ s, sw p s = 1 := by
  simp [Fintype.sum_option, sw]; ring

theorem hw_pos (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (h : Fin n → Option Bool) : 0 < hw p h :=
  prod_pos fun i _ => sw_pos hp hp1 _

theorem hw_nonneg (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (h : Fin n → Option Bool) :
    0 ≤ hw p h := (hw_pos hp hp1 h).le

theorem sum_hw (p : ℝ) (n : ℕ) : ∑ h : Fin n → Option Bool, hw p h = 1 := by
  unfold hw
  rw [← Fintype.prod_sum (fun (_ : Fin n) s => sw p s)]
  simp only [sum_sw, prod_const_one]

theorem hw_cons (p : ℝ) {n : ℕ} (s : Option Bool) (h : Fin n → Option Bool) :
    hw p (Fin.cons s h : Fin (n + 1) → Option Bool) = sw p s * hw p h := by
  simp [hw, Fin.prod_univ_succ]

theorem hw_append (p : ℝ) {u v : ℕ} (h : Fin u → Option Bool) (k : Fin v → Option Bool) :
    hw p (Fin.append h k) = hw p h * hw p k := by
  simp [hw, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

end Weights

section Lists

theorem emitL_append {x₁ : List Bool} {h₁ : List (Option Bool)} (hl : x₁.length = h₁.length)
    (x₂ : List Bool) (h₂ : List (Option Bool)) :
    emitL (x₁ ++ x₂) (h₁ ++ h₂) = emitL x₁ h₁ ++ emitL x₂ h₂ := by
  induction x₁ generalizing h₁ with
  | nil =>
    cases h₁ with
    | nil => simp [emitL]
    | cons _ _ => simp at hl
  | cons b x ih =>
    cases h₁ with
    | nil => simp at hl
    | cons s h =>
      simp only [List.cons_append, emitL, List.append_assoc]
      rw [ih (by simpa using hl)]

theorem out_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) (s : Option Bool)
    (h : Fin n → Option Bool) :
    out (Fin.cons b x : Fin (n + 1) → Bool) (Fin.cons s h) = b :: (s.toList ++ out x h) := by
  simp [out, List.ofFn_succ, emitL]

theorem out_zero (x : Fin 0 → Bool) (h : Fin 0 → Option Bool) : out x h = [] := by
  simp [out, emitL]

theorem out_append {u v : ℕ} (x : Fin u → Bool) (z : Fin v → Bool) (h : Fin u → Option Bool)
    (k : Fin v → Option Bool) :
    out (Fin.append x z) (Fin.append h k) = out x h ++ out z k := by
  simp only [out, List.ofFn_fin_append]
  exact emitL_append (by simp) _ _

theorem length_out {n : ℕ} (x : Fin n → Bool) (h : Fin n → Option Bool) :
    (out x h).length = ∑ i, ell (h i) := by
  induction n with
  | zero => simp [out_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h, out_cons]
    simp only [List.length_cons, List.length_append, ih, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, ell, Fin.tail]
    ring

theorem le_length_out {n : ℕ} (x : Fin n → Bool) (h : Fin n → Option Bool) :
    n ≤ (out x h).length := by
  rw [length_out]
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => by simp [ell]

theorem length_out_le {n : ℕ} (x : Fin n → Bool) (h : Fin n → Option Bool) :
    (out x h).length ≤ 2 * n := by
  rw [length_out]
  calc ∑ i, ell (h i) ≤ ∑ _i : Fin n, 2 := sum_le_sum fun i _ => by
        cases h i <;> simp [ell]
    _ = 2 * n := by simp [mul_comm]

/-- The output length depends only on the history. -/
theorem length_out_eq {n : ℕ} (x x' : Fin n → Bool) (h : Fin n → Option Bool) :
    (out x h).length = (out x' h).length := by rw [length_out, length_out]

end Lists

section Sums
variable {α : Type*} [Fintype α]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ f, F f = ∑ a, ∑ g : Fin n → α, F (Fin.cons a g) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Splitting a tuple into two blocks. -/
def appendEquiv (u v : ℕ) : (Fin u → α) × (Fin v → α) ≃ (Fin (u + v) → α) where
  toFun f := Fin.append f.1 f.2
  invFun f := (fun i => f (Fin.castAdd v i), fun j => f (Fin.natAdd u j))
  left_inv f := by simp [Fin.append_left, Fin.append_right]
  right_inv f := Fin.append_castAdd_natAdd

theorem sum_append {u v : ℕ} (F : (Fin (u + v) → α) → ℝ) :
    ∑ f, F f = ∑ a : Fin u → α, ∑ b : Fin v → α, F (Fin.append a b) := by
  rw [← (appendEquiv u v).sum_comp, Fintype.sum_prod_type]
  rfl

end Sums

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
