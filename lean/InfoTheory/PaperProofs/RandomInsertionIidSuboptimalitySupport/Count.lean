import Mathlib

/-! # Counting solutions of a system of bit equalities with fresh positions (Lemma 4, Step 5). -/

noncomputable section
open scoped Classical
open Finset

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- Bit `i` of a word given as a function, as an option. -/
def gv {L : ℕ} (y : Fin L → Bool) (i : ℕ) : Option Bool := (List.ofFn y)[i]?

theorem gv_eq {L : ℕ} (y : Fin L → Bool) {i : ℕ} (hi : i < L) : gv y i = some (y ⟨i, hi⟩) := by
  simp [gv, hi]

/-- Flip of bit `t`. -/
def flipAt {L : ℕ} (t : Fin L) (y : Fin L → Bool) : Fin L → Bool :=
  Function.update y t (!y t)

theorem flipAt_invol {L : ℕ} (t : Fin L) : Function.Involutive (flipAt t) := by
  intro y; funext s; unfold flipAt
  by_cases h : s = t
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem gv_flipAt {L : ℕ} (t : Fin L) (y : Fin L → Bool) {i : ℕ} (hi : i < L) :
    gv (flipAt t y) i = if i = t.val then some (!y t) else gv y i := by
  rw [gv_eq _ hi, gv_eq _ hi]
  unfold flipAt
  by_cases h : i = t.val
  · have : (⟨i, hi⟩ : Fin L) = t := Fin.ext h
    rw [if_pos h, this, Function.update_self]
  · have : (⟨i, hi⟩ : Fin L) ≠ t := fun e => h (by rw [← e])
    rw [if_neg h, Function.update_of_ne this]

/-- Indicator of the first `n` equations `y[P i] = y[R i]`. -/
def eqInd {L : ℕ} (P R : ℕ → ℕ) (n : ℕ) (y : Fin L → Bool) : ℝ :=
  ∏ i ∈ range n, if gv y (P i) = gv y (R i) then 1 else 0

/-- Each equation with a fresh position halves the number of solutions. -/
theorem sum_eqInd {L : ℕ} (P R T : ℕ → ℕ) (n : ℕ)
    (hT : ∀ i < n, (T i = P i ∨ T i = R i) ∧ P i ≠ R i ∧ P i < L ∧ R i < L)
    (hfresh : ∀ i < n, ∀ j < i, P j ≠ T i ∧ R j ≠ T i) :
    ∑ y : Fin L → Bool, eqInd P R n y = 2 ^ L / 2 ^ n := by
  induction n with
  | zero => simp [eqInd]
  | succ n ih =>
    have ih' := ih (fun i hi => hT i (by omega)) (fun i hi j hj => hfresh i (by omega) j hj)
    obtain ⟨hTn, hPR, hPL, hRL⟩ := hT n (by omega)
    have hTL : T n < L := by rcases hTn with e | e <;> rw [e] <;> assumption
    set t : Fin L := ⟨T n, hTL⟩
    -- the earlier equations do not see the flip
    have hold : ∀ y, eqInd P R n (flipAt t y) = eqInd P R n y := by
      intro y
      unfold eqInd
      refine prod_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      obtain ⟨a1, a2⟩ := hfresh n (by omega) j hj'
      obtain ⟨_, _, hPj, hRj⟩ := hT j (by omega)
      rw [gv_flipAt t y hPj, gv_flipAt t y hRj, if_neg a1, if_neg a2]
    -- the new equation toggles
    have hnew : ∀ y, (if gv (flipAt t y) (P n) = gv (flipAt t y) (R n) then (1 : ℝ) else 0) =
        1 - (if gv y (P n) = gv y (R n) then 1 else 0) := by
      intro y
      rw [gv_flipAt t y hPL, gv_flipAt t y hRL, gv_eq y hPL, gv_eq y hRL]
      rcases hTn with e | e
      · have h1 : P n = t.val := by simp [t, e]
        have h2 : R n ≠ t.val := fun h => hPR (h1.trans h.symm)
        have ht : t = ⟨P n, hPL⟩ := Fin.ext h1.symm
        rw [if_pos h1, if_neg h2, ht]
        cases y ⟨P n, hPL⟩ <;> cases y ⟨R n, hRL⟩ <;> simp
      · have h1 : R n = t.val := by simp [t, e]
        have h2 : P n ≠ t.val := fun h => hPR (h.trans h1.symm)
        have ht : t = ⟨R n, hRL⟩ := Fin.ext h1.symm
        rw [if_neg h2, if_pos h1, ht]
        cases y ⟨P n, hPL⟩ <;> cases y ⟨R n, hRL⟩ <;> simp
    have hsucc : ∀ y : Fin L → Bool, eqInd P R (n + 1) y =
        eqInd P R n y * (if gv y (P n) = gv y (R n) then 1 else 0) := by
      intro y; unfold eqInd; rw [prod_range_succ]
    have hswap : ∑ y : Fin L → Bool, eqInd P R (n + 1) y =
        ∑ y : Fin L → Bool, eqInd P R n y * (1 - (if gv y (P n) = gv y (R n) then 1 else 0)) := by
      rw [← Equiv.sum_comp (flipAt_invol t).toPerm]
      refine sum_congr rfl fun y _ => ?_
      simp only [Function.Involutive.coe_toPerm]
      rw [hsucc, hold, hnew]
    have hsum : 2 * ∑ y : Fin L → Bool, eqInd P R (n + 1) y = ∑ y : Fin L → Bool, eqInd P R n y := by
      have e2 := hswap
      simp only [mul_sub, mul_one, sum_sub_distrib] at e2
      simp only [hsucc] at e2 ⊢
      linarith
    rw [ih'] at hsum
    rw [pow_succ, ← div_div, ← hsum]
    ring

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
