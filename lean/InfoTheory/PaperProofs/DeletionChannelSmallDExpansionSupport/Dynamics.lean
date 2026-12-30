import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! Deterministic contexts with positive weights on two labelled exits. -/
noncomputable section
open Finset Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
namespace Context
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Memory (step : ι → Bool → ι) (M : ℕ) : Prop where
  pos : 0 < M
  reset : ∀ w : List Bool, w.length = M → ∃ y, ∀ x, w.foldl step x = y
  reach : ∀ x y, ∃ w : List Bool, w.length = M ∧ w.foldl step x = y

def letter (step : ι → Bool → ι) (p : ι → Bool → ℝ) (a : Bool) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if step i a = j then p i a else 0

def transition (step : ι → Bool → ι) (p : ι → Bool → ℝ) :=
  letter step p false + letter step p true

variable {step : ι → Bool → ι} {p : ι → Bool → ℝ} {M : ℕ}

omit [Fintype ι] in
theorem letter_apply (step : ι → Bool → ι) (p : ι → Bool → ℝ) (a : Bool) (i j : ι) :
    letter step p a i j = if step i a = j then p i a else 0 := rfl

omit [Fintype ι] in
theorem transition_nonneg (step : ι → Bool → ι) (hp : ∀ i a, 0 < p i a) (i j : ι) :
    0 ≤ transition step p i j := by
  rw [transition, Matrix.add_apply, letter_apply, letter_apply]
  exact add_nonneg (by split; exact (hp _ _).le; exact le_rfl)
    (by split; exact (hp _ _).le; exact le_rfl)

theorem transition_apply (step : ι → Bool → ι) (p : ι → Bool → ℝ) (x : ι → ℝ) (i : ι) :
    (transition step p *ᵥ x) i = p i false * x (step i false) + p i true * x (step i true) := by
  simp [transition, letter, mulVec, dotProduct, ite_mul, sum_add_distrib, add_mul]

theorem transition_rows (step : ι → Bool → ι) (p : ι → Bool → ℝ) (i : ι) :
    ∑ j, transition step p i j = p i false + p i true := by
  simp [transition, letter, sum_add_distrib]

theorem positive_power (h : Memory step M) (hp : ∀ i a, 0 < p i a) (i j : ι) :
    0 < (transition step p ^ M) i j := by
  let W := transition step p
  have hn (n : ℕ) (x y : ι) : 0 ≤ (W^n) x y := by
    induction n generalizing x with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (transition_nonneg step hp x z) (ih z)
  have hs (w : List Bool) (x : ι) : 0 < (W^w.length) x (w.foldl step x) := by
    induction w generalizing x with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons, pow_succ', Matrix.mul_apply]
      refine sum_pos' (fun z _ => mul_nonneg (transition_nonneg step hp x z) (hn _ _ _))
        ⟨step x a,mem_univ _,mul_pos ?_ (ih _)⟩
      change 0 < transition step p x (step x a)
      rw [transition, Matrix.add_apply, letter_apply, letter_apply]
      cases a <;> simp only [ite_true]
      · exact add_pos_of_pos_of_nonneg (hp _ _) (by split; exact (hp _ _).le; exact le_rfl)
      · exact add_pos_of_nonneg_of_pos (by split; exact (hp _ _).le; exact le_rfl) (hp _ _)
  obtain ⟨w,hw,he⟩ := h.reach i j
  simpa only [hw,he] using hs w i

def pathWeight (step : ι → Bool → ι) (p : ι → Bool → ℝ) : List Bool → ι → ℝ
  | [], _ => 1
  | a :: w, i => p i a * pathWeight step p w (step i a)

theorem letter_product (step : ι → Bool → ι) (p : ι → Bool → ℝ) (w : List Bool) (i j : ι) :
    (w.map (letter step p)).prod i j =
      if w.foldl step i = j then pathWeight step p w i else 0 := by
  induction w generalizing i with
  | nil => simp [Matrix.one_apply, pathWeight]; rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    have he (k : ι) : letter step p a i k = (if step i a = k then p i a else 0) := rfl
    simp [he, ite_mul]
    rw [ih, mul_ite, mul_zero, pathWeight]
    rfl

open Lean in
run_cmd do
  for nm in #[``letter_apply, ``transition_nonneg, ``transition_apply, ``transition_rows, ``positive_power,
      ``letter_product] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Context
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
