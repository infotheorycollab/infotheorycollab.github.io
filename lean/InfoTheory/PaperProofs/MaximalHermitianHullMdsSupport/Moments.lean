module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F]

theorem top_sum : ∑ x : F, x ^ (Fintype.card F - 1) = -1 := by
  classical
  have h : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [← sum_erase_add _ _ (mem_univ (0 : F)), zero_pow h.ne', add_zero]
  calc
    _ = ∑ _x ∈ univ.erase (0 : F), (1 : F) :=
      sum_congr rfl fun _ hx => FiniteField.pow_card_sub_one_eq_one _ (mem_erase.mp hx).1
    _ = -1 := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_one,
        Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]

/-- Only pair a polynomial with a monomial when their degrees add to at most N.
This avoids aliasing at the last moment when k equals the field size. -/
theorem moment {N j : ℕ} (hc : Fintype.card F = N + 1)
    (hj : j ≤ N) {P : F[X]} (hP : P.natDegree ≤ N - j) :
    ∑ x : F, P.eval x * x^j = -P.coeff (N - j) := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), sum_mul, mul_assoc, ← pow_add]
  rw [sum_comm, sum_eq_single_of_mem (N-j) (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [← mul_sum, Nat.sub_add_cancel hj]
    have hs := top_sum (F := F)
    rw [hc, Nat.add_sub_cancel] at hs
    rw [hs, mul_neg_one]
  · intro i hi hine
    have := mem_range.mp hi
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one F _ (by rw [hc]; omega), mul_zero]

omit [Fintype F] in
theorem drop_degree {P : F[X]} {n : ℕ} (hn : 0 < n)
    (hd : P.natDegree ≤ n) (hz : P.coeff n = 0) : P.natDegree ≤ n - 1 := by
  by_cases h : P = 0
  · simp [h]
  by_contra! h'
  have he : n = P.natDegree := by omega
  rw [he, coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr h hz

theorem moments_iff {N t : ℕ} (hc : Fintype.card F = N+1) (ht : t ≤ N)
    {P : F[X]} (hP : P.natDegree ≤ N) (w : F) :
    (∀ j ≤ t, (∑ x : F, P.eval x * x^j) + (if j = t then w else 0) = 0) ↔
    P.natDegree ≤ N-t ∧ P.coeff (N-t) = w := by
  constructor
  · intro h
    have descend : ∀ j ≤ t, P.natDegree ≤ N-j := by
      intro j
      induction j with
      | zero => exact fun _ => hP
      | succ j ih =>
        intro hj
        have hd := ih (by omega)
        have he := h j (by omega)
        simp only [moment hc (by omega : j ≤ N) hd, show j ≠ t by omega, ↓reduceIte, add_zero, neg_eq_zero] at he
        simpa only [Nat.sub_sub] using drop_degree (Nat.sub_pos_of_lt (show j < N by omega)) hd he
    have hd := descend t le_rfl
    have he := h t le_rfl
    simp only [moment hc ht hd, ↓reduceIte, neg_add_eq_zero] at he
    exact ⟨hd, he⟩
  · rintro ⟨hd, he⟩ j hj
    rw [moment hc (by omega : j ≤ N) (by omega : P.natDegree ≤ N-j)]
    split
    · subst j; rw [he, neg_add_cancel]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), neg_zero, add_zero]

end InfoTheory.PaperProofs.MaximalHermitianHullMds
