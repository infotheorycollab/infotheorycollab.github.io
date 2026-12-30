import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellDecoder

/-! Theorem 1, Step 1. Count both zero and multiple threshold crossings
as decoding failures, even when the transmitted message is index zero. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Y : Type*} [Fintype Y] {n M : ℕ} {A : Type*}

/-- Strict threshold decoding with an explicit failure symbol. -/
def multiFailureDecoder (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : A → Equiv.Perm (Fin n)) (y : Fin n → Y) : Option A := by
  classical
  exact if h : ∃! j, exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ X j)).pmf y
    then some h.exists.choose else none

theorem multiFailureDecoder_none (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : A → Equiv.Perm (Fin n)) (y : Fin n → Y) :
    multiFailureDecoder Q R γ X y = none ↔
      ¬ ∃! j, exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ X j)).pmf y := by
  unfold multiFailureDecoder
  split <;> simp_all

def multiFailureError [DecidableEq A] (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : A → Equiv.Perm (Fin n)) (j : A) : ℝ :=
  ∑ y, if multiFailureDecoder Q R γ X y ≠ some j then (trueWordLaw (R ∘ X j)).pmf y else 0

/-- Recompute the failure decoder on any retained subbook. Every
surviving rival was an original rival, even in a book with collisions. -/
theorem multiFailure_restricted [DecidableEq A] (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (γ : ℝ) (X : Fin (M+1) → Equiv.Perm (Fin n)) (e : A ↪ Fin (M+1)) (j : A) :
    multiFailureError Q R γ (X ∘ e) j ≤
      multiTrueMiss Q R γ + multiBookFalsePass Q R γ X (e j) := by
  rw [← multiTrueMiss_perm Q R γ (X (e j))]
  unfold multiFailureError multiTrueMiss multiBookFalsePass
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [Function.comp_apply]
  let p := fun i => exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ X i)).pmf y
  have hn := (trueWordLaw (R ∘ X (e j))).nonneg y
  by_cases h : ∃ k, p ((e j).succAbove k)
  · rw [ite_eq_left h, mul_one]
    split_ifs <;> linarith
  rw [ite_eq_right h, mul_zero, add_zero]
  by_cases hm : p (e j)
  · have hu : ∃! i, p (e i) := by
      refine ⟨j, hm, fun i hi => ?_⟩
      apply e.injective
      by_contra hij
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij
      exact h ⟨k, hk.symm ▸ hi⟩
    have hd : multiFailureDecoder Q R γ (X ∘ e) y = some j := by
      unfold multiFailureDecoder
      split
      · next hh => exact congrArg some (hh.unique hh.exists.choose_spec hm)
      · next hh => exact False.elim (hh hu)
    rw [ite_eq_right (not_ne_iff.mpr hd), ite_eq_right (not_le.mpr hm)]
  · rw [ite_eq_left (le_of_not_gt hm)]
    split <;> first | exact le_rfl | exact hn

theorem multiFailureError_le (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : Fin (M+1) → Equiv.Perm (Fin n)) (j : Fin (M+1)) :
    multiFailureError Q R γ X j ≤ multiTrueMiss Q R γ + multiBookFalsePass Q R γ X j :=
  multiFailure_restricted Q R γ X (Function.Embedding.refl _) j

/-- The two inputs are the per-word miss and the ensemble false-pass
budgets in multiShell_reliability. -/
theorem multiFailure_expected (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (j : Fin (M+1)) {ε δ : ℝ} (hm : multiTrueMiss Q R γ ≤ ε)
    (hf : (∑ X, multiBookFalsePass Q R γ X j) /
      Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) ≤ δ) :
    (∑ X, multiFailureError Q R γ X j) /
      Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) ≤ ε + δ := by
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun X _ => multiFailureError_le Q R γ X j))
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul]
  refine add_le_add (le_trans ?_ hm) hf
  have h : (Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm, mul_div_cancel_right₀ _ h]

end

open Lean in
run_cmd do
  for decl in [``multiFailureDecoder_none, ``multiFailure_restricted,
      ``multiFailureError_le, ``multiFailure_expected] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
