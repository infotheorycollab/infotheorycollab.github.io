import Mathlib.Data.List.MinMax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-! Deterministic column selection from exact rational conditional scores. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The scan compares stored rational scores, so each candidate's score is
computed when the list is formed. Ties use the order of `List.finRange`. -/
def rationalBestColumn {q : ℕ} (hq : 0 < q) (score : Fin q → ℚ) : Fin q :=
  let candidates := (List.finRange q).map fun j => (j, score j)
  ((candidates.argmin Prod.snd).map Prod.fst).getD ⟨0, hq⟩

theorem rationalBestColumn_le {q : ℕ} (hq : 0 < q) (score : Fin q → ℚ) (j : Fin q) :
    score (rationalBestColumn hq score) ≤ score j := by
  let candidates := (List.finRange q).map fun j => (j, score j)
  have hj : (j, score j) ∈ candidates :=
    List.mem_map.mpr ⟨j, by simp, rfl⟩
  cases h : candidates.argmin Prod.snd with
  | none =>
      have hEmpty := List.argmin_eq_none.mp h
      simp [hEmpty] at hj
  | some best =>
      have hBest : best ∈ candidates.argmin Prod.snd := by simp [h]
      have hMem := List.argmin_mem hBest
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hMem
      have hle := le_of_not_gt (List.not_lt_of_mem_argmin hj hBest)
      change best.2 ≤ score j at hle
      have hVal : rationalBestColumn hq score = best.1 := by
        unfold rationalBestColumn
        change ((candidates.argmin Prod.snd).map Prod.fst).getD ⟨0, hq⟩ = best.1
        simp [h]
      rw [hVal]
      calc
        score best.1 = best.2 := by rw [← hi]
        _ ≤ score j := hle

/-- Extend a prefix by repeatedly choosing the least rational conditional score. -/
def rationalGreedyExtend {q : ℕ} (hq : 0 < q) (score : List (Fin q) → ℚ) :
    ℕ → List (Fin q) → List (Fin q)
  | 0, columns => columns
  | steps + 1, columns =>
      let col := rationalBestColumn hq (fun j => score (columns ++ [j]))
      rationalGreedyExtend hq score steps (columns ++ [col])

/-- If the average child score is at most the parent score, the exact
column scan produces a prefix of the required length with no score increase. -/
theorem rationalGreedyExtend_spec {q : ℕ} (hq : 0 < q) (score : List (Fin q) → ℚ)
    {m : ℕ} (hAverage : ∀ columns : List (Fin q), columns.length < m →
      (∑ j : Fin q, score (columns ++ [j])) / (q : ℚ) ≤ score columns)
    (steps : ℕ) (columns : List (Fin q)) (hLength : columns.length + steps ≤ m) :
    (rationalGreedyExtend hq score steps columns).length = columns.length + steps ∧
      score (rationalGreedyExtend hq score steps columns) ≤ score columns := by
  induction steps generalizing columns with
  | zero => simp [rationalGreedyExtend]
  | succ steps ih =>
      let col := rationalBestColumn hq (fun j => score (columns ++ [j]))
      let next := columns ++ [col]
      have hNext : next.length = columns.length + 1 := by simp [next]
      have hStepBound : next.length + steps ≤ m := by omega
      have hSum : (∑ _j : Fin q, score next) ≤ ∑ j : Fin q, score (columns ++ [j]) :=
        sum_le_sum fun j _ => rationalBestColumn_le hq (fun i => score (columns ++ [i])) j
      have hqPos : (0 : ℚ) < q := by exact_mod_cast hq
      have hStep : score next ≤ score columns := by
        refine ((le_div_iff₀ hqPos).mpr ?_).trans (hAverage columns (by omega))
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hSum
      obtain ⟨hLen, hScore⟩ := ih next hStepBound
      constructor
      · change (rationalGreedyExtend hq score steps next).length = columns.length + steps.succ
        rw [hLen, hNext]
        omega
      · exact hScore.trans hStep

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``rationalBestColumn, ``rationalBestColumn_le, ``rationalGreedyExtend,
      ``rationalGreedyExtend_spec] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
