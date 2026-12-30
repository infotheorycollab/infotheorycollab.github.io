import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalGreedy
import Mathlib.Data.Real.Basic
import Lean.Util.CollectAxioms

/-! A uniform error budget for rational evaluation of real conditional scores. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Minimizing rational approximations of the children increases the real
potential by at most twice the score error per step. -/
theorem rationalGreedyExtend_approx {q : ℕ} (hq : 0 < q) (score : List (Fin q) → ℚ)
    (potential : List (Fin q) → ℝ) {m : ℕ} {error : ℝ}
    (hApprox : ∀ columns : List (Fin q), columns.length ≤ m →
      |(score columns : ℝ) - potential columns| ≤ error)
    (hAverage : ∀ columns : List (Fin q), columns.length < m →
      (∑ j : Fin q, potential (columns ++ [j])) / (q : ℝ) ≤ potential columns)
    (steps : ℕ) (columns : List (Fin q)) (hLength : columns.length + steps ≤ m) :
    (rationalGreedyExtend hq score steps columns).length = columns.length + steps ∧
      potential (rationalGreedyExtend hq score steps columns) ≤ potential columns + 2 * error * steps := by
  induction steps generalizing columns with
  | zero => simp [rationalGreedyExtend]
  | succ steps ih =>
      let col := rationalBestColumn hq (fun j => score (columns ++ [j]))
      let next := columns ++ [col]
      have hNext : next.length = columns.length + 1 := by simp [next]
      have hStepBound : next.length + steps ≤ m := by omega
      have hChosen := (abs_le.mp (hApprox next (by omega))).1
      have hChild (j : Fin q) : potential next - 2 * error ≤ potential (columns ++ [j]) := by
        have hLen : (columns ++ [j]).length ≤ m := by simp; omega
        have hOther := (abs_le.mp (hApprox (columns ++ [j]) hLen)).2
        have hRational : score next ≤ score (columns ++ [j]) :=
          rationalBestColumn_le hq (fun i => score (columns ++ [i])) j
        have hReal : (score next : ℝ) ≤ (score (columns ++ [j]) : ℝ) := by exact_mod_cast hRational
        linarith only [hChosen, hOther, hReal]
      have hSum : (∑ _j : Fin q, (potential next - 2 * error)) ≤
          ∑ j : Fin q, potential (columns ++ [j]) := sum_le_sum fun j _ => hChild j
      have hqPos : (0 : ℝ) < q := by exact_mod_cast hq
      have hStep : potential next - 2 * error ≤ potential columns := by
        refine ((le_div_iff₀ hqPos).mpr ?_).trans (hAverage columns (by omega))
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hSum
      obtain ⟨hLen, hScore⟩ := ih next hStepBound
      constructor
      · change (rationalGreedyExtend hq score steps next).length = columns.length + steps.succ
        rw [hLen, hNext]
        omega
      · change potential (rationalGreedyExtend hq score steps next) ≤
          potential columns + 2 * error * (steps.succ : ℝ)
        rw [Nat.cast_succ]
        linarith only [hScore, hStep]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``rationalGreedyExtend_approx
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for rationalGreedyExtend_approx: {axioms}"
