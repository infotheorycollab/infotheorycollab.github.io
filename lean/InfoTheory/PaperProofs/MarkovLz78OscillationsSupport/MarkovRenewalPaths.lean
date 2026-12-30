import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPath
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier

/-! Exact path expansion of the finite Markov renewal iterates. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Sum of successive transition costs along a finite walk, with the
initial state preceding the destinations in the list. -/
def markovWalkCost {s : ℕ} (M : PosMarkov s) : Fin s → List (Fin s) → ℝ
  | _, [] => 0
  | i, j :: w => M.cost i j + markovWalkCost M j w

/-- Markov cost is additive along walks joined at the endpoint. -/
theorem markovWalkCost_append {s : ℕ} (M : PosMarkov s) (i : Fin s) (w v : List (Fin s)) :
    markovWalkCost M i (w ++ v) =
      markovWalkCost M i w + markovWalkCost M (w.getLastD i) v := by
  induction w generalizing i with
  | nil => simp [markovWalkCost]
  | cons j w ih =>
    simp only [List.cons_append, markovWalkCost, ih, List.getLastD_cons, add_assoc]

/-- Markov path weights multiply along walks joined at the endpoint. -/
theorem transitionPathProduct_append {s : ℕ} (M : PosMarkov s) (i : Fin s) (w v : List (Fin s)) :
    transitionPathProduct M i (w ++ v) =
      transitionPathProduct M i w * transitionPathProduct M (w.getLastD i) v := by
  induction w generalizing i with
  | nil => simp [transitionPathProduct]
  | cons j w ih =>
    simp only [List.cons_append, transitionPathProduct, ih, List.getLastD_cons, mul_assoc]

/-- Each finite renewal iterate averages the shifted reward over the
actual finite-word law. -/
theorem renewalOp_iterate_eq_markovWordSum {s : ℕ} (M : PosMarkov s)
    (f : Fin s → ℝ → ℝ) (n : ℕ) (i : Fin s) (x : ℝ) :
    (renewalOp M)^[n] f i x =
      ∑ w : Fin n → Fin s, (markovSuffixPMF M n i w).toReal *
        f ((List.ofFn w).getLastD i) (x - markovWalkCost M i (List.ofFn w)) := by
  induction n generalizing i x with
  | zero =>
    have hUnique : ∀ w : Fin 0 → Fin s, w = Fin.elim0 := fun w => funext fun k => k.elim0
    simp [markovSuffixPMF, markovWalkCost, hUnique]
  | succ n ih =>
    rw [Function.iterate_succ_apply', renewalOp, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin s)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, markovSuffixPMF_cons, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (M.pos _ _).le, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.getLastD_cons, markovWalkCost]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, sub_sub]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
