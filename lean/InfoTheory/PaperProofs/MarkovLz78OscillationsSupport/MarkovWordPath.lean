import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMarkovWords
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier
import Mathlib.Data.List.OfFn

/-! Explicit path products for the finite Markov word laws. -/

noncomputable section

open Finset
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Appending one destination multiplies the path weight by the final
transition probability. -/
theorem transitionPathProduct_append_singleton {s : ℕ} (M : PosMarkov s) (i j : Fin s) (w : List (Fin s)) :
    transitionPathProduct M i (w ++ [j]) = transitionPathProduct M i w * M.P (w.getLastD i) j := by
  induction w generalizing i with
  | nil => simp [transitionPathProduct]
  | cons k w ih =>
    simp only [List.cons_append, transitionPathProduct, ih]
    cases w with
    | nil => simp [mul_assoc]
    | cons l w => simp only [List.getLastD_cons, mul_assoc]

/-- The PMF of a word is exactly its product of Markov transitions. -/
theorem markovSuffixPMF_real_eq_pathProduct {s n : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : Fin n → Fin s) :
    (markovSuffixPMF M n i w).toReal = transitionPathProduct M i (List.ofFn w) := by
  induction n generalizing i with
  | zero =>
    have hw : w = Fin.elim0 := by funext k; exact k.elim0
    simp [markovSuffixPMF, hw, transitionPathProduct]
  | succ n ih =>
    conv_lhs => rw [← Fin.cons_self_tail w, markovSuffixPMF_cons]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.pos i (w 0)).le, ih,
      List.ofFn_succ, transitionPathProduct]
    rfl

/-- The last step of a finite Markov path, viewed as a word followed by
one additional destination. -/
theorem markovSuffixPMF_snoc_real {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (w : Fin n → Fin s) :
    (markovSuffixPMF M (n + 1) i (Fin.snoc w j)).toReal =
      (markovSuffixPMF M n i w).toReal * M.P ((List.ofFn w).getLastD i) j := by
  rw [markovSuffixPMF_real_eq_pathProduct, markovSuffixPMF_real_eq_pathProduct, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  exact transitionPathProduct_append_singleton M i j _


/-- Retain the suffix only for words whose first transition enters the
selected child. The retained law factors into the selection mass and
the Markov suffix law in that child. -/
theorem markovSuffixPMF_select_child {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (v : Fin n → Fin s) :
    ((markovSuffixPMF M (n + 1) i).map
      (fun w => if w 0 = j then some (Fin.tail w) else none)) (some v) =
      ENNReal.ofReal (M.P i j) * markovSuffixPMF M n j v := by
  rw [PMF.map_apply, tsum_eq_single (Fin.cons j v)]
  · simp [markovSuffixPMF_cons]
  · intro w hw
    have hMiss : (some v : Option (Fin n → Fin s)) ≠
        (if w 0 = j then some (Fin.tail w) else none) := by
      intro h
      split_ifs at h with hj
      · have hTail : v = Fin.tail w := Option.some.inj h
        exact hw (by rw [← hj, hTail, Fin.cons_self_tail])
    simp [hMiss]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
