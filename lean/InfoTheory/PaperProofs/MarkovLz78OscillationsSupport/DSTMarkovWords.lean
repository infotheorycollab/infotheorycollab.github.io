import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite words of the positive Markov source used for independent
digital search tree stacks. -/

noncomputable section

open Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- One transition from the specified state. -/
def markovNextPMF {s : ℕ} (M : PosMarkov s) (i : Fin s) : PMF (Fin s) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (M.P i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (M.pos i j).le), M.row_sum]
    simp)

@[simp] theorem markovNextPMF_apply {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    markovNextPMF M i j = ENNReal.ofReal (M.P i j) := by
  simp [markovNextPMF]

/-- The next `n` letters after a specified initial state. -/
def markovSuffixPMF {s : ℕ} (M : PosMarkov s) :
    (n : ℕ) → Fin s → PMF (Fin n → Fin s)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, i => (markovNextPMF M i).bind fun j =>
      (markovSuffixPMF M n j).map (Fin.cons j)

/-- A Markov word with a fixed first letter and `n` subsequent letters. -/
def markovWordPMF {s : ℕ} (M : PosMarkov s) (n : ℕ) (i : Fin s) :
    PMF (Fin (n + 1) → Fin s) :=
  (markovSuffixPMF M n i).map (Fin.cons i)

/-- The suffix law factors exactly at its first transition. -/
theorem markovSuffixPMF_cons {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (w : Fin n → Fin s) :
    markovSuffixPMF M (n + 1) i (Fin.cons j w) =
      ENNReal.ofReal (M.P i j) * markovSuffixPMF M n j w := by
  rw [markovSuffixPMF, PMF.bind_apply, tsum_eq_single j]
  · rw [markovNextPMF_apply, PMF.map_apply, tsum_eq_single w]
    · simp
    · intro v hv
      have hNE : (Fin.cons j w : Fin (n + 1) → Fin s) ≠ Fin.cons j v := fun h =>
        hv (by simpa only [Fin.tail_cons] using congrArg (fun a : Fin (n + 1) → Fin s => Fin.tail a) h.symm)
      simp [hNE]
  · intro l hl
    rw [PMF.map_apply]
    have hz (v : Fin n → Fin s) : (Fin.cons j w : Fin (n + 1) → Fin s) ≠ Fin.cons l v := fun h =>
      hl (by simpa only [Fin.cons_zero] using congrFun h.symm 0)
    simp [hz]

/-- The Markov word always begins in the specified state. -/
theorem markovWordPMF_eq_zero_of_head_ne {s n : ℕ} (M : PosMarkov s)
    (i : Fin s) {w : Fin (n + 1) → Fin s} (hw : w 0 ≠ i) :
    markovWordPMF M n i w = 0 := by
  rw [markovWordPMF, PMF.map_apply]
  have hz (v : Fin n → Fin s) : w ≠ Fin.cons i v := fun h =>
    hw (by simpa only [Fin.cons_zero] using congrFun h 0)
  simp [hz]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
