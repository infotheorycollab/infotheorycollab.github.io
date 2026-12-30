import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPath
import Mathlib.Data.Fintype.Option

/-! Exact branch probabilities of a finite word with a fixed first letter. -/

noncomputable section

open Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

theorem markovWordPMF_cons {s n : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : Fin n → Fin s) :
    markovWordPMF M n i (Fin.cons i w) = markovSuffixPMF M n i w := by
  rw [markovWordPMF, PMF.map_apply, tsum_eq_single w]
  · simp
  · intro v hv
    have hNe : (Fin.cons i w : Fin (n + 1) → Fin s) ≠ Fin.cons i v := fun h =>
      hv (by simpa only [Fin.tail_cons] using congrArg (fun a => Fin.tail a) h.symm)
    simp [hNe]

/-- Selecting the branch takes off the first letter and retains the full
child word including its own initial state. -/
def branchStackWord {s n : ℕ} (j : Fin s) (w : Fin (n + 2) → Fin s) :
    Option (Fin (n + 1) → Fin s) :=
  if w 1 = j then some (Fin.tail w) else none

theorem branchStackWord_some {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (v : Fin (n + 1) → Fin s) :
    ((markovWordPMF M (n + 1) i).map (branchStackWord j)) (some v) =
      ENNReal.ofReal (M.P i j) * markovWordPMF M n j v := by
  rw [PMF.map_apply, tsum_eq_single (Fin.cons i v)]
  · have hTail : (Fin.cons i v : Fin (n + 2) → Fin s) 1 = v 0 := rfl
    rw [branchStackWord, hTail, Fin.tail_cons, markovWordPMF_cons]
    by_cases hv : v 0 = j
    · have hvEq : v = Fin.cons j (Fin.tail v) := by rw [← hv, Fin.cons_self_tail]
      rw [ite_eq_left hv, ite_eq_left rfl]
      conv_lhs => rw [hvEq, markovSuffixPMF_cons]
      conv_rhs => rw [hvEq, markovWordPMF_cons]
    · rw [ite_eq_right hv, ite_eq_right (by simp), markovWordPMF_eq_zero_of_head_ne M j hv, mul_zero]
  · intro w hw
    by_cases hHead : w 0 = i
    · have hMiss : some v ≠ branchStackWord j w := by
        intro h
        unfold branchStackWord at h
        split_ifs at h
        have hTail := Option.some.inj h
        exact hw (by rw [← hHead, hTail, Fin.cons_self_tail])
      rw [ite_eq_right hMiss]
    · simp [markovWordPMF_eq_zero_of_head_ne M i hHead]

theorem branchStackWord_none_real {s n : ℕ} (M : PosMarkov s) (i j : Fin s) :
    (((markovWordPMF M (n + 1) i).map (branchStackWord j)) none).toReal = 1 - M.P i j := by
  let p := (markovWordPMF M (n + 1) i).map (branchStackWord j)
  have hpSum : (∑ v, p v) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have h : (∑ v, (p v).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun v _ => p.apply_ne_top v), hpSum, ENNReal.toReal_one]
  rw [Fintype.sum_option] at h
  have hSome (v : Fin (n + 1) → Fin s) : (p (some v)).toReal =
      M.P i j * (markovWordPMF M n j v).toReal := by
    dsimp only [p]
    rw [branchStackWord_some, ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.pos i j).le]
  have hSum : (∑ v, markovWordPMF M n j v) = 1 := by
    simpa only [tsum_fintype] using (markovWordPMF M n j).tsum_coe
  have hMass : (∑ v, (markovWordPMF M n j v).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun v _ => PMF.apply_ne_top _ v), hSum, ENNReal.toReal_one]
  simp_rw [hSome, ← Finset.mul_sum, hMass, mul_one] at h
  linarith

theorem pmf_map_apply_real_eq_fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (proj : α → β) (b : β) :
    (p.map proj b).toReal = ∑ a ∈ Finset.univ.filter (fun a => proj a = b), (p a).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [eq_comm (a := b)]
  rw [← Finset.sum_filter]
  exact ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
