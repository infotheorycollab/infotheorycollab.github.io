import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLikelihoodIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Complete one affine simplex vector in exact canonical registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinAffineCompletion

open scoped BigOperators

abbrev Register (m : ℕ) := Fin m ⊕ Unit

abbrev one {m : ℕ} : Register m := .inr ()

def last {m : ℕ} (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

def earlier {m : ℕ} (hm : 0 < m) (i : Fin (m - 1)) : Fin m := ⟨i.val, by have := i.isLt; omega⟩

private def decrease {m : ℕ} (hm : 0 < m) (i : Fin (m - 1)) : Instruction (Register m) :=
  ⟨.sub, .inl (last hm), .inl (earlier hm i), .inl (last hm)⟩

def code {m : ℕ} (hm : 0 < m) : List (Instruction (Register m)) :=
  ⟨.mul, one, one, .inl (last hm)⟩ :: (List.finRange (m - 1)).map (decrease hm)

private theorem subtract_sum {m : ℕ} (hm : 0 < m) (indices : List (Fin (m - 1))) (bank : Register m → ℚ) :
    (indices.map (decrease hm)).foldl (fun s i => i.execute s) bank =
      Function.update bank (.inl (last hm))
        (bank (.inl (last hm)) - (indices.map fun i => bank (.inl (earlier hm i))).sum) := by
  induction indices generalizing bank with
  | nil => simp
  | cons i rest ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    have distinct (j : Fin (m - 1)) : (Sum.inl (earlier hm j) : Register m) ≠ .inl (last hm) := by
      intro eq
      have vals := congrArg Fin.val (Sum.inl.inj eq)
      exact Nat.ne_of_lt j.isLt vals
    simp [decrease, Instruction.execute, AtanhOperation.eval, Function.update_idem, distinct, sub_sub]

theorem all_coordinates {m : ℕ} (hm : 0 < m) (s : RegisterState (Register m))
    (u : Fin (m - 1) → ℚ) (hOne : s.bank one = 1)
    (known : ∀ i, s.bank (.inl (earlier hm i)) = u i) (j : Fin m) :
    (sequenceResult (code hm) s).bank (.inl j) = rationalAffineComplete u j := by
  rw [sequenceResult_bank, code, List.foldl_cons, subtract_sum]
  have distinct (i : Fin (m - 1)) : (Sum.inl (earlier hm i) : Register m) ≠ .inl (last hm) := by
    intro eq
    have vals := congrArg Fin.val (Sum.inl.inj eq)
    exact Nat.ne_of_lt i.isLt vals
  simp only [Instruction.execute, AtanhOperation.eval, Function.update_idem, Function.update_self,
    Function.update_of_ne (distinct _), known, hOne, mul_one]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  by_cases leading : j.val < m - 1
  · let i : Fin (m - 1) := ⟨j.val, leading⟩
    have hj : j = earlier hm i := Fin.ext rfl
    have different : (Sum.inl j : Register m) ≠ .inl (last hm) := by rw [hj]; exact distinct i
    rw [Function.update_of_ne different, rationalAffineComplete, dite_eq_left leading]
    exact (congrArg (fun q => s.bank (.inl q)) hj).trans (known i)
  · have hj : j = last hm := by
      apply Fin.ext
      change j.val = m - 1
      have := j.isLt
      omega
    rw [hj]
    simp [rationalAffineComplete, last]

def inTime {m B : ℕ} (solver : KhachiyanBinarySolver) (hm : 0 < m) (s : RegisterState (Register m))
    (fit : BankFits B s) :
    (routine solver (code hm)).Runs (memory solver s) (memory solver (sequenceResult (code hm) s))
      ((code hm).length * stepBudget solver (listHeight (code hm).length B) + 1) :=
  fixedListInTime solver (code hm) s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinAffineCompletion
