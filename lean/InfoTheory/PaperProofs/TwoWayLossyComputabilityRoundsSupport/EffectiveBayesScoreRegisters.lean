import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding
import Mathlib.Data.List.OfFn

/-! # Exact Bayes reconstruction scores on a fixed alphabet -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesScoreRegisters

open scoped BigOperators

abbrev Register (groups actions terms : ℕ) :=
  ((Fin groups × Fin terms) ⊕ (Fin terms × Fin actions)) ⊕ Bool

abbrev mass {g a m : ℕ} (p : Fin g × Fin m) : Register g a m := .inl (.inl p)
abbrev distortion {g a m : ℕ} (p : Fin m × Fin a) : Register g a m := .inl (.inr p)
abbrev score {g a m : ℕ} : Register g a m := .inr false
abbrev work {g a m : ℕ} : Register g a m := .inr true

instance (solver : KhachiyanBinarySolver) (g a m : ℕ) : DecidableEq (Stack solver (Register g a m)) :=
  RegisterEmbedding.stackDecidableEq solver

private def addTerm {g a m : ℕ} (p : Fin g × Fin a) (i : Fin m) : List (Instruction (Register g a m)) :=
  [⟨.mul, mass (p.1, i), distortion (i, p.2), work⟩, ⟨.add, score, work, score⟩]

private def termValue {g a m : ℕ} (bank : Register g a m → ℚ) (p : Fin g × Fin a) (i : Fin m) : ℚ :=
  bank (mass (p.1, i)) * bank (distortion (i, p.2))

private theorem addTerm_result {g a m : ℕ} (bank : Register g a m → ℚ) (p : Fin g × Fin a) (i : Fin m) :
    (addTerm p i).foldl (fun b op => op.execute b) bank =
      Function.update (Function.update bank work (termValue bank p i)) score (bank score + termValue bank p i) := by
  simp [addTerm, Instruction.execute, AtanhOperation.eval, termValue]

private theorem sumTerms {g a m : ℕ} (p : Fin g × Fin a) (terms : List (Fin m)) (bank : Register g a m → ℚ) :
    let out := (terms.flatMap (addTerm p)).foldl (fun b i => i.execute b) bank
    out score = bank score + (terms.map (termValue bank p)).sum ∧
      (∀ r : (Fin g × Fin m) ⊕ (Fin m × Fin a), out (.inl r) = bank (.inl r)) := by
  induction terms generalizing bank with
  | nil => simp
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, addTerm_result]
    let b := Function.update (Function.update bank work (termValue bank p i)) score (bank score + termValue bank p i)
    have fixed (j : Fin m) : termValue b p j = termValue bank p j := by simp [termValue, b]
    obtain ⟨sum, keep⟩ := ih b
    refine ⟨?_, ?_⟩
    · have sameList : rest.map (termValue b p) = rest.map (termValue bank p) := List.map_congr_left fun j _ => fixed j
      have seed : b score = bank score + termValue bank p i := Function.update_self _ _ _
      rw [sameList, seed] at sum
      simpa only [List.map_cons, List.sum_cons, add_assoc] using sum
    · intro r
      simpa only [b, Function.update_of_ne Sum.inl_ne_inr] using keep r

def code {g a m : ℕ} (p : Fin g × Fin a) : List (Instruction (Register g a m)) :=
  ⟨.sub, score, score, score⟩ :: (List.finRange m).flatMap (addTerm p)

theorem result_exact {g a m : ℕ} (p : Fin g × Fin a) (s : RegisterState (Register g a m)) :
    let out := (sequenceResult (code p) s).bank
    out score = ∑ i : Fin m, termValue s.bank p i ∧
      (∀ r : (Fin g × Fin m) ⊕ (Fin m × Fin a), out (.inl r) = s.bank (.inl r)) := by
  let ready := Function.update s.bank score 0
  have seeded : (⟨.sub, score, score, score⟩ : Instruction (Register g a m)).execute s.bank = ready := by
    simp [Instruction.execute, AtanhOperation.eval, ready]
  rw [sequenceResult_bank, code, List.foldl_cons, seeded]
  have same (i : Fin m) : termValue ready p i = termValue s.bank p i := by simp [termValue, ready]
  obtain ⟨sum, keep⟩ := sumTerms p (List.finRange m) ready
  refine ⟨?_, ?_⟩
  · have sameList : (List.finRange m).map (termValue ready p) = (List.finRange m).map (termValue s.bank p) :=
      List.map_congr_left fun i _ => same i
    have atScore : ready score = 0 := Function.update_self _ _ _
    rw [sameList, atScore, zero_add, ← List.ofFn_eq_map, List.sum_ofFn] at sum
    exact sum
  · intro r
    simpa only [ready, Function.update_of_ne Sum.inl_ne_inr] using keep r

def inTime {g a m B : ℕ} (solver : KhachiyanBinarySolver) (p : Fin g × Fin a)
    (s : RegisterState (Register g a m)) (fit : BankFits B s) :
    let instructions := code (m := m) p
    (routine solver instructions).Runs (memory solver s) (memory solver (sequenceResult instructions s))
      (instructions.length * stepBudget solver (listHeight instructions.length B) + 1) :=
  fixedListInTime solver (code p) s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesScoreRegisters
