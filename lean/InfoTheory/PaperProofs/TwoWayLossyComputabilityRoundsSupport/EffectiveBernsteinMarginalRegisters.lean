import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalEnclosures

/-! # Compute every marginal of the loaded Bernstein likelihood table -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinMarginalRegisters

open scoped BigOperators

abbrev Marginal (k l : ℕ) := Fin k ⊕ Fin l
abbrev Register (k l : ℕ) := (Fin k × Fin l) ⊕ Marginal k l
abbrev cell {k l : ℕ} (p : Fin k × Fin l) : Register k l := .inl p
abbrev marginal {k l : ℕ} (p : Marginal k l) : Register k l := .inr p

instance (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (Stack solver (Register k l)) :=
  RegisterEmbedding.stackDecidableEq solver

private def summands {k l : ℕ} : Marginal k l → List (Fin k × Fin l)
  | .inl i => (List.finRange l).map (Prod.mk i)
  | .inr j => (List.finRange k).map (fun i => (i, j))

private def addCell {k l : ℕ} (p : Marginal k l) (t : Fin k × Fin l) : Instruction (Register k l) :=
  ⟨.add, marginal p, cell t, marginal p⟩

private theorem sumCells {k l : ℕ} (p : Marginal k l) (ts : List (Fin k × Fin l)) (bank : Register k l → ℚ) :
    (ts.map (addCell p)).foldl (fun b op => op.execute b) bank =
      Function.update bank (marginal p) (bank (marginal p) + (ts.map (bank ∘ cell)).sum) := by
  induction ts generalizing bank with
  | nil => simp
  | cons t rest ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    simp [addCell, Instruction.execute, AtanhOperation.eval, Function.update_idem, Function.comp_def, add_assoc]

private def oneMarginal {k l : ℕ} (p : Marginal k l) : List (Instruction (Register k l)) :=
  ⟨.sub, marginal p, marginal p, marginal p⟩ :: (summands p).map (addCell p)

private def value {k l : ℕ} (bank : Register k l → ℚ) (p : Marginal k l) : ℚ :=
  ((summands p).map (bank ∘ cell)).sum

private theorem write_exact {k l : ℕ} (p : Marginal k l) (bank : Register k l → ℚ) :
    (oneMarginal p).foldl (fun b op => op.execute b) bank = Function.update bank (marginal p) (value bank p) := by
  rw [oneMarginal, List.foldl_cons, sumCells]
  simp [value, Instruction.execute, AtanhOperation.eval, Function.update_idem, Function.comp_def]

private def order (k l : ℕ) : List (Marginal k l) :=
  (List.finRange k).map Sum.inl ++ (List.finRange l).map Sum.inr

def code (k l : ℕ) : List (Instruction (Register k l)) := (order k l).flatMap oneMarginal

private theorem sweep {k l : ℕ} (ps : List (Marginal k l)) (bank : Register k l → ℚ) :
    let out := (ps.flatMap oneMarginal).foldl (fun b op => op.execute b) bank
    (∀ p, out (marginal p) = if p ∈ ps then value bank p else bank (marginal p)) ∧
      (∀ t, out (cell t) = bank (cell t)) := by
  induction ps generalizing bank with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, write_exact]
    let b := Function.update bank (marginal p) (value bank p)
    obtain ⟨done, retained⟩ := ih b
    refine ⟨?_, ?_⟩
    · intro q
      rw [done]
      have unchanged : value b q = value bank q := by simp [value, Function.comp_def, b]
      rw [unchanged]
      by_cases h : q ∈ rest
      · simp [h]
      · by_cases same : q = p
        · subst q
          simp [h, b]
        · simp [h, same, b]
    · intro t
      simpa only [b, Function.update_of_ne Sum.inl_ne_inr] using retained t

theorem exact_marginals {k l : ℕ} (s : RegisterState (Register k l)) (w : Fin k → Fin l → ℚ)
    (input : ∀ i j, s.bank (cell (i, j)) = w i j) :
    let out := (sequenceResult (code k l) s).bank
    (∀ i, out (marginal (.inl i)) = rationalRow w i) ∧ (∀ j, out (marginal (.inr j)) = rationalCol w j) ∧
      (∀ t, out (cell t) = s.bank (cell t)) := by
  simp only [sequenceResult_bank, code]
  have swept := sweep (order k l) s.bank
  refine ⟨?_, ?_, swept.2⟩
  · intro i
    have mem : (Sum.inl i : Marginal k l) ∈ order k l := by simp [order]
    rw [swept.1, ite_eq_left mem]
    simp [value, summands, List.map_map, Function.comp_def, input, rationalRow, ← List.ofFn_eq_map, List.sum_ofFn]
  · intro j
    have mem : (Sum.inr j : Marginal k l) ∈ order k l := by simp [order]
    rw [swept.1, ite_eq_left mem]
    simp [value, summands, List.map_map, Function.comp_def, input, rationalCol, ← List.ofFn_eq_map, List.sum_ofFn]

def inTime {k l B : ℕ} (solver : KhachiyanBinarySolver) (s : RegisterState (Register k l)) (fit : BankFits B s) :
    (routine solver (code k l)).Runs (memory solver s) (memory solver (sequenceResult (code k l) s))
      ((code k l).length * stepBudget solver (listHeight (code k l).length B) + 1) :=
  fixedListInTime solver (code k l) s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinMarginalRegisters
