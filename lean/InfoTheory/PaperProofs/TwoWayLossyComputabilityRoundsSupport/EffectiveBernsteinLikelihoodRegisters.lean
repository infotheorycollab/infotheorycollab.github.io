import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinAffineCompletion
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding

/-! # Exact weighted source table for a Bernstein grid row -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLikelihoodRegisters

abbrev Register (k l : ℕ) := (Fin k ⊕ Fin l) ⊕ ((Fin k × Fin l) ⊕ (Fin k × Fin l))
abbrev left {k l : ℕ} (i : Fin k) : Register k l := .inl (.inl i)
abbrev right {k l : ℕ} (j : Fin l) : Register k l := .inl (.inr j)
abbrev source {k l : ℕ} (ij : Fin k × Fin l) : Register k l := .inr (.inl ij)
abbrev result {k l : ℕ} (ij : Fin k × Fin l) : Register k l := .inr (.inr ij)

instance (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (Stack solver (Register k l)) :=
  RegisterEmbedding.stackDecidableEq solver

private def cellCode {k l : ℕ} (p : Fin k × Fin l) : List (Instruction (Register k l)) :=
  [⟨.mul, source p, left p.1, result p⟩, ⟨.mul, result p, right p.2, result p⟩]

private def likelihood {k l : ℕ} (bank : Register k l → ℚ) (p : Fin k × Fin l) : ℚ :=
  bank (source p) * bank (left p.1) * bank (right p.2)

private theorem cell_result {k l : ℕ} (bank : Register k l → ℚ) (p : Fin k × Fin l) :
    (cellCode p).foldl (fun b op => op.execute b) bank = Function.update bank (result p) (likelihood bank p) := by
  simp [cellCode, Instruction.execute, AtanhOperation.eval, Function.update_idem, likelihood]

private def cellOrder (k l : ℕ) : List (Fin k × Fin l) :=
  (List.finRange k).flatMap fun i => (List.finRange l).map (Prod.mk i)

def code (k l : ℕ) : List (Instruction (Register k l)) := (cellOrder k l).flatMap cellCode

private theorem sweep {k l : ℕ} (cells : List (Fin k × Fin l)) (bank : Register k l → ℚ) :
    let out := (cells.flatMap cellCode).foldl (fun b op => op.execute b) bank
    (∀ p, out (result p) = if p ∈ cells then likelihood bank p else bank (result p)) ∧
      (∀ r, (∀ p, r ≠ result p) → out r = bank r) := by
  induction cells generalizing bank with
  | nil => simp
  | cons p cells ih =>
    simp only [List.flatMap_cons, List.foldl_append, cell_result]
    let b := Function.update bank (result p) (likelihood bank p)
    obtain ⟨hResult, hKeep⟩ := ih b
    refine ⟨?_, ?_⟩
    · intro q
      rw [hResult]
      have useSame : likelihood b q = likelihood bank q := by simp [likelihood, b]
      rw [useSame]
      by_cases visit : q ∈ cells
      · simp [visit]
      · by_cases same : q = p
        · subst q
          simp [visit, b]
        · simp [visit, same, b]
    · intro r h
      simpa only [b, Function.update_of_ne (h p)] using hKeep r h

/-- All likelihood weights are computed from the loaded source and the two
complete simplex vectors, preserving these inputs for subsequent rows. -/
theorem exact_likelihood {k l : ℕ} (s : RegisterState (Register k l)) (p : Fin k × Fin l → ℚ)
    (z : Fin ((k - 1) + (l - 1)) → ℚ)
    (sourceWord : ∀ ij, s.bank (source ij) = p ij)
    (leftWord : ∀ i, s.bank (left i) = rationalAffineComplete (fun a => z (Fin.castAdd (l - 1) a)) i)
    (rightWord : ∀ j, s.bank (right j) = rationalAffineComplete (fun b => z (Fin.natAdd (k - 1) b)) j)
    (i : Fin k) (j : Fin l) :
    (sequenceResult (code k l) s).bank (result (i, j)) = rationalAffineLikelihood p z i j := by
  have mem : (i, j) ∈ cellOrder k l := by
    apply List.mem_flatMap.mpr
    exact ⟨i, by simp, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩
  rw [sequenceResult_bank, code, (sweep (cellOrder k l) s.bank).1, ite_eq_left mem]
  simp [likelihood, rationalAffineLikelihood, sourceWord, leftWord, rightWord]

theorem preserve_input {k l : ℕ} (s : RegisterState (Register k l)) (r : Register k l)
    (h : ∀ ij, r ≠ result ij) : (sequenceResult (code k l) s).bank r = s.bank r := by
  rw [sequenceResult_bank, code]
  exact (sweep (cellOrder k l) s.bank).2 r h

def inTime {k l B : ℕ} (solver : KhachiyanBinarySolver) (s : RegisterState (Register k l)) (fit : BankFits B s) :
    (routine solver (code k l)).Runs (memory solver s) (memory solver (sequenceResult (code k l) s))
      ((code k l).length * stepBudget solver (listHeight (code k l).length B) + 1) :=
  fixedListInTime solver (code k l) s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLikelihoodRegisters
