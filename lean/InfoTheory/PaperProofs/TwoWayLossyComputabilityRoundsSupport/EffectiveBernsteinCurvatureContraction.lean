import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStencilArithmetic
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding

/-! # Contract a loaded Bernstein Hessian stencil with the boundary direction -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureContraction

open BernsteinHessianFactors
open scoped BigOperators

abbrev Register (d b : ℕ) := (Fin b ⊕ (Fin b × Fin b × Fin d)) ⊕ Bool
abbrev vector {d b : ℕ} (i : Fin b) : Register d b := .inl (.inl i)
abbrev factor {d b : ℕ} (r s : Fin b) (i : Fin d) : Register d b := .inl (.inr (r, s, i))
abbrev sum {d b : ℕ} : Register d b := .inr false
abbrev term {d b : ℕ} : Register d b := .inr true

instance (solver : KhachiyanBinarySolver) (d b : ℕ) : DecidableEq (Stack solver (Register d b)) :=
  RegisterEmbedding.stackDecidableEq solver

private def partialProduct {d b : ℕ} (r s : Fin b) (indices : List (Fin d)) : List (Instruction (Register d b)) :=
  indices.map (fun i => ⟨.mul, term, factor r s i, term⟩)

private theorem partial_result {d b : ℕ} (r s : Fin b) (indices : List (Fin d)) (bank : Register d b → ℚ) :
    (partialProduct r s indices).foldl (fun store op => op.execute store) bank =
      Function.update bank term (bank term * (indices.map (fun i => bank (factor r s i))).prod) := by
  induction indices generalizing bank with
  | nil => simp [partialProduct]
  | cons i rest ih =>
    simp only [partialProduct, List.map_cons, List.foldl_cons]
    change (partialProduct r s rest).foldl _ _ = _
    rw [ih]
    simp [Instruction.execute, AtanhOperation.eval, Function.update_idem, mul_assoc]

private def pairCode {d b : ℕ} (pair : Fin b × Fin b) : List (Instruction (Register d b)) :=
  ⟨.mul, vector pair.1, vector pair.2, term⟩ ::
    (partialProduct pair.1 pair.2 (List.finRange d) ++ [⟨.add, sum, term, sum⟩])

private def pairTerm {d b : ℕ} (bank : Register d b → ℚ) (pair : Fin b × Fin b) : ℚ :=
  bank (vector pair.1) * bank (vector pair.2) * ∏ i : Fin d, bank (factor pair.1 pair.2 i)

private theorem pair_result {d b : ℕ} (pair : Fin b × Fin b) (bank : Register d b → ℚ) :
    (pairCode pair).foldl (fun store op => op.execute store) bank =
      Function.update (Function.update bank term (pairTerm bank pair)) sum (bank sum + pairTerm bank pair) := by
  rw [pairCode, List.foldl_cons, List.foldl_append, partial_result]
  have distinct : (sum : Register d b) ≠ term := fun h => Bool.false_ne_true (Sum.inr.inj h)
  simp only [pairTerm, List.foldl_cons, List.foldl_nil, Instruction.execute, AtanhOperation.eval,
    Function.update_idem, Function.update_self, Function.update_of_ne Sum.inl_ne_inr,
    Function.update_of_ne distinct]
  rw [← List.ofFn_eq_map, List.prod_ofFn]

private def pairOrder (b : ℕ) : List (Fin b × Fin b) :=
  (List.finRange b).flatMap fun r => (List.finRange b).map fun s => (r, s)

def code (d b : ℕ) : List (Instruction (Register d b)) :=
  ⟨.sub, sum, sum, sum⟩ :: (pairOrder b).flatMap pairCode

private theorem accumulate_result {d b : ℕ} (pairs : List (Fin b × Fin b)) (bank : Register d b → ℚ) :
    ((pairs.flatMap pairCode).foldl (fun store op => op.execute store) bank) sum =
      bank sum + (pairs.map (pairTerm bank)).sum := by
  induction pairs generalizing bank with
  | nil => simp
  | cons pair tail ih =>
    rw [List.flatMap_cons, List.foldl_append, pair_result, ih]
    have keep (p : Fin b × Fin b) :
        pairTerm (Function.update (Function.update bank term (pairTerm bank pair)) sum (bank sum + pairTerm bank pair)) p =
          pairTerm bank p := by
      simp [pairTerm]
    have sameList : tail.map (pairTerm (Function.update (Function.update bank term (pairTerm bank pair)) sum
        (bank sum + pairTerm bank pair))) = tail.map (pairTerm bank) := List.map_congr_left fun p _ => keep p
    simp only [Function.update_self, sameList, List.map_cons, List.sum_cons, add_assoc]

private theorem sum_flat {α : Type} (xs : List α) (f : α → List ℚ) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Once the small stencils have been stored, a fixed list of rational
instructions computes the exact curvature row coefficient. -/
theorem result_exact {d b n : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d) (x : Fin d → ℚ) (v : Fin b → ℚ)
    (column : BernsteinLPColumn d n) (state : RegisterState (Register d b))
    (directions : ∀ i, state.bank (vector i) = v i)
    (stencils : ∀ r s i, state.bank (factor r s i) = stencilWeight n (ι r) (ι s) i (column i).val (x i)) :
    (sequenceResult (code d b) state).bank sum = bernsteinCurvatureMap n hn ι x v (bernsteinUnitColumn column) := by
  rw [sequenceResult_bank, code, List.foldl_cons, accumulate_result, curvature_unit_stencil hn]
  let start := Function.update state.bank sum 0
  have initial : (⟨.sub, sum, sum, sum⟩ : Instruction (Register d b)).execute state.bank = start := by
    simp [Instruction.execute, AtanhOperation.eval, start]
  rw [initial]
  have eq (r s : Fin b) : pairTerm start (r, s) =
      v r * v s * ∏ i, stencilWeight n (ι r) (ι s) i (column i).val (x i) := by
    simp [pairTerm, start, directions, stencils]
  have atSum : start sum = 0 := Function.update_self _ _ _
  rw [atSum, zero_add]
  unfold pairOrder
  simp only [List.map_flatMap, sum_flat, ← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro r _
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, eq]

def inTime {d b B : ℕ} (solver : KhachiyanBinarySolver) (s : RegisterState (Register d b)) (fit : BankFits B s) :
    (routine solver (code d b)).Runs (memory solver s) (memory solver (sequenceResult (code d b) s))
      ((code d b).length * stepBudget solver (listHeight (code d b).length B) + 1) :=
  fixedListInTime solver (code d b) s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureContraction
