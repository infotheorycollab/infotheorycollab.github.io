import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.UpperAffineCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-! Every upper-affine map is a composition of elementary binary coordinate moves. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The elementary maps needed to realize upper-affine coordinate permutations. -/
inductive UpperAffineMove (m : ℕ)
  | identity
  | translate (i : Fin m)
  | transvect (i j : Fin m) (hij : i < j)

namespace UpperAffineMove

def apply {m : ℕ} : UpperAffineMove m → (Fin m → ZMod 2) → (Fin m → ZMod 2)
  | .identity, x => x
  | .translate i, x => Function.update x i (x i + 1)
  | .transvect i j _, x => Function.update x i (x i + x j)

end UpperAffineMove

private def affineCorrection {m : ℕ} (A : UpperAffineParameters m) (i j : Fin m)
    (x : Fin m → ZMod 2) : ZMod 2 :=
  if h : i < j then A.1 ⟨(i,j), h⟩ * x j else 0

private theorem affineCorrection_update {m : ℕ} (A : UpperAffineParameters m) (i j : Fin m)
    (x : Fin m → ZMod 2) (a : ZMod 2) :
    affineCorrection A i j (Function.update x i a) = affineCorrection A i j x := by
  by_cases h : i < j
  · simp [affineCorrection, h, Function.update_of_ne h.ne.symm]
  · simp [affineCorrection, h]

private theorem zmod_two_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private def rowCoefficientMove {m : ℕ} (A : UpperAffineParameters m) (i j : Fin m) :
    UpperAffineMove m :=
  if h : i < j then if A.1 ⟨(i,j), h⟩ = 1 then .transvect i j h else .identity else .identity

private theorem update_current_eq {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) :
    Function.update x i (x i) = x := by
  funext k
  by_cases hk : k = i <;> simp [hk, Function.update_of_ne]

private theorem rowCoefficientMove_eq_update {m : ℕ} (A : UpperAffineParameters m) (i j : Fin m)
    (x : Fin m → ZMod 2) :
    (rowCoefficientMove A i j).apply x = Function.update x i (x i + affineCorrection A i j x) := by
  by_cases h : i < j
  · obtain h0 | h1 := zmod_two_zero_or_one (A.1 ⟨(i,j), h⟩)
    · simp [rowCoefficientMove, h, h0, affineCorrection, UpperAffineMove.apply]
    · simp [rowCoefficientMove, h, h1, affineCorrection, UpperAffineMove.apply]
  · simp [rowCoefficientMove, h, affineCorrection, UpperAffineMove.apply]

private def rowTranslation {m : ℕ} (A : UpperAffineParameters m) (i : Fin m) : UpperAffineMove m :=
  if A.2 i = 1 then .translate i else .identity

private theorem rowTranslation_eq_update {m : ℕ} (A : UpperAffineParameters m) (i : Fin m)
    (x : Fin m → ZMod 2) :
    (rowTranslation A i).apply x = Function.update x i (x i + A.2 i) := by
  obtain h0 | h1 := zmod_two_zero_or_one (A.2 i)
  · simp [rowTranslation, h0, UpperAffineMove.apply]
  · simp [rowTranslation, h1, UpperAffineMove.apply]

private theorem fold_rowCoefficients {m : ℕ} (A : UpperAffineParameters m) (i : Fin m)
    (l : List (Fin m)) (x : Fin m → ZMod 2) :
    (l.map (rowCoefficientMove A i)).foldl (fun z b => b.apply z) x =
      Function.update x i (x i + (l.map fun j => affineCorrection A i j x).sum) := by
  induction l generalizing x with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [ih, rowCoefficientMove_eq_update]
    simp only [affineCorrection_update, Function.update_self, Function.update_idem, add_assoc]

private def rowMoves {m : ℕ} (A : UpperAffineParameters m) (i : Fin m) : List (UpperAffineMove m) :=
  rowTranslation A i :: List.ofFn (rowCoefficientMove A i)

private theorem fold_rowMoves {m : ℕ} (A : UpperAffineParameters m) (i : Fin m) (x : Fin m → ZMod 2) :
    (rowMoves A i).foldl (fun z b => b.apply z) x = Function.update x i (upperAffineEvaluation A x i) := by
  rw [rowMoves, List.foldl_cons, rowTranslation_eq_update]
  rw [show List.ofFn (rowCoefficientMove A i) =
      (List.ofFn (id : Fin m → Fin m)).map (rowCoefficientMove A i) by rw [List.map_ofFn]; rfl]
  rw [fold_rowCoefficients]
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, id_eq, affineCorrection_update,
    Function.update_self, Function.update_idem, upperAffineEvaluation]
  rfl

private def partialUpperAffine {m : ℕ} (A : UpperAffineParameters m) (k : ℕ)
    (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun i => if i.val < k then upperAffineEvaluation A x i else x i

private theorem update_partialUpperAffine {m : ℕ} (A : UpperAffineParameters m) {k : ℕ} (hk : k < m)
    (x : Fin m → ZMod 2) :
    Function.update (partialUpperAffine A k x) ⟨k,hk⟩
        (upperAffineEvaluation A (partialUpperAffine A k x) ⟨k,hk⟩) =
      partialUpperAffine A (k + 1) x := by
  let i : Fin m := ⟨k, hk⟩
  have hcorr (j : Fin m) : affineCorrection A i j (partialUpperAffine A k x) =
      affineCorrection A i j x := by
    by_cases h : i < j
    · have hj : ¬j.val < k := by
        have hi : k < j.val := h
        omega
      simp [affineCorrection, h, partialUpperAffine, hj]
    · simp [affineCorrection, h]
  have hEval : upperAffineEvaluation A (partialUpperAffine A k x) i = upperAffineEvaluation A x i := by
    change (partialUpperAffine A k x) i + A.2 i + (∑ j, affineCorrection A i j (partialUpperAffine A k x)) =
      x i + A.2 i + (∑ j, affineCorrection A i j x)
    simp only [hcorr, partialUpperAffine, i, Nat.lt_irrefl, ite_false]
  funext j
  by_cases hji : j = i
  · subst j
    simp [Function.update_self, hEval, partialUpperAffine, i]
  · have hlt : j.val < k ↔ j.val < k + 1 := by
      have hneq : j.val ≠ k := fun h => hji (Fin.ext h)
      omega
    change Function.update (partialUpperAffine A k x) i
      (upperAffineEvaluation A (partialUpperAffine A k x) i) j = partialUpperAffine A (k + 1) x j
    rw [Function.update_of_ne hji]
    simp only [partialUpperAffine, hlt]

/-- The same list of elementary moves realizes the affine map on every input. -/
theorem upperAffineEvaluation_decomposition {m : ℕ} (A : UpperAffineParameters m) :
    ∃ l : List (UpperAffineMove m), ∀ x, l.foldl (fun y e => e.apply y) x = upperAffineEvaluation A x := by
  have h (k : ℕ) (hk : k ≤ m) :
      ∃ l : List (UpperAffineMove m), ∀ x, l.foldl (fun y e => e.apply y) x = partialUpperAffine A k x := by
    induction k with
    | zero => exact ⟨[], fun x => funext fun i => by simp [partialUpperAffine]⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨l ++ rowMoves A ⟨k, hk⟩, fun x => ?_⟩
      rw [List.foldl_append, hl, fold_rowMoves, update_partialUpperAffine]
  obtain ⟨l, hl⟩ := h m le_rfl
  exact ⟨l, fun x => (hl x).trans (funext fun i => by simp [partialUpperAffine, i.isLt])⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
