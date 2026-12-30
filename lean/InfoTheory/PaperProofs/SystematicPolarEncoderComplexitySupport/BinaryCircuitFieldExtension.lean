import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FieldLinearCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorCircuit
import Mathlib.Data.Matrix.Mul

/-! The same XOR netlist run over a field of characteristic two. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace LinearXorCircuit

private def gateValueOver {F I O : Type*} [Semiring F] {n : ℕ} (c : LinearXorCircuit I O n)
    (x : I → F) (k : ℕ) (hk : k < n) : F :=
  let sources := c.sources ⟨k, hk⟩
  let value : XorSignal I k → F
    | .zero => 0
    | .input i => x i
    | .gate j => gateValueOver c x j.val (j.isLt.trans hk)
  value sources.1 + value sources.2
termination_by k

private def evaluateOver {F I O : Type*} [Semiring F] {n : ℕ} (c : LinearXorCircuit I O n)
    (x : I → F) (j : O) : F :=
  match c.output j with
  | .zero => 0
  | .input i => x i
  | .gate k => c.gateValueOver x k.val k.isLt

private def extensionBasis {I : Type*} [DecidableEq I] (i j : I) : ZMod 2 :=
  if j = i then 1 else 0

private theorem gateValueOver_basis {F I O : Type*} [Semiring F] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : LinearXorCircuit I O n) (φ : ZMod 2 →+* F) (x : I → F) (k : ℕ) (hk : k < n) :
    c.gateValueOver x k hk = ∑ i, φ (c.gateValue (extensionBasis i) k hk) * x i := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [gateValueOver]
    let read (i : I) (s : XorSignal I k) : ZMod 2 :=
      match s with
      | .zero => 0
      | .input j => extensionBasis i j
      | .gate j => c.gateValue (extensionBasis i) j.val (j.isLt.trans hk)
    have hTop (i : I) : c.gateValue (extensionBasis i) k hk =
        read i (c.sources ⟨k, hk⟩).1 + read i (c.sources ⟨k, hk⟩).2 := by
      conv_lhs => rw [gateValue]
      all_goals rfl
    simp_rw [hTop, map_add, add_mul, Finset.sum_add_distrib]
    have hSource (s : XorSignal I k) :
        (match s with
          | .zero => 0
          | .input i => x i
          | .gate j => c.gateValueOver x j.val (j.isLt.trans hk)) =
        ∑ i, φ (read i s) * x i := by
      cases s with
      | zero => simp [read]
      | input j => simp [read, extensionBasis, apply_ite]
      | gate j => exact ih j.val j.isLt (j.isLt.trans hk)
    exact congrArg₂ (· + ·) (hSource _) (hSource _)

private theorem evaluateOver_basis {F I O : Type*} [Semiring F] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : LinearXorCircuit I O n) (φ : ZMod 2 →+* F) (x : I → F) (j : O) :
    c.evaluateOver x j = ∑ i, φ (c.evaluate (extensionBasis i) j) * x i := by
  classical
  unfold evaluateOver evaluate
  cases c.output j with
  | zero => simp
  | input j => simp [extensionBasis, apply_ite]
  | gate k => exact gateValueOver_basis c φ x k.val k.isLt

private theorem evaluateOver_hasCircuit {F I O : Type*} [Semiring F] {n : ℕ}
    (c : LinearXorCircuit I O n) : HasFieldLinearCircuit (c.evaluateOver (F := F)) n := by
  let S := multiplyAddInputs F I
  let available (k : ℕ) (hk : k ≤ n) : Set ((I → F) → F) :=
    S ∪ Set.range (fun j : Fin k => fun x => c.gateValueOver x j.val (j.isLt.trans_le hk))
  let signal (k : ℕ) (hk : k ≤ n) (s : XorSignal I k) (x : I → F) : F :=
    match s with
    | .zero => 0
    | .input i => x i
    | .gate j => c.gateValueOver x j.val (j.isLt.trans_le hk)
  have hSignal (k : ℕ) (hk : k ≤ n) (s : XorSignal I k) : signal k hk s ∈ available k hk := by
    cases s with
    | zero => exact Or.inl (Set.mem_insert _ _)
    | input i => exact Or.inl (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    | gate j => exact Or.inr ⟨j, rfl⟩
  have hSteps (k : ℕ) (hk : k ≤ n) : FieldLinearSteps S k (available k hk) := by
    induction k with
    | zero =>
      have hAvail : available 0 hk = S := by
        ext u
        refine ⟨?_, Or.inl⟩
        rintro (hu | ⟨j, _⟩)
        · exact hu
        · exact Fin.elim0 j
      rw [hAvail]
      exact .none
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      let v (x : I → F) := c.gateValueOver x k hkn
      have hSet : available (k + 1) hk = insert v (available k hk') := by
        ext u
        constructor
        · rintro (hu | ⟨j, rfl⟩)
          · exact Set.mem_insert_of_mem _ (Or.inl hu)
          · by_cases h : j.val < k
            · exact Set.mem_insert_of_mem _ (Or.inr ⟨⟨j.val, h⟩, rfl⟩)
            · have hj : j.val = k := by have := j.isLt; omega
              exact Or.inl (by simp [v, hj])
        · rintro (rfl | hu | ⟨j, rfl⟩)
          · exact Or.inr ⟨Fin.last k, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨j.castSucc, rfl⟩
      have hNew : v = fun x => signal k hk' (c.sources ⟨k, hkn⟩).1 x +
          signal k hk' (c.sources ⟨k, hkn⟩).2 x := by
        funext x
        dsimp only [v]
        rw [gateValueOver]
      rw [hSet, hNew]
      exact .add (ih hk') (scaledFieldWires_include (hSignal k hk' _))
        (scaledFieldWires_include (hSignal k hk' _))
  refine ⟨available n le_rfl, hSteps n le_rfl, fun j => scaledFieldWires_include ?_⟩
  have he : (fun x => c.evaluateOver x j) = signal n le_rfl (c.output j) := by
    funext x
    unfold evaluateOver
    cases c.output j <;> rfl
  rw [he]
  exact hSignal n le_rfl _

/-- If the XOR circuit computes a binary matrix, the same number of gates
    computes its coefficientwise extension over a field containing F₂. -/
theorem hasFieldLinearCircuit_matrixMap {F I O : Type*} [Semiring F] [Fintype I]
    {n : ℕ} (c : LinearXorCircuit I O n) (M : Matrix O I (ZMod 2))
    (hM : ∀ x, c.evaluate x = M *ᵥ x) (φ : ZMod 2 →+* F) :
    HasFieldLinearCircuit (fun x => M.map φ *ᵥ x) n := by
  classical
  have h : c.evaluateOver (F := F) = (fun x => M.map φ *ᵥ x) := by
    funext x j
    rw [evaluateOver_basis c φ x j]
    simp only [hM, Matrix.mulVec, dotProduct, extensionBasis, Matrix.map_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h]
  exact evaluateOver_hasCircuit c

end LinearXorCircuit

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
