import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BlockedXorSynthesis
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorTrace
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Extend the block-table circuit to matrices whose input size need not be a multiple of the block size. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem select_binary_mul (a b : ZMod 2) :
    (if a = 1 then b else 0) = a * b := by
  have h : a = 0 ∨ a = 1 := by
    fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h with rfl | rfl <;> simp

private theorem sum_padded_input {q d : ℕ} (h : q ≤ d) (f : Fin q → ZMod 2) :
    (∑ i : Fin d, if hi : i.val < q then f ⟨i.val,hi⟩ else 0) = ∑ i : Fin q, f i := by
  classical
  let g (i : Fin d) := if hi : i.val < q then f ⟨i.val,hi⟩ else 0
  have hfilt : (∑ i : Fin d, g i) = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < q), g i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < q <;> simp [g, hi]
  change (∑ i : Fin d, g i) = _
  rw [hfilt, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  let e : {i : Fin d // i.val < q} ≃ Fin q := {
    toFun i := ⟨i.val.val,i.property⟩
    invFun i := ⟨i.castLE h,i.isLt⟩
    left_inv _ := Subtype.ext (Fin.ext rfl)
    right_inv _ := rfl
  }
  calc
    _ = ∑ i : {i : Fin d // i.val < q}, f (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [g, dite_eq_left i.property]
      rfl
    _ = _ := e.sum_comp f

/-- A partial last input block can use free zeros and preserves the exact coefficient matrix. -/
theorem matrix_circuit_of_padded_blocks {p q b k : ℕ} (A : Matrix (Fin p) (Fin q) (ZMod 2))
    (h : q ≤ b * k) :
    ∃ c : LinearXorCircuit (Fin q) (Fin p) (b * (2 ^ k - 1) + p * b),
      ∀ x, c.evaluate x = A *ᵥ x := by
  classical
  let e : Fin b × Fin k ≃ Fin (b * k) := finProdFinEquiv
  let pad (v : Fin b × Fin k) (x : Fin q → ZMod 2) :=
    if hv : (e v).val < q then x ⟨(e v).val,hv⟩ else 0
  let coeff (j : Fin p) (r : Fin b) (i : Fin k) : Bool :=
    if hv : (e (r,i)).val < q then decide (A j ⟨(e (r,i)).val,hv⟩ = 1) else false
  have hPad (v : Fin b × Fin k) : pad v ∈ inputSignals (Fin q) := by
    by_cases hv : (e v).val < q
    · apply Set.mem_insert_of_mem
      exact ⟨⟨(e v).val,hv⟩, funext (fun x => by simp [pad, hv])⟩
    · have he : pad v = 0 := funext (fun x => by simp [pad, hv])
      rw [he]
      exact Set.mem_insert _ _
  have hCoeff (x : Fin q → ZMod 2) (j : Fin p) :
      blockedBinaryMap coeff (fun v => pad v x) j = (A *ᵥ x) j := by
    let g (i : Fin (b * k)) := if hi : i.val < q then A j ⟨i.val,hi⟩ * x ⟨i.val,hi⟩ else 0
    have hg (v : Fin b × Fin k) :
        (if coeff j v.1 v.2 then pad v x else 0) = g (e v) := by
      rcases v with ⟨r,i⟩
      by_cases hi : (e (r,i)).val < q
      · simpa only [coeff, pad, g, hi, dite_true, decide_eq_true_eq] using
          select_binary_mul (A j ⟨(e (r,i)).val,hi⟩) (x ⟨(e (r,i)).val,hi⟩)
      · simp [coeff, pad, g, hi]
    rw [blockedBinaryMap, ← Fintype.sum_prod_type
      (fun v : Fin b × Fin k => if coeff j v.1 v.2 then pad v x else 0)]
    calc
      _ = ∑ v : Fin b × Fin k, g (e v) := Finset.sum_congr rfl fun v _ => hg v
      _ = ∑ i : Fin (b * k), g i := e.sum_comp g
      _ = _ := sum_padded_input h (fun i => A j i * x i)
  obtain ⟨c, hc⟩ := blockedBinaryMap_circuit coeff
  obtain ⟨T, hT, ho⟩ := c.realize_as_signalSteps (inputSignals (Fin q)) (Set.mem_insert _ _) pad hPad
  apply xorSignalSteps_realize hT
  intro j
  have he : (fun x => c.evaluate (fun v => pad v x) j) = fun x => (A *ᵥ x) j := by
    funext x
    rw [hc, hCoeff]
  have hj := ho j
  rwa [he] at hj

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
