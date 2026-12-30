import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorReverseInputs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-! Every finite binary matrix has a circuit by evaluating each row directly. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A direct row evaluation uses at most one gate for each matrix position. -/
theorem binaryMatrix_xorCircuit {I O : Type*} [Fintype I] [Fintype O]
    (P : Matrix O I (ZMod 2)) :
    ∃ c : LinearXorCircuit I O (Fintype.card O * Fintype.card I), ∀ x, c.evaluate x = P *ᵥ x := by
  classical
  let S := inputSignals I
  let e := Fintype.equivFin I
  let atom (j : O) (i : I) (x : I → ZMod 2) := P j i * x i
  have hAtom (j : O) (i : I) : atom j i ∈ S := by
    have h : P j i = 0 ∨ P j i = 1 := by
      generalize hz : P j i = a
      fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases h with h | h
    · have hz : atom j i = 0 := funext (fun x => by simp [atom, h])
      rw [hz]
      exact Set.mem_insert _ _
    · apply Set.mem_insert_of_mem
      exact ⟨i, funext (fun x => by simp [atom, h])⟩
  let row (j : O) := List.ofFn fun i => atom j (e.symm i)
  have hRow (j : O) (x : I → ZMod 2) : (row j).sum x = (P *ᵥ x) j := by
    rw [xorSignal_sum_apply]
    simp only [row, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
    exact e.symm.sum_comp (fun i => atom j i x)
  have hRun (J : Finset O) :
      ∃ T, XorSignalSteps S (J.card * Fintype.card I) T ∧
        ∀ j ∈ J, (row j).sum ∈ T := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨S, ?_, by simp⟩
      simp only [Finset.card_empty, zero_mul]
      exact .none
    | @insert j J hj ih =>
      obtain ⟨T,hT,hPrev⟩ := ih
      have hInputs : ∀ f ∈ (0 : (I → ZMod 2) → ZMod 2) :: row j, f ∈ T := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hT.available (Set.mem_insert _ _)
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
          exact hT.available (hAtom j (e.symm i))
      obtain ⟨U,hU,hCur⟩ := xorSignal_sum_from_first T 0 (row j) hInputs
      refine ⟨U, ?_, ?_⟩
      · simpa only [Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul, row, List.length_ofFn]
          using hT.append hU
      · intro j' hj'
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · simpa using hCur
        · exact hU.available (hPrev j' hj')
  obtain ⟨T,hT,hEv⟩ := hRun Finset.univ
  have hLen : XorSignalSteps S (Fintype.card O * Fintype.card I) T := by
    simpa only [Finset.card_univ] using hT
  apply xorSignalSteps_realize hLen
  intro j
  have h := hEv j (Finset.mem_univ j)
  have he : (row j).sum = fun x => (P *ᵥ x) j := funext (hRow j)
  rwa [he] at h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
