import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryMatrixNaiveCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorTrace

/-! Actual netlist composition and free coordinate restriction for binary matrices. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem binaryMatrix_optimalCircuit {I O : Type*} [Fintype I] [Fintype O] (M : Matrix O I (ZMod 2)) :
    ∃ c : LinearXorCircuit I O (xorGateComplexity (fun x => M *ᵥ x)), ∀ x, c.evaluate x = M *ᵥ x :=
  Nat.sInf_mem (s := {n | ∃ c : LinearXorCircuit I O n, ∀ x, c.evaluate x = M *ᵥ x})
    ⟨_,binaryMatrix_xorCircuit M⟩

/-- The two minimum netlists can be run in sequence, with input and
    intermediate wires freely shared. -/
theorem binaryMatrix_xorGateComplexity_mul_le {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]
    (A : Matrix J I (ZMod 2)) (B : Matrix O J (ZMod 2)) :
    xorGateComplexity (fun x => (B * A) *ᵥ x) ≤
      xorGateComplexity (fun x => A *ᵥ x) + xorGateComplexity (fun y => B *ᵥ y) := by
  classical
  obtain ⟨c,hc⟩ := binaryMatrix_optimalCircuit A
  obtain ⟨d,hd⟩ := binaryMatrix_optimalCircuit B
  let S := inputSignals I
  have hZero : 0 ∈ S := Set.mem_insert _ _
  obtain ⟨T,hT,hOut⟩ := c.realize_as_signalSteps S hZero (fun i x => x i)
    (fun i => Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have hBundle (j : J) : (fun x => (A *ᵥ x) j) ∈ T := by
    simpa only [hc] using hOut j
  obtain ⟨U,hU,hEval⟩ := d.realize_as_signalSteps T (hT.available hZero) (fun j x => (A *ᵥ x) j) hBundle
  apply Nat.sInf_le
  apply xorSignalSteps_realize (hT.append hU)
  intro j
  simpa only [hd, Matrix.mulVec_mulVec] using hEval j

/-- Selecting input and output coordinates uses only zero wires and
    wire permutations. -/
theorem binaryMatrix_xorGateComplexity_submatrix_le {I J O P : Type*}
    [Fintype I] [Fintype J] [Fintype O] (M : Matrix O I (ZMod 2)) (a : P → O) (b : J ↪ I) :
    xorGateComplexity (fun x => M.submatrix a b *ᵥ x) ≤ xorGateComplexity (fun x => M *ᵥ x) := by
  classical
  obtain ⟨c,hc⟩ := binaryMatrix_optimalCircuit M
  let S := inputSignals J
  let pad (i : I) (v : J → ZMod 2) : ZMod 2 :=
    if hi : i ∈ Set.range b then v hi.choose else 0
  have hPad (j : J) (v : J → ZMod 2) : pad (b j) v = v j := by
    dsimp only [pad]
    rw [dite_eq_left (Set.mem_range_self j)]
    congr 1
    exact b.injective (Set.mem_range_self j).choose_spec
  have hIn (i : I) : pad i ∈ S := by
    by_cases hi : i ∈ Set.range b
    · exact Set.mem_insert_of_mem _ ⟨hi.choose,funext fun v => by simp only [pad, dite_eq_left hi]⟩
    · have hz : pad i = 0 := funext fun v => by simp only [pad, dite_eq_right hi, Pi.zero_apply]
      rw [hz]
      exact Set.mem_insert _ _
  obtain ⟨T,hT,hOut⟩ := c.realize_as_signalSteps S (Set.mem_insert _ _) pad hIn
  have hSmall (v : J → ZMod 2) (r : P) :
      (M *ᵥ (fun i => pad i v)) (a r) = (M.submatrix a b *ᵥ v) r := by
    let C : Finset I := Finset.univ.map b
    change (∑ i : I, M (a r) i * pad i v) = ∑ j : J, M (a r) (b j) * v j
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    · rw [Finset.sum_map]
      simp only [hPad]
    · intro i _ hi
      have hn : i ∉ Set.range b := by
        rintro ⟨j,rfl⟩
        exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      simp only [pad,dite_eq_right hn,mul_zero]
  apply Nat.sInf_le
  apply xorSignalSteps_realize hT
  intro r
  simpa only [hc,hSmall] using hOut (a r)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
