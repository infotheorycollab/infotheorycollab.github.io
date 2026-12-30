import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorReverse
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryMatrixNaiveCircuit
import Mathlib.Data.List.OfFn

/-! Exact transposition of the minimum fan-in-two XOR gate count. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Reversing a circuit with nonzero input columns changes the gate count by at
most the number of old output wires minus the number of old input wires. -/
theorem LinearXorCircuit.transpose_circuit {I O : Type*} [Fintype I] [Fintype O] {n : ℕ}
    (P : Matrix O I (ZMod 2)) (c : LinearXorCircuit I O n) (hc : ∀ x, c.evaluate x = P *ᵥ x)
    (hColumns : ∀ i : I, ∃ j : O, P j i ≠ 0) :
    ∃ k, ∃ d : LinearXorCircuit O I k, (∀ y, d.evaluate y = Pᵀ *ᵥ y) ∧
      k + Fintype.card I ≤ n + Fintype.card O := by
  classical
  let e := Fintype.equivFin O
  let L : List (XorWeightedWire I O n) := List.ofFn fun j =>
    (c.output (e.symm j), fun y => y (e.symm j))
  have hL : ∀ z ∈ L, z.2 ∈ inputSignals O := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact Set.mem_insert_of_mem _ ⟨e.symm j,rfl⟩
  obtain ⟨k,T,w,active,hRun,hAll,hZero,hCount,hEval⟩ := xorWeightedWires_reverse c
    (inputSignals O) (Set.mem_insert _ _) L hL
  have hRead (x : I → ZMod 2) (j : O) : c.readSignal x (c.output j) = (P *ᵥ x) j := by
    rw [← hc x]
    unfold LinearXorCircuit.readSignal LinearXorCircuit.evaluate
    cases c.output j <;> rfl
  have hPair (x : I → ZMod 2) (y : O → ZMod 2) :
      x ⬝ᵥ (fun i => w i y) = y ⬝ᵥ (P *ᵥ x) := by
    change (∑ i, x i * w i y) = _
    rw [hEval]
    simp only [L, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
    calc
      _ = ∑ j : O, c.readSignal x (c.output j) * y j := e.symm.sum_comp _
      _ = _ := by
        unfold dotProduct
        apply Finset.sum_congr rfl
        intro j _
        rw [hRead, mul_comm]
  have hW (y : O → ZMod 2) : (fun i => w i y) = Pᵀ *ᵥ y := by
    funext i
    have h := hPair (Pi.single i 1) y
    rw [← dotProduct_transpose_mulVec P] at h
    simpa only [single_dotProduct, one_mul] using h
  have hActive : active = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    obtain ⟨j,hj⟩ := hColumns i
    have he := congrFun (hW (Pi.single j 1)) i
    rw [mulVec_single_one] at he
    exact hj (by simpa [hZero i hi] using he.symm)
  obtain ⟨d,hd⟩ := xorSignalSteps_realize hRun (fun y i => w i y) hAll
  refine ⟨k,d, fun y => (hd y).trans (hW y), ?_⟩
  simpa [L, hActive] using hCount

/-- The transpose bound at the minimum circuit length. -/
theorem xorGateComplexity_transpose_le_add {I O : Type*} [Fintype I] [Fintype O]
    (P : Matrix O I (ZMod 2)) (hColumns : ∀ i : I, ∃ j : O, P j i ≠ 0) :
    xorGateComplexity (fun y => Pᵀ *ᵥ y) + Fintype.card I ≤
      xorGateComplexity (fun x => P *ᵥ x) + Fintype.card O := by
  let G := xorGateComplexity (fun x => P *ᵥ x)
  have hRun := binaryMatrix_xorCircuit P
  have hMinimum : ∃ c : LinearXorCircuit I O G, ∀ x, c.evaluate x = P *ᵥ x :=
    Nat.sInf_mem (s := {n | ∃ c : LinearXorCircuit I O n, ∀ x, c.evaluate x = P *ᵥ x})
      ⟨_, hRun⟩
  obtain ⟨c,hc⟩ := hMinimum
  obtain ⟨k,d,hd,hCost⟩ := LinearXorCircuit.transpose_circuit P c hc hColumns
  have hMin : xorGateComplexity (fun y => Pᵀ *ᵥ y) ≤ k := Nat.sInf_le ⟨d,hd⟩
  exact (Nat.add_le_add_right hMin _).trans hCost

/-- With nonzero rows and columns, the reverse inequality is the same
transposition bound applied to the transpose. -/
theorem xorGateComplexity_transpose_eq {I O : Type*} [Fintype I] [Fintype O]
    (P : Matrix O I (ZMod 2)) (hColumns : ∀ i : I, ∃ j : O, P j i ≠ 0)
    (hRows : ∀ j : O, ∃ i : I, P j i ≠ 0) :
    (xorGateComplexity (fun y => Pᵀ *ᵥ y) : ℤ) =
      (xorGateComplexity (fun x => P *ᵥ x) : ℤ) + Fintype.card O - Fintype.card I := by
  have h₁ := xorGateComplexity_transpose_le_add P hColumns
  have h₂ := xorGateComplexity_transpose_le_add Pᵀ hRows
  rw [transpose_transpose] at h₂
  omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
