import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.XorSubsetSumTable
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Order.Lattice.Nat

/-! Uniform synthesis of binary matrices by shared input-block subset sums. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Apply a binary coefficient matrix whose input coordinates are grouped in equal blocks. -/
def blockedBinaryMap {p b k : ℕ} (A : Fin p → Fin b → Fin k → Bool)
    (x : Fin b × Fin k → ZMod 2) (j : Fin p) : ZMod 2 :=
  ∑ r : Fin b, ∑ i : Fin k, if A j r i then x (r,i) else 0

/-- The subset-sum tables cost at most one gate per nonempty subset in each
block. Each output uses at most one gate per block to collect its terms. -/
theorem blockedBinaryMap_circuit {p b k : ℕ} (A : Fin p → Fin b → Fin k → Bool) :
    ∃ c : LinearXorCircuit (Fin b × Fin k) (Fin p) (b * (2 ^ k - 1) + p * b),
      ∀ x, c.evaluate x = blockedBinaryMap A x := by
  classical
  let starts := inputSignals (Fin b × Fin k)
  let block (r : Fin b) (i : Fin k) (x : Fin b × Fin k → ZMod 2) := x (r,i)
  have hzero : 0 ∈ starts := Set.mem_insert _ _
  have hinput (r : Fin b) (i : Fin k) : block r i ∈ starts :=
    Set.mem_insert_of_mem _ ⟨(r,i),rfl⟩
  have hTables (R : Finset (Fin b)) :
      ∃ T, XorSignalSteps starts (R.card * (2 ^ k - 1)) T ∧
        ∀ r ∈ R, ∀ w, xorSubsetSum (block r) w ∈ T := by
    induction R using Finset.induction_on with
    | empty =>
      refine ⟨starts, ?_, by simp⟩
      simp only [Finset.card_empty, zero_mul]
      exact .none
    | @insert r R hr ih =>
      obtain ⟨T, hT, hPrev⟩ := ih
      obtain ⟨U, hU, hHere⟩ := xorSubsetSum_table T (hT.available hzero) (block r)
        (fun i => hT.available (hinput r i))
      refine ⟨U, ?_, ?_⟩
      · simpa only [Finset.card_insert_of_notMem hr, Nat.add_mul, one_mul] using hT.append hU
      · intro r' hr' w
        rcases Finset.mem_insert.mp hr' with rfl | hr'
        · exact hHere w
        · exact hU.available (hPrev r' hr' w)
  obtain ⟨T, hT, hTable⟩ := hTables (Finset.univ : Finset (Fin b))
  let terms (j : Fin p) := List.ofFn fun r => xorSubsetSum (block r) (A j r)
  have hRowTerms (j : Fin p) : ∀ s ∈ terms j, s ∈ T := by
    intro s hs
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs
    exact hTable r (Finset.mem_univ r) (A j r)
  have hOutputs (J : Finset (Fin p)) :
      ∃ U, XorSignalSteps T (J.card * b) U ∧ ∀ j ∈ J, (terms j).sum ∈ U := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨T, ?_, by simp⟩
      simp only [Finset.card_empty, zero_mul]
      exact .none
    | @insert j J hj ih =>
      obtain ⟨U, hU, hPrev⟩ := ih
      obtain ⟨V, hV, hHere⟩ := xorSignal_sum U (hU.available (hT.available hzero)) (terms j)
        (fun s hs => hU.available (hRowTerms j s hs))
      refine ⟨V, ?_, ?_⟩
      · simpa only [Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul, terms, List.length_ofFn]
          using hU.append hV
      · intro j' hj'
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact hHere
        · exact hV.available (hPrev j' hj')
  obtain ⟨U, hU, hOut⟩ := hOutputs (Finset.univ : Finset (Fin p))
  have hPlan : XorSignalSteps starts (b * (2 ^ k - 1) + p * b) U := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hT.append hU
  apply xorSignalSteps_realize hPlan
  intro j
  have hSignal : (fun x => blockedBinaryMap A x j) = (terms j).sum := by
    funext x
    simp only [terms, List.sum_ofFn, xorSubsetSum, blockedBinaryMap, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    cases A j r i <;> rfl
  rw [hSignal]
  exact hOut j (Finset.mem_univ j)

theorem blockedBinaryMap_xorGateComplexity_le {p b k : ℕ} (A : Fin p → Fin b → Fin k → Bool) :
    xorGateComplexity (blockedBinaryMap A) ≤ b * (2 ^ k - 1) + p * b :=
  Nat.sInf_le (blockedBinaryMap_circuit A)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
