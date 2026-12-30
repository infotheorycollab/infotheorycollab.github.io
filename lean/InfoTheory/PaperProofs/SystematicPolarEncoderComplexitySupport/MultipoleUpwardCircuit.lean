import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddCircuit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Gate-level upward translation of the two child multipole vectors. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem twice_sum_range_successors (p : ℕ) : 2 * (∑ r ∈ Finset.range p, (r + 1)) = p * (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- At one upward level, every parent has two children. Translating their
    moments and summing them takes p(p+1) multiply-adds per parent. -/
theorem multipole_upward_circuit {I Parent : Type*} [Fintype Parent] {p : ℕ}
    (S : Set ((I → ℂ) → ℂ)) (shift : Parent × Bool → ℂ)
    (moment : Parent × (Bool × Fin p) → (I → ℂ) → ℂ)
    (h0 : (fun _ => (0 : ℂ)) ∈ S) (hMoment : ∀ j, moment j ∈ S) :
    ∃ T, MultiplyAddSteps S (Fintype.card Parent * (p * (p + 1))) T ∧
      ∀ i : Parent, ∀ r : Fin p,
        (fun x => ∑ b : Bool, ∑ j : Fin (r.val + 1),
          ((r.val.choose j.val : ℂ) * shift (i,b) ^ (r.val - j.val)) *
            moment (i,(b,Fin.castLE r.isLt j)) x) ∈ T := by
  classical
  let index (i : Parent × Fin p) : Bool × Fin (i.2.val + 1) ↪ Parent × (Bool × Fin p) :=
    ⟨fun j => (i.1,(j.1,Fin.castLE i.2.isLt j.2)), fun a b h => by
      apply Prod.ext
      · exact congrArg (fun k : Parent × (Bool × Fin p) => k.2.1) h
      · apply Fin.ext
        exact congrArg (fun k : Parent × (Bool × Fin p) => k.2.2.val) h⟩
  let support (i : Parent × Fin p) := Finset.univ.map (index i)
  let a (i : Parent × Fin p) (j : Parent × (Bool × Fin p)) :=
    ((i.2.val.choose j.2.2.val : ℂ) * shift (j.1,j.2.1) ^ (i.2.val - j.2.2.val))
  let rows : Finset (Parent × Fin p) := Finset.univ
  have hRow (i : Parent × Fin p) : (support i).card = 2 * (i.2.val + 1) := by
    simp [support, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hCost : (∑ i ∈ rows, (support i).card) = Fintype.card Parent * (p * (p + 1)) := by
    simp only [hRow, rows, Fintype.sum_prod_type, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1) p, mul_left_comm, twice_sum_range_successors]
    rfl
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer (S := S) rows support moment a (fun _ _ => 0)
    (fun _ _ => h0) (fun _ _ j _ => hMoment j)
  rw [hCost] at hT
  refine ⟨T,hT,?_⟩
  intro i r
  have hIndex (j : Bool × Fin (r.val + 1)) :
      index (i,r) j = (i,j.1,Fin.castLE r.isLt j.2) := rfl
  simpa only [support, a, Finset.sum_map, Fintype.sum_prod_type, hIndex, Fin.val_castLE, add_zero]
    using hOut (i,r) (Finset.mem_univ _)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
