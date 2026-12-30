import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleUpwardCircuit

/-! Gate-level downward translation into existing child local expansions. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem card_filter_upper_sum (p : ℕ) :
    2 * (∑ r : Fin p, (Finset.univ.filter fun s : Fin p => r ≤ s).card) = p * (p + 1) := by
  classical
  have hCard (s : Fin p) : (Finset.univ.filter fun r : Fin p => r ≤ s).card = s.val + 1 := by
    let e : Fin (s.val + 1) ↪ Fin p := ⟨Fin.castLE s.isLt, Fin.castLE_injective s.isLt⟩
    have he : (Finset.univ.filter fun r : Fin p => r ≤ s) = Finset.univ.map e := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h
        exact ⟨⟨r.val,Nat.lt_succ_of_le h⟩, Fin.ext rfl⟩
      · rintro ⟨j,rfl⟩
        exact Nat.le_of_lt_succ j.isLt
    simp [he]
  have hSum : (∑ r : Fin p, (Finset.univ.filter fun s : Fin p => r ≤ s).card) =
      ∑ s : Fin p, (Finset.univ.filter fun r : Fin p => r ≤ s).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hSum]
  simp only [hCard]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1) p, twice_sum_range_successors]

/-- Each child keeps its interaction coefficients and adds the exact
    translated parent polynomial. The cost is p(p+1) per parent. -/
theorem multipole_downward_circuit {I Parent : Type*} [Fintype Parent] {p : ℕ}
    (S : Set ((I → ℂ) → ℂ)) (shift : Parent × Bool → ℂ)
    (localParent : Parent × Fin p → (I → ℂ) → ℂ)
    (localChild : (Parent × Bool) × Fin p → (I → ℂ) → ℂ)
    (hParent : ∀ j, localParent j ∈ S) (hChild : ∀ j, localChild j ∈ S) :
    ∃ T, MultiplyAddSteps S (Fintype.card Parent * (p * (p + 1))) T ∧
      ∀ i : Parent, ∀ b : Bool, ∀ r : Fin p,
        (fun x => (∑ s ∈ Finset.univ.filter (fun s : Fin p => r ≤ s),
          ((s.val.choose r.val : ℂ) * shift (i,b) ^ (s.val - r.val)) * localParent (i,s) x) +
            localChild ((i,b),r) x) ∈ T := by
  classical
  let index (i : Parent) : Fin p ↪ Parent × Fin p := ⟨fun s => (i,s), fun _ _ h => congrArg Prod.snd h⟩
  let support (i : (Parent × Bool) × Fin p) :=
    (Finset.univ.filter fun s : Fin p => i.2 ≤ s).map (index i.1.1)
  let a (i : (Parent × Bool) × Fin p) (j : Parent × Fin p) :=
    ((j.2.val.choose i.2.val : ℂ) * shift i.1 ^ (j.2.val - i.2.val))
  let rows : Finset ((Parent × Bool) × Fin p) := Finset.univ
  have hRow (i : (Parent × Bool) × Fin p) :
      (support i).card = (Finset.univ.filter fun s : Fin p => i.2 ≤ s).card := Finset.card_map _
  have hCost : (∑ i ∈ rows, (support i).card) = Fintype.card Parent * (p * (p + 1)) := by
    let n := ∑ r : Fin p, (Finset.univ.filter fun s : Fin p => r ≤ s).card
    calc
      _ = Fintype.card Parent * (2 * n) := by
        simp [rows, hRow, Fintype.sum_prod_type, n, Fintype.card_prod, Fintype.card_bool, Nat.mul_assoc]
      _ = _ := by rw [card_filter_upper_sum]
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer (S := S) rows support localParent a localChild
    (fun j _ => hChild j) (fun _ _ j _ => hParent j)
  rw [hCost] at hT
  refine ⟨T,hT,?_⟩
  intro i b r
  have hIndex (s : Fin p) : index i s = (i,s) := rfl
  simpa only [support, a, Finset.sum_map, hIndex] using hOut ((i,b),r) (Finset.mem_univ _)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
