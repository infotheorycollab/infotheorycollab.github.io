import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.UniformConstraints

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem path_eq_iff_matches {T : ℕ} (x : TreeInput T 0) (y : TreeInput T 1)
    (z : Fin T → Bool) :
    (treeProtocol T).transcript x y = z ↔ labelMatches z x ∧ labelMatches z y :=
  tree_path_label_conditions x y z

theorem parity_card (T : ℕ) :
    Fintype.card {t : Fin T // t.val % 2 = 0} +
      Fintype.card {t : Fin T // t.val % 2 = 1} = T := by
  let e : ({t : Fin T // t.val % 2 = 0} ⊕ {t : Fin T // t.val % 2 = 1}) ≃ Fin T :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun t => if h : t.val % 2 = 0 then Sum.inl ⟨t,h⟩
        else Sum.inr ⟨t,by omega⟩
      left_inv := by
        rintro (⟨t,h⟩ | ⟨t,h⟩) <;> simp [h]
      right_inv := by
        intro t
        change Sum.elim Subtype.val Subtype.val
          (if h : t.val % 2 = 0 then Sum.inl ⟨t,h⟩ else Sum.inr ⟨t,by omega⟩) = t
        split <;> rfl }
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e

theorem tree_uniform_transcript {T : ℕ} (z : Fin T → Bool) :
    ((treeLaw T).map (fun xy => (treeProtocol T).transcript xy.1 xy.2)).pmf z = (1/2 : ℝ) ^ T := by
  let PX : ProbDist (TreeInput T 0) := ProbDist.uniform
  let PY : ProbDist (TreeInput T 1) := ProbDist.uniform
  simp only [treeLaw, ProbDist.map, Fintype.sum_prod_type, ProbDist.prod, path_eq_iff_matches]
  change (∑ x, ∑ y, if labelMatches z x ∧ labelMatches z y then PX.pmf x * PY.pmf y else 0) = _
  calc
    _ = (∑ x, if labelMatches z x then PX.pmf x else 0) *
        (∑ y, if labelMatches z y then PY.pmf y else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by
        by_cases hx : labelMatches z x <;> by_cases hy : labelMatches z y <;> simp [hx, hy]
    _ = _ := by
      change (∑ x, if labelMatches z x then (ProbDist.uniform : ProbDist (TreeInput T 0)).pmf x else 0) *
          (∑ y, if labelMatches z y then (ProbDist.uniform : ProbDist (TreeInput T 1)).pmf y else 0) = _
      rw [tree_fixed_label_probability 0 z, tree_fixed_label_probability 1 z, ← pow_add, parity_card]

theorem tree_transcript_given_bob {T : ℕ} (y : TreeInput T 1) (z : Fin T → Bool) :
    ((ProbDist.uniform : ProbDist (TreeInput T 0)).map
      (fun x => (treeProtocol T).transcript x y)).pmf z =
      if labelMatches z y then (1/2 : ℝ) ^ Fintype.card {t : Fin T // t.val % 2 = 0} else 0 := by
  simp only [ProbDist.map, path_eq_iff_matches]
  by_cases h : labelMatches z y
  · simp only [h, and_true, ↓reduceIte]
    exact tree_fixed_label_probability 0 z
  · simp only [h, and_false, ↓reduceIte, Finset.sum_const_zero]

theorem tree_transcript_given_alice {T : ℕ} (x : TreeInput T 0) (z : Fin T → Bool) :
    ((ProbDist.uniform : ProbDist (TreeInput T 1)).map
      (fun y => (treeProtocol T).transcript x y)).pmf z =
      if labelMatches z x then (1/2 : ℝ) ^ Fintype.card {t : Fin T // t.val % 2 = 1} else 0 := by
  simp only [ProbDist.map, path_eq_iff_matches]
  by_cases h : labelMatches z x
  · simp only [h, true_and, ↓reduceIte]
    exact tree_fixed_label_probability 1 z
  · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
