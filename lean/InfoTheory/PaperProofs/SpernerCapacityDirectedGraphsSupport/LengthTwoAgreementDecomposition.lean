import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMatchingGeometry

/-! Decompose a second involution into its agreement set and its residual action. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem lengthTwoAgreement_subset_inter {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m)) :
    lengthTwoAgreement a b ⊆ a.1.1 ∩ b.1.1 := Finset.filter_subset _ _

theorem lengthTwoAgreement_complement_mapsTo {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    {u : Fin n} (hu : u ∈ b.1.1 \ lengthTwoAgreement a b) :
    lengthTwoCandidateAction b u ∈ b.1.1 \ lengthTwoAgreement a b := by
  obtain ⟨hU, hn⟩ := Finset.mem_sdiff.mp hu
  have hStep {x : Fin n} (hx : x ∈ lengthTwoAgreement a b) :
      lengthTwoCandidateAction b x ∈ lengthTwoAgreement a b := by
    rw [← (Finset.mem_filter.mp hx).2]
    exact lengthTwoAgreement_mapsTo a b ha hb hx
  refine Finset.mem_sdiff.mpr ⟨lengthTwoCandidateAction_mem_support b hU, ?_⟩
  intro h
  exact hn ((lengthTwoCandidateAction_involutive b hb u).symm ▸ hStep h)

theorem lengthTwoAgreement_residual_card {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m)) :
    (b.1.1 \ lengthTwoAgreement a b).card = m - (lengthTwoAgreement a b).card := by
  rw [Finset.card_sdiff_of_subset ((lengthTwoAgreement_subset_inter a b).trans Finset.inter_subset_right),
    (Finset.mem_powersetCard.mp b.1.2).2]

theorem lengthTwoAgreement_support_partition {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m)) :
    lengthTwoAgreement a b ∪ ((a.1.1 ∩ b.1.1) \ lengthTwoAgreement a b) ∪ (b.1.1 \ a.1.1) = b.1.1 := by
  have h := lengthTwoAgreement_subset_inter a b
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ((hx | ⟨⟨_, hx⟩, _⟩) | ⟨hx, _⟩)
    · exact (Finset.mem_inter.mp (h hx)).2
    · exact hx
    · exact hx
  · intro hx
    by_cases hA : x ∈ a.1.1
    · by_cases hD : x ∈ lengthTwoAgreement a b
      · exact Or.inl (Or.inl hD)
      · exact Or.inl (Or.inr ⟨⟨hA, hx⟩, hD⟩)
    · exact Or.inr ⟨hx, hA⟩

/-- The residual action, conjugated to a permutation on an ordered set of
the exact residual cardinality. -/
def lengthTwoAgreement_residualPerm {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    {t : ℕ} (ht : (b.1.1 \ lengthTwoAgreement a b).card = t) :
    Equiv.Perm (Fin t) :=
  let S := b.1.1 \ lengthTwoAgreement a b
  let e := S.orderIsoOfFin ht
  let σ : Equiv.Perm S :=
    Function.Involutive.toPerm
      (fun x => ⟨lengthTwoCandidateAction b x, lengthTwoAgreement_complement_mapsTo a b ha hb x.property⟩)
      (fun x => Subtype.ext (lengthTwoCandidateAction_involutive b hb x))
  e.toEquiv.symm.permCongr σ

theorem lengthTwoAgreement_residualPerm_action {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    {t : ℕ} (ht : (b.1.1 \ lengthTwoAgreement a b).card = t) (j : Fin t) :
    let e := (b.1.1 \ lengthTwoAgreement a b).orderIsoOfFin ht
    (e (lengthTwoAgreement_residualPerm a b ha hb ht j)).val = lengthTwoCandidateAction b (e j).val := by
  intro e
  simp [lengthTwoAgreement_residualPerm, Equiv.permCongr_apply, e, Function.Involutive.toPerm]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
