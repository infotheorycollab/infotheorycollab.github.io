import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialParity

/-! The small pair cycles in two length-two overlap estimates. -/

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Applying a reversal twice preserves the orientation. Hence two
successive applications cannot transpose the endpoints of an edge. -/
theorem partialReversal_double_ne_swap {V : Type*} {T : DiGraph V} (hT : IsTournament T)
    (D : Set V) (f : V → V)
    (hReverse : ∀ u ∈ D, ∀ v ∈ D, T.edge u v ↔ T.edge (f v) (f u))
    {u v : V} (huv : u ≠ v) (hu : u ∈ D) (hv : v ∈ D) (hfu : f u ∈ D) (hfv : f v ∈ D) :
    ¬ (f (f u) = v ∧ f (f v) = u) := by
  rintro ⟨h1, h2⟩
  have h := (hReverse u hu v hv).trans (hReverse (f v) hfv (f u) hfu)
  rw [h1, h2] at h
  exact (hT.2 u v huv).elim (fun h' => hT.1 _ _ h' (h.mp h')) (fun h' => hT.1 _ _ (h.mpr h') h')

/-- If two successful reversals send an unordered pair to the same pair,
they agree on the ordering of the endpoints. -/
theorem parallelReversals_agree_order {V : Type*} {T : DiGraph V} (hT : IsTournament T)
    {u v fu fv gu gv : V} (hFne : fu ≠ fv)
    (hF : T.edge u v ↔ T.edge fv fu) (hG : T.edge u v ↔ T.edge gv gu)
    (hImage : (fu = gu ∧ fv = gv) ∨ (fu = gv ∧ fv = gu)) :
    fu = gu ∧ fv = gv := by
  rcases hImage with hSame | ⟨hSwap1, hSwap2⟩
  · exact hSame
  · have h : T.edge gv gu ↔ T.edge gu gv := by rw [← hG, hF, hSwap1, hSwap2]
    have hne : gv ≠ gu := fun e => hFne (hSwap1.trans (e.trans hSwap2.symm))
    exact ((hT.2 gv gu hne).elim
      (fun h' => hT.1 _ _ h' (h.mp h')) (fun h' => hT.1 _ _ (h.mpr h') h')).elim


/-- The agreement set of two partial involutions is closed under their
common action. -/
theorem partialInvolution_agreement_closed {V : Type*} (D E : Set V) (f g : V → V)
    (hf : Set.MapsTo f D D) (hg : Set.MapsTo g E E)
    (hfInv : ∀ u ∈ D, f (f u) = u) (hgInv : ∀ u ∈ E, g (g u) = u)
    {u : V} (hu : u ∈ D ∩ E) (hAgree : f u = g u) :
    f u ∈ D ∩ E ∧ f (f u) = g (f u) := by
  refine ⟨⟨hf hu.1, ?_⟩, ?_⟩
  · rw [hAgree]
    exact hg hu.2
  · rw [hfInv u hu.1, hAgree, hgInv u hu.2]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
