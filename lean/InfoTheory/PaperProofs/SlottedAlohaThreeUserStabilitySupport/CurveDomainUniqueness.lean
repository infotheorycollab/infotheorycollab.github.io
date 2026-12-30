import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveJordanDomain

/-! The discriminant interval and reflected frontier determine the
asymmetric domain uniquely among radial domains containing one. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

open Complex Set

private theorem radial_component_at_one (C : RadialContour) (h : 1 < C.outer) :
    connectedComponentIn (frontier C.interiorSet)ᶜ 1 = C.interiorSet := by
  let Ω := C.interiorSet
  let K := connectedComponentIn (frontier Ω)ᶜ (1 : ℂ)
  have hΩ := C.interiorSet_open
  have h1 : (1 : ℂ) ∈ Ω := by
    simpa using C.pos_real_mem (zero_le_one : (0 : ℝ) ≤ 1) h
  have hsub : Ω ⊆ (frontier Ω)ᶜ := by
    rw [hΩ.frontier_eq]
    exact fun _ hx hx' => hx'.2 hx
  change K = Ω
  refine Subset.antisymm ?_
    (C.interiorSet_pathConnected.isConnected.isPreconnected.subset_connectedComponentIn h1 hsub)
  have hcover : (frontier Ω)ᶜ ⊆ Ω ∪ (closure Ω)ᶜ := by
    rw [hΩ.frontier_eq]
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · exact Or.inr (fun hxC => hx ⟨hxC, hxΩ⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    hΩ isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun _ hx hx' => hx' (subset_closure hx))
    ((connectedComponentIn_subset _ _).trans hcover)
    ⟨1, mem_connectedComponentIn (hsub h1), h1⟩

theorem asymmetric_radial_domain_unique {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) {C D : RadialContour} {l r a b : ℝ}
    (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (ha : 0 < a) (hab : a < b) (hb : b < P.yMax law)
    (hDa : P.discX law a = 0) (hDb : P.discX law b = 0)
    (hC : 1 < C.outer) (hD : 1 < D.outer)
    (hFC : frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
      (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r))
    (hFD : frontier D.interiorSet = P.xPlusCurve law '' Icc a b ∪
      (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc a b)) :
    l = a ∧ r = b ∧ C.interiorSet = D.interiorSet := by
  obtain ⟨u, v, _, huv, _, _, _, hzeros⟩ := lemma1_discriminant_simple_positive_roots hB1 law
  have horder (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < P.yMax law)
      (hDx : P.discX law x = 0) (hDy : P.discX law y = 0) : x = u ∧ y = v := by
    rcases (hzeros x ⟨hx, hxy.trans hy⟩).1 hDx with h | h <;>
      rcases (hzeros y ⟨hx.trans hxy, hy⟩).1 hDy with h' | h'
    all_goals first | exact ⟨h, h'⟩ | exfalso; linarith
  obtain ⟨hl', hr'⟩ := horder l r hl hlr hr hDl hDr
  obtain ⟨ha', hb'⟩ := horder a b ha hab hb hDa hDb
  have hla := hl'.trans ha'.symm
  have hrb := hr'.trans hb'.symm
  refine ⟨hla, hrb, ?_⟩
  rw [← radial_component_at_one C hC, ← radial_component_at_one D hD,
    hFC, hFD, hla, hrb]

open Lean Elab Command in
run_cmd do
  let n := ``asymmetric_radial_domain_unique
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
