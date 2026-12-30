import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripe

/-! Collision-free selection of one pendant leaf at each eligible center. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On an isolated edge only its larger endpoint is eligible as receiver.
Every other vertex with a leaf neighbor is eligible. -/
def fadingLeafReceiver (v : V) : Prop :=
  ∃ u ∈ adjacentLeaves G v, G.degree v ≠ 1 ∨ u < v

open Classical in
def fadingLeafSource (v : V) : V :=
  if h : fadingLeafReceiver G v then Classical.choose h else v

private theorem leafSource_spec {v : V} (hv : fadingLeafReceiver G v) :
    fadingLeafSource G v ∈ adjacentLeaves G v ∧
      (G.degree v ≠ 1 ∨ fadingLeafSource G v < v) := by
  classical
  simpa only [fadingLeafSource, dite_eq_left hv] using Classical.choose_spec hv

theorem fadingLeafSource_adj_degree {v : V} (hv : fadingLeafReceiver G v) :
    G.Adj (fadingLeafSource G v) v ∧ G.degree (fadingLeafSource G v) = 1 := by
  obtain ⟨hadj, hdeg⟩ := Finset.mem_filter.mp (leafSource_spec G hv).1
  exact ⟨(G.mem_neighborFinset _ _ |>.mp hadj).symm, hdeg⟩

private theorem leafAdj_unique {u v w : V} (hu : G.degree u = 1)
    (hv : G.Adj u v) (hw : G.Adj u w) : v = w := by
  obtain ⟨x, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  exact (hu _ hv).trans (hu _ hw).symm

theorem fadingLeafSource_ne_receiver {i j : V} (hi : fadingLeafReceiver G i) (hj : fadingLeafReceiver G j) :
    fadingLeafSource G i ≠ j := by
  intro he
  obtain ⟨hij, hdegj⟩ := fadingLeafSource_adj_degree G hi
  rw [he] at hij hdegj
  obtain ⟨hji, hdegi⟩ := fadingLeafSource_adj_degree G hj
  have he' : fadingLeafSource G j = i := leafAdj_unique G hdegj hji.symm hij
  rw [he'] at hdegi
  have hlt₁ := (leafSource_spec G hi).2.resolve_left (not_ne_iff.mpr hdegi)
  have hlt₂ := (leafSource_spec G hj).2.resolve_left (not_ne_iff.mpr hdegj)
  rw [he] at hlt₁
  rw [he'] at hlt₂
  exact hlt₁.asymm hlt₂

open Classical in
/-- The pendant-leaf transmissions form a collision-free directed schedule. -/
theorem fadingLeafPolicy_le_matching :
    (Finset.univ.filter (fadingLeafReceiver G)).card ≤ collisionMatchingNumber G := by
  classical
  apply collisionMatchingNumber_ge_of_active_links G _ (fadingLeafSource G) id
  · intro v hv
    exact (fadingLeafSource_adj_degree G (Finset.mem_filter.mp hv).2).1
  · intro i hi j hj
    exact fadingLeafSource_ne_receiver G (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  · intro i hi j _ hij
    obtain ⟨hadj, hdeg⟩ := fadingLeafSource_adj_degree G (Finset.mem_filter.mp hi).2
    exact leafAdj_unique G hdeg hadj hij

/-- The isolated undirected edges, represented with the smaller endpoint
first. -/
def fadingIsolatedEdges : Finset (V × V) :=
  Finset.univ.filter fun uv => uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ G.degree uv.1 = 1 ∧ G.degree uv.2 = 1

open Classical in
/-- Exactly one nominal leaf receiver is removed per isolated edge. -/
theorem fadingLeafPolicy_card :
    (Finset.univ.filter (fadingLeafReceiver G)).card + (fadingIsolatedEdges G).card =
      (Finset.univ.filter fun v => (adjacentLeaves G v).Nonempty).card := by
  classical
  let admitted := Finset.univ.filter (fadingLeafReceiver G)
  let suppressed := (fadingIsolatedEdges G).image (fun uv : V × V => uv.1)
  have himage : Set.InjOn (fun uv : V × V => uv.1) (↑(fadingIsolatedEdges G) : Set (V × V)) := by
    rintro ⟨u, v⟩ h₁ ⟨w, x⟩ h₂ he
    change u = w at he
    subst w
    obtain ⟨_, huv, hu, _⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨_, hux, _, _⟩ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext rfl (leafAdj_unique G hu huv hux)
  have hdisjoint : Disjoint admitted suppressed := by
    apply Finset.disjoint_left.mpr
    intro v ha hs
    obtain ⟨⟨u, w⟩, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨huw, hadj, hdeg, _⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨z, hz, hzlt⟩ := (Finset.mem_filter.mp ha).2
    have huz := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1
    exact huw.asymm (leafAdj_unique G hdeg huz hadj ▸ hzlt.resolve_left (not_ne_iff.mpr hdeg))
  have hunion : admitted ∪ suppressed = Finset.univ.filter fun v => (adjacentLeaves G v).Nonempty := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (ha | hs)
      · obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp ha).2
        exact ⟨u, hu⟩
      · obtain ⟨⟨u, w⟩, he, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨_, hadj, _, hdeg⟩ := (Finset.mem_filter.mp he).2
        exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hdeg⟩⟩
    · rintro ⟨u, hu⟩
      by_cases hd : G.degree v = 1
      · have hav := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1
        rcases lt_or_gt_of_ne hav.ne.symm with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, Or.inr h⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h, hav, hd, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, Or.inl hd⟩)
  rw [← hunion, Finset.card_union_of_disjoint hdisjoint, Finset.card_image_of_injOn himage]

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingLeafSource_adj_degree, ``fadingLeafSource_ne_receiver,
      ``fadingLeafPolicy_le_matching, ``fadingLeafPolicy_card] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
