import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDag

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC
open Dag
variable {n : ℕ} (I : IC n) (c : ℕ)

def arc {u v : I.Node c} (h : I.Link c u v) : Arc (I.dag c) :=
  ⟨toLex (I.number c u,I.number c v),mem_filter.mpr
    ⟨mem_univ _,I.forward c h,(I.adj c u v).mpr h⟩⟩

lemma arc_tip {u v : I.Node c} (h : I.Link c u v) :
    tip (I.dag c) (I.arc c h) = I.number c v := rfl
lemma arc_tail {u v : I.Node c} (h : I.Link c u v) :
    tail (I.dag c) (I.arc c h) = I.number c u := rfl

def sourceGroup (i : Fin n) : Finset (idx (I.dag c)) :=
  univ.image (fun k : Fin (I.w i) => s (I.dag c) (I.frag ⟨i,k⟩))

def broadcastGroup : Finset (idx (I.dag c)) :=
  univ.image (fun j => e (I.dag c) (I.arc c (.encode j)))

lemma sourceGroup_subset (i) : I.sourceGroup c i ⊆ (system (I.dag c)).src := by
  intro x hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  exact source_label _ _

lemma broadcastGroup_subset : I.broadcastGroup c ⊆ (system (I.dag c)).edges := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_compl.mpr (edge_label _ _)

lemma sourceGroup_card (i) : (I.sourceGroup c i).card = I.w i := by
  unfold sourceGroup
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro j k h
  have hh := I.frag.injective (Sum.inl.inj ((label (I.dag c)).injective h))
  simpa using hh

lemma sourceGroup_disjoint {i j} (hne : i ≠ j) : Disjoint (I.sourceGroup c i) (I.sourceGroup c j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,hh⟩ := mem_image.mp hy
  have ht := I.frag.injective (Sum.inl.inj ((label (I.dag c)).injective hh))
  exact hne (congrArg Sigma.fst ht.symm)

lemma broadcastGroup_card : (I.broadcastGroup c).card ≤ I.bc := by
  unfold broadcastGroup
  exact card_image_le.trans (by simp)

lemma incoming {v : I.Node c} {x} (hx : x ∈ view (I.dag c) (I.number c v)) :
    (∃ a : I.Fragment, I.origin c a.1 = v ∧ x = s (I.dag c) (I.frag a)) ∨
    (∃ u, ∃ h : I.Link c u v, x = e (I.dag c) (I.arc c h)) := by
  rcases label_cases _ x with ⟨i,rfl⟩|⟨a,rfl⟩
  · obtain ⟨z,rfl⟩ := I.frag.surjective i
    rw [sees_source,I.src] at hx
    exact Or.inl ⟨z,(I.number c).injective hx,rfl⟩
  rw [sees_edge] at hx
  obtain ⟨u,hu⟩ := (I.number c).surjective (tail (I.dag c) a)
  have hl : (I.dag c).adj (tail (I.dag c) a) (tip (I.dag c) a) = true :=
    (mem_filter.mp a.property).2.2
  rw [←hu,hx,I.adj] at hl
  right
  refine ⟨u,hl,congrArg (e (I.dag c)) (Subtype.ext ?_)⟩
  apply (ofLex.injective)
  exact Prod.ext hu.symm hx

lemma view_origin (i : Fin n) :
    view (I.dag c) (I.number c (I.origin c i)) = I.sourceGroup c i := by
  ext x
  constructor
  · intro hx
    rcases I.incoming c hx with ⟨⟨j,k⟩,h,rfl⟩|⟨u,h,rfl⟩
    · have he : j = i := Sum.inl.inj h
      subst j
      exact mem_image_of_mem _ (mem_univ k)
    cases h
  intro hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  rw [sees_source,I.src]

lemma view_bus (j : Fin I.bc) :
    view (I.dag c) (I.number c (I.bus c j)) = {e (I.dag c) (I.arc c (.encode j))} := by
  ext x
  constructor
  · intro hx
    rcases I.incoming c hx with ⟨a,h,_⟩|⟨u,h,rfl⟩
    · cases h
    cases h
    exact mem_singleton_self _
  intro hx
  rw [mem_singleton] at hx
  rw [hx,sees_edge,I.arc_tip]

lemma view_side (i : Fin n) (p : I.demands) (k : Fin (I.w i*c)) (hi : i ∈ p.val.2) :
    view (I.dag c) (I.number c (I.relay c ⟨i,some p,k⟩)) =
      {e (I.dag c) (I.arc c (.side i p k hi))} := by
  ext x
  constructor
  · intro hx
    rcases I.incoming c hx with ⟨a,h,_⟩|⟨u,h,rfl⟩
    · cases h
    cases h
    exact mem_singleton_self _
  intro hx
  rw [mem_singleton] at hx
  rw [hx,sees_edge,I.arc_tip]

lemma sees_sink (p : I.demands) : ∀ x ∈ view (I.dag c) (I.number c (I.sink c p)),
    (∃ j, x = e (I.dag c) (I.arc c (.fan j p))) ∨
    (∃ i k hi, x = e (I.dag c) (I.arc c (.deliver i p k hi))) := by
  intro x hx
  rcases I.incoming c hx with ⟨a,h,_⟩|⟨u,h,rfl⟩
  · cases h
  cases h with
  | fan j => exact .inl ⟨j,rfl⟩
  | deliver i _ k hi => exact .inr ⟨i,k,hi,rfl⟩

end IC

open Lean in
run_cmd do
  for n in #[``IC.sourceGroup_subset, ``IC.sourceGroup_card, ``IC.sourceGroup_disjoint, ``IC.broadcastGroup_subset, ``IC.broadcastGroup_card, ``IC.view_origin, ``IC.view_bus, ``IC.view_side, ``IC.sees_sink] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
