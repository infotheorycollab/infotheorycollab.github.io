import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagView
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Bounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

lemma relay_step (hp : IsPolymatroid n h) {A B : Finset (Fin n)} {x : Fin n}
    (hb : ∀ i ∈ B, h (insert i A) = h A) (hx : h (insert x B) = h B) :
    h (insert x A) = h A := by
  have hu := add_determined hp A B hb
  have hi := enlarge hp (show B ⊆ A ∪ B from subset_union_right) hx
  exact le_antisymm ((hp.2.1 _ _ (insert_subset_insert x subset_union_left)).trans_eq
    (hi.trans hu)) (hp.2.1 _ _ (subset_insert ..))

open Finset Dag
namespace IC
variable {n : ℕ} (I : IC n) (c : ℕ)
variable {h : Finset (idx (I.dag c)) → ℝ}

def context (A : Finset (Fin n)) := I.broadcastGroup c ∪ A.biUnion (I.sourceGroup c)

lemma signal (ht : (system (I.dag c)).deterministic h)
    {u v : I.Node c} (a : I.Link c u v) :
    h (insert (e (I.dag c) (I.arc c a)) (view (I.dag c) (I.number c u))) =
      h (view (I.dag c) (I.number c u)) := by
  have ht' := ht (e (I.dag c) (I.arc c a)) (mem_compl.mpr (edge_label _ _))
  change h (insert _ (inputs _ _)) = h (inputs _ _) at ht'
  rw [inputs_edge,I.arc_tail] at ht'
  exact ht'

lemma sink_inputs (hp : IsPolymatroid _ h) (ht : (system (I.dag c)).deterministic h)
    (p : I.demands) :
    ∀ x ∈ view (I.dag c) (I.number c (I.sink c p)),
      h (insert x (I.context c p.val.2)) = h (I.context c p.val.2) := by
  intro x hx
  rcases I.sees_sink c p x hx with ⟨j,rfl⟩ | ⟨i,k,hi,rfl⟩
  · have hj := I.signal c ht (.fan j p)
    rw [I.view_bus] at hj
    exact enlarge hp (singleton_subset_iff.mpr (mem_union_left _
      (mem_image_of_mem _ (mem_univ j)))) hj
  · have hs := I.signal c ht (.side i p k hi)
    have he := I.signal c ht (.deliver i p k hi)
    rw [I.view_origin] at hs
    rw [I.view_side c i p k hi] at he
    refine relay_step hp ?_ he
    intro y hy
    rw [mem_singleton.mp hy]
    exact enlarge hp (fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hz⟩)) hs

theorem sink_poly (hp : IsPolymatroid _ h) (ht : (system (I.dag c)).deterministic h)
    (hd : (system (I.dag c)).decoded h) (p : I.demands) :
    h (I.context c (insert p.val.1 p.val.2)) = h (I.context c p.val.2) := by
  rw [show I.context c (insert p.val.1 p.val.2) =
      I.context c p.val.2 ∪ I.sourceGroup c p.val.1 by
        simp [context,union_left_comm,union_assoc,union_comm]]
  apply add_determined hp
  intro x hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  apply relay_step hp (I.sink_inputs c hp ht p)
  let v := I.number c (I.sink c p)
  let i := I.frag ⟨p.val.1,k⟩
  have hi : (I.dag c).dem v i = true := (I.dem c _ _).mpr (.ask p k)
  exact hd (s (I.dag c) i,view (I.dag c) v)
    (mem_image.mpr ⟨(v,i),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

theorem sink_decodes (hh : h ∈ (system (I.dag c)).outer)
    (hd : (system (I.dag c)).decoded h) (p : I.demands) :
    h (I.context c (insert p.val.1 p.val.2)) = h (I.context c p.val.2) :=
  I.sink_poly c ((system (I.dag c)).outer_poly hh) hh.2.2 hd p

end IC

open Lean in
run_cmd do
  for n in #[``relay_step, ``IC.signal, ``IC.sink_inputs, ``IC.sink_poly, ``IC.sink_decodes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
