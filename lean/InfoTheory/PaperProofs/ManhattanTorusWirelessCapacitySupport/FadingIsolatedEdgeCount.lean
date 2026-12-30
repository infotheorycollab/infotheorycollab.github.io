import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingLeafPolicy
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw

/-! Each isolated edge accounts for two degree-one endpoints. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def fadingIsolatedEdgeEndpoint (v : V) : Prop := G.degree v = 1 ∧ (adjacentLeaves G v).Nonempty

open Classical in
theorem fadingIsolatedEdgeEndpoints_card :
    (Finset.univ.filter (fadingIsolatedEdgeEndpoint G)).card = 2*(fadingIsolatedEdges G).card := by
  classical
  let swap := (Equiv.prodComm V V).toEmbedding
  let oriented := fadingIsolatedEdges G ∪ (fadingIsolatedEdges G).map swap
  have horiented (u v : V) : (u,v) ∈ oriented ↔ G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 1 := by
    simp only [oriented, Finset.mem_union, fadingIsolatedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h, h₁, h₂⟩ | h)
      · exact ⟨h,h₁,h₂⟩
      · obtain ⟨⟨x,y⟩, hx, he⟩ := Finset.mem_map.mp h
        change (y,x) = (u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨_, h, h₁, h₂⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨h.symm,h₂,h₁⟩
    · rintro ⟨h,h₁,h₂⟩
      rcases lt_or_gt_of_ne h.ne with hu | hv
      · exact Or.inl ⟨hu,h,h₁,h₂⟩
      · exact Or.inr (Finset.mem_map.mpr ⟨(v,u), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv, h.symm, h₂,h₁⟩, rfl⟩)
  have hdisjoint : Disjoint (fadingIsolatedEdges G) ((fadingIsolatedEdges G).map swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ hu hv
    obtain ⟨⟨x,y⟩, hx, he⟩ := Finset.mem_map.mp hv
    change (y,x) = (u,v) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ((Finset.mem_filter.mp hu).2.1).asymm (Finset.mem_filter.mp hx).2.1
  have hprojection : oriented.image (fun uv : V × V => uv.1) = Finset.univ.filter (fadingIsolatedEdgeEndpoint G) := by
    ext v
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x,y⟩, hx, rfl⟩
      obtain ⟨h,h₁,h₂⟩ := (horiented x y).mp hx
      exact ⟨Finset.mem_univ _, h₁, ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,h₂⟩⟩⟩
    · rintro ⟨_, hd, ⟨w, hw⟩⟩
      obtain ⟨h,hd'⟩ := Finset.mem_filter.mp hw
      exact ⟨(v,w), (horiented v w).mpr ⟨(G.mem_neighborFinset _ _).mp h,hd,hd'⟩,rfl⟩
  have hinj : Set.InjOn (fun uv : V × V => uv.1) (↑oriented : Set (V × V)) := by
    rintro ⟨u,v⟩ hu ⟨w,x⟩ hw he
    change u = w at he
    subst w
    have huv := (horiented u v).mp hu
    have hux := (horiented u x).mp hw
    obtain ⟨z, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp huv.2.1
    exact Prod.ext rfl ((huniq v huv.1).trans (huniq x hux.1).symm)
  rw [← hprojection, Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisjoint, Finset.card_map]
  omega

open Lean Elab Command in
run_cmd do
  let n := ``fadingIsolatedEdgeEndpoints_card
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
