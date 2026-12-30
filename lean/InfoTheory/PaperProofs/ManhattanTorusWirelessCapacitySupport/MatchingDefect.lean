import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CycleParity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Unmatched-vertex charges for collision-free schedules in finite graphs. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

private def OrientedMatching.unmatched (S : OrientedMatching G) : Finset V :=
  Finset.univ \ (S.senders ∪ S.receivers)

private theorem OrientedMatching.unmatched_card (S : OrientedMatching G) :
    S.unmatched.card + 2*S.senders.card = Fintype.card V := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S.senders ∪ S.receivers))
  rw [Finset.card_union_of_disjoint S.disjoint, ← S.card_receivers, Finset.card_univ] at h
  unfold OrientedMatching.unmatched
  omega

private theorem OrientedMatching.neighbor_of_matched (S : OrientedMatching G) {v : V}
    (hv : v ∈ S.senders ∪ S.receivers) :
    ∃ w ∈ S.senders ∪ S.receivers, G.Adj v w := by
  rcases Finset.mem_union.mp hv with hv | hv
  · exact ⟨_, Finset.mem_union_right _ (S.partner ⟨v, hv⟩).property, S.adjacent ⟨v, hv⟩⟩
  · let s := S.partner.symm ⟨v, hv⟩
    refine ⟨s.val, Finset.mem_union_left _ s.property, ?_⟩
    have h := (S.adjacent s).symm
    rw [show S.partner s = ⟨v, hv⟩ from S.partner.apply_symm_apply _] at h
    exact h

/-- The leaves whose unique neighbor is the specified vertex. -/
def adjacentLeaves (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => G.degree u = 1

private theorem leaf_neighbor_unique {u v w : V} (hu : G.degree u = 1)
    (hv : G.Adj u v) (hw : G.Adj u w) : v = w := by
  obtain ⟨x, hx, huniq⟩ := (degree_eq_one_iff_existsUnique_adj.mp hu)
  exact (huniq v hv).trans (huniq w hw).symm

private theorem matched_leaves_card_le_one (S : OrientedMatching G) (v : V) :
    (adjacentLeaves G v ∩ (S.senders ∪ S.receivers)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  obtain ⟨haL, haM⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbL, hbM⟩ := Finset.mem_inter.mp hb
  have hav := ((G.mem_neighborFinset v a).mp (Finset.mem_filter.mp haL).1).symm
  have hbv := ((G.mem_neighborFinset v b).mp (Finset.mem_filter.mp hbL).1).symm
  have ha1 := (Finset.mem_filter.mp haL).2
  have hb1 := (Finset.mem_filter.mp hbL).2
  have partner_leaves {u : V} (hu : u ∈ S.senders ∪ S.receivers)
      (hu1 : G.degree u = 1) (huv : G.Adj u v) :
      (∃ hs : u ∈ S.senders, (S.partner ⟨u, hs⟩).val = v) ∨
        (∃ hr : u ∈ S.receivers, (S.partner.symm ⟨u, hr⟩).val = v) := by
    rcases Finset.mem_union.mp hu with ht | hr
    · exact Or.inl ⟨ht, leaf_neighbor_unique hu1 (S.adjacent ⟨u, ht⟩) huv⟩
    · let s := S.partner.symm ⟨u, hr⟩
      have h := (S.adjacent s).symm
      rw [show S.partner s = ⟨u, hr⟩ from S.partner.apply_symm_apply _] at h
      exact Or.inr ⟨hr, leaf_neighbor_unique hu1 h huv⟩
  rcases partner_leaves haM ha1 hav with ⟨ha, hva⟩ | ⟨ha, hva⟩ <;>
    rcases partner_leaves hbM hb1 hbv with ⟨hb, hvb⟩ | ⟨hb, hvb⟩
  · have hpair : S.partner ⟨a, ha⟩ = S.partner ⟨b, hb⟩ :=
      Subtype.ext (hva.trans hvb.symm)
    exact congrArg (fun u : {u // u ∈ S.senders} => u.val) (S.partner.injective hpair)
  · have hvT : v ∈ S.senders := hvb ▸ (S.partner.symm ⟨b, hb⟩).property
    have hvR : v ∈ S.receivers := hva ▸ (S.partner ⟨a, ha⟩).property
    exact False.elim (Finset.disjoint_left.mp S.disjoint hvT hvR)
  · have hvT : v ∈ S.senders := hva ▸ (S.partner.symm ⟨a, ha⟩).property
    have hvR : v ∈ S.receivers := hvb ▸ (S.partner ⟨b, hb⟩).property
    exact False.elim (Finset.disjoint_left.mp S.disjoint hvT hvR)
  · have hpair : S.partner.symm ⟨a, ha⟩ = S.partner.symm ⟨b, hb⟩ :=
      Subtype.ext (hva.trans hvb.symm)
    exact congrArg (fun u : {u // u ∈ S.receivers} => u.val) (S.partner.symm.injective hpair)

/-- All degree-zero vertices of the graph. -/
def isolatedVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => G.degree v = 0

private def leafCharge (S : OrientedMatching G) (v : V) : Finset V :=
  if 2 ≤ (adjacentLeaves G v).card then adjacentLeaves G v ∩ S.unmatched else ∅

private theorem leafCharge_card_ge (S : OrientedMatching G) (v : V) :
    (adjacentLeaves G v).card - 1 ≤ (leafCharge S v).card := by
  by_cases hv : 2 ≤ (adjacentLeaves G v).card
  · rw [leafCharge, if_pos hv]
    have hsub : adjacentLeaves G v ∩ (S.senders ∪ S.receivers) ⊆ adjacentLeaves G v :=
      Finset.inter_subset_left
    have hh := Finset.card_sdiff_add_card_eq_card hsub
    have heq : adjacentLeaves G v \ (adjacentLeaves G v ∩ (S.senders ∪ S.receivers)) =
        adjacentLeaves G v ∩ S.unmatched := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_inter, OrientedMatching.unmatched,
        Finset.mem_univ, true_and]
      tauto
    rw [heq] at hh
    have hm := matched_leaves_card_le_one S v
    omega
  · rw [leafCharge, if_neg hv, Finset.card_empty]
    omega

private theorem leafCharge_spec (S : OrientedMatching G) {v u : V}
    (h : u ∈ leafCharge S v) :
    G.Adj v u ∧ G.degree u = 1 ∧ 2 ≤ (adjacentLeaves G v).card ∧ u ∈ S.unmatched := by
  unfold leafCharge at h
  split at h
  next hv =>
    obtain ⟨hl, hm⟩ := Finset.mem_inter.mp h
    exact ⟨(G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hl).1,
      (Finset.mem_filter.mp hl).2, hv, hm⟩
  next => simp at h

private def componentCharge (S : OrientedMatching G) (c : G.ConnectedComponent) : Finset V :=
  S.unmatched.filter fun v => v ∈ c.supp

private theorem componentCharge_spec (S : OrientedMatching G) {c : G.ConnectedComponent}
    {v : V} (hv : v ∈ componentCharge S c) : v ∈ S.unmatched ∧ v ∈ c.supp :=
  Finset.mem_filter.mp hv

private def imageVertex {W : Type*} {H : SimpleGraph W} {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) : W ↪ V :=
  ⟨fun i => (e i).val, fun _ _ hh => e.injective (Subtype.ext hh)⟩

private theorem imageVertex_adj {W : Type*} {H : SimpleGraph W} {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) {i j : W} :
    G.Adj (imageVertex e i) (imageVertex e j) ↔ H.Adj i j :=
  e.map_adj_iff

private theorem imageVertex_surj {W : Type*} {H : SimpleGraph W} {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) {v : V} (hv : v ∈ c.supp) :
    ∃ i, imageVertex e i = v :=
  ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩

private theorem neighborFinset_eq_map {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) (i : W) :
    G.neighborFinset (imageVertex e i) = (H.neighborFinset i).map (imageVertex e) := by
  ext v
  rw [mem_neighborFinset, Finset.mem_map]
  constructor
  · intro hav
    have hv := (c.mem_supp_congr_adj hav).mp (e i).property
    obtain ⟨j, rfl⟩ := imageVertex_surj e hv
    exact ⟨j, (H.mem_neighborFinset i j).mpr ((imageVertex_adj e).mp hav), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact (imageVertex_adj e).mpr ((H.mem_neighborFinset i j).mp hj)

private theorem degree_eq_image {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) (i : W) :
    G.degree (imageVertex e i) = H.degree i := by
  change (G.neighborFinset (imageVertex e i)).card = (H.neighborFinset i).card
  rw [neighborFinset_eq_map e, Finset.card_map]

private theorem leaf_count_eq_image {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) (i : W) :
    (adjacentLeaves G (imageVertex e i)).card = (adjacentLeaves H i).card := by
  have h : adjacentLeaves G (imageVertex e i) = (adjacentLeaves H i).map (imageVertex e) := by
    ext v
    simp only [adjacentLeaves, neighborFinset_eq_map e, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hd⟩
      exact ⟨j, ⟨hj, degree_eq_image e j ▸ hd⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hd⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, (degree_eq_image e j).trans hd⟩
  rw [h, Finset.card_map]

private def localVerticesEquiv {W : Type*} [Fintype W] {H : SimpleGraph W}
    {c : G.ConnectedComponent} (e : H ≃g G.induce c.supp) (A : Finset V) :
    {i // i ∈ Finset.univ.filter (fun i => imageVertex e i ∈ A)} ≃
      {v : {v // v ∈ A} // v.val ∈ c.supp} where
  toFun i := ⟨⟨imageVertex e i.val, (Finset.mem_filter.mp i.property).2⟩, (e i.val).property⟩
  invFun v := ⟨e.symm ⟨v.val.val, v.property⟩, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have he : imageVertex e (e.symm ⟨v.val.val, v.property⟩) = v.val.val :=
      congrArg Subtype.val (e.apply_symm_apply _)
    rw [he]
    exact v.val.property⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change imageVertex e (e.symm ⟨v.val.val, v.property⟩) = v.val.val
    exact congrArg (fun z : c.supp => z.val) (e.apply_symm_apply ⟨v.val.val, v.property⟩)

private def componentPartners (S : OrientedMatching G) (c : G.ConnectedComponent) :
    {v : {v // v ∈ S.senders} // v.val ∈ c.supp} ≃
      {v : {v // v ∈ S.receivers} // v.val ∈ c.supp} :=
  S.partner.subtypeEquiv (p := fun v => v.val ∈ c.supp) (q := fun v => v.val ∈ c.supp)
    fun v => c.mem_supp_congr_adj (S.adjacent v)

private def componentMatching {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {c : G.ConnectedComponent} (S : OrientedMatching G)
    (e : H ≃g G.induce c.supp) : OrientedMatching H := by
  let ts := localVerticesEquiv e S.senders
  let rs := localVerticesEquiv e S.receivers
  let p := componentPartners S c
  refine {
    senders := Finset.univ.filter (fun i => imageVertex e i ∈ S.senders)
    receivers := Finset.univ.filter (fun i => imageVertex e i ∈ S.receivers)
    disjoint := ?_
    partner := ts.trans (p.trans rs.symm)
    adjacent := ?_ }
  · rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp S.disjoint (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  · intro i
    let v := p (ts i)
    have hv : imageVertex e (rs.symm v).val = v.val.val :=
      congrArg (fun z : c.supp => z.val) (e.apply_symm_apply ⟨v.val.val, v.property⟩)
    change H.Adj i.val (rs.symm v).val
    apply (imageVertex_adj e).mp
    rw [hv]
    exact S.adjacent (ts i).val

private theorem componentMatching_collisionFree {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {c : G.ConnectedComponent} (S : OrientedMatching G)
    (e : H ≃g G.induce c.supp) (hS : S.CollisionFree) :
    (componentMatching S e).CollisionFree := by
  intro i j hij
  let rs := localVerticesEquiv e S.receivers
  let ts := localVerticesEquiv e S.senders
  change rs.symm (componentPartners S c (ts i)) = j
  apply rs.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact hS (ts i).val (rs j).val ((imageVertex_adj e).mpr hij)

private theorem componentCharge_card_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {c : G.ConnectedComponent} (S : OrientedMatching G)
    (e : H ≃g G.induce c.supp) :
    (componentCharge S c).card = (componentMatching S e).unmatched.card := by
  have hmem (i) : i ∈ (componentMatching S e).unmatched ↔ imageVertex e i ∈ S.unmatched := by
    change i ∈ Finset.univ \ ((Finset.univ.filter fun j => imageVertex e j ∈ S.senders) ∪
      Finset.univ.filter (fun j => imageVertex e j ∈ S.receivers)) ↔ _
    simp [OrientedMatching.unmatched]
  have heq : componentCharge S c = (componentMatching S e).unmatched.map (imageVertex e) := by
    ext v
    rw [componentCharge, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hv, hc⟩
      obtain ⟨i, rfl⟩ := imageVertex_surj e hc
      exact ⟨i, (hmem i).mpr hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hmem i).mp hi, (e i).property⟩
  rw [heq, Finset.card_map]

/-- The connected components whose induced graphs are isomorphic to H. -/
noncomputable def shapeComponents {W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) : Finset G.ConnectedComponent := by
  classical
  exact Finset.univ.filter fun c => Nonempty (H ≃g G.induce c.supp)

private theorem mem_shapeComponents {W : Type*} {H : SimpleGraph W}
    {c : G.ConnectedComponent} :
    c ∈ shapeComponents G H ↔ Nonempty (H ≃g G.induce c.supp) := by
  classical
  unfold shapeComponents
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private theorem pathCharge_card_ge (S : OrientedMatching G) {c : G.ConnectedComponent}
    (hc : c ∈ shapeComponents G (pathGraph 5)) :
    1 ≤ (componentCharge S c).card := by
  obtain ⟨e⟩ := mem_shapeComponents.mp hc
  rw [componentCharge_card_eq S e]
  have h := (componentMatching S e).unmatched_card
  rw [Fintype.card_fin] at h
  omega

private theorem cycleCharge_card_ge (S : OrientedMatching G) (hS : S.CollisionFree)
    {c : G.ConnectedComponent} (hc : c ∈ shapeComponents G (cycleGraph 6)) :
    2 ≤ (componentCharge S c).card := by
  obtain ⟨e⟩ := mem_shapeComponents.mp hc
  rw [componentCharge_card_eq S e]
  have h := (componentMatching S e).unmatched_card
  rw [Fintype.card_fin] at h
  have ha := cycle_collision_free_card_le (k := 1) (by decide)
    (componentMatching S e) (componentMatching_collisionFree S e hS)
  omega

private theorem pathShapeFacts :
    ∀ i : Fin 5, 0 < (pathGraph 5).degree i ∧ (adjacentLeaves (pathGraph 5) i).card ≤ 1 := by
  decide

private theorem cycleShapeFacts :
    ∀ i : Fin 6, 0 < (cycleGraph 6).degree i ∧ (adjacentLeaves (cycleGraph 6) i).card ≤ 1 := by
  decide

private theorem degree_and_leaf_of_shape {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : G.ConnectedComponent}
    (e : H ≃g G.induce c.supp) (hH : ∀ i, 0 < H.degree i ∧ (adjacentLeaves H i).card ≤ 1)
    {v : V} (hv : v ∈ c.supp) :
    0 < G.degree v ∧ (adjacentLeaves G v).card ≤ 1 := by
  obtain ⟨i, rfl⟩ := imageVertex_surj e hv
  rw [degree_eq_image e, leaf_count_eq_image e]
  exact hH i

private theorem shapeComponents_disjoint :
    Disjoint (shapeComponents G (pathGraph 5)) (shapeComponents G (cycleGraph 6)) := by
  classical
  rw [Finset.disjoint_left]
  intro c hp hc
  obtain ⟨ep⟩ := mem_shapeComponents.mp hp
  obtain ⟨ec⟩ := mem_shapeComponents.mp hc
  have h := Fintype.card_congr (ep.toEquiv.trans ec.toEquiv.symm)
  simp only [Fintype.card_fin] at h
  omega

/-- Isolated vertices, the excess leaves at each center, the five-vertex
path components, and the six-cycle components charge disjoint unmatched
vertices. The inequality is in doubled form with natural cardinalities. -/
theorem collision_matching_defect (S : OrientedMatching G) (hS : S.CollisionFree) :
    (isolatedVertices G).card + (∑ v, ((adjacentLeaves G v).card - 1)) +
      (shapeComponents G (pathGraph 5)).card + 2*(shapeComponents G (cycleGraph 6)).card +
      2*S.senders.card ≤ Fintype.card V := by
  classical
  let I := isolatedVertices G
  let P := shapeComponents G (pathGraph 5)
  let C := shapeComponents G (cycleGraph 6)
  let L := Finset.univ.biUnion (leafCharge S)
  let K := (P ∪ C).biUnion (componentCharge S)
  have hI (v) (hv : v ∈ I) : G.degree v = 0 := (Finset.mem_filter.mp hv).2
  have hK (c) (hc : c ∈ P ∪ C) (v) (hv : v ∈ c.supp) :
      0 < G.degree v ∧ (adjacentLeaves G v).card ≤ 1 := by
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨e⟩ := mem_shapeComponents.mp hc
      exact degree_and_leaf_of_shape e pathShapeFacts hv
    · obtain ⟨e⟩ := mem_shapeComponents.mp hc
      exact degree_and_leaf_of_shape e cycleShapeFacts hv
  have hI_sub : I ⊆ S.unmatched := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    obtain ⟨w, _, hw⟩ := S.neighbor_of_matched hm
    exact (Nat.ne_of_gt hw.degree_pos_left) (hI v hv)
  have hL_sub : L ⊆ S.unmatched := by
    intro v hv
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
    exact (leafCharge_spec S hu).2.2.2
  have hK_sub : K ⊆ S.unmatched := by
    intro v hv
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hv
    exact (componentCharge_spec S hc).1
  have hIL : Disjoint I L := by
    rw [Finset.disjoint_left]
    intro v hi hl
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hl
    have hz := hI v hi
    have hone := (leafCharge_spec S hu).2.1
    omega
  have hIK : Disjoint I K := by
    rw [Finset.disjoint_left]
    intro v hi hk
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp hk
    exact (Nat.ne_of_gt (hK c hc v (componentCharge_spec S hv).2).1) (hI v hi)
  have hLK : Disjoint L K := by
    rw [Finset.disjoint_left]
    intro v hl hk
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨huv, _, hexcess, _⟩ := leafCharge_spec S hu
    have husupp := (c.mem_supp_congr_adj huv).mpr (componentCharge_spec S hv).2
    have h := (hK c hc u husupp).2
    omega
  have hLeafSum : L.card = ∑ v, (leafCharge S v).card := by
    apply Finset.card_biUnion
    intro u _ w _ huw
    change Disjoint (leafCharge S u) (leafCharge S w)
    rw [Finset.disjoint_left]
    intro v hvu hvw
    obtain ⟨huv, h1, _, _⟩ := leafCharge_spec S hvu
    obtain ⟨hwv, _, _, _⟩ := leafCharge_spec S hvw
    exact huw (leaf_neighbor_unique h1 huv.symm hwv.symm)
  have hCompSum : K.card = ∑ c ∈ P ∪ C, (componentCharge S c).card := by
    apply Finset.card_biUnion
    intro a _ b _ hab
    change Disjoint (componentCharge S a) (componentCharge S b)
    rw [Finset.disjoint_left]
    intro v ha hb
    have ha' := (a.mem_supp_iff v).mp (componentCharge_spec S ha).2
    have hb' := (b.mem_supp_iff v).mp (componentCharge_spec S hb).2
    exact hab (ha'.symm.trans hb')
  have hLeaf : (∑ v, ((adjacentLeaves G v).card - 1)) ≤ L.card := by
    rw [hLeafSum]
    exact Finset.sum_le_sum fun v _ => leafCharge_card_ge S v
  have hP : P.card ≤ ∑ c ∈ P, (componentCharge S c).card := by
    calc
      P.card = ∑ _c ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ hc => pathCharge_card_ge S hc
  have hC : 2*C.card ≤ ∑ c ∈ C, (componentCharge S c).card := by
    calc
      2*C.card = ∑ _c ∈ C, (2 : ℕ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun _ hc => cycleCharge_card_ge S hS hc
  have hComp : P.card + 2*C.card ≤ K.card := by
    rw [hCompSum, Finset.sum_union shapeComponents_disjoint]
    exact Nat.add_le_add hP hC
  have hComb : I.card + L.card + K.card ≤ S.unmatched.card := by
    have hs : (I ∪ L) ∪ K ⊆ S.unmatched :=
      Finset.union_subset (Finset.union_subset hI_sub hL_sub) hK_sub
    have h := Finset.card_mono hs
    rw [Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨hIK, hLK⟩),
      Finset.card_union_of_disjoint hIL] at h
    exact h
  have ht := S.unmatched_card
  change I.card + (∑ v, ((adjacentLeaves G v).card - 1)) + P.card + 2*C.card +
    2*S.senders.card ≤ Fintype.card V
  omega

open Lean Elab Command in
run_cmd do
  let n := ``collision_matching_defect
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
