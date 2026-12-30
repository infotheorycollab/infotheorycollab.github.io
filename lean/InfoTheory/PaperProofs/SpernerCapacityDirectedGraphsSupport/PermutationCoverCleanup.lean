import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverStages

/-! Deterministic cleanup for the bounded-degree end of a permutation schedule. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private def arcTouches {V : Type*} (a : V × V) (v : V) : Prop := a.1 = v ∨ a.2 = v

private def arcsIntersect {V : Type*} (a b : V × V) : Prop := arcTouches b a.1 ∨ arcTouches b a.2

private theorem arcsIntersect_comm {V : Type*} (a b : V × V) : arcsIntersect a b ↔ arcsIntersect b a := by
  unfold arcsIntersect arcTouches
  constructor <;> rintro ((h | h) | (h | h))
  all_goals first
    | exact Or.inl (Or.inl h.symm)
    | exact Or.inr (Or.inl h.symm)
    | exact Or.inl (Or.inr h.symm)
    | exact Or.inr (Or.inr h.symm)

/-- Color the directed pairs so each color class has disjoint vertex supports. -/
private theorem greedyDemandColor {V : Type*} (S : Finset (V × V)) (d : ℕ)
    (hDeg : ∀ v, (S.filter (fun a => arcTouches a v)).card ≤ d) :
    ∃ c : V × V → Fin (2 * d + 1), ∀ a ∈ S, ∀ b ∈ S, arcsIntersect a b → c a = c b → a = b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha ih =>
    have hS (v : V) : (S.filter (fun b => arcTouches b v)).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hDeg v)
    obtain ⟨c, hc⟩ := ih hS
    let N := S.filter (fun b => arcsIntersect a b)
    have hN : N.card ≤ 2 * d := by
      have hEq : N = S.filter (fun b => arcTouches b a.1) ∪ S.filter (fun b => arcTouches b a.2) := by
        ext b
        unfold N
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact and_or_left
      rw [hEq, two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hS a.1) (hS a.2))
    have hcolors : (N.image c).card < (Finset.univ : Finset (Fin (2 * d + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_image_le.trans hN) (by omega)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcolors
    let c' := Function.update c a j
    have hNew : ∀ b ∈ S, arcsIntersect a b → c' a ≠ c' b := by
      intro b hb hab
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hn : b ∈ N := Finset.mem_filter.mpr ⟨hb, hab⟩
      have hjb : c b ≠ j := fun h => hj (Finset.mem_image.mpr ⟨b, hn, h⟩)
      simpa [c', Function.update_of_ne hba] using hjb.symm
    refine ⟨c', ?_⟩
    intro x hx y hy hxy heq
    rcases Finset.mem_insert.mp hx with hx' | hx
    · subst x
      rcases Finset.mem_insert.mp hy with hy' | hy
      · exact hy'.symm
      · exact (hNew _ hy hxy heq).elim
    · rcases Finset.mem_insert.mp hy with hy' | hy
      · subst y
        exact (hNew _ hx ((arcsIntersect_comm _ _).mp hxy) heq.symm).elim
      · have hx' : x ≠ a := fun h => ha (h ▸ hx)
        have hy' : y ≠ a := fun h => ha (h ▸ hy)
        exact hc x hx y hy hxy (by simpa [c', Function.update_of_ne hx', Function.update_of_ne hy'] using heq)

/-- One permutation covers every directed demand in a matching, by swapping the
endpoints of precisely those pairs directed the wrong way in the tournament. -/
private theorem singleMatching_permCover {V : Type*} (T : DiGraph V) (hT : IsTournament T)
    (S : Finset (V × V)) (hloop : ∀ a ∈ S, a.1 ≠ a.2)
    (hmatch : ∀ a ∈ S, ∀ b ∈ S, arcsIntersect a b → a = b) :
    ∃ π : Equiv.Perm V, (∀ a ∈ S, T.edge (π a.1) (π a.2)) ∧
      ∀ v, (∀ a ∈ S, ¬ arcTouches a v) → π v = v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp, fun _ _ => rfl⟩
  | @insert a S ha ih =>
    obtain ⟨π, hπ, hFix⟩ := ih (fun b hb => hloop b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc => hmatch b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
    have ha1 : ∀ b ∈ S, ¬ arcTouches b a.1 := fun b hb h =>
      ha ((hmatch a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) (Or.inl h)).symm ▸ hb)
    have ha2 : ∀ b ∈ S, ¬ arcTouches b a.2 := fun b hb h =>
      ha ((hmatch a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) (Or.inr h)).symm ▸ hb)
    have hf1 := hFix a.1 ha1
    have hf2 := hFix a.2 ha2
    by_cases h : T.edge a.1 a.2
    · refine ⟨π, ?_, fun v hv => hFix v (fun b hb => hv b (Finset.mem_insert_of_mem hb))⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rwa [hf1, hf2]
      · exact hπ b hb
    · let ψ := (Equiv.swap a.1 a.2).trans π
      refine ⟨ψ, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with hba | hb
        · subst b
          have hrev := (hT.2 _ _ (hloop a (Finset.mem_insert_self _ _))).resolve_left h
          simpa [ψ, hf1, hf2] using hrev
        · obtain ⟨h11, h21⟩ := not_or.mp (ha1 b hb)
          obtain ⟨h12, h22⟩ := not_or.mp (ha2 b hb)
          simpa [ψ, Equiv.swap_apply_of_ne_of_ne h11 h12, Equiv.swap_apply_of_ne_of_ne h21 h22] using hπ b hb
      · intro v hv
        obtain ⟨hv1, hv2⟩ := not_or.mp (hv a (Finset.mem_insert_self _ _))
        have hv' := hFix v (fun b hb => hv b (Finset.mem_insert_of_mem hb))
        simpa [ψ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hv1) (Ne.symm hv2)] using hv'

/-- A bounded-degree demand graph has a cover with at most `2d+1` permutations.
This supplies a deterministic final cleanup for the degree-reduction stages. -/
theorem permutationCover_boundedDemandDegree {V : Type*} [Fintype V] (T H : DiGraph V)
    (hT : IsTournament T) {d : ℕ} (hDeg : ∀ v, demandIncidentDegree H v ≤ d) :
    ∃ π : Fin (2 * d + 1) → Equiv.Perm V, PermCoversDemand T H (2 * d + 1) π := by
  let S := Finset.univ.filter (fun a : V × V => H.edge a.1 a.2)
  have hCount (v : V) : (S.filter (fun a => arcTouches a v)).card ≤ d := by
    let out := Finset.univ.filter (H.edge v)
    let ins := Finset.univ.filter (fun u => H.edge u v)
    have hCov : S.filter (fun a => arcTouches a v) ⊆ out.image (Prod.mk v) ∪ ins.image (fun u => (u, v)) := by
      rintro ⟨x, y⟩ ha
      obtain ⟨hEdge, ht⟩ := Finset.mem_filter.mp ha
      have hE := (Finset.mem_filter.mp hEdge).2
      rcases ht with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩)
    exact (Finset.card_le_card hCov).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (hDeg v)))
  obtain ⟨c, hc⟩ := greedyDemandColor S d hCount
  have hMatch (i : Fin (2 * d + 1)) := singleMatching_permCover T hT (S.filter (fun a => c a = i))
    (fun a ha => fun h => H.irrefl _ (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2))
    (fun a ha b hb h => hc a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
  choose π hπ using hMatch
  refine ⟨π, ?_⟩
  intro u v huv
  let a : V × V := (u, v)
  refine ⟨c a, (hπ (c a)).1 a ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
