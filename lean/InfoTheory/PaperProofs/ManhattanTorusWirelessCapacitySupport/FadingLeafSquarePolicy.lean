import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingLeafPolicy

/-! Simultaneous pendant-leaf transmissions and two links per isolated square. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An ordered square with its full cycle adjacency and no edge escaping
to another component of the ON graph. -/
structure FadingIsolatedSquare where
  vertex : Fin 4 ↪ V
  adjacent (i j : Fin 4) : G.Adj (vertex i) (vertex j) ↔ (cycleGraph 4).Adj i j
  closed (i : Fin 4) (v : V) : G.Adj (vertex i) v → ∃ j, vertex j = v

private def squareSend (i : Fin 2) : Fin 4 := ![0, 3] i
private def squareReceive (i : Fin 2) : Fin 4 := ![1, 2] i

private theorem squareRoles : ∀ i j : Fin 2, squareSend i ≠ squareReceive j := by decide
private theorem squareAdj : ∀ i : Fin 2, (cycleGraph 4).Adj (squareSend i) (squareReceive i) := by decide
private theorem squareUnique : ∀ i j : Fin 2, (cycleGraph 4).Adj (squareSend i) (squareReceive j) → i = j := by decide
private theorem squareTwoNeighbors : ∀ i : Fin 4,
    ∃ j k : Fin 4, j ≠ k ∧ (cycleGraph 4).Adj i j ∧ (cycleGraph 4).Adj i k := by decide

private theorem squareNoLeaf (S : FadingIsolatedSquare G) (i : Fin 4) : G.degree (S.vertex i) ≠ 1 := by
  intro h
  obtain ⟨j, k, hjk, hj, hk⟩ := squareTwoNeighbors i
  obtain ⟨v, _, hv⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  exact hjk (S.vertex.injective ((hv _ ((S.adjacent i j).mpr hj)).trans
    (hv _ ((S.adjacent i k).mpr hk)).symm))

private theorem squareNoLeafReceiver (S : FadingIsolatedSquare G) (i : Fin 4) :
    ¬ fadingLeafReceiver G (S.vertex i) := by
  intro h
  obtain ⟨ha, hdeg⟩ := fadingLeafSource_adj_degree G h
  obtain ⟨j, he⟩ := S.closed i _ ha.symm
  exact squareNoLeaf G S j (he.symm ▸ hdeg)

open Classical in
/-- Each isolated square adds two parallel links to the pendant-leaf
schedule, with both selectors applied at once. -/
theorem fadingLeafSquare_card_le_matching {K : Type*} (live : Finset K)
    (square : {j // j ∈ live} → FadingIsolatedSquare G)
    (hdisjoint : ∀ j k, j ≠ k → ∀ a b, (square j).vertex a ≠ (square k).vertex b) :
    (Finset.univ.filter (fadingLeafReceiver G)).card + 2*live.card ≤ collisionMatchingNumber G := by
  classical
  let I := V ⊕ ({j // j ∈ live} × Fin 2)
  let active : Finset I := (Finset.univ.filter (fadingLeafReceiver G)).disjSum Finset.univ
  let send : I → V := Sum.elim (fadingLeafSource G) (fun s => (square s.1).vertex (squareSend s.2))
  let receive : I → V := Sum.elim id (fun s => (square s.1).vertex (squareReceive s.2))
  have hLeaf (v : V) (hv : Sum.inl v ∈ active) : fadingLeafReceiver G v := by
    change Sum.inl v ∈ (Finset.univ.filter (fadingLeafReceiver G)).disjSum
      (Finset.univ : Finset ({j // j ∈ live} × Fin 2)) at hv
    exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hv)).2
  have hadj : ∀ i ∈ active, G.Adj (send i) (receive i) := by
    rintro (v | ⟨s, i⟩) hv
    · exact (fadingLeafSource_adj_degree G (hLeaf v hv)).1
    · exact ((square s).adjacent _ _).mpr (squareAdj i)
  have hroles : ∀ i ∈ active, ∀ j ∈ active, send i ≠ receive j := by
    rintro (u | ⟨s, i⟩) hu (v | ⟨t, j⟩) hv he
    · exact fadingLeafSource_ne_receiver G (hLeaf u hu) (hLeaf v hv) he
    · have hdeg := (fadingLeafSource_adj_degree G (hLeaf u hu)).2
      change fadingLeafSource G u = (square t).vertex (squareReceive j) at he
      exact squareNoLeaf G (square t) (squareReceive j) (he ▸ hdeg)
    · change (square s).vertex (squareSend i) = v at he
      exact squareNoLeafReceiver G (square s) (squareSend i) (he.symm ▸ hLeaf v hv)
    · by_cases hst : s = t
      · subst t
        exact squareRoles i j ((square s).vertex.injective he)
      · exact hdisjoint s t hst _ _ he
  have hinterfere : ∀ i ∈ active, ∀ j ∈ active, G.Adj (send i) (receive j) → i = j := by
    rintro (u | ⟨s, i⟩) hu (v | ⟨t, j⟩) hv ha
    · obtain ⟨huv, hdeg⟩ := fadingLeafSource_adj_degree G (hLeaf u hu)
      obtain ⟨w, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
      exact congrArg Sum.inl ((huniq _ huv).trans (huniq _ ha).symm)
    · obtain ⟨k, he⟩ := (square t).closed (squareReceive j) _ ha.symm
      have hdeg := (fadingLeafSource_adj_degree G (hLeaf u hu)).2
      exact (squareNoLeaf G (square t) k (he.symm ▸ hdeg)).elim
    · obtain ⟨k, he⟩ := (square s).closed (squareSend i) _ ha
      exact (squareNoLeafReceiver G (square s) k (he.symm ▸ hLeaf v hv)).elim
    · have hst : s = t := by
        by_contra hst
        obtain ⟨k, he⟩ := (square s).closed (squareSend i) _ ha
        exact hdisjoint s t hst _ _ he
      subst t
      obtain rfl := squareUnique _ _ (((square s).adjacent _ _).mp ha)
      rfl
  have h := collisionMatchingNumber_ge_of_active_links G active send receive hadj hroles hinterfere
  change ((Finset.univ.filter (fadingLeafReceiver G)).disjSum
    (Finset.univ : Finset ({j // j ∈ live} × Fin 2))).card ≤ _ at h
  rwa [Finset.card_disjSum, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Nat.mul_comm live.card 2] at h

open Lean Elab Command in
run_cmd do
  let n := ``fadingLeafSquare_card_le_matching
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
