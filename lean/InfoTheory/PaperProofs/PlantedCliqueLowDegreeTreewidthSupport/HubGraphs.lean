import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Treewidth
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Hubs

/-! Hub graphs: counting edges inside a vertex set, and the treewidth of hub graphs. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

/-- A graph all of whose edges meet a set `H` of at most `w` vertices has treewidth at most `w`
(bags `H` and `H ∪ {u}` for each `u ∉ H`, arranged along a path). -/
theorem hasTreewidth_of_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (H : Finset V) {w : ℕ} (hH : H.card ≤ w) (hcov : ∀ x y, G.Adj x y → x ∈ H ∨ y ∈ H) :
    HasTreewidthAtMost G w := by
  classical
  let m := Fintype.card {x // x ∉ H}
  let f : Fin m ≃ {x // x ∉ H} := (Fintype.equivFin _).symm
  let bag : Fin (m + 1) → Finset V := Fin.cases H (fun j => insert (f j).1 H)
  have hbag0 : bag 0 = H := rfl
  have hbagS : ∀ j : Fin m, bag j.succ = insert (f j).1 H := fun j => rfl
  have hH_sub : ∀ i x, x ∈ H → x ∈ bag i := by
    intro i x hx
    induction i using Fin.cases with
    | zero => exact hx
    | succ j => rw [hbagS]; exact mem_insert_of_mem hx
  have hnot : ∀ x (hx : x ∉ H) i, x ∈ bag i ↔ i = (f.symm ⟨x, hx⟩).succ := by
    intro x hx i
    induction i using Fin.cases with
    | zero =>
      simp only [hbag0, hx, false_iff]
      exact fun h => Fin.succ_ne_zero _ h.symm
    | succ j =>
      rw [hbagS, mem_insert, Fin.succ_inj]
      constructor
      · rintro (h | h)
        · rw [Equiv.eq_symm_apply]; exact Subtype.ext h.symm
        · exact (hx h).elim
      · intro h; left; rw [h]; simp
  refine ⟨Fin (m + 1), inferInstance, SimpleGraph.pathGraph (m + 1), bag,
    SimpleGraph.isTree_pathGraph_add_one m, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · exact ⟨0, hx⟩
    · exact ⟨_, (hnot x hx _).2 rfl⟩
  · intro x y hxy
    rcases hcov x y hxy with hx | hy
    · by_cases hy : y ∈ H
      · exact ⟨0, hx, hy⟩
      · exact ⟨_, hH_sub _ x hx, (hnot y hy _).2 rfl⟩
    · by_cases hx : x ∈ H
      · exact ⟨0, hx, hy⟩
      · exact ⟨_, (hnot x hx _).2 rfl, hH_sub _ y hy⟩
  · intro x
    by_cases hx : x ∈ H
    · have hs : {i | x ∈ bag i} = Set.univ := Set.eq_univ_of_forall fun i => hH_sub i x hx
      rw [hs]
      exact (SimpleGraph.induceUnivIso _).connected_iff.2
        (SimpleGraph.connected_pathGraph_add_one m)
    · set a := (f.symm ⟨x, hx⟩).succ
      have hs : {i | x ∈ bag i} = {a} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; exact hnot x hx i
      rw [hs]
      haveI : Nonempty ({a} : Set (Fin (m + 1))) := ⟨⟨a, rfl⟩⟩
      refine ⟨fun u v => ?_⟩
      have : u = v := Subtype.ext ((Set.mem_singleton_iff.1 u.2).trans
        (Set.mem_singleton_iff.1 v.2).symm)
      rw [this]
  · intro i
    induction i using Fin.cases with
    | zero => rw [hbag0]; omega
    | succ j => rw [hbagS]; exact (card_insert_le _ _).trans (by omega)

variable {n : ℕ}

/-- The potential edges with both endpoints in `S`. -/
noncomputable def edgesWithin (S : Finset (Fin n)) : Finset (Edge n) := by
  classical
  exact (univ : Finset (Edge n)).filter fun e => e.1.toFinset ⊆ S

theorem mem_edgesWithin {S : Finset (Fin n)} {e : Edge n} :
    e ∈ edgesWithin S ↔ e.1.toFinset ⊆ S := by
  classical
  simp [edgesWithin]

theorem edgesWithin_mono {S T : Finset (Fin n)} (h : S ⊆ T) : edgesWithin S ⊆ edgesWithin T :=
  fun _ he => (mem_edgesWithin.1 he).trans h |> mem_edgesWithin.2

/-- There are exactly `C(|S|,2)` potential edges inside `S`. -/
theorem card_edgesWithin (S : Finset (Fin n)) : (edgesWithin S).card = S.card.choose 2 := by
  classical
  rw [← card_powersetCard]
  refine card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
  · intro e he
    exact mem_powersetCard.2 ⟨mem_edgesWithin.1 he, Sym2.card_toFinset_of_not_isDiag _ e.2⟩
  · intro e _ e' _ h
    apply Subtype.ext
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]
  · intro T hT
    obtain ⟨hTS, hT2⟩ := mem_powersetCard.1 hT
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT2
    refine ⟨⟨s(x, y), fun h => hxy (Sym2.mk_isDiag_iff.1 h)⟩, ?_, ?_⟩
    · exact mem_edgesWithin.2 (by rw [Sym2.toFinset_mk_eq]; exact hTS)
    · exact Sym2.toFinset_mk_eq

/-- The potential edges inside `S` that meet `A`. -/
noncomputable def edgesTouching (S A : Finset (Fin n)) : Finset (Edge n) :=
  edgesWithin S \ edgesWithin (S \ A)

theorem mem_edgesTouching {S A : Finset (Fin n)} {e : Edge n} :
    e ∈ edgesTouching S A ↔ e.1.toFinset ⊆ S ∧ ∃ x ∈ e.1, x ∈ A := by
  classical
  rw [edgesTouching, mem_sdiff, mem_edgesWithin, mem_edgesWithin]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    push_neg at hc
    exact h2 fun x hx => mem_sdiff.2 ⟨h1 hx, hc x (Sym2.mem_toFinset.1 hx)⟩
  · rintro ⟨h1, x, hx, hxA⟩
    exact ⟨h1, fun h => (mem_sdiff.1 (h (Sym2.mem_toFinset.2 hx))).2 hxA⟩

/-- At most `m(t) = C(t,2) - C(t-w,2)` edges inside a `t`-set meet a set of at most `w` vertices. -/
theorem card_edgesTouching_le {S A : Finset (Fin n)} {w : ℕ} (hA : (A ∩ S).card ≤ w) :
    (edgesTouching S A).card ≤ hubEdgeCount S.card w := by
  classical
  have hsub : edgesWithin (S \ A) ⊆ edgesWithin S := edgesWithin_mono sdiff_subset
  rw [edgesTouching, card_sdiff_of_subset hsub, card_edgesWithin, card_edgesWithin, hubEdgeCount]
  have hcard : S.card - w ≤ (S \ A).card := by
    have := card_sdiff_add_card_inter S A
    rw [inter_comm] at this
    omega
  have := Nat.choose_le_choose 2 hcard
  omega

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
