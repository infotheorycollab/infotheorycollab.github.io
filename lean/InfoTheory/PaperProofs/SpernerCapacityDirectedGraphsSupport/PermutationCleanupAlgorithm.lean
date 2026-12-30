import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationDemandCover
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-! A finite greedy cleanup after the randomized stage reduces the degree. -/

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private def touches {n : ℕ} (arc : Fin n × Fin n) (v : Fin n) : Prop := arc.1 = v ∨ arc.2 = v

private def intersects {n : ℕ} (a b : Fin n × Fin n) : Prop := touches b a.1 ∨ touches b a.2

private instance {n : ℕ} (a : Fin n × Fin n) (v : Fin n) : Decidable (touches a v) :=
  inferInstanceAs (Decidable (a.1 = v ∨ a.2 = v))

private instance {n : ℕ} (a b : Fin n × Fin n) : Decidable (intersects a b) :=
  inferInstanceAs (Decidable (touches b a.1 ∨ touches b a.2))

private theorem intersects_symm {n : ℕ} {a b : Fin n × Fin n} (h : intersects a b) : intersects b a := by
  rcases h with ((h | h) | (h | h))
  · exact Or.inl (Or.inl h.symm)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl (Or.inr h.symm)
  · exact Or.inr (Or.inr h.symm)

/-- Greedily color demand arcs in a given list. Only colors on intersecting
arcs forbid a color for the next arc. -/
def demandCleanupColor {n : ℕ} (d : ℕ) : List (Fin n × Fin n) → (Fin n × Fin n) → Fin (2 * d + 1)
  | [] => fun _ => 0
  | a :: rest =>
    let color := demandCleanupColor d rest
    let available := (List.finRange (2 * d + 1)).find? fun j =>
      rest.all fun b => !(decide (intersects a b) && decide (color b = j))
    Function.update color a (available.getD 0)

/-- The greedy choice exists and separates any two distinct intersecting arcs. -/
theorem demandCleanupColor_correct {n : ℕ} (d : ℕ) (arcs : List (Fin n × Fin n))
    (hDistinct : arcs.Nodup) (hDegree : ∀ v, (arcs.toFinset.filter (fun a => touches a v)).card ≤ d) :
    ∀ a ∈ arcs, ∀ b ∈ arcs, intersects a b → demandCleanupColor d arcs a = demandCleanupColor d arcs b → a = b := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
    have hn := List.nodup_cons.mp hDistinct
    have hRest (v : Fin n) : (rest.toFinset.filter (fun b => touches b v)).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (by simp))).trans (hDegree v)
    let color := demandCleanupColor d rest
    let neighbors := rest.toFinset.filter (fun b => intersects a b)
    have hNeighbors : neighbors.card ≤ 2 * d := by
      have hSet : neighbors = rest.toFinset.filter (fun b => touches b a.1) ∪
          rest.toFinset.filter (fun b => touches b a.2) := by
        ext b
        unfold neighbors
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact and_or_left
      rw [hSet, two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hRest a.1) (hRest a.2))
    obtain ⟨j, _, hjFree⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (neighbors.image color).card < (Finset.univ : Finset (Fin (2 * d + 1))).card by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Finset.card_image_le.trans_lt (hNeighbors.trans_lt (by omega)))
    let ok (j : Fin (2 * d + 1)) := rest.all fun b => !(decide (intersects a b) && decide (color b = j))
    have hjOK : ok j := by
      apply List.all_eq_true.mpr
      intro b hb
      by_cases hadj : intersects a b
      · have hnbr : b ∈ neighbors := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, hadj⟩
        have hne : color b ≠ j := fun he => hjFree (Finset.mem_image.mpr ⟨b, hnbr, he⟩)
        simp [hadj, hne]
      · simp [hadj]
    have hSome : ((List.finRange (2 * d + 1)).find? ok).isSome :=
      List.find?_isSome.mpr ⟨j, by simp, hjOK⟩
    obtain ⟨choice, hChoice⟩ := Option.isSome_iff_exists.mp hSome
    have hOK : ok choice := List.find?_some hChoice
    have hEval : demandCleanupColor d (a :: rest) = Function.update color a choice := by
      unfold demandCleanupColor
      change Function.update color a (((List.finRange (2 * d + 1)).find? ok).getD 0) = _
      rw [hChoice]
      rfl
    have hNew (b : Fin n × Fin n) (hb : b ∈ rest) (hab : intersects a b) :
        demandCleanupColor d (a :: rest) a ≠ demandCleanupColor d (a :: rest) b := by
      have hTest := List.all_eq_true.mp hOK b hb
      have hNe : color b ≠ choice := by simpa [hab] using hTest
      have hba : b ≠ a := fun h => hn.1 (h ▸ hb)
      simpa [hEval, Function.update_of_ne hba] using hNe.symm
    intro b hb c hc hAdj hSame
    rcases List.mem_cons.mp hb with hba | hb
    · subst b
      rcases List.mem_cons.mp hc with hca | hc
      · exact hca.symm
      · exact (hNew c hc hAdj hSame).elim
    · rcases List.mem_cons.mp hc with hca | hc
      · subst c
        exact (hNew b hb (intersects_symm hAdj) hSame.symm).elim
      · have hba : b ≠ a := fun h => hn.1 (h ▸ hb)
        have hca : c ≠ a := fun h => hn.1 (h ▸ hc)
        exact ih hn.2 hRest b hb c hc hAdj (by simpa [hEval, Function.update_of_ne hba, Function.update_of_ne hca] using hSame)

/-- For edges with disjoint endpoints, swap the endpoints of each edge that
has the wrong orientation in the tournament. -/
def demandMatchingPermutation {n : ℕ} (T : DiGraph (Fin n)) [DecidableRel T.edge] :
    List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | a :: rest =>
    let σ := demandMatchingPermutation T rest
    if T.edge a.1 a.2 then σ else (Equiv.swap a.1 a.2).trans σ

theorem demandMatchingPermutation_correct {n : ℕ} (T : DiGraph (Fin n)) [DecidableRel T.edge]
    (hT : IsTournament T) (arcs : List (Fin n × Fin n)) (hDistinct : arcs.Nodup)
    (hLoop : ∀ a ∈ arcs, a.1 ≠ a.2)
    (hMatch : ∀ a ∈ arcs, ∀ b ∈ arcs, intersects a b → a = b) :
    let σ := demandMatchingPermutation T arcs
    (∀ a ∈ arcs, T.edge (σ a.1) (σ a.2)) ∧ ∀ v, (∀ a ∈ arcs, ¬ touches a v) → σ v = v := by
  induction arcs with
  | nil => simp [demandMatchingPermutation]
  | cons a rest ih =>
    have hn := List.nodup_cons.mp hDistinct
    obtain ⟨hCover, hFix⟩ := ih hn.2
      (fun b hb => hLoop b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc => hMatch b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
    have hA := List.mem_cons_self (a := a) (l := rest)
    have hFirst (b : Fin n × Fin n) (hb : b ∈ rest) : ¬ touches b a.1 := fun h =>
      hn.1 ((hMatch a hA b (List.mem_cons_of_mem _ hb) (Or.inl h)).symm ▸ hb)
    have hSecond (b : Fin n × Fin n) (hb : b ∈ rest) : ¬ touches b a.2 := fun h =>
      hn.1 ((hMatch a hA b (List.mem_cons_of_mem _ hb) (Or.inr h)).symm ▸ hb)
    have hFixFirst := hFix a.1 hFirst
    have hFixSecond := hFix a.2 hSecond
    by_cases h : T.edge a.1 a.2
    · simp only [demandMatchingPermutation, h, ite_true]
      refine ⟨?_, fun v hv => hFix v (fun b hb => hv b (List.mem_cons_of_mem _ hb))⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rwa [hFixFirst, hFixSecond]
      · exact hCover b hb
    · simp only [demandMatchingPermutation, h, ite_false, Equiv.trans_apply]
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with hba | hb
        · subst b
          simpa [hFixFirst, hFixSecond] using (hT.2 _ _ (hLoop a hA)).resolve_left h
        · obtain ⟨h11, h21⟩ := not_or.mp (hFirst b hb)
          obtain ⟨h12, h22⟩ := not_or.mp (hSecond b hb)
          simpa [Equiv.swap_apply_of_ne_of_ne h11 h12, Equiv.swap_apply_of_ne_of_ne h21 h22] using hCover b hb
      · intro v hv
        obtain ⟨hv1, hv2⟩ := not_or.mp (hv a hA)
        simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hv1) (Ne.symm hv2)] using
          hFix v (fun b hb => hv b (List.mem_cons_of_mem _ hb))

/-- Enumerate the directed pairs whose demand entry is set. -/
def demandArcList {n : ℕ} (H : DiGraph (Fin n)) [DecidableRel H.edge] : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter (fun a => decide (H.edge a.1 a.2))

theorem mem_demandArcList {n : ℕ} (H : DiGraph (Fin n)) [DecidableRel H.edge] (a : Fin n × Fin n) :
    a ∈ demandArcList H ↔ H.edge a.1 a.2 := by
  obtain ⟨u, v⟩ := a
  simp [demandArcList]

theorem demandArcList_length_le {n : ℕ} (H : DiGraph (Fin n)) [DecidableRel H.edge] :
    (demandArcList H).length ≤ n ^ 2 := by
  unfold demandArcList
  calc
    _ ≤ ((List.finRange n).product (List.finRange n)).length := List.length_filter_le _ _
    _ = _ := by
      have h := List.length_product (List.finRange n) (List.finRange n)
      rw [List.length_finRange, ← pow_two] at h
      exact h

/-- The cleanup is obtained by greedily coloring the actual arcs and
producing one permutation for each matching of a given color. -/
def demandCleanupSchedule {n : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge] [DecidableRel H.edge]
    (d : ℕ) : Fin (2 * d + 1) → Equiv.Perm (Fin n) :=
  let arcs := demandArcList H
  let color := demandCleanupColor d arcs
  fun j => demandMatchingPermutation T (arcs.filter (fun b => decide (color b = j)))

theorem demandCleanupSchedule_covers {n d : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (hT : IsTournament T)
    (hDeg : ∀ v, demandIncidentDegree H v ≤ d) :
    PermCoversDemand T H (2 * d + 1) (demandCleanupSchedule T H d) := by
  classical
  let arcs := demandArcList H
  let color := demandCleanupColor d arcs
  have hNodup : arcs.Nodup :=
    ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _
  have hCount (v : Fin n) : (arcs.toFinset.filter (fun a => touches a v)).card ≤ d := by
    let out := Finset.univ.filter (H.edge v)
    let ins := Finset.univ.filter (fun u => H.edge u v)
    have hSub : arcs.toFinset.filter (fun a => touches a v) ⊆
        out.image (Prod.mk v) ∪ ins.image (fun u => (u, v)) := by
      rintro ⟨x, y⟩ h
      obtain ⟨hArc, hTouch⟩ := Finset.mem_filter.mp h
      have hEdge := (mem_demandArcList H (x, y)).mp (List.mem_toFinset.mp hArc)
      rcases hTouch with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEdge⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEdge⟩, rfl⟩)
    have hCard : out.card + ins.card = demandIncidentDegree H v := by
      unfold demandIncidentDegree
      congr 1 <;> apply congrArg Finset.card <;> ext u <;> simp [out, ins]
    exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (hCard.trans_le (hDeg v))))
  have hColored := demandCleanupColor_correct d arcs hNodup hCount
  intro u v hEdge
  let a := (u, v)
  let j := color a
  let matching := arcs.filter (fun b => decide (color b = j))
  have hMem (b : Fin n × Fin n) : b ∈ matching ↔ b ∈ arcs ∧ color b = j := by simp [matching]
  have hFree (b : Fin n × Fin n) (hb : b ∈ matching) : b.1 ≠ b.2 := fun h =>
    H.irrefl _ (h ▸ (mem_demandArcList H b).mp ((hMem b).mp hb).1)
  have hDisjoint (b : Fin n × Fin n) (hb : b ∈ matching)
      (c : Fin n × Fin n) (hc : c ∈ matching) (h : intersects b c) : b = c :=
    hColored b ((hMem b).mp hb).1 c ((hMem c).mp hc).1 h
      (((hMem b).mp hb).2.trans ((hMem c).mp hc).2.symm)
  have hCover := (demandMatchingPermutation_correct T hT matching (hNodup.filter _) hFree hDisjoint).1
  exact ⟨j, hCover a ((hMem a).mpr ⟨(mem_demandArcList H a).mpr hEdge, rfl⟩)⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
