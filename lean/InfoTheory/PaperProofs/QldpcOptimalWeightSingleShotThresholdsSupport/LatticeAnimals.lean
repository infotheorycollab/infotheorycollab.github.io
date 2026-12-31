import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ShadowPercolation

/-!
# Finite Bounded-Degree Connected-Component Lattice-Animal Enumeration (Theorems 4 & 5)

Proves the exact Klarner / Fuss–Catalan lattice-animal bound for ANY finite bounded-degree
graph `G` on `Fin V` presented by a degree-`≤ D` neighbor table `nbr : Fin V → Fin D → Option (Fin V)`:
1. For any root `r : Fin V` and size `s ≥ 1`, deterministic BFS exploration (`bfsExplore`)
   maps each connected subset `S ⊆ Fin V` with `r ∈ S` and `S.card = s` to a discovery-slot
   set `E_S ⊆ Fin s × Fin D` of cardinality `s - 1`.
2. Deterministic reconstruction (`bfsReconstruct`) recovers `S` uniquely from `(r, E_S)`,
   establishing an injection into `powersetCard (s - 1) (univ : Finset (Fin s × Fin D))`.
3. Consequently, the number of connected subsets of size `s` containing `r` is at most
   `Nat.choose (D * s) (s - 1) ≤ Nat.choose (D * s) s ≤ (β_FC D) ^ s` (for `D ≥ 2, s ≥ 1`),
   discharging the `hcount` hypothesis of `ShadowPercolation.finite_cluster_percolation_bound`
   and `SpacetimePercolation.spacetime_root_cluster_percolation_bound` directly on `G_check`
   and `G_ST`!
-/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.LatticeAnimals

/-- Directed/undirected adjacency induced by a degree-`≤ D` neighbor table `nbr`. -/
def tableAdj {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V)) (u v : Fin V) : Prop :=
  ∃ i : Fin D, nbr u i = some v

/-- `S ⊆ Fin V` is connected from root `r` inside `G` if `r ∈ S` and every `v ∈ S` is
reachable from `r` via a path of `tableAdj` edges staying inside `S`. -/
def ConnectedFrom {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (r : Fin V) : Prop :=
  r ∈ S ∧ ∀ v ∈ S, Relation.ReflTransGen (fun u w => u ∈ S ∧ w ∈ S ∧ tableAdj nbr u w) r v

/-- Inner port-scan step at BFS vertex `u` (at discovery index `t`) over a list of ports `ports`. -/
def bfsScanPorts {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (t : ℕ) (u : Fin V)
    (ports : List (Fin D)) (st : List (Fin V) × Finset (ℕ × Fin D)) :
    List (Fin V) × Finset (ℕ × Fin D) :=
  ports.foldl
    (fun acc i =>
      match nbr u i with
      | some v =>
        if v ∈ S ∧ v ∉ acc.1 then (acc.1 ++ [v], insert (t, i) acc.2) else acc
      | none => acc)
    st

/-- One BFS step processing the `t`-th discovered vertex (if `t < vis.length`). -/
def bfsStep {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (t : ℕ) (st : List (Fin V) × Finset (ℕ × Fin D)) :
    List (Fin V) × Finset (ℕ × Fin D) :=
  if h : t < st.1.length then
    bfsScanPorts nbr S t (st.1[t]'h) (List.finRange D) st
  else st

/-- Run `k` steps of BFS exploration starting from `([r], ∅)`. -/
def bfsExplore {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (r : Fin V) : ℕ → List (Fin V) × Finset (ℕ × Fin D)
  | 0 => ([r], ∅)
  | k + 1 => bfsStep nbr S k (bfsExplore nbr S r k)

/-- Reconstruction port-scan using ONLY the recorded discovery-slot set `E`. -/
def reconScanPorts {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (E : Finset (ℕ × Fin D)) (t : ℕ) (u : Fin V)
    (ports : List (Fin D)) (vis : List (Fin V)) : List (Fin V) :=
  ports.foldl
    (fun acc i =>
      if (t, i) ∈ E then
        match nbr u i with
        | some v => acc ++ [v]
        | none => acc
      else acc)
    vis

/-- One reconstruction step at index `t`. -/
def reconStep {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (E : Finset (ℕ × Fin D)) (t : ℕ) (vis : List (Fin V)) : List (Fin V) :=
  if h : t < vis.length then
    reconScanPorts nbr E t (vis[t]'h) (List.finRange D) vis
  else vis

/-- Reconstruct the visited list after `k` steps using ONLY `(r, E)`. -/
def bfsReconstruct {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (E : Finset (ℕ × Fin D)) (r : Fin V) : ℕ → List (Fin V)
  | 0 => [r]
  | k + 1 => reconStep nbr E k (bfsReconstruct nbr E r k)

/-! ### Invariants of `bfsScanPorts` and `bfsExplore` -/

private lemma bfsScanPorts_invariants {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (t : ℕ) (u : Fin V) (ports : List (Fin D)) (hp_nodup : ports.Nodup)
    (st : List (Fin V) × Finset (ℕ × Fin D))
    (hsub : ∀ v ∈ st.1, v ∈ S) (hnd : st.1.Nodup)
    (hcard : st.1.length = st.2.card + 1)
    (hfresh : ∀ i ∈ ports, (t, i) ∉ st.2)
    (hlt : ∀ p ∈ st.2, p.1 ≤ t) :
    let st' := bfsScanPorts nbr S t u ports st
    (∀ v ∈ st'.1, v ∈ S) ∧
    st'.1.Nodup ∧
    st'.1.length = st'.2.card + 1 ∧
    st.1 <+: st'.1 ∧
    st.2 ⊆ st'.2 ∧
    (∀ p ∈ st'.2, p ∈ st.2 ∨ (p.1 = t ∧ p.2 ∈ ports)) ∧
    (∀ p ∈ st'.2, p.1 ≤ t) ∧
    (∀ i ∈ ports, ∀ v, nbr u i = some v → v ∈ S → v ∈ st'.1) := by
  induction ports generalizing st with
  | nil =>
    refine ⟨hsub, hnd, hcard, List.prefix_refl _, Finset.Subset.refl _,
      fun p hp => Or.inl hp, hlt, fun _ hi => by simp at hi⟩
  | cons a rest ih =>
    simp only [List.nodup_cons] at hp_nodup
    obtain ⟨ha_not, hrest_nd⟩ := hp_nodup
    simp only [bfsScanPorts, List.foldl_cons]
    set st1 : List (Fin V) × Finset (ℕ × Fin D) :=
      match nbr u a with
      | some v => if v ∈ S ∧ v ∉ st.1 then (st.1 ++ [v], insert (t, a) st.2) else st
      | none => st
    have hst1_sub : ∀ v ∈ st1.1, v ∈ S := by
      dsimp only [st1]; cases nbr u a with
      | none => exact hsub
      | some v =>
        dsimp only; split_ifs with h
        · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl; exact hsub x hx; exact h.1
        · exact hsub
    have hst1_nd : st1.1.Nodup := by
      dsimp only [st1]; cases nbr u a with
      | none => exact hnd
      | some v =>
        dsimp only; split_ifs with h
        · rw [List.nodup_append]; refine ⟨hnd, List.nodup_singleton v, ?_⟩
          intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
          intro hxv; subst hxv; exact h.2 hx
        · exact hnd
    have hst1_card : st1.1.length = st1.2.card + 1 := by
      dsimp only [st1]; cases nbr u a with
      | none => exact hcard
      | some v =>
        dsimp only; split_ifs with h
        · rw [List.length_append, List.length_singleton,
            Finset.card_insert_of_notMem (hfresh a (List.mem_cons_self ..)), hcard]
        · exact hcard
    have hst1_pref : st.1 <+: st1.1 := by
      dsimp only [st1]; cases nbr u a with
      | none => exact List.prefix_refl _
      | some v => dsimp only; split_ifs; exact List.prefix_append _ _; exact List.prefix_refl _
    have hst1_E : st.2 ⊆ st1.2 := by
      dsimp only [st1]; cases nbr u a with
      | none => exact Finset.Subset.refl _
      | some v => dsimp only; split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
    have hst1_fresh : ∀ i ∈ rest, (t, i) ∉ st1.2 := by
      intro i hi
      dsimp only [st1]; cases nbr u a with
      | none => exact hfresh i (List.mem_cons_of_mem a hi)
      | some v =>
        dsimp only; split_ifs
        · rw [Finset.mem_insert]; push_neg
          refine ⟨?_, hfresh i (List.mem_cons_of_mem a hi)⟩
          intro heq; exact ha_not ((Prod.mk.inj heq).2 ▸ hi)
        · exact hfresh i (List.mem_cons_of_mem a hi)
    have hst1_lt : ∀ p ∈ st1.2, p.1 ≤ t := by
      intro p hp
      dsimp only [st1] at hp; cases hna : nbr u a with
      | none => rw [hna] at hp; exact hlt p hp
      | some v =>
        rw [hna] at hp; dsimp only at hp; split_ifs at hp
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact le_rfl
          · exact hlt p hp'
        · exact hlt p hp
    have hst1_memE : ∀ p ∈ st1.2, p ∈ st.2 ∨ (p.1 = t ∧ p.2 = a) := by
      intro p hp
      dsimp only [st1] at hp; cases hna : nbr u a with
      | none => rw [hna] at hp; exact Or.inl hp
      | some v =>
        rw [hna] at hp; dsimp only at hp; split_ifs at hp
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl hp'
        · exact Or.inl hp
    have hst1_a : ∀ v, nbr u a = some v → v ∈ S → v ∈ st1.1 := by
      intro v hna hvS
      dsimp only [st1]; rw [hna]; dsimp only
      by_cases hv : v ∈ st.1
      · split_ifs <;> simp [hv]
      · rw [if_pos ⟨hvS, hv⟩]; simp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih hrest_nd st1 hst1_sub hst1_nd hst1_card hst1_fresh hst1_lt
    refine ⟨h1, h2, h3, hst1_pref.trans h4, hst1_E.trans h5, ?_, h7, ?_⟩
    · intro p hp
      rcases h6 p hp with hp1 | ⟨hpt, hprest⟩
      · rcases hst1_memE p hp1 with hp0 | ⟨hpt, hpa⟩
        · exact Or.inl hp0
        · exact Or.inr ⟨hpt, hpa ▸ List.mem_cons_self ..⟩
      · exact Or.inr ⟨hpt, List.mem_cons_of_mem a hprest⟩
    · intro i hi v hni hvS
      rcases List.mem_cons.mp hi with rfl | hirest
      · exact h4.subset (hst1_a v hni hvS)
      · exact h8 i hirest v hni hvS

private lemma bfsExplore_invariants {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (r : Fin V) (hr : r ∈ S) (k : ℕ) :
    let st := bfsExplore nbr S r k
    (∀ v ∈ st.1, v ∈ S) ∧
    st.1.Nodup ∧
    st.1.length = st.2.card + 1 ∧
    r ∈ st.1 ∧
    (∀ p ∈ st.2, p.1 < k) ∧
    (∀ j < k, ∀ (hj : j < st.1.length), ∀ i : Fin D, ∀ v,
      nbr (st.1[j]'hj) i = some v → v ∈ S → v ∈ st.1) := by
  induction k with
  | zero =>
    refine ⟨fun v hv => by simp [bfsExplore] at hv; exact hv ▸ hr,
      List.nodup_singleton r, by simp [bfsExplore], by simp [bfsExplore],
      fun _ hp => by simp [bfsExplore] at hp, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨hsub, hnd, hcard, hr_in, hlt, hclosed⟩ := ih
    dsimp only [bfsExplore, bfsStep]
    split_ifs with hk
    · have hfresh : ∀ i ∈ List.finRange D, (k, i) ∉ (bfsExplore nbr S r k).2 :=
        fun i _ hmem => by have := hlt (k, i) hmem; omega
      have hle : ∀ p ∈ (bfsExplore nbr S r k).2, p.1 ≤ k :=
        fun p hp => (hlt p hp).le
      obtain ⟨h1, h2, h3, hpref, hEsub, hmemE, _, hscan⟩ :=
        bfsScanPorts_invariants nbr S k ((bfsExplore nbr S r k).1[k]'hk) (List.finRange D)
          (List.nodup_finRange D) (bfsExplore nbr S r k) hsub hnd hcard hfresh hle
      refine ⟨h1, h2, h3, hpref.subset hr_in, ?_, ?_⟩
      · intro p hp
        rcases hmemE p hp with hp0 | ⟨hpk, _⟩
        · exact Nat.lt_succ_of_lt (hlt p hp0)
        · omega
      · intro j hj hjl i v hnv hvS
        by_cases hjk : j < k
        · have hj0 : j < (bfsExplore nbr S r k).1.length := lt_trans hjk hk
          have heq : (bfsScanPorts nbr S k ((bfsExplore nbr S r k).1[k]'hk) (List.finRange D)
              (bfsExplore nbr S r k)).1[j]'hjl = (bfsExplore nbr S r k).1[j]'hj0 := by
            obtain ⟨tail, htail⟩ := hpref
            have h1' : (bfsExplore nbr S r k).1[j]'hj0 =
                ((bfsExplore nbr S r k).1 ++ tail)[j]'(by rw [htail]; exact hjl) :=
              (List.getElem_append_left hj0).symm
            simpa [htail] using h1'.symm
          rw [heq] at hnv
          exact hpref.subset (hclosed j hjk hj0 i v hnv hvS)
        · have hjeq : j = k := by omega
          subst hjeq
          have heq : (bfsScanPorts nbr S j ((bfsExplore nbr S r j).1[j]'hk) (List.finRange D)
              (bfsExplore nbr S r j)).1[j]'hjl = (bfsExplore nbr S r j).1[j]'hk := by
            obtain ⟨tail, htail⟩ := hpref
            have h1' : (bfsExplore nbr S r j).1[j]'hk =
                ((bfsExplore nbr S r j).1 ++ tail)[j]'(by rw [htail]; exact hjl) :=
              (List.getElem_append_left hk).symm
            simpa [htail] using h1'.symm
          rw [heq] at hnv
          exact hscan i (List.mem_finRange i) v hnv hvS
    · refine ⟨hsub, hnd, hcard, hr_in, fun p hp => Nat.lt_succ_of_lt (hlt p hp), ?_⟩
      intro j hj hjl i v hnv hvS
      have hjk : j < k := by omega
      exact hclosed j hjk hjl i v hnv hvS

/-- **Completeness of `bfsExplore`:** If `S` is connected from `r` and `S.card = s`, then
after `s` BFS steps, EVERY vertex of `S` has been discovered (`(bfsExplore S r s).1.toFinset = S`),
`length = s`, and `E.card = s - 1`! -/
theorem bfsExplore_complete {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (r : Fin V) {s : ℕ} (hcard : S.card = s)
    (hconn : ConnectedFrom nbr S r) :
    let st := bfsExplore nbr S r s
    st.1.toFinset = S ∧ st.1.length = s ∧ st.2.card = s - 1 ∧ ∀ p ∈ st.2, p.1 < s := by
  obtain ⟨hrS, hreach⟩ := hconn
  obtain ⟨hsub, hnd, hlen, hr_in, hlt, hclosed⟩ := bfsExplore_invariants nbr S r hrS s
  have hlen_le : (bfsExplore nbr S r s).1.length ≤ s := by
    calc (bfsExplore nbr S r s).1.length
        = (bfsExplore nbr S r s).1.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := Finset.card_le_card fun v hv => hsub v (List.mem_toFinset.mp hv)
      _ = s := hcard
  have hmem_all : ∀ v ∈ S, v ∈ (bfsExplore nbr S r s).1 := by
    intro v hv
    have hpath := hreach v hv
    induction hpath with
    | refl => exact hr_in
    | @tail b c _ hbc ih =>
      obtain ⟨hbS, hcS, i, hbi⟩ := hbc
      obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp (ih hbS)
      rw [← hjb] at hbi
      exact hclosed j (lt_of_lt_of_le hj hlen_le) hj i c hbi hcS
  have htoFinset : (bfsExplore nbr S r s).1.toFinset = S := by
    ext v; simp only [List.mem_toFinset]; exact ⟨hsub v, hmem_all v⟩
  have hlen_eq : (bfsExplore nbr S r s).1.length = s := by
    rw [← List.toFinset_card_of_nodup hnd, htoFinset, hcard]
  refine ⟨htoFinset, hlen_eq, by omega, hlt⟩

/-! ### Exact Reconstruction (`bfsReconstruct` recovers `(bfsExplore S r s).1`) -/

private lemma reconScanPorts_eq_bfsScanPorts {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (Efinal : Finset (ℕ × Fin D)) (t : ℕ) (u : Fin V)
    (ports : List (Fin D)) (hp_nodup : ports.Nodup)
    (st : List (Fin V) × Finset (ℕ × Fin D))
    (hfresh : ∀ i ∈ ports, (t, i) ∉ st.2)
    (hmatch : ∀ i ∈ ports, (t, i) ∈ Efinal ↔ (t, i) ∈ (bfsScanPorts nbr S t u ports st).2) :
    reconScanPorts nbr Efinal t u ports st.1 = (bfsScanPorts nbr S t u ports st).1 := by
  induction ports generalizing st with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.nodup_cons] at hp_nodup
    obtain ⟨ha_not, hrest_nd⟩ := hp_nodup
    simp only [reconScanPorts, bfsScanPorts, List.foldl_cons]
    set st1 : List (Fin V) × Finset (ℕ × Fin D) :=
      match nbr u a with
      | some v => if v ∈ S ∧ v ∉ st.1 then (st.1 ++ [v], insert (t, a) st.2) else st
      | none => st
    -- First show `(t, a) ∈ Efinal ↔ (t, a) ∈ st1.2` (since `rest` never inserts `(t, a)`!)
    have hrest_no_a : ∀ E0, (t, a) ∉ E0 →
        ∀ st0 : List (Fin V) × Finset (ℕ × Fin D), st0.2 = E0 →
        (t, a) ∉ (bfsScanPorts nbr S t u rest st0).2 := by
      clear ih hmatch hfresh
      intro E0 hE0 st0 hst0
      induction rest generalizing st0 E0 with
      | nil => simpa [bfsScanPorts, hst0] using hE0
      | cons b bs ihb =>
        have hb_ne : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self ..)
        have ha_not_bs : a ∉ bs := fun h => ha_not (List.mem_cons_of_mem b h)
        simp only [bfsScanPorts, List.foldl_cons]
        set st' := match nbr u b with
          | some v => if v ∈ S ∧ v ∉ st0.1 then (st0.1 ++ [v], insert (t, b) st0.2) else st0
          | none => st0
        have hnot' : (t, a) ∉ st'.2 := by
          dsimp only [st']; cases nbr u b with
          | none => rw [hst0]; exact hE0
          | some v =>
            dsimp only; split_ifs
            · rw [Finset.mem_insert]; push_neg
              exact ⟨fun heq => hb_ne (Prod.mk.inj heq).2, by rw [hst0]; exact hE0⟩
            · rw [hst0]; exact hE0
        exact ihb ha_not_bs (List.nodup_cons.mp hrest_nd).2 st'.2 hnot' st' rfl
    have hrest_sub : ∀ st0 : List (Fin V) × Finset (ℕ × Fin D),
        st0.2 ⊆ (bfsScanPorts nbr S t u rest st0).2 := by
      clear ih hmatch hfresh hrest_no_a ha_not hrest_nd
      intro st0
      induction rest generalizing st0 with
      | nil => exact Finset.Subset.refl _
      | cons b bs ihb =>
        simp only [bfsScanPorts, List.foldl_cons]
        set st' := match nbr u b with
          | some v => if v ∈ S ∧ v ∉ st0.1 then (st0.1 ++ [v], insert (t, b) st0.2) else st0
          | none => st0
        have hsub' : st0.2 ⊆ st'.2 := by
          dsimp only [st']; cases nbr u b with
          | none => exact Finset.Subset.refl _
          | some v => dsimp only; split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
        exact hsub'.trans (ihb st')
    have ha_iff : (t, a) ∈ Efinal ↔ (t, a) ∈ st1.2 := by
      rw [hmatch a (List.mem_cons_self ..)]
      constructor
      · intro hmem
        by_contra hnot
        exact hrest_no_a st1.2 hnot st1 rfl hmem
      · intro hmem
        exact hrest_sub st1 hmem
    have hstep_eq : (if (t, a) ∈ Efinal then
        match nbr u a with | some v => st.1 ++ [v] | none => st.1
      else st.1) = st1.1 := by
      dsimp only [st1] at ha_iff ⊢
      cases hna : nbr u a with
      | none =>
        rw [hna] at ha_iff
        have hnot : (t, a) ∉ st.2 := hfresh a (List.mem_cons_self ..)
        simp [ha_iff, hnot]
      | some v =>
        rw [hna] at ha_iff; dsimp only at ha_iff ⊢
        by_cases hcond : v ∈ S ∧ v ∉ st.1
        · rw [if_pos hcond] at ha_iff ⊢
          have hin : (t, a) ∈ Efinal := ha_iff.mpr (Finset.mem_insert_self _ _)
          simp [hin]
        · rw [if_neg hcond] at ha_iff ⊢
          have hnot : (t, a) ∉ Efinal := mt ha_iff.mp (hfresh a (List.mem_cons_self ..))
          simp [hnot]
    rw [hstep_eq]
    have hst1_fresh : ∀ i ∈ rest, (t, i) ∉ st1.2 := by
      intro i hi
      dsimp only [st1]; cases nbr u a with
      | none => exact hfresh i (List.mem_cons_of_mem a hi)
      | some v =>
        dsimp only; split_ifs
        · rw [Finset.mem_insert]; push_neg
          exact ⟨fun heq => ha_not ((Prod.mk.inj heq).2 ▸ hi), hfresh i (List.mem_cons_of_mem a hi)⟩
        · exact hfresh i (List.mem_cons_of_mem a hi)
    exact ih hrest_nd st1 hst1_fresh fun i hi => hmatch i (List.mem_cons_of_mem a hi)

/-- **Exact Deterministic Reconstruction Theorem:**
For any `S` with `r ∈ S` and any `s`, `bfsReconstruct nbr (bfsExplore nbr S r s).2 r s = (bfsExplore nbr S r s).1`! -/
theorem bfsReconstruct_bfsExplore {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (S : Finset (Fin V)) (r : Fin V) (hr : r ∈ S) (s : ℕ) :
    bfsReconstruct nbr (bfsExplore nbr S r s).2 r s = (bfsExplore nbr S r s).1 := by
  set Efinal := (bfsExplore nbr S r s).2
  -- Monotonicity of `E` across steps `k ≤ s`, and step `k` only adds pairs with first coordinate `k`!
  have hE_mono : ∀ k1 k2, k1 ≤ k2 → (bfsExplore nbr S r k1).2 ⊆ (bfsExplore nbr S r k2).2 := by
    intro k1 k2 hle
    induction hle with
    | refl => exact Finset.Subset.refl _
    | @step m _ ih =>
      refine ih.trans ?_
      dsimp only [bfsExplore, bfsStep]
      split_ifs with hm
      · obtain ⟨hsub, hnd, hcard, _, hlt, _⟩ := bfsExplore_invariants nbr S r hr m
        exact (bfsScanPorts_invariants nbr S m ((bfsExplore nbr S r m).1[m]'hm) (List.finRange D)
          (List.nodup_finRange D) (bfsExplore nbr S r m) hsub hnd hcard
          (fun i _ h => by have := hlt (m, i) h; omega) (fun p hp => (hlt p hp).le)).2.2.2.2.1
      · exact Finset.Subset.refl _
  have hE_exact_step : ∀ k m, k < m → ∀ i : Fin D,
      (k, i) ∈ (bfsExplore nbr S r m).2 ↔ (k, i) ∈ (bfsExplore nbr S r (k + 1)).2 := by
    intro k m hkm i
    constructor
    · intro hmem
      have hsub_step : ∀ t, k + 1 ≤ t → (k, i) ∈ (bfsExplore nbr S r t).2 →
          (k, i) ∈ (bfsExplore nbr S r (k + 1)).2 := by
        intro t ht
        induction ht with
        | refl => exact id
        | @step m' hm' ih =>
          intro hmem'
          apply ih
          dsimp only [bfsExplore, bfsStep] at hmem'
          split_ifs at hmem' with hm''
          · obtain ⟨hsub, hnd, hcard, _, hlt, _⟩ := bfsExplore_invariants nbr S r hr m'
            have hmemE := (bfsScanPorts_invariants nbr S m' ((bfsExplore nbr S r m').1[m']'hm'')
              (List.finRange D) (List.nodup_finRange D) (bfsExplore nbr S r m') hsub hnd hcard
              (fun j _ h => by have := hlt (m', j) h; omega) (fun p hp => (hlt p hp).le)).2.2.2.2.2.1
            rcases hmemE (k, i) hmem' with hprev | ⟨heq, _⟩
            · exact hprev
            · have hk_eq : k = m' := heq
              have hk_lt : k < m' := hm'
              omega
          · exact hmem'
      exact hsub_step m hkm hmem
    · exact fun h => hE_mono (k + 1) m hkm h
  have hprefix : ∀ k ≤ s, bfsReconstruct nbr Efinal r k = (bfsExplore nbr S r k).1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      dsimp only [bfsReconstruct, reconStep, bfsExplore, bfsStep]
      rw [ih (by omega)]
      split_ifs with hlen
      · obtain ⟨_, _, _, _, hlt, _⟩ := bfsExplore_invariants nbr S r hr k
        have hfresh : ∀ i ∈ List.finRange D, (k, i) ∉ (bfsExplore nbr S r k).2 :=
          fun i _ h => by have := hlt (k, i) h; omega
        refine reconScanPorts_eq_bfsScanPorts nbr S Efinal k ((bfsExplore nbr S r k).1[k]'hlen)
          (List.finRange D) (List.nodup_finRange D) (bfsExplore nbr S r k) hfresh ?_
        intro i _
        have h1 := hE_exact_step k s hk i
        dsimp only [Efinal]
        rw [h1]
        dsimp only [bfsExplore, bfsStep]
        rw [dif_pos hlen]
      · rfl
  exact hprefix s le_rfl

/-! ### Main Finite Lattice-Animal Counting Theorems -/

/-- All connected subsets `S ⊆ Fin V` of size `s` containing root `r` under neighbor table `nbr`. -/
def connectedAnimals {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (r : Fin V) (s : ℕ) : Finset (Finset (Fin V)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin V) => S.card = s ∧ ConnectedFrom nbr S r

private lemma mem_connectedAnimals {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (r : Fin V) (s : ℕ) (S : Finset (Fin V)) :
    S ∈ connectedAnimals nbr r s ↔ S.card = s ∧ ConnectedFrom nbr S r := by
  classical
  simp only [connectedAnimals, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Exact Bounded-Degree Lattice-Animal Count (`|Animals(r, s)| ≤ C(D * s, s - 1)`):**
In ANY finite graph on `Fin V` with degree `≤ D` (presented by `nbr`), the number of
connected vertex subsets of size `s ≥ 1` containing root `r` is at most `Nat.choose (D * s) (s - 1)`! -/
theorem connectedAnimals_card_le_choose {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (r : Fin V) {s : ℕ} (_hs : 1 ≤ s) :
    (connectedAnimals nbr r s).card ≤ Nat.choose (D * s) (s - 1) := by
  classical
  -- Map each `S ∈ connectedAnimals nbr r s` to its discovery-slot subset in `Fin s × Fin D`.
  let encode (S : Finset (Fin V)) : Finset (Fin s × Fin D) :=
    (Finset.univ : Finset (Fin s × Fin D)).filter fun p => (p.1.val, p.2) ∈ (bfsExplore nbr S r s).2
  have hmaps : ∀ S ∈ connectedAnimals nbr r s,
      encode S ∈ (Finset.univ : Finset (Fin s × Fin D)).powersetCard (s - 1) := by
    intro S hS
    have hS' : S.card = s ∧ ConnectedFrom nbr S r := (mem_connectedAnimals nbr r s S).mp hS
    obtain ⟨_, _, hEcard, hElt⟩ := bfsExplore_complete nbr S r hS'.1 hS'.2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    -- Bijection between `encode S` and `(bfsExplore nbr S r s).2`.
    have hbij : (encode S).card = (bfsExplore nbr S r s).2.card := by
      refine Finset.card_bij (fun p _ => (p.1.val, p.2))
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p1 _ p2 _ heq => by
          have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
          exact Prod.ext (Fin.ext h1) h2)
        (fun q hq => ⟨(⟨q.1, hElt q hq⟩, q.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
    rw [hbij, hEcard]
  have hinj : Set.InjOn encode (connectedAnimals nbr r s) := by
    intro S1 hS1 S2 hS2 heq
    have h1 : S1.card = s ∧ ConnectedFrom nbr S1 r := (mem_connectedAnimals nbr r s S1).mp hS1
    have h2 : S2.card = s ∧ ConnectedFrom nbr S2 r := (mem_connectedAnimals nbr r s S2).mp hS2
    obtain ⟨hF1, _, _, hlt1⟩ := bfsExplore_complete nbr S1 r h1.1 h1.2
    obtain ⟨hF2, _, _, hlt2⟩ := bfsExplore_complete nbr S2 r h2.1 h2.2
    have hE_eq : (bfsExplore nbr S1 r s).2 = (bfsExplore nbr S2 r s).2 := by
      ext ⟨t, i⟩
      constructor
      · intro ht1
        have hts : t < s := hlt1 (t, i) ht1
        have hmem1 : (⟨t, hts⟩, i) ∈ encode S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
        rw [heq] at hmem1
        exact (Finset.mem_filter.mp hmem1).2
      · intro ht2
        have hts : t < s := hlt2 (t, i) ht2
        have hmem2 : (⟨t, hts⟩, i) ∈ encode S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩
        rw [← heq] at hmem2
        exact (Finset.mem_filter.mp hmem2).2
    have hrec1 := bfsReconstruct_bfsExplore nbr S1 r h1.2.1 s
    have hrec2 := bfsReconstruct_bfsExplore nbr S2 r h2.2.1 s
    rw [← hF1, ← hF2, ← hrec1, ← hrec2, hE_eq]
  calc (connectedAnimals nbr r s).card
      ≤ ((Finset.univ : Finset (Fin s × Fin D)).powersetCard (s - 1)).card :=
        Finset.card_le_card_of_injOn encode hmaps hinj
    _ = Nat.choose ((Finset.univ : Finset (Fin s × Fin D)).card) (s - 1) := Finset.card_powersetCard _ _
    _ = Nat.choose (D * s) (s - 1) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **Fuss–Catalan / Klarner Lattice-Animal Bound (`|Animals(r, s)| ≤ (β_FC D)^s`):**
For ANY finite graph of maximum degree `≤ D` (`D ≥ 2`) and ANY cluster size `s ≥ 1`,
`((connectedAnimals nbr r s).card : ℝ) ≤ (ShadowPercolation.betaFC D) ^ s`!
Directly discharges `hcount` in `ShadowPercolation.finite_cluster_percolation_bound` and
`SpacetimePercolation.spacetime_root_cluster_percolation_bound`! -/
theorem connectedAnimals_card_le_betaFC_pow {V D : ℕ} (nbr : Fin V → Fin D → Option (Fin V))
    (r : Fin V) {s : ℕ} (hD : 2 ≤ D) (hs : 1 ≤ s) :
    ((connectedAnimals nbr r s).card : ℝ) ≤ (ShadowPercolation.betaFC D) ^ s := by
  have h1 : (connectedAnimals nbr r s).card ≤ Nat.choose (D * s) (s - 1) :=
    connectedAnimals_card_le_choose nbr r hs
  have h2 : Nat.choose (D * s) (s - 1) ≤ Nat.choose (D * s) s := by
    have hsucc := Nat.choose_succ_right_eq (D * s) (s - 1)
    have hs1 : s - 1 + 1 = s := by omega
    rw [hs1] at hsucc
    have hmul : s ≤ D * s - (s - 1) := by
      have : 2 * s ≤ D * s := Nat.mul_le_mul_right s hD
      omega
    have hle : s * Nat.choose (D * s) (s - 1) ≤ s * Nat.choose (D * s) s := by
      calc s * Nat.choose (D * s) (s - 1)
          ≤ (D * s - (s - 1)) * Nat.choose (D * s) (s - 1) := Nat.mul_le_mul_right _ hmul
        _ = Nat.choose (D * s) s * s := by linarith [hsucc]
        _ = s * Nat.choose (D * s) s := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have h3 : ((Nat.choose (D * s) s : ℕ) : ℝ) ≤ (ShadowPercolation.betaFC D) ^ s :=
    ShadowPercolation.choose_le_betaFC_pow (s := s) hD
  exact le_trans (by exact_mod_cast (h1.trans h2)) h3

/-- **Theorem 4 End-to-End Bounded-Degree Graph Percolation (`G_check` Connected Animals):**
Feeds `connectedAnimals nbr r s` directly into `ShadowPercolation.finite_cluster_percolation_bound`
via `connectedAnimals_card_le_betaFC_pow`, proving that on ANY finite graph `nbr` of degree
`≤ D` (`D ≥ 2`) and independent-location product space `Fin L → Bool`, any bad event covered
by connected animals of sizes `s ∈ [sMin, sMax]` (`1 ≤ sMin`) with per-animal probability
`≤ q^s` and `betaFC D * q < 1` has exact finite probability at most
`(betaFC D * q) ^ sMin / (1 - betaFC D * q)`! -/
theorem shadow_graph_percolation_end_to_end {V D L sMin sMax : ℕ}
    (nbr : Fin V → Fin D → Option (Fin V)) (r : Fin V)
    (hD : 2 ≤ D) (hsMin : 1 ≤ sMin)
    {pLoc : Fin L → ℝ} (hpLoc_nn : ∀ l, 0 ≤ pLoc l) (hpLoc_le1 : ∀ l, pLoc l ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (hθ : ShadowPercolation.betaFC D * q < 1)
    (ev : ℕ → Finset (Fin V) → Finset (Fin L → Bool))
    (hev : ∀ s ∈ Finset.Icc sMin sMax, ∀ C ∈ connectedAnimals nbr r s,
      (∑ ω ∈ ev s C, ShadowPercolation.faultProdProb pLoc ω) ≤ q ^ s)
    (Bad : Finset (Fin L → Bool))
    (hcov : Bad ⊆ (Finset.Icc sMin sMax).biUnion fun s => (connectedAnimals nbr r s).biUnion (ev s)) :
    (∑ ω ∈ Bad, ShadowPercolation.faultProdProb pLoc ω) ≤
      (ShadowPercolation.betaFC D * q) ^ sMin / (1 - ShadowPercolation.betaFC D * q) := by
  have hβD : 0 ≤ ShadowPercolation.betaFC D := by
    have h := ShadowPercolation.choose_le_betaFC_pow (s := 1) hD
    have h0 : (0 : ℝ) ≤ (Nat.choose (D * 1) 1 : ℕ) := Nat.cast_nonneg _
    simpa using h0.trans h
  exact ShadowPercolation.finite_cluster_percolation_bound hpLoc_nn hpLoc_le1 hβD hq hθ
    (connectedAnimals nbr r)
    (fun s hs => connectedAnimals_card_le_betaFC_pow nbr r hD (le_trans hsMin (Finset.mem_Icc.mp hs).1))
    ev hev Bad hcov

/-- **Theorem 5 End-to-End Bounded-Degree Multi-Root Spacetime Graph Percolation (`G_ST` Animals):**
Feeds `connectedAnimals nbr (rootOf v) s` across all `n` roots `v : Fin n` directly into
`shadow_graph_percolation_end_to_end`, proving that any failure event covered by connected
spacetime animals of sizes `s ∈ [sMin, sMax]` (`1 ≤ sMin`) rooted at `rootOf v` has exact
finite probability at most `(n : ℝ) * ((betaFC D_ST * q_ST) ^ sMin / (1 - betaFC D_ST * q_ST))`! -/
theorem spacetime_graph_percolation_end_to_end {V D n L sMin sMax : ℕ}
    (nbr : Fin V → Fin D → Option (Fin V)) (rootOf : Fin n → Fin V)
    (hD : 2 ≤ D) (hsMin : 1 ≤ sMin)
    {pLoc : Fin L → ℝ} (hpLoc_nn : ∀ l, 0 ≤ pLoc l) (hpLoc_le1 : ∀ l, pLoc l ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (hθ : ShadowPercolation.betaFC D * q < 1)
    (ev : Fin n → ℕ → Finset (Fin V) → Finset (Fin L → Bool))
    (hev : ∀ v : Fin n, ∀ s ∈ Finset.Icc sMin sMax, ∀ C ∈ connectedAnimals nbr (rootOf v) s,
      (∑ ω ∈ ev v s C, ShadowPercolation.faultProdProb pLoc ω) ≤ q ^ s)
    (Bad : Finset (Fin L → Bool))
    (hcov : Bad ⊆ Finset.univ.biUnion fun v : Fin n =>
      (Finset.Icc sMin sMax).biUnion fun s => (connectedAnimals nbr (rootOf v) s).biUnion (ev v s)) :
    (∑ ω ∈ Bad, ShadowPercolation.faultProdProb pLoc ω) ≤
      (n : ℝ) * ((ShadowPercolation.betaFC D * q) ^ sMin / (1 - ShadowPercolation.betaFC D * q)) := by
  have hprob_nn : ∀ ω, 0 ≤ ShadowPercolation.faultProdProb pLoc ω := fun ω =>
    Finset.prod_nonneg fun l _ => by split_ifs <;> [exact hpLoc_nn l; linarith [hpLoc_le1 l]]
  have hsum_biUnion : ∀ (S : Finset (Fin n)) (F : Fin n → Finset (Fin L → Bool)),
      (∑ ω ∈ S.biUnion F, ShadowPercolation.faultProdProb pLoc ω) ≤
        ∑ v ∈ S, ∑ ω ∈ F v, ShadowPercolation.faultProdProb pLoc ω := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F)
        (f := ShadowPercolation.faultProdProb pLoc)
      have hint : 0 ≤ ∑ ω ∈ F a ∩ s.biUnion F, ShadowPercolation.faultProdProb pLoc ω :=
        Finset.sum_nonneg fun ω _ => hprob_nn ω
      linarith
  calc (∑ ω ∈ Bad, ShadowPercolation.faultProdProb pLoc ω)
      ≤ ∑ ω ∈ (Finset.univ.biUnion fun v : Fin n =>
          (Finset.Icc sMin sMax).biUnion fun s =>
            (connectedAnimals nbr (rootOf v) s).biUnion (ev v s)),
          ShadowPercolation.faultProdProb pLoc ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hprob_nn ω
    _ ≤ ∑ v : Fin n, ∑ ω ∈ ((Finset.Icc sMin sMax).biUnion fun s =>
          (connectedAnimals nbr (rootOf v) s).biUnion (ev v s)),
          ShadowPercolation.faultProdProb pLoc ω :=
        hsum_biUnion Finset.univ _
    _ ≤ ∑ _v : Fin n, ((ShadowPercolation.betaFC D * q) ^ sMin / (1 - ShadowPercolation.betaFC D * q)) :=
        Finset.sum_le_sum fun v _ =>
          shadow_graph_percolation_end_to_end nbr (rootOf v) hD hsMin hpLoc_nn hpLoc_le1 hq hθ
            (ev v) (hev v) _ (Finset.Subset.refl _)
    _ = (n : ℝ) * ((ShadowPercolation.betaFC D * q) ^ sMin / (1 - ShadowPercolation.betaFC D * q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.LatticeAnimals
