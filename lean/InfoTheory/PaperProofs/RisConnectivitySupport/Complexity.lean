import Mathlib
import InfoTheory.PaperProofs.RisConnectivitySupport.Defs
import InfoTheory.PaperProofs.RisConnectivitySupport.UniformLoss
import InfoTheory.PaperProofs.RisConnectivitySupport.Rigidity

/-!
# Complexity Thresholds and Harary Cyclic Constructions (Corollary 1 & Appendix)

This module proves Corollary 1 (all entries of Table 1 and the edge-budget prelog formula)
and the Appendix (Harary cyclic `d`-vertex-connected graphs with `⌈Nd/2⌉` edges for `d ≥ 2`).
-/

open scoped Matrix
open Matrix Classical

namespace InfoTheory.PaperProofs.RisConnectivity

/-! ### Part 1: Edge-budget prelog formula -/

/-- Exact characterization of `cutPrelog G D ≤ j` in terms of vertex cuts. -/
lemma cutPrelog_le_iff {N : ℕ} (G : SimpleGraph (Fin N)) (D j : ℕ) :
    cutPrelog G D ≤ j ↔
    ∀ A S C : Finset (Fin N), IsCutPartition G A S C →
      ¬ (j < A.card ∧ j < C.card ∧ S.card < D - j) := by
  constructor
  · intro hle A S C hpart ⟨hA, hC, hS⟩
    have hval : j < cutVal D A S C := by
      unfold cutVal
      omega
    have hle' := cutVal_le_cutPrelog (D := D) hpart
    omega
  · intro h
    obtain ⟨A, S, C, hpart, heq⟩ := exists_max_cutPartition G D
    rw [← heq]
    by_contra hgt
    push Not at hgt
    unfold cutVal at hgt
    exact h A S C hpart (by omega)

/-- For fixed dimensions and any edge budget `E`, the minimum worst-case prelog over graphs
with at most `E` edges equals the least `j ≥ 0` such that some graph within budget has no cut
with both sides larger than `j` and fewer than `D - j` cut vertices. -/
theorem corollary1_edge_budget_prelog {N D E : ℕ} :
    sInf { k : ℕ | ∃ G : SimpleGraph (Fin N), G.edgeFinset.card ≤ E ∧ cutPrelog G D = k } =
    sInf { j : ℕ | ∃ G : SimpleGraph (Fin N), G.edgeFinset.card ≤ E ∧
      ∀ A S C : Finset (Fin N), IsCutPartition G A S C →
        ¬ (j < A.card ∧ j < C.card ∧ S.card < D - j) } := by
  have hbot : ∀ (inst : Fintype (⊥ : SimpleGraph (Fin N)).edgeSet),
      (@SimpleGraph.edgeFinset (Fin N) ⊥ inst).card = 0 := by
    intro inst
    have h : @SimpleGraph.edgeFinset (Fin N) ⊥ inst = ∅ := by ext e; simp
    rw [h]; simp
  have hne1 : { k : ℕ | ∃ G : SimpleGraph (Fin N), G.edgeFinset.card ≤ E ∧ cutPrelog G D = k }.Nonempty :=
    ⟨cutPrelog (⊥ : SimpleGraph (Fin N)) D, ⊥, by convert Nat.zero_le E; exact hbot _, rfl⟩
  have hne2 : { j : ℕ | ∃ G : SimpleGraph (Fin N), G.edgeFinset.card ≤ E ∧
      ∀ A S C : Finset (Fin N), IsCutPartition G A S C →
        ¬ (j < A.card ∧ j < C.card ∧ S.card < D - j) }.Nonempty := by
    refine ⟨cutPrelog (⊥ : SimpleGraph (Fin N)) D, ⊥, by convert Nat.zero_le E; exact hbot _, ?_⟩
    exact (cutPrelog_le_iff ⊥ D _).mp le_rfl
  apply le_antisymm
  · obtain ⟨G, hE, hcut⟩ := Nat.sInf_mem hne2
    have hle : cutPrelog G D ≤ sInf { j : ℕ | ∃ G : SimpleGraph (Fin N), G.edgeFinset.card ≤ E ∧
        ∀ A S C : Finset (Fin N), IsCutPartition G A S C →
          ¬ (j < A.card ∧ j < C.card ∧ S.card < D - j) } :=
      (cutPrelog_le_iff G D _).mpr hcut
    exact le_trans (Nat.sInf_le ⟨G, hE, rfl⟩) hle
  · obtain ⟨G, hE, hEq⟩ := Nat.sInf_mem hne1
    apply Nat.sInf_le
    refine ⟨G, hE, (cutPrelog_le_iff G D _).mp hEq.le⟩

/-! ### Part 2: Edge count vs. OrientedEdge cardinality and rigidity lower bound -/

lemma card_orientedEdge_eq_edgeFinset_card {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Fintype.card (OrientedEdge G) = G.edgeFinset.card := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun e _ => s(e.1.1, e.1.2)) ?_ ?_ ?_
  · intro e _
    exact SimpleGraph.mem_edgeFinset.mpr e.2.2
  · intro e₁ _ e₂ _ h
    rw [Sym2.eq_iff] at h
    apply Subtype.ext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ h2 ▸ e₁.2.1) (not_lt.mpr e₂.2.1.le)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj he
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨⟨(u, v), hlt, he⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(v, u), hgt, he.symm⟩, Finset.mem_univ _, Sym2.eq_swap⟩

/-- Any generically infinitesimally rigid graph in `ℝ^q` has at least `q * N - q * (q + 1) / 2` edges. -/
lemma rigid_edge_lower_bound {N q : ℕ} (G : SimpleGraph (Fin N))
    (hrig : IsGenericallyRigid G q) :
    q * N - q * (q + 1) / 2 ≤ G.edgeFinset.card := by
  rw [← card_orientedEdge_eq_edgeFinset_card G]
  unfold IsGenericallyRigid at hrig
  rw [← hrig]
  unfold genericRigidityRank
  have hne : { r : ℕ | ∃ p : Fin N → Fin q → ℝ, (rigidityMatrix G q p).rank = r }.Nonempty :=
    ⟨_, 0, rfl⟩
  apply csSup_le hne
  rintro r ⟨p, rfl⟩
  calc (rigidityMatrix G q p).rank
      ≤ Module.finrank ℝ (OrientedEdge G → ℝ) := Submodule.finrank_le _
    _ = Fintype.card (OrientedEdge G) := Module.finrank_pi ℝ

/-! ### Part 3: Hub-clique graph `hubGraph N k` (edges, treewidth, connectivity, rigidity) -/

/-- Clique on `Fin k` (first `k` vertices) joined to all other vertices, with no other edges. -/
def hubGraph (N k : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ (u.1 < k ∨ v.1 < k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma hubGraph_edge_card {N k : ℕ} (hk : k ≤ N) :
    (hubGraph N k).edgeFinset.card = k * N - k * (k + 1) / 2 := by
  rw [← card_orientedEdge_eq_edgeFinset_card]
  -- Oriented edges of hubGraph N k are pairs (u, v) with u < v and u.1 < k
  have h1 : Fintype.card (OrientedEdge (hubGraph N k)) =
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ p.1.1 < k)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.1, ?_⟩⟩,
      fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2.1,
        ⟨ne_of_lt (Finset.mem_filter.mp p.2).2.1, Or.inl (Finset.mem_filter.mp p.2).2.2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
    rcases e.2.2.2 with h | h
    · exact h
    · exact lt_trans e.2.1 h
  rw [h1]
  -- Count by summing over u with u.1 < k: each has N - 1 - u.1 choices for v > u
  have hsum : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ p.1.1 < k)).card =
      ∑ u ∈ Finset.univ.filter (fun u : Fin N => u.1 < k),
        (Finset.univ.filter (fun v : Fin N => u < v)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp.1, hp.2]
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨(x.1, x.2), by simp [hx.1, hx.2], rfl⟩
  rw [hsum]
  have hinner : ∀ u : Fin N, (Finset.univ.filter (fun v : Fin N => u < v)).card = N - 1 - u.1 := by
    intro u
    refine Finset.card_eq_of_equiv_fin ?_
    exact ⟨fun ⟨v, hv⟩ => ⟨v.1 - (u.1 + 1), by
        have hlt : u.1 < v.1 := (Finset.mem_filter.mp hv).2
        omega⟩,
      fun i => ⟨⟨u.1 + 1 + i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def]; omega⟩⟩,
      fun ⟨v, hv⟩ => by
        have hlt : u.1 < v.1 := (Finset.mem_filter.mp hv).2
        ext; simp; omega,
      fun i => by ext; simp⟩
  simp_rw [hinner]
  have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin N => u.1 < k), (N - 1 - u.1) =
      ∑ i ∈ Finset.range k, (N - 1 - i) := by
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h; exact Fin.ext h
    · intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      exact ⟨⟨i, lt_of_lt_of_le hik hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  clear h1 hsum hinner hbij
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ih hm]
    have heven : ∀ n : ℕ, 2 ∣ n * (n + 1) := by
      intro n
      rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a * (n + 1), by rw [ha]; ring⟩
      · exact ⟨n * (a + 1), by rw [ha]; ring⟩
    obtain ⟨a, ha⟩ := heven m
    obtain ⟨b, hb⟩ := heven (m + 1)
    have h1 : m * (m + 1) / 2 = a := by rw [ha]; omega
    have h2 : (m + 1) * (m + 1 + 1) / 2 = b := by rw [hb]; omega
    rw [h1, h2]
    have hab : b = a + (m + 1) := by nlinarith
    have hle1 : a ≤ m * N := by nlinarith
    have hle2 : b ≤ (m + 1) * N := by nlinarith
    have hmul : (m + 1) * N = m * N + N := by ring
    omega

lemma hubGraph_treewidth {N k : ℕ} (hk : k < N) :
    HasTreewidthLe (hubGraph N k) k := by
  let m := N - k
  have hm : 0 < m := by omega
  let root : Fin m := ⟨0, hm⟩
  -- Star tree on Fin m centered at root
  let T : SimpleGraph (Fin m) :=
    { Adj := fun x y => (x = root ∧ y ≠ root) ∨ (y = root ∧ x ≠ root)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
  have : Nonempty (Fin m) := ⟨root⟩
  have hT_conn : T.Connected := by
    refine ⟨fun x y => ?_⟩
    by_cases hx : x = root
    · subst hx
      by_cases hy : y = root
      · subst hy; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hy⟩)
    · by_cases hy : y = root
      · subst hy; exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hx⟩)
      · exact (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hx⟩)).trans
          (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hy⟩))
  have hT_acyc : T.IsAcyclic := by
    intro v c hc
    -- Any cycle in a star must have length ≥ 3 and visit a leaf (non-root) twice or backtrack
    have hlen := hc.three_le_length
    -- Every edge incident to a non-root vertex goes to root
    -- Look at the first 3 vertices of c: v, c.getVert 1, c.getVert 2
    cases c with
    | nil => simp at hlen
    | cons h1 w1 =>
      cases w1 with
      | nil => simp at hlen
      | cons h2 w2 =>
        rename_i u w
        -- h1 : T.Adj v u, h2 : T.Adj u w
        have hnd := hc.support_nodup
        -- In c = cons h1 (cons h2 w2), support = v :: u :: w :: ...; tail is nodup and starts with u :: w :: ...
        have hv_ne_w : v ≠ w := by
          -- If v = w, then edge {v, u} appears twice in c.edges!
          intro hvw; subst hvw
          have hdup := hc.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hdup
          exact hdup.1 (Or.inl Sym2.eq_swap)
        rcases h1 with ⟨rfl, hu⟩ | ⟨rfl, hv⟩
        · -- v = root, u ≠ root; then u's only neighbor is root, so w = root = v!
          rcases h2 with ⟨h, _⟩ | ⟨rfl, _⟩
          · exact hu h
          · exact hv_ne_w rfl
        · -- u = root, v ≠ root, w ≠ root; now look at the next step from w!
          cases w2 with
          | nil =>
            -- w = v, contradiction
            exact hv_ne_w rfl
          | cons h3 w3 =>
            rename_i z
            -- h2 : T.Adj root w, so w ≠ root; h3 : T.Adj w z, so z = root = u!
            have hw : w ≠ root := by
              rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd rfl h
            have hz : z = root := by rcases h3 with ⟨h, _⟩ | ⟨rfl, _⟩ <;> [exact absurd h hw; rfl]
            subst hz
            -- Now u = root appears twice in c.support.tail!
            have htail := hc.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
              List.mem_cons] at htail
            exact htail.1 (Or.inr (SimpleGraph.Walk.start_mem_support w3))
  let hubs : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => v.1 < k)
  let bag : Fin m → Finset (Fin N) := fun t => insert ⟨k + t.1, by omega⟩ hubs
  have hhubs_card : hubs.card = k := by
    refine Finset.card_eq_of_equiv_fin ?_
    exact ⟨fun ⟨v, hv⟩ => ⟨v.1, (Finset.mem_filter.mp hv).2⟩,
      fun i => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩,
      fun ⟨v, _⟩ => by ext; rfl, fun i => by ext; rfl⟩
  have hbag_card : ∀ t : Fin m, (bag t).card = k + 1 := by
    intro t
    have hnot : (⟨k + t.1, by omega⟩ : Fin N) ∉ hubs := by
      simp [hubs]
    rw [Finset.card_insert_of_notMem hnot, hhubs_card]
  let td : TreeDecomposition (hubGraph N k) :=
    { ι := Fin m
      fintypeι := inferInstance
      decEqι := inferInstance
      T := T
      isTree := ⟨hT_conn, hT_acyc⟩
      bag := bag
      cover_vert := fun v => by
        by_cases hv : v.1 < k
        · exact ⟨root, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
        · refine ⟨⟨v.1 - k, by omega⟩, Finset.mem_insert.mpr (Or.inl ?_)⟩
          ext; simp; omega
      cover_edge := fun u v huv => by
        rcases huv.2 with hu | hv
        · by_cases hv' : v.1 < k
          · exact ⟨root,
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩)⟩
          · refine ⟨⟨v.1 - k, by omega⟩,
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
              Finset.mem_insert.mpr (Or.inl ?_)⟩
            ext; simp; omega
        · by_cases hu' : u.1 < k
          · exact ⟨root,
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩),
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
          · refine ⟨⟨u.1 - k, by omega⟩,
              Finset.mem_insert.mpr (Or.inl ?_),
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
            ext; simp; omega
      connected_bags := fun v => by
        by_cases hv : v.1 < k
        · -- v is in every bag, so induced subgraph is all of T
          have hmem : ∀ t : Fin m, v ∈ bag t := fun t =>
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          haveI : Nonempty { t : Fin m | v ∈ bag t } := ⟨⟨root, hmem root⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
          obtain ⟨w⟩ := hT_conn.preconnected x y
          exact ⟨w.induce { t : Fin m | v ∈ bag t } (fun t _ => hmem t)⟩
        · -- v is in only the single bag t_v = v - k
          have huniq : ∀ t : Fin m, v ∈ bag t → t = ⟨v.1 - k, by omega⟩ := by
            intro t ht
            rcases Finset.mem_insert.mp ht with h | h
            · ext; have h' : k + t.1 = v.1 := (congrArg Fin.val h).symm; dsimp; omega
            · exact absurd (Finset.mem_filter.mp h).2 hv
          have : Nonempty { t : Fin m | v ∈ bag t } :=
            ⟨⟨⟨v.1 - k, by omega⟩, by
              simp only [Set.mem_setOf_eq, bag, Finset.mem_insert]
              left; exact Fin.ext (by dsimp; omega)⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
          have hxy : x = y := (huniq x hx).trans (huniq y hy).symm
          subst hxy
          exact SimpleGraph.Reachable.refl _ }
  refine ⟨td, ?_⟩
  unfold TreeDecomposition.width
  apply Finset.sup_le
  intro t _
  change (bag t).card - 1 ≤ k
  rw [hbag_card t]
  omega

lemma hubGraph_vertex_connected {N k : ℕ} (hk : k < N) :
    IsVertexConnected (hubGraph N k) k := by
  intro S hS
  have hnonempty : Nonempty { v : Fin N | v ∉ S } := by
    have hlt : S.card < (Finset.univ : Finset (Fin N)).card := by simp; omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · -- By pigeonhole, some hub h (with h.1 < k) is not in S
    let hubs : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.1 < k)
    have hhubs_card : hubs.card = k := by
      refine Finset.card_eq_of_equiv_fin ?_
      exact ⟨fun ⟨w, hw⟩ => ⟨w.1, (Finset.mem_filter.mp hw).2⟩,
        fun i => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩,
        fun ⟨w, _⟩ => by ext; rfl, fun i => by ext; rfl⟩
    have hlt : S.card < hubs.card := by omega
    obtain ⟨h, hh_hub, hh_notS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hh_lt : h.1 < k := (Finset.mem_filter.mp hh_hub).2
    have hstep1 : (hubGraph N k |>.induce { w : Fin N | w ∉ S }).Reachable ⟨u, hu⟩ ⟨h, hh_notS⟩ := by
      by_cases huh : u = h
      · subst huh; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨huh, Or.inr hh_lt⟩
    have hstep2 : (hubGraph N k |>.induce { w : Fin N | w ∉ S }).Reachable ⟨h, hh_notS⟩ ⟨v, hv⟩ := by
      by_cases hhv : h = v
      · subst hhv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hhv, Or.inl hh_lt⟩
    exact hstep1.trans hstep2

/-- `hubGraph N q` is generically infinitesimally rigid in `ℝ^q` for all `q ≤ N - 1`. -/
lemma hubGraph_generically_rigid {N q : ℕ} (hq : q + 1 ≤ N) :
    IsGenericallyRigid (hubGraph N q) q := by
  -- Use genRankPhi (hubGraph N q) (q + 1) = N + genericRigidityRank (hubGraph N q) q
  -- Suffices to show genRankPhi (hubGraph N q) (q + 1) = N * (q + 1) - (q + 1) * q / 2
  have hcard_phys : Fintype.card (PhysicalIndex (hubGraph N q)) =
      N * (q + 1) - (q + 1) * q / 2 := by
    unfold PhysicalIndex
    rw [Fintype.card_sum, Fintype.card_fin,
        card_orientedEdge_eq_edgeFinset_card, hubGraph_edge_card (by omega)]
    have hle1 : q * (q + 1) / 2 ≤ N * q := by
      have : q * (q + 1) ≤ 2 * (N * q) := by nlinarith
      omega
    have hcomm : (q + 1) * q = q * (q + 1) := mul_comm _ _
    have hcomm2 : q * N = N * q := mul_comm _ _
    rw [Nat.mul_succ N q, hcomm, hcomm2]
    omega
  -- Evaluate phiMat (hubGraph N q) at Vandermonde matrix U a j = (a.1 : ℝ) ^ j.1
  let U : Matrix (Fin N) (Fin (q + 1)) ℝ := fun a j => (a.1 : ℝ) ^ j.1
  have hinj : Function.Injective (phiMat (hubGraph N q) U).mulVec := by
    intro c₁ c₂ hc
    suffices h0 : ∀ c, (phiMat (hubGraph N q) U).mulVec c = 0 → c = 0 by
      exact sub_eq_zero.mp (h0 (c₁ - c₂) (by rw [Matrix.mulVec_sub, hc, sub_self]))
    intro c hc0
    let C : Matrix (Fin N) (Fin N) ℝ := ∑ idx, c idx • symmBasis (hubGraph N q) idx
    have hC_mem : C ∈ GraphSymmSet (hubGraph N q) := by
      refine ⟨?_, fun i j hij hnot => ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_sum]
        apply Finset.sum_congr rfl; intro idx _
        rw [Matrix.transpose_smul, (symmBasis_mem _ idx).1]
      · dsimp only [C]
        rw [Matrix.sum_apply]
        apply Finset.sum_eq_zero; intro idx _
        rw [Matrix.smul_apply, (symmBasis_mem _ idx).2 i j hij hnot, smul_zero]
    have hCU : C * U = 0 := by
      ext i j
      have hphi := phiMat_mulVec_eq (hubGraph N q) U c i j
      have h1 : (C * U) i j = (phiMat (hubGraph N q) U).mulVec c (i, j) := by
        dsimp only [C]
        convert hphi.symm
      rw [h1, congrFun hc0 (i, j)]
      rfl
    -- Step 1: For every non-hub a (a.1 ≥ q), row a of C is 0
    have hnonhub : ∀ a : Fin N, q ≤ a.1 → ∀ b : Fin N, C a b = 0 := by
      intro a ha
      -- Active columns in row a are idx : Fin (q + 1) ↦ if k < q then k else a
      let cols : Fin (q + 1) → Fin N := fun k =>
        if h : k.1 < q then ⟨k.1, by omega⟩ else a
      have hcols_inj : Function.Injective cols := by
        intro k₁ k₂ hk
        simp only [cols] at hk
        split_ifs at hk with h1 h2 h3
        · have hk' := congrArg Fin.val hk; dsimp only at hk'; exact Fin.ext hk'
        · exfalso; have hk' := congrArg Fin.val hk; dsimp only at hk'; omega
        · exfalso; have hk' := congrArg Fin.val hk; dsimp only at hk'; omega
        · ext; omega
      -- Vandermonde submatrix V = U.submatrix cols id is invertible
      let V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Matrix.vandermonde (fun k => ((cols k).1 : ℝ))
      have hV_det : V.det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        apply Finset.prod_ne_zero_iff.mpr; intro i _
        apply Finset.prod_ne_zero_iff.mpr; intro j hj
        have hij : i < j := (Finset.mem_Ioi.mp hj)
        have hne : cols i ≠ cols j := fun h => ne_of_lt hij (hcols_inj h)
        have hne_val : (cols i).1 ≠ (cols j).1 := fun h => hne (Fin.ext h)
        exact sub_ne_zero.mpr (by exact_mod_cast hne_val.symm)
      -- Row vector r k = C a (cols k) satisfies Vᵀ.mulVec r = 0
      let r : Fin (q + 1) → ℝ := fun k => C a (cols k)
      have hrV : Vᵀ.mulVec r = 0 := by
        ext j
        have hCU_aj : (C * U) a j = 0 := congrFun (congrFun hCU a) j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde, r, Pi.zero_apply]
        rw [← hCU_aj, Matrix.mul_apply]
        -- Only terms with b ∈ range cols are nonzero
        have hsupp : ∀ b : Fin N, b ∉ Finset.univ.image cols → C a b * U b j = 0 := by
          intro b hb
          have hba : a ≠ b := by
            intro h; subst h; apply hb
            exact Finset.mem_image.mpr ⟨⟨q, Nat.lt_succ_self q⟩, Finset.mem_univ _, by simp [cols]⟩
          have hb_ge : q ≤ b.1 := by
            by_contra hlt; push_neg at hlt
            apply hb
            exact Finset.mem_image.mpr ⟨⟨b.1, by omega⟩, Finset.mem_univ _, by simp [cols, hlt]⟩
          have hnot_adj : ¬ (hubGraph N q).Adj a b := by
            simp [hubGraph]; intro _; omega
          rw [hC_mem.2 a b hba hnot_adj, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols)) (fun b _ hb => hsupp b hb)]
        rw [Finset.sum_image (fun x _ y _ h => hcols_inj h)]
        apply Finset.sum_congr rfl; intro k _
        simp [U, mul_comm]
      have hr0 : r = 0 := by
        have hVt : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hV_det
        have h1 := congrArg Vᵀ⁻¹.mulVec hrV
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVt, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      intro b
      by_cases hb : b.1 < q
      · have := congrFun hr0 ⟨b.1, by omega⟩
        simpa [r, cols, hb] using this
      · by_cases hba : a = b
        · subst hba
          have := congrFun hr0 ⟨q, Nat.lt_succ_self q⟩
          simpa [r, cols] using this
        · exact hC_mem.2 a b hba (by simp [hubGraph]; intro _; omega)
    -- Step 2: For every hub a (a.1 < q), row a of C is also 0
    have hC0 : C = 0 := by
      ext a b
      by_cases ha : q ≤ a.1
      · exact hnonhub a ha b
      · push Not at ha
        by_cases hb : q ≤ b.1
        · have hsym : C a b = C b a := (congrFun (congrFun hC_mem.1 a) b).symm
          rw [hsym]; exact hnonhub b hb a
        · push Not at hb
          -- Row a is supported on {0, ..., q-1} ⊆ {0, ..., q}
          let V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Matrix.vandermonde (fun k : Fin (q + 1) => (k.1 : ℝ))
          have hV_det : V.det ≠ 0 := by
            rw [Matrix.det_vandermonde]
            apply Finset.prod_ne_zero_iff.mpr; intro i _
            apply Finset.prod_ne_zero_iff.mpr; intro j hj
            have hij : i < j := Finset.mem_Ioi.mp hj
            have hij' : i.1 ≠ j.1 := ne_of_lt hij
            exact sub_ne_zero.mpr (by exact_mod_cast hij'.symm)
          let r : Fin (q + 1) → ℝ := fun k => C a ⟨k.1, by omega⟩
          have hrV : Vᵀ.mulVec r = 0 := by
            ext j
            have hCU_aj : (C * U) a j = 0 := congrFun (congrFun hCU a) j
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde, r, Pi.zero_apply]
            rw [← hCU_aj, Matrix.mul_apply]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin N => c.1 < q + 1)]
            have hrest : ∑ c ∈ Finset.univ.filter (fun c : Fin N => ¬ c.1 < q + 1), C a c * U c j = 0 := by
              apply Finset.sum_eq_zero; intro c hc
              have hc_ge : q ≤ c.1 := by
                have := (Finset.mem_filter.mp hc).2; omega
              have hsym : C a c = C c a := (congrFun (congrFun hC_mem.1 a) c).symm
              rw [hsym, hnonhub c hc_ge a, zero_mul]
            rw [hrest, add_zero]
            refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
            · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro c hc; exact ⟨⟨c.1, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩
            · intro k _; simp [U, mul_comm]
          have hr0 : r = 0 := by
            have hVt : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hV_det
            have h1 := congrArg Vᵀ⁻¹.mulVec hrV
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVt, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
            exact h1
          have := congrFun hr0 ⟨b.1, by omega⟩
          simpa [r] using this
    -- Step 3: C = 0 implies c = 0 (since symmBasis is linearly independent)
    ext idx
    cases idx with
    | inl a =>
      have h0 : C a a = 0 := congrFun (congrFun hC0 a) a
      rw [Pi.zero_apply, ← h0]
      dsimp only [C]
      rw [Matrix.sum_apply, Fintype.sum_sum_type]
      have h1 : ∑ b : Fin N, (c (Sum.inl b) • symmBasis (hubGraph N q) (Sum.inl b)) a a = c (Sum.inl a) := by
        rw [Finset.sum_eq_single a]
        · rw [Matrix.smul_apply, smul_eq_mul]; simp [symmBasis]
        · intro b _ hb; rw [Matrix.smul_apply, smul_eq_mul]; simp [symmBasis, hb.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      have h2 : ∑ e : OrientedEdge (hubGraph N q),
          (c (Sum.inr e) • symmBasis (hubGraph N q) (Sum.inr e)) a a = 0 := by
        apply Finset.sum_eq_zero; intro e _
        have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
        rw [Matrix.smul_apply, smul_eq_mul]
        dsimp only [symmBasis]
        split_ifs with h
        · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (h1.symm.trans h2)
          · exact hne (h2.symm.trans h1)
        · simp
      rw [h1, h2, add_zero]
    | inr e =>
      have h0 : C e.1.1 e.1.2 = 0 := congrFun (congrFun hC0 e.1.1) e.1.2
      rw [Pi.zero_apply, ← h0]
      dsimp only [C]
      rw [Matrix.sum_apply, Fintype.sum_sum_type]
      have h1 : ∑ b : Fin N, (c (Sum.inl b) • symmBasis (hubGraph N q) (Sum.inl b)) e.1.1 e.1.2 = 0 := by
        apply Finset.sum_eq_zero; intro b _
        rw [Matrix.smul_apply, smul_eq_mul]
        dsimp only [symmBasis]
        split_ifs with h
        · exfalso; exact ne_of_lt e.2.1 (h.1.trans h.2.symm)
        · simp
      have h2 : ∑ e' : OrientedEdge (hubGraph N q),
          (c (Sum.inr e') • symmBasis (hubGraph N q) (Sum.inr e')) e.1.1 e.1.2 = c (Sum.inr e) := by
        rw [Finset.sum_eq_single e]
        · rw [Matrix.smul_apply, smul_eq_mul]; simp [symmBasis]
        · intro e' _ hne
          rw [Matrix.smul_apply, smul_eq_mul]
          dsimp only [symmBasis]
          split_ifs with h
          · exfalso; apply hne; apply Subtype.ext
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1.symm h2.symm
            · exact absurd (h1 ▸ h2 ▸ e'.2.1) (not_lt.mpr e.2.1.le)
          · simp
        · intro h; exact absurd (Finset.mem_univ e) h
      rw [h1, h2, zero_add]
  have hrankU : (phiMat (hubGraph N q) U).rank = N * (q + 1) - (q + 1) * q / 2 := by
    change Module.finrank ℝ (LinearMap.range (phiMat (hubGraph N q) U).mulVecLin) = _
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, hcard_phys]
  have hgen_ge : N * (q + 1) - (q + 1) * q / 2 ≤ genRankPhi (hubGraph N q) (q + 1) := by
    rw [← hrankU, ← phiMatRank_eq_rank]; exact phiMat_rank_le_genRankPhi (hubGraph N q) U
  have hgen_le : genRankPhi (hubGraph N q) (q + 1) ≤ N * (q + 1) - (q + 1) * q / 2 := by
    have htop := genRankPhi_top (N := N) (r := q + 1) hq
    simp only [Nat.add_sub_cancel] at htop
    rw [← htop]
    obtain ⟨U', hU'⟩ := exists_max_phiMat_rank (k := q + 1) (hubGraph N q)
    rw [← hU']
    have hle : phiMatRank (hubGraph N q) U' ≤ phiMatRank (⊤ : SimpleGraph (Fin N)) U' := by
      rw [phiMatRank_eq_rank, phiMatRank_eq_rank]
      apply Submodule.finrank_mono
      rintro v ⟨c, rfl⟩
      have hmem : ∃ C ∈ GraphSymmSet (hubGraph N q),
          C * U' = fun i j => (phiMat (hubGraph N q) U').mulVec c (i, j) := by
        refine ⟨∑ idx, c idx • symmBasis (hubGraph N q) idx, ?_, ?_⟩
        · refine ⟨?_, fun i j hij hnot => ?_⟩
          · rw [Matrix.IsSymm, Matrix.transpose_sum]
            apply Finset.sum_congr rfl; intro idx _
            rw [Matrix.transpose_smul, (symmBasis_mem _ idx).1]
          · rw [Matrix.sum_apply]
            apply Finset.sum_eq_zero; intro idx _
            rw [Matrix.smul_apply, (symmBasis_mem _ idx).2 i j hij hnot, smul_zero]
        · ext i j
          convert (phiMat_mulVec_eq (hubGraph N q) U' c i j).symm
      obtain ⟨C, hC, hCU⟩ := hmem
      obtain ⟨c', hc'⟩ := (mem_range_phiMat_iff (⊤ : SimpleGraph (Fin N)) U' _).mpr
        ⟨C, ⟨hC.1, fun i j hij h => absurd (by simp [hij]) h⟩, hCU⟩
      refine ⟨c', ?_⟩
      ext ⟨i, j⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← congrFun hc' (i, j)]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    exact le_trans hle (phiMat_rank_le_genRankPhi ⊤ U')
  have hgen_eq : genRankPhi (hubGraph N q) (q + 1) = N * (q + 1) - (q + 1) * q / 2 :=
    le_antisymm hgen_le hgen_ge
  rw [genRankPhi_eq_add_genericRigidityRank] at hgen_eq
  unfold IsGenericallyRigid
  have hle1 : q * (q + 1) / 2 ≤ N * q := by
    have : q * (q + 1) ≤ 2 * (N * q) := by nlinarith
    omega
  have hcomm : (q + 1) * q = q * (q + 1) := mul_comm _ _
  have hcomm2 : q * N = N * q := mul_comm _ _
  rw [hcomm, Nat.mul_succ] at hgen_eq
  rw [hcomm2]
  omega

/-! ### Part 4: Treewidth leaf-elimination and edge bound -/

/-- A finite tree with at least 2 vertices has a leaf (vertex of degree 1). -/
lemma isTree_exists_leaf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card ι) :
    ∃ l : ι, T.degree l = 1 := by
  have hsum : ∑ v : ι, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedges : T.edgeFinset.card + 1 = Fintype.card ι := hT.card_edgeFinset
  -- Every vertex has degree ≥ 1 since T is connected and has ≥ 2 vertices
  have hdeg_pos : ∀ v : ι, 1 ≤ T.degree v := by
    intro v
    obtain ⟨w, hvw⟩ : ∃ w : ι, w ≠ v := by
      by_contra h; push_neg at h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
      omega
    obtain ⟨p⟩ := hT.1.preconnected v w
    cases p with
    | nil => exact absurd rfl hvw
    | cons hadj _ =>
      rename_i u _
      have hmem : u ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v u).mpr hadj
      exact Finset.card_pos.mpr ⟨u, hmem⟩
  by_contra hno
  push_neg at hno
  have hdeg_ge2 : ∀ v : ι, 2 ≤ T.degree v := fun v => by
    have h1 := hdeg_pos v
    have h2 := hno v
    omega
  have hsum_ge : 2 * Fintype.card ι ≤ ∑ v : ι, T.degree v := by
    calc 2 * Fintype.card ι
        = ∑ _v : ι, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : ι, T.degree v := Finset.sum_le_sum fun v _ => hdeg_ge2 v
  omega

/-- Deleting a leaf from a finite tree leaves a tree. -/
lemma isTree_delete_leaf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} [DecidableRel T.Adj] (hT : T.IsTree) {l : ι} (hl : T.degree l = 1)
    (hcard : 2 ≤ Fintype.card ι) :
    (T.induce { t : ι | t ≠ l }).IsTree := by
  let S : Set ι := { t : ι | t ≠ l }
  have hne : Nonempty S := by
    obtain ⟨w, hw⟩ : ∃ w : ι, w ≠ l := by
      by_contra h; push_neg at h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
      omega
    exact ⟨⟨w, hw⟩⟩
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩, ?_⟩
  · -- Any simple path in T between x, y ≠ l cannot pass through leaf l!
    obtain ⟨w⟩ := hT.1.preconnected x y
    let p := w.toPath
    have hnot : l ∉ p.1.support := by
      intro hmem
      have hnd := p.2.support_nodup
      -- Look at neighbors of l in p: since l ≠ x and l ≠ y, l is an internal vertex of p,
      -- so it has two distinct neighbors in T, contradicting T.degree l = 1!
      have hdeg2 : 2 ≤ T.degree l := by
        -- Split p at l
        let hsplit := p.1.takeUntil l hmem
        let hdrop := p.1.dropUntil l hmem
        have htake_ne : ¬ hsplit.Nil := fun hnil => hx (SimpleGraph.Walk.Nil.eq hnil)
        have hdrop_ne : ¬ hdrop.Nil := fun hnil => hy (SimpleGraph.Walk.Nil.eq hnil).symm
        let u := hsplit.reverse.snd
        let v := hdrop.snd
        have hu_adj : T.Adj l u := hsplit.reverse.adj_snd (by simpa using htake_ne)
        have hv_adj : T.Adj l v := hdrop.adj_snd hdrop_ne
        have huv : u ≠ v := by
          intro huv_eq
          have hcat : hsplit.append hdrop = p.1 := p.1.take_spec hmem
          have hsupp : p.1.support = hsplit.support ++ hdrop.support.tail := by
            rw [← hcat, SimpleGraph.Walk.support_append]
          have hu_mem : u ∈ hsplit.support := by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
            cases hr : hsplit.reverse with
            | nil => exact absurd (by rw [← hsplit.reverse_reverse, hr]; exact .nil) htake_ne
            | cons hadj rest =>
              simp only [u, hr, SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons, List.mem_cons]
              exact Or.inr (SimpleGraph.Walk.start_mem_support rest)
          have hv_mem : v ∈ hdrop.support.tail := by
            cases hd : hdrop with
            | nil => exact absurd (by rw [hd]; exact SimpleGraph.Walk.Nil.nil) hdrop_ne
            | cons hadj rest =>
              simp only [v, hd, SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons, List.tail_cons]
              exact SimpleGraph.Walk.start_mem_support rest
          rw [hsupp] at hnd
          have hdisj := List.nodup_append.mp hnd
          exact hdisj.2.2 u hu_mem v hv_mem huv_eq
        have hsub : ({u, v} : Finset ι) ⊆ T.neighborFinset l := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset T l u).mpr hu_adj
          · exact (SimpleGraph.mem_neighborFinset T l v).mpr hv_adj
        calc 2 = ({u, v} : Finset ι).card := (Finset.card_pair huv).symm
          _ ≤ (T.neighborFinset l).card := Finset.card_le_card hsub
          _ = T.degree l := rfl
      omega
    exact ⟨p.1.induce S (fun t ht => fun htl => hnot (htl ▸ ht))⟩
  · -- Subgraph of acyclic graph is acyclic
    intro v c hc
    exact hT.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := T) S).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := T) S).injective)

/-- Every graph with treewidth `≤ w` (and `N ≥ 1`) has a vertex of degree `≤ w`. -/
lemma exists_degree_le_of_treewidth {N w : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N))
    (htw : HasTreewidthLe G w) : ∃ v : Fin N, G.degree v ≤ w := by
  obtain ⟨td, htd⟩ := htw
  -- Strong induction on the number of bags
  suffices h : ∀ n : ℕ, ∀ (td : TreeDecomposition G), Fintype.card td.ι = n → td.width ≤ w →
      ∃ v : Fin N, G.degree v ≤ w from h (Fintype.card td.ι) td rfl htd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro td hn hwidth
    classical
    have hpos : 0 < n := by
      rw [← hn]
      obtain ⟨t, _⟩ := td.cover_vert ⟨0, hN⟩
      exact Fintype.card_pos_iff.mpr ⟨t⟩
    by_cases h1 : n = 1
    · -- Only 1 bag: it contains all vertices of Fin N!
      obtain ⟨t0, _⟩ := td.cover_vert ⟨0, hN⟩
      have hall : ∀ v : Fin N, v ∈ td.bag t0 := by
        intro v
        obtain ⟨t, ht⟩ := td.cover_vert v
        have huniq : t = t0 := Fintype.card_le_one_iff.mp (by omega) t t0
        exact huniq ▸ ht
      have hcard_bag : N ≤ (td.bag t0).card := by
        calc N = (Finset.univ : Finset (Fin N)).card := by simp
          _ ≤ (td.bag t0).card := Finset.card_le_card fun v _ => hall v
      have hle_w : (td.bag t0).card - 1 ≤ w :=
        le_trans (Finset.le_sup (f := fun t => (td.bag t).card - 1) (Finset.mem_univ t0)) hwidth
      refine ⟨⟨0, hN⟩, ?_⟩
      have hdeg_lt : G.degree ⟨0, hN⟩ < N := by
        have hsub : G.neighborFinset ⟨0, hN⟩ ⊆ Finset.univ.erase ⟨0, hN⟩ := by
          intro u hu
          exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G _ _).mp hu).ne', Finset.mem_univ u⟩
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard_le
        have hdeg_eq : G.degree ⟨0, hN⟩ = (G.neighborFinset ⟨0, hN⟩).card := rfl
        omega
      omega
    · -- n ≥ 2: pick a leaf l of td.T and its unique neighbor p
      have hge2 : 2 ≤ Fintype.card td.ι := by omega
      obtain ⟨l, hl⟩ := isTree_exists_leaf td.isTree hge2
      obtain ⟨p, hp_mem⟩ := Finset.card_eq_one.mp hl
      have hlp : td.T.Adj l p := (SimpleGraph.mem_neighborFinset td.T l p).mp (hp_mem ▸ Finset.mem_singleton_self p)
      have hlp_ne : l ≠ p := td.T.ne_of_adj hlp
      have hp_uniq : ∀ t : td.ι, td.T.Adj l t → t = p := by
        intro t ht
        have : t ∈ ({p} : Finset td.ι) := hp_mem ▸ (SimpleGraph.mem_neighborFinset td.T l t).mpr ht
        exact Finset.mem_singleton.mp this
      by_cases hsub : td.bag l ⊆ td.bag p
      · -- Delete leaf l and apply IH
        let S : Set td.ι := { t : td.ι | t ≠ l }
        let td' : TreeDecomposition G :=
          { ι := S
            fintypeι := inferInstance
            decEqι := inferInstance
            T := td.T.induce S
            isTree := isTree_delete_leaf td.isTree hl hge2
            bag := fun t => td.bag t.1
            cover_vert := fun v => by
              obtain ⟨t, ht⟩ := td.cover_vert v
              by_cases htl : t = l
              · exact ⟨⟨p, hlp_ne.symm⟩, hsub (htl ▸ ht)⟩
              · exact ⟨⟨t, htl⟩, ht⟩
            cover_edge := fun u v huv => by
              obtain ⟨t, hu, hv⟩ := td.cover_edge u v huv
              by_cases htl : t = l
              · exact ⟨⟨p, hlp_ne.symm⟩, hsub (htl ▸ hu), hsub (htl ▸ hv)⟩
              · exact ⟨⟨t, htl⟩, hu, hv⟩
            connected_bags := fun v => by
              have hne : Nonempty { t : S | v ∈ td.bag t.1 } := by
                obtain ⟨t, ht⟩ := td.cover_vert v
                by_cases htl : t = l
                · exact ⟨⟨⟨p, hlp_ne.symm⟩, hsub (htl ▸ ht)⟩⟩
                · exact ⟨⟨⟨t, htl⟩, ht⟩⟩
              refine ⟨fun ⟨⟨x, hxS⟩, hxv⟩ ⟨⟨y, hyS⟩, hyv⟩ => ?_⟩
              obtain ⟨w⟩ := (td.connected_bags v).preconnected ⟨x, hxv⟩ ⟨y, hyv⟩
              let p0 := w.toPath
              -- Show l is not in the support of p0 (otherwise l would be an internal vertex of a simple path in T!)
              have hnotl : ∀ t ∈ p0.1.support, t.1 ≠ l := by
                intro ⟨t, ht⟩ hmem htl
                -- Embed p0 into td.T: it's a path in td.T from x ≠ l to y ≠ l passing through leaf l
                let pT : td.T.Walk x y := p0.1.map (SimpleGraph.Embedding.induce { t : td.ι | v ∈ td.bag t }).toHom
                have hpT_path : pT.IsPath :=
                  p0.2.map (SimpleGraph.Embedding.induce (G := td.T) { t : td.ι | v ∈ td.bag t }).injective
                have hmemT : l ∈ pT.support :=
                  (SimpleGraph.Walk.support_map _ _).symm ▸ List.mem_map.mpr ⟨⟨t, ht⟩, hmem, htl⟩
                let htake := pT.takeUntil l hmemT
                let hdrop := pT.dropUntil l hmemT
                have htake_ne : ¬ htake.Nil := fun hnil => hxS (SimpleGraph.Walk.Nil.eq hnil)
                have htake_rev_ne : ¬ htake.reverse.Nil := fun hnil => hxS (SimpleGraph.Walk.Nil.eq hnil).symm
                have hdrop_ne : ¬ hdrop.Nil := fun hnil => hyS (SimpleGraph.Walk.Nil.eq hnil).symm
                let u1 := htake.reverse.snd
                let u2 := hdrop.snd
                have hu1 : u1 = p := hp_uniq u1 (htake.reverse.adj_snd htake_rev_ne)
                have hu2 : u2 = p := hp_uniq u2 (hdrop.adj_snd hdrop_ne)
                have hnd := hpT_path.support_nodup
                have hcat : htake.append hdrop = pT := pT.take_spec hmemT
                have hsupp : pT.support = htake.support ++ hdrop.support.tail := by
                  rw [← hcat, SimpleGraph.Walk.support_append]
                have hu1_mem : u1 ∈ htake.support := by
                  rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
                  cases hr : htake.reverse with
                  | nil => exact absurd (by rw [← htake.reverse_reverse, hr]; exact .nil) htake_ne
                  | cons hadj rest =>
                    simp only [u1, hr, SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons, List.mem_cons]
                    exact Or.inr (SimpleGraph.Walk.start_mem_support rest)
                have hu2_mem : u2 ∈ hdrop.support.tail := by
                  cases hd : hdrop with
                  | nil => exact absurd (by rw [hd]; exact SimpleGraph.Walk.Nil.nil) hdrop_ne
                  | cons hadj rest =>
                    simp only [u2, hd, SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons, List.tail_cons]
                    exact SimpleGraph.Walk.start_mem_support rest
                rw [hsupp] at hnd
                have hdisj := List.nodup_append.mp hnd
                exact hdisj.2.2 p (by rw [← hu1]; exact hu1_mem) p (by rw [← hu2]; exact hu2_mem) rfl
              -- Lift p0 to a walk in (td.T.induce S).induce { t | v ∈ bag t }
              let pT := p0.1.map (SimpleGraph.Embedding.induce { t : td.ι | v ∈ td.bag t }).toHom
              have hpT_mem : ∀ t ∈ pT.support, t ∈ S ∧ v ∈ td.bag t := by
                intro t ht
                rw [SimpleGraph.Walk.support_map] at ht
                obtain ⟨⟨t', ht'⟩, hmem', rfl⟩ := List.mem_map.mp ht
                exact ⟨hnotl ⟨t', ht'⟩ hmem', ht'⟩
              let wS := pT.induce S (fun t ht => (hpT_mem t ht).1)
              have hind_mem : ∀ {u v' : td.ι} (q : td.T.Walk u v') (hq : ∀ x ∈ q.support, x ∈ S)
                  (t : S), t ∈ (q.induce S hq).support → t.1 ∈ q.support := by
                intro u v' q
                induction q with
                | nil =>
                  intro hq t ht
                  simp only [SimpleGraph.Walk.induce_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                  simp [ht]
                | cons hadj rest ih =>
                  intro hq t ht
                  simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at ht ⊢
                  rcases ht with rfl | ht'
                  · exact Or.inl rfl
                  · exact Or.inr (ih _ t ht')
              have hwS_mem : ∀ t ∈ wS.support, v ∈ td.bag t.1 := by
                intro t ht
                exact (hpT_mem t.1 (hind_mem pT _ t ht)).2
              exact ⟨wS.induce { t : S | v ∈ td.bag t.1 } hwS_mem⟩ }
        have hcard' : Fintype.card td'.ι < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := l) (by simp [S])
        have hwidth' : td'.width ≤ w := by
          unfold TreeDecomposition.width
          apply Finset.sup_le; intro t _
          exact le_trans (Finset.le_sup (f := fun s => (td.bag s).card - 1) (Finset.mem_univ t.1)) hwidth
        exact ih (Fintype.card td'.ι) hcard' td' rfl hwidth'
      · -- There is a vertex v ∈ td.bag l \ td.bag p; all neighbors of v in G lie in td.bag l!
        obtain ⟨v, hv_l, hv_notp⟩ := Finset.not_subset.mp hsub
        refine ⟨v, ?_⟩
        -- Show v appears ONLY in bag l
        have hv_only_l : ∀ t : td.ι, v ∈ td.bag t → t = l := by
          intro t ht
          by_contra htl
          obtain ⟨w⟩ := (td.connected_bags v).preconnected ⟨l, hv_l⟩ ⟨t, ht⟩
          let p0 := w.toPath
          cases hwalk : p0.1 with
          | nil => exact htl rfl
          | @cons _ u _ hadj rest =>
            have hup : u.1 = p := hp_uniq u.1 hadj
            exact hv_notp (hup ▸ u.2)
        have hnbr_sub : G.neighborFinset v ⊆ (td.bag l).erase v := by
          intro u hu
          have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
          obtain ⟨t, hvt, hut⟩ := td.cover_edge v u huv
          have htl : t = l := hv_only_l t hvt
          exact Finset.mem_erase.mpr ⟨huv.ne', htl ▸ hut⟩
        have hle_bag : G.degree v ≤ (td.bag l).card - 1 := by
          calc G.degree v = (G.neighborFinset v).card := rfl
            _ ≤ ((td.bag l).erase v).card := Finset.card_le_card hnbr_sub
            _ = (td.bag l).card - 1 := Finset.card_erase_of_mem hv_l
        exact le_trans hle_bag
          (le_trans (Finset.le_sup (f := fun t => (td.bag t).card - 1) (Finset.mem_univ l)) hwidth)

/-- Iterated edge bound for treewidth: if `HasTreewidthLe G w` and `w ≤ N - 1`, then
`G.edgeFinset.card ≤ w * N - w * (w + 1) / 2`. -/
lemma edge_card_le_of_treewidth {N w : ℕ} (G : SimpleGraph (Fin N))
    (htw : HasTreewidthLe G w) (hw : w ≤ N - 1) :
    G.edgeFinset.card ≤ w * N - w * (w + 1) / 2 := by
  induction N with
  | zero =>
    have h : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ => by
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    simp [h]
  | succ m ih =>
    by_cases hwm : w = m
    · -- w = m: complete graph has m*(m+1)/2 = w*(m+1) - w*(w+1)/2 edges
      subst hwm
      have htop : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin (w + 1))).edgeFinset.card :=
        Finset.card_le_card fun e he => by
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with
          | _ u v => exact G.ne_of_adj he
      have htop_card : (⊤ : SimpleGraph (Fin (w + 1))).edgeFinset.card =
          w * (w + 1) - w * (w + 1) / 2 := by
        have h1 : (⊤ : SimpleGraph (Fin (w + 1))) = hubGraph (w + 1) w := by
          ext u v; simp [hubGraph]
          intro huv
          by_cases hu : u.1 < w
          · exact Or.inl hu
          · have hu_eq : u.1 = w := by omega
            have hv_ne : v.1 ≠ w := fun h => huv (Fin.ext (hu_eq.trans h.symm))
            exact Or.inr (by omega)
        have hcard : (⊤ : SimpleGraph (Fin (w + 1))).edgeFinset.card =
            (hubGraph (w + 1) w).edgeFinset.card := by
          congr 1; ext e; simp only [SimpleGraph.mem_edgeFinset]; rw [h1]
        rw [hcard, hubGraph_edge_card (Nat.le_succ w)]
      omega
    · -- w ≤ m - 1: delete a vertex v of degree ≤ w and apply IH!
      have hw_le : w ≤ m - 1 := by omega
      obtain ⟨v, hv_deg⟩ := exists_degree_le_of_treewidth (Nat.succ_pos m) G htw
      -- Reindex Fin (m + 1) \ {v} ≃ Fin m via Fin.succAbove v
      let G' : SimpleGraph (Fin m) := G.comap (Fin.succAbove v)
      have htw' : HasTreewidthLe G' w := by
        obtain ⟨td, htd⟩ := htw
        let td' : TreeDecomposition G' :=
          { ι := td.ι
            fintypeι := td.fintypeι
            decEqι := td.decEqι
            T := td.T
            isTree := td.isTree
            bag := fun t => Finset.univ.filter (fun i : Fin m => v.succAbove i ∈ td.bag t)
            cover_vert := fun i => by
              obtain ⟨t, ht⟩ := td.cover_vert (v.succAbove i)
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
            cover_edge := fun i j hij => by
              obtain ⟨t, hi, hj⟩ := td.cover_edge (v.succAbove i) (v.succAbove j) hij
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
            connected_bags := fun i => by
              have hconn := td.connected_bags (v.succAbove i)
              have hne : Nonempty { t : td.ι | i ∈ Finset.univ.filter (fun j : Fin m => v.succAbove j ∈ td.bag t) } := by
                obtain ⟨⟨t, ht⟩⟩ := hconn.nonempty
                exact ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩⟩
              refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
              have hx' : v.succAbove i ∈ td.bag x :=
                (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun j : Fin m => v.succAbove j ∈ td.bag x) from hx)).2
              have hy' : v.succAbove i ∈ td.bag y :=
                (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun j : Fin m => v.succAbove j ∈ td.bag y) from hy)).2
              obtain ⟨w⟩ := hconn.preconnected ⟨x, hx'⟩ ⟨y, hy'⟩
              let f : (td.T.induce { t : td.ι | v.succAbove i ∈ td.bag t }) →g
                  (td.T.induce { t : td.ι | i ∈ Finset.univ.filter (fun j : Fin m => v.succAbove j ∈ td.bag t) }) :=
                { toFun := fun t => ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i, t.2⟩⟩
                  map_rel' := fun h => h }
              exact ⟨w.map f⟩ }
        refine ⟨td', ?_⟩
        unfold TreeDecomposition.width
        apply Finset.sup_le; intro t _
        have hcard_le : (td'.bag t).card ≤ (td.bag t).card := by
          calc (td'.bag t).card
              = ((td'.bag t).image v.succAbove).card :=
                (Finset.card_image_of_injective _ (Fin.succAbove_right_injective)).symm
            _ ≤ (td.bag t).card := Finset.card_le_card fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
                exact (Finset.mem_filter.mp hi).2
        exact le_trans (Nat.sub_le_sub_right hcard_le 1)
          (le_trans (Finset.le_sup (f := fun s => (td.bag s).card - 1) (Finset.mem_univ t)) htd)
      have hIH := ih G' htw' hw_le
      -- Count edges of G = edges of G' + degree of v
      have hedge_split : G.edgeFinset.card = G'.edgeFinset.card + G.degree v := by
        let Ev := G.edgeFinset.filter (fun e => v ∈ e)
        let Enotv := G.edgeFinset.filter (fun e => v ∉ e)
        have hpart : G.edgeFinset.card = Enotv.card + Ev.card := by
          have hunion : Enotv ∪ Ev = G.edgeFinset := by
            ext e; simp only [Enotv, Ev, Finset.mem_union, Finset.mem_filter]; tauto
          rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hEv : Ev.card = G.degree v := by
          symm
          refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
          · intro u hu
            exact Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp hu),
               Sym2.mem_mk_left v u⟩
          · intro u₁ _ u₂ _ h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact h2
            · exact h2.trans h1
          · intro e he
            have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
            have hve : v ∈ e := (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr heG, rfl⟩
              · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr heG.symm, Sym2.eq_swap⟩
        have hEnotv : Enotv.card = G'.edgeFinset.card := by
          symm
          refine Finset.card_bij (fun e _ => Sym2.map v.succAbove e) ?_ ?_ ?_
          · intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ i j =>
              refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              exact ⟨(Fin.succAbove_ne v i).symm, (Fin.succAbove_ne v j).symm⟩
          · intro e₁ _ e₂ _ h
            exact Sym2.map.injective Fin.succAbove_right_injective h
          · intro e he
            have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
            have hvnot : v ∉ e := (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with
            | _ a b =>
              have hva : a ≠ v := fun h => hvnot (h ▸ Sym2.mem_mk_left a b)
              have hvb : b ≠ v := fun h => hvnot (h ▸ Sym2.mem_mk_right a b)
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hva
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hvb
              exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr heG, rfl⟩
        rw [hpart, hEv, hEnotv]
      rw [hedge_split]
      have hIH' : G'.edgeFinset.card ≤ w * m - w * (w + 1) / 2 := by
        convert hIH using 2
        ext e; simp only [SimpleGraph.mem_edgeFinset]
      have hw1 : w + 1 ≤ m := by omega
      have hle_w : w * (w + 1) / 2 ≤ w * m := by
        have : w * (w + 1) ≤ 2 * (w * m) := by nlinarith
        omega
      have hmul_succ : w * (m + 1) = w * m + w := Nat.mul_succ w m
      omega

/-- Strict monotonicity of `w ↦ w * N - w * (w + 1) / 2` on `0 ≤ w ≤ N - 1`. -/
lemma edge_bound_strictMono {N w₁ w₂ : ℕ} (h12 : w₁ < w₂) (hw2 : w₂ ≤ N - 1) :
    w₁ * N - w₁ * (w₁ + 1) / 2 < w₂ * N - w₂ * (w₂ + 1) / 2 := by
  have hstep : ∀ w : ℕ, w + 1 ≤ N - 1 →
      w * N - w * (w + 1) / 2 < (w + 1) * N - (w + 1) * (w + 2) / 2 := by
    intro w hw
    have heven : ∀ n : ℕ, 2 ∣ n * (n + 1) := by
      intro n
      rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a * (n + 1), by rw [ha]; ring⟩
      · exact ⟨n * (a + 1), by rw [ha]; ring⟩
    obtain ⟨a, ha⟩ := heven w
    obtain ⟨b, hb⟩ := heven (w + 1)
    have h1 : w * (w + 1) / 2 = a := by rw [ha]; omega
    have h2 : (w + 1) * (w + 2) / 2 = b := by rw [hb]; omega
    rw [h1, h2]
    have hwN : w + 2 ≤ N := by omega
    have hab : b = a + (w + 1) := by nlinarith
    have hle1 : a ≤ w * N := by nlinarith
    have hle2 : b ≤ (w + 1) * N := by nlinarith
    have hmul : (w + 1) * N = w * N + N := by ring
    omega
  induction w₂ with
  | zero => omega
  | succ k ih =>
    by_cases hk : w₁ = k
    · subst hk; exact hstep w₁ hw2
    · exact lt_trans (ih (by omega) (by omega)) (hstep k hw2)

/-- Any graph with `≥ q * N - q * (q + 1) / 2` edges (for `q ≤ N - 1`) has treewidth `≥ q`. -/
lemma treewidth_ge_of_edge_card {N q w : ℕ} (G : SimpleGraph (Fin N))
    (hq : q ≤ N - 1) (hedges : q * N - q * (q + 1) / 2 ≤ G.edgeFinset.card)
    (htw : HasTreewidthLe G w) : q ≤ w := by
  by_contra hlt
  push Not at hlt
  have h1 := edge_card_le_of_treewidth G htw (le_trans hlt.le hq)
  have h2 := edge_bound_strictMono hlt hq
  omega

/-- Every vertex in a `d`-vertex-connected graph (with `d < N`) has degree at least `d`. -/
lemma degree_ge_of_vertex_connected {N d : ℕ} (G : SimpleGraph (Fin N))
    (hd : d < N) (hconn : IsVertexConnected G d) (v : Fin N) :
    d ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin N) := G.neighborFinset v
  have hS : S.card < d := hlt
  have hv_notS : v ∉ S := fun h => G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h)
  -- There exists another vertex w ∉ insert v S since |insert v S| ≤ d < N
  have hcard_lt : (insert v S).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_insert_of_notMem hv_notS, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hw_notS : w ∉ S := fun h => hw_not (Finset.mem_insert_of_mem h)
  have hvw : v ≠ w := fun h => hw_not (h ▸ Finset.mem_insert_self v S)
  obtain ⟨p⟩ := (hconn S hS).preconnected ⟨v, hv_notS⟩ ⟨w, hw_notS⟩
  cases p with
  | nil => exact hvw rfl
  | cons hadj _ =>
    rename_i u _
    exact u.2 ((SimpleGraph.mem_neighborFinset G v u.1).mpr hadj)

/-- Minimum treewidth for `d`-vertex-connected graphs is at least `d`. -/
lemma treewidth_ge_of_vertex_connected {N d w : ℕ} (G : SimpleGraph (Fin N))
    (hd : d < N) (hconn : IsVertexConnected G d) (htw : HasTreewidthLe G w) : d ≤ w := by
  obtain ⟨v, hv⟩ := exists_degree_le_of_treewidth (by omega) G htw
  have hdeg := degree_ge_of_vertex_connected G hd hconn v
  omega

/-! ### Part 5: Minimum edge count `b(d)` for `d`-vertex-connectedness & Harary Appendix -/

/-- Minimum edge count `b(1) = N - 1` and `b(d) = ⌈N * d / 2⌉` for `d ≥ 2`. -/
def b_edge (N d : ℕ) : ℕ :=
  if d ≤ 1 then N - 1 else (N * d + 1) / 2

/-- Any connected graph on `N ≥ 1` vertices has at least `N - 1` edges. -/
lemma connected_edge_lower_bound {N : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N))
    (hconn : G.Connected) : N - 1 ≤ G.edgeFinset.card := by
  -- Induction on number of edges? Even simpler: any connected graph has a spanning tree,
  -- or by induction on N using BFS / connected component count!
  -- Actually, Mathlib has `SimpleGraph.Connected.exists_isTree_le`!
  obtain ⟨T, hT_le, hT_tree⟩ := hconn.exists_isTree_le
  classical
  have hT_edges : T.edgeFinset.card + 1 = N := by
    simpa [Fintype.card_fin] using hT_tree.card_edgeFinset
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v => exact hT_le he
  omega

/-- Lower bound: every `d`-vertex-connected graph (for `1 ≤ d < N`) has at least `b(d)` edges. -/
lemma vertex_connected_edge_lower_bound {N d : ℕ} (G : SimpleGraph (Fin N))
    (hd1 : 1 ≤ d) (hdN : d < N) (hconn : IsVertexConnected G d) :
    b_edge N d ≤ G.edgeFinset.card := by
  unfold b_edge
  split_ifs with h1
  · -- d = 1: G is connected (deleting ∅ leaves G)
    have hGconn : G.Connected := by
      have h0 := hconn ∅ (by simp; omega)
      haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := h0.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
      exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
    exact connected_edge_lower_bound (by omega) G hGconn
  · -- d ≥ 2: handshaking lemma with min degree ≥ d
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg_ge : N * d ≤ ∑ v : Fin N, G.degree v := by
      calc N * d = ∑ _v : Fin N, d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ v : Fin N, G.degree v := Finset.sum_le_sum fun v _ =>
            degree_ge_of_vertex_connected G hdN hconn v
    omega

/-- Path graph on `Fin N` (attains `N - 1` edges and `1`-vertex-connectedness). -/
def pathGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

lemma pathGraph_edge_card {N : ℕ} (hN : 1 ≤ N) :
    (pathGraph N).edgeFinset.card = N - 1 := by
  rw [← card_orientedEdge_eq_edgeFinset_card]
  have h1 : Fintype.card (OrientedEdge (pathGraph N)) =
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1.1 + 1 = p.2.1)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases e.2.2 with h | h
        · exact h
        · exfalso; have hlt : e.1.1.1 < e.1.2.1 := e.2.1; omega⟩⟩,
      fun p => ⟨p.1, by show p.1.1.1 < p.1.2.1; have := (Finset.mem_filter.mp p.2).2; omega,
        Or.inl (Finset.mem_filter.mp p.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h1]
  refine Finset.card_eq_of_equiv_fin ?_
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1.1, by have := (Finset.mem_filter.mp hp).2; omega⟩,
    fun i => ⟨(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
    fun ⟨⟨a, b⟩, h⟩ => by
      have hab := (Finset.mem_filter.mp h).2
      apply Subtype.ext; apply Prod.ext <;> ext <;> simp [hab],
    fun i => by ext; simp⟩

lemma pathGraph_vertex_connected {N : ℕ} (hN : 1 ≤ N) :
    IsVertexConnected (pathGraph N) 1 := by
  intro S hS
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hS0
  have hne : Nonempty { v : Fin N | v ∉ (∅ : Finset (Fin N)) } := ⟨⟨⟨0, hN⟩, by simp⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  -- Every vertex is reachable from 0 along the path
  suffices h0 : ∀ k : ℕ, (hk : k < N) →
      ((pathGraph N).induce { w : Fin N | w ∉ (∅ : Finset (Fin N)) }).Reachable
        ⟨⟨0, hN⟩, by simp⟩ ⟨⟨k, hk⟩, by simp⟩ by
    exact (h0 u.1 u.2).symm.trans (h0 v.1 v.2)
  intro k
  induction k with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro hm
    exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))

/-! ### Appendix: Harary cyclic `d`-vertex-connected construction (`d ≥ 2`) -/

/-- Circular distance between two vertices on `Fin N`. -/
def circDist (N : ℕ) (u v : Fin N) : ℕ :=
  min ((u.1 + N - v.1) % N) ((v.1 + N - u.1) % N)

lemma circDist_symm (N : ℕ) (u v : Fin N) : circDist N u v = circDist N v u :=
  min_comm _ _

lemma circDist_self (N : ℕ) (u : Fin N) : circDist N u u = 0 := by
  unfold circDist
  have h : (u.1 + N - u.1) % N = 0 := by
    rw [Nat.add_sub_cancel_left]; exact Nat.mod_self N
  simp [h]

lemma circDist_pos_of_ne {N : ℕ} {u v : Fin N} (h : u ≠ v) : 1 ≤ circDist N u v := by
  unfold circDist
  have hne : u.1 ≠ v.1 := fun heq => h (Fin.ext heq)
  have h1 : 0 < (u.1 + N - v.1) % N := by
    by_cases hlt : v.1 < u.1
    · have : u.1 + N - v.1 = (u.1 - v.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : 0 < (v.1 + N - u.1) % N := by
    by_cases hlt : u.1 < v.1
    · have : v.1 + N - u.1 = (v.1 - u.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  omega

/-- The Harary cyclic graph `H_{N, d}` on `Fin N` for `2 ≤ d < N` (Appendix). -/
def hararyGraph (N d : ℕ) : SimpleGraph (Fin N) where
  Adj u v :=
    (1 ≤ circDist N u v ∧ circDist N u v ≤ d / 2) ∨
    (d % 2 = 1 ∧ 2 ≤ N ∧
      if N % 2 = 0 then circDist N u v = N / 2
      else (u.1 ≤ N / 2 ∧ v.1 = u.1 + N / 2) ∨ (v.1 ≤ N / 2 ∧ u.1 = v.1 + N / 2))
  symm := ⟨fun u v h => by
    rcases h with h1 | ⟨hodd, hN2, h2⟩
    · left; rwa [circDist_symm]
    · right; refine ⟨hodd, hN2, ?_⟩
      split_ifs at h2 ⊢
      · rwa [circDist_symm]
      · exact h2.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨_, hN2, h2⟩
    · rw [circDist_self] at h1; omega
    · split_ifs at h2 with hev
      · rw [circDist_self] at h2; omega
      · rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

/-- Circular shift by `s` modulo `N`. -/
def circShift {N : ℕ} (hN : 0 < N) (u : Fin N) (s : ℕ) : Fin N :=
  ⟨(u.1 + s) % N, Nat.mod_lt _ hN⟩

lemma circDist_shift_le {N : ℕ} (hN : 0 < N) (u : Fin N) {s : ℕ} (hs : s < N) :
    circDist N u (circShift hN u s) = min s (N - s) := by
  unfold circDist circShift
  dsimp only
  have huN : u.1 < N := u.2
  have h1 : ((u.1 + s) % N + N - u.1) % N = s := by
    by_cases hlt : u.1 + s < N
    · rw [Nat.mod_eq_of_lt hlt]
      have : u.1 + s + N - u.1 = s + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have hmod : (u.1 + s) % N = u.1 + s - N := by
        conv_lhs => rw [show u.1 + s = (u.1 + s - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : u.1 + s - N + N - u.1 = s := by omega
      rw [this, Nat.mod_eq_of_lt hs]
  have h2 : (u.1 + N - (u.1 + s) % N) % N = (N - s) % N := by
    by_cases hlt : u.1 + s < N
    · rw [Nat.mod_eq_of_lt hlt]
      have : u.1 + N - (u.1 + s) = N - s := by omega
      rw [this]
    · have hmod : (u.1 + s) % N = u.1 + s - N := by
        conv_lhs => rw [show u.1 + s = (u.1 + s - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : u.1 + N - (u.1 + s - N) = (N - s) + N := by omega
      rw [this, Nat.add_mod_right]
  rw [h1, h2]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · rw [Nat.mod_eq_of_lt (by omega), min_comm]

/-- **Appendix (Edge Count):** For `2 ≤ d < N`, the Harary cyclic graph `hararyGraph N d` has
exactly `⌈N * d / 2⌉ = (N * d + 1) / 2` edges. -/
theorem harary_edge_card {N d : ℕ} (hd2 : 2 ≤ d) (hdN : d < N) :
    (hararyGraph N d).edgeFinset.card = (N * d + 1) / 2 := by
  have hN : 0 < N := by omega
  set r := d / 2
  have h2r_lt : 2 * r < N := by omega
  -- Compute degree of every vertex u in hararyGraph N d!
  -- First, count base neighbors: { v | 1 ≤ circDist N u v ∧ circDist N u v ≤ r } has size 2 * r!
  have hbase_card : ∀ u : Fin N,
      (Finset.univ.filter (fun v : Fin N => 1 ≤ circDist N u v ∧ circDist N u v ≤ r)).card = 2 * r := by
    intro u
    -- Bijection with { k : Fin (2 * r) } via k < r ↦ shift +(k+1), k ≥ r ↦ shift +(N - (k - r + 1))
    let f : Fin (2 * r) → Fin N := fun k =>
      if k.1 < r then circShift hN u (k.1 + 1)
      else circShift hN u (N - (k.1 - r + 1))
    have hf_mem : ∀ k : Fin (2 * r), 1 ≤ circDist N u (f k) ∧ circDist N u (f k) ≤ r := by
      intro k
      dsimp only [f]
      split_ifs with hk
      · rw [circDist_shift_le hN u (by omega)]; omega
      · rw [circDist_shift_le hN u (by omega)]; omega
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hk
      dsimp only [f, circShift] at hk
      have hval := congrArg Fin.val hk
      have hmod_inj : ∀ s₁ s₂ : ℕ, s₁ < N → s₂ < N → (u.1 + s₁) % N = (u.1 + s₂) % N → s₁ = s₂ := by
        intro s₁ s₂ hs₁ hs₂ heq
        have huN : u.1 < N := u.2
        have h1 : ((u.1 + s₁) % N + N - u.1) % N = s₁ := by
          by_cases hlt : u.1 + s₁ < N
          · rw [Nat.mod_eq_of_lt hlt]
            have : u.1 + s₁ + N - u.1 = s₁ + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs₁]
          · have hm : (u.1 + s₁) % N = u.1 + s₁ - N := by
              conv_lhs => rw [show u.1 + s₁ = (u.1 + s₁ - N) + N by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; have : u.1 + s₁ - N + N - u.1 = s₁ := by omega
            rw [this, Nat.mod_eq_of_lt hs₁]
        have h2 : ((u.1 + s₂) % N + N - u.1) % N = s₂ := by
          by_cases hlt : u.1 + s₂ < N
          · rw [Nat.mod_eq_of_lt hlt]
            have : u.1 + s₂ + N - u.1 = s₂ + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs₂]
          · have hm : (u.1 + s₂) % N = u.1 + s₂ - N := by
              conv_lhs => rw [show u.1 + s₂ = (u.1 + s₂ - N) + N by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; have : u.1 + s₂ - N + N - u.1 = s₂ := by omega
            rw [this, Nat.mod_eq_of_lt hs₂]
        rw [← h1, ← h2, heq]
      split_ifs at hval with h1 h2 h2
      · have := hmod_inj (k₁.1 + 1) (k₂.1 + 1) (by omega) (by omega) hval
        exact Fin.ext (by omega)
      · have := hmod_inj (k₁.1 + 1) (N - (k₂.1 - r + 1)) (by omega) (by omega) hval
        omega
      · have := hmod_inj (N - (k₁.1 - r + 1)) (k₂.1 + 1) (by omega) (by omega) hval
        omega
      · have := hmod_inj (N - (k₁.1 - r + 1)) (N - (k₂.1 - r + 1)) (by omega) (by omega) hval
        exact Fin.ext (by omega)
    have hf_surj : ∀ v ∈ Finset.univ.filter (fun v : Fin N => 1 ≤ circDist N u v ∧ circDist N u v ≤ r),
        ∃ k : Fin (2 * r), f k = v := by
      intro v hv
      obtain ⟨h1, hr⟩ := (Finset.mem_filter.mp hv).2
      set s := (v.1 + N - u.1) % N
      have hs_lt : s < N := Nat.mod_lt _ hN
      have hv_eq : circShift hN u s = v := by
        ext; simp only [circShift]
        by_cases hlt : u.1 ≤ v.1
        · have hs_eq : s = v.1 - u.1 := by
            dsimp only [s]
            have : v.1 + N - u.1 = (v.1 - u.1) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hs_eq]
          have : u.1 + (v.1 - u.1) = v.1 := by omega
          rw [this, Nat.mod_eq_of_lt v.2]
        · have hs_eq : s = v.1 + N - u.1 := by
            dsimp only [s]; exact Nat.mod_eq_of_lt (by omega)
          rw [hs_eq]
          have : u.1 + (v.1 + N - u.1) = v.1 + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
      have hcd : circDist N u v = min s (N - s) := by
        rw [← hv_eq]; exact circDist_shift_le hN u hs_lt
      rw [hcd] at h1 hr
      by_cases hs_le : s ≤ r
      · refine ⟨⟨s - 1, by omega⟩, ?_⟩
        simp only [f, show s - 1 < r by omega, ↓reduceIte]
        have : s - 1 + 1 = s := by omega
        rw [this, hv_eq]
      · have hNs_le : N - s ≤ r := by omega
        have hNs_pos : 1 ≤ N - s := by omega
        refine ⟨⟨r + (N - s) - 1, by omega⟩, ?_⟩
        simp only [f, show ¬ (r + (N - s) - 1 < r) by omega, ↓reduceIte]
        have : N - (r + (N - s) - 1 - r + 1) = s := by omega
        rw [this, hv_eq]
    symm
    rw [← Fintype.card_fin (2 * r), ← Finset.card_univ]
    refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem k⟩
    · intro k₁ _ k₂ _ h; exact hf_inj h
    · intro v hv; obtain ⟨k, hk⟩ := hf_surj v hv; exact ⟨k, Finset.mem_univ k, hk⟩
  -- Use handshaking lemma: 2 * E = ∑ u, deg u
  have hsum := (hararyGraph N d).sum_degrees_eq_twice_card_edges
  by_cases hodd : d % 2 = 0
  · -- Even d = 2 * r: every vertex has degree 2 * r = d
    have hdeg : ∀ u : Fin N, (hararyGraph N d).degree u = d := by
      intro u
      have hset : (hararyGraph N d).neighborFinset u =
          Finset.univ.filter (fun v : Fin N => 1 ≤ circDist N u v ∧ circDist N u v ≤ r) := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        simp [hararyGraph, hodd, r]
      rw [SimpleGraph.degree, hset, hbase_card u]
      omega
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · -- Odd d = 2 * r + 1
    have hodd1 : d % 2 = 1 := by omega
    have hN2 : 2 ≤ N := by omega
    by_cases hNev : N % 2 = 0
    · -- Even N = 2h: every vertex gets exactly 1 new antipodal neighbor (distance N/2 > r)
      have hr_lt_h : r < N / 2 := by omega
      have hdeg : ∀ u : Fin N, (hararyGraph N d).degree u = d := by
        intro u
        let base := Finset.univ.filter (fun v : Fin N => 1 ≤ circDist N u v ∧ circDist N u v ≤ r)
        let anti : Fin N := circShift hN u (N / 2)
        have hanti_dist : circDist N u anti = N / 2 := by
          rw [circDist_shift_le hN u (by omega)]; omega
        have hanti_not : anti ∉ base := by
          simp [base, hanti_dist]; omega
        have hset : (hararyGraph N d).neighborFinset u = insert anti base := by
          ext v
          rw [SimpleGraph.mem_neighborFinset]
          simp only [hararyGraph, hodd1, hN2, hNev, ↓reduceIte,
            true_and, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, base]
          constructor
          · rintro (h | h)
            · exact Or.inr h
            · left
              -- circDist N u v = N / 2 implies v = anti
              have hv_eq : v = anti := by
                set s := (v.1 + N - u.1) % N
                have hs_lt : s < N := Nat.mod_lt _ hN
                have hv_shift : circShift hN u s = v := by
                  ext; simp only [circShift]
                  by_cases hlt : u.1 ≤ v.1
                  · have hs_eq : s = v.1 - u.1 := by
                      dsimp only [s]
                      have : v.1 + N - u.1 = (v.1 - u.1) + N := by omega
                      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hs_eq]
                    have : u.1 + (v.1 - u.1) = v.1 := by omega
                    rw [this, Nat.mod_eq_of_lt v.2]
                  · have hs_eq : s = v.1 + N - u.1 := by
                      dsimp only [s]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hs_eq]
                    have : u.1 + (v.1 + N - u.1) = v.1 + N := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
                rw [← hv_shift, circDist_shift_le hN u hs_lt] at h
                have hs_eq : s = N / 2 := by omega
                rw [← hv_shift, hs_eq]
              exact hv_eq
          · rintro (rfl | h)
            · exact Or.inr hanti_dist
            · exact Or.inl h
        rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem hanti_not, hbase_card u]
        omega
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    · -- Odd N = 2h + 1: vertex h has degree d + 1 (2 extra neighbors: 0 and 2h),
      -- all other vertices have degree d (1 extra neighbor), so ∑ deg = N * d + 1!
      set h := N / 2
      have hN_eq : N = 2 * h + 1 := by omega
      have hr_lt_h : r < h := by omega
      have hdeg : ∀ u : Fin N, (hararyGraph N d).degree u = if u.1 = h then d + 1 else d := by
        intro u
        let base := Finset.univ.filter (fun v : Fin N => 1 ≤ circDist N u v ∧ circDist N u v ≤ r)
        -- Every extra neighbor of u has circDist = h > r, so is disjoint from base
        have hextra_disj : ∀ v : Fin N,
            ((u.1 ≤ h ∧ v.1 = u.1 + h) ∨ (v.1 ≤ h ∧ u.1 = v.1 + h)) → v ∉ base := by
          intro v hv hmem
          have hle : circDist N u v ≤ r := (Finset.mem_filter.mp hmem).2.2
          have hdist : circDist N u v = h := by
            rcases hv with ⟨hu, hv_eq⟩ | ⟨hv_le, hu_eq⟩
            · have hv_sh : v = circShift hN u h := by
                ext; simp [circShift, hv_eq, Nat.mod_eq_of_lt (by omega : u.1 + h < N)]
              rw [hv_sh, circDist_shift_le hN u (by omega)]; omega
            · have hu_sh : u = circShift hN v h := by
                ext; simp [circShift, hu_eq, Nat.mod_eq_of_lt (by omega : v.1 + h < N)]
              rw [circDist_symm, hu_sh, circDist_shift_le hN v (by omega)]; omega
          omega
        by_cases huh : u.1 = h
        · -- u = h: extra neighbors are 0 and 2*h
          let v0 : Fin N := ⟨0, hN⟩
          let v2 : Fin N := ⟨2 * h, by omega⟩
          have hv0_ne : v0 ≠ v2 := fun heq => by
            have := congrArg Fin.val heq; dsimp only [v0, v2] at this; omega
          have hset : (hararyGraph N d).neighborFinset u = insert v0 (insert v2 base) := by
            ext v
            rw [SimpleGraph.mem_neighborFinset]
            simp only [hararyGraph, hodd1, hN2, hNev, ↓reduceIte,
              true_and, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, base]
            constructor
            · rintro (hb | he)
              · exact Or.inr (Or.inr hb)
              · rcases he with ⟨_, hv_eq⟩ | ⟨_, hu_eq⟩
                · exact Or.inr (Or.inl (Fin.ext (by dsimp only [v2]; omega)))
                · exact Or.inl (Fin.ext (by dsimp only [v0]; omega))
            · rintro (rfl | rfl | hb)
              · exact Or.inr (Or.inr ⟨by dsimp only [v0]; omega, by dsimp only [v0]; omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by dsimp only [v2]; omega⟩)
              · exact Or.inl hb
          rw [if_pos huh, SimpleGraph.degree, hset,
              Finset.card_insert_of_notMem (by
                rw [Finset.mem_insert]; push Not
                exact ⟨hv0_ne, hextra_disj v0 (Or.inr ⟨by dsimp only [v0]; omega, by dsimp only [v0]; omega⟩)⟩),
              Finset.card_insert_of_notMem (hextra_disj v2 (Or.inl ⟨by omega, by dsimp only [v2]; omega⟩)),
              hbase_card u]
          omega
        · -- u ≠ h: exactly 1 extra neighbor!
          rw [if_neg huh]
          by_cases hu_lt : u.1 < h
          · let w : Fin N := ⟨u.1 + h, by omega⟩
            have hset : (hararyGraph N d).neighborFinset u = insert w base := by
              ext v
              rw [SimpleGraph.mem_neighborFinset]
              simp only [hararyGraph, hodd1, hN2, hNev, ↓reduceIte,
                true_and, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, base]
              constructor
              · rintro (hb | he)
                · exact Or.inr hb
                · left
                  rcases he with ⟨_, hv_eq⟩ | ⟨_, hu_eq⟩
                  · exact Fin.ext hv_eq
                  · omega
              · rintro (rfl | hb)
                · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
                · exact Or.inl hb
            rw [SimpleGraph.degree, hset,
                Finset.card_insert_of_notMem (hextra_disj w (Or.inl ⟨by omega, rfl⟩)),
                hbase_card u]
            omega
          · let w : Fin N := ⟨u.1 - h, by omega⟩
            have hset : (hararyGraph N d).neighborFinset u = insert w base := by
              ext v
              rw [SimpleGraph.mem_neighborFinset]
              simp only [hararyGraph, hodd1, hN2, hNev, ↓reduceIte,
                true_and, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, base]
              constructor
              · rintro (hb | he)
                · exact Or.inr hb
                · left
                  rcases he with ⟨hu_le, _⟩ | ⟨_, hu_eq⟩
                  · omega
                  · exact Fin.ext (by dsimp only [w]; omega)
              · rintro (rfl | hb)
                · exact Or.inr (Or.inr ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩)
                · exact Or.inl hb
            rw [SimpleGraph.degree, hset,
                Finset.card_insert_of_notMem (hextra_disj w (Or.inr ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩)),
                hbase_card u]
            omega
      simp_rw [hdeg] at hsum
      have hsum_eval : ∑ u : Fin N, (if u.1 = h then d + 1 else d) = N * d + 1 := by
        have hsplit : ∀ u : Fin N, (if u.1 = h then d + 1 else d) = d + (if u.1 = h then 1 else 0) := by
          intro u; split_ifs <;> omega
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        congr 1
        rw [Finset.sum_eq_single (⟨h, by omega⟩ : Fin N)]
        · simp
        · intro u _ hu; simp [show u.1 ≠ h from fun heq => hu (Fin.ext heq)]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [hsum_eval] at hsum
      omega

/-- **Appendix (Connectivity):** For `2 ≤ d < N`, the Harary cyclic graph `hararyGraph N d`
is `d`-vertex-connected. -/
theorem harary_d_connected {N d : ℕ} (hd2 : 2 ≤ d) (hdN : d < N) :
    IsVertexConnected (hararyGraph N d) d := by
  have hN : 0 < N := by omega
  set r := d / 2
  have hr1 : 1 ≤ r := by omega
  have h2r_lt : 2 * r < N := by omega
  -- Helper with generalized u: walking clockwise across no gap of r consecutive vertices in S
  have hwalk : ∀ (len : ℕ) (u : Fin N) (S : Finset (Fin N)) (hu : u ∉ S),
      (∀ t : ℕ, t + r ≤ len → ∃ j : ℕ, j < r ∧ circShift hN u (t + 1 + j) ∉ S) →
      (hlen : circShift hN u len ∉ S) →
      ((hararyGraph N d).induce { v : Fin N | v ∉ S }).Reachable ⟨u, hu⟩ ⟨circShift hN u len, hlen⟩ := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro u S hu hnogap hlen_notS
      by_cases h0 : len = 0
      · subst h0
        have heq : circShift hN u 0 = u := by ext; simp [circShift, Nat.mod_eq_of_lt u.2]
        have hsub : (⟨circShift hN u 0, hlen_notS⟩ : { v : Fin N | v ∉ S }) = ⟨u, hu⟩ :=
          Subtype.ext heq
        rw [hsub]
      · by_cases hle : len ≤ r
        · have hadj : (hararyGraph N d).Adj u (circShift hN u len) := by
            left; rw [circDist_shift_le hN u (by omega)]; omega
          exact SimpleGraph.Adj.reachable hadj
        · obtain ⟨j0, hj0_lt, hj0_notS⟩ := hnogap 0 (by omega)
          set step := 1 + j0
          let u' : Fin N := circShift hN u step
          have hu'_notS : u' ∉ S := by simpa [u', step] using hj0_notS
          have hadj1 : (hararyGraph N d).Adj u u' := by
            left; rw [circDist_shift_le hN u (by omega)]; omega
          have hshift_add : ∀ k : ℕ, circShift hN u' k = circShift hN u (step + k) := by
            intro k; ext; simp only [circShift, u']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hnogap' : ∀ t : ℕ, t + r ≤ len - step →
              ∃ j : ℕ, j < r ∧ circShift hN u' (t + 1 + j) ∉ S := by
            intro t ht
            obtain ⟨j, hj, hns⟩ := hnogap (step + t) (by omega)
            refine ⟨j, hj, ?_⟩
            rw [hshift_add]
            have : step + (t + 1 + j) = step + t + 1 + j := by omega
            rwa [this]
          have hlen' : circShift hN u' (len - step) ∉ S := by
            rw [hshift_add, Nat.add_sub_of_le (by omega)]; exact hlen_notS
          have hreach2 := ih (len - step) (by omega) u' S hu'_notS hnogap' hlen'
          have hsub_eq : (⟨circShift hN u' (len - step), hlen'⟩ : { v : Fin N | v ∉ S }) =
              ⟨circShift hN u len, hlen_notS⟩ := by
            apply Subtype.ext; dsimp only; rw [hshift_add, Nat.add_sub_of_le (by omega)]
          have hadj1' : ((hararyGraph N d).induce { v : Fin N | v ∉ S }).Adj ⟨u, hu⟩ ⟨u', hu'_notS⟩ := hadj1
          exact (SimpleGraph.Adj.reachable hadj1').trans (hsub_eq ▸ hreach2)
  -- Now prove IsVertexConnected (hararyGraph N d) d
  intro S hS
  have hnonempty : Nonempty { v : Fin N | v ∉ S } := by
    have hlt : S.card < (Finset.univ : Finset (Fin N)).card := by simp; omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  -- Compute clockwise length len1 from u to v (1 ≤ len1 < N) and len2 = N - len1 from v to u
  set len1 := (v.1 + N - u.1) % N
  have hlen1_lt : len1 < N := Nat.mod_lt _ hN
  have hv_eq : circShift hN u len1 = v := by
    ext; simp only [circShift]
    by_cases hlt : u.1 ≤ v.1
    · have hs_eq : len1 = v.1 - u.1 := by
        dsimp only [len1]
        have : v.1 + N - u.1 = (v.1 - u.1) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hs_eq]
      have : u.1 + (v.1 - u.1) = v.1 := by omega
      rw [this, Nat.mod_eq_of_lt v.2]
    · have hs_eq : len1 = v.1 + N - u.1 := by
        dsimp only [len1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hs_eq]
      have : u.1 + (v.1 + N - u.1) = v.1 + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
  have hlen1_pos : 1 ≤ len1 := by
    by_contra h0
    have hl0 : len1 = 0 := by omega
    rw [hl0] at hv_eq
    have : circShift hN u 0 = u := by ext; simp [circShift, Nat.mod_eq_of_lt u.2]
    exact huv (this.symm.trans hv_eq)
  set len2 := N - len1
  have hu_eq : circShift hN v len2 = u := by
    ext; simp only [circShift, ← hv_eq, len2]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        Nat.add_sub_of_le (le_of_lt hlen1_lt), Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
  -- If clockwise arc u→v has no gap of length r, hwalk connects u to v!
  by_cases hgap1 : ∀ t : ℕ, t + r ≤ len1 → ∃ j : ℕ, j < r ∧ circShift hN u (t + 1 + j) ∉ S
  · have hlen1_notS : circShift hN u len1 ∉ S := hv_eq.symm ▸ hv
    have hr := hwalk len1 u S hu hgap1 hlen1_notS
    have hsub : (⟨circShift hN u len1, hlen1_notS⟩ : { w : Fin N | w ∉ S }) = ⟨v, hv⟩ :=
      Subtype.ext hv_eq
    exact hsub ▸ hr
  -- If clockwise arc v→u has no gap of length r, hwalk connects v to u!
  by_cases hgap2 : ∀ t : ℕ, t + r ≤ len2 → ∃ j : ℕ, j < r ∧ circShift hN v (t + 1 + j) ∉ S
  · have hlen2_notS : circShift hN v len2 ∉ S := hu_eq.symm ▸ hu
    have hr := hwalk len2 v S hv hgap2 hlen2_notS
    have hsub : (⟨circShift hN v len2, hlen2_notS⟩ : { w : Fin N | w ∉ S }) = ⟨u, hu⟩ :=
      Subtype.ext hu_eq
    exact (hsub ▸ hr).symm
  -- Otherwise BOTH arcs have a gap of r consecutive vertices in S!
  push Not at hgap1 hgap2
  obtain ⟨t1, ht1_le, ht1_S⟩ := hgap1
  obtain ⟨t2, ht2_le, ht2_S⟩ := hgap2
  -- Gap 1: { circShift u (t1 + 1 + j) | j < r }, Gap 2: { circShift v (t2 + 1 + j) | j < r }
  -- Note gap 1 sits strictly inside (0, len1) and gap 2 sits strictly inside (len1, N) relative to u!
  -- Because circShift u len1 = v ∉ S and u ∉ S, we actually have t1 + r < len1 and t2 + r < len2!
  have ht1_lt : t1 + r < len1 := by
    by_contra hge
    have heq : t1 + r = len1 := by omega
    have h1 := ht1_S (r - 1) (by omega)
    have hidx : t1 + 1 + (r - 1) = len1 := by omega
    rw [hidx, hv_eq] at h1
    exact hv h1
  have ht2_lt : t2 + r < len2 := by
    by_contra hge
    have heq : t2 + r = len2 := by omega
    have h1 := ht2_S (r - 1) (by omega)
    have hidx : t2 + 1 + (r - 1) = len2 := by omega
    rw [hidx, hu_eq] at h1
    exact hu h1
  let G1 : Finset (Fin N) := (Finset.range r).image (fun j => circShift hN u (t1 + 1 + j))
  let G2 : Finset (Fin N) := (Finset.range r).image (fun j => circShift hN u (len1 + t2 + 1 + j))
  have hshift_inj : ∀ s₁ s₂ : ℕ, s₁ < N → s₂ < N → circShift hN u s₁ = circShift hN u s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ heq
    have hval := congrArg Fin.val heq
    simp only [circShift] at hval
    have hrec : ∀ s : ℕ, s < N → ((u.1 + s) % N + N - u.1) % N = s := by
      intro s hs
      have huN : u.1 < N := u.2
      by_cases hlt : u.1 + s < N
      · rw [Nat.mod_eq_of_lt hlt]
        have : u.1 + s + N - u.1 = s + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
      · have hm : (u.1 + s) % N = u.1 + s - N := by
          conv_lhs => rw [show u.1 + s = (u.1 + s - N) + N by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]; have : u.1 + s - N + N - u.1 = s := by omega
        rw [this, Nat.mod_eq_of_lt hs]
    rw [← hrec s₁ hs₁, ← hrec s₂ hs₂, hval]
  have hG1_sub : G1 ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    exact ht1_S j (Finset.mem_range.mp hj)
  have hG2_sub : G2 ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    have hsh : circShift hN u (len1 + t2 + 1 + j) = circShift hN v (t2 + 1 + j) := by
      ext; simp only [circShift, ← hv_eq]
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [hsh]
    exact ht2_S j (Finset.mem_range.mp hj)
  have hG1_card : G1.card = r := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_range.mp hj₁
    have h2 := Finset.mem_range.mp hj₂
    have := hshift_inj (t1 + 1 + j₁) (t1 + 1 + j₂) (by omega) (by omega) heq
    omega
  have hG2_card : G2.card = r := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_range.mp hj₁
    have h2 := Finset.mem_range.mp hj₂
    have := hshift_inj (len1 + t2 + 1 + j₁) (len1 + t2 + 1 + j₂) (by omega) (by omega) heq
    omega
  have hdisj : Disjoint G1 G2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨j₂, hj₂, heq⟩
    have h1 := Finset.mem_range.mp hj₁
    have h2 := Finset.mem_range.mp hj₂
    have := hshift_inj (len1 + t2 + 1 + j₂) (t1 + 1 + j₁) (by omega) (by omega) heq
    omega
  have h2r_le : 2 * r ≤ S.card := by
    calc 2 * r = G1.card + G2.card := by omega
      _ = (G1 ∪ G2).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.union_subset hG1_sub hG2_sub)
  -- If d is even (d = 2r), then 2r ≤ S.card < d = 2r, immediate contradiction!
  by_cases hodd : d % 2 = 0
  · omega
  -- Otherwise d = 2r + 1 and S.card = 2r, so S = G1 ∪ G2!
  have hodd1 : d % 2 = 1 := by omega
  have hS_eq : S = G1 ∪ G2 := by
    have hcard_eq : (G1 ∪ G2).card = S.card := by
      rw [Finset.card_union_of_disjoint hdisj, hG1_card, hG2_card]; omega
    exact (Finset.eq_of_subset_of_card_le (Finset.union_subset hG1_sub hG2_sub) hcard_eq.ge).symm
  -- Relative to s0 = circShift u (t1 + 1 + r):
  -- Arc B (containing v) is { circShift s0 k | 0 ≤ k < b } where b = len1 + t2 - (t1 + r) ≥ 1
  -- Gap 2 is { circShift s0 (b + j) | 0 ≤ j < r }
  -- Arc A (containing u) is { circShift s0 (b + r + k) | 0 ≤ k < a } where a = N - 2*r - b ≥ 1
  -- Gap 1 is { circShift s0 (b + r + a + j) | 0 ≤ j < r }
  -- Every vertex in Arc A is reachable from u (and every vertex in Arc B is reachable from v)
  -- via step-1 edges since all vertices in each arc are outside S!
  let s0 : Fin N := circShift hN u (t1 + 1 + r)
  set b := len1 + t2 - (t1 + r)
  set a := N - 2 * r - b
  have hb_pos : 1 ≤ b := by omega
  have ha_pos : 1 ≤ a := by omega
  have hab_sum : a + b = N - 2 * r := by omega
  have hs0_shift : ∀ k : ℕ, circShift hN s0 k = circShift hN u ((t1 + 1 + r + k) % N) := by
    intro k; ext; simp only [circShift, s0]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  -- Helper: check which positions relative to s0 are NOT in S
  have hB_notS : ∀ k : ℕ, k < b → circShift hN s0 k ∉ S := by
    intro k hk hmem
    rw [hS_eq, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, heq⟩
      have hj' := Finset.mem_range.mp hj
      rw [hs0_shift, Nat.mod_eq_of_lt (by omega)] at heq
      have := hshift_inj (t1 + 1 + j) (t1 + 1 + r + k) (by omega) (by omega) heq
      omega
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
      have hj' := Finset.mem_range.mp hj
      rw [hs0_shift, Nat.mod_eq_of_lt (by omega)] at heq
      have := hshift_inj (len1 + t2 + 1 + j) (t1 + 1 + r + k) (by omega) (by omega) heq
      omega
  have hA_notS : ∀ k : ℕ, k < a → circShift hN s0 (b + r + k) ∉ S := by
    intro k hk hmem
    rw [hS_eq, Finset.mem_union] at hmem
    have hidx_eq : circShift hN s0 (b + r + k) =
        circShift hN u ((t1 + 1 + r + b + r + k) % N) := by
      rw [hs0_shift]; congr 2; omega
    rw [hidx_eq] at hmem
    rcases hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, heq⟩
      have hj' := Finset.mem_range.mp hj
      have := hshift_inj (t1 + 1 + j) ((t1 + 1 + r + b + r + k) % N) (by omega) (Nat.mod_lt _ hN) heq
      by_cases hlt : t1 + 1 + r + b + r + k < N
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have hlt2 : t1 + 1 + r + b + r + k - N < N := by omega
        have hm : (t1 + 1 + r + b + r + k) % N = t1 + 1 + r + b + r + k - N := by
          conv_lhs => rw [show t1 + 1 + r + b + r + k = (t1 + 1 + r + b + r + k - N) + N by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hm] at this; omega
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
      have hj' := Finset.mem_range.mp hj
      have := hshift_inj (len1 + t2 + 1 + j) ((t1 + 1 + r + b + r + k) % N) (by omega) (Nat.mod_lt _ hN) heq
      by_cases hlt : t1 + 1 + r + b + r + k < N
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have hlt2 : t1 + 1 + r + b + r + k - N < N := by omega
        have hm : (t1 + 1 + r + b + r + k) % N = t1 + 1 + r + b + r + k - N := by
          conv_lhs => rw [show t1 + 1 + r + b + r + k = (t1 + 1 + r + b + r + k - N) + N by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hm] at this; omega
  -- Helper: any two vertices in the same contiguous arc are reachable via step-1 edges (since r ≥ 1)
  have harc_conn : ∀ (start len : ℕ) (hnot : ∀ k < len, circShift hN s0 (start + k) ∉ S)
      (k₁ k₂ : ℕ) (hk₁ : k₁ < len) (hk₂ : k₂ < len),
      ((hararyGraph N d).induce { w : Fin N | w ∉ S }).Reachable
        ⟨circShift hN s0 (start + k₁), hnot k₁ hk₁⟩
        ⟨circShift hN s0 (start + k₂), hnot k₂ hk₂⟩ := by
    intro start len hnot
    suffices h0 : ∀ k : ℕ, (hk : k < len) →
        ((hararyGraph N d).induce { w : Fin N | w ∉ S }).Reachable
          ⟨circShift hN s0 (start + 0), hnot 0 (by omega)⟩
          ⟨circShift hN s0 (start + k), hnot k hk⟩ by
      intro k₁ k₂ hk₁ hk₂
      exact (h0 k₁ hk₁).symm.trans (h0 k₂ hk₂)
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hstep : (hararyGraph N d).Adj (circShift hN s0 (start + m)) (circShift hN s0 (start + (m + 1))) := by
        left
        have hsh : circShift hN s0 (start + (m + 1)) = circShift hN (circShift hN s0 (start + m)) 1 := by
          ext; simp only [circShift]
          rw [Nat.mod_add_mod]; congr 1
        rw [hsh, circDist_shift_le hN _ (by omega)]
        omega
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hstep)
  -- Identify v in Arc B (at k_v = len1 - (t1 + 1 + r) < b) and u in Arc A (at k_u = N - (t1 + 1 + r + b + r) < a)
  set kv := len1 - (t1 + 1 + r)
  have hkv_lt : kv < b := by omega
  have hv_in_B : circShift hN s0 (0 + kv) = v := by
    rw [zero_add, hs0_shift, Nat.mod_eq_of_lt (by omega)]
    have : t1 + 1 + r + kv = len1 := by omega
    rw [this, hv_eq]
  set ku := N - (t1 + 1 + r + b + r)
  have hku_lt : ku < a := by omega
  have hu_in_A : circShift hN s0 (b + r + ku) = u := by
    rw [hs0_shift]
    have hsum_N : t1 + 1 + r + (b + r + ku) = N := by omega
    rw [hsum_N, Nat.mod_self]
    ext; simp [circShift, Nat.mod_eq_of_lt u.2]
  -- Now exhibit an extra edge joining some vertex in Arc A (at kA < a) to some vertex in Arc B (at kB < b)!
  suffices hbridge : ∃ kA kB, kA < a ∧ kB < b ∧
      (hararyGraph N d).Adj (circShift hN s0 (b + r + kA)) (circShift hN s0 (0 + kB)) by
    obtain ⟨kA, kB, hkA, hkB, hadj⟩ := hbridge
    have hreachA := harc_conn (b + r) a hA_notS ku kA hku_lt hkA
    have hreachB := harc_conn 0 b (by simpa using hB_notS) kB kv hkB hkv_lt
    have hu_sub : (⟨circShift hN s0 (b + r + ku), hA_notS ku hku_lt⟩ : { w : Fin N | w ∉ S }) = ⟨u, hu⟩ :=
      Subtype.ext hu_in_A
    have hv_sub : (⟨circShift hN s0 (0 + kv), by simpa using hB_notS kv hkv_lt⟩ : { w : Fin N | w ∉ S }) = ⟨v, hv⟩ :=
      Subtype.ext hv_in_B
    rw [hu_sub] at hreachA
    rw [hv_sub] at hreachB
    exact (hreachA.trans (SimpleGraph.Adj.reachable (show ((hararyGraph N d).induce { w : Fin N | w ∉ S }).Adj
      ⟨circShift hN s0 (b + r + kA), hA_notS kA hkA⟩
      ⟨circShift hN s0 (0 + kB), by simpa using hB_notS kB hkB⟩ from hadj))).trans hreachB
  -- Construct the bridge edge using the Appendix midpoint argument!
  -- Case 1: a ≤ b (shorter arc is A); Case 2: b < a (shorter arc is B)
  -- Helper: every vertex x has an extra neighbor at circShift x h (if N even, or x ≤ h) or circShift x (h + 1) (if N odd and x > h)
  have hN2 : 2 ≤ N := by omega
  have hextra_nbr : ∀ x : Fin N,
      (N % 2 = 0 → (hararyGraph N d).Adj x (circShift hN x (N / 2))) ∧
      (N % 2 ≠ 0 → (hararyGraph N d).Adj x (circShift hN x (N / 2)) ∨
                   (hararyGraph N d).Adj x (circShift hN x (N / 2 + 1))) := by
    intro x
    set h := N / 2
    constructor
    · intro hNev
      right; refine ⟨hodd1, hN2, ?_⟩
      rw [if_pos hNev, circDist_shift_le hN x (by omega)]; omega
    · intro hNodd
      by_cases hx : x.1 ≤ h
      · left; right; refine ⟨hodd1, hN2, ?_⟩
        rw [if_neg hNodd]; left
        refine ⟨hx, ?_⟩
        simp [circShift, h, Nat.mod_eq_of_lt (by omega : x.1 + h < N)]
      · right; right; refine ⟨hodd1, hN2, ?_⟩
        rw [if_neg hNodd]; right
        have hsh : (circShift hN x (h + 1)).1 = x.1 - h := by
          simp only [circShift]
          have : x.1 + (h + 1) = (x.1 - h) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsh]; omega
  have hshift_circ : ∀ (x : Fin N) (m₁ m₂ : ℕ),
      circShift hN (circShift hN x m₁) m₂ = circShift hN x ((m₁ + m₂) % N) := by
    intro x m₁ m₂; ext; simp only [circShift]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  by_cases hab : a ≤ b
  · -- Shorter arc is A: pick kA = (a - 1) / 2
    set kA := (a - 1) / 2
    have hkA : kA < a := by omega
    let x := circShift hN s0 (b + r + kA)
    by_cases hNev : N % 2 = 0
    · -- Even N = 2h: x + h lands in B at kB = kA + (a + b) / 2 - a
      set kB := kA + (a + b) / 2 - a
      have hkB : kB < b := by omega
      have hpos : circShift hN x (N / 2) = circShift hN s0 (0 + kB) := by
        rw [hshift_circ, zero_add]
        have hmod : (b + r + kA + N / 2) % N = kB := by
          have heq : b + r + kA + N / 2 = kB + N := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      exact ⟨kA, kB, hkA, hkB, hpos ▸ (hextra_nbr x).1 hNev⟩
    · -- Odd N = 2h + 1: BOTH x + h and x + h + 1 land in B!
      set kB1 := kA + (a + b - 1) / 2 - a
      set kB2 := kB1 + 1
      have hkB1 : kB1 < b := by omega
      have hkB2 : kB2 < b := by omega
      have hpos1 : circShift hN x (N / 2) = circShift hN s0 (0 + kB1) := by
        rw [hshift_circ, zero_add]
        have hmod : (b + r + kA + N / 2) % N = kB1 := by
          have heq : b + r + kA + N / 2 = kB1 + N := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      have hpos2 : circShift hN x (N / 2 + 1) = circShift hN s0 (0 + kB2) := by
        rw [hshift_circ, zero_add]
        have hmod : (b + r + kA + (N / 2 + 1)) % N = kB2 := by
          have heq : b + r + kA + (N / 2 + 1) = kB2 + N := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      rcases (hextra_nbr x).2 hNev with h1 | h2
      · exact ⟨kA, kB1, hkA, hkB1, hpos1 ▸ h1⟩
      · exact ⟨kA, kB2, hkA, hkB2, hpos2 ▸ h2⟩
  · -- Shorter arc is B (b < a): pick kB = (b - 1) / 2
    set kB := (b - 1) / 2
    have hkB : kB < b := by omega
    let y := circShift hN s0 (0 + kB)
    by_cases hNev : N % 2 = 0
    · set kA := kB + (a + b) / 2 - b
      have hkA : kA < a := by omega
      have hpos : circShift hN y (N / 2) = circShift hN s0 (b + r + kA) := by
        rw [hshift_circ]
        have hmod : (0 + kB + N / 2) % N = b + r + kA := by
          have heq : 0 + kB + N / 2 = b + r + kA := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      exact ⟨kA, kB, hkA, hkB, ((hextra_nbr y).1 hNev).symm |> (hpos ▸ ·)⟩
    · set kA1 := kB + (a + b - 1) / 2 - b
      set kA2 := kA1 + 1
      have hkA1 : kA1 < a := by omega
      have hkA2 : kA2 < a := by omega
      have hpos1 : circShift hN y (N / 2) = circShift hN s0 (b + r + kA1) := by
        rw [hshift_circ]
        have hmod : (0 + kB + N / 2) % N = b + r + kA1 := by
          have heq : 0 + kB + N / 2 = b + r + kA1 := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      have hpos2 : circShift hN y (N / 2 + 1) = circShift hN s0 (b + r + kA2) := by
        rw [hshift_circ]
        have hmod : (0 + kB + (N / 2 + 1)) % N = b + r + kA2 := by
          have heq : 0 + kB + (N / 2 + 1) = b + r + kA2 := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      rcases (hextra_nbr y).2 hNev with h1 | h2
      · exact ⟨kA1, kB, hkA1, hkB, (hpos1 ▸ h1).symm⟩
      · exact ⟨kA2, kB, hkA2, hkB, (hpos2 ▸ h2).symm⟩

/-! ### Part 6: Corollary 1 (All Table 1 Edge and Treewidth Minima) -/

/-- Complete graph `⊤` on `Fin N` has treewidth `≤ N - 1` (single bag containing all vertices). -/
lemma top_treewidth {N : ℕ} : HasTreewidthLe (⊤ : SimpleGraph (Fin N)) (N - 1) := by
  let td : TreeDecomposition (⊤ : SimpleGraph (Fin N)) :=
    { ι := Unit
      fintypeι := inferInstance
      decEqι := inferInstance
      T := ⊥
      isTree := ⟨⟨fun x y => by cases x; cases y; exact SimpleGraph.Reachable.refl ()⟩,
        fun v c hc => by
          cases c with
          | nil => exact absurd hc.three_le_length (by simp)
          | cons hadj _ => exact hadj⟩
      bag := fun _ => Finset.univ
      cover_vert := fun _ => ⟨(), Finset.mem_univ _⟩
      cover_edge := fun _ _ _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩
      connected_bags := fun x =>
        let _ : Nonempty { t : Unit | x ∈ (Finset.univ : Finset (Fin N)) } := ⟨⟨(), Finset.mem_univ x⟩⟩
        ⟨fun ⟨a, _⟩ ⟨b, _⟩ => by cases a; cases b; exact SimpleGraph.Reachable.refl _⟩ }
  refine ⟨td, ?_⟩
  unfold TreeDecomposition.width
  apply Finset.sup_le; intro _ _
  simp [td]

/-- **Corollary 1 (Table 1 — Exact Edge and Treewidth Minima for All Three Universal Guarantees).**
For any `N ≥ 2`, `M ≥ 1`, `N_R ≥ 1` with `d = d_conn N M N_R` and `q = q_rig N M N_R`:
1. **Bounded loss (`d`-vertex-connected):**
   - Minimum edge count is `b(d)` (lower bound for all `d`-vertex-connected graphs, attained by
     `pathGraph N` for `d = 1` and `hararyGraph N d` for `d ≥ 2`).
   - Minimum treewidth is `d` (lower bound for all `d`-vertex-connected graphs, attained by
     `hubGraph N d`).
2. **Zero loss / universal equality (`q`-generically rigid):**
   - Minimum edge count is `q * N - q * (q + 1) / 2` (lower bound for all `q`-rigid graphs,
     attained by `hubGraph N q`).
   - Minimum treewidth is `q` (lower bound for all `q`-rigid graphs, attained by `hubGraph N q`).
3. **Finite reproduction of attained optima (complete graph `⊤`):**
   - Minimum edge count is `N * (N - 1) / 2` (only `⊤` has no missing edge).
   - Minimum treewidth is `N - 1` (attained by `⊤`). -/
theorem corollary1_complexity {N M N_R : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R) :
    let d := d_conn N M N_R
    let q := q_rig N M N_R
    -- (1) Bounded loss: edges = b(d), treewidth = d
    ((∀ G : SimpleGraph (Fin N), IsVertexConnected G d → b_edge N d ≤ G.edgeFinset.card) ∧
     (∃ G : SimpleGraph (Fin N), IsVertexConnected G d ∧ G.edgeFinset.card = b_edge N d) ∧
     (∀ G : SimpleGraph (Fin N), ∀ w, IsVertexConnected G d → HasTreewidthLe G w → d ≤ w) ∧
     (∃ G : SimpleGraph (Fin N), IsVertexConnected G d ∧ HasTreewidthLe G d)) ∧
    -- (2) Zero loss (continuous): edges = qN - q(q+1)/2, treewidth = q
    ((∀ G : SimpleGraph (Fin N), IsGenericallyRigid G q → q * N - q * (q + 1) / 2 ≤ G.edgeFinset.card) ∧
     (∃ G : SimpleGraph (Fin N), IsGenericallyRigid G q ∧ G.edgeFinset.card = q * N - q * (q + 1) / 2) ∧
     (∀ G : SimpleGraph (Fin N), ∀ w, IsGenericallyRigid G q → HasTreewidthLe G w → q ≤ w) ∧
     (∃ G : SimpleGraph (Fin N), IsGenericallyRigid G q ∧ HasTreewidthLe G q)) ∧
    -- (3) Finite reproduction (complete graph): edges = N(N-1)/2, treewidth = N - 1
    ((∀ G : SimpleGraph (Fin N), (∀ a b : Fin N, a ≠ b → G.Adj a b) → G.edgeFinset.card = N * (N - 1) / 2) ∧
     (∀ G : SimpleGraph (Fin N), ∀ w, (∀ a b : Fin N, a ≠ b → G.Adj a b) → HasTreewidthLe G w → N - 1 ≤ w) ∧
     HasTreewidthLe (⊤ : SimpleGraph (Fin N)) (N - 1)) := by
  intro d q
  have hd1 : 1 ≤ d := by unfold d d_conn D_dim; omega
  have hdN : d < N := by unfold d d_conn D_dim; omega
  have hqN : q < N := by unfold q q_rig D_dim; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, top_treewidth⟩⟩
  · -- (1a) Bounded loss edge lower bound
    exact fun G hG => vertex_connected_edge_lower_bound G hd1 hdN hG
  · -- (1b) Bounded loss edge upper bound (pathGraph for d = 1, hararyGraph for d ≥ 2)
    by_cases h1 : d ≤ 1
    · refine ⟨pathGraph N, ?_, ?_⟩
      · have hd_eq : d = 1 := by omega
        rw [hd_eq]; exact pathGraph_vertex_connected (by omega)
      · rw [pathGraph_edge_card (by omega), b_edge, if_pos h1]
    · refine ⟨hararyGraph N d, harary_d_connected (by omega) hdN, ?_⟩
      rw [harary_edge_card (by omega) hdN, b_edge, if_neg h1]
  · -- (1c) Bounded loss treewidth lower bound
    exact fun G w hG htw => treewidth_ge_of_vertex_connected G hdN hG htw
  · -- (1d) Bounded loss treewidth upper bound (hubGraph N d)
    exact ⟨hubGraph N d, hubGraph_vertex_connected hdN, hubGraph_treewidth hdN⟩
  · -- (2a) Zero loss edge lower bound
    exact fun G hG => rigid_edge_lower_bound G hG
  · -- (2b) Zero loss edge upper bound (hubGraph N q)
    exact ⟨hubGraph N q, hubGraph_generically_rigid (by omega), hubGraph_edge_card (N := N) (k := q) (by omega)⟩
  · -- (2c) Zero loss treewidth lower bound
    exact fun G w hG htw => treewidth_ge_of_edge_card G (by omega) (rigid_edge_lower_bound G hG) htw
  · -- (2d) Zero loss treewidth upper bound (hubGraph N q)
    exact ⟨hubGraph N q, hubGraph_generically_rigid (by omega), hubGraph_treewidth hqN⟩
  · -- (3a) Complete graph edge count = N*(N-1)/2
    intro G hG
    have htop : G = ⊤ := by ext a b; simp only [SimpleGraph.top_adj]; exact ⟨G.ne_of_adj, hG a b⟩
    subst htop
    have hhub : (⊤ : SimpleGraph (Fin N)) = hubGraph N (N - 1) := by
      ext u v; simp only [SimpleGraph.top_adj, hubGraph]
      refine ⟨fun huv => ⟨huv, ?_⟩, fun h => h.1⟩
      by_cases hu : u.1 < N - 1
      · exact Or.inl hu
      · have hu_eq : u.1 = N - 1 := by omega
        have hv_ne : v.1 ≠ N - 1 := fun h => huv (Fin.ext (hu_eq.trans h.symm))
        exact Or.inr (by omega)
    rw [hhub, hubGraph_edge_card (by omega)]
    have h1 : (N - 1) * (N - 1 + 1) = (N - 1) * N := by congr 1; omega
    rw [h1]
    have heven : 2 ∣ (N - 1) * N := by
      rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(N - 1) * k, by rw [hk]; ring⟩
      · exact ⟨k * N, by rw [hk]; simp only [Nat.add_sub_cancel]; ring⟩
    obtain ⟨a, ha⟩ := heven
    have hcomm : (N - 1) * N = N * (N - 1) := mul_comm _ _
    omega
  · -- (3b) Complete graph treewidth lower bound = N - 1
    intro G w hG htw
    have htop : G = ⊤ := by ext a b; simp only [SimpleGraph.top_adj]; exact ⟨G.ne_of_adj, hG a b⟩
    subst htop
    have hhub : (⊤ : SimpleGraph (Fin N)) = hubGraph N (N - 1) := by
      ext u v; simp only [SimpleGraph.top_adj, hubGraph]
      refine ⟨fun huv => ⟨huv, ?_⟩, fun h => h.1⟩
      by_cases hu : u.1 < N - 1
      · exact Or.inl hu
      · have hu_eq : u.1 = N - 1 := by omega
        have hv_ne : v.1 ≠ N - 1 := fun h => huv (Fin.ext (hu_eq.trans h.symm))
        exact Or.inr (by omega)
    have hedges : (N - 1) * N - (N - 1) * ((N - 1) + 1) / 2 ≤ (⊤ : SimpleGraph (Fin N)).edgeFinset.card := by
      have hcard : (⊤ : SimpleGraph (Fin N)).edgeFinset.card = (hubGraph N (N - 1)).edgeFinset.card := by
        congr 1; ext e; simp only [SimpleGraph.mem_edgeFinset]; rw [hhub]
      rw [hcard, hubGraph_edge_card (N := N) (k := N - 1) (by omega)]
    have hedges' : (N - 1) * N - (N - 1) * ((N - 1) + 1) / 2 ≤
        (@SimpleGraph.edgeFinset (Fin N) ⊤
          (@SimpleGraph.fintypeEdgeSet (Fin N) ⊤ _ (fun a b => Classical.propDecidable _))).card := by
      convert hedges using 2
      ext e; simp only [SimpleGraph.mem_edgeFinset]
    exact treewidth_ge_of_edge_card ⊤ le_rfl hedges' htw

end InfoTheory.PaperProofs.RisConnectivity
