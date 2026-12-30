import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CodeHelpers
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Single-Sink Min-Cut, Menger's Theorem on DAGs, and Cut-Set Converse

Support module for Theorem 4 (`thm:single-sink`):
- `cutEdges G A`, `minCutWithout G Z s t`, `minCut G s t`, `edgeRemovalBound G t`.
- **Menger's theorem on finite unit-capacity DAGs** (`menger_dag`): max number of edge-disjoint
  directed `s`–`t` paths in `G - Z` equals `minCutWithout G Z s t`, proved via unit-capacity
  Ford–Fulkerson augmenting paths (terminating in at most `G.numE` augmentations, giving the
  polynomial-time max-flow computability claim of Theorem 4(3)).
- **Weak-secrecy cut-set converse** (`singleSink_weakSecrecyCap_le`): `C_s^w(G, {t}, Z) ≤ U`.
-/

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge Finset BigOperators Filter
open scoped Topology

/-! ## 1. Cuts and Edge-Removal Min-Cut Bound -/

/-- Forward edges leaving a vertex subset `A` in `G`. -/
def WiretapDAG.cutEdges (G : WiretapDAG) (A : Finset (Fin G.numV)) : Finset (Fin G.numE) :=
  Finset.univ.filter (fun e => G.tail e ∈ A ∧ G.head e ∉ A)

/-- The finite nonempty set of all `s`–`t` vertex cuts (`s ∈ A` and `t ∉ A`). -/
def WiretapDAG.stCuts (G : WiretapDAG) (s t : Fin G.numV) : Finset (Finset (Fin G.numV)) :=
  Finset.univ.filter (fun A => s ∈ A ∧ t ∉ A)

lemma WiretapDAG.stCuts_nonempty (G : WiretapDAG) {s t : Fin G.numV} (hst : s ≠ t) :
    (G.stCuts s t).Nonempty :=
  ⟨{s}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self s,
    fun h => hst (Finset.mem_singleton.mp h).symm⟩⟩

/-- Minimum `s`–`t` edge cut in `G - Z`. -/
def WiretapDAG.minCutWithout (G : WiretapDAG) (Z : Finset (Fin G.numE))
    (s t : Fin G.numV) (hst : s ≠ t) : ℕ :=
  (G.stCuts s t).inf' (G.stCuts_nonempty hst) (fun A => (G.cutEdges A \ Z).card)

/-- Minimum `s`–`t` edge cut in `G` (`Z = ∅`). -/
def WiretapDAG.minCut (G : WiretapDAG) (s t : Fin G.numV) (hst : s ≠ t) : ℕ :=
  G.minCutWithout ∅ s t hst

/-- The integer edge-removal cut-set bound `U = min_{Z ∈ Zs} mincut_{G - Z}(s, t)`. -/
def WiretapDAG.edgeRemovalBound (G : WiretapDAG) (t : Fin G.numV) (ht : G.source ≠ t) : ℕ :=
  G.wiretaps.inf' G.wiretaps_nonempty (fun Z => G.minCutWithout Z G.source t ht)

lemma WiretapDAG.minCutWithout_le_cut (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) {A : Finset (Fin G.numV)} (hs : s ∈ A) (ht : t ∉ A) :
    G.minCutWithout Z s t hst ≤ (G.cutEdges A \ Z).card :=
  Finset.inf'_le (f := fun A => (G.cutEdges A \ Z).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩)

lemma WiretapDAG.exists_minCutWithout (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) :
    ∃ A : Finset (Fin G.numV), s ∈ A ∧ t ∉ A ∧
      (G.cutEdges A \ Z).card = G.minCutWithout Z s t hst := by
  obtain ⟨A, hA, hmin⟩ := Finset.exists_mem_eq_inf' (G.stCuts_nonempty hst)
    (fun A => (G.cutEdges A \ Z).card)
  simp only [WiretapDAG.stCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  exact ⟨A, hA.1, hA.2, hmin.symm⟩

lemma WiretapDAG.minCutWithout_le_minCut (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) :
    G.minCutWithout Z s t hst ≤ G.minCut s t hst := by
  obtain ⟨A, hs, ht, hA⟩ := G.exists_minCutWithout ∅ hst
  calc G.minCutWithout Z s t hst
      ≤ (G.cutEdges A \ Z).card := G.minCutWithout_le_cut Z hst hs ht
    _ ≤ (G.cutEdges A \ ∅).card := Finset.card_le_card (by intro e he; simp at he ⊢; exact he.1)
    _ = G.minCut s t hst := hA

lemma WiretapDAG.edgeRemovalBound_le_minCut (G : WiretapDAG) (t : Fin G.numV) (ht : G.source ≠ t) :
    G.edgeRemovalBound t ht ≤ G.minCut G.source t ht := by
  obtain ⟨Z₀, hZ₀⟩ := G.wiretaps_nonempty
  calc G.edgeRemovalBound t ht
      ≤ G.minCutWithout Z₀ G.source t ht := Finset.inf'_le _ hZ₀
    _ ≤ G.minCut G.source t ht := G.minCutWithout_le_minCut Z₀ ht

/-! ## 2. Directed Paths and Unit Flows on DAGs -/

/-- A directed path from `u` to `v` in `G` (represented as a list of edges). -/
def WiretapDAG.IsDirPath (G : WiretapDAG) (u v : Fin G.numV) : List (Fin G.numE) → Prop
  | [] => u = v
  | e :: es => G.tail e = u ∧ G.IsDirPath (G.head e) v es

lemma WiretapDAG.isDirPath_nodup (G : WiretapDAG) {u v : Fin G.numV} {p : List (Fin G.numE)}
    (hp : G.IsDirPath u v p) : p.Nodup := by
  have hord : ∀ {u v : Fin G.numV} {p : List (Fin G.numE)},
      G.IsDirPath u v p → ∀ e ∈ p, G.topoOrd u ≤ G.topoOrd (G.tail e) := by
    intro u v p hp
    induction p generalizing u with
    | nil => intro e he; cases he
    | cons e₀ es ih =>
      rcases hp with ⟨ht, hrest⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · rw [ht]
      · have h1 : G.topoOrd u < G.topoOrd (G.head e₀) := by rw [← ht]; exact G.acyclic e₀
        have h2 := ih hrest e hmem
        omega
  induction p generalizing u with
  | nil => exact List.nodup_nil
  | cons e₀ es ih =>
    rcases hp with ⟨ht, hrest⟩
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hrest⟩
    have h1 := hord hrest e₀ hmem
    have h2 := G.acyclic e₀
    omega

lemma WiretapDAG.isDirPath_append (G : WiretapDAG) {u v w : Fin G.numV}
    {p₁ p₂ : List (Fin G.numE)} (h1 : G.IsDirPath u v p₁) (h2 : G.IsDirPath v w p₂) :
    G.IsDirPath u w (p₁ ++ p₂) := by
  induction p₁ generalizing u with
  | nil => cases h1; exact h2
  | cons e es ih => exact ⟨h1.1, ih h1.2⟩

/-- A unit-capacity `s`–`t` flow in `G - Z` is a set of edges `f` disjoint from `Z`
satisfying flow conservation at all `v ∉ {s, t}`, and `netOut s ≥ 0`. -/
structure UnitFlow (G : WiretapDAG) (Z : Finset (Fin G.numE)) (s t : Fin G.numV) where
  edges : Finset (Fin G.numE)
  disj : Disjoint edges Z
  conserv : ∀ v : Fin G.numV, v ≠ s → v ≠ t →
    (edges ∩ G.outEdges v).card = (edges ∩ G.inEdges v).card
  src_ge : (edges ∩ G.inEdges s).card ≤ (edges ∩ G.outEdges s).card

/-- The value of a unit flow: net flow leaving `s`. -/
def UnitFlow.val {G : WiretapDAG} {Z : Finset (Fin G.numE)} {s t : Fin G.numV}
    (f : UnitFlow G Z s t) : ℕ :=
  (f.edges ∩ G.outEdges s).card - (f.edges ∩ G.inEdges s).card

/-- The zero flow. -/
def UnitFlow.zero (G : WiretapDAG) (Z : Finset (Fin G.numE)) (s t : Fin G.numV) :
    UnitFlow G Z s t where
  edges := ∅
  disj := Finset.disjoint_empty_left Z
  conserv := fun _ _ _ => by simp
  src_ge := by simp

/-- Flow-cut identity (in `ℤ`): for any vertex set `A` with `s ∈ A` and `t ∉ A`,
`f.val = |f ∩ δ^+(A)| - |f ∩ δ^-(A)|`. -/
lemma UnitFlow.val_eq_cut_diff {G : WiretapDAG} {Z : Finset (Fin G.numE)} {s t : Fin G.numV}
    (f : UnitFlow G Z s t) {A : Finset (Fin G.numV)} (hs : s ∈ A) (ht : t ∉ A) :
    (f.val : ℤ) =
      ((f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∉ A)).card : ℤ) -
      ((f.edges.filter (fun e => G.tail e ∉ A ∧ G.head e ∈ A)).card : ℤ) := by
  -- Sum (|f ∩ out(v)| - |f ∩ in(v)|) over v ∈ A
  have hsum_lhs : ∑ v ∈ A, (((f.edges ∩ G.outEdges v).card : ℤ) - ((f.edges ∩ G.inEdges v).card : ℤ)) =
      (f.val : ℤ) := by
    rw [Finset.sum_eq_single s]
    · unfold UnitFlow.val
      exact (Int.ofNat_sub f.src_ge).symm
    · intro v hv hvs
      have hvt : v ≠ t := fun h => ht (h ▸ hv)
      rw [f.conserv v hvs hvt, sub_self]
    · intro h; exact absurd hs h
  -- Rewrite ∑_{v ∈ A} |f ∩ out(v)| = |{e ∈ f | tail e ∈ A}| and similarly for in(v)
  have hout : ∑ v ∈ A, (f.edges ∩ G.outEdges v).card =
      (f.edges.filter (fun e => G.tail e ∈ A)).card := by
    have h1 : ∀ v : Fin G.numV, (f.edges ∩ G.outEdges v).card =
        (f.edges.filter (fun e => G.tail e = v)).card := fun v => by
      congr 1; ext e; simp [WiretapDAG.outEdges]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨v, hv, hef, rfl⟩; exact ⟨hef, hv⟩
      · rintro ⟨hef, hmem⟩; exact ⟨G.tail e, hmem, hef, rfl⟩
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e he1 he2
      exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hin : ∑ v ∈ A, (f.edges ∩ G.inEdges v).card =
      (f.edges.filter (fun e => G.head e ∈ A)).card := by
    have h1 : ∀ v : Fin G.numV, (f.edges ∩ G.inEdges v).card =
        (f.edges.filter (fun e => G.head e = v)).card := fun v => by
      congr 1; ext e; simp [WiretapDAG.inEdges]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨v, hv, hef, rfl⟩; exact ⟨hef, hv⟩
      · rintro ⟨hef, hmem⟩; exact ⟨G.head e, hmem, hef, rfl⟩
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e he1 he2
      exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  rw [← hsum_lhs, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hout, hin]
  -- Split {e ∈ f | tail e ∈ A} into {tail ∈ A, head ∈ A} ⊔ {tail ∈ A, head ∉ A}
  have hsplit_out : (f.edges.filter (fun e => G.tail e ∈ A)).card =
      (f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∈ A)).card +
      (f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∉ A)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hsplit_in : (f.edges.filter (fun e => G.head e ∈ A)).card =
      (f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∈ A)).card +
      (f.edges.filter (fun e => G.tail e ∉ A ∧ G.head e ∈ A)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  omega

/-- Weak duality: every unit flow in `G - Z` has value `≤ |cutEdges A \ Z|`. -/
lemma UnitFlow.val_le_cut {G : WiretapDAG} {Z : Finset (Fin G.numE)} {s t : Fin G.numV}
    (f : UnitFlow G Z s t) {A : Finset (Fin G.numV)} (hs : s ∈ A) (ht : t ∉ A) :
    f.val ≤ (G.cutEdges A \ Z).card := by
  have hdiff := f.val_eq_cut_diff hs ht
  have hsub : f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∉ A) ⊆ G.cutEdges A \ Z := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hef, htA, hhA⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htA, hhA⟩,
      Finset.disjoint_left.mp f.disj hef⟩
  have hle := Finset.card_le_card hsub
  omega

/-! ## 3. Residual Graph Augmentation (Ford–Fulkerson / Max-Flow Min-Cut) -/

/-- A residual step from `u` to `v` with respect to `f` in `G - Z`:
either a forward edge `e ∉ Z ∪ f` (`tail e = u, head e = v`), or a backward edge `e ∈ f`
(`head e = u, tail e = v`). -/
inductive ResStep (G : WiretapDAG) (Z f : Finset (Fin G.numE)) where
  | fwd (e : Fin G.numE) (heZ : e ∉ Z) (hef : e ∉ f)
  | bwd (e : Fin G.numE) (hef : e ∈ f)
  deriving DecidableEq

def ResStep.edge {G : WiretapDAG} {Z f : Finset (Fin G.numE)} : ResStep G Z f → Fin G.numE
  | .fwd e _ _ => e
  | .bwd e _ => e

def ResStep.src {G : WiretapDAG} {Z f : Finset (Fin G.numE)} : ResStep G Z f → Fin G.numV
  | .fwd e _ _ => G.tail e
  | .bwd e _ => G.head e

def ResStep.dst {G : WiretapDAG} {Z f : Finset (Fin G.numE)} : ResStep G Z f → Fin G.numV
  | .fwd e _ _ => G.head e
  | .bwd e _ => G.tail e

/-- A residual path from `u` to `v`. -/
def IsResPath {G : WiretapDAG} {Z f : Finset (Fin G.numE)} (u v : Fin G.numV) :
    List (ResStep G Z f) → Prop
  | [] => u = v
  | step :: rest => step.src = u ∧ IsResPath step.dst v rest

/-- A residual path with distinct underlying edges (shortest residual path always has this). -/
def ResPathEdgesNodup {G : WiretapDAG} {Z f : Finset (Fin G.numE)} (p : List (ResStep G Z f)) : Prop :=
  (p.map ResStep.edge).Nodup

/-- Existence of a shortest (hence edge-simple) residual path whenever any residual path exists. -/
lemma exists_nodup_resPath {G : WiretapDAG} {Z f : Finset (Fin G.numE)} {u v : Fin G.numV}
    (hex : ∃ p : List (ResStep G Z f), IsResPath u v p) :
    ∃ p : List (ResStep G Z f), IsResPath u v p ∧ ResPathEdgesNodup p := by
  classical
  -- Take a path of minimum length via Nat.find
  have hex_len : ∃ n, ∃ p : List (ResStep G Z f), p.length = n ∧ IsResPath u v p := by
    obtain ⟨p, hp⟩ := hex; exact ⟨p.length, p, rfl, hp⟩
  let n₀ := Nat.find hex_len
  obtain ⟨p, hp_len, hp⟩ := Nat.find_spec hex_len
  have hmin : ∀ q : List (ResStep G Z f), IsResPath u v q → p.length ≤ q.length := fun q hq => by
    rw [hp_len]; exact Nat.find_min' hex_len ⟨q, rfl, hq⟩
  refine ⟨p, hp, ?_⟩
  -- Prove (p.map ResStep.edge).Nodup by contradiction: if an edge repeats, we can shortcut!
  -- Even simpler: prove visited vertices are distinct, hence edges are distinct!
  -- First show any two steps with the same edge must share a vertex (either same src or dst = src).
  -- Actually, prove directly that if `p` is minimal length, no vertex repeats in `p`,
  -- and no two steps have the same underlying edge (since an edge e can only be fwd OR bwd in f, not both!).
  have hstep_eq : ∀ s₁ s₂ : ResStep G Z f, s₁.edge = s₂.edge → s₁ = s₂ := by
    intro s₁ s₂ hEq
    cases s₁ with
    | fwd e₁ hZ₁ hf₁ =>
      cases s₂ with
      | fwd e₂ hZ₂ hf₂ => simp only [ResStep.edge] at hEq; subst hEq; rfl
      | bwd e₂ hf₂ => simp only [ResStep.edge] at hEq; subst hEq; exact absurd hf₂ hf₁
    | bwd e₁ hf₁ =>
      cases s₂ with
      | fwd e₂ hZ₂ hf₂ => simp only [ResStep.edge] at hEq; subst hEq; exact absurd hf₁ hf₂
      | bwd e₂ hf₂ => simp only [ResStep.edge] at hEq; subst hEq; rfl
  -- Hence (p.map edge).Nodup ↔ p.Nodup. If p is not Nodup, p = a ++ s :: b ++ s :: c,
  -- and a ++ s :: c is a strictly shorter valid residual path from u to v!
  have hpath_append : ∀ {x y z : Fin G.numV} {q₁ q₂ : List (ResStep G Z f)},
      IsResPath x y q₁ → IsResPath y z q₂ → IsResPath x z (q₁ ++ q₂) := by
    intro x y z q₁ q₂ h1 h2
    induction q₁ generalizing x with
    | nil => cases h1; exact h2
    | cons s rs ih => exact ⟨h1.1, ih h1.2⟩
  have hpath_split : ∀ {x z : Fin G.numV} {q₁ q₂ : List (ResStep G Z f)},
      IsResPath x z (q₁ ++ q₂) → ∃ y, IsResPath x y q₁ ∧ IsResPath y z q₂ := by
    intro x z q₁ q₂ h
    induction q₁ generalizing x with
    | nil => exact ⟨x, rfl, h⟩
    | cons s rs ih =>
      obtain ⟨y, hy1, hy2⟩ := ih h.2
      exact ⟨y, ⟨h.1, hy1⟩, hy2⟩
  unfold ResPathEdgesNodup
  have hp_nodup : p.Nodup := by
    by_contra hnot
    -- Extract duplicate element s in p
    have hdup : ∀ (q : List (ResStep G Z f)), ¬ q.Nodup →
        ∃ (a b c : List (ResStep G Z f)) (s : ResStep G Z f), q = a ++ s :: (b ++ s :: c) := by
      intro q
      induction q with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons x xs ih =>
        intro h
        rw [List.nodup_cons] at h
        by_cases hx : x ∈ xs
        · obtain ⟨b, c, rfl⟩ := List.append_of_mem hx
          exact ⟨[], b, c, x, rfl⟩
        · have hnot' : ¬ xs.Nodup := fun hxs => h ⟨hx, hxs⟩
          obtain ⟨a, b, c, s, rfl⟩ := ih hnot'
          exact ⟨x :: a, b, c, s, rfl⟩
    obtain ⟨a, b, c, s, hp_eq⟩ := hdup p hnot
    rw [hp_eq] at hp
    obtain ⟨y₁, ha, hrest1⟩ := hpath_split hp
    have hs1 : s.src = y₁ := hrest1.1
    obtain ⟨y₂, hb, hrest2⟩ := hpath_split hrest1.2
    have hs2 : s.src = y₂ := hrest2.1
    have hshort : IsResPath u v (a ++ s :: c) :=
      hpath_append ha ⟨hs1, hrest2.2⟩
    have hle := hmin (a ++ s :: c) hshort
    rw [hp_eq] at hle
    simp only [List.length_append, List.length_cons] at hle
    omega
  exact (List.nodup_map_iff_inj_on hp_nodup).mpr (fun s₁ _ s₂ _ hEq => hstep_eq s₁ s₂ hEq)

/-- Computable unit-flow augmentation along an edge-simple residual `s`–`t` path. -/
def UnitFlow.augmentFlow {G : WiretapDAG} {Z : Finset (Fin G.numE)} {s t : Fin G.numV}
    (hst : s ≠ t) (f : UnitFlow G Z s t)
    (p : List (ResStep G Z f.edges)) (hp : IsResPath s t p) (hnodup : ResPathEdgesNodup p) :
    { f' : UnitFlow G Z s t // f'.val = f.val + 1 } := by
  let fwdSet : Finset (Fin G.numE) :=
    (p.filterMap fun st => match st with | .fwd e _ _ => some e | .bwd _ _ => none).toFinset
  let bwdSet : Finset (Fin G.numE) :=
    (p.filterMap fun st => match st with | .fwd _ _ _ => none | .bwd e _ => some e).toFinset
  have hfwd_disj_f : Disjoint fwdSet f.edges := by
    rw [Finset.disjoint_left]; intro e he
    simp only [fwdSet, List.mem_toFinset, List.mem_filterMap] at he
    rcases he with ⟨st, _, hst_eq⟩
    cases st with
    | fwd e' _ hef => cases hst_eq; exact hef
    | bwd _ _ => cases hst_eq
  have hfwd_disj_Z : Disjoint fwdSet Z := by
    rw [Finset.disjoint_left]; intro e he
    simp only [fwdSet, List.mem_toFinset, List.mem_filterMap] at he
    rcases he with ⟨st, _, hst_eq⟩
    cases st with
    | fwd e' heZ _ => cases hst_eq; exact heZ
    | bwd _ _ => cases hst_eq
  have hbwd_sub_f : bwdSet ⊆ f.edges := by
    intro e he
    simp only [bwdSet, List.mem_toFinset, List.mem_filterMap] at he
    rcases he with ⟨st, _, hst_eq⟩
    cases st with
    | fwd _ _ _ => cases hst_eq
    | bwd e' hef => cases hst_eq; exact hef
  let f'Edges : Finset (Fin G.numE) := (f.edges \ bwdSet) ∪ fwdSet
  have hf'_disj : Disjoint f'Edges Z :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset f.disj, hfwd_disj_Z⟩
  -- For any vertex v, compute net degree change:
  -- (|f' ∩ out(v)| - |f' ∩ in(v)|) - (|f ∩ out(v)| - |f ∩ in(v)|)
  -- = (#{steps with src = v} - #{steps with dst = v})
  -- Prove by induction on any edge-nodup residual path q from u to w:
  -- ∑_{st ∈ q} ([st.src = v] - [st.dst = v]) = [u = v] - [w = v]
  have hstep_balance : ∀ (u w : Fin G.numV) (q : List (ResStep G Z f.edges)),
      IsResPath u w q → ∀ v : Fin G.numV,
      ((q.countP (fun st => decide (st.src = v)) : ℤ) - (q.countP (fun st => decide (st.dst = v)) : ℤ)) =
      (if u = v then 1 else 0) - (if w = v then 1 else 0) := by
    intro u w q hq v
    induction q generalizing u with
    | nil => cases hq; simp
    | cons st rs ih =>
      rcases hq with ⟨hsrc, hrest⟩
      have hih := ih st.dst hrest
      simp only [List.countP_cons, hsrc, decide_eq_true_eq]
      split_ifs <;> omega
  -- Connect countP(src = v) - countP(dst = v) to (fwdSet, bwdSet) cardinalities at v!
  have hdeg_change : ∀ v : Fin G.numV,
      (((f'Edges ∩ G.outEdges v).card : ℤ) - ((f'Edges ∩ G.inEdges v).card : ℤ)) -
      (((f.edges ∩ G.outEdges v).card : ℤ) - ((f.edges ∩ G.inEdges v).card : ℤ)) =
      (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
    intro v
    -- |f' ∩ out(v)| = |f ∩ out(v)| - |bwdSet ∩ out(v)| + |fwdSet ∩ out(v)|
    have hout' : ((f'Edges ∩ G.outEdges v).card : ℤ) =
        ((f.edges ∩ G.outEdges v).card : ℤ) - ((bwdSet ∩ G.outEdges v).card : ℤ) +
        ((fwdSet ∩ G.outEdges v).card : ℤ) := by
      have h1 : f'Edges ∩ G.outEdges v = ((f.edges ∩ G.outEdges v) \ (bwdSet ∩ G.outEdges v)) ∪ (fwdSet ∩ G.outEdges v) := by
        ext e; simp only [f'Edges, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj1 : Disjoint ((f.edges ∩ G.outEdges v) \ (bwdSet ∩ G.outEdges v)) (fwdSet ∩ G.outEdges v) :=
        Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.inter_subset_left)
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hfwd_disj_f.symm)
      have hsub1 : bwdSet ∩ G.outEdges v ⊆ f.edges ∩ G.outEdges v :=
        Finset.inter_subset_inter_right hbwd_sub_f
      rw [h1, Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
      have hle := Finset.card_le_card hsub1
      omega
    have hin' : ((f'Edges ∩ G.inEdges v).card : ℤ) =
        ((f.edges ∩ G.inEdges v).card : ℤ) - ((bwdSet ∩ G.inEdges v).card : ℤ) +
        ((fwdSet ∩ G.inEdges v).card : ℤ) := by
      have h1 : f'Edges ∩ G.inEdges v = ((f.edges ∩ G.inEdges v) \ (bwdSet ∩ G.inEdges v)) ∪ (fwdSet ∩ G.inEdges v) := by
        ext e; simp only [f'Edges, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj1 : Disjoint ((f.edges ∩ G.inEdges v) \ (bwdSet ∩ G.inEdges v)) (fwdSet ∩ G.inEdges v) :=
        Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.inter_subset_left)
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hfwd_disj_f.symm)
      have hsub1 : bwdSet ∩ G.inEdges v ⊆ f.edges ∩ G.inEdges v :=
        Finset.inter_subset_inter_right hbwd_sub_f
      rw [h1, Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
      have hle := Finset.card_le_card hsub1
      omega
    -- Now relate (|fwdSet ∩ out(v)| + |bwdSet ∩ in(v)|) = countP (src = v)
    -- and (|fwdSet ∩ in(v)| + |bwdSet ∩ out(v)|) = countP (dst = v)
    have hcount_eq : ∀ (q : List (ResStep G Z f.edges)), (q.map ResStep.edge).Nodup →
        ((q.countP (fun st => decide (st.src = v)) : ℤ) - (q.countP (fun st => decide (st.dst = v)) : ℤ)) =
        ((((q.filterMap fun st => match st with | .fwd e _ _ => some e | .bwd _ _ => none).toFinset ∩ G.outEdges v).card : ℤ) -
         (((q.filterMap fun st => match st with | .fwd e _ _ => some e | .bwd _ _ => none).toFinset ∩ G.inEdges v).card : ℤ)) -
        ((((q.filterMap fun st => match st with | .fwd _ _ _ => none | .bwd e _ => some e).toFinset ∩ G.outEdges v).card : ℤ) -
         (((q.filterMap fun st => match st with | .fwd _ _ _ => none | .bwd e _ => some e).toFinset ∩ G.inEdges v).card : ℤ)) := by
      intro q hqn
      induction q with
      | nil => simp
      | cons st rs ih =>
        rw [List.map_cons, List.nodup_cons] at hqn
        have hih := ih hqn.2
        have hnot_fwd : st.edge ∉ (rs.filterMap fun st => match st with | .fwd e _ _ => some e | .bwd _ _ => none).toFinset := by
          intro hmem
          simp only [List.mem_toFinset, List.mem_filterMap] at hmem
          rcases hmem with ⟨st', hst'mem, hst'eq⟩
          cases st' with
          | fwd e' hZ' hf' =>
            have he' : e' = st.edge := Option.some.inj hst'eq
            exact hqn.1 (List.mem_map.mpr ⟨.fwd e' hZ' hf', hst'mem, he'⟩)
          | bwd _ _ => cases hst'eq
        have hnot_bwd : st.edge ∉ (rs.filterMap fun st => match st with | .fwd _ _ _ => none | .bwd e _ => some e).toFinset := by
          intro hmem
          simp only [List.mem_toFinset, List.mem_filterMap] at hmem
          rcases hmem with ⟨st', hst'mem, hst'eq⟩
          cases st' with
          | fwd _ _ _ => cases hst'eq
          | bwd e' hf' =>
            have he' : e' = st.edge := Option.some.inj hst'eq
            exact hqn.1 (List.mem_map.mpr ⟨.bwd e' hf', hst'mem, he'⟩)
        cases st with
        | fwd e heZ hef =>
          set rsF := (rs.filterMap fun st => match st with | .fwd e _ _ => some e | .bwd _ _ => none).toFinset
          have h1 : ((insert e rsF ∩ G.outEdges v).card : ℤ) =
              ((rsF ∩ G.outEdges v).card : ℤ) + if G.tail e = v then 1 else 0 := by
            have he_out : (e ∈ G.outEdges v) ↔ G.tail e = v := by simp [WiretapDAG.outEdges]
            by_cases h : G.tail e = v
            · have hm : e ∈ G.outEdges v := he_out.mpr h
              have he_not : e ∉ rsF ∩ G.outEdges v := fun hc => hnot_fwd (Finset.mem_inter.mp hc).1
              rw [Finset.insert_inter_of_mem hm, Finset.card_insert_of_notMem he_not, if_pos h]
              push_cast; ring
            · have hm : e ∉ G.outEdges v := fun hc => h (he_out.mp hc)
              rw [Finset.insert_inter_of_notMem hm, if_neg h, add_zero]
          have h2 : ((insert e rsF ∩ G.inEdges v).card : ℤ) =
              ((rsF ∩ G.inEdges v).card : ℤ) + if G.head e = v then 1 else 0 := by
            have he_in : (e ∈ G.inEdges v) ↔ G.head e = v := by simp [WiretapDAG.inEdges]
            by_cases h : G.head e = v
            · have hm : e ∈ G.inEdges v := he_in.mpr h
              have he_not : e ∉ rsF ∩ G.inEdges v := fun hc => hnot_fwd (Finset.mem_inter.mp hc).1
              rw [Finset.insert_inter_of_mem hm, Finset.card_insert_of_notMem he_not, if_pos h]
              push_cast; ring
            · have hm : e ∉ G.inEdges v := fun hc => h (he_in.mp hc)
              rw [Finset.insert_inter_of_notMem hm, if_neg h, add_zero]
          have hcs : (((ResStep.fwd e heZ hef :: rs).countP (fun st => decide (st.src = v)) : ℕ) : ℤ) =
              ((rs.countP (fun st => decide (st.src = v)) : ℕ) : ℤ) + if G.tail e = v then 1 else 0 := by
            rw [List.countP_cons]; by_cases h : G.tail e = v <;> simp [ResStep.src, h]
          have hcd : (((ResStep.fwd e heZ hef :: rs).countP (fun st => decide (st.dst = v)) : ℕ) : ℤ) =
              ((rs.countP (fun st => decide (st.dst = v)) : ℕ) : ℤ) + if G.head e = v then 1 else 0 := by
            rw [List.countP_cons]; by_cases h : G.head e = v <;> simp [ResStep.dst, h]
          rw [hcs, hcd]
          simp only [List.filterMap_cons, List.toFinset_cons]
          change _ = (((insert e rsF ∩ G.outEdges v).card : ℤ) - ((insert e rsF ∩ G.inEdges v).card : ℤ)) - _
          rw [h1, h2]
          linarith [hih]
        | bwd e hef =>
          set rsB := (rs.filterMap fun st => match st with | .fwd _ _ _ => none | .bwd e _ => some e).toFinset
          have h1 : ((insert e rsB ∩ G.outEdges v).card : ℤ) =
              ((rsB ∩ G.outEdges v).card : ℤ) + if G.tail e = v then 1 else 0 := by
            have he_out : (e ∈ G.outEdges v) ↔ G.tail e = v := by simp [WiretapDAG.outEdges]
            by_cases h : G.tail e = v
            · have hm : e ∈ G.outEdges v := he_out.mpr h
              have he_not : e ∉ rsB ∩ G.outEdges v := fun hc => hnot_bwd (Finset.mem_inter.mp hc).1
              rw [Finset.insert_inter_of_mem hm, Finset.card_insert_of_notMem he_not, if_pos h]
              push_cast; ring
            · have hm : e ∉ G.outEdges v := fun hc => h (he_out.mp hc)
              rw [Finset.insert_inter_of_notMem hm, if_neg h, add_zero]
          have h2 : ((insert e rsB ∩ G.inEdges v).card : ℤ) =
              ((rsB ∩ G.inEdges v).card : ℤ) + if G.head e = v then 1 else 0 := by
            have he_in : (e ∈ G.inEdges v) ↔ G.head e = v := by simp [WiretapDAG.inEdges]
            by_cases h : G.head e = v
            · have hm : e ∈ G.inEdges v := he_in.mpr h
              have he_not : e ∉ rsB ∩ G.inEdges v := fun hc => hnot_bwd (Finset.mem_inter.mp hc).1
              rw [Finset.insert_inter_of_mem hm, Finset.card_insert_of_notMem he_not, if_pos h]
              push_cast; ring
            · have hm : e ∉ G.inEdges v := fun hc => h (he_in.mp hc)
              rw [Finset.insert_inter_of_notMem hm, if_neg h, add_zero]
          have hcs : (((ResStep.bwd e hef :: rs).countP (fun st => decide (st.src = v)) : ℕ) : ℤ) =
              ((rs.countP (fun st => decide (st.src = v)) : ℕ) : ℤ) + if G.head e = v then 1 else 0 := by
            rw [List.countP_cons]; by_cases h : G.head e = v <;> simp [ResStep.src, h]
          have hcd : (((ResStep.bwd e hef :: rs).countP (fun st => decide (st.dst = v)) : ℕ) : ℤ) =
              ((rs.countP (fun st => decide (st.dst = v)) : ℕ) : ℤ) + if G.tail e = v then 1 else 0 := by
            rw [List.countP_cons]; by_cases h : G.tail e = v <;> simp [ResStep.dst, h]
          rw [hcs, hcd]
          simp only [List.filterMap_cons, List.toFinset_cons]
          change _ = _ - (((insert e rsB ∩ G.outEdges v).card : ℤ) - ((insert e rsB ∩ G.inEdges v).card : ℤ))
          rw [h1, h2]
          linarith [hih]
    have hbal := hstep_balance s t p hp v
    have hce := hcount_eq p hnodup
    linarith
  let f' : UnitFlow G Z s t :=
    { edges := f'Edges
      disj := hf'_disj
      conserv := fun v hvs hvt => by
        have h := hdeg_change v
        have hc := f.conserv v hvs hvt
        simp only [Ne.symm hvs, Ne.symm hvt, ↓reduceIte] at h
        omega
      src_ge := by
        have h := hdeg_change s
        simp only [↓reduceIte, hst.symm] at h
        have hs0 := f.src_ge
        omega }
  refine ⟨f', ?_⟩
  have h := hdeg_change s
  simp only [↓reduceIte, hst.symm] at h
  unfold UnitFlow.val
  have hs0 := f.src_ge
  have hs' : (f'Edges ∩ G.inEdges s).card ≤ (f'Edges ∩ G.outEdges s).card := f'.src_ge
  dsimp only [f']
  omega

/-- Augmenting `f` along an edge-simple residual `s`–`t` path produces a valid unit flow
of value `f.val + 1`. -/
lemma UnitFlow.augment {G : WiretapDAG} {Z : Finset (Fin G.numE)} {s t : Fin G.numV}
    (hst : s ≠ t) (f : UnitFlow G Z s t)
    (p : List (ResStep G Z f.edges)) (hp : IsResPath s t p) (hnodup : ResPathEdgesNodup p) :
    ∃ f' : UnitFlow G Z s t, f'.val = f.val + 1 :=
  let r := f.augmentFlow hst p hp hnodup
  ⟨r.1, r.2⟩

/-- Max-flow min-cut on finite unit-capacity DAGs: there exists a unit flow `f` in `G - Z`
of value equal to `G.minCutWithout Z s t hst` (found in at most `G.numE` augmentations). -/
theorem maxFlow_eq_minCutWithout (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) :
    ∃ f : UnitFlow G Z s t, f.val = G.minCutWithout Z s t hst := by
  classical
  -- Induct on `G.numE - f.val`: start from zero flow, augment until no residual s-t path exists.
  have hstep : ∀ k : ℕ, ∀ f : UnitFlow G Z s t, G.numE - f.val ≤ k →
      ∃ f' : UnitFlow G Z s t, f'.val = G.minCutWithout Z s t hst := by
    intro k
    induction k with
    | zero =>
      intro f hf
      have hf_max : G.numE ≤ f.val := by omega
      have hcut_le : G.minCutWithout Z s t hst ≤ G.numE := by
        obtain ⟨A, hs, ht, hA⟩ := G.exists_minCutWithout Z hst
        rw [← hA]
        calc (G.cutEdges A \ Z).card ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_le_univ _
          _ = G.numE := by simp
      obtain ⟨A, hs, ht, hA⟩ := G.exists_minCutWithout Z hst
      have hval_le := f.val_le_cut hs ht
      rw [hA] at hval_le
      exact ⟨f, by omega⟩
    | succ k ih =>
      intro f hf
      by_cases hex : ∃ p : List (ResStep G Z f.edges), IsResPath s t p
      · obtain ⟨p, hp, hnodup⟩ := exists_nodup_resPath hex
        obtain ⟨f', hf'val⟩ := f.augment hst p hp hnodup
        exact ih f' (by omega)
      · -- No residual path from s to t: let A = { v | ∃ p, IsResPath s v p }
        let A : Finset (Fin G.numV) := Finset.univ.filter (fun v => ∃ p : List (ResStep G Z f.edges), IsResPath s v p)
        have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], rfl⟩⟩
        have htA : t ∉ A := fun h => hex (Finset.mem_filter.mp h).2
        -- Every edge in cutEdges A \ Z must be in f.edges (else forward residual step reaches head e ∈ A)
        have hfwd_full : f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∉ A) = G.cutEdges A \ Z := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff, WiretapDAG.cutEdges, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hef, ht, hh⟩; exact ⟨⟨ht, hh⟩, Finset.disjoint_left.mp f.disj hef⟩
          · rintro ⟨⟨ht, hh⟩, heZ⟩
            refine ⟨?_, ht, hh⟩
            by_contra hef
            apply hh
            obtain ⟨p, hp⟩ := (Finset.mem_filter.mp ht).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [.fwd e heZ hef], ?_⟩
            -- Append single step
            have happ : ∀ {u v w : Fin G.numV} {q : List (ResStep G Z f.edges)} (st : ResStep G Z f.edges),
                IsResPath u v q → st.src = v → st.dst = w → IsResPath u w (q ++ [st]) := by
              intro u v w q st hq h1 h2
              induction q generalizing u with
              | nil => cases hq; exact ⟨h1, h2⟩
              | cons s0 rs ihq => exact ⟨hq.1, ihq hq.2⟩
            exact happ (.fwd e heZ hef) hp rfl rfl
        -- No edge in f.edges can enter A (else backward residual step reaches tail e ∈ A)
        have hbwd_empty : f.edges.filter (fun e => G.tail e ∉ A ∧ G.head e ∈ A) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hef ht hh
          apply ht
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hh).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [.bwd e hef], ?_⟩
          have happ : ∀ {u v w : Fin G.numV} {q : List (ResStep G Z f.edges)} (st : ResStep G Z f.edges),
              IsResPath u v q → st.src = v → st.dst = w → IsResPath u w (q ++ [st]) := by
            intro u v w q st hq h1 h2
            induction q generalizing u with
            | nil => cases hq; exact ⟨h1, h2⟩
            | cons s0 rs ihq => exact ⟨hq.1, ihq hq.2⟩
          exact happ (.bwd e hef) hp rfl rfl
        have hdiff := f.val_eq_cut_diff hsA htA
        rw [hfwd_full, hbwd_empty, Finset.card_empty] at hdiff
        have hge : G.minCutWithout Z s t hst ≤ f.val := by
          have hle := G.minCutWithout_le_cut Z hst hsA htA
          omega
        obtain ⟨A', hs', ht', hA'⟩ := G.exists_minCutWithout Z hst
        have hle := f.val_le_cut hs' ht'
        rw [hA'] at hle
        exact ⟨f, by omega⟩
  exact hstep G.numE (UnitFlow.zero G Z s t) (by omega)

/-! ### 3b. Executable Costed Polynomial-Time Ford–Fulkerson Max-Flow Algorithm (Theorem 4(3)) -/

/-- Monadic costed computation `Cost α`: pairs a computed value `val : α` with the exact
number `steps : ℕ` of elementary operations executed to produce it. -/
structure Cost (α : Type*) where
  val : α
  steps : ℕ

namespace Cost

def pure {α : Type*} (a : α) : Cost α := ⟨a, 0⟩

def tick (n : ℕ := 1) : Cost Unit := ⟨(), n⟩

def bind {α β : Type*} (c : Cost α) (f : α → Cost β) : Cost β :=
  let r := f c.val
  ⟨r.val, c.steps + r.steps⟩

@[simp] lemma pure_val {α : Type*} (a : α) : (pure a).val = a := rfl
@[simp] lemma pure_steps {α : Type*} (a : α) : (pure a).steps = 0 := rfl
@[simp] lemma tick_steps (n : ℕ) : (tick n).steps = n := rfl
@[simp] lemma bind_val {α β : Type*} (c : Cost α) (f : α → Cost β) :
    (c.bind f).val = (f c.val).val := rfl
@[simp] lemma bind_steps {α β : Type*} (c : Cost α) (f : α → Cost β) :
    (c.bind f).steps = c.steps + (f c.val).steps := rfl

end Cost

/-- Explicit `G.numV`-entry reachability table backed by a fixed-size `Vector` (array). -/
abbrev ReachTable (G : WiretapDAG) (Z f : Finset (Fin G.numE)) :=
  Vector (Option (List (ResStep G Z f))) G.numV

/-- Initialize the `G.numV`-entry reachability table with `s ↦ some []` and `v ≠ s ↦ none`,
charging `G.numV` elementary table-write operations (one per vertex). -/
def initReachTableCosted (G : WiretapDAG) (Z f : Finset (Fin G.numE)) (s : Fin G.numV) :
    Cost (ReachTable G Z f) :=
  ⟨Vector.ofFn (fun v : Fin G.numV => if v = s then some [] else none), G.numV⟩

/-- Inspect a single edge `e` against the frozen previous-round table `prev` and update
`curr` if `e` provides a valid residual step into an unreached vertex.
Charges `1` elementary edge-inspection step. -/
def relaxEdgeCosted (G : WiretapDAG) (Z f : Finset (Fin G.numE))
    (prev curr : ReachTable G Z f) (e : Fin G.numE) : Cost (ReachTable G Z f) :=
  let next : ReachTable G Z f :=
    if hf : e ∈ f then
      match curr.get (G.tail e), prev.get (G.head e) with
      | none, some p => curr.set (G.tail e).1 (some (p ++ [.bwd e hf]))
      | _, _ => curr
    else if hZ : e ∉ Z then
      match curr.get (G.head e), prev.get (G.tail e) with
      | none, some p => curr.set (G.head e).1 (some (p ++ [.fwd e hZ hf]))
      | _, _ => curr
    else curr
  ⟨next, 1⟩

/-- Fold `relaxEdgeCosted` over a list of edges `es`, accumulating the exact number of
edge inspections executed. -/
def relaxEdgesCosted (G : WiretapDAG) (Z f : Finset (Fin G.numE))
    (prev : ReachTable G Z f) : List (Fin G.numE) → ReachTable G Z f → Cost (ReachTable G Z f)
  | [], curr => Cost.pure curr
  | e :: es, curr =>
    (relaxEdgeCosted G Z f prev curr e).bind fun curr' =>
      relaxEdgesCosted G Z f prev es curr'

/-- One synchronous Bellman–Ford/BFS relaxation round over all edges `e : Fin G.numE`,
reading from the stored table `prev` and writing newly reached vertices into `curr`. -/
def relaxRoundCosted (G : WiretapDAG) (Z f : Finset (Fin G.numE))
    (prev : ReachTable G Z f) : Cost (ReachTable G Z f) :=
  relaxEdgesCosted G Z f prev (List.finRange G.numE) prev

/-- `k`-round table-backed BFS/Bellman–Ford residual reachability from `s`, passing the
explicit `G.numV`-entry `ReachTable` from round `k` to round `k + 1` and accumulating
the exact count of elementary table-init and edge-relaxation steps. -/
def resReachTableCosted (G : WiretapDAG) (Z f : Finset (Fin G.numE)) (s : Fin G.numV) :
    ℕ → Cost (ReachTable G Z f)
  | 0 => initReachTableCosted G Z f s
  | k + 1 => (resReachTableCosted G Z f s k).bind (relaxRoundCosted G Z f)

private lemma vec_get_set {α : Type*} {n : ℕ} (v : Vector α n) (i j : Fin n) (x : α) :
    (v.set i.1 x).get j = if i = j then x else v.get j := by
  rcases v with ⟨arr, harr⟩
  simp only [Vector.get, Vector.set, Fin.cast, Array.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · have h' : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
    simp [h, h']

private lemma vec_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get, Fin.cast]

private lemma relaxEdgesCosted_steps (G : WiretapDAG) (Z f : Finset (Fin G.numE))
    (prev : ReachTable G Z f) (es : List (Fin G.numE)) (curr : ReachTable G Z f) :
    (relaxEdgesCosted G Z f prev es curr).steps = es.length := by
  induction es generalizing curr with
  | nil => rfl
  | cons e es ih =>
    simp only [relaxEdgesCosted, Cost.bind_steps, relaxEdgeCosted, ih, List.length_cons]
    omega

private lemma relaxRoundCosted_steps (G : WiretapDAG) (Z f : Finset (Fin G.numE))
    (prev : ReachTable G Z f) :
    (relaxRoundCosted G Z f prev).steps = G.numE := by
  simp [relaxRoundCosted, relaxEdgesCosted_steps]

lemma resReachTableCosted_steps (G : WiretapDAG) (Z f : Finset (Fin G.numE))
    (s : Fin G.numV) (k : ℕ) :
    (resReachTableCosted G Z f s k).steps = G.numV + k * G.numE := by
  induction k with
  | zero => simp [resReachTableCosted, initReachTableCosted]
  | succ k ih =>
    simp only [resReachTableCosted, Cost.bind_steps, ih, relaxRoundCosted_steps]
    ring

private lemma isResPath_append_step {G : WiretapDAG} {Z f : Finset (Fin G.numE)}
    {u v w : Fin G.numV} {q : List (ResStep G Z f)} (st : ResStep G Z f)
    (hq : IsResPath u v q) (h1 : st.src = v) (h2 : st.dst = w) :
    IsResPath u w (q ++ [st]) := by
  induction q generalizing u with
  | nil => cases hq; exact ⟨h1, h2⟩
  | cons s0 rs ih => exact ⟨hq.1, ih hq.2⟩

private lemma relaxEdgeCosted_mono {G : WiretapDAG} {Z f : Finset (Fin G.numE)}
    {prev curr : ReachTable G Z f} {e : Fin G.numE} {v : Fin G.numV}
    {p : List (ResStep G Z f)} (hv : curr.get v = some p) :
    (relaxEdgeCosted G Z f prev curr e).val.get v = some p := by
  unfold relaxEdgeCosted
  dsimp only
  by_cases hf : e ∈ f
  · simp only [hf, ↓reduceDIte]
    cases hcur : curr.get (G.tail e) with
    | some _ => exact hv
    | none =>
      cases hpr : prev.get (G.head e) with
      | none => exact hv
      | some q =>
        have hne : G.tail e ≠ v := fun hveq => by rw [hveq, hv] at hcur; cases hcur
        simpa [vec_get_set, hne] using hv
  · simp only [hf, ↓reduceDIte]
    by_cases hZ : e ∉ Z
    · simp only [hZ, ↓reduceDIte]
      cases hcur : curr.get (G.head e) with
      | some _ => exact hv
      | none =>
        cases hpr : prev.get (G.tail e) with
        | none => exact hv
        | some q =>
          have hne : G.head e ≠ v := fun hveq => by rw [hveq, hv] at hcur; cases hcur
          simpa [vec_get_set, hne] using hv
    · simp only [hZ, ↓reduceDIte]; exact hv

private lemma relaxEdgesCosted_mono {G : WiretapDAG} {Z f : Finset (Fin G.numE)}
    {prev : ReachTable G Z f} {es : List (Fin G.numE)} {curr : ReachTable G Z f}
    {v : Fin G.numV} {p : List (ResStep G Z f)} (hv : curr.get v = some p) :
    (relaxEdgesCosted G Z f prev es curr).val.get v = some p := by
  induction es generalizing curr with
  | nil => exact hv
  | cons e es ih =>
    simp only [relaxEdgesCosted, Cost.bind_val]
    exact ih (relaxEdgeCosted_mono hv)

private lemma resReachTable_mono {G : WiretapDAG} {Z f : Finset (Fin G.numE)} {s : Fin G.numV}
    {k : ℕ} {v : Fin G.numV} {p : List (ResStep G Z f)}
    (h : (resReachTableCosted G Z f s k).val.get v = some p) :
    (resReachTableCosted G Z f s (k + 1)).val.get v = some p := by
  simp only [resReachTableCosted, Cost.bind_val, relaxRoundCosted]
  exact relaxEdgesCosted_mono h

private lemma relaxEdgeCosted_witness {G : WiretapDAG} {Z f : Finset (Fin G.numE)}
    {prev curr : ReachTable G Z f} {e : Fin G.numE} {v : Fin G.numV}
    {p : List (ResStep G Z f)}
    (h : (relaxEdgeCosted G Z f prev curr e).val.get v = some p) :
    curr.get v = some p ∨
    ∃ (st : ResStep G Z f) (q : List (ResStep G Z f)),
      prev.get st.src = some q ∧ st.dst = v ∧ p = q ++ [st] := by
  unfold relaxEdgeCosted at h
  dsimp only at h
  by_cases hf : e ∈ f
  · simp only [hf, ↓reduceDIte] at h
    cases hcur : curr.get (G.tail e) with
    | some _ => rw [hcur] at h; exact Or.inl h
    | none =>
      cases hpr : prev.get (G.head e) with
      | none => rw [hcur, hpr] at h; exact Or.inl h
      | some q =>
        rw [hcur, hpr] at h
        rw [vec_get_set] at h
        by_cases hveq : G.tail e = v
        · simp only [hveq, ↓reduceIte, Option.some.injEq] at h
          exact Or.inr ⟨.bwd e hf, q, hpr, hveq, h.symm⟩
        · simp only [hveq, ↓reduceIte] at h
          exact Or.inl h
  · simp only [hf, ↓reduceDIte] at h
    by_cases hZ : e ∉ Z
    · rw [dif_pos hZ] at h
      cases hcur : curr.get (G.head e) with
      | some _ => rw [hcur] at h; exact Or.inl h
      | none =>
        cases hpr : prev.get (G.tail e) with
        | none => rw [hcur, hpr] at h; exact Or.inl h
        | some q =>
          rw [hcur, hpr] at h
          rw [vec_get_set] at h
          by_cases hveq : G.head e = v
          · simp only [hveq, ↓reduceIte, Option.some.injEq] at h
            exact Or.inr ⟨.fwd e hZ hf, q, hpr, hveq, h.symm⟩
          · simp only [hveq, ↓reduceIte] at h
            exact Or.inl h
    · rw [dif_neg hZ] at h; exact Or.inl h

private lemma relaxEdgesCosted_witness {G : WiretapDAG} {Z f : Finset (Fin G.numE)}
    {prev : ReachTable G Z f} {es : List (Fin G.numE)} {curr : ReachTable G Z f}
    {v : Fin G.numV} {p : List (ResStep G Z f)}
    (h : (relaxEdgesCosted G Z f prev es curr).val.get v = some p) :
    curr.get v = some p ∨
    ∃ (st : ResStep G Z f) (q : List (ResStep G Z f)),
      prev.get st.src = some q ∧ st.dst = v ∧ p = q ++ [st] := by
  induction es generalizing curr with
  | nil => exact Or.inl h
  | cons e es ih =>
    simp only [relaxEdgesCosted, Cost.bind_val] at h
    rcases ih h with hcurr' | hex
    · exact relaxEdgeCosted_witness hcurr'
    · exact Or.inr hex

private lemma resReachTable_sound {G : WiretapDAG} {Z f : Finset (Fin G.numE)} {s : Fin G.numV} :
    ∀ (k : ℕ) (v : Fin G.numV) (p : List (ResStep G Z f)),
      (resReachTableCosted G Z f s k).val.get v = some p →
        IsResPath s v p ∧
        (∀ st ∈ p, ∃ r < k,
          (resReachTableCosted G Z f s r).val.get st.dst = none ∧
          ((resReachTableCosted G Z f s (r + 1)).val.get st.dst).isSome) ∧
        (∀ i j (hi : i < p.length) (hj : j < p.length), i < j → (p[i]'hi).dst ≠ (p[j]'hj).dst) := by
  intro k
  induction k with
  | zero =>
    intro v p hp
    simp only [resReachTableCosted, initReachTableCosted, vec_get_ofFn] at hp
    split_ifs at hp with hvs
    cases hp; exact ⟨hvs.symm, fun _ h => by simp at h, fun _ _ hi _ _ => by simp at hi⟩
  | succ k ih =>
    intro v p hp
    simp only [resReachTableCosted, Cost.bind_val, relaxRoundCosted] at hp
    cases hprev : (resReachTableCosted G Z f s k).val.get v with
    | some p0 =>
      have hsame : (relaxEdgesCosted G Z f (resReachTableCosted G Z f s k).val
          (List.finRange G.numE) (resReachTableCosted G Z f s k).val).val.get v = some p0 :=
        relaxEdgesCosted_mono hprev
      rw [hsame] at hp; cases hp
      obtain ⟨hpath, hdisc, hdst⟩ := ih v p hprev
      exact ⟨hpath, fun st hst => let ⟨r, hr, h1, h2⟩ := hdisc st hst; ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩, hdst⟩
    | none =>
      rcases relaxEdgesCosted_witness hp with hcontr | ⟨st, q, hq, hdst_v, rfl⟩
      · rw [hprev] at hcontr; cases hcontr
      obtain ⟨hq_path, hq_disc, hq_dst⟩ := ih st.src q hq
      have hst_disc : (resReachTableCosted G Z f s k).val.get st.dst = none ∧
          ((resReachTableCosted G Z f s (k + 1)).val.get st.dst).isSome := by
        rw [hdst_v]
        refine ⟨hprev, ?_⟩
        have hstep_eq : (resReachTableCosted G Z f s (k + 1)).val.get v = some (q ++ [st]) := hp
        simp [hstep_eq]
      refine ⟨isResPath_append_step st hq_path rfl hdst_v, ?_, ?_⟩
      · intro st' hst'
        rw [List.mem_append, List.mem_singleton] at hst'
        rcases hst' with hst' | rfl
        · obtain ⟨r, hr, h1, h2⟩ := hq_disc st' hst'
          exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
        · exact ⟨k, Nat.lt_succ_self k, hst_disc.1, hst_disc.2⟩
      · intro i j hi hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hjq : j < q.length
        · have hiq : i < q.length := Nat.lt_trans hij hjq
          rw [List.getElem_append_left hiq, List.getElem_append_left hjq]
          exact hq_dst i j hiq hjq hij
        · have hjeq : j = q.length := by omega
          have hiq : i < q.length := by omega
          subst hjeq
          rw [List.getElem_append_left hiq, List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          intro hEq
          obtain ⟨r, hr, _, hr_some⟩ := hq_disc (q[i]'hiq) (List.getElem_mem hiq)
          have hmono : ∀ n, r + 1 ≤ n → ((resReachTableCosted G Z f s n).val.get (q[i]'hiq).dst).isSome := by
            intro n hn
            induction n with
            | zero => omega
            | succ m ihm =>
              by_cases hm : r + 1 = m + 1
              · rw [← hm]; exact hr_some
              · obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (ihm (by omega))
                rw [resReachTable_mono hp']; rfl
          have hk_some := hmono k (by omega)
          rw [hEq, hst_disc.1] at hk_some
          simp at hk_some

private lemma resReachTable_nodup {G : WiretapDAG} {Z f : Finset (Fin G.numE)} {s v : Fin G.numV}
    {k : ℕ} {p : List (ResStep G Z f)} (h : (resReachTableCosted G Z f s k).val.get v = some p) :
    ResPathEdgesNodup p := by
  have hdst := (resReachTable_sound k v p h).2.2
  rw [ResPathEdgesNodup, List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at hEq
  have hstep_eq : ∀ (s₁ s₂ : ResStep G Z f), s₁.edge = s₂.edge → s₁ = s₂ := by
    intro s₁ s₂ he
    cases s₁ with
    | fwd e₁ hZ₁ hf₁ =>
      cases s₂ with
      | fwd e₂ hZ₂ hf₂ => cases he; rfl
      | bwd e₂ hf₂ => cases he; exact absurd hf₂ hf₁
    | bwd e₁ hf₁ =>
      cases s₂ with
      | fwd e₂ hZ₂ hf₂ => cases he; exact absurd hf₁ hf₂
      | bwd e₂ hf₂ => cases he; rfl
  have hst_eq : p[i]'hi = p[j]'hj := hstep_eq _ _ hEq
  by_contra hne
  have hne' : i ≠ j := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hdst i j hi hj hlt (congrArg ResStep.dst hst_eq)
  · exact hdst j i hj hi hgt (congrArg ResStep.dst hst_eq.symm)

private lemma relaxEdgesCosted_complete_step {G : WiretapDAG} {Z f : Finset (Fin G.numE)}
    {prev : ReachTable G Z f} {es : List (Fin G.numE)} {curr : ReachTable G Z f}
    (st : ResStep G Z f) (q : List (ResStep G Z f))
    (hmem : st.edge ∈ es) (hprev : prev.get st.src = some q) :
    ((relaxEdgesCosted G Z f prev es curr).val.get st.dst).isSome := by
  induction es generalizing curr with
  | nil => cases hmem
  | cons e es ih =>
    simp only [relaxEdgesCosted, Cost.bind_val]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hcurr' : ((relaxEdgeCosted G Z f prev curr st.edge).val.get st.dst).isSome := by
        cases st with
        | fwd e hZ hf =>
          simp only [ResStep.edge, ResStep.src, ResStep.dst] at hprev ⊢
          unfold relaxEdgeCosted
          dsimp only
          have hnotf : ¬ (e ∈ f) := hf
          rw [dif_neg hnotf, dif_pos hZ]
          cases hcur : curr.get (G.head e) with
          | some p0 => simp [hcur]
          | none => simp [hcur, hprev, vec_get_set]
        | bwd e hf =>
          unfold relaxEdgeCosted
          simp only [ResStep.edge, ResStep.src, ResStep.dst] at hprev ⊢
          simp only [hf, ↓reduceDIte]
          cases hcur : curr.get (G.tail e) with
          | some p0 => simp [hcur]
          | none => simp [hcur, hprev, vec_get_set]
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hcurr'
      rw [relaxEdgesCosted_mono hp']; rfl
    · exact ih hmem'

private lemma resReachTable_complete_len {G : WiretapDAG} {Z f : Finset (Fin G.numE)} {s : Fin G.numV} :
    ∀ (k : ℕ) (v : Fin G.numV) (p : List (ResStep G Z f)),
      IsResPath s v p → p.length ≤ k → ((resReachTableCosted G Z f s k).val.get v).isSome := by
  intro k
  induction k with
  | zero =>
    intro v p hp hlen
    cases p with
    | nil =>
      cases hp
      simp [resReachTableCosted, initReachTableCosted, vec_get_ofFn]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro v p hp hlen
    cases hrev : p.reverse with
    | nil =>
      have hp_nil : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp_nil; cases hp
      have h0 : (resReachTableCosted G Z f s 0).val.get s = some [] := by
        simp [resReachTableCosted, initReachTableCosted, vec_get_ofFn]
      have hmono : ∀ n, ((resReachTableCosted G Z f s n).val.get s).isSome := by
        intro n; induction n with
        | zero => simp [h0]
        | succ m ihm =>
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ihm
          rw [resReachTable_mono hq]; rfl
      exact hmono (k + 1)
    | cons st revq =>
      have hp_eq : p = revq.reverse ++ [st] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hp_eq
      have hsplit : ∀ {u w : Fin G.numV} {q : List (ResStep G Z f)} {s0 : ResStep G Z f},
          IsResPath u w (q ++ [s0]) → IsResPath u s0.src q ∧ s0.dst = w := by
        intro u w q s0 hq
        induction q generalizing u with
        | nil => exact ⟨hq.1.symm, hq.2⟩
        | cons x xs ihq =>
          obtain ⟨h1, h2⟩ := ihq hq.2
          exact ⟨⟨hq.1, h1⟩, h2⟩
      obtain ⟨hq_path, hst_dst⟩ := hsplit hp
      have hq_len : revq.reverse.length ≤ k := by rw [List.length_reverse]; simp at hlen; omega
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (ih st.src revq.reverse hq_path hq_len)
      rw [← hst_dst]
      simp only [resReachTableCosted, Cost.bind_val, relaxRoundCosted]
      exact relaxEdgesCosted_complete_step st q' (List.mem_finRange st.edge) hq'

private lemma resReachTable_complete {G : WiretapDAG} {Z f : Finset (Fin G.numE)} {s t : Fin G.numV}
    (hex : ∃ p : List (ResStep G Z f), IsResPath s t p) :
    ((resReachTableCosted G Z f s G.numV).val.get t).isSome := by
  classical
  let n := Nat.find (show ∃ k, ∃ p : List (ResStep G Z f), IsResPath s t p ∧ p.length = k from
    let ⟨p, hp⟩ := hex; ⟨p.length, p, hp, rfl⟩)
  obtain ⟨p, hp, hlen⟩ := Nat.find_spec (show ∃ k, ∃ p : List (ResStep G Z f), IsResPath s t p ∧ p.length = k from
    let ⟨p, hp⟩ := hex; ⟨p.length, p, hp, rfl⟩)
  have hmin : ∀ q : List (ResStep G Z f), IsResPath s t q → p.length ≤ q.length := fun q hq =>
    hlen ▸ Nat.find_min' _ ⟨q, hq, rfl⟩
  have hlen_le : p.length ≤ G.numV := by
    by_contra hgt
    push_neg at hgt
    let verts : Fin (p.length + 1) → Fin G.numV := fun i =>
      if h : i.1 < p.length then (p[i.1]'h).src else t
    have hnotinj : ¬ Function.Injective verts := by
      intro hinj
      have hcard := Fintype.card_le_of_injective verts hinj
      simp only [Fintype.card_fin] at hcard; omega
    rw [Function.Injective] at hnotinj
    push_neg at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    have hshort : ∀ (a b : Fin (p.length + 1)), a.1 < b.1 → verts a = verts b →
        ∃ q : List (ResStep G Z f), IsResPath s t q ∧ q.length < p.length := by
      intro a b hab hveq
      have hprefix : ∀ (k : ℕ) (hk : k ≤ p.length),
          IsResPath s (verts ⟨k, by omega⟩) (p.take k) ∧
          IsResPath (verts ⟨k, by omega⟩) t (p.drop k) := by
        intro k hk
        induction k with
        | zero =>
          simp only [List.take_zero, List.drop_zero, verts]
          cases p with
          | nil => simp only [List.length_nil, lt_self_iff_false, ↓reduceDIte]; exact ⟨hp, rfl⟩
          | cons s0 rs => simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]; exact ⟨hp.1.symm, hp.1.symm ▸ hp⟩
        | succ m ihm =>
          obtain ⟨h1, h2⟩ := ihm (by omega)
          have hm : m < p.length := by omega
          have hdrop : p.drop m = (p[m]'hm) :: p.drop (m + 1) := List.drop_eq_getElem_cons hm
          rw [hdrop] at h2
          have htake : p.take (m + 1) = p.take m ++ [p[m]'hm] := List.take_succ_eq_append_getElem hm
          have hdst : (p[m]'hm).dst = verts ⟨m + 1, by omega⟩ := by
            by_cases hlt : m + 1 < p.length
            · simp only [verts, hlt, ↓reduceDIte]
              have hd2 : p.drop (m + 1) = (p[m + 1]'hlt) :: p.drop (m + 2) := List.drop_eq_getElem_cons hlt
              rw [hd2] at h2; exact h2.2.1.symm
            · simp only [verts, hlt, ↓reduceDIte]
              have hd2 : p.drop (m + 1) = [] := List.drop_eq_nil_of_le (by omega)
              rw [hd2] at h2; exact h2.2
          have hsrc : (p[m]'hm).src = verts ⟨m, by omega⟩ := by simp [verts, hm]
          rw [htake]
          exact ⟨isResPath_append_step _ h1 hsrc hdst, hdst ▸ h2.2⟩
      have ha_pre := (hprefix a.1 (by omega)).1
      have hb_suf := (hprefix b.1 (by omega)).2
      rw [← hveq] at hb_suf
      have happ : ∀ {u v w : Fin G.numV} {q₁ q₂ : List (ResStep G Z f)},
          IsResPath u v q₁ → IsResPath v w q₂ → IsResPath u w (q₁ ++ q₂) := by
        intro u v w q₁ q₂ h1 h2
        induction q₁ generalizing u with
        | nil => cases h1; exact h2
        | cons x xs ihq => exact ⟨h1.1, ihq h1.2⟩
      refine ⟨p.take a.1 ++ p.drop b.1, happ ha_pre hb_suf, ?_⟩
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · obtain ⟨q, hq, hqlt⟩ := hshort i j hlt hij_eq
      exact absurd (hmin q hq) (not_le_of_gt hqlt)
    · obtain ⟨q, hq, hqlt⟩ := hshort j i hgt hij_eq.symm
      exact absurd (hmin q hq) (not_le_of_gt hqlt)
  exact resReachTable_complete_len G.numV t p hp hlen_le

/-- Executable costed Ford–Fulkerson loop returning `Cost (UnitFlow G Z s t)` for `(G - Z, s, t)`
in at most `G.numE` augmentations. Each iteration executes the table-backed BFS/Bellman–Ford
search `resReachTableCosted`, charges `1` step for checking `table.get t`, and charges `p.length`
steps for augmenting along the returned residual path `p`. -/
def fordFulkersonLoop (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) :
    ℕ → UnitFlow G Z s t → Cost (UnitFlow G Z s t)
  | 0, f => Cost.pure f
  | fuel + 1, f =>
    let rt := resReachTableCosted G Z f.edges s G.numV
    match h : rt.val.get t with
    | none => ⟨f, rt.steps + 1⟩
    | some p =>
      let f' := (f.augmentFlow hst p (resReachTable_sound G.numV t p h).1
        (resReachTable_nodup h)).1
      let rest := fordFulkersonLoop G Z hst fuel f'
      ⟨rest.val, rt.steps + 1 + p.length + rest.steps⟩

/-- Executable costed polynomial-time unit-capacity maximum flow for `G - Z`. -/
def computeMaxFlow (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) : Cost ℕ :=
  let r := fordFulkersonLoop G Z hst (G.numE + 1) (UnitFlow.zero G Z s t)
  ⟨r.val.val, r.steps⟩

/-- Executable costed polynomial-time algorithm computing `U = min_{Z ∈ Zs} mincut_{G - Z}(s, t)`
and accumulating the exact elementary step count across `|Zs|` Ford–Fulkerson runs. -/
def computeEdgeRemovalBound (G : WiretapDAG) (t : Fin G.numV) (hst : G.source ≠ t) : Cost ℕ :=
  let vals := G.wiretaps.attach.image fun Z => (computeMaxFlow G Z.1 hst).val
  let totalSteps := ∑ Z ∈ G.wiretaps, (computeMaxFlow G Z hst).steps
  ⟨vals.inf' (by
    obtain ⟨Z₀, hZ₀⟩ := G.wiretaps_nonempty
    exact ⟨_, Finset.mem_image.mpr ⟨⟨Z₀, hZ₀⟩, Finset.mem_attach _ _, rfl⟩⟩) id, totalSteps⟩

theorem computeMaxFlow_spec (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) :
    (computeMaxFlow G Z hst).val = G.minCutWithout Z s t hst ∧
    (computeMaxFlow G Z hst).steps ≤ (G.numE + 1) * (G.numV + 1) * (G.numE + 1) := by
  have hloop : ∀ (fuel : ℕ) (f : UnitFlow G Z s t),
      G.numE - f.val < fuel →
      (fordFulkersonLoop G Z hst fuel f).val.val = G.minCutWithout Z s t hst ∧
      (fordFulkersonLoop G Z hst fuel f).steps ≤ fuel * ((G.numV + 1) * (G.numE + 1)) := by
    intro fuel
    induction fuel with
    | zero => intro f hlt; omega
    | succ fuel ih =>
      intro f hlt
      unfold fordFulkersonLoop
      dsimp only
      split
      · rename_i hnone
        have hex : ¬ ∃ p : List (ResStep G Z f.edges), IsResPath s t p := fun h => by
          have hs := resReachTable_complete h
          rw [hnone] at hs; simp at hs
        classical
        let A : Finset (Fin G.numV) := Finset.univ.filter (fun v => ∃ p : List (ResStep G Z f.edges), IsResPath s v p)
        have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], rfl⟩⟩
        have htA : t ∉ A := fun h => hex (Finset.mem_filter.mp h).2
        have hfwd_full : f.edges.filter (fun e => G.tail e ∈ A ∧ G.head e ∉ A) = G.cutEdges A \ Z := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff, WiretapDAG.cutEdges, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hef, ht, hh⟩; exact ⟨⟨ht, hh⟩, Finset.disjoint_left.mp f.disj hef⟩
          · rintro ⟨⟨ht, hh⟩, heZ⟩
            refine ⟨?_, ht, hh⟩
            by_contra hef
            apply hh
            obtain ⟨p, hp⟩ := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [.fwd e heZ hef],
              isResPath_append_step (w := G.head e) (.fwd e heZ hef) hp rfl rfl⟩
        have hbwd_empty : f.edges.filter (fun e => G.tail e ∉ A ∧ G.head e ∈ A) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hef ht hh
          apply ht
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hh).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [.bwd e hef],
            isResPath_append_step (w := G.tail e) (.bwd e hef) hp rfl rfl⟩
        have hdiff := f.val_eq_cut_diff hsA htA
        rw [hfwd_full, hbwd_empty, Finset.card_empty] at hdiff
        have hge : G.minCutWithout Z s t hst ≤ f.val := by
          have hle := G.minCutWithout_le_cut Z hst hsA htA; omega
        obtain ⟨A', hs', ht', hA'⟩ := G.exists_minCutWithout Z hst
        have hle := f.val_le_cut hs' ht'; rw [hA'] at hle
        refine ⟨by dsimp only; omega, ?_⟩
        dsimp only
        rw [resReachTableCosted_steps]
        have h1 : G.numV + G.numV * G.numE + 1 ≤ (G.numV + 1) * (G.numE + 1) := by nlinarith
        have h2 : 1 * ((G.numV + 1) * (G.numE + 1)) ≤ (fuel + 1) * ((G.numV + 1) * (G.numE + 1)) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos _)
        linarith
      · rename_i p hsome
        set f' := (f.augmentFlow hst p (resReachTable_sound G.numV t p hsome).1
          (resReachTable_nodup hsome)).1
        have hf'val : f'.val = f.val + 1 :=
          (f.augmentFlow hst p (resReachTable_sound G.numV t p hsome).1
            (resReachTable_nodup hsome)).2
        have hf'le : f'.val ≤ G.numE := by
          obtain ⟨A', hs', ht', _⟩ := G.exists_minCutWithout Z hst
          have h1 := f'.val_le_cut hs' ht'
          have h2 : (G.cutEdges A' \ Z).card ≤ G.numE := by
            calc (G.cutEdges A' \ Z).card ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_le_univ _
              _ = G.numE := by simp
          omega
        have hlt' : G.numE - f'.val < fuel := by rw [hf'val] at hf'le ⊢; omega
        have hplen : p.length ≤ G.numE := by
          have hnod : (p.map ResStep.edge).Nodup := resReachTable_nodup hsome
          have hcard : (p.map ResStep.edge).toFinset.card ≤ G.numE := by
            calc (p.map ResStep.edge).toFinset.card
                ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_le_univ _
              _ = G.numE := by simp
          rw [List.toFinset_card_of_nodup hnod, List.length_map] at hcard
          exact hcard
        obtain ⟨h1, h2⟩ := ih f' hlt'
        refine ⟨h1, ?_⟩
        dsimp only
        rw [resReachTableCosted_steps]
        have hiter : G.numV + G.numV * G.numE + 1 + p.length ≤ (G.numV + 1) * (G.numE + 1) := by
          nlinarith
        calc G.numV + G.numV * G.numE + 1 + p.length + (fordFulkersonLoop G Z hst fuel f').steps
            ≤ (G.numV + 1) * (G.numE + 1) + fuel * ((G.numV + 1) * (G.numE + 1)) := Nat.add_le_add hiter h2
          _ = (fuel + 1) * ((G.numV + 1) * (G.numE + 1)) := by ring
  obtain ⟨h1, h2⟩ := hloop (G.numE + 1) (UnitFlow.zero G Z s t) (by simp [UnitFlow.zero, UnitFlow.val])
  exact ⟨h1, by simpa [computeMaxFlow, mul_assoc] using h2⟩

/-- **Theorem 4(3) (Polynomial-Time Computability of `U` via `|Zs|` Max-Flow Runs):**
The executable costed table-backed algorithm `computeEdgeRemovalBound G t hst` computes
`U = G.edgeRemovalBound t hst` using at most `|Zs| * (|E| + 1) * (|V| + 1) * (|E| + 1)`
actual elementary table-initialization, edge-relaxation, and path-augmentation operations. -/
theorem computeEdgeRemovalBound_spec (G : WiretapDAG) (t : Fin G.numV) (hst : G.source ≠ t) :
    (computeEdgeRemovalBound G t hst).val = G.edgeRemovalBound t hst ∧
    (computeEdgeRemovalBound G t hst).steps ≤
      G.wiretaps.card * ((G.numE + 1) * (G.numV + 1) * (G.numE + 1)) := by
  constructor
  · unfold computeEdgeRemovalBound WiretapDAG.edgeRemovalBound
    dsimp only
    apply le_antisymm
    · obtain ⟨Z, hZ, hmin⟩ := Finset.exists_mem_eq_inf' G.wiretaps_nonempty
        (fun Z => G.minCutWithout Z G.source t hst)
      rw [hmin]
      refine le_trans (Finset.inf'_le (f := (id : ℕ → ℕ))
        (Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩)) ?_
      simp [(computeMaxFlow_spec G Z hst).1]
    · refine Finset.le_inf' _ _ fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨⟨Z, hZ⟩, _, rfl⟩
      rw [id_eq, (computeMaxFlow_spec G Z hst).1]
      exact Finset.inf'_le (fun Z => G.minCutWithout Z G.source t hst) hZ
  · unfold computeEdgeRemovalBound
    dsimp only
    calc ∑ Z ∈ G.wiretaps, (computeMaxFlow G Z hst).steps
        ≤ ∑ _Z ∈ G.wiretaps, ((G.numE + 1) * (G.numV + 1) * (G.numE + 1)) :=
          Finset.sum_le_sum fun Z _ => (computeMaxFlow_spec G Z hst).2
      _ = G.wiretaps.card * ((G.numE + 1) * (G.numV + 1) * (G.numE + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]

/-! ## 4. Flow Decomposition into Edge-Disjoint Directed Paths (Menger's Theorem) -/

/-- A unit flow of value `k` in a DAG decomposes into `k` edge-disjoint directed `s`–`t` paths
contained in `f.edges` (hence disjoint from `Z`). -/
theorem menger_dag (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) (hs_in : G.inEdges s = ∅) :
    ∃ paths : Fin (G.minCutWithout Z s t hst) → List (Fin G.numE),
      (∀ i, G.IsDirPath s t (paths i)) ∧
      (∀ i, ∀ e ∈ paths i, e ∉ Z) ∧
      (∀ i j, i ≠ j → ∀ e, e ∈ paths i → e ∉ paths j) := by
  classical
  obtain ⟨f, hf_val⟩ := maxFlow_eq_minCutWithout G Z hst
  -- General decomposition by induction on `k = f.val`
  have hdecomp : ∀ (k : ℕ) (f : UnitFlow G Z s t), f.val = k →
      ∃ paths : Fin k → List (Fin G.numE),
        (∀ i, G.IsDirPath s t (paths i)) ∧
        (∀ i, ∀ e ∈ paths i, e ∈ f.edges) ∧
        (∀ i j, i ≠ j → ∀ e, e ∈ paths i → e ∉ paths j) := by
    intro k
    induction k with
    | zero =>
      intro f _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro f hfval
      -- Since f.val = k + 1 ≥ 1 and inEdges s = ∅, there is an outgoing edge of f at s
      have hs_out_ne : (f.edges ∩ G.outEdges s).Nonempty := by
        have hcard : 0 < (f.edges ∩ G.outEdges s).card := by
          unfold UnitFlow.val at hfval; omega
        exact Finset.card_pos.mp hcard
      -- Greedily walk along edges of f from any v with an outgoing edge in f until reaching t!
      let maxTopo : ℕ := (Finset.univ : Finset (Fin G.numV)).sup G.topoOrd
      have hwalk : ∀ (v : Fin G.numV), (f.edges ∩ G.outEdges v).Nonempty →
          ∃ p : List (Fin G.numE), G.IsDirPath v t p ∧ (∀ e ∈ p, e ∈ f.edges) := by
        intro v
        induction hord : (maxTopo + 1 - G.topoOrd v) using Nat.strong_induction_on generalizing v with
        | ind d ihv =>
          intro hne
          obtain ⟨e, he⟩ := hne
          have hef : e ∈ f.edges := (Finset.mem_inter.mp he).1
          have htail : G.tail e = v := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
          by_cases hhead : G.head e = t
          · exact ⟨[e], ⟨htail, hhead⟩, fun e' he' => by simp at he'; rwa [he']⟩
          · -- G.head e ≠ t and G.head e ≠ s (since inEdges s = ∅), so flow conservation gives an out-edge!
            have hne_s : G.head e ≠ s := by
              intro h
              have hmem : e ∈ G.inEdges s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hs_in] at hmem; exact Finset.notMem_empty e hmem
            have hin_pos : 0 < (f.edges ∩ G.inEdges (G.head e)).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hef, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
            have hout_ne : (f.edges ∩ G.outEdges (G.head e)).Nonempty := by
              rw [← Finset.card_pos, f.conserv (G.head e) hne_s hhead]; exact hin_pos
            have hlt : G.topoOrd v < G.topoOrd (G.head e) := by rw [← htail]; exact G.acyclic e
            have hbound : G.topoOrd (G.head e) ≤ maxTopo :=
              Finset.le_sup (f := G.topoOrd) (Finset.mem_univ (G.head e))
            obtain ⟨p', hp', hp'f⟩ := ihv (maxTopo + 1 - G.topoOrd (G.head e)) (by omega) (G.head e) rfl hout_ne
            exact ⟨e :: p', ⟨htail, hp'⟩, fun e' he' => by
              rcases List.mem_cons.mp he' with rfl | hmem
              · exact hef
              · exact hp'f e' hmem⟩
      obtain ⟨p, hp, hpf⟩ := hwalk s hs_out_ne
      -- Remove p's edges from f to get a UnitFlow of value k!
      let pSet : Finset (Fin G.numE) := p.toFinset
      have hpSet_sub : pSet ⊆ f.edges := fun e he => hpf e (List.mem_toFinset.mp he)
      have hp_nodup : p.Nodup := G.isDirPath_nodup hp
      -- Degree change of removing a simple s-t path p: -1 at s, +1 at t, 0 elsewhere
      have hdeg_p : ∀ v : Fin G.numV,
          (((pSet ∩ G.outEdges v).card : ℤ) - ((pSet ∩ G.inEdges v).card : ℤ)) =
          (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
        have hgen : ∀ (u w : Fin G.numV) (q : List (Fin G.numE)),
            G.IsDirPath u w q → q.Nodup → ∀ v : Fin G.numV,
            (((q.toFinset ∩ G.outEdges v).card : ℤ) - ((q.toFinset ∩ G.inEdges v).card : ℤ)) =
            (if u = v then 1 else 0) - (if w = v then 1 else 0) := by
          intro u w q hq hqn v
          induction q generalizing u with
          | nil => cases hq; simp
          | cons e rs ihq =>
            rcases hq with ⟨ht, hrest⟩
            rw [List.nodup_cons] at hqn
            have hih := ihq (G.head e) hrest hqn.2
            have hnot : e ∉ rs.toFinset := by simpa using hqn.1
            rw [List.toFinset_cons]
            have h1 : (insert e rs.toFinset ∩ G.outEdges v).card =
                (rs.toFinset ∩ G.outEdges v).card + if e ∈ G.outEdges v then 1 else 0 := by
              by_cases h : e ∈ G.outEdges v
              · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem (by simp [hnot]), if_pos h]
              · rw [Finset.insert_inter_of_notMem h, if_neg h, add_zero]
            have h2 : (insert e rs.toFinset ∩ G.inEdges v).card =
                (rs.toFinset ∩ G.inEdges v).card + if e ∈ G.inEdges v then 1 else 0 := by
              by_cases h : e ∈ G.inEdges v
              · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem (by simp [hnot]), if_pos h]
              · rw [Finset.insert_inter_of_notMem h, if_neg h, add_zero]
            have he_out : (e ∈ G.outEdges v) ↔ u = v := by simp [WiretapDAG.outEdges, ht]
            have he_in : (e ∈ G.inEdges v) ↔ G.head e = v := by simp [WiretapDAG.inEdges]
            rw [h1, h2]
            simp only [he_out, he_in]
            by_cases hu : u = v <;> by_cases hh : G.head e = v <;> by_cases hw : w = v <;>
              simp only [hu, hh, hw, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one] at hih ⊢ <;>
              omega
        exact hgen s t p hp hp_nodup
      let f' : UnitFlow G Z s t :=
        { edges := f.edges \ pSet
          disj := Finset.disjoint_of_subset_left Finset.sdiff_subset f.disj
          conserv := fun v hvs hvt => by
            have hdp := hdeg_p v
            simp only [Ne.symm hvs, Ne.symm hvt, ↓reduceIte, sub_self] at hdp
            have h1 : (f.edges \ pSet) ∩ G.outEdges v = (f.edges ∩ G.outEdges v) \ (pSet ∩ G.outEdges v) := by
              ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
            have h2 : (f.edges \ pSet) ∩ G.inEdges v = (f.edges ∩ G.inEdges v) \ (pSet ∩ G.inEdges v) := by
              ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hsub1 : pSet ∩ G.outEdges v ⊆ f.edges ∩ G.outEdges v := Finset.inter_subset_inter_right hpSet_sub
            have hsub2 : pSet ∩ G.inEdges v ⊆ f.edges ∩ G.inEdges v := Finset.inter_subset_inter_right hpSet_sub
            rw [h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1,
              Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2]
            have hle1 := Finset.card_le_card hsub1
            have hle2 := Finset.card_le_card hsub2
            have hc := f.conserv v hvs hvt
            omega
          src_ge := by
            rw [hs_in, Finset.inter_empty, Finset.card_empty]; exact Nat.zero_le _ }
      have hf'val : f'.val = k := by
        have hdp := hdeg_p s
        simp only [↓reduceIte, hst.symm, sub_zero] at hdp
        have h1 : (f.edges \ pSet) ∩ G.outEdges s = (f.edges ∩ G.outEdges s) \ (pSet ∩ G.outEdges s) := by
          ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hsub1 : pSet ∩ G.outEdges s ⊆ f.edges ∩ G.outEdges s := Finset.inter_subset_inter_right hpSet_sub
        have hle1 := Finset.card_le_card hsub1
        unfold UnitFlow.val at hfval ⊢
        simp only [f', hs_in, Finset.inter_empty, Finset.card_empty, Nat.sub_zero] at hfval hdp ⊢
        rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
        omega
      obtain ⟨rest, hrest_p, hrest_f, hrest_disj⟩ := ih f' hf'val
      refine ⟨Fin.cons p rest, ?_, ?_, ?_⟩
      · intro i; cases i using Fin.cases with
        | zero => exact hp
        | succ j => exact hrest_p j
      · intro i e he
        cases i using Fin.cases with
        | zero => exact hpf e he
        | succ j => exact (Finset.mem_sdiff.mp (hrest_f j e he)).1
      · intro i j hij e hei hej
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' => exact (Finset.mem_sdiff.mp (hrest_f j' e hej)).2 (List.mem_toFinset.mpr hei)
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact (Finset.mem_sdiff.mp (hrest_f i' e hei)).2 (List.mem_toFinset.mpr hej)
          | succ j' => exact hrest_disj i' j' (fun h => hij (congrArg Fin.succ h)) e hei hej
  obtain ⟨paths, hp, hpf, hdisj⟩ := hdecomp (G.minCutWithout Z s t hst) f hf_val
  exact ⟨paths, hp, fun i e he => Finset.disjoint_left.mp f.disj (hpf i e he), hdisj⟩

/-! ## 5. Weak-Secrecy Cut-Set Converse (`C_s^w(G, {t}, Z) ≤ U`) -/

/-- On any `s`–`t` cut `A` (`G.source ∈ A`, `t ∉ A`), every edge `e` with `G.tail e ∉ A`
has `c.evalEdge m r e` determined solely by the edge values on `G.cutEdges A`. -/
lemma WiretapCode.evalEdge_det_by_cut {G : WiretapDAG} {n K : ℕ} (c : WiretapCode G n K)
    {A : Finset (Fin G.numV)} (hs : G.source ∈ A)
    (m₁ m₂ : Fin K) (r₁ r₂ : Fin c.numRand)
    (hcut : ∀ e ∈ G.cutEdges A, c.evalEdge m₁ r₁ e = c.evalEdge m₂ r₂ e) :
    ∀ e : Fin G.numE, G.tail e ∉ A → c.evalEdge m₁ r₁ e = c.evalEdge m₂ r₂ e := by
  intro e
  induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    intro htail
    have hne : G.tail e ≠ G.source := fun h => htail (h ▸ hs)
    rw [c.evalEdge_relay m₁ r₁ e hne, c.evalEdge_relay m₂ r₂ e hne]
    congr 1; funext e' he'
    by_cases ht' : G.tail e' ∈ A
    · exact hcut e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht', he'.symm ▸ htail⟩)
    · exact ih (G.topoOrd (G.tail e')) (by rw [← hord, ← he']; exact G.acyclic e') e' rfl ht'

set_option maxHeartbeats 800000 in
/-- Weak-secrecy cut-set converse for single-sink wiretap networks: `C_s^w(G, {t}, Z) ≤ U`. -/
theorem singleSink_weakSecrecyCap_le (G : WiretapDAG) (t : Fin G.numV)
    (ht : t ∈ G.sinks) :
    weakSecrecyCap G ≤
      (G.edgeRemovalBound t (fun h => G.source_not_sink (h ▸ ht)) : ℝ) := by
  have hst : G.source ≠ t := fun h => G.source_not_sink (h ▸ ht)
  obtain ⟨Z, hZ, hU_eq⟩ := Finset.exists_mem_eq_inf' G.wiretaps_nonempty
    (fun Z => G.minCutWithout Z G.source t hst)
  obtain ⟨A, hsA, htA, hA_eq⟩ := G.exists_minCutWithout Z hst
  set C : Finset (Fin G.numE) := G.cutEdges A \ Z
  have hC_card : C.card = G.edgeRemovalBound t hst := by
    unfold WiretapDAG.edgeRemovalBound; rw [hA_eq, ← hU_eq]
  rw [← hC_card]
  refine csSup_le ⟨0, zero_weaklyAchievable G⟩ fun R hR => ?_
  obtain ⟨hR0, n, hn, c, herr, hleak⟩ := hR
  -- For each j with n j > 0, prove (1 - P_e) R ≤ |C| + (1 + P_e)/n + I(M; Y_Z)/n
  have hstep : ∀ j, 0 < n j →
      (1 - (c j).sinkErrorProb t ht) * R ≤
        (C.card : ℝ) + (1 + (c j).sinkErrorProb t ht) / (n j : ℝ) +
        (c j).wiretapLeakage Z / (n j : ℝ) := by
    intro j hnj
    have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj
    letI : Nonempty (Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) := ⟨⟨0, (c j).K_pos⟩⟩
    -- Joint distribution of (M, (Y_Z, Y_C))
    let YZ (m : Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) (r : Fin (c j).numRand) :
        { e // e ∈ Z } → (Fin (n j) → Bool) := fun e => (c j).evalEdge m r e.1
    let YC (m : Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) (r : Fin (c j).numRand) :
        { e // e ∈ C } → (Fin (n j) → Bool) := fun e => (c j).evalEdge m r e.1
    let YCZ (m : Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) (r : Fin (c j).numRand) :
        ({ e // e ∈ Z } → (Fin (n j) → Bool)) × ({ e // e ∈ C } → (Fin (n j) → Bool)) :=
      (YZ m r, YC m r)
    let P_MCZ : ProbDist (Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) ×
        (({ e // e ∈ Z } → (Fin (n j) → Bool)) × ({ e // e ∈ C } → (Fin (n j) → Bool)))) :=
      (c j).inputDist.map fun p => (p.1, YCZ p.1 p.2)
    -- Every sink in-edge e ∈ inEdges t is determined by YCZ (since head e = t ∉ A, either tail e ∈ A so e ∈ C ∪ Z, or tail e ∉ A)
    have hdet_sink : ∀ p₁ p₂ : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand,
        YCZ p₁.1 p₁.2 = YCZ p₂.1 p₂.2 →
        (fun e : { e // e ∈ G.inEdges t } => (c j).evalEdge p₁.1 p₁.2 e.1) =
        (fun e : { e // e ∈ G.inEdges t } => (c j).evalEdge p₂.1 p₂.2 e.1) := by
      intro p₁ p₂ hEq
      have hZ_eq : ∀ e ∈ Z, (c j).evalEdge p₁.1 p₁.2 e = (c j).evalEdge p₂.1 p₂.2 e := fun e he =>
        congr_fun (congr_arg Prod.fst hEq) ⟨e, he⟩
      have hC_eq : ∀ e ∈ C, (c j).evalEdge p₁.1 p₁.2 e = (c j).evalEdge p₂.1 p₂.2 e := fun e he =>
        congr_fun (congr_arg Prod.snd hEq) ⟨e, he⟩
      have hcut_eq : ∀ e ∈ G.cutEdges A, (c j).evalEdge p₁.1 p₁.2 e = (c j).evalEdge p₂.1 p₂.2 e := by
        intro e he
        by_cases heZ : e ∈ Z
        · exact hZ_eq e heZ
        · exact hC_eq e (Finset.mem_sdiff.mpr ⟨he, heZ⟩)
      funext ⟨e, he⟩
      have hhead : G.head e = t := (Finset.mem_filter.mp he).2
      by_cases htail : G.tail e ∈ A
      · exact hcut_eq e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail, hhead.symm ▸ htA⟩)
      · exact (c j).evalEdge_det_by_cut hsA p₁.1 p₂.1 p₁.2 p₂.2 hcut_eq e htail
    -- Construct deterministic map f : YCZ → Y_{in(t)} and apply Fano to P_MCZ!
    let fSink : (({ e // e ∈ Z } → (Fin (n j) → Bool)) × ({ e // e ∈ C } → (Fin (n j) → Bool))) →
        ({ e // e ∈ G.inEdges t } → (Fin (n j) → Bool)) := fun ycz =>
      if h : ∃ p : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand, YCZ p.1 p.2 = ycz then
        fun e => (c j).evalEdge h.choose.1 h.choose.2 e.1
      else fun _ _ => false
    have hfSink : ∀ p : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand,
        fSink (YCZ p.1 p.2) = fun e => (c j).evalEdge p.1 p.2 e.1 := by
      intro p
      have hex : ∃ q : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand, YCZ q.1 q.2 = YCZ p.1 p.2 := ⟨p, rfl⟩
      simp only [fSink, hex, ↓reduceDIte]
      exact hdet_sink hex.choose p hex.choose_spec
    let decCZ : (({ e // e ∈ Z } → (Fin (n j) → Bool)) × ({ e // e ∈ C } → (Fin (n j) → Bool))) →
        Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) := fun ycz =>
      (c j).dec t ht (fun e he => fSink ycz ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    have hfano := InfoTheory.Bridge.fano_inequality_card P_MCZ decCZ
    -- Show error prob of decCZ on P_MCZ equals (c j).sinkErrorProb t ht
    have hPe_eq : estErrorProb P_MCZ decCZ = (c j).sinkErrorProb t ht := by
      unfold estErrorProb WiretapCode.sinkErrorProb
      simp only [P_MCZ, ProbDist.map]
      trans (∑ ab, ∑ p : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand,
          if (p.1, YCZ p.1 p.2) = ab ∧ decCZ ab.2 ≠ ab.1 then (c j).inputDist.pmf p else 0)
      · refine Finset.sum_congr rfl fun ab _ => ?_
        by_cases h : decCZ ab.2 ≠ ab.1
        · rw [if_pos h]
          refine Finset.sum_congr rfl fun p _ => by by_cases hp : (p.1, YCZ p.1 p.2) = ab <;> simp [hp, h]
        · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun p _ => by simp [h]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (p.1, YCZ p.1 p.2)]
      · dsimp only [decCZ, WiretapCode.decodeAt]
        simp only [true_and, hfSink]
        rfl
      · intro ab _ hab; rw [if_neg (fun h => hab h.1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hPe_eq] at hfano
    have hPe0 := (c j).sinkErrorProb_nonneg t ht
    have hPe1 : (c j).sinkErrorProb t ht ≤ 1 := by
      calc (c j).sinkErrorProb t ht ≤ ∑ p, (c j).inputDist.pmf p :=
            Finset.sum_le_sum fun p _ => by split_ifs; exact le_rfl; exact (c j).inputDist.nonneg p
        _ = 1 := (c j).inputDist.sum_one
    have hbin : binaryEntropy ((c j).sinkErrorProb t ht) ≤ 1 := binaryEntropy_le_one hPe0 hPe1
    -- Chain rule: H(M) - H(M | Y_Z, Y_C) = I(M; Y_Z, Y_C) ≤ I(M; Y_Z) + H(Y_C)
    -- Simply: H(M) = H(M) - H(M | Y_Z, Y_C) + H(M | Y_Z, Y_C)
    -- and H(M) - H(M | Y_Z, Y_C) = H(M) + H(Y_Z, Y_C) - H(M, Y_Z, Y_C)
    -- ≤ H(M) + H(Y_Z) + H(Y_C) - H(M, Y_Z) = I(M; Y_Z) + H(Y_C)!
    have hP_fst : P_MCZ.fst = ((c j).tapJointDist Z).fst := by
      ext m
      simp only [P_MCZ, WiretapCode.tapJointDist, ProbDist.fst, ProbDist.map]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨p1, p2⟩; dsimp only
      by_cases hm : p1 = m
      · subst hm
        rw [Finset.sum_eq_single (YCZ p1 p2), Finset.sum_eq_single (YZ p1 p2)]
        · rw [if_pos rfl, if_pos rfl]
        · intro y _ hy; rw [if_neg (fun h => hy (congr_arg Prod.snd h).symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy; rw [if_neg (fun h => hy (congr_arg Prod.snd h).symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro y _; rw [if_neg (fun h => hm (congr_arg Prod.fst h))]
        · intro y _; rw [if_neg (fun h => hm (congr_arg Prod.fst h))]
    have hH_M : shannonEntropy P_MCZ.fst = log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) := by
      have h1 := sinkJointDist_fst_entropy (c j) t
      have h2 : ((c j).tapJointDist Z).fst = ((c j).sinkJointDist t).fst := by
        ext m
        simp only [WiretapCode.tapJointDist, WiretapCode.sinkJointDist, ProbDist.fst, ProbDist.map]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => ?_
        dsimp only
        by_cases hm : p1 = m
        · subst hm
          rw [Finset.sum_eq_single (fun e => (c j).evalEdge p1 p2 e.1),
              Finset.sum_eq_single (fun e => (c j).evalEdge p1 p2 e.1)]
          · simp
          · intro y _ hy; rw [if_neg (fun h => hy (congr_arg Prod.snd h).symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy; rw [if_neg (fun h => hy (congr_arg Prod.snd h).symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
          · intro y _; rw [if_neg (fun h => hm (congr_arg Prod.fst h))]
          · intro y _; rw [if_neg (fun h => hm (congr_arg Prod.fst h))]
      rw [hP_fst, h2, h1]
    have hH_MZ_le : shannonEntropy ((c j).tapJointDist Z) ≤ shannonEntropy P_MCZ := by
      -- tapJointDist Z is a deterministic projection of P_MCZ: (m, (yz, yc)) ↦ (m, yz)
      have hproj : (c j).tapJointDist Z = P_MCZ.map (fun x => (x.1, x.2.1)) := by
        ext ⟨m, yz⟩
        simp only [WiretapCode.tapJointDist, P_MCZ, ProbDist.map]
        symm
        trans (∑ x, ∑ p : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand,
            if (x.1, x.2.1) = (m, yz) ∧ (p.1, YCZ p.1 p.2) = x then (c j).inputDist.pmf p else 0)
        · refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : (x.1, x.2.1) = (m, yz)
          · rw [if_pos hx]
            refine Finset.sum_congr rfl fun p _ => by by_cases hp : (p.1, YCZ p.1 p.2) = x <;> simp [hp, hx]
          · rw [if_neg hx]; symm; exact Finset.sum_eq_zero fun p _ => by simp [hx]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.1, YCZ p.1 p.2)]
        · by_cases h : (p.1, YZ p.1 p.2) = (m, yz) <;> simp [YCZ, YZ, h]
        · intro x _ hx; rw [if_neg (fun h => hx h.2.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      let projMZ : (Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × (({ e // e ∈ Z } → (Fin (n j) → Bool)) × ({ e // e ∈ C } → (Fin (n j) → Bool)))) →
          (Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × ({ e // e ∈ Z } → (Fin (n j) → Bool))) :=
        fun x => (x.1, x.2.1)
      have hle_mz := shannonEntropy_map_le projMZ P_MCZ
      rwa [← hproj] at hle_mz
    have hH_YZ_eq : P_MCZ.snd.fst = ((c j).tapJointDist Z).snd := by
      -- Both equal (c j).inputDist.map (fun p => YZ p.1 p.2)
      have hmap_comp : ∀ {δ ε ζ : Type} [Fintype δ] [Fintype ε] [Fintype ζ]
          (D : ProbDist δ) (f₁ : δ → ε) (f₂ : ε → ζ), (D.map f₁).map f₂ = D.map (f₂ ∘ f₁) := by
        intro δ ε ζ _ _ _ D f₁ f₂
        classical
        ext z; simp only [ProbDist.map]
        trans (∑ y : ε, ∑ x : δ, if f₂ y = z ∧ f₁ x = y then D.pmf x else 0)
        · refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : f₂ y = z
          · rw [if_pos hy]
            refine Finset.sum_congr rfl fun x _ => by by_cases hx : f₁ x = y <;> simp [hx, hy]
          · rw [if_neg hy]; symm; exact Finset.sum_eq_zero fun x _ => by simp [hy]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (f₁ x)]
        · by_cases h : f₂ (f₁ x) = z <;> simp [h]
        · intro y _ hy; rw [if_neg (fun h => hy h.2.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hf1 : ∀ {α β : Type} [Fintype α] [Fintype β] (D : ProbDist (α × β)), D.fst = D.map Prod.fst := by
        intro α β _ _ D
        classical
        ext a
        simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by rw [if_neg ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hf2 : ∀ {α β : Type} [Fintype α] [Fintype β] (D : ProbDist (α × β)), D.snd = D.map Prod.snd := by
        intro α β _ _ D
        classical
        ext b
        simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
        symm
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; rw [if_neg hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hf1 P_MCZ.snd, hf2 P_MCZ, hf2 ((c j).tapJointDist Z)]
      simp only [P_MCZ, WiretapCode.tapJointDist, hmap_comp]
      rfl
    have hH_YC_le : shannonEntropy P_MCZ.snd.snd ≤ (n j : ℝ) * (C.card : ℝ) := by
      have hle := shannonEntropy_le_log2_card P_MCZ.snd.snd
      have hcard : Fintype.card ({ e : Fin G.numE // e ∈ C } → (Fin (n j) → Bool)) =
          2 ^ (n j * C.card) := by
        simp [Fintype.card_coe, pow_mul, mul_comm]
      rw [hcard] at hle
      have hlog : log2 ((2 ^ (n j * C.card) : ℕ) : ℝ) = (n j : ℝ) * (C.card : ℝ) := by
        unfold log2; push_cast; rw [Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        push_cast; field_simp
      linarith
    have hsub := shannonEntropy_subadd P_MCZ.snd
    have hleak_def : (c j).wiretapLeakage Z =
        shannonEntropy ((c j).tapJointDist Z).fst + shannonEntropy ((c j).tapJointDist Z).snd -
        shannonEntropy ((c j).tapJointDist Z) := rfl
    -- Combine: H(M) ≤ I(M; Y_Z) + H(Y_C) + H(M | Y_Z, Y_C)
    have hcomb : shannonEntropy P_MCZ.fst ≤
        (c j).wiretapLeakage Z + (n j : ℝ) * (C.card : ℝ) + condEntropy P_MCZ := by
      unfold condEntropy
      rw [hP_fst] at *
      rw [hH_YZ_eq] at hsub
      linarith
    have hlogK : log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
      unfold log2; push_cast; rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    rw [hH_M, hlogK] at hcomb
    have hcardK : (Fintype.card (Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) : ℝ) =
        ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) := by simp
    rw [hcardK, hlogK] at hfano
    have hceil_ge : (n j : ℝ) * R ≤ (Nat.ceil ((n j : ℝ) * R) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil ((n j : ℝ) * R) : ℝ) ≤ (n j : ℝ) * R + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hnjR.le hR0)).le
    have htot : (n j : ℝ) * R ≤ (c j).wiretapLeakage Z + (n j : ℝ) * (C.card : ℝ) + 1 +
        (c j).sinkErrorProb t ht * ((n j : ℝ) * R + 1) := by nlinarith
    have hdiv := (div_le_div_iff_of_pos_right hnjR).mpr htot
    have h1 : ((n j : ℝ) * R) / (n j : ℝ) = R := by field_simp
    have h2 : ((c j).wiretapLeakage Z + (n j : ℝ) * (C.card : ℝ) + 1 +
        (c j).sinkErrorProb t ht * ((n j : ℝ) * R + 1)) / (n j : ℝ) =
        (C.card : ℝ) + (1 + (c j).sinkErrorProb t ht) / (n j : ℝ) +
        (c j).wiretapLeakage Z / (n j : ℝ) + (c j).sinkErrorProb t ht * R := by
      field_simp; ring
    rw [h1, h2] at hdiv
    linarith
  have hlim_lhs : Tendsto (fun j => (1 - (c j).sinkErrorProb t ht) * R) atTop (nhds R) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr t ht)).mul_const R
  have hlim_inv : Tendsto (fun j => (1 : ℝ) / (n j : ℝ)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)).congr fun j => (one_div _).symm
  have hlim_rhs : Tendsto (fun j => (C.card : ℝ) + (1 + (c j).sinkErrorProb t ht) / (n j : ℝ) +
      (c j).wiretapLeakage Z / (n j : ℝ)) atTop (nhds (C.card : ℝ)) := by
    have h1 : Tendsto (fun j => (1 + (c j).sinkErrorProb t ht) / (n j : ℝ)) atTop (nhds 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add (herr t ht)).mul hlim_inv
      simpa [div_eq_mul_inv] using this
    simpa using ((tendsto_const_nhds (x := (C.card : ℝ))).add h1).add (hleak Z hZ)
  have hev : ∀ᶠ j in atTop, (1 - (c j).sinkErrorProb t ht) * R ≤
      (C.card : ℝ) + (1 + (c j).sinkErrorProb t ht) / (n j : ℝ) +
      (c j).wiretapLeakage Z / (n j : ℝ) := by
    filter_upwards [hn.eventually (Filter.eventually_gt_atTop 0)] with j hj
    exact hstep j hj
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
