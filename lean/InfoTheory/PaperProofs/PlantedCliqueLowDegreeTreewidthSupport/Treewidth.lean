import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Laws
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Sort

/-! Tree decompositions, the treewidth of an edge set, and its relabeling to `Fin v`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

/-- `G` has a tree decomposition of width at most `w`: a finite tree `T` with bags such that
(i) every vertex lies in a bag, (ii) both ends of every edge lie in a common bag, (iii) the bags
containing any fixed vertex induce a connected subtree, and every bag has at most `w + 1` vertices. -/
def HasTreewidthAtMost {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (bag : ι → Finset V),
    T.IsTree ∧ (∀ x, ∃ i, x ∈ bag i) ∧ (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, (T.induce {i | x ∈ bag i}).Connected) ∧ ∀ i, (bag i).card ≤ w + 1

/-- Treewidth does not increase under passing to an induced (pulled-back) subgraph. -/
theorem HasTreewidthAtMost.comap {V W : Type} {G : SimpleGraph V} {w : ℕ}
    (h : HasTreewidthAtMost G w) (f : W ↪ V) : HasTreewidthAtMost (G.comap f) w := by
  classical
  obtain ⟨ι, hι, T, bag, hT, hcov, hedge, hconn, hcard⟩ := h
  refine ⟨ι, hι, T, fun i => (bag i).preimage f f.injective.injOn, hT, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov (f x)
    exact ⟨i, by simpa using hi⟩
  · intro x y hxy
    obtain ⟨i, hx, hy⟩ := hedge (f x) (f y) hxy
    exact ⟨i, by simpa using hx, by simpa using hy⟩
  · intro x
    have hs : {i | x ∈ (bag i).preimage f f.injective.injOn} = {i | f x ∈ bag i} := by
      ext i; simp
    rw [hs]
    exact hconn (f x)
  · intro i
    exact (card_le_card_of_injOn f (fun x hx => by simpa using hx) f.injective.injOn).trans (hcard i)

variable {n : ℕ}

/-- The graph on `Fin n` whose edges are the members of `E`. -/
def fullGraph (E : Finset (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ E, e.1 = s(x, y)

/-- The graph formed by `E` on its non-isolated vertices. -/
def edgeGraph (E : Finset (Edge n)) : SimpleGraph (incidentVertices E) :=
  (fullGraph E).comap (Function.Embedding.subtype _)

/-- `tw(E) ≤ w`, the treewidth of the graph `(V(E), E)`. -/
def twAtMost (E : Finset (Edge n)) (w : ℕ) : Prop := HasTreewidthAtMost (edgeGraph E) w

/-- The number `N(v, w)` of labelled graphs on `[v]` of treewidth at most `w`. -/
noncomputable def labelledTwCount (v w : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin v) // HasTreewidthAtMost G w}

theorem fullGraph_adj {E : Finset (Edge n)} {x y : Fin n} :
    (fullGraph E).Adj x y ↔ ∃ e ∈ E, e.1 = s(x, y) := by
  constructor
  · rintro ⟨-, h | ⟨e, he, hxy⟩⟩
    · exact h
    · exact ⟨e, he, hxy.trans Sym2.eq_swap⟩
  · rintro ⟨e, he, hxy⟩
    refine ⟨fun hx => e.2 ?_, Or.inl ⟨e, he, hxy⟩⟩
    rw [hxy, hx]
    exact Sym2.mk_isDiag_iff.2 rfl

theorem mem_incidentVertices {E : Finset (Edge n)} {x : Fin n} :
    x ∈ incidentVertices E ↔ ∃ e ∈ E, x ∈ e.1 := by
  simp [incidentVertices, Sym2.mem_toFinset]

/-- The relabelled graph on `Fin v` of an edge set whose support is the `v`-set `U`. -/
noncomputable def relabelGraph (U : Finset (Fin n)) {v : ℕ} (hU : U.card = v)
    (E : Finset (Edge n)) : SimpleGraph (Fin v) :=
  (fullGraph E).comap (U.orderEmbOfFin hU).toEmbedding

theorem relabelGraph_tw {U : Finset (Fin n)} {v : ℕ} (hU : U.card = v) {E : Finset (Edge n)}
    (hE : incidentVertices E = U) {w : ℕ} (htw : twAtMost E w) :
    HasTreewidthAtMost (relabelGraph U hU E) w := by
  let g : Fin v ↪ incidentVertices E :=
    ⟨fun i => ⟨U.orderEmbOfFin hU i, hE ▸ U.orderEmbOfFin_mem hU i⟩, fun i j h => by
      simpa using congrArg Subtype.val h⟩
  have := htw.comap g
  exact this

theorem relabelGraph_injOn {U : Finset (Fin n)} {v : ℕ} (hU : U.card = v) {E F : Finset (Edge n)}
    (hE : incidentVertices E = U) (hF : incidentVertices F = U)
    (h : relabelGraph U hU E = relabelGraph U hU F) : E = F := by
  have key : ∀ {A B : Finset (Edge n)}, incidentVertices A = U →
      relabelGraph U hU A = relabelGraph U hU B → A ⊆ B := by
    intro A B hA hAB e he
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | h x y =>
      have hx : x ∈ U := hA ▸ mem_incidentVertices.2 ⟨_, he, Sym2.mem_mk_left x y⟩
      have hy : y ∈ U := hA ▸ mem_incidentVertices.2 ⟨_, he, Sym2.mem_mk_right x y⟩
      have hrange := U.range_orderEmbOfFin hU
      obtain ⟨i, hi⟩ : x ∈ Set.range (U.orderEmbOfFin hU) := by rw [hrange]; exact hx
      obtain ⟨j, hj⟩ : y ∈ Set.range (U.orderEmbOfFin hU) := by rw [hrange]; exact hy
      have hadj : (relabelGraph U hU A).Adj i j := by
        show (fullGraph A).Adj (U.orderEmbOfFin hU i) (U.orderEmbOfFin hU j)
        rw [hi, hj, fullGraph_adj]
        exact ⟨_, he, rfl⟩
      rw [hAB] at hadj
      have hadj' : (fullGraph B).Adj x y := by
        have := hadj
        simp only [relabelGraph, SimpleGraph.comap_adj] at this
        simpa [hi, hj] using this
      obtain ⟨e', he', hxy⟩ := fullGraph_adj.1 hadj'
      have : e' = ⟨s(x, y), hz⟩ := Subtype.ext hxy
      exact this ▸ he'
  exact Subset.antisymm (key hE h) (key hF h.symm)

open Classical in
/-- Edge sets supported exactly on a `v`-set with treewidth at most `w` number at most `N(v,w)`. -/
theorem card_support_tw_le (U : Finset (Fin n)) {v : ℕ} (hU : U.card = v) (w : ℕ) :
    ((univ : Finset (Finset (Edge n))).filter
      (fun E => incidentVertices E = U ∧ twAtMost E w)).card ≤ labelledTwCount v w := by
  classical
  let S := (univ : Finset (Finset (Edge n))).filter (fun E => incidentVertices E = U ∧ twAtMost E w)
  let φ : S → {G : SimpleGraph (Fin v) // HasTreewidthAtMost G w} := fun E =>
    ⟨relabelGraph U hU E.1, relabelGraph_tw hU (mem_filter.1 E.2).2.1 (mem_filter.1 E.2).2.2⟩
  have hφ : Function.Injective φ := by
    intro E F h
    apply Subtype.ext
    exact relabelGraph_injOn hU (mem_filter.1 E.2).2.1 (mem_filter.1 F.2).2.1
      (congrArg Subtype.val h)
  have := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_eq_fintype_card (α := S), Fintype.card_coe] at this
  exact this

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
