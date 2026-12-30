import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.DirectedDuality

open scoped BigOperators
open InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity (MultiCommodityFlow)

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric traffic and reversal-invariant schedules make all symmetric
pseudometric tests sufficient for feasibility. -/
theorem reversalInvariant_feasible_iff_symmetricMetricTests (L : Finset (V × V))
    (R : Set (V × V → ℝ)) (demand : V → V → ℝ)
    (hL : ∀ l : V × V, l ∈ L ↔ l.swap ∈ L)
    (hsym : ∀ s t, demand s t = demand t s)
    (hrev : ∀ c ∈ R, reverseService c ∈ R)
    (hRc : Convex ℝ R) (hR : IsCompact R) (hne : R.Nonempty)
    (hnonneg : ∀ c ∈ R, ∀ l ∈ L, 0 ≤ c l) (hdemand : ∀ s t, 0 ≤ demand s t) :
    (∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand)) ↔
      PassesSymmetricMetricTests L R demand :=
  (finite_directed_quasimetric_duality L R demand hR hRc hne hnonneg hdemand).trans
    (directedMetricTests_iff_symmetricMetricTests L R demand (fun l hl => (hL l).mp hl) hsym hrev hR hne)

/-- A full-duplex wireline network with equal rates on the two orientations
of each link has no symmetric-test gap for symmetric traffic. -/
theorem symmetricWireline_feasible_iff_symmetricMetricTests (L : Finset (V × V))
    (rate : V × V → ℝ) (demand : V → V → ℝ)
    (hL : ∀ l : V × V, l ∈ L ↔ l.swap ∈ L)
    (hrate : ∀ l, rate l = rate l.swap) (hnonneg : ∀ l ∈ L, 0 ≤ rate l)
    (hsym : ∀ s t, demand s t = demand t s) (hdemand : ∀ s t, 0 ≤ demand s t) :
    Nonempty (MultiCommodityFlow L rate demand) ↔
      PassesSymmetricMetricTests L {rate} demand := by
  have hrev : ∀ c ∈ ({rate} : Set (V × V → ℝ)), reverseService c ∈ ({rate} : Set (V × V → ℝ)) := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc ⊢
    subst c
    funext l
    exact (hrate l).symm
  simpa using reversalInvariant_feasible_iff_symmetricMetricTests L {rate} demand hL hsym hrev
    (convex_singleton rate) (isCompact_singleton (x := rate)) (Set.singleton_nonempty rate)
    (by
      intro c hc
      have he := Set.mem_singleton_iff.mp hc
      subst c
      exact hnonneg) hdemand

/-- Directed links in the bidirectional network of an undirected graph. -/
noncomputable def bidirectionalGraphLinks (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun l => G.Adj l.1 l.2

private theorem bidirectionalGraphLinks_swap (G : SimpleGraph V) (l : V × V) :
    l ∈ bidirectionalGraphLinks G ↔ l.swap ∈ bidirectionalGraphLinks G := by
  classical
  simpa [bidirectionalGraphLinks] using
    (show G.Adj l.1 l.2 ↔ G.Adj l.2 l.1 from ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)

/-- Symmetric pseudometric tests decide symmetric traffic under C₁. -/
theorem collisionMatching_feasible_iff_symmetricMetricTests (G : SimpleGraph V)
    (demand : V → V → ℝ) (hsym : ∀ s t, demand s t = demand t s)
    (hdemand : ∀ s t, 0 ≤ demand s t) :
    (∃ c ∈ convexHull ℝ (collisionMatchingServices G),
      Nonempty (MultiCommodityFlow (bidirectionalGraphLinks G) c demand)) ↔
      PassesSymmetricMetricTests (bidirectionalGraphLinks G)
        (convexHull ℝ (collisionMatchingServices G)) demand := by
  apply reversalInvariant_feasible_iff_symmetricMetricTests _ _ _ (bidirectionalGraphLinks_swap G)
    hsym (fun c hc => collisionMatchingRegion_reverse G hc) (convex_convexHull ℝ _)
    (collisionMatchingRegion_compact G) (collisionMatchingRegion_nonempty G) _ hdemand
  intro c hc l _
  have hsub : collisionMatchingServices G ⊆ {z | 0 ≤ z l} := by
    rintro _ ⟨⟨S, _⟩, rfl⟩
    classical
    change 0 ≤ S.linkService l
    unfold OrientedMatching.linkService
    split_ifs <;> norm_num
  exact convexHull_min hsub (convex_halfSpace_ge (LinearMap.proj (R := ℝ) l).isLinear 0) hc

open Lean Elab Command in
run_cmd do
  for n in [``reversalInvariant_feasible_iff_symmetricMetricTests,
      ``symmetricWireline_feasible_iff_symmetricMetricTests,
      ``collisionMatching_feasible_iff_symmetricMetricTests] do
    let axioms ← Lean.collectAxioms n
    let bad := axioms.filter fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do
      throwError "{n} depends on disallowed axioms {bad.toList}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
