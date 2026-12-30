import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.ReversalSymmetry
import Mathlib.Data.Set.Finite.List

/-! On a strongly connected finite directed graph, shortest-path closure
preserves every link weight of an existing quasimetric and dominates its
off-link distances. The minimum is attained by a simple directed path. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (DirectedQuasimetric MultiCommodityFlow)

universe u

variable {V : Type u} [DecidableEq V]

/-- Finite walks that respect the actual orientation of the links. -/
inductive DirectedRoute (L : Finset (V × V)) : V → V → Type u
  | nil (s : V) : DirectedRoute L s s
  | cons (s t : V) {u : V} (h : (s,t) ∈ L) (p : DirectedRoute L t u) :
      DirectedRoute L s u

namespace DirectedRoute

variable {L : Finset (V × V)} {s t u : V}

/-- All the vertices visited by a walk, including its endpoints. -/
def vertices : {s t : V} → DirectedRoute L s t → List V
  | _, _, .nil s => [s]
  | _, _, .cons s _ _ p => s :: vertices p

/-- The ordered list of links used by the walk. -/
def edges : {s t : V} → DirectedRoute L s t → List (V × V)
  | _, _, .nil _ => []
  | _, _, .cons s t _ p => (s,t) :: edges p

/-- Number of steps, including any repeated traversals. -/
def length (p : DirectedRoute L s t) : ℕ := p.edges.length

/-- Sum of the link weights along a walk. -/
noncomputable def cost (w : V × V → ℝ) (p : DirectedRoute L s t) : ℝ :=
  (p.edges.map w).sum

/-- Concatenation respects the orientation and endpoints of the walks. -/
def append : {s t u : V} → DirectedRoute L s t → DirectedRoute L t u → DirectedRoute L s u
  | _, _, _, .nil _, q => q
  | _, _, _, .cons s t h p, q => .cons s t h (append p q)

@[simp] theorem length_vertices (p : DirectedRoute L s t) :
    p.vertices.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons s t h p ih => simp only [vertices, List.length_cons, length, edges] at ih ⊢; omega

@[simp] theorem cost_nil (w : V × V → ℝ) (s : V) : (.nil s : DirectedRoute L s s).cost w = 0 :=
  rfl

@[simp] theorem cost_cons (w : V × V → ℝ) (s t : V) (h : (s,t) ∈ L) (p : DirectedRoute L t u) :
    (DirectedRoute.cons s t h p).cost w = w (s,t) + p.cost w :=
  rfl

@[simp] theorem cost_append (w : V × V → ℝ) (p : DirectedRoute L s t) (q : DirectedRoute L t u) :
    (p.append q).cost w = p.cost w + q.cost w := by
  induction p with
  | nil => simp [append]
  | cons s t h p ih => simp only [append, cost_cons, ih, add_assoc]

theorem cost_nonneg (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l) (p : DirectedRoute L s t) :
    0 ≤ p.cost w := by
  induction p with
  | nil => simp
  | cons s t h p ih => exact add_nonneg (hw _ h) ih

/-- A visit to a vertex determines a suffix starting there, no longer and
no more expensive than the original walk for nonnegative link weights. -/
private theorem suffix_of_mem (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l)
    (p : DirectedRoute L s t) {x : V} (hx : x ∈ p.vertices) :
    ∃ q : DirectedRoute L x t, q.length ≤ p.length ∧ q.cost w ≤ p.cost w := by
  induction p with
  | nil s =>
    have hxs : x = s := by simpa only [vertices, List.mem_singleton] using hx
    subst x
    exact ⟨.nil s, le_rfl, le_rfl⟩
  | cons s t h p ih =>
    rcases List.mem_cons.mp hx with hxs | htail
    · subst x
      exact ⟨.cons s t h p, le_rfl, le_rfl⟩
    · obtain ⟨q, hlen, hcost⟩ := ih htail
      exact ⟨q, hlen.trans (Nat.le_succ _), hcost.trans (le_add_of_nonneg_left (hw _ h))⟩

private theorem nodup_of_length_minimal (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l)
    (p : DirectedRoute L s t)
    (hmin : ∀ q : DirectedRoute L s t, q.cost w ≤ p.cost w → p.length ≤ q.length) :
    p.vertices.Nodup := by
  induction p with
  | nil s => simp [vertices]
  | cons s t h p ih =>
    change (s :: p.vertices).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro hs
      obtain ⟨q, hqLen, hqCost⟩ := suffix_of_mem w hw p hs
      have hh := hmin q (hqCost.trans (le_add_of_nonneg_left (hw _ h)))
      change p.length + 1 ≤ q.length at hh
      omega
    · apply ih
      intro q hq
      have hh := hmin (.cons s t h q) (by simpa only [cost_cons] using add_le_add_right hq (w (s, t)))
      change p.length + 1 ≤ q.length + 1 at hh
      omega

/-- Erasing loops gives a simple directed path of no greater cost. -/
theorem exists_simple_cost_le (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l) (p : DirectedRoute L s t) :
    ∃ q : DirectedRoute L s t, q.vertices.Nodup ∧ q.cost w ≤ p.cost w := by
  classical
  have hex : ∃ n : ℕ, ∃ q : DirectedRoute L s t, q.length = n ∧ q.cost w ≤ p.cost w :=
    ⟨p.length, p, rfl, le_rfl⟩
  obtain ⟨q, hlen, hcost⟩ := Nat.find_spec hex
  refine ⟨q, nodup_of_length_minimal w hw q ?_, hcost⟩
  intro r hr
  rw [hlen]
  exact Nat.find_min' hex ⟨r, rfl, hr.trans hcost⟩

end DirectedRoute

/-- The cost infimum of directed walks. The theorems below identify it with
a minimum over simple directed paths on the manuscript's scope. -/
noncomputable def shortestPathCost (L : Finset (V × V)) (w : V × V → ℝ) (s t : V) : ℝ :=
  sInf (Set.range (fun p : DirectedRoute L s t => p.cost w))

private noncomputable def simplePathCosts (L : Finset (V × V)) (w : V × V → ℝ) (s t : V) : Set ℝ :=
  {a | ∃ p : DirectedRoute L s t, p.vertices.Nodup ∧ p.cost w = a}

variable [Fintype V]

private theorem simplePathCosts_finite (L : Finset (V × V)) (w : V × V → ℝ) (s t : V) :
    (simplePathCosts L w s t).Finite := by
  have hf := (List.finite_length_le (V × V) (Fintype.card V)).image
    (fun es => (es.map w).sum)
  apply hf.subset
  rintro a ⟨p, hp, rfl⟩
  refine ⟨p.edges, ?_, rfl⟩
  have hh := hp.length_le_card
  rw [DirectedRoute.length_vertices] at hh
  change p.edges.length ≤ Fintype.card V
  exact (Nat.le_succ _).trans hh

/-- Every reachable pair has a shortest simple directed path. -/
theorem shortestPathCost_attained (L : Finset (V × V)) (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l)
    (s t : V) (hst : Nonempty (DirectedRoute L s t)) :
    ∃ p : DirectedRoute L s t, p.vertices.Nodup ∧ p.cost w = shortestPathCost L w s t := by
  obtain ⟨r⟩ := hst
  obtain ⟨r', hr', _⟩ := r.exists_simple_cost_le w hw
  have hnonempty : (simplePathCosts L w s t).Nonempty := ⟨r'.cost w, r', hr', rfl⟩
  obtain ⟨a, ha⟩ := (simplePathCosts_finite L w s t).isCompact.exists_isLeast hnonempty
  obtain ⟨p, hsimple, hp⟩ := ha.1
  have hall : IsLeast (Set.range (fun q : DirectedRoute L s t => q.cost w)) a := by
    refine ⟨⟨p, hp⟩, ?_⟩
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', hq', hle⟩ := q.exists_simple_cost_le w hw
    exact (ha.2 ⟨q', hq', rfl⟩).trans hle
  exact ⟨p, hsimple, hp.trans hall.csInf_eq.symm⟩

theorem shortestPathCost_le_route {L : Finset (V × V)} {w : V × V → ℝ}
    (hw : ∀ l ∈ L, 0 ≤ w l) {s t : V} (p : DirectedRoute L s t) :
    shortestPathCost L w s t ≤ p.cost w := by
  let R := Set.range (fun q : DirectedRoute L s t => q.cost w)
  have hb : BddBelow R := by
    refine ⟨0, ?_⟩
    intro x hx
    obtain ⟨q, hq⟩ := hx
    change q.cost w = x at hq
    change 0 ≤ x
    rw [← hq]
    exact q.cost_nonneg w hw
  exact csInf_le hb (Set.mem_range_self p)

/-- The walk infimum is exactly the minimum over simple directed paths. -/
theorem shortestPathCost_isLeast_simple (L : Finset (V × V)) (w : V × V → ℝ)
    (hw : ∀ l ∈ L, 0 ≤ w l) (s t : V) (hst : Nonempty (DirectedRoute L s t)) :
    IsLeast {a | ∃ p : DirectedRoute L s t, p.vertices.Nodup ∧ p.cost w = a}
      (shortestPathCost L w s t) := by
  refine ⟨shortestPathCost_attained L w hw s t hst, ?_⟩
  rintro a ⟨p, _, rfl⟩
  exact shortestPathCost_le_route hw p

/-- Shortest-path distances of a nonnegative link weighting on a strongly
connected directed graph form a directed quasimetric. -/
noncomputable def graphShortestQuasimetric (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t))
    (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l) : DirectedQuasimetric V where
  dist := shortestPathCost L w
  dist_self s := by
    apply le_antisymm
    · exact shortestPathCost_le_route hw (.nil s)
    · obtain ⟨p, _, hp⟩ := shortestPathCost_attained L w hw s s (hconn s s)
      exact hp ▸ p.cost_nonneg w hw
  dist_nonneg s t := by
    obtain ⟨p, _, hp⟩ := shortestPathCost_attained L w hw s t (hconn s t)
    exact hp ▸ p.cost_nonneg w hw
  dist_triangle s t u := by
    obtain ⟨p, _, hp⟩ := shortestPathCost_attained L w hw s t (hconn s t)
    obtain ⟨q, _, hq⟩ := shortestPathCost_attained L w hw t u (hconn t u)
    have h := shortestPathCost_le_route hw (p.append q)
    rwa [DirectedRoute.cost_append, hp, hq] at h

/-- An actual directed link itself is a one-step competitor. -/
theorem graphShortestQuasimetric_edge_le (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t))
    (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l) {l : V × V} (hl : l ∈ L) :
    (graphShortestQuasimetric L hconn w hw).dist l.1 l.2 ≤ w l := by
  rcases l with ⟨s,t⟩
  have hh := shortestPathCost_le_route hw (DirectedRoute.cons s t hl (.nil t))
  simpa only [graphShortestQuasimetric, DirectedRoute.cost_cons, DirectedRoute.cost_nil, add_zero]
    using hh

private theorem dist_le_route_cost {L : Finset (V × V)} (d : DirectedQuasimetric V)
    {s t : V} (p : DirectedRoute L s t) :
    d.dist s t ≤ p.cost (fun l => d.dist l.1 l.2) := by
  induction p with
  | nil s => simp only [d.dist_self, DirectedRoute.cost_nil, le_refl]
  | cons s t h p ih =>
    rw [DirectedRoute.cost_cons]
    exact (d.dist_triangle s t _).trans (add_le_add_right ih _)

/-- Close a directed quasimetric using only its weights on actual links. -/
noncomputable def shortestPathClosure (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (d : DirectedQuasimetric V) :
    DirectedQuasimetric V :=
  graphShortestQuasimetric L hconn (fun l => d.dist l.1 l.2) (fun l _ => d.dist_nonneg l.1 l.2)

/-- The graph closure can raise distances between nonadjacent vertices. -/
theorem shortestPathClosure_dist_ge (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (d : DirectedQuasimetric V)
    (s t : V) :
    d.dist s t ≤ (shortestPathClosure L hconn d).dist s t := by
  change d.dist s t ≤ shortestPathCost L (fun l => d.dist l.1 l.2) s t
  obtain ⟨p, _, hp⟩ := shortestPathCost_attained L (fun l => d.dist l.1 l.2)
    (fun l _ => d.dist_nonneg l.1 l.2) s t (hconn s t)
  rw [← hp]
  exact dist_le_route_cost d p

/-- The closure preserves the weight of every directed link exactly. -/
theorem shortestPathClosure_edge (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (d : DirectedQuasimetric V)
    {l : V × V} (hl : l ∈ L) :
    (shortestPathClosure L hconn d).dist l.1 l.2 = d.dist l.1 l.2 :=
  le_antisymm (graphShortestQuasimetric_edge_le L hconn _ (fun l _ => d.dist_nonneg l.1 l.2) hl)
    (shortestPathClosure_dist_ge L hconn d l.1 l.2)

theorem shortestPathClosure_work_ge (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (d : DirectedQuasimetric V)
    (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t) :
    quasimetricWork demand d ≤ quasimetricWork demand (shortestPathClosure L hconn d) :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (shortestPathClosure_dist_ge L hconn d s t) (hdemand s t)

theorem shortestPathClosure_support (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (d : DirectedQuasimetric V)
    (R : Set (V × V → ℝ)) :
    quasimetricSupport L R (shortestPathClosure L hconn d) = quasimetricSupport L R d := by
  have he : quasimetricService L (shortestPathClosure L hconn d) = quasimetricService L d := by
    funext c
    exact Finset.sum_congr rfl fun l hl =>
      congrArg (fun x => x * c l) (shortestPathClosure_edge L hconn d hl)
  simp only [quasimetricSupport, he]

/-- Every strict quasimetric violation has a graph shortest-path witness
using its original link weights. -/
theorem shortestPathClosure_preserves_violation (L : Finset (V × V))
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (d : DirectedQuasimetric V)
    (R : Set (V × V → ℝ)) (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t)
    (h : quasimetricSupport L R d < quasimetricWork demand d) :
    quasimetricSupport L R (shortestPathClosure L hconn d) <
      quasimetricWork demand (shortestPathClosure L hconn d) := by
  rw [shortestPathClosure_support]
  exact h.trans_le (shortestPathClosure_work_ge L hconn d demand hdemand)

/-- The quasimetric support tests restricted to graph shortest-path
distances of nonnegative edge weights. -/
def PassesShortestPathMetricTests (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) : Prop :=
  ∀ (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l),
    quasimetricWork demand (graphShortestQuasimetric L hconn w hw) ≤
      quasimetricSupport L R (graphShortestQuasimetric L hconn w hw)

/-- On the manuscript's strongly connected scope, shortest-path
quasimetrics suffice for the entire directed family of support tests. -/
theorem directedMetricTests_iff_shortestPathMetricTests (L : Finset (V × V))
    (R : Set (V × V → ℝ)) (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t)
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) :
    PassesDirectedMetricTests L R demand ↔ PassesShortestPathMetricTests L R demand hconn := by
  constructor
  · intro h w hw
    exact h (graphShortestQuasimetric L hconn w hw)
  · intro h d
    have hh : quasimetricWork demand (shortestPathClosure L hconn d) ≤
        quasimetricSupport L R (shortestPathClosure L hconn d) :=
      h (fun l => d.dist l.1 l.2) (fun l _ => d.dist_nonneg l.1 l.2)
    rw [shortestPathClosure_support] at hh
    exact (shortestPathClosure_work_ge L hconn d demand hdemand).trans hh

theorem feasible_iff_shortestPathMetricTests_of_directed_duality (L : Finset (V × V))
    (R : Set (V × V → ℝ)) (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t)
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t))
    (hdual : (∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand)) ↔
      PassesDirectedMetricTests L R demand) :
    (∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand)) ↔
      PassesShortestPathMetricTests L R demand hconn :=
  hdual.trans (directedMetricTests_iff_shortestPathMetricTests L R demand hdemand hconn)

open Lean Elab Command in
run_cmd do
  for n in [``DirectedRoute.exists_simple_cost_le, ``shortestPathCost_attained, ``shortestPathCost_isLeast_simple,
      ``graphShortestQuasimetric, ``shortestPathClosure_edge,
      ``shortestPathClosure_preserves_violation, ``directedMetricTests_iff_shortestPathMetricTests,
      ``feasible_iff_shortestPathMetricTests_of_directed_duality] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
