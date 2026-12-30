import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeparation
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.DirectedDuality
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.ShortestPathReduction

open scoped BigOperators
open InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity (DirectedQuasimetric MultiCommodityFlow)

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of traversals of each network link by a route. -/
noncomputable def routeIncidence {L : Finset (V × V)} {s t : V}
    (p : DirectedRoute L s t) (l : L) : ℝ := p.edges.count l.val

private theorem routeEdgeSource_mem {L : Finset (V × V)} {s t : V} (p : DirectedRoute L s t)
    {l : V × V} (h : l ∈ p.edges) : l.1 ∈ p.vertices := by
  induction p with
  | nil s => simp [DirectedRoute.edges] at h
  | cons s t he p ih =>
    rcases List.mem_cons.mp h with hr | hr
    · simp [hr, DirectedRoute.vertices]
    · exact List.mem_cons_of_mem _ (ih hr)

private theorem routeEdges_nodup {L : Finset (V × V)} {s t : V} (p : DirectedRoute L s t)
    (h : p.vertices.Nodup) : p.edges.Nodup := by
  induction p with
  | nil s => simp [DirectedRoute.edges]
  | cons s t he p ih =>
    obtain ⟨hs, hp⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hs (routeEdgeSource_mem p hm), ih hp⟩

/-- For a simple path, the traversal count agrees with link membership. -/
theorem routeIncidence_eq_indicator {L : Finset (V × V)} {s t : V} (p : DirectedRoute L s t)
    (hp : p.vertices.Nodup) (l : L) :
    routeIncidence p l = if l.val ∈ p.edges then 1 else 0 := by
  unfold routeIncidence
  split_ifs with h
  · have hle := (List.nodup_iff_count_le_one.mp (routeEdges_nodup p hp)) l.val
    have hpos := List.count_pos_iff.mpr h
    exact_mod_cast (by omega : p.edges.count l.val = 1)
  · rw [List.count_eq_zero_of_not_mem h, Nat.cast_zero]

private theorem routeIncidence_dot {L : Finset (V × V)} {s t : V}
    (p : DirectedRoute L s t) (w : L → ℝ) :
    compassDot w (routeIncidence p) =
      p.cost (fun l => if h : l ∈ L then w ⟨l, h⟩ else 0) := by
  induction p with
  | nil s => simp [compassDot, routeIncidence, DirectedRoute.edges]
  | cons s t h p ih =>
    have hcount (l : L) : routeIncidence (.cons s t h p) l =
        (if l = ⟨(s, t), h⟩ then 1 else 0) + routeIncidence p l := by
      by_cases he : l = ⟨(s, t), h⟩
      · subst l
        simp [routeIncidence, DirectedRoute.edges, List.count_cons, Nat.cast_add, add_comm]
      · have hne : l.val ≠ (s, t) := fun hp => he (Subtype.ext hp)
        simp [routeIncidence, DirectedRoute.edges, List.count_cons, he, hne, Ne.symm hne]
    simp only [compassDot, hcount, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [DirectedRoute.cost_cons, dif_pos h]
    exact congrArg (fun x : ℝ => w ⟨(s, t), h⟩ + x) ih

/-- Link-load vectors of simple paths for one unit of traffic between `s` and `t`. -/
noncomputable def simplePathIncidences (L : Finset (V × V)) (s t : V) : Set (L → ℝ) :=
  {x | ∃ p : DirectedRoute L s t, p.vertices.Nodup ∧ routeIncidence p = x}

theorem mem_simplePathIncidenceHull_iff (L : Finset (V × V)) (s t : V) (x : L → ℝ) :
    x ∈ convexHull ℝ (simplePathIncidences L s t) ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (p : ι → DirectedRoute L s t),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, (p i).vertices.Nodup) ∧
          (∑ i, w i • routeIncidence (p i)) = x := by
  classical
  constructor
  · intro hx
    obtain ⟨ι, hι, w, z, hw, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hz' (i : ι) : ∃ p : DirectedRoute L s t, p.vertices.Nodup ∧ routeIncidence p = z i := hz i
    choose p hp he using hz'
    exact ⟨ι, hι, w, p, hw, hw1, hp, by simpa only [he] using hsum⟩
  · rintro ⟨ι, hι, w, p, hw, hw1, hp, hsum⟩
    exact mem_convexHull_of_exists_fintype w (fun i => routeIncidence (p i)) hw hw1
      (fun i => ⟨p i, hp i, rfl⟩) hsum

/-- Diagonal demand contributes zero work in every directed quasimetric test. -/
theorem quasimetricWork_eq_offDiagonal (demand : V → V → ℝ) (d : DirectedQuasimetric V) :
    quasimetricWork demand d =
      ∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, demand s t * d.dist s t := by
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp [d.dist_self]

private theorem simplePathIncidences_finite (L : Finset (V × V)) (s t : V) :
    (simplePathIncidences L s t).Finite := by
  have hf := (List.finite_length_le (V × V) (Fintype.card V)).image
    (fun es => fun l : L => ((es.count l.val : ℕ) : ℝ))
  apply hf.subset
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨p.edges, ?_, rfl⟩
  have hbound := hp.length_le_card
  rw [DirectedRoute.length_vertices] at hbound
  exact (Nat.le_succ _).trans hbound

private noncomputable def routeMixture (L : Finset (V × V)) (demand : V → V → ℝ) :
    (V × V → L → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun c := ∑ k : V × V, demand k.1 k.2 • c k
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext l
    simp only [RingHom.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The load region of one independently randomized simple path per commodity. -/
noncomputable def simplePathLoadRegion (L : Finset (V × V)) (demand : V → V → ℝ) :
    Set (L → ℝ) :=
  routeMixture L demand '' Set.pi Set.univ
    (fun k : V × V => convexHull ℝ (simplePathIncidences L k.1 k.2))

private theorem routeMixture_continuous (L : Finset (V × V)) (demand : V → V → ℝ) :
    Continuous (routeMixture L demand) := by
  apply continuous_pi
  intro l
  change Continuous (fun c : V × V → L → ℝ => (∑ k, demand k.1 k.2 • c k) l)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((continuous_apply l).comp (continuous_apply k))

private theorem simplePathLoadRegion_compact (L : Finset (V × V)) (demand : V → V → ℝ) :
    IsCompact (simplePathLoadRegion L demand) := by
  unfold simplePathLoadRegion
  exact (isCompact_univ_pi fun k : V × V =>
    (simplePathIncidences_finite L k.1 k.2).isCompact_convexHull ℝ).image
    (routeMixture_continuous L demand)

private theorem simplePathLoadRegion_convex (L : Finset (V × V)) (demand : V → V → ℝ) :
    Convex ℝ (simplePathLoadRegion L demand) := by
  have h : Convex ℝ (Set.pi Set.univ
      (fun k : V × V => convexHull ℝ (simplePathIncidences L k.1 k.2))) :=
    convex_pi (fun {k} _ => convex_convexHull ℝ (simplePathIncidences L k.1 k.2))
  exact h.linear_image (routeMixture L demand)

private def restrictService (L : Finset (V × V)) : (V × V → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun c l := c l.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictService_continuous (L : Finset (V × V)) :
    Continuous (restrictService L) := continuous_pi fun l => continuous_apply l.val

/-- Simple path mixtures fit a service vector in `R`, as in the capacity definition. -/
def SimplePathFeasible (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) : Prop :=
  ∃ k ∈ simplePathLoadRegion L demand, ∃ c ∈ R, ∀ l : L, k l ≤ c l.val

private noncomputable def pathCostLinear {D : Type*} [Fintype D] (w : D → ℝ) : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun := compassDot w
  map_add' x y := by simp [compassDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [compassDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem routeMixture_dot (L : Finset (V × V)) (demand : V → V → ℝ)
    (w : L → ℝ) (p : V × V → L → ℝ) :
    compassDot w (routeMixture L demand p) = ∑ k : V × V, demand k.1 k.2 * compassDot w (p k) := by
  change pathCostLinear w (∑ k, demand k.1 k.2 • p k) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private theorem pathLoad_minimum (L : Finset (V × V))
    (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t)
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t)) (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) :
    let wf : V × V → ℝ := fun l => if h : l ∈ L then w ⟨l, h⟩ else 0
    let hwf : ∀ l ∈ L, 0 ≤ wf l := fun l h => by simpa [wf, h] using hw ⟨l, h⟩
    IsLeast (compassDot w '' simplePathLoadRegion L demand)
      (quasimetricWork demand (graphShortestQuasimetric L hconn wf hwf)) := by
  dsimp only
  let wf : V × V → ℝ := fun l => if h : l ∈ L then w ⟨l, h⟩ else 0
  have hwf : ∀ l ∈ L, 0 ≤ wf l := fun l h => by simpa [wf, h] using hw ⟨l, h⟩
  have hchosen (k : V × V) := shortestPathCost_attained L wf hwf k.1 k.2 (hconn k.1 k.2)
  choose p hp hcost using hchosen
  let a : V × V → L → ℝ := fun k => routeIncidence (p k)
  have ha : a ∈ Set.pi Set.univ
      (fun k : V × V => convexHull ℝ (simplePathIncidences L k.1 k.2)) :=
    fun k _ => subset_convexHull ℝ _ ⟨p k, hp k, rfl⟩
  have hmin (k : V × V) (x : L → ℝ) (hx : x ∈ convexHull ℝ (simplePathIncidences L k.1 k.2)) :
      shortestPathCost L wf k.1 k.2 ≤ compassDot w x := by
    have hsub : simplePathIncidences L k.1 k.2 ⊆
        {x | shortestPathCost L wf k.1 k.2 ≤ pathCostLinear w x} := by
      rintro _ ⟨q, _, rfl⟩
      change shortestPathCost L wf k.1 k.2 ≤ compassDot w (routeIncidence q)
      rw [routeIncidence_dot]
      exact shortestPathCost_le_route hwf q
    exact convexHull_min hsub (convex_halfSpace_ge (pathCostLinear w).isLinear _) hx
  change IsLeast _ (∑ s : V, ∑ t : V, demand s t * shortestPathCost L wf s t)
  rw [← Fintype.sum_prod_type']
  refine ⟨⟨routeMixture L demand a, ⟨a, ha, rfl⟩, ?_⟩, ?_⟩
  · rw [routeMixture_dot]
    refine Finset.sum_congr rfl fun k _ => ?_
    change demand k.1 k.2 * compassDot w (routeIncidence (p k)) = _
    rw [routeIncidence_dot]
    change demand k.1 k.2 * (p k).cost wf = _
    rw [hcost k]
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    change _ ≤ compassDot w (routeMixture L demand q)
    rw [routeMixture_dot]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hmin k (q k) (hq k (Set.mem_univ k))) (hdemand k.1 k.2)

private theorem compassDot_restrictService (L : Finset (V × V)) (d : DirectedQuasimetric V)
    (c : V × V → ℝ) :
    compassDot (fun l : L => d.dist l.val.1 l.val.2) (restrictService L c) =
      quasimetricService L d c := by
  unfold compassDot quasimetricService
  exact (Finset.sum_subtype L (fun _ => Iff.rfl) (fun l => d.dist l.1 l.2 * c l)).symm

/-- Simple-path capacity is equivalent to the directed quasimetric support tests. -/
theorem simplePathFeasible_iff_directedMetricTests (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t)
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t))
    (hRc : Convex ℝ R) (hR : IsCompact R) (hne : R.Nonempty)
    (hnonneg : ∀ c ∈ R, ∀ l ∈ L, 0 ≤ c l) :
    SimplePathFeasible L R demand ↔ PassesDirectedMetricTests L R demand := by
  constructor
  · rintro ⟨k, hk, c, hc, hkc⟩ d
    let w : L → ℝ := fun l => d.dist l.val.1 l.val.2
    have hw (l : L) : 0 ≤ w l := d.dist_nonneg _ _
    have hmin := (pathLoad_minimum L demand hdemand hconn w hw).2 ⟨k, hk, rfl⟩
    let wf : V × V → ℝ := fun l => if h : l ∈ L then w ⟨l, h⟩ else 0
    have hwf : ∀ l ∈ L, 0 ≤ wf l := fun l h => by simpa [wf, h] using hw ⟨l, h⟩
    have hdpath {s t : V} (p : DirectedRoute L s t) : d.dist s t ≤ p.cost wf := by
      induction p with
      | nil s => simp [d.dist_self]
      | cons s t h p ih =>
        rw [DirectedRoute.cost_cons]
        simpa [wf, w, h] using (d.dist_triangle s t _).trans (add_le_add_right ih (d.dist s t))
    have hdwork : quasimetricWork demand d ≤
        quasimetricWork demand (graphShortestQuasimetric L hconn wf hwf) := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t _
      obtain ⟨p, _, hp⟩ := shortestPathCost_attained L wf hwf s t (hconn s t)
      change demand s t * d.dist s t ≤ demand s t * shortestPathCost L wf s t
      rw [← hp]
      exact mul_le_mul_of_nonneg_left (hdpath p) (hdemand s t)
    have hkc' : compassDot w k ≤ compassDot w (restrictService L c) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hkc l) (hw l)
    have hcont : Continuous (quasimetricService L d) :=
      continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
    exact hdwork.trans (hmin.trans (hkc'.trans ((compassDot_restrictService L d c).le.trans
      (le_csSup (hR.image hcont).bddAbove ⟨c, hc, rfl⟩))))
  · intro htests
    by_contra hn
    have hsepPrem : ¬ ∃ k ∈ simplePathLoadRegion L demand,
        ∃ r ∈ restrictService L '' R, k ≤ r := by
      rintro ⟨k, hk, _, ⟨c, hc, rfl⟩, hkc⟩
      exact hn ⟨k, hk, c, hc, hkc⟩
    obtain ⟨w, hw, hstrict⟩ := compass_strict_separator
      (simplePathLoadRegion_convex L demand) (hRc.linear_image (restrictService L))
      (simplePathLoadRegion_compact L demand) (hR.image (restrictService_continuous L)) hsepPrem
    let wf : V × V → ℝ := fun l => if h : l ∈ L then w ⟨l, h⟩ else 0
    have hwf : ∀ l ∈ L, 0 ≤ wf l := fun l h => by simpa [wf, h] using hw ⟨l, h⟩
    let d := graphShortestQuasimetric L hconn wf hwf
    have hcont : Continuous (quasimetricService L d) :=
      continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
    obtain ⟨r, hr, hrmax⟩ := hR.exists_isMaxOn hne hcont.continuousOn
    obtain ⟨k, hk, he⟩ := (pathLoad_minimum L demand hdemand hconn w hw).1
    have hrhs : quasimetricSupport L R d = quasimetricService L d r := by
      exact (show IsGreatest (quasimetricService L d '' R) _ from
        ⟨⟨r, hr, rfl⟩, fun _ ⟨c, hc, h⟩ => h ▸ hrmax hc⟩).csSup_eq
    have hlink (l : L) : d.dist l.val.1 l.val.2 ≤ w l := by
      have h := shortestPathCost_le_route hwf
        (.cons l.val.1 l.val.2 l.property (.nil l.val.2))
      simpa [d, graphShortestQuasimetric, wf, l.property] using h
    have hc : quasimetricService L d r ≤ compassDot w (restrictService L r) := by
      rw [← compassDot_restrictService L d]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hlink l) (hnonneg r hr _ l.property)
    have ht := htests d
    rw [hrhs, ← he] at ht
    exact not_lt_of_ge (ht.trans hc) (hstrict k hk _ ⟨r, hr, rfl⟩)

/-- On a strongly connected graph, simple-path and node-arc capacity agree. -/
theorem simplePathFeasible_iff_multicommodityFlow (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) (hdemand : ∀ s t, 0 ≤ demand s t)
    (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t))
    (hRc : Convex ℝ R) (hR : IsCompact R) (hne : R.Nonempty)
    (hnonneg : ∀ c ∈ R, ∀ l ∈ L, 0 ≤ c l) :
    SimplePathFeasible L R demand ↔ ∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand) :=
  (simplePathFeasible_iff_directedMetricTests L R demand hdemand hconn hRc hR hne hnonneg).trans
    (finite_directed_quasimetric_duality L R demand hR hRc hne hnonneg hdemand).symm

variable {Ω : Type*} [Fintype Ω]

/-- Proposition 1, with simple path routing and actual finite state schedule mixtures. -/
theorem finiteState_simplePath_duality (L : Finset (V × V)) (demand : V → V → ℝ)
    (hdemand : ∀ s t, 0 ≤ demand s t) (hconn : ∀ s t : V, Nonempty (DirectedRoute L s t))
    (weight : Ω → ℝ) (hw : ∀ σ, 0 ≤ weight σ) (slots : Ω → Set (V × V → ℝ))
    (hfinite : ∀ σ, (slots σ).Finite) (hne : ∀ σ, (slots σ).Nonempty)
    (hslot : ∀ σ c, c ∈ slots σ → ∀ l ∈ L, 0 ≤ c l) :
    (SimplePathFeasible L (finiteStateServiceRegion weight slots) demand ↔
      ∀ d : DirectedQuasimetric V, quasimetricWork demand d ≤
        ∑ σ, weight σ * sSup (quasimetricService L d '' slots σ)) ∧
    (SimplePathFeasible L (finiteStateServiceRegion weight slots) demand ↔
      ∀ (w : V × V → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l),
        let d := graphShortestQuasimetric L hconn w hw
        quasimetricWork demand d ≤ ∑ σ, weight σ * sSup (quasimetricService L d '' slots σ)) := by
  classical
  let R := finiteStateServiceRegion weight slots
  choose c hc using fun σ => hne σ
  have hRne : R.Nonempty := ⟨_, ⟨c, fun σ _ => subset_convexHull ℝ _ (hc σ), rfl⟩⟩
  have hRnonneg : ∀ c ∈ R, ∀ l ∈ L, 0 ≤ c l := by
    rintro _ ⟨z, hz, rfl⟩ l hl
    change 0 ≤ (∑ σ, weight σ • z σ) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_nonneg
    intro σ _
    have hsub : slots σ ⊆ {x : V × V → ℝ | 0 ≤ x l} := fun x hx => hslot σ x hx l hl
    have hconv : Convex ℝ {x : V × V → ℝ | 0 ≤ x l} :=
      convex_halfSpace_ge (LinearMap.proj (R := ℝ) l).isLinear 0
    exact mul_nonneg (hw σ) (convexHull_min hsub hconv (hz σ (Set.mem_univ σ)))
  have hdual := simplePathFeasible_iff_directedMetricTests L R demand hdemand hconn
    (finiteStateServiceRegion_convex weight slots) (finiteStateServiceRegion_compact weight slots hfinite)
    hRne hRnonneg
  have hshort := hdual.trans (directedMetricTests_iff_shortestPathMetricTests L R demand hdemand hconn)
  constructor
  · simpa only [R, PassesDirectedMetricTests, finiteStateServiceRegion_support L _ weight hw slots hfinite hne] using hdual
  · simpa only [R, PassesShortestPathMetricTests, finiteStateServiceRegion_support L _ weight hw slots hfinite hne] using hshort

open Lean Elab Command in
run_cmd do
  for n in [``routeIncidence_eq_indicator, ``mem_simplePathIncidenceHull_iff, ``quasimetricWork_eq_offDiagonal,
      ``simplePathFeasible_iff_directedMetricTests, ``simplePathFeasible_iff_multicommodityFlow,
      ``finiteState_simplePath_duality] do
    let axioms ← Lean.collectAxioms n
    let bad := axioms.filter fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do
      throwError "{n} depends on disallowed axioms {bad.toList}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
