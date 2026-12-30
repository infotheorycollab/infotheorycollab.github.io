import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.ReversalSymmetry
import Mathlib.Analysis.LocallyConvex.Separation

/-! Finite directed quasimetric duality by separating attainable divergence
vectors. The edge cost of the certificate is the largest potential drop
among the commodities, clipped below at zero. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (DirectedQuasimetric MultiCommodityFlow quasimetric_necessity)

private abbrev ArcAllocation (V : Type*) := (V × V → ℝ) × (V × V → V × V → ℝ)
private abbrev DivergenceVector (V : Type*) := (V × V) × V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

private def arcConstraints (L : Finset (V × V)) : Set (ArcAllocation V) :=
  {p | 0 ≤ p.2 ∧ (∀ k l, l ∉ L → p.2 k l = 0) ∧ ∀ l ∈ L, (∑ k, p.2 k l) ≤ p.1 l}

private def arcAllocations (L : Finset (V × V)) (R : Set (V × V → ℝ)) :
    Set (ArcAllocation V) :=
  {p | p.1 ∈ R ∧ p ∈ arcConstraints L}

private theorem continuous_arc (k l : V × V) :
    Continuous (fun p : ArcAllocation V => p.2 k l) :=
  (continuous_apply l).comp ((continuous_apply k).comp continuous_snd)

private theorem arcConstraints_closed (L : Finset (V × V)) :
    IsClosed (arcConstraints L) := by
  let N : Set (ArcAllocation V) := {p | 0 ≤ p.2}
  let Z : Set (ArcAllocation V) :=
    ⋂ k : V × V, ⋂ l : {l // l ∉ L}, {p | p.2 k l.val = 0}
  let C : Set (ArcAllocation V) :=
    ⋂ l : {l // l ∈ L}, {p | (∑ k, p.2 k l.val) ≤ p.1 l.val}
  have hN : IsClosed N := isClosed_le continuous_const continuous_snd
  have hZ : IsClosed Z := isClosed_iInter fun k => isClosed_iInter fun l =>
    isClosed_eq (continuous_arc k l.val) continuous_const
  have hC : IsClosed C := isClosed_iInter fun l => isClosed_le
    (continuous_finsetSum _ fun k _ => continuous_arc k l.val)
    ((continuous_apply l.val).comp continuous_fst)
  have he : arcConstraints L = N ∩ (Z ∩ C) := by
    ext p
    simp only [arcConstraints, N, Z, C, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Subtype.forall]
  rw [he]
  exact hN.inter (hZ.inter hC)

private theorem arcAllocations_compact (L : Finset (V × V)) {R : Set (V × V → ℝ)}
    (hR : IsCompact R) : IsCompact (arcAllocations L R) := by
  let U (l : V × V) : ℝ := max 0 (sSup ((fun c : V × V → ℝ => c l) '' R))
  let B : Set (V × V → V × V → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun l => Set.Icc 0 (U l)))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have he : arcAllocations L R = (R ×ˢ B) ∩ arcConstraints L := by
    ext p
    constructor
    · intro hp
      change p.1 ∈ R ∧ p ∈ arcConstraints L at hp
      refine ⟨⟨hp.1, fun k _ l _ => ⟨hp.2.1 k l, ?_⟩⟩, hp.2⟩
      by_cases hl : l ∈ L
      · have hbdd : BddAbove ((fun c : V × V → ℝ => c l) '' R) :=
          (hR.image (continuous_apply l)).bddAbove
        have hc : p.1 l ≤ U l := (le_csSup hbdd ⟨p.1, hp.1, rfl⟩).trans (le_max_right _ _)
        exact (Finset.single_le_sum (f := fun j => p.2 j l)
          (fun j _ => hp.2.1 j l) (Finset.mem_univ k)).trans ((hp.2.2.2 l hl).trans hc)
      · rw [hp.2.2.1 k l hl]
        exact le_max_left _ _
    · exact fun hp => ⟨hp.1.1, hp.2⟩
  rw [he]
  exact (hR.prod hB).inter_right (arcConstraints_closed L)

private theorem arcAllocations_convex (L : Finset (V × V)) {R : Set (V × V → ℝ)}
    (hR : Convex ℝ R) : Convex ℝ (arcAllocations L R) := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  change p.1 ∈ R ∧ p ∈ arcConstraints L at hp
  change q.1 ∈ R ∧ q ∈ arcConstraints L at hq
  refine ⟨(convex_iff_add_mem.mp hR) hp.1 hq.1 ha hb hab, ?_, ?_, ?_⟩
  · intro k l
    exact add_nonneg (mul_nonneg ha (hp.2.1 k l)) (mul_nonneg hb (hq.2.1 k l))
  · intro k l hl
    change a * p.2 k l + b * q.2 k l = 0
    simp only [hp.2.2.1 k l hl, hq.2.2.1 k l hl, mul_zero, add_zero]
  · intro l hl
    change (∑ k, (a * p.2 k l + b * q.2 k l)) ≤ a * p.1 l + b * q.1 l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp.2.2.2 l hl) ha)
      (mul_le_mul_of_nonneg_left (hq.2.2.2 l hl) hb)

private noncomputable def arcDivergence (p : ArcAllocation V) (z : (V × V) × V) : ℝ :=
  (∑ u, p.2 z.1 (z.2, u)) - ∑ u, p.2 z.1 (u, z.2)

private noncomputable def arcDivergenceLinear : ArcAllocation V →ₗ[ℝ] DivergenceVector V where
  toFun := arcDivergence
  map_add' p q := by
    funext z
    change ((∑ u, (p.2 z.1 (z.2,u) + q.2 z.1 (z.2,u))) -
      ∑ u, (p.2 z.1 (u,z.2) + q.2 z.1 (u,z.2))) = arcDivergence p z + arcDivergence q z
    simp only [Finset.sum_add_distrib, arcDivergence]
    ring
  map_smul' a p := by
    funext z
    change ((∑ u, a * p.2 z.1 (z.2,u)) - ∑ u, a * p.2 z.1 (u,z.2)) = a * arcDivergence p z
    simp only [← Finset.mul_sum, arcDivergence, mul_sub]

private theorem arcDivergence_continuous : Continuous (arcDivergence (V := V)) := by
  apply continuous_pi
  intro z
  exact (continuous_finsetSum _ fun u _ => continuous_arc z.1 (z.2,u)).sub
    (continuous_finsetSum _ fun u _ => continuous_arc z.1 (u,z.2))

private noncomputable def wantedDivergence (demand : V → V → ℝ) (z : (V × V) × V) : ℝ :=
  (if z.2 = z.1.1 then demand z.1.1 z.1.2 else 0) -
    (if z.2 = z.1.2 then demand z.1.1 z.1.2 else 0)

private theorem flow_of_divergence {L : Finset (V × V)} {R : Set (V × V → ℝ)}
    {demand : V → V → ℝ} (p : ArcAllocation V) (hp : p ∈ arcAllocations L R)
    (hpD : arcDivergence p = wantedDivergence demand) :
    ∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand) := by
  refine ⟨p.1, hp.1, ⟨{
    flow := fun s t l => p.2 (s,t) l
    flow_nonneg := fun s t l => hp.2.1 (s,t) l
    flow_support := fun s t l hl => hp.2.2.1 (s,t) l hl
    conservation := fun s t v => congrFun hpD ((s,t),v)
    cap_bound := ?_ }⟩⟩
  intro l hl
  rw [← Fintype.sum_prod_type']
  exact hp.2.2.2 l hl

private noncomputable def vertexPotential (f : DivergenceVector V →L[ℝ] ℝ)
    (k : V × V) (v : V) : ℝ :=
  f (Pi.single (k,v) 1)

private theorem linear_divergence_expansion (f : DivergenceVector V →L[ℝ] ℝ)
    (x : DivergenceVector V) :
    f x = ∑ k : V × V, ∑ v : V, vertexPotential f k v * x (k,v) := by
  classical
  have hx : (∑ z : (V × V) × V, x z • Pi.single z (1 : ℝ)) = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type, vertexPotential, mul_comm]

private theorem linear_wantedDivergence (f : DivergenceVector V →L[ℝ] ℝ)
    (demand : V → V → ℝ) :
    f (wantedDivergence demand) =
      ∑ k : V × V, demand k.1 k.2 * (vertexPotential f k k.1 - vertexPotential f k k.2) := by
  rw [linear_divergence_expansion]
  apply Finset.sum_congr rfl
  intro k _
  simp only [wantedDivergence, mul_sub, mul_ite, mul_zero]
  rw [Finset.sum_sub_distrib]
  simp [mul_sub, mul_comm]

private theorem linear_arcDivergence (f : DivergenceVector V →L[ℝ] ℝ) (p : ArcAllocation V) :
    f (arcDivergence p) = ∑ l : V × V, ∑ k : V × V,
      (vertexPotential f k l.1 - vertexPotential f k l.2) * p.2 k l := by
  rw [linear_divergence_expansion, Finset.sum_comm (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset (V × V)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  simp only [arcDivergence, mul_sub, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

private noncomputable def potentialDrop (p : (V × V) → V → ℝ) (s t : V) : Option (V × V) → ℝ
  | none => 0
  | some k => p k s - p k t

private noncomputable def potentialDistance (p : (V × V) → V → ℝ) (s t : V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (potentialDrop p s t)

private theorem potentialDrop_le_distance (p : (V × V) → V → ℝ) (s t : V) (k : Option (V × V)) :
    potentialDrop p s t k ≤ potentialDistance p s t :=
  Finset.le_sup' _ (Finset.mem_univ k)

private theorem potentialDistance_attained (p : (V × V) → V → ℝ) (s t : V) :
    ∃ k : Option (V × V), potentialDistance p s t = potentialDrop p s t k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (potentialDrop p s t)
  exact ⟨k, hk⟩

private noncomputable def potentialQuasimetric (p : (V × V) → V → ℝ) :
    DirectedQuasimetric V where
  dist := potentialDistance p
  dist_self s := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun k _ => by cases k <;> simp [potentialDrop])
    · exact potentialDrop_le_distance p s s none
  dist_nonneg s t := potentialDrop_le_distance p s t none
  dist_triangle s t u := by
    obtain ⟨k, hk⟩ := potentialDistance_attained p s u
    rw [hk]
    cases k with
    | none =>
      exact add_nonneg (potentialDrop_le_distance p s t none) (potentialDrop_le_distance p t u none)
    | some k =>
      have h₁ := potentialDrop_le_distance p s t (some k)
      have h₂ := potentialDrop_le_distance p t u (some k)
      simp only [potentialDrop] at h₁ h₂ ⊢
      linarith

private theorem potential_wanted_le_work (f : DivergenceVector V →L[ℝ] ℝ)
    (demand : V → V → ℝ) (hn : ∀ s t, 0 ≤ demand s t) :
    f (wantedDivergence demand) ≤ quasimetricWork demand (potentialQuasimetric (vertexPotential f)) := by
  rw [linear_wantedDivergence, quasimetricWork, ← Fintype.sum_prod_type']
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (potentialDrop_le_distance (vertexPotential f) k.1 k.2 (some k))
      (hn k.1 k.2)

private theorem maximizing_arcAllocation (L : Finset (V × V)) {R : Set (V × V → ℝ)}
    (hRnonneg : ∀ c ∈ R, ∀ l ∈ L, 0 ≤ c l)
    (f : DivergenceVector V →L[ℝ] ℝ) (c : V × V → ℝ) (hc : c ∈ R) :
    ∃ p ∈ arcAllocations L R, f (arcDivergence p) =
      quasimetricService L (potentialQuasimetric (vertexPotential f)) c := by
  classical
  let d := potentialQuasimetric (vertexPotential f)
  let kmax (l : V × V) : Option (V × V) :=
    (potentialDistance_attained (vertexPotential f) l.1 l.2).choose
  have hkmax (l : V × V) : d.dist l.1 l.2 =
      potentialDrop (vertexPotential f) l.1 l.2 (kmax l) :=
    (potentialDistance_attained (vertexPotential f) l.1 l.2).choose_spec
  let x (k l : V × V) : ℝ :=
    if l ∈ L then (if kmax l = some k then c l else 0) else 0
  refine ⟨(c,x), ⟨hc, ?_, ?_, ?_⟩, ?_⟩
  · intro k l
    by_cases hl : l ∈ L
    · by_cases hk : kmax l = some k <;> simp [x, hl, hk, hRnonneg c hc l hl]
    · simp [x, hl]
  · intro k l hl
    simp [x, hl]
  · intro l hl
    change (∑ k, x k l) ≤ c l
    cases hk : kmax l with
    | none => simp [x, hl, hk, hRnonneg c hc l hl]
    | some k => simp [x, hl, hk]
  · rw [linear_arcDivergence]
    have hscore (l : V × V) :
        (∑ k, (vertexPotential f k l.1 - vertexPotential f k l.2) * x k l) =
          if l ∈ L then d.dist l.1 l.2 * c l else 0 := by
      by_cases hl : l ∈ L
      · rw [if_pos hl, hkmax l]
        cases hk : kmax l with
        | none => simp [x, hl, hk, potentialDrop]
        | some k => simp [x, hl, hk, potentialDrop, mul_ite]
      · simp [x, hl]
    change (∑ l, ∑ k, (vertexPotential f k l.1 - vertexPotential f k l.2) * x k l) = _
    simp_rw [hscore]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, quasimetricService] <;> rfl

/-- Finite directed quasimetric duality for compact convex service regions,
in node-arc multicommodity-flow form. No strong connectivity is required. -/
theorem finite_directed_quasimetric_duality (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) (hR : IsCompact R) (hRc : Convex ℝ R) (hne : R.Nonempty)
    (hRnonneg : ∀ c ∈ R, ∀ l ∈ L, 0 ≤ c l) (hdemand : ∀ s t, 0 ≤ demand s t) :
    (∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand)) ↔
      PassesDirectedMetricTests L R demand := by
  constructor
  · rintro ⟨c, hc, ⟨F⟩⟩ d
    have hcontinuous : Continuous (quasimetricService L d) :=
      continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
    exact (quasimetric_necessity F d).trans
      (le_csSup (hR.image hcontinuous).bddAbove
        (Set.mem_image_of_mem (quasimetricService L d) hc))
  · intro ht
    by_contra hn
    let C := arcDivergence '' arcAllocations L R
    have hCc : Convex ℝ C := (arcAllocations_convex L hRc).linear_image arcDivergenceLinear
    have hC : IsCompact C := (arcAllocations_compact L hR).image arcDivergence_continuous
    have htarget : wantedDivergence demand ∉ C := by
      rintro ⟨p, hp, hh⟩
      exact hn (flow_of_divergence p hp hh)
    obtain ⟨f, u, hfu, hf⟩ :=
      geometric_hahn_banach_closed_point hCc hC.isClosed htarget
    let d := potentialQuasimetric (vertexPotential f)
    have hs : quasimetricSupport L R d ≤ u := by
      apply csSup_le (hne.image (quasimetricService L d))
      rintro x ⟨c, hc, rfl⟩
      obtain ⟨p, hp, he⟩ := maximizing_arcAllocation L hRnonneg f c hc
      have hh := hfu (arcDivergence p) ⟨p, hp, rfl⟩
      rw [he] at hh
      exact hh.le
    exact (not_lt_of_ge ((potential_wanted_le_work f demand hdemand).trans ((ht d).trans hs))) hf

section States

variable {Ω : Type*} [Fintype Ω]

private noncomputable def stateMixture (weight : Ω → ℝ) :
    (Ω → V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) where
  toFun c := ∑ σ, weight σ • c σ
  map_add' c c' := by
    funext l
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp only [RingHom.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The Minkowski sum of the state schedule hulls with the prescribed state
weights. Probability weights sum to one in the network model. -/
noncomputable def finiteStateServiceRegion (weight : Ω → ℝ)
    (slots : Ω → Set (V × V → ℝ)) : Set (V × V → ℝ) :=
  stateMixture weight '' Set.pi Set.univ (fun σ => convexHull ℝ (slots σ))

private theorem stateMixture_continuous (weight : Ω → ℝ) :
    Continuous (stateMixture weight : (Ω → V × V → ℝ) → (V × V → ℝ)) := by
  apply continuous_pi
  intro l
  have he (c : Ω → V × V → ℝ) : stateMixture weight c l = ∑ σ, weight σ * c σ l := by
    change (∑ σ, weight σ • c σ) l = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [he]
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul ((continuous_apply l).comp (continuous_apply σ))

theorem finiteStateServiceRegion_compact (weight : Ω → ℝ)
    (slots : Ω → Set (V × V → ℝ)) (hfinite : ∀ σ, (slots σ).Finite) :
    IsCompact (finiteStateServiceRegion weight slots) :=
  (isCompact_univ_pi fun σ => (hfinite σ).isCompact_convexHull ℝ).image
    (stateMixture_continuous weight)

theorem finiteStateServiceRegion_convex (weight : Ω → ℝ)
    (slots : Ω → Set (V × V → ℝ)) : Convex ℝ (finiteStateServiceRegion weight slots) := by
  have h : Convex ℝ (Set.pi Set.univ (fun σ => convexHull ℝ (slots σ))) :=
    convex_pi (fun {σ} _ => convex_convexHull ℝ (slots σ))
  exact h.linear_image (stateMixture weight)

private noncomputable def metricServiceLinear (L : Finset (V × V)) (d : DirectedQuasimetric V) :
    (V × V → ℝ) →ₗ[ℝ] ℝ where
  toFun := quasimetricService L d
  map_add' c c' := by
    simp only [quasimetricService, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [quasimetricService, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem stateMixture_service (L : Finset (V × V)) (d : DirectedQuasimetric V)
    (weight : Ω → ℝ) (c : Ω → V × V → ℝ) :
    quasimetricService L d (stateMixture weight c) =
      ∑ σ, weight σ * quasimetricService L d (c σ) := by
  change metricServiceLinear L d (∑ σ, weight σ • c σ) = _
  simp only [map_sum, map_smul, smul_eq_mul] <;> rfl

/-- Optimizing weighted service over the state schedule region equals the
weighted sum of the separate state maxima. -/
theorem finiteStateServiceRegion_support (L : Finset (V × V)) (d : DirectedQuasimetric V)
    (weight : Ω → ℝ) (hw : ∀ σ, 0 ≤ weight σ) (slots : Ω → Set (V × V → ℝ))
    (hfinite : ∀ σ, (slots σ).Finite) (hne : ∀ σ, (slots σ).Nonempty) :
    quasimetricSupport L (finiteStateServiceRegion weight slots) d =
      ∑ σ, weight σ * sSup (quasimetricService L d '' slots σ) := by
  classical
  have hmax (σ : Ω) : ∃ z ∈ slots σ,
      IsGreatest (quasimetricService L d '' slots σ) (quasimetricService L d z) := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hm⟩ :=
      ((hfinite σ).image (quasimetricService L d)).isCompact.exists_isGreatest
        ((hne σ).image (quasimetricService L d))
    exact ⟨z, hz, ⟨⟨z, hz, rfl⟩, hm⟩⟩
  choose z hz hzmax using hmax
  have hbounded (σ : Ω) (c : V × V → ℝ) (hc : c ∈ convexHull ℝ (slots σ)) :
      quasimetricService L d c ≤ quasimetricService L d (z σ) := by
    have hsub : slots σ ⊆
        {c | quasimetricService L d c ≤ quasimetricService L d (z σ)} :=
      fun x hx => (hzmax σ).2 ⟨x, hx, rfl⟩
    exact convexHull_min hsub (convex_halfSpace_le (metricServiceLinear L d).isLinear _) hc
  have hg : IsGreatest (quasimetricService L d '' finiteStateServiceRegion weight slots)
      (∑ σ, weight σ * quasimetricService L d (z σ)) := by
    refine ⟨⟨stateMixture weight z, ⟨z, fun σ _ => subset_convexHull ℝ _ (hz σ), rfl⟩,
      stateMixture_service L d weight z⟩, ?_⟩
    rintro x ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    change quasimetricService L d (stateMixture weight c) ≤ _
    rw [stateMixture_service]
    exact Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (hbounded σ (c σ) (hc σ (Set.mem_univ σ))) (hw σ)
  unfold quasimetricSupport
  rw [hg.csSup_eq]
  exact Finset.sum_congr rfl fun σ _ => congrArg (fun x : ℝ => weight σ * x) (hzmax σ).csSup_eq.symm

/-- Finite-state directed quasimetric duality with the expectation of
statewise support maxima on the right-hand side. -/
theorem finite_state_directed_quasimetric_duality (L : Finset (V × V))
    (demand : V → V → ℝ) (weight : Ω → ℝ)
    (hw : ∀ σ, 0 ≤ weight σ) (slots : Ω → Set (V × V → ℝ))
    (hfinite : ∀ σ, (slots σ).Finite) (hne : ∀ σ, (slots σ).Nonempty)
    (hslots : ∀ σ c, c ∈ slots σ → ∀ l ∈ L, 0 ≤ c l)
    (hdemand : ∀ s t, 0 ≤ demand s t) :
    (∃ c ∈ finiteStateServiceRegion weight slots, Nonempty (MultiCommodityFlow L c demand)) ↔
      ∀ d : DirectedQuasimetric V, quasimetricWork demand d ≤
        ∑ σ, weight σ * sSup (quasimetricService L d '' slots σ) := by
  classical
  choose z hz using fun σ => hne σ
  have hRne : (finiteStateServiceRegion weight slots).Nonempty :=
    ⟨_, z, fun σ _ => subset_convexHull ℝ _ (hz σ), rfl⟩
  have hRnonneg : ∀ c ∈ finiteStateServiceRegion weight slots, ∀ l ∈ L, 0 ≤ c l := by
    rintro _ ⟨c, hc, rfl⟩ l hl
    change 0 ≤ (∑ σ, weight σ • c σ) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_nonneg
    intro σ _
    have hsub : slots σ ⊆ {x : V × V → ℝ | 0 ≤ x l} := fun x hx => hslots σ x hx l hl
    have hconv : Convex ℝ {x : V × V → ℝ | 0 ≤ x l} :=
      convex_halfSpace_ge (LinearMap.proj (R := ℝ) l).isLinear 0
    exact mul_nonneg (hw σ) (convexHull_min hsub hconv (hc σ (Set.mem_univ σ)))
  rw [finite_directed_quasimetric_duality L _ demand
    (finiteStateServiceRegion_compact weight slots hfinite)
    (finiteStateServiceRegion_convex weight slots) hRne hRnonneg hdemand]
  simp only [PassesDirectedMetricTests, finiteStateServiceRegion_support L _ weight hw slots hfinite hne]

end States

open Lean Elab Command in
run_cmd do
  for n in [``finite_directed_quasimetric_duality, ``finiteStateServiceRegion_support,
      ``finite_state_directed_quasimetric_duality] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
