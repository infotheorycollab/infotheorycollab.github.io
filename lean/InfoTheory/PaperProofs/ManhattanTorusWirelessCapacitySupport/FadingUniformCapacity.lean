import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusGeometry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.PathFlowDuality
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSymmetry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopSymmetrization
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopConverse

/-! Spatial symmetry of the state-conditioned collision service region. -/

open scoped BigOperators
open InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
  (DirectedQuasimetric MultiCommodityFlow quasimetric_necessity)

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

section StatePermutation

variable {V Ω : Type*} [Fintype Ω]

/-- A service transformation compatible with a mass-preserving state relabeling
preserves the finite-state time-sharing region. -/
theorem finiteStateServiceRegion_perm (weight : Ω → ℝ) (slots : Ω → Set (V × V → ℝ))
    (perm : Ω ≃ Ω) (hweight : ∀ σ, weight (perm σ) = weight σ)
    (T : (V × V → ℝ) →ₗ[ℝ] (V × V → ℝ))
    (hslot : ∀ σ c, c ∈ slots σ → T c ∈ slots (perm σ))
    {c : V × V → ℝ} (hc : c ∈ finiteStateServiceRegion weight slots) :
    T c ∈ finiteStateServiceRegion weight slots := by
  obtain ⟨z, hz, rfl⟩ := hc
  let z' : Ω → V × V → ℝ := fun σ => T (z (perm.symm σ))
  refine ⟨z', ?_, ?_⟩
  · intro σ _
    have hsub : slots (perm.symm σ) ⊆ T ⁻¹' convexHull ℝ (slots σ) := by
      intro x hx
      apply subset_convexHull ℝ _
      simpa only [Equiv.apply_symm_apply] using hslot (perm.symm σ) x hx
    exact convexHull_min hsub ((convex_convexHull ℝ _).linear_preimage T) (hz _ (Set.mem_univ _))
  · change (∑ σ, weight σ • z' σ) = T (∑ σ, weight σ • z σ)
    rw [map_sum]
    refine Fintype.sum_equiv perm.symm _ _ (fun σ => ?_)
    have hw : weight σ = weight (perm.symm σ) := by simpa using hweight (perm.symm σ)
    simp [z', map_smul, hw]

end StatePermutation

section MatchingTransport

variable {V : Type*} [Fintype V] [DecidableEq V]

private def mappedFinsetEquiv (e : V ≃ V) (s : Finset V) :
    {v // v ∈ s} ≃ {v // v ∈ s.map e.toEmbedding} where
  toFun v := ⟨e v.val, Finset.mem_map.mpr ⟨v.val, v.property, rfl⟩⟩
  invFun v := ⟨e.symm v.val, Finset.mem_map_equiv.mp v.property⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

private noncomputable def transportMatching {G H : SimpleGraph V} (e : V ≃ V)
    (hadj : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) (S : OrientedMatching G) :
    OrientedMatching H where
  senders := S.senders.map e.toEmbedding
  receivers := S.receivers.map e.toEmbedding
  disjoint := by
    refine Finset.disjoint_left.mpr fun v hs hr => ?_
    exact Finset.disjoint_left.mp S.disjoint
      (Finset.mem_map_equiv.mp hs) (Finset.mem_map_equiv.mp hr)
  partner := ((mappedFinsetEquiv e S.senders).symm.trans S.partner).trans
    (mappedFinsetEquiv e S.receivers)
  adjacent v := by
    have he := e.apply_symm_apply v.val
    rw [← he]
    exact (hadj _ _).2 (S.adjacent ((mappedFinsetEquiv e S.senders).symm v))

private theorem transportMatching_collisionFree {G H : SimpleGraph V} (e : V ≃ V)
    (hadj : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) (S : OrientedMatching G) (hS : S.CollisionFree) :
    (transportMatching e hadj S).CollisionFree := by
  intro u v huv
  change {x // x ∈ S.senders.map e.toEmbedding} at u
  change {x // x ∈ S.receivers.map e.toEmbedding} at v
  let u' := (mappedFinsetEquiv e S.senders).symm u
  let v' := (mappedFinsetEquiv e S.receivers).symm v
  have h : G.Adj u'.val v'.val := (hadj _ _).mp (by simpa [u', v', mappedFinsetEquiv] using huv)
  change (mappedFinsetEquiv e S.receivers) (S.partner u') = v
  rw [hS u' v' h]
  exact Equiv.apply_symm_apply _ _

private theorem transportMatching_service {G H : SimpleGraph V} (e : V ≃ V)
    (hadj : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) (S : OrientedMatching G) (u v : V) :
    (transportMatching e hadj S).linkService (e u, e v) = S.linkService (u, v) := by
  classical
  unfold OrientedMatching.linkService
  have ht (hs : e u ∈ (transportMatching e hadj S).senders) (hu : u ∈ S.senders) :
      ((transportMatching e hadj S).partner ⟨e u, hs⟩).val = e ((S.partner ⟨u, hu⟩).val) := by
    let x : {v // v ∈ S.senders.map e.toEmbedding} := ⟨e u, hs⟩
    change e ((S.partner ((mappedFinsetEquiv e S.senders).symm x)).val) = _
    have hxu : (mappedFinsetEquiv e S.senders).symm x = ⟨u, hu⟩ :=
      Subtype.ext (e.symm_apply_apply u)
    rw [hxu]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨hs, he⟩
    have hu : u ∈ S.senders := by
      change e u ∈ S.senders.map e.toEmbedding at hs
      simpa using Finset.mem_map_equiv.mp hs
    exact ⟨hu, e.injective ((ht hs hu).symm.trans he)⟩
  · rintro ⟨hu, he⟩
    have hs : e u ∈ (transportMatching e hadj S).senders :=
      Finset.mem_map.mpr ⟨u, hu, rfl⟩
    exact ⟨hs, (ht hs hu).trans (congrArg e he)⟩

private def pullbackLinkService (e : V ≃ V) : (V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) where
  toFun c l := c (e l.1, e l.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem collisionMatchingServices_pullback {G H : SimpleGraph V} (e : V ≃ V)
    (hadj : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) {c : V × V → ℝ}
    (hc : c ∈ collisionMatchingServices H) : pullbackLinkService e c ∈ collisionMatchingServices G := by
  obtain ⟨⟨S, hS⟩, rfl⟩ := hc
  have h' (u v : V) : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := by
    simpa using (hadj (e.symm u) (e.symm v)).symm
  refine ⟨⟨transportMatching e.symm h' S, transportMatching_collisionFree e.symm h' S hS⟩, ?_⟩
  funext ⟨u, v⟩
  simpa [pullbackLinkService] using transportMatching_service e.symm h' S (e u) (e v)

end MatchingTransport

section BondTransport

variable {m : ℕ} [NeZero m]

abbrev FadingTorusState (m : ℕ) := FadingTorusBond m → Bool

/-- State-conditioned C₁ service vectors for the ON graph of a bond sample. -/
noncomputable def fadingTorusSlots (hm : 2 ≤ m) (ω : FadingTorusState m) :
    Set (FadingTorusVertex m × FadingTorusVertex m → ℝ) :=
  collisionMatchingServices (fadingTorusGraph hm ω)

/-- The finite-state time-sharing region with link-state information. -/
noncomputable def fadingLSIServiceRegion (hm : 2 ≤ m) (p : ℝ) :
    Set (FadingTorusVertex m × FadingTorusVertex m → ℝ) :=
  finiteStateServiceRegion (fadingBondMass p) (fadingTorusSlots hm)

private def bondStateEquiv (e : FadingTorusBond m ≃ FadingTorusBond m) :
    FadingTorusState m ≃ FadingTorusState m where
  toFun ω k := ω (e.symm k)
  invFun ω k := ω (e k)
  left_inv ω := by funext k; simp
  right_inv ω := by funext k; simp

private theorem bondStateEquiv_mass (p : ℝ) (e : FadingTorusBond m ≃ FadingTorusBond m)
    (ω : FadingTorusState m) : fadingBondMass p (bondStateEquiv e ω) = fadingBondMass p ω := by
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

private def positiveBondStep (m : ℕ) (b : Bool) : FadingTorusVertex m :=
  if b then (0, 1) else (1, 0)

private def bondEnds (k : FadingTorusBond m) : FadingTorusVertex m × FadingTorusVertex m :=
  (k.2, k.2 + positiveBondStep m k.1)

private theorem fadingGraph_adj_ends (hm : 2 ≤ m) (ω : FadingTorusState m)
    (u v : FadingTorusVertex m) : (fadingTorusGraph hm ω).Adj u v ↔
    ∃ k : FadingTorusBond m, ω k = true ∧ (bondEnds k = (u, v) ∨ bondEnds k = (v, u)) := by
  have hE (x : FadingTorusVertex m) : x + (1, 0) = (x.1 + 1, x.2) := by
    apply Prod.ext <;> simp
  have hN (x : FadingTorusVertex m) : x + (0, 1) = (x.1, x.2 + 1) := by
    apply Prod.ext <;> simp
  constructor
  · rintro (⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩ | ⟨h, hw⟩)
    · exact ⟨(false, u), hw, Or.inl (by simpa [bondEnds, positiveBondStep, hE] using h)⟩
    · exact ⟨(false, v), hw, Or.inr (by simpa [bondEnds, positiveBondStep, hE] using h)⟩
    · exact ⟨(true, u), hw, Or.inl (by simpa [bondEnds, positiveBondStep, hN] using h)⟩
    · exact ⟨(true, v), hw, Or.inr (by simpa [bondEnds, positiveBondStep, hN] using h)⟩
  · rintro ⟨⟨b, x⟩, hw, h | h⟩ <;> cases b <;>
      simp only [bondEnds, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;>
      simp [fadingTorusGraph, positiveBondStep, hw, hE, hN]

private def translateBond (a : FadingTorusVertex m) : FadingTorusBond m ≃ FadingTorusBond m :=
  (Equiv.refl Bool).prodCongr (Equiv.addRight a)

private theorem translateBond_ends (a : FadingTorusVertex m) (k : FadingTorusBond m) :
    bondEnds (translateBond a k) = ((bondEnds k).1 + a, (bondEnds k).2 + a) := by
  apply Prod.ext
  · rfl
  · change (k.2 + a) + positiveBondStep m k.1 = (k.2 + positiveBondStep m k.1) + a
    abel

private def turnBond (m : ℕ) : FadingTorusBond m ≃ FadingTorusBond m where
  toFun k := if k.1 then (false, torusQuarterTurn m k.2 - positiveBondStep m false)
    else (true, torusQuarterTurn m k.2)
  invFun k := if k.1 then (false, (torusQuarterTurn m).symm k.2)
    else (true, (torusQuarterTurn m).symm (k.2 + positiveBondStep m false))
  left_inv := by rintro ⟨b, v⟩; cases b <;> simp
  right_inv := by rintro ⟨b, v⟩; cases b <;> simp

private theorem turnBond_ends (k : FadingTorusBond m) :
    let g := torusQuarterTurn m
    bondEnds (turnBond m k) = (g (bondEnds k).1, g (bondEnds k).2) ∨
      bondEnds (turnBond m k) = (g (bondEnds k).2, g (bondEnds k).1) := by
  obtain ⟨b, v⟩ := k
  cases b
  · left
    simp [turnBond, bondEnds, positiveBondStep, torusQuarterTurn]
  · right
    apply Prod.ext <;> simp [turnBond, bondEnds, positiveBondStep, torusQuarterTurn, sub_eq_add_neg,
      add_comm]

private theorem fadingGraph_adj_transport (hm : 2 ≤ m) (ω : FadingTorusState m)
    (e : FadingTorusVertex m ≃ FadingTorusVertex m) (b : FadingTorusBond m ≃ FadingTorusBond m)
    (hends : ∀ k, bondEnds (b k) = (e (bondEnds k).1, e (bondEnds k).2) ∨
      bondEnds (b k) = (e (bondEnds k).2, e (bondEnds k).1))
    (u v : FadingTorusVertex m) :
    (fadingTorusGraph hm (bondStateEquiv b ω)).Adj (e u) (e v) ↔ (fadingTorusGraph hm ω).Adj u v := by
  rw [fadingGraph_adj_ends, fadingGraph_adj_ends]
  have hpair (k : FadingTorusBond m) :
      (bondEnds (b k) = (e u, e v) ∨ bondEnds (b k) = (e v, e u)) ↔
        (bondEnds k = (u, v) ∨ bondEnds k = (v, u)) := by
    have hp (a c : FadingTorusVertex m) :
        (e (bondEnds k).1, e (bondEnds k).2) = (e a, e c) ↔ bondEnds k = (a, c) := by
      simp [Prod.ext_iff]
    have hs (a c : FadingTorusVertex m) :
        (e (bondEnds k).2, e (bondEnds k).1) = (e a, e c) ↔ bondEnds k = (c, a) := by
      simp [Prod.ext_iff, and_comm]
    rcases hends k with hk | hk
    · rw [hk, hp, hp]
    · rw [hk, hs, hs, or_comm]
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨b.symm k, hk, (hpair (b.symm k)).mp ?_⟩
    rwa [b.apply_symm_apply]
  · rintro ⟨k, hk, he⟩
    refine ⟨b k, ?_, (hpair k).mpr he⟩
    simpa [bondStateEquiv] using hk

private theorem fadingLSIServiceRegion_transport (hm : 2 ≤ m) (p : ℝ)
    (e : FadingTorusVertex m ≃ FadingTorusVertex m) (b : FadingTorusBond m ≃ FadingTorusBond m)
    (hends : ∀ k, bondEnds (b k) = (e (bondEnds k).1, e (bondEnds k).2) ∨
      bondEnds (b k) = (e (bondEnds k).2, e (bondEnds k).1))
    {c : FadingTorusVertex m × FadingTorusVertex m → ℝ} (hc : c ∈ fadingLSIServiceRegion hm p) :
    pullbackLinkService e c ∈ fadingLSIServiceRegion hm p := by
  apply finiteStateServiceRegion_perm (fadingBondMass p) (fadingTorusSlots hm)
    (bondStateEquiv b).symm _ (pullbackLinkService e) _ hc
  · intro ω
    simpa using (bondStateEquiv_mass p b ((bondStateEquiv b).symm ω)).symm
  · intro ω z hz
    apply collisionMatchingServices_pullback e _ hz
    intro u v
    simpa using fadingGraph_adj_transport hm ((bondStateEquiv b).symm ω) e b hends u v

/-- The iid finite-state service region is invariant under translations. -/
theorem fadingLSIServiceRegion_translate (hm : 2 ≤ m) (p : ℝ) (a : FadingTorusVertex m)
    {c : FadingTorusVertex m × FadingTorusVertex m → ℝ} (hc : c ∈ fadingLSIServiceRegion hm p) :
    (fun l => c (translateLink a l)) ∈ fadingLSIServiceRegion hm p :=
  fadingLSIServiceRegion_transport hm p (Equiv.addRight a) (translateBond a)
    (fun k => Or.inl (translateBond_ends a k)) hc

/-- The iid finite-state service region is invariant under a quarter turn. -/
theorem fadingLSIServiceRegion_turn (hm : 2 ≤ m) (p : ℝ)
    {c : FadingTorusVertex m × FadingTorusVertex m → ℝ} (hc : c ∈ fadingLSIServiceRegion hm p) :
    (fun l => c (torusQuarterTurn m l.1, torusQuarterTurn m l.2)) ∈ fadingLSIServiceRegion hm p :=
  fadingLSIServiceRegion_transport hm p (torusQuarterTurn m).toEquiv (turnBond m) turnBond_ends hc

end BondTransport

section UniformTorus

variable {m : ℕ} [NeZero m]

abbrev fadingOneHopLinks (m : ℕ) [NeZero m] := directionLinks (manhattanStep m)

private theorem fadingGraph_adj_in_links (hm : 2 ≤ m) (ω : FadingTorusState m)
    {u v : FadingTorusVertex m} (h : (fadingTorusGraph hm ω).Adj u v) :
    (u, v) ∈ fadingOneHopLinks m := by
  obtain ⟨i, hi, _⟩ := (fadingTorusGraph_adj hm ω u v).mp h
  apply (mem_directionLinks _ _).2
  fin_cases i
  · refine ⟨0, hi.symm.trans ?_⟩
    apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]
  · refine ⟨2, hi.symm.trans ?_⟩
    apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep]
  · refine ⟨1, hi.symm.trans ?_⟩
    apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep, sub_eq_add_neg]
  · refine ⟨3, hi.symm.trans ?_⟩
    apply Prod.ext <;> simp [fadingTorusNeighbor, manhattanStep, sub_eq_add_neg]

private theorem fadingMetric_link (hm : 3 ≤ m) (u : FadingTorusVertex m) (d : Fin 4) :
    (twoHopTransportMetric m).dist u (u + manhattanStep m d) = 1 := by
  have hval : (1 : ZMod m).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hn : (1 : ZMod m) ≠ 0 := by
    intro he
    rw [he, ZMod.val_zero] at hval
    omega
  letI : NeZero (1 : ZMod m) := ⟨hn⟩
  have hv : (-1 : ZMod m).val = m - 1 := ZMod.val_neg_of_ne_zero (1 : ZMod m) |>.trans (by rw [hval])
  have hs : m - (m - 1) = 1 := by omega
  have hmin₁ : min 1 (m - 1) = 1 := min_eq_left (by omega)
  have hmin₂ : min (m - 1) 1 = 1 := min_eq_right (by omega)
  rw [twoHopTransportMetric_dist]
  fin_cases d <;> simp [manhattanStep, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    hval, hv, hs, hmin₁, hmin₂]

private theorem sum_fadingOneHopLinks (hm : 3 ≤ m) (f : FadingTorusVertex m × FadingTorusVertex m → ℝ) :
    ∑ l ∈ fadingOneHopLinks m, f l = ∑ v : FadingTorusVertex m, ∑ d : Fin 4,
      f (v, v + manhattanStep m d) := by
  let g : FadingTorusVertex m × Fin 4 → FadingTorusVertex m × FadingTorusVertex m :=
    fun p => (p.1, p.1 + manhattanStep m p.2)
  have hi : Function.Injective g := by
    rintro ⟨u, d⟩ ⟨v, e⟩ h
    have huv : u = v := congrArg Prod.fst h
    subst v
    exact Prod.ext rfl (manhattanStep_injective m hm (add_left_cancel (congrArg Prod.snd h)))
  have hlinks : fadingOneHopLinks m = Finset.univ.image g := by
    ext l
    rw [mem_directionLinks, Finset.mem_image]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨(l.1, d), Finset.mem_univ _, Prod.ext rfl hd.symm⟩
    · rintro ⟨⟨u, d⟩, _, rfl⟩
      exact ⟨d, rfl⟩
  rw [hlinks, Finset.sum_image (fun a _ b _ h => hi h)]
  exact Fintype.sum_prod_type' (fun u d => f (u, u + manhattanStep m d))

private theorem fadingMetricService_eq_sum (hm : 3 ≤ m)
    (c : FadingTorusVertex m × FadingTorusVertex m → ℝ) :
    quasimetricService (fadingOneHopLinks m) (twoHopTransportMetric m) c =
      ∑ l ∈ fadingOneHopLinks m, c l := by
  unfold quasimetricService
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨d, hd⟩ := (mem_directionLinks _ _).mp hl
  rw [hd, fadingMetric_link hm, one_mul]

private theorem matchingService_sum_senders {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : OrientedMatching G) :
    (∑ l : V × V, S.linkService l) = S.senders.card := by
  rw [show (∑ l : V × V, S.linkService l) = ∑ u : V, ∑ v : V, S.linkService (u, v) from
    Fintype.sum_prod_type' (fun u v => S.linkService (u, v))]
  have hs (u : V) : (∑ v : V, S.linkService (u, v)) = if u ∈ S.senders then 1 else 0 := by
    by_cases hu : u ∈ S.senders
    · have htest (v : V) : (∃ h : u ∈ S.senders, (S.partner ⟨u, h⟩).val = v) ↔
          (S.partner ⟨u, hu⟩).val = v := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hu, h⟩⟩
      rw [if_pos hu]
      change (∑ v : V, if ∃ h : u ∈ S.senders, (S.partner ⟨u, h⟩).val = v then (1 : ℝ) else 0) = 1
      simp only [htest, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [OrientedMatching.linkService, hu]
  simp_rw [hs, ← Finset.sum_filter]
  simp

private theorem fadingMatchingService_work (hm : 3 ≤ m) (hm₂ : 2 ≤ m)
    (ω : FadingTorusState m) (S : OrientedMatching (fadingTorusGraph hm₂ ω)) :
    quasimetricService (fadingOneHopLinks m) (twoHopTransportMetric m) S.linkService =
      S.senders.card := by
  rw [fadingMetricService_eq_sum hm, ← matchingService_sum_senders]
  apply Finset.sum_subset (Finset.subset_univ _)
  rintro ⟨u, v⟩ _ hl
  have hn : ¬ ∃ h : u ∈ S.senders, (S.partner ⟨u, h⟩).val = v := by
    rintro ⟨hu, rfl⟩
    exact hl (fadingGraph_adj_in_links hm₂ ω (S.adjacent ⟨u, hu⟩))
  simp [OrientedMatching.linkService, hn]

private theorem fadingSlots_finite (hm₂ : 2 ≤ m) (ω : FadingTorusState m) :
    (fadingTorusSlots hm₂ ω).Finite := by
  classical
  let C : Set (FadingTorusVertex m × FadingTorusVertex m → ℝ) :=
    Set.range (fun b : FadingTorusVertex m × FadingTorusVertex m → Bool => fun l => if b l then 1 else 0)
  apply (Set.finite_range _ : C.Finite).subset
  rintro _ ⟨⟨S, _⟩, rfl⟩
  refine ⟨fun l => decide (∃ h : l.1 ∈ S.senders, (S.partner ⟨l.1, h⟩).val = l.2), ?_⟩
  funext l
  simp [OrientedMatching.linkService]

private theorem fadingSlots_nonempty (hm₂ : 2 ≤ m) (ω : FadingTorusState m) :
    (fadingTorusSlots hm₂ ω).Nonempty := by
  obtain ⟨S, hS, _⟩ := collisionMatchingNumber_attained (fadingTorusGraph hm₂ ω)
  exact ⟨S.linkService, ⟨⟨S, hS⟩, rfl⟩⟩

private theorem fadingSlots_max (hm : 3 ≤ m) (hm₂ : 2 ≤ m) (ω : FadingTorusState m) :
    IsGreatest (quasimetricService (fadingOneHopLinks m) (twoHopTransportMetric m) ''
      fadingTorusSlots hm₂ ω) (collisionMatchingNumber (fadingTorusGraph hm₂ ω) : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := collisionMatchingNumber_attained (fadingTorusGraph hm₂ ω)
  refine ⟨⟨S.linkService, ⟨⟨S, hS⟩, rfl⟩, (fadingMatchingService_work hm hm₂ ω S).trans (by rw [hcard])⟩, ?_⟩
  rintro _ ⟨_, ⟨⟨T, hT⟩, rfl⟩, rfl⟩
  change quasimetricService _ _ T.linkService ≤ _
  rw [fadingMatchingService_work hm hm₂ ω]
  exact_mod_cast le_csSup
    (show BddAbove {n | ∃ U : OrientedMatching (fadingTorusGraph hm₂ ω), U.CollisionFree ∧ U.senders.card = n} from
      ⟨Fintype.card (FadingTorusVertex m), by rintro _ ⟨U, _, rfl⟩; exact Finset.card_le_univ _⟩)
    (show T.senders.card ∈ {n | ∃ U : OrientedMatching (fadingTorusGraph hm₂ ω), U.CollisionFree ∧ U.senders.card = n} from
      ⟨T, hT, rfl⟩)

/-- Expected maximum successful directed link count over the iid ON/OFF bond law. -/
noncomputable def fadingExpectedMatching (hm₂ : 2 ≤ m) (p : ℝ) : ℝ :=
  fadingExpectation (fadingBondMass p) (fun ω => (collisionMatchingNumber (fadingTorusGraph hm₂ ω) : ℝ))

/-- The most aggregate service in the LSI region is the expected per-state maximum. -/
theorem fadingLSIServiceRegion_matching_support (hm : 3 ≤ m) (hm₂ : 2 ≤ m) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsGreatest (quasimetricService (fadingOneHopLinks m) (twoHopTransportMetric m) ''
      fadingLSIServiceRegion hm₂ p) (fadingExpectedMatching hm₂ p) := by
  let R := fadingLSIServiceRegion hm₂ p
  let d := twoHopTransportMetric m
  let L := fadingOneHopLinks m
  have hsup : quasimetricSupport L R d = fadingExpectedMatching hm₂ p := by
    unfold R fadingLSIServiceRegion fadingExpectedMatching fadingExpectation
    rw [finiteStateServiceRegion_support L d _ (fadingBondMass_nonneg hp₀ hp₁) _
      (fadingSlots_finite hm₂) (fadingSlots_nonempty hm₂)]
    exact Finset.sum_congr rfl fun ω _ => by rw [(fadingSlots_max hm hm₂ ω).csSup_eq]
  have hcomp : IsCompact R := finiteStateServiceRegion_compact _ _ (fadingSlots_finite hm₂)
  have hcont : Continuous (quasimetricService L d) := continuous_finsetSum _ fun l _ =>
    continuous_const.mul (continuous_apply l)
  choose z hz using fun ω => fadingSlots_nonempty hm₂ ω
  have hne : R.Nonempty := ⟨_, z, fun ω _ => subset_convexHull ℝ _ (hz ω), rfl⟩
  obtain ⟨x, hx⟩ := (hcomp.image hcont).exists_isGreatest (hne.image (quasimetricService L d))
  change sSup (quasimetricService L d '' R) = _ at hsup
  rw [hx.csSup_eq] at hsup
  exact hsup ▸ hx

private def oneHopQuarterTurn : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

private theorem fadingQuarterStep (m : ℕ) (d : Fin 4) :
    torusQuarterTurn m (manhattanStep m d) = manhattanStep m (oneHopQuarterTurn d) := by
  fin_cases d <;> simp [torusQuarterTurn, manhattanStep, oneHopQuarterTurn]

private def oneHopRotation (i : Fin 4) (d : Fin 4) : Fin 4 :=
  ![d, oneHopQuarterTurn d, oneHopQuarterTurn (oneHopQuarterTurn d),
    oneHopQuarterTurn (oneHopQuarterTurn (oneHopQuarterTurn d))] i

private theorem oneHopRotation_sum (f : Fin 4 → ℝ) (d : Fin 4) :
    (∑ i : Fin 4, f (oneHopRotation i d)) = ∑ i : Fin 4, f i := by
  have hi : ∀ d, Function.Bijective (fun i => oneHopRotation i d) := by decide
  exact Fintype.sum_equiv (Equiv.ofBijective _ (hi d)) _ _ (fun _ => rfl)

private theorem compassService_turn (c : FadingTorusVertex m × FadingTorusVertex m → ℝ) (d : Fin 4) :
    compassService (manhattanStep m) (pullbackLinkService (torusQuarterTurn m).toEquiv c) d =
      compassService (manhattanStep m) c (oneHopQuarterTurn d) := by
  unfold compassService
  congr 1
  refine Fintype.sum_equiv (torusQuarterTurn m).toEquiv _ _ (fun v => ?_)
  change c (torusQuarterTurn m v, torusQuarterTurn m (v + manhattanStep m d)) = _
  rw [map_add, fadingQuarterStep]
  rfl

private theorem fadingService_uniform_of_total (hm : 3 ≤ m) (hm₂ : 2 ≤ m) (p : ℝ)
    {c : FadingTorusVertex m × FadingTorusVertex m → ℝ} (hc : c ∈ fadingLSIServiceRegion hm₂ p) :
    ∃ z ∈ fadingLSIServiceRegion hm₂ p, ∀ v d,
      z (v, v + manhattanStep m d) =
        quasimetricService (fadingOneHopLinks m) (twoHopTransportMetric m) c /
          (4 * (Fintype.card (FadingTorusVertex m) : ℝ)) := by
  let R := fadingLSIServiceRegion hm₂ p
  let P := pullbackLinkService (torusQuarterTurn m).toEquiv
  let z : Fin 4 → _ := ![c, P c, P (P c), P (P (P c))]
  let a := ∑ i, (4 : ℝ)⁻¹ • z i
  have hP {c} (hc : c ∈ R) : P c ∈ R := fadingLSIServiceRegion_turn hm₂ p hc
  have hz (i : Fin 4) : z i ∈ R := by
    fin_cases i
    · exact hc
    · exact hP hc
    · exact hP (hP hc)
    · exact hP (hP (hP hc))
  have hRc : Convex ℝ R := finiteStateServiceRegion_convex _ _
  have ha : a ∈ R := hRc.sum_mem (t := Finset.univ) (z := z) (w := fun _ : Fin 4 => (4 : ℝ)⁻¹)
    (by norm_num) (by norm_num) (fun i _ => hz i)
  have htranslate : averageLinkService a ∈ R := by
    rw [← hRc.convexHull_eq] at ha ⊢
    exact averageLinkService_mem_convexHull R
      (fun b c hc => fadingLSIServiceRegion_translate hm₂ p b hc) ha
  refine ⟨averageLinkService a, htranslate, fun v d => ?_⟩
  rw [averageLinkService_at_direction]
  let B : (FadingTorusVertex m × FadingTorusVertex m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => compassService (manhattanStep m) x d
      map_add' := fun _ _ => by simp [compassService, Pi.add_apply, Finset.sum_add_distrib, add_div]
      map_smul' := fun _ _ => by
        simp [compassService, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc] }
  have hPS (x : FadingTorusVertex m × FadingTorusVertex m → ℝ) (i : Fin 4) :
      compassService (manhattanStep m) (P x) i = compassService (manhattanStep m) x (oneHopQuarterTurn i) :=
    compassService_turn x i
  have hb (i : Fin 4) : B (z i) = compassService (manhattanStep m) c (oneHopRotation i d) := by
    change compassService (manhattanStep m) (z i) d = _
    fin_cases i <;> simp [z, oneHopRotation, hPS]
  change B a = _
  simp only [a, map_sum, map_smul, smul_eq_mul, hb, ← Finset.mul_sum, oneHopRotation_sum]
  simp only [compassService, ← Finset.sum_div, fadingMetricService_eq_sum hm, sum_fadingOneHopLinks hm]
  rw [Finset.sum_comm]
  ring

noncomputable def fadingUniformOffset (m : ℕ) [NeZero m] (rate : ℝ) (δ : FadingTorusVertex m) : ℝ :=
  if δ = 0 then 0 else rate / ((m : ℝ) ^ 2 - 1)

theorem fadingUniformDemand_eq_offset (rate : ℝ) :
    twoHopUniformDemand m rate = fun s t => fadingUniformOffset m rate (t - s) := by
  funext s t
  simp [twoHopUniformDemand, fadingUniformOffset, sub_eq_zero, eq_comm]

theorem fadingMeanDistance_pos (hm : 3 ≤ m) : 0 < twoHopMeanDistance m := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  apply div_pos _ hden
  let d := twoHopTransportMetric m
  have hp : d.dist 0 (manhattanStep m 0) = 1 := by
    simpa [d] using fadingMetric_link hm (0 : FadingTorusVertex m) (0 : Fin 4)
  have h := Finset.single_le_sum (f := fun t => d.dist 0 t) (fun t _ => d.dist_nonneg 0 t)
    (Finset.mem_univ (manhattanStep m 0))
  exact (by norm_num [hp] : 0 < d.dist 0 (manhattanStep m 0)).trans_le h

theorem fadingUniformOffset_nonneg (hm : 3 ≤ m) {rate : ℝ} (hrate : 0 ≤ rate)
    (δ : FadingTorusVertex m) : 0 ≤ fadingUniformOffset m rate δ := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  unfold fadingUniformOffset
  split_ifs
  · exact le_rfl
  · exact div_nonneg hrate (by nlinarith)

private theorem fadingUniformOffset_cost (rate : ℝ) :
    (∑ δ : FadingTorusVertex m, fadingUniformOffset m rate δ * (twoHopTransportMetric m).dist 0 δ) =
      rate * twoHopMeanDistance m := by
  let d := twoHopTransportMetric m
  have hz (δ : FadingTorusVertex m) : fadingUniformOffset m rate δ * d.dist 0 δ =
      (rate / ((m : ℝ) ^ 2 - 1)) * d.dist 0 δ := by
    by_cases he : δ = 0
    · subst δ
      simp [fadingUniformOffset, d.dist_self]
    · simp [fadingUniformOffset, he]
  change (∑ δ, fadingUniformOffset m rate δ * d.dist 0 δ) = _
  simp_rw [hz]
  rw [← Finset.mul_sum, twoHopMeanDistance]
  ring

theorem fadingUniformWork (rate : ℝ) :
    quasimetricWork (twoHopUniformDemand m rate) (twoHopTransportMetric m) =
      (Fintype.card (FadingTorusVertex m) : ℝ) * (rate * twoHopMeanDistance m) := by
  let d := twoHopTransportMetric m
  have hs (s : FadingTorusVertex m) : ∑ t : FadingTorusVertex m,
      twoHopUniformDemand m rate s t * d.dist s t = rate * twoHopMeanDistance m := by
    rw [← fadingUniformOffset_cost (m := m) rate]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => ?_)
    simp [fadingUniformDemand_eq_offset, d, twoHopTransportMetric_dist, Prod.fst_add, Prod.snd_add,
      add_sub_cancel_left]
  change (∑ s : FadingTorusVertex m, ∑ t : FadingTorusVertex m,
    twoHopUniformDemand m rate s t * d.dist s t) = _
  simp_rw [hs]
  simp

theorem fadingBalanced_shortestLoad (hm : 3 ≤ m) (rate : ℝ) (hrate : 0 ≤ rate) :
    RealizesDirectionLoad (manhattanStep m) (fadingUniformOffset m rate)
      (fun _ => rate * twoHopMeanDistance m / 4) := by
  let r := fadingUniformOffset m rate
  let route : FadingTorusVertex m → List (Fin 4) :=
    fun δ => shortestCompassRoute m (fun _ => 1) 0 δ
  let ℓ := directionWalkLoad r route
  have hreach (δ : FadingTorusVertex m) : ((route δ).map (manhattanStep m)).sum = δ := by
    simpa [route, compassRouteEnd, compassRouteDisplacement] using
      (shortestCompassRoute_attains m (fun _ => 1) 0 δ).1
  have hlen (δ : FadingTorusVertex m) : ((route δ).length : ℝ) = (twoHopTransportMetric m).dist 0 δ := by
    change ((route δ).length : ℝ) = compassWrapCost m (fun _ => 1) 0 δ
    simpa [route, compassRouteCost, List.map_const'] using
      (shortestCompassRoute_attains m (fun _ => 1) 0 δ).2
  have hcnt (steps : List (Fin 4)) : (∑ d : Fin 4, (steps.count d : ℝ)) = steps.length := by
    exact_mod_cast (calc
      (∑ d : Fin 4, steps.count d) = ∑ d ∈ steps.toFinset, steps.count d := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro d _ hd
        exact List.count_eq_zero_of_not_mem (fun he => hd (List.mem_toFinset.mpr he))
      _ = _ := List.sum_toFinset_count_eq_length steps)
  have hmass : (∑ d, ℓ d) = rate * twoHopMeanDistance m := by
    unfold ℓ directionWalkLoad
    rw [Finset.sum_comm, ← fadingUniformOffset_cost (m := m) rate]
    exact Finset.sum_congr rfl fun δ _ => by rw [← Finset.mul_sum, hcnt, hlen]
  let S := {x | RealizesDirectionLoad (manhattanStep m) r x}
  have hconv : Convex ℝ S := realizesDirectionLoad_convex _ _
  have hℓ : ℓ ∈ S := directionWalkLoad_realized (manhattanStep m) (manhattanStep_injective m hm)
    r (fadingUniformOffset_nonneg hm hrate) route hreach
  have hsym (δ : FadingTorusVertex m) : r (torusQuarterTurn m δ) = r δ := by
    have he : torusQuarterTurn m δ = 0 ↔ δ = 0 := by
      constructor
      · intro h
        apply (torusQuarterTurn m).injective
        simpa using h
      · rintro rfl
        exact (torusQuarterTurn m).map_zero
    simp [r, fadingUniformOffset, he]
  have ht {x} (hx : x ∈ S) : (fun d => x (oneHopQuarterTurn d)) ∈ S :=
    realizesDirectionLoad_transport _ _ _ (fadingQuarterStep m) hsym hx
  have hrot (i : Fin 4) : (fun d => ℓ (oneHopRotation i d)) ∈ S := by
    fin_cases i
    · exact hℓ
    · exact ht hℓ
    · exact ht (ht hℓ)
    · exact ht (ht (ht hℓ))
  have hmean := hconv.sum_mem (t := Finset.univ) (w := fun _ : Fin 4 => (4 : ℝ)⁻¹)
    (z := fun i d => ℓ (oneHopRotation i d)) (by norm_num) (by norm_num) (fun i _ => hrot i)
  have he : (∑ i : Fin 4, (4 : ℝ)⁻¹ • fun d => ℓ (oneHopRotation i d)) =
      fun _ => rate * twoHopMeanDistance m / 4 := by
    funext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, oneHopRotation_sum, hmass]
    ring
  exact he ▸ hmean

theorem fadingOneHopLinks_connected (s t : FadingTorusVertex m) :
    Nonempty (DirectedRoute (fadingOneHopLinks m) s t) := by
  have hw (s : FadingTorusVertex m) (steps : List (Fin 4)) :
      Nonempty (DirectedRoute (fadingOneHopLinks m) s (compassRouteEnd m s steps)) := by
    induction steps generalizing s with
    | nil =>
      simpa [compassRouteEnd, compassRouteDisplacement] using
        (show Nonempty (DirectedRoute (fadingOneHopLinks m) s s) from ⟨.nil s⟩)
    | cons d steps ih =>
      rw [show compassRouteEnd m s (d :: steps) = compassRouteEnd m (s + manhattanStep m d) steps by
        simp [compassRouteEnd, compassRouteDisplacement, add_assoc]]
      obtain ⟨p⟩ := ih (s + manhattanStep m d)
      exact ⟨.cons s _ ((mem_directionLinks _ _).2 ⟨d, rfl⟩) p⟩
  have hh := hw s (shortestCompassRoute m (fun _ => 1) s t)
  rwa [(shortestCompassRoute_attains m (fun _ => 1) s t).1] at hh

/-- Uniform injection rate feasibility in the paper's simple-path model with LSI. -/
def FadingLSIUniformFeasible (hm₂ : 2 ≤ m) (p rate : ℝ) : Prop :=
  SimplePathFeasible (fadingOneHopLinks m) (fadingLSIServiceRegion hm₂ p) (twoHopUniformDemand m rate)

private theorem fadingUniformFeasible_flow_iff (hm : 3 ≤ m) (hm₂ : 2 ≤ m) {p rate : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate) :
    FadingLSIUniformFeasible hm₂ p rate ↔ ∃ c ∈ fadingLSIServiceRegion hm₂ p,
      Nonempty (MultiCommodityFlow (fadingOneHopLinks m) c (twoHopUniformDemand m rate)) := by
  let R := fadingLSIServiceRegion hm₂ p
  have hRc : Convex ℝ R := finiteStateServiceRegion_convex _ _
  have hR : IsCompact R := finiteStateServiceRegion_compact _ _ (fadingSlots_finite hm₂)
  choose z hz using fadingSlots_nonempty hm₂
  have hne : R.Nonempty := ⟨_, z, fun ω _ => subset_convexHull ℝ _ (hz ω), rfl⟩
  have hnc : ∀ c ∈ R, ∀ l ∈ fadingOneHopLinks m, 0 ≤ c l := by
    rintro _ ⟨a, ha, rfl⟩ l hl
    change 0 ≤ (∑ ω : FadingTorusState m, fadingBondMass p ω • a ω) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_nonneg
    intro ω _
    have hsub : fadingTorusSlots hm₂ ω ⊆ {x | 0 ≤ x l} := by
      rintro _ ⟨⟨U, _⟩, rfl⟩
      change 0 ≤ U.linkService l
      unfold OrientedMatching.linkService
      split_ifs <;> norm_num
    exact mul_nonneg (fadingBondMass_nonneg hp₀ hp₁ ω)
      (convexHull_min hsub (convex_halfSpace_ge (LinearMap.proj (R := ℝ) l).isLinear 0) (ha ω (Set.mem_univ ω)))
  have hd (s t : FadingTorusVertex m) : 0 ≤ twoHopUniformDemand m rate s t := by
    rw [fadingUniformDemand_eq_offset]
    exact fadingUniformOffset_nonneg hm hrate _
  exact simplePathFeasible_iff_multicommodityFlow _ R _ hd fadingOneHopLinks_connected hRc hR hne hnc

/-- Exact finite-torus feasible uniform rates in terms of the expected maximum. -/
theorem fadingLSIUniformFeasible_iff (hm : 3 ≤ m) (hm₂ : 2 ≤ m) {p rate : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate) :
    FadingLSIUniformFeasible hm₂ p rate ↔ rate * twoHopMeanDistance m ≤
      fadingExpectedMatching hm₂ p / (Fintype.card (FadingTorusVertex m) : ℝ) := by
  let d := twoHopTransportMetric m
  let L := fadingOneHopLinks m
  let N := (Fintype.card (FadingTorusVertex m) : ℝ)
  let E := fadingExpectedMatching hm₂ p
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (FadingTorusVertex m) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (FadingTorusVertex m))
  have hmax := fadingLSIServiceRegion_matching_support hm hm₂ hp₀ hp₁
  rw [fadingUniformFeasible_flow_iff hm hm₂ hp₀ hp₁ hrate]
  constructor
  · rintro ⟨c, hc, ⟨F⟩⟩
    have hh := (quasimetric_necessity F d).trans (hmax.2 ⟨c, hc, rfl⟩)
    change quasimetricWork (twoHopUniformDemand m rate) d ≤ E at hh
    rw [fadingUniformWork] at hh
    exact (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hh)
  · intro hb
    obtain ⟨c, hc, htotal⟩ := hmax.1
    obtain ⟨z, hz, hzdir⟩ := fadingService_uniform_of_total hm hm₂ p hc
    have hs (v : FadingTorusVertex m) (i : Fin 4) : z (v, v + manhattanStep m i) = E / (4 * N) := by
      rw [hzdir, htotal]
    obtain ⟨q, hq, ⟨F⟩⟩ := fadingBalanced_shortestLoad hm rate hrate
    have hload : rate * twoHopMeanDistance m / 4 ≤ E / (4 * N) := by
      rw [mul_comm (4 : ℝ) N, ← div_div]
      exact div_le_div_of_nonneg_right hb (by norm_num)
    rw [fadingUniformDemand_eq_offset]
    refine ⟨z, hz, ⟨{
      flow := F.flow
      flow_nonneg := F.flow_nonneg
      flow_support := F.flow_support
      conservation := F.conservation
      cap_bound := ?_ }⟩⟩
    intro l hl
    obtain ⟨i, hi⟩ := (mem_directionLinks _ _).mp hl
    obtain ⟨u, v⟩ := l
    change v = u + manhattanStep m i at hi
    subst v
    rw [hs]
    exact (F.cap_bound _ hl).trans ((hq u i).trans hload)

/-- Largest feasible total uniform traffic injection rate per site with LSI. -/
noncomputable def fadingLSIUniformCapacity (hm₂ : 2 ≤ m) (p : ℝ) : ℝ :=
  sSup {rate | 0 ≤ rate ∧ FadingLSIUniformFeasible hm₂ p rate}

/-- The exact normalized uniform capacity with LSI is the expected
maximum number of simultaneous C₁ successes per vertex. -/
theorem fadingLSIUniformCapacity_eq_expected (hm : 3 ≤ m) (hm₂ : 2 ≤ m) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingLSIUniformCapacity hm₂ p * twoHopMeanDistance m =
      fadingExpectedMatching hm₂ p / (Fintype.card (FadingTorusVertex m) : ℝ) := by
  let T := fadingExpectedMatching hm₂ p / (Fintype.card (FadingTorusVertex m) : ℝ)
  let r := T / twoHopMeanDistance m
  have hL := fadingMeanDistance_pos hm
  have hT : 0 ≤ T := div_nonneg
    (Finset.sum_nonneg fun ω _ => mul_nonneg (fadingBondMass_nonneg hp₀ hp₁ ω) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  have hr : 0 ≤ r := div_nonneg hT hL.le
  have he : r * twoHopMeanDistance m = T := div_mul_cancel₀ _ hL.ne'
  have hmax : IsGreatest {x | 0 ≤ x ∧ FadingLSIUniformFeasible hm₂ p x} r := by
    refine ⟨⟨hr, (fadingLSIUniformFeasible_iff hm hm₂ hp₀ hp₁ hr).2 he.le⟩, ?_⟩
    rintro x ⟨hx, hfit⟩
    exact (le_div_iff₀ hL).2 ((fadingLSIUniformFeasible_iff hm hm₂ hp₀ hp₁ hx).1 hfit)
  rw [fadingLSIUniformCapacity, hmax.csSup_eq]
  exact he

end UniformTorus

open Lean Elab Command in
run_cmd do
  for n in [``finiteStateServiceRegion_perm, ``fadingLSIServiceRegion_translate,
      ``fadingLSIServiceRegion_turn, ``fadingLSIServiceRegion_matching_support,
      ``fadingService_uniform_of_total, ``fadingUniformDemand_eq_offset, ``fadingMeanDistance_pos,
      ``fadingUniformWork, ``fadingBalanced_shortestLoad, ``fadingUniformOffset_nonneg,
      ``fadingOneHopLinks_connected, ``fadingLSIUniformFeasible_iff,
      ``fadingLSIUniformCapacity_eq_expected] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
