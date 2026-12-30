import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CycleParity
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.RingAllToAll
import Mathlib.Analysis.Convex.Topology

/-! Reversal invariance and symmetric quasimetric support tests. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (DirectedQuasimetric MultiCommodityFlow)

variable {V : Type*}

/-- Arithmetic symmetrization of a directed quasimetric. -/
noncomputable def symmetrizeQuasimetric (d : DirectedQuasimetric V) : DirectedQuasimetric V where
  dist s t := (d.dist s t + d.dist t s) / 2
  dist_self s := by simp only [d.dist_self, add_zero, zero_div]
  dist_nonneg s t := by positivity [d.dist_nonneg s t, d.dist_nonneg t s]
  dist_triangle s t u := by linarith [d.dist_triangle s t u, d.dist_triangle u t s]

theorem symmetrizeQuasimetric_symmetric (d : DirectedQuasimetric V) (s t : V) :
    (symmetrizeQuasimetric d).dist s t = (symmetrizeQuasimetric d).dist t s := by
  simp only [symmetrizeQuasimetric, add_comm]

/-- The service vector after reversing every directed link. -/
def reverseService (c : V × V → ℝ) (l : V × V) : ℝ := c (l.2, l.1)

private def reverseServiceLinear : (V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) where
  toFun := reverseService
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V]

/-- Total distance-weighted work of the demand. -/
noncomputable def quasimetricWork (demand : V → V → ℝ) (d : DirectedQuasimetric V) : ℝ :=
  ∑ s, ∑ t, demand s t * d.dist s t

theorem symmetrizeQuasimetric_work (demand : V → V → ℝ)
    (hsym : ∀ s t, demand s t = demand t s) (d : DirectedQuasimetric V) :
    quasimetricWork demand (symmetrizeQuasimetric d) = quasimetricWork demand d := by
  have hswap : (∑ s, ∑ t, demand s t * d.dist t s) = ∑ s, ∑ t, demand s t * d.dist s t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hsym t s]
  calc
    _ = ((∑ s, ∑ t, demand s t * d.dist s t) +
        (∑ s, ∑ t, demand s t * d.dist t s)) / 2 := by
      unfold quasimetricWork
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by simp only [symmetrizeQuasimetric]; ring
    _ = _ := by rw [hswap, quasimetricWork]; ring

/-- Distance-weighted service of a given schedule vector. -/
noncomputable def quasimetricService (L : Finset (V × V)) (d : DirectedQuasimetric V)
    (c : V × V → ℝ) : ℝ :=
  ∑ l ∈ L, d.dist l.1 l.2 * c l

/-- The schedule support function evaluated at the link distances. -/
noncomputable def quasimetricSupport (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (d : DirectedQuasimetric V) : ℝ :=
  sSup (quasimetricService L d '' R)

omit [Fintype V] in
private theorem quasimetricService_symmetrize (L : Finset (V × V))
    (hL : ∀ l : V × V, l ∈ L → (l.2,l.1) ∈ L)
    (d : DirectedQuasimetric V) (c : V × V → ℝ) :
    quasimetricService L (symmetrizeQuasimetric d) c =
      (quasimetricService L d c + quasimetricService L d (reverseService c)) / 2 := by
  have hswap : (∑ l ∈ L, d.dist l.2 l.1 * c l) = quasimetricService L d (reverseService c) := by
    unfold quasimetricService
    refine Finset.sum_equiv (Equiv.prodComm V V) (fun l => ⟨hL l, ?_⟩) ?_
    · intro hl
      exact hL (l.2,l.1) hl
    · intro l _
      rfl
  unfold quasimetricService at *
  rw [← hswap, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by simp only [symmetrizeQuasimetric]; ring

/-- On a reversal-invariant schedule region, symmetrizing distances cannot
raise the corresponding weighted-service support. -/
theorem quasimetricSupport_symmetrize_le (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (hL : ∀ l : V × V, l ∈ L → (l.2,l.1) ∈ L)
    (hrev : ∀ c ∈ R, reverseService c ∈ R) (hR : IsCompact R) (hne : R.Nonempty)
    (d : DirectedQuasimetric V) :
    quasimetricSupport L R (symmetrizeQuasimetric d) ≤ quasimetricSupport L R d := by
  have hcontinuous : Continuous (quasimetricService L d) :=
    continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  have hbdd : BddAbove (quasimetricService L d '' R) := (hR.image hcontinuous).bddAbove
  change sSup (quasimetricService L (symmetrizeQuasimetric d) '' R) ≤ quasimetricSupport L R d
  apply csSup_le (hne.image (quasimetricService L (symmetrizeQuasimetric d)))
  rintro x ⟨c, hc, rfl⟩
  have h₁ : quasimetricService L d c ≤ quasimetricSupport L R d :=
    le_csSup hbdd (Set.mem_image_of_mem (quasimetricService L d) hc)
  have h₂ : quasimetricService L d (reverseService c) ≤ quasimetricSupport L R d :=
    le_csSup hbdd (Set.mem_image_of_mem (quasimetricService L d) (hrev c hc))
  rw [quasimetricService_symmetrize L hL]
  linarith

/-- Passing every directed quasimetric support test. -/
def PassesDirectedMetricTests (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) : Prop :=
  ∀ d : DirectedQuasimetric V, quasimetricWork demand d ≤ quasimetricSupport L R d

/-- Passing the same tests restricted to symmetric pseudometrics. -/
def PassesSymmetricMetricTests (L : Finset (V × V)) (R : Set (V × V → ℝ))
    (demand : V → V → ℝ) : Prop :=
  ∀ d : DirectedQuasimetric V, (∀ s t, d.dist s t = d.dist t s) →
    quasimetricWork demand d ≤ quasimetricSupport L R d

/-- Symmetric demand and reversal-invariant service make symmetric
pseudometrics sufficient to detect every directed support violation. -/
theorem directedMetricTests_iff_symmetricMetricTests (L : Finset (V × V))
    (R : Set (V × V → ℝ)) (demand : V → V → ℝ)
    (hL : ∀ l : V × V, l ∈ L → (l.2,l.1) ∈ L)
    (hsym : ∀ s t, demand s t = demand t s)
    (hrev : ∀ c ∈ R, reverseService c ∈ R) (hR : IsCompact R) (hne : R.Nonempty) :
    PassesDirectedMetricTests L R demand ↔ PassesSymmetricMetricTests L R demand := by
  constructor
  · intro h d _
    exact h d
  · intro h d
    have hs := h (symmetrizeQuasimetric d) (symmetrizeQuasimetric_symmetric d)
    rw [symmetrizeQuasimetric_work demand hsym d] at hs
    exact hs.trans (quasimetricSupport_symmetrize_le L R hL hrev hR hne d)

/-- The capacity statement follows from directed quasimetric duality,
with no additional separation assumption about symmetric distances. -/
theorem feasible_iff_symmetricMetricTests_of_directed_duality [DecidableEq V]
    (L : Finset (V × V)) (R : Set (V × V → ℝ)) (demand : V → V → ℝ)
    (hL : ∀ l : V × V, l ∈ L → (l.2,l.1) ∈ L)
    (hsym : ∀ s t, demand s t = demand t s)
    (hrev : ∀ c ∈ R, reverseService c ∈ R) (hR : IsCompact R) (hne : R.Nonempty)
    (hdual : (∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand)) ↔
      PassesDirectedMetricTests L R demand) :
    (∃ c ∈ R, Nonempty (MultiCommodityFlow L c demand)) ↔
      PassesSymmetricMetricTests L R demand :=
  hdual.trans (directedMetricTests_iff_symmetricMetricTests L R demand hL hsym hrev hR hne)

section Collision

variable [DecidableEq V] {G : SimpleGraph V}

/-- Reversing an oriented matching swaps its receiver and transmitter sets. -/
def OrientedMatching.reverse (S : OrientedMatching G) : OrientedMatching G where
  senders := S.receivers
  receivers := S.senders
  disjoint := S.disjoint.symm
  partner := S.partner.symm
  adjacent r := by
    have h := (S.adjacent (S.partner.symm r)).symm
    rw [S.partner.apply_symm_apply] at h
    exact h

/-- C₁ permits the reverse of every collision-free matching. -/
theorem OrientedMatching.reverse_collisionFree (S : OrientedMatching G) (hS : S.CollisionFree) :
    S.reverse.CollisionFree := by
  intro r s hrs
  change {x // x ∈ S.receivers} at r
  change {x // x ∈ S.senders} at s
  change S.partner.symm r = s
  apply S.partner.injective
  rw [S.partner.apply_symm_apply]
  exact (hS s r hrs.symm).symm

/-- The binary service vector of a collision-free oriented matching. -/
noncomputable def OrientedMatching.linkService (S : OrientedMatching G) (l : V × V) : ℝ := by
  classical
  exact if ∃ hs : l.1 ∈ S.senders, (S.partner ⟨l.1, hs⟩).val = l.2 then 1 else 0

theorem OrientedMatching.linkService_reverse (S : OrientedMatching G) :
    S.reverse.linkService = reverseService S.linkService := by
  classical
  funext l
  obtain ⟨u, v⟩ := l
  have h : (∃ hr : u ∈ S.receivers, (S.partner.symm ⟨u, hr⟩).val = v) ↔
      ∃ hs : v ∈ S.senders, (S.partner ⟨v, hs⟩).val = u := by
    constructor
    · rintro ⟨hr, h⟩
      have hs : v ∈ S.senders := h ▸ (S.partner.symm ⟨u, hr⟩).property
      have he : S.partner.symm ⟨u, hr⟩ = ⟨v, hs⟩ := Subtype.ext h
      have hr' : S.partner ⟨v, hs⟩ = ⟨u, hr⟩ := by rw [← he, S.partner.apply_symm_apply]
      exact ⟨hs, congrArg (fun x : {x // x ∈ S.receivers} => x.val) hr'⟩
    · rintro ⟨hs, h⟩
      have hr : u ∈ S.receivers := h ▸ (S.partner ⟨v, hs⟩).property
      have he : S.partner ⟨v, hs⟩ = ⟨u, hr⟩ := Subtype.ext h
      have hs' : S.partner.symm ⟨u, hr⟩ = ⟨v, hs⟩ := by rw [← he, S.partner.symm_apply_apply]
      exact ⟨hr, congrArg (fun x : {x // x ∈ S.senders} => x.val) hs'⟩
  simp only [OrientedMatching.linkService, OrientedMatching.reverse, reverseService]
  exact if_congr h rfl rfl

/-- Single-slot C₁ rates, in the normal form retaining successful links. -/
noncomputable def collisionMatchingServices (G : SimpleGraph V) : Set (V × V → ℝ) :=
  Set.range (fun S : {S : OrientedMatching G // S.CollisionFree} => S.val.linkService)

theorem collisionMatchingServices_reverse (G : SimpleGraph V) {c : V × V → ℝ}
    (hc : c ∈ collisionMatchingServices G) : reverseService c ∈ collisionMatchingServices G := by
  obtain ⟨⟨S, hS⟩, rfl⟩ := hc
  exact ⟨⟨S.reverse, S.reverse_collisionFree hS⟩, S.linkService_reverse⟩

/-- Reversal also preserves the C₁ time-sharing schedule region. -/
theorem collisionMatchingRegion_reverse (G : SimpleGraph V) {c : V × V → ℝ}
    (hc : c ∈ convexHull ℝ (collisionMatchingServices G)) :
    reverseService c ∈ convexHull ℝ (collisionMatchingServices G) := by
  let T := collisionMatchingServices G
  have h : reverseService c ∈ reverseServiceLinear '' convexHull ℝ T := ⟨c, hc, rfl⟩
  rw [reverseServiceLinear.image_convexHull] at h
  apply convexHull_mono _ h
  rintro _ ⟨z, hz, rfl⟩
  exact collisionMatchingServices_reverse G hz

theorem collisionMatchingRegion_compact (G : SimpleGraph V) :
    IsCompact (convexHull ℝ (collisionMatchingServices G)) := by
  classical
  let codes : Set (V × V → ℝ) := Set.range (fun b : V × V → Bool => fun l => if b l then 1 else 0)
  have hfinite : codes.Finite := Set.finite_range _
  have hsub : collisionMatchingServices G ⊆ codes := by
    rintro _ ⟨⟨S, _⟩, rfl⟩
    refine ⟨fun l => decide (∃ hs : l.1 ∈ S.senders, (S.partner ⟨l.1, hs⟩).val = l.2), ?_⟩
    funext l
    simp [OrientedMatching.linkService]
  exact (hfinite.subset hsub).isCompact_convexHull ℝ

theorem collisionMatchingRegion_nonempty (G : SimpleGraph V) :
    (convexHull ℝ (collisionMatchingServices G)).Nonempty := by
  let S : OrientedMatching G := {
    senders := ∅
    receivers := ∅
    disjoint := by simp
    partner := Equiv.refl _
    adjacent := fun s => (Finset.notMem_empty s.val s.property).elim }
  have hS : S.CollisionFree := by
    intro s _ _
    have hs : s.val ∈ (∅ : Finset V) := s.property
    exact (Finset.notMem_empty _ hs).elim
  exact ⟨S.linkService, subset_convexHull ℝ _ ⟨⟨S, hS⟩, rfl⟩⟩

end Collision

open Lean Elab Command in
run_cmd do
  for n in [``symmetrizeQuasimetric_symmetric, ``symmetrizeQuasimetric_work,
      ``quasimetricSupport_symmetrize_le, ``directedMetricTests_iff_symmetricMetricTests,
      ``feasible_iff_symmetricMetricTests_of_directed_duality,
      ``OrientedMatching.reverse_collisionFree, ``OrientedMatching.linkService_reverse,
      ``collisionMatchingRegion_reverse, ``collisionMatchingRegion_compact,
      ``collisionMatchingRegion_nonempty] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
