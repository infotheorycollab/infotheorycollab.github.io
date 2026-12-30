import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.RingAllToAll
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull

/-! Exact symmetric-traffic gap for the M-collision channel on a star. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (DirectedQuasimetric MultiCommodityFlow quasimetric_necessity)

abbrev StarNode (M : ℕ) := Option (Fin M)

/-- The center chooses at most one target. Each leaf may send to the center. -/
abbrev StarSlot (M : ℕ) := Option (Fin M) × Finset (Fin M)

private def starOut {M : ℕ} : Fin M ↪ StarNode M × StarNode M :=
  ⟨fun i => (none, some i), fun _ _ h => Option.some.inj (congrArg Prod.snd h)⟩

private def starIn {M : ℕ} : Fin M ↪ StarNode M × StarNode M :=
  ⟨fun i => (some i, none), fun _ _ h => Option.some.inj (congrArg Prod.fst h)⟩

/-- The two directed orientations of each star edge. -/
def starLinks (M : ℕ) : Finset (StarNode M × StarNode M) :=
  Finset.univ.map starOut ∪ Finset.univ.map starIn

private theorem mem_starLinks {M : ℕ} (s t : StarNode M) :
    (s,t) ∈ starLinks M ↔ (∃ i, s = none ∧ t = some i) ∨ (∃ i, s = some i ∧ t = none) := by
  unfold starLinks
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact Or.inl ⟨i, congrArg Prod.fst hi.symm, congrArg Prod.snd hi.symm⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact Or.inr ⟨i, congrArg Prod.fst hi.symm, congrArg Prod.snd hi.symm⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem starLink_sum {M : ℕ} (f : (StarNode M × StarNode M) → ℝ) :
    (∑ l ∈ starLinks M, f l) = (∑ i : Fin M, f (none, some i)) + ∑ i : Fin M, f (some i, none) := by
  have hd : Disjoint (Finset.univ.map (starOut (M := M))) (Finset.univ.map starIn) := by
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨j, _, h⟩ := Finset.mem_map.mp h₂
    have hh : (some j : StarNode M) = none := congrArg Prod.fst h
    simp at hh
  rw [starLinks, Finset.sum_union hd, Finset.sum_map, Finset.sum_map] <;> rfl

/-- The M-collision service of a concrete half-duplex slot. The center
hears at most the M leaves, and a leaf only hears the center. -/
noncomputable def starService {M : ℕ} (A : StarSlot M) : (StarNode M × StarNode M) → ℝ
  | (none, some i) => if A.1 = some i ∧ i ∉ A.2 then 1 else 0
  | (some i, none) => if A.1 = none ∧ i ∈ A.2 then 1 else 0
  | _ => 0

/-- Convex hull of all deterministic star-slot services. -/
noncomputable def starServiceRegion (M : ℕ) : Set ((StarNode M × StarNode M) → ℝ) :=
  convexHull ℝ (Set.range starService)

private def starBasicSlot {M : ℕ} : StarNode M → StarSlot M
  | none => (none, Finset.univ)
  | some i => (some i, ∅)

/-- The common demand in both directions on every spoke, and zero elsewhere. -/
def starDemand {M : ℕ} (rate : ℝ) : StarNode M → StarNode M → ℝ
  | none, some _ => rate
  | some _, none => rate
  | _, _ => 0

theorem starDemand_symmetric {M : ℕ} (rate : ℝ) (s t : StarNode M) :
    starDemand rate s t = starDemand rate t s := by cases s <;> cases t <;> rfl

private theorem starDemand_of_mem {M : ℕ} (rate : ℝ) {s t : StarNode M} (h : (s,t) ∈ starLinks M) :
    starDemand rate s t = rate := by
  rcases (mem_starLinks s t).mp h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rfl

private theorem starDemand_of_not_mem {M : ℕ} (rate : ℝ) {s t : StarNode M}
    (h : (s,t) ∉ starLinks M) : starDemand rate s t = 0 := by
  cases s <;> cases t <;> simp [mem_starLinks, starDemand] at h ⊢

private theorem starDemand_sum {M : ℕ} (rate : ℝ) (d : StarNode M → StarNode M → ℝ) :
    (∑ s, ∑ t, starDemand rate s t * d s t) =
      rate * ((∑ i : Fin M, d none (some i)) + ∑ i : Fin M, d (some i) none) := by
  simp [Fintype.sum_option, starDemand, mul_add, Finset.mul_sum]

private noncomputable def starWeightedService {M : ℕ} (out inc : Fin M → ℝ)
    (c : (StarNode M × StarNode M) → ℝ) : ℝ :=
  (∑ i, out i * c (none, some i)) + ∑ i, inc i * c (some i, none)

private noncomputable def starWeightedServiceLinear {M : ℕ} (out inc : Fin M → ℝ) :
    ((StarNode M × StarNode M) → ℝ) →ₗ[ℝ] ℝ where
  toFun := starWeightedService out inc
  map_add' x y := by
    simp only [starWeightedService, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [starWeightedService, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem starWeightedService_slot_le {M : ℕ} (out inc : Fin M → ℝ) {B : ℝ}
    (hinc : ∀ i, 0 ≤ inc i) (hin : (∑ i, inc i) ≤ B) (hout : ∀ i, out i ≤ B)
    (A : StarSlot M) : starWeightedService out inc (starService A) ≤ B := by
  have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ => hinc i).trans hin
  obtain ⟨z, L⟩ := A
  cases z with
  | none =>
    simp [starWeightedService, starService]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
      (fun i _ _ => hinc i)).trans hin
  | some j =>
    simp [starWeightedService, starService]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j ∈ L <;> simp [hj, hout j, hB]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

private theorem starWeightedService_le {M : ℕ} (out inc : Fin M → ℝ) {B : ℝ}
    (hinc : ∀ i, 0 ≤ inc i) (hin : (∑ i, inc i) ≤ B) (hout : ∀ i, out i ≤ B)
    {c : (StarNode M × StarNode M) → ℝ} (hc : c ∈ starServiceRegion M) :
    starWeightedService out inc c ≤ B := by
  apply convexHull_min (t := {z | starWeightedServiceLinear out inc z ≤ B}) _
    (convex_halfSpace_le (starWeightedServiceLinear out inc).isLinear B) hc
  rintro _ ⟨A, rfl⟩
  exact starWeightedService_slot_le out inc hinc hin hout A

/-- The coordinate cut through the center, with independently weighted
outgoing and incoming crossings. -/
noncomputable def starCut (M : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DirectedQuasimetric (StarNode M) where
  dist s t := match s, t with
    | none, some _ => a
    | some _, none => b
    | _, _ => 0
  dist_self s := by cases s <;> rfl
  dist_nonneg s t := by cases s <;> cases t <;> first | exact ha | exact hb | exact le_rfl
  dist_triangle s t u := by
    cases s <;> cases t <;> cases u <;> dsimp <;> linarith

private theorem starCut_symmetric (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (s t : StarNode M) :
    (starCut M a a ha ha).dist s t = (starCut M a a ha ha).dist t s := by
  cases s <;> cases t <;> rfl

/-- Feasibility of the symmetric spoke demand in the node-arc flow model. -/
def StarFeasible (M : ℕ) (rate : ℝ) : Prop :=
  ∃ c ∈ starServiceRegion M, Nonempty (MultiCommodityFlow (starLinks M) c (starDemand rate))

private noncomputable def starDirectEntry {M : ℕ} (rate : ℝ) (s t : StarNode M)
    (l : StarNode M × StarNode M) : ℝ :=
  if l = (s,t) then starDemand rate s t else 0

private theorem starDirectEntry_sum {M : ℕ} (rate : ℝ) (u v : StarNode M) :
    (∑ s, ∑ t, starDirectEntry rate s t (u,v)) = starDemand rate u v := by
  have h (s : StarNode M) :
      (∑ t, starDirectEntry rate s t (u,v)) = if u = s then starDemand rate s v else 0 := by
    by_cases h : u = s <;> simp [starDirectEntry, Prod.mk.injEq, h]
  simp [h]

private theorem star_equal_service_mem (M : ℕ) :
    (fun l => if l ∈ starLinks M then ((M : ℝ) + 1)⁻¹ else 0) ∈ starServiceRegion M := by
  let q : ℝ := ((M : ℝ) + 1)⁻¹
  have hpos : 0 < (M : ℝ) + 1 := by positivity
  have hw : (∑ _ : StarNode M, q) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hpos.ne'
  have hsum := (convex_convexHull ℝ (Set.range (starService (M := M)))).sum_mem
    (w := fun _ : StarNode M => q) (z := fun z => starService (starBasicSlot z))
    (t := Finset.univ) (fun _ _ => inv_nonneg.mpr hpos.le) hw
    (fun z _ => subset_convexHull ℝ _ ⟨starBasicSlot z, rfl⟩)
  have he : (∑ z : StarNode M, q • starService (starBasicSlot z)) =
      fun l => if l ∈ starLinks M then q else 0 := by
    funext l
    obtain ⟨u, v⟩ := l
    cases u <;> cases v <;>
      simp [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        starService, starBasicSlot, mem_starLinks, mul_ite, eq_comm]
  exact he ▸ hsum

/-- The exact symmetric spoke rate in the M-collision star. -/
theorem starFeasible_iff (M : ℕ) (hM : 0 < M) (rate : ℝ) (hrate : 0 ≤ rate) :
    StarFeasible M rate ↔ rate ≤ ((M : ℝ) + 1)⁻¹ := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  constructor
  · rintro ⟨c, hc, ⟨F⟩⟩
    let q := starCut M 1 (M : ℝ)⁻¹ zero_le_one (inv_nonneg.mpr hm.le)
    have h := quasimetric_necessity F q
    rw [starDemand_sum, starLink_sum] at h
    change rate * ((∑ _ : Fin M, (1 : ℝ)) + ∑ _ : Fin M, (M : ℝ)⁻¹) ≤
      starWeightedService (fun _ => 1) (fun _ => (M : ℝ)⁻¹) c at h
    have hin : (∑ _ : Fin M, (M : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm.ne']
    have hout : (∑ _ : Fin M, (1 : ℝ)) = (M : ℝ) := by simp
    have hcap := starWeightedService_le (fun _ => (1 : ℝ)) (fun _ => (M : ℝ)⁻¹)
      (fun _ => inv_nonneg.mpr hm.le) hin.le (fun _ => le_rfl) hc
    rw [hin, hout] at h
    rw [← one_div]
    exact (le_div_iff₀ (by positivity)).mpr (h.trans hcap)
  · intro hrateq
    refine ⟨_, star_equal_service_mem M, ⟨{
      flow := starDirectEntry rate
      flow_nonneg := ?_
      flow_support := ?_
      conservation := ?_
      cap_bound := ?_ }⟩⟩
    · intro s t l
      by_cases hl : l = (s,t)
      · subst l
        cases s <;> cases t <;> simp [starDirectEntry, starDemand, hrate]
      · simp [starDirectEntry, hl]
    · intro s t l hl
      by_cases h : l = (s,t)
      · subst l
        simp [starDirectEntry, starDemand_of_not_mem rate hl]
      · simp [starDirectEntry, h]
    · intro s t v
      have hrow : (∑ u, starDirectEntry rate s t (v,u)) =
          if v = s then starDemand rate s t else 0 := by
        by_cases h : v = s <;> simp [starDirectEntry, Prod.mk.injEq, h]
      have hcol : (∑ u, starDirectEntry rate s t (u,v)) =
          if v = t then starDemand rate s t else 0 := by
        by_cases h : v = t <;> simp [starDirectEntry, Prod.mk.injEq, h]
      rw [hrow, hcol]
    · rintro ⟨u,v⟩ hl
      rw [starDirectEntry_sum, starDemand_of_mem rate hl, if_pos hl]
      exact hrateq

/-- The support function of the actual star schedule hull, evaluated at
the directed link weights of a quasimetric. -/
noncomputable def starMetricSupport (M : ℕ) (d : DirectedQuasimetric (StarNode M)) : ℝ :=
  sSup ((fun c => ∑ l ∈ starLinks M, d.dist l.1 l.2 * c l) '' starServiceRegion M)

/-- For a symmetric distance, the all-in schedule maximizes weighted
service, attaining the sum of the center-to-leaf distances. -/
theorem starMetricSupport_symmetric (M : ℕ) (d : DirectedQuasimetric (StarNode M))
    (hsym : ∀ s t, d.dist s t = d.dist t s) :
    starMetricSupport M d = ∑ i : Fin M, d.dist none (some i) := by
  have hsymSum : (∑ i : Fin M, d.dist (some i) none) = ∑ i : Fin M, d.dist none (some i) :=
    Finset.sum_congr rfl fun i _ => hsym (some i) none
  let c := starService (starBasicSlot (none : StarNode M))
  have hc : c ∈ starServiceRegion M :=
    subset_convexHull ℝ _ ⟨starBasicSlot (none : StarNode M), rfl⟩
  have hval : (∑ l ∈ starLinks M, d.dist l.1 l.2 * c l) = ∑ i : Fin M, d.dist none (some i) := by
    rw [starLink_sum, ← hsymSum]
    simp [c, starService, starBasicSlot]
  have hG : IsGreatest
      ((fun c => ∑ l ∈ starLinks M, d.dist l.1 l.2 * c l) '' starServiceRegion M)
      (∑ i : Fin M, d.dist none (some i)) := by
    refine ⟨⟨c, hc, hval⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩
    change (∑ l ∈ starLinks M, d.dist l.1 l.2 * c' l) ≤ _
    rw [starLink_sum]
    exact starWeightedService_le (fun i => d.dist none (some i)) (fun i => d.dist (some i) none)
      (fun i => d.dist_nonneg (some i) none) hsymSum.le
      (fun i => Finset.single_le_sum (f := fun j => d.dist none (some j))
        (fun j _ => d.dist_nonneg none (some j)) (Finset.mem_univ i)) hc'
  exact hG.csSup_eq

/-- Feasibility in the outer region given by all symmetric pseudometric
support inequalities. -/
def StarSymmetricOuter (M : ℕ) (rate : ℝ) : Prop :=
  ∀ d : DirectedQuasimetric (StarNode M), (∀ s t, d.dist s t = d.dist t s) →
    (∑ s, ∑ t, starDemand rate s t * d.dist s t) ≤ starMetricSupport M d

/-- The symmetric-distance outer bound permits precisely spoke rates at
most one half. -/
theorem starSymmetricOuter_iff (M : ℕ) (hM : 0 < M) (rate : ℝ) :
    StarSymmetricOuter M rate ↔ rate ≤ 1 / 2 := by
  constructor
  · intro h
    let d := starCut M 1 1 zero_le_one zero_le_one
    have hd := starCut_symmetric M 1 zero_le_one
    have hcut := h d hd
    rw [starDemand_sum, starMetricSupport_symmetric M d hd] at hcut
    have hsum : (∑ _ : Fin M, (1 : ℝ)) = (M : ℝ) := by simp
    change rate * ((∑ _ : Fin M, (1 : ℝ)) + ∑ _ : Fin M, (1 : ℝ)) ≤ ∑ _ : Fin M, (1 : ℝ) at hcut
    rw [hsum] at hcut
    have h' : (2*rate) * (M : ℝ) ≤ 1 * (M : ℝ) := by nlinarith
    have h'' := le_of_mul_le_mul_right h' (Nat.cast_pos.mpr hM)
    linarith
  · intro hrate d hsym
    rw [starDemand_sum, starMetricSupport_symmetric M d hsym]
    have hsymSum : (∑ i : Fin M, d.dist (some i) none) = ∑ i : Fin M, d.dist none (some i) :=
      Finset.sum_congr rfl fun i _ => hsym (some i) none
    rw [hsymSum]
    have hS : 0 ≤ ∑ i : Fin M, d.dist none (some i) :=
      Finset.sum_nonneg fun i _ => d.dist_nonneg none (some i)
    have h := mul_le_mul_of_nonneg_right hrate hS
    nlinarith

/-- The true threshold is positive, the symmetric threshold is strictly
larger for M≥2, and their ratio is exactly (M+1)/2. -/
theorem symmetricStar_gap (M : ℕ) (hM : 2 ≤ M) :
    0 < ((M : ℝ) + 1)⁻¹ ∧ ((M : ℝ) + 1)⁻¹ < 1 / 2 ∧
      (1 / 2 : ℝ) / ((M : ℝ) + 1)⁻¹ = ((M : ℝ) + 1) / 2 := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) + 1 := by positivity
  refine ⟨inv_pos.mpr hp, ?_, ?_⟩
  · rw [← one_div]
    exact (div_lt_iff₀ hp).mpr (by linarith)
  · field_simp [hp.ne']

open Lean Elab Command in
run_cmd do
  for n in [``starDemand_symmetric, ``starFeasible_iff, ``starMetricSupport_symmetric,
      ``starSymmetricOuter_iff, ``symmetricStar_gap] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
