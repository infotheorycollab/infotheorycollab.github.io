module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Service
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Dual characterization and attainment for the service region

For fixed demands consider the finite set of load vectors obtained by
assigning one recovery to each object. Strictly separating its convex hull
from the coordinates below the server capacities produces a nonnegative
price. This proves the converse without invoking an LP oracle.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  {G : I → X → ZMod 2} {μ : X → ℝ} {a : I → ℝ}

theorem Serves.scale (h : Serves G μ a) {t : ℝ} (ht : 0 ≤ t) :
    Serves G (t • μ) (t • a) := by
  obtain ⟨f,hf,hz,hr,hc⟩ := h
  refine ⟨fun i R => t * f i R, fun i R => mul_nonneg ht (hf i R),
    fun i R hn => by simp [hz i R hn], fun i => by simp [← mul_sum, hr], ?_⟩
  intro x
  simpa only [Pi.smul_apply, smul_eq_mul, Load, mul_sum, mul_ite, mul_zero] using
    mul_le_mul_of_nonneg_left (hc x) ht

theorem capacity_convex (G : I → X → ZMod 2) (a : I → ℝ) :
    Convex ℝ {μ | Serves G μ a} := by
  intro μ hμ ν hν u v hu hv huv
  have h := (Serves.scale hμ hu).add (Serves.scale hν hv)
  have he : (fun i => (u • a) i + (v • a) i) = a := by
    change u • a + v • a = a
    rw [← add_smul, huv, one_smul]
  rwa [he] at h

theorem demand_convex (G : I → X → ZMod 2) (μ : X → ℝ) :
    Convex ℝ {a | Serves G μ a} := by
  intro a ha b hb u v hu hv huv
  have h := (Serves.scale ha hu).add (Serves.scale hb hv)
  have he : (fun x => (u • μ) x + (v • μ) x) = μ := by
    change u • μ + v • μ = μ
    rw [← add_smul, huv, one_smul]
  rwa [he] at h

theorem separated_price {C : Set (X → ℝ)} (hC : Convex ℝ C) (hc : IsCompact C)
    (hd : Disjoint (Set.Iic μ) C) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ ν ∈ C, ∑ x, w x * μ x < ∑ x, w x * ν x := by
  obtain ⟨f,u,v,hu,huv,hv⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic μ) isClosed_Iic hC hc hd
  let w (x : X) := f (Pi.single x 1)
  have hμ := hu μ (Set.mem_Iic.mpr le_rfl)
  refine ⟨w, ?_, ?_⟩
  · intro x
    by_contra! hneg
    let t := (u - f μ) / (-w x)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hμ.le) (neg_nonneg.mpr hneg.le)
    have hle : μ - t • Pi.single x (1 : ℝ) ∈ Set.Iic μ := by
      change μ - t • Pi.single x (1 : ℝ) ≤ μ
      apply sub_le_self
      intro y
      by_cases he : y = x <;> simp [he, ht]
    have hh := hu _ hle
    rw [map_sub, map_smul, smul_eq_mul] at hh
    have htw : t * w x = -(u - f μ) := by
      unfold t
      field_simp [hneg.ne]
    change f μ - t * w x < u at hh
    linarith
  · intro ν hν
    have hrep (p : X → ℝ) : f p = ∑ x, w x * p x := by
      have hp : p = ∑ x, p x • Pi.single x (1 : ℝ) := by
        ext y
        simp [Pi.single_apply]
      conv_lhs => rw [hp]
      simp [w, mul_comm]
    rw [← hrep, ← hrep]
    exact hμ.trans (huv.trans (hv _ hν))

/-- Feasibility through deterministic assignments of one recovery per object. -/
theorem deterministic_converse (ha : ∀ i, 0 ≤ a i)
    (h : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) →
      ∃ R : I → Finset X, (∀ i, Recover G i (R i)) ∧
        ∑ i, (∑ x ∈ R i, w x) * a i ≤ ∑ x, w x * μ x) : Serves G μ a := by
  classical
  let D := {R : I → Finset X // ∀ i, Recover G i (R i)}
  let L (R : D) (x : X) := ∑ i, cost (R.val i) (a i) x
  let C := convexHull ℝ (Set.range L)
  have hsub : C ⊆ {ν | Serves G ν a} := by
    apply convexHull_min _ (capacity_convex _ _)
    rintro _ ⟨R,rfl⟩
    have hh := Serves.sum univ (fun i => request i (a i))
      (fun i => cost (R.val i) (a i)) fun i _ => serve_one (R.property i) (ha i)
    simpa [L, request] using hh
  by_contra hn
  have hd : Disjoint (Set.Iic μ) C := Set.disjoint_left.mpr fun _ hle hc =>
    hn (Serves.mono (hsub hc) hle)
  obtain ⟨w,hw,hwc⟩ := separated_price (convex_convexHull ℝ (Set.range L))
    ((Set.finite_range L).isCompact_convexHull ℝ) hd
  obtain ⟨R,hr,hle⟩ := h w hw
  have hh := hwc (L ⟨R,hr⟩) (subset_convexHull _ _ ⟨_,rfl⟩)
  apply hh.not_ge
  simp only [L, cost, mul_sum]
  rw [sum_comm]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
  intro i _
  have he : univ.filter (fun x => x ∈ R i) = R i := by ext; simp
  simp only [mul_ite, mul_zero, ← sum_filter, he, sum_mul]

def Dual (G : I → X → ZMod 2) (w : X → ℝ) (p : I → ℝ) : Prop :=
  ∀ i R, Recover G i R → p i ≤ ∑ x ∈ R, w x

theorem Dual.bound {w : X → ℝ} {p : I → ℝ} (hp : Dual G w p)
    (hw : ∀ x, 0 ≤ w x) (ha : Serves G μ a) : ∑ i, p i * a i ≤ ∑ x, w x * μ x := by
  apply price_bound ha univ w p (fun x _ => hw x)
  intro i R hR
  have he : univ.filter (fun x => x ∈ R) = R := by ext; simp
  rw [← sum_filter, he]
  exact hp i R hR

def Recoverable (G : I → X → ZMod 2) := ∀ i, ∃ R, Recover G i R

omit [Fintype I] [DecidableEq X] in
theorem minimum_prices (hg : Recoverable G) (w : X → ℝ) :
    ∃ R : I → Finset X, (∀ i, Recover G i (R i)) ∧ Dual G w (fun i => ∑ x ∈ R i, w x) := by
  classical
  have h (i : I) : ∃ R, Recover G i R ∧ ∀ T, Recover G i T → ∑ x ∈ R, w x ≤ ∑ x ∈ T, w x := by
    obtain ⟨T,hT⟩ := hg i
    obtain ⟨R,hR,hmin⟩ := (univ.filter (Recover G i)).exists_min_image
      (fun U => ∑ x ∈ U, w x) ⟨T, mem_filter.mpr ⟨mem_univ _,hT⟩⟩
    exact ⟨R,(mem_filter.mp hR).2, fun U hu => hmin U (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  choose R hr hmin using h
  exact ⟨R,hr,hmin⟩

theorem lp_duality (hg : Recoverable G) :
    Serves G μ a ↔ (∀ i, 0 ≤ a i) ∧ ∀ w p, (∀ x, 0 ≤ w x) → Dual G w p →
      ∑ i, p i * a i ≤ ∑ x, w x * μ x := by
  refine ⟨fun ha => ⟨ha.nonneg, fun _ _ hw hp => hp.bound hw ha⟩, ?_⟩
  rintro ⟨ha,h⟩
  apply deterministic_converse ha
  intro w hw
  obtain ⟨R,hr,hmin⟩ := minimum_prices hg w
  exact ⟨R,hr,h w _ hw hmin⟩


theorem total_le (ha : Serves G μ a) : ∑ i, a i ≤ ∑ x, μ x := by
  refine cover_cut ha univ univ ?_
  intro i _ R hR
  rw [inter_univ]
  apply nonempty_iff_ne_empty.mpr
  intro he
  have hh := hR i
  simp [he] at hh

theorem compact_region (hg : Recoverable G) (μ : X → ℝ) :
    IsCompact {a | Serves G μ a} := by
  have hsub : {a | Serves G μ a} ⊆ Set.Icc 0 (fun _ => ∑ x, μ x) := by
    intro a ha
    refine ⟨Serves.nonneg ha, fun i => ?_⟩
    exact (single_le_sum (f := a) (fun j _ => Serves.nonneg ha j) (mem_univ i)).trans
      (total_le ha)
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  simp_rw [lp_duality hg, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
    (continuous_apply i)) ?_
  exact isClosed_iInter fun w => isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem total_max (hg : Recoverable G) (hμ : ∀ x, 0 ≤ μ x) :
    ∃ z, IsGreatest (Totals G μ) z := by
  have hn : {a | Serves G μ a}.Nonempty := ⟨0,fun _ _ => 0,fun _ _ => le_rfl,
    fun _ _ _ => rfl, fun _ => by simp, fun x => by simpa [Load] using hμ x⟩
  obtain ⟨a,ha,hm⟩ := (compact_region hg μ).exists_isMaxOn hn
    (f := fun a => ∑ i, a i) (by fun_prop)
  refine ⟨_,⟨a,ha,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact hm hb

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
