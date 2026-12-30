import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FiniteHullPolyhedron
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ConvexityAndSync
import Lean.Util.CollectAxioms

/-! Capacity and convexity of the closure of actual empty-start stable MPR queues. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Operational stability gives membership in the scheduler's capacity region. -/
theorem mpr_stableRates_subset_capacity {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (hIntegrable : ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) (arrivalFamily lam).toMeasure)
    (hMean : ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ i, (∫ a, (a i : ℝ) ∂(arrivalFamily lam).toMeasure) = lam i)
    (p : Fin N → ℝ) :
    mprStableRates C arrivalFamily p ⊆ C.capacityRegion := by
  rintro lam ⟨hn, hp, hstable⟩
  obtain ⟨π, hInv⟩ := mpr_stableAt_has_invariant C (arrivalFamily lam) p hp hstable
  obtain ⟨w, hw, hsum, hflow⟩ :=
    mpr_invariant_flow_balance C (arrivalFamily lam) π p hp hInv (hIntegrable lam hn)
  exact mpr_rate_mem_capacity C w hw hsum lam fun i => (hMean lam hn i).symm.trans (hflow i)

/-- Taking the union over access probabilities preserves the operational capacity bound. -/
theorem mpr_unionRegion_subset_capacity {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (hIntegrable : ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) (arrivalFamily lam).toMeasure)
    (hMean : ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ i, (∫ a, (a i : ℝ) ∂(arrivalFamily lam).toMeasure) = lam i) :
    mprUnionRegion C arrivalFamily ⊆ C.capacityRegion := by
  rw [mpr_unionRegion_eq_stableRates]
  refine closure_minimal (Set.iUnion_subset fun p =>
    mpr_stableRates_subset_capacity C arrivalFamily hIntegrable hMean p) ?_
  exact ((Set.finite_range C.vertex).isCompact_convexHull ℝ).isClosed

/-- The complete three-way equivalence, once the dominant-system stability
criterion has put all scaled scheduler vertices in the operational region. -/
theorem theorem3_part1_operational {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (hIntegrable : ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) (arrivalFamily lam).toMeasure)
    (hMean : ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ i, (∫ a, (a i : ℝ) ∂(arrivalFamily lam).toMeasure) = lam i)
    (hDominant : ∀ (S : Finset (Fin N)) (η : ℝ), 0 < η → η < 1 →
      (1 - η) • C.vertex S ∈ mprStableRates C arrivalFamily (fun i => if i ∈ S then 1 else 0)) :
    convexHull ℝ (mprUnionRegion C arrivalFamily) = C.capacityRegion ∧
      (Convex ℝ (mprUnionRegion C arrivalFamily) ↔
        IsPolyhedron (mprUnionRegion C arrivalFamily)) ∧
      (IsPolyhedron (mprUnionRegion C arrivalFamily) ↔
        mprUnionRegion C arrivalFamily = C.capacityRegion) := by
  have hsub := mpr_unionRegion_subset_capacity C arrivalFamily hIntegrable hMean
  have hvertex (S : Finset (Fin N)) : C.vertex S ∈ mprUnionRegion C arrivalFamily := by
    let η := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)
    have hη : Tendsto η atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hconv : Tendsto (fun n => (1 - η n) • C.vertex S) atTop (𝓝 (C.vertex S)) := by
      simpa only [sub_zero, one_smul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hη).smul_const (C.vertex S)
    apply isClosed_closure.mem_of_tendsto hconv
    refine Eventually.of_forall fun n => ?_
    let p (i : Fin N) : ℝ := if i ∈ S then 1 else 0
    have hp (i : Fin N) : p i ∈ Set.Icc 0 1 := by
      dsimp [p]
      split <;> constructor <;> norm_num
    have hη' : η n < 1 := by
      dsimp [η]
      exact (div_lt_one (by positivity)).2 (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    exact mpr_fixedRegion_subset_union C arrivalFamily p hp
      (subset_closure (hDominant S (η n) (by positivity) hη'))
  have hHull : convexHull ℝ (mprUnionRegion C arrivalFamily) = C.capacityRegion := by
    apply Set.Subset.antisymm
    · exact (convexHull_mono hsub).trans (convex_capacityRegion C).convexHull_eq.le
    · exact convexHull_mono (Set.range_subset_iff.mpr hvertex)
  have hConv : Convex ℝ (mprUnionRegion C arrivalFamily) ↔
      mprUnionRegion C arrivalFamily = C.capacityRegion := by
    constructor
    · intro hc
      rwa [hc.convexHull_eq] at hHull
    · intro h
      rw [h]
      exact convex_capacityRegion C
  have hPoly : IsPolyhedron (mprUnionRegion C arrivalFamily) ↔
      mprUnionRegion C arrivalFamily = C.capacityRegion := by
    constructor
    · exact fun hp => hConv.mp (isPolyhedron_convex hp)
    · intro h
      rw [h]
      exact isPolyhedron_convexHull_finite (Set.finite_range C.vertex)
  exact ⟨hHull, hConv.trans hPoly.symm, hPoly⟩

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_stableRates_subset_capacity, ``mpr_unionRegion_subset_capacity,
      ``theorem3_part1_operational] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
