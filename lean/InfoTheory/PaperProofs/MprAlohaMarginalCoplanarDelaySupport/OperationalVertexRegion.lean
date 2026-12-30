import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalRegionBounds
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalVertexStability
import Lean.Util.CollectAxioms

/-! The operational scheduler-vertex and region comparison for Theorem 3. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Rate-indexed independent integer arrival laws. -/
structure MprArrivalModel where
  arrival : ∀ N, (Fin N → ℝ) → Fin N → PMF ℕ
  integrable : ∀ {N} (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
    ∀ i, Integrable (fun n : ℕ => (n : ℝ)) (arrival N lam i).toMeasure
  mean : ∀ {N} (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
    ∀ i, (∫ n : ℕ, (n : ℝ) ∂(arrival N lam i).toMeasure) = lam i
  nonrare : ∀ {N} (lams : ℕ → Fin N → ℝ) (lam : Fin N → ℝ) (i : Fin N),
    (∀ n j, 0 ≤ lams n j) → Tendsto lams atTop (𝓝 lam) → 0 < lam i →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ (arrival N (lams n) i).toMeasure.real {a | 0 < a}

/-- One-slot arrival law at the specified rates. -/
def MprArrivalModel.law (A : MprArrivalModel) {N : ℕ}
    (lam : Fin N → ℝ) : PMF (Fin N → ℕ) :=
  mprProductArrivals (A.arrival N lam)

/-- The additional arrival hypotheses assumed in the MAC-optimality section. -/
structure MprFiniteSecondArrivalModel extends MprArrivalModel where
  second : ∀ {N} (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
    ∀ i, MemLp (fun a : ℕ => (a : ℝ)) 2 (arrival N lam i).toMeasure
  no_arrival : ∀ {N} (lam : Fin N → ℝ), (∀ i, 0 ≤ lam i) →
    ∀ i, 0 ∈ (arrival N lam i).support

theorem mpr_productArrivals_zero_support {N : ℕ} (A : Fin N → PMF ℕ)
    (hzero : ∀ i, 0 ∈ (A i).support) : 0 ∈ (mprProductArrivals A).support := by
  have he : {a : Fin N → ℕ | ∀ i ∈ (Finset.univ : Finset (Fin N)), a i ∈ ({0} : Set ℕ)} = {0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_implies, Set.mem_singleton_iff]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have h := mpr_productArrivals_event_mass A Finset.univ (fun _ => ({0} : Set ℕ))
  rw [he] at h
  have hp : 0 < ∏ i : Fin N, (A i).toMeasure.real {0} := by
    apply Finset.prod_pos
    intro i _
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (hzero i)) ((A i).apply_ne_top 0)
  rw [← h, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] at hp
  exact (PMF.mem_support_iff _ _).2 fun hz => by simp [hz] at hp

/-- Strictly scaled scheduler vertices are actual stable rates at their
deterministic subset access, including vertices with zero coordinates. -/
theorem mpr_operational_vertex_stable_of_foster (A : MprFiniteSecondArrivalModel)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence)
    {N : ℕ} (C : MprChannel N) (hmono : C.InterferenceMonotone)
    (U : Finset (Fin N)) (η : ℝ) (hη : 0 < η) (hη' : η < 1) :
    (1 - η) • C.vertex U ∈ mprStableRates C A.toMprArrivalModel.law
      (fun i => if i ∈ U then 1 else 0) := by
  let lam : Fin N → ℝ := (1 - η) • C.vertex U
  have hlam (i : Fin N) : 0 ≤ lam i :=
    mul_nonneg (sub_nonneg.mpr hη'.le) (C.vertex_nonneg U i)
  refine ⟨hlam, mprVertexAccess_valid U, ?_⟩
  by_cases hN : N = 0
  · subst N
    have heq (a b : Fin 0 → ℕ) : a = b := funext fun i => Fin.elim0 i
    refine ⟨PMF.pure 0, fun q => ?_⟩
    have hq : q = 0 := heq q 0
    subst q
    have hmass (P : PMF (Fin 0 → ℕ)) : P 0 = 1 := by
      rw [← P.tsum_coe, tsum_eq_single 0]
      intro a ha
      exact False.elim (ha (heq a 0))
    simp only [hmass]
    exact tendsto_const_nhds
  · letI : NeZero N := ⟨hN⟩
    have hA (i : Fin N) : MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2
        (A.toMprArrivalModel.law lam).toMeasure :=
      (A.second lam hlam i).comp_measurePreserving
        ⟨measurable_pi_apply i, mpr_productArrivals_measure_coordinate (A.arrival N lam) i⟩
    exact mpr_scaled_vertex_stable C hmono (A.toMprArrivalModel.law lam)
      (mpr_productArrivals_zero_support _ (A.no_arrival lam hlam)) U η hη hη' hA
      (fun i => (mpr_productArrivals_mean_coordinate _ _).trans (A.mean lam hlam i))
      hFoster hConverge

/-- The actual finite-second-moment arrival model satisfies the general
three-way equivalence and the scheduler convex-hull identity. -/
theorem theorem3_part1_actual {N : ℕ} (C : MprChannel N) (hmono : C.InterferenceMonotone)
    (A : MprFiniteSecondArrivalModel) (hFoster : MprStateDependentFoster)
    (hConverge : MprCountableAperiodicConvergence) :
    let Z := A.toMprArrivalModel.law (N := N)
    convexHull ℝ (mprUnionRegion C Z) = C.capacityRegion ∧
      (Convex ℝ (mprUnionRegion C Z) ↔ IsPolyhedron (mprUnionRegion C Z)) ∧
      (IsPolyhedron (mprUnionRegion C Z) ↔ mprUnionRegion C Z = C.capacityRegion) :=
  theorem3_part1_operational C A.toMprArrivalModel.law
    (fun lam hn i => mpr_productArrivals_integrable_coordinate _ _ (A.integrable lam hn i))
    (fun lam hn i => (mpr_productArrivals_mean_coordinate _ _).trans (A.mean lam hn i))
    (mpr_operational_vertex_stable_of_foster A hFoster hConverge C hmono)

open Lean Elab Command in
run_cmd do
  for n in #[``MprArrivalModel.law, ``mpr_productArrivals_zero_support, ``mpr_operational_vertex_stable_of_foster,
      ``theorem3_part1_actual] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
