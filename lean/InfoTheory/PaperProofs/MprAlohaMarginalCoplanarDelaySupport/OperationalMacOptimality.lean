import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MiracleAndMacOpt
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalVertexRegion
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSnapshotSequence
import Lean.Util.CollectAxioms

/-! The asymmetric characterization applied to the actual PMF queue kernel and
closed operational stability regions. The stability criteria stand as explicit
inputs to this interface. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The monotone and dominant-system inputs for the operational region. -/
structure MprOperationalBaseCriteria (A : MprArrivalModel) where
  monotone : ∀ {N} (C' C : MprChannel N),
    (∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S)) →
    ∀ p : Fin N → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      mprFixedRegion C' A.law p ⊆ mprFixedRegion C A.law p
  dominant_vertex : ∀ {N} (C : MprChannel N), C.InterferenceMonotone →
    ∀ (S : Finset (Fin N)) (η : ℝ), 0 < η → η < 1 →
      (1 - η) • C.vertex S ∈ mprStableRates C A.law (fun i => if i ∈ S then 1 else 0)

/-- Operational stability criteria used below. The dominant and fluid criteria
are applied to the transition kernel at the given arrival laws. -/
structure MprOperationalStabilityCriteria (A : MprArrivalModel) where
  monotone : ∀ {N} (C' C : MprChannel N),
    (∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S)) →
    ∀ p : Fin N → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      mprFixedRegion C' A.law p ⊆ mprFixedRegion C A.law p
  dominant_vertex : ∀ {N} (C : MprChannel N), C.InterferenceMonotone →
    ∀ (S : Finset (Fin N)) (η : ℝ), 0 < η → η < 1 →
      (1 - η) • C.vertex S ∈ mprStableRates C A.law (fun i => if i ∈ S then 1 else 0)
  fluid : ∀ {N} [NeZero N] (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (lam : Fin N → ℝ) (T : ℝ),
    0 < T → (∀ i, 0 < lam i) →
    (∀ fl : FluidLimitTrajectory (MarginalProfile.ofChannel C hpos hmono) lam T,
      (MarginalProfile.ofChannel C hpos hmono).lyapV (fl.q 0) = 1 →
      (MarginalProfile.ofChannel C hpos hmono).lyapV (fl.q T) = 0) →
    mprStableAt C (A.law lam) (fun _ => 1) (fun _ => ⟨by norm_num, le_rfl⟩)

/-- Instantiate the generic region interface with actual empty-start stability. -/
def mpr_operational_base_input (A : MprArrivalModel) (H : MprOperationalBaseCriteria A) :
    AlohaStabilityInput where
  stabFixed C p := mprFixedRegion C A.law p
  isClosed_stabFixed _ _ := isClosed_closure
  stabUnion C := mprUnionRegion C A.law
  stabUnion_eq _ := rfl
  stabUnion_subset_capacity C :=
    mpr_unionRegion_subset_capacity C A.law
      (fun lam hn i => mpr_productArrivals_integrable_coordinate _ _ (A.integrable lam hn i))
      (fun lam hn i => (mpr_productArrivals_mean_coordinate _ _).trans (A.mean lam hn i))
  monotone_coupling_stab C' C h p hp := H.monotone C' C h p hp
  dominant_vertex_stab C hmono S η hη hη' :=
    subset_closure (H.dominant_vertex C hmono S η hη hη')
  stationary_seq_of_mem C U lam hmem hpos _ :=
    mpr_stationary_seq_of_mem C (A.arrival _) A.integrable A.mean A.nonrare lam U hmem hpos

/-- Operational base input from the original bundle of stability criteria. -/
def mpr_operational_stability_input (A : MprArrivalModel) (H : MprOperationalStabilityCriteria A) :
    AlohaStabilityInput :=
  mpr_operational_base_input A ⟨H.monotone, H.dominant_vertex⟩

/-- Apply the fluid stability criterion to the actual operational queue law. -/
def mpr_operational_fluid_input (A : MprArrivalModel)
    (H : MprOperationalStabilityCriteria A) :
    DaiFluidStabilityInput (mpr_operational_stability_input A H) where
  fluid_stable C hpos hmono lam T hT hLam hdrain :=
    subset_closure ⟨fun i => (hLam i).le, fun _ => ⟨by norm_num, le_rfl⟩,
      H.fluid C hpos hmono lam T hT hLam hdrain⟩

/-- Five equivalent MAC-optimality criteria for the operational MPR model. -/
theorem theorem4_operational_mac_optimality {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (A : MprArrivalModel) (H : MprOperationalStabilityCriteria A)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone) :
    let P := MarginalProfile.ofChannel C hpos hmono
    (Convex ℝ (mprUnionRegion C A.law) ↔ IsPolyhedron (mprUnionRegion C A.law)) ∧
    (IsPolyhedron (mprUnionRegion C A.law) ↔ mprUnionRegion C A.law = C.capacityRegion) ∧
    (mprUnionRegion C A.law = C.capacityRegion ↔
      mprFixedRegion C A.law (fun _ => 1) = C.capacityRegion) ∧
    (mprFixedRegion C A.law (fun _ => 1) = C.capacityRegion ↔ P.CondA ∧ P.CondB) ∧
    ((P.CondA ∧ P.CondB) → C.capacityRegion = P.polytope Finset.univ) :=
  theorem4_mac_optimality hN C (mpr_operational_stability_input A H)
    (mpr_operational_fluid_input A H) hpos hmono

/-- When an operational channel is MAC-optimal, persistent ALOHA is MAC-optimal
for every other reception law with the same marginals. -/
theorem theorem4_operational_all_matching_joint_laws {N : ℕ} (hN : 2 ≤ N)
    (C C' : MprChannel N) (A : MprArrivalModel) (H : MprOperationalStabilityCriteria A)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hmatch : ∀ S i, C'.marginal S i = C.marginal S i)
    (hopt : mprUnionRegion C A.law = C.capacityRegion) :
    mprFixedRegion C' A.law (fun _ => 1) = C.capacityRegion := by
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨hA, hB⟩ := theorem4_necessity hN C (mpr_operational_stability_input A H)
    hpos hmono hopt
  exact theorem4_all_matching_joint_laws C C' (mpr_operational_stability_input A H)
    (mpr_operational_fluid_input A H) hpos hmono hA hB hmatch

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_operational_base_input, ``mpr_operational_stability_input, ``mpr_operational_fluid_input,
      ``theorem4_operational_mac_optimality, ``theorem4_operational_all_matching_joint_laws] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
