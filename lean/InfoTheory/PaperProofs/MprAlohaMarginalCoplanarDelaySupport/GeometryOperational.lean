import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryAndDimension
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalStrictInterior
import Lean.Util.CollectAxioms

/-! The geometric conditions characterize the actual ALOHA stability regions. -/

open Set

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem marginal_profile_eq_of_active {N : ℕ} (P Q : MarginalProfile N)
    (h : ∀ S : Finset (Fin N), ∀ i ∈ S, P.q S i = Q.q S i) : P = Q := by
  classical
  have he : P.q = Q.q := by
    funext S i
    by_cases hi : i ∈ S
    · exact h S i hi
    · rw [P.zero_of_not_mem _ _ hi, Q.zero_of_not_mem _ _ hi]
  cases P
  cases Q
  cases he
  rfl

/-- A strictly positive interference-monotone channel is operationally
MAC-optimal exactly when its active marginals belong to the verified variety. -/
theorem theorem5_actual_variety {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (A : MprFiniteSecondArrivalModel) (hpos : C.StrictlyPositiveMarginals)
    (hmono : C.InterferenceMonotone) (hClass : MprCountableClassLimitInput)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence) :
    mprUnionRegion C A.toMprArrivalModel.law = C.capacityRegion ↔
      (fun z : MarginalCoord N => C.marginal z.val.1 z.val.2) ∈ V_N_set N := by
  let P := MarginalProfile.ofChannel C hpos hmono
  obtain ⟨_, _, hFixed, hConditions, _⟩ := theorem4_actual hN C A hpos hmono hClass hFoster hConverge
  rw [hFixed, hConditions]
  change P.CondA ∧ P.CondB ↔ ∃ Q : MarginalProfile N, Q.CondA ∧ Q.CondB ∧
    ∀ z : MarginalCoord N, P.q z.val.1 z.val.2 = Q.q z.val.1 z.val.2
  constructor
  · exact fun h => ⟨P, h.1, h.2, fun _ => rfl⟩
  · rintro ⟨Q, hA, hB, he⟩
    have hPQ := marginal_profile_eq_of_active P Q (fun S i hi => he ⟨(S, i), hi⟩)
    simpa only [hPQ] using (show Q.CondA ∧ Q.CondB from ⟨hA, hB⟩)

/-- For a symmetric channel the exact harmonic progression is equivalent
to persistent MAC-optimality and to union MAC-optimality. -/
theorem theorem5_actual_symmetric {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (A : MprFiniteSecondArrivalModel) (hpos : C.StrictlyPositiveMarginals)
    (hmono : C.InterferenceMonotone) (c : ℕ → ℝ)
    (hsym : IsSymmetricProfile (MarginalProfile.ofChannel C hpos hmono) c)
    (hClass : MprCountableClassLimitInput) (hFoster : MprStateDependentFoster)
    (hConverge : MprCountableAperiodicConvergence) :
    (mprUnionRegion C A.toMprArrivalModel.law = C.capacityRegion ↔
      mprFixedRegion C A.toMprArrivalModel.law (fun _ => 1) = C.capacityRegion) ∧
    (mprFixedRegion C A.toMprArrivalModel.law (fun _ => 1) = C.capacityRegion ↔
      ∃ α ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k → k ≤ N →
        c k = c 1 / (1 + ((k : ℝ) - 1) * α)) := by
  obtain ⟨_, _, hFixed, hConditions, _⟩ := theorem4_actual hN C A hpos hmono hClass hFoster hConverge
  exact ⟨hFixed, hConditions.trans (theorem5_part1_symmetric hN _ c hsym)⟩

/-- The perturbed orthogonal three-user marginals fail operational MAC-optimality. -/
theorem theorem5_actual_perturbed_orthogonal (C : MprChannel 3)
    (A : MprFiniteSecondArrivalModel) (hpos : C.StrictlyPositiveMarginals)
    (hmono : C.InterferenceMonotone) (c : ℕ → ℝ)
    (hsym : IsSymmetricProfile (MarginalProfile.ofChannel C hpos hmono) c)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hc1 : c 1 = 1) (hc2 : c 2 = 1 - η) (hc3 : c 3 = 1 - η)
    (hClass : MprCountableClassLimitInput) (hFoster : MprStateDependentFoster)
    (hConverge : MprCountableAperiodicConvergence) :
    mprUnionRegion C A.toMprArrivalModel.law ≠ C.capacityRegion := by
  intro h
  obtain ⟨hFixed, hHarmonic⟩ := theorem5_actual_symmetric (by decide : 2 ≤ 3) C A hpos hmono c hsym
    hClass hFoster hConverge
  obtain ⟨α, hα, hprog⟩ := hHarmonic.mp (hFixed.mp h)
  apply theorem5_part1_perturbed_orthogonal_fails hη0 hη1
  refine ⟨α, hα, ?_, ?_, ?_⟩
  · simpa only [hc1, Nat.cast_one] using hprog 1 (by decide) (by decide)
  · simpa only [hc1, hc2, Nat.cast_ofNat] using hprog 2 (by decide) (by decide)
  · simpa only [hc1, hc3, Nat.cast_ofNat] using hprog 3 (by decide) (by decide)

open Lean Elab Command in
run_cmd do
  for n in [``theorem5_actual_variety, ``theorem5_actual_symmetric, ``theorem5_actual_perturbed_orthogonal] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
