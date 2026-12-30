import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalMacOptimality
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFosterStability
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalNetworkStability
import Lean.Util.CollectAxioms

/-! The positive strict Lyapunov interior is stable for the paper's
independent finite-second-moment arrival model. -/

noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology BigOperators MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The additional inter-channel comparison used by the operational
MAC-optimality theorem follows from the ordered queue coupling. -/
def mpr_operational_base_criteria_of_foster (A : MprFiniteSecondArrivalModel)
    (hClass : MprCountableClassLimitInput) (hFoster : MprStateDependentFoster)
    (hConverge : MprCountableAperiodicConvergence) :
    MprOperationalBaseCriteria A.toMprArrivalModel where
  monotone C' C h p _ := (mpr_network_regions_of_couplings_of_no_arrival C' C hClass h
    A.toMprArrivalModel.law (fun lam _ _ hn _ =>
      mpr_productArrivals_zero_support _ (A.no_arrival lam hn))).1 p
  dominant_vertex := mpr_operational_vertex_stable_of_foster A hFoster hConverge

/-- The actual operational queue is stable at every nonnegative rate with
strict Lyapunov slack, under the coplanarity conditions. -/
theorem mpr_strict_persistent_stable {N : ℕ} [NeZero N]
    (C : MprChannel N) (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (A : MprFiniteSecondArrivalModel) (lam : Fin N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hV : (MarginalProfile.ofChannel C hpos hmono).lyapV lam < 1)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence) :
    mprStableAt C (A.toMprArrivalModel.law lam) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
  have hArr (i : Fin N) : MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2
      (A.toMprArrivalModel.law lam).toMeasure :=
    (A.second lam hlam i).comp_measurePreserving
      ⟨measurable_pi_apply i, mpr_productArrivals_measure_coordinate (A.arrival N lam) i⟩
  have hMean : (fun i => ∫ a, (a i : ℝ) ∂(A.toMprArrivalModel.law lam).toMeasure) = lam :=
    funext fun i => (mpr_productArrivals_mean_coordinate (A.arrival N lam) i).trans (A.mean lam hlam i)
  have hSlack : 0 < 1 - (MarginalProfile.ofChannel C hpos hmono).lyapV
      (fun i => ∫ a, (a i : ℝ) ∂(A.toMprArrivalModel.law lam).toMeasure) := by
    rw [hMean]
    exact sub_pos.mpr hV
  exact mpr_persistent_stability_of_foster C hpos hmono hA hB (A.toMprArrivalModel.law lam)
    (mpr_productArrivals_zero_support _ (A.no_arrival lam hlam)) hArr hSlack hFoster hConverge _

/-- Stable strict interior points fill the capacity region by closure. -/
theorem theorem4_sufficiency_of_strict_persistent {N : ℕ} [NeZero N] (C : MprChannel N)
    (hA : AlohaStabilityInput)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hCondA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hCondB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (hStable : ∀ lam : Fin N → ℝ, (∀ i, 0 < lam i) →
      (MarginalProfile.ofChannel C hpos hmono).lyapV lam < 1 →
        lam ∈ hA.stabFixed C (fun _ => 1)) :
    hA.stabFixed C (fun _ => 1) = C.capacityRegion := by
  let P := MarginalProfile.ofChannel C hpos hmono
  have hCeq : C.capacityRegion = P.polytope Finset.univ := by
    have h1 : C.capacityRegion = P.subCapacityRegion Finset.univ := by
      unfold MprChannel.capacityRegion MarginalProfile.subCapacityRegion
      congr 1; ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, rfl⟩; exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
          MarginalProfile.vertex, C.vertex_eq_marginal]⟩
      · rintro ⟨S, rfl⟩; exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
          MarginalProfile.vertex, C.vertex_eq_marginal]⟩
    rw [h1, P.lemma3_polytope_identity hCondA hCondB Finset.univ]
  apply Set.Subset.antisymm
  · calc hA.stabFixed C (fun _ => 1)
        ⊆ hA.stabUnion C := by
          rw [hA.stabUnion_eq C]
          exact subset_closure.trans' (Set.subset_biUnion_of_mem (u := fun p => hA.stabFixed C p)
            (fun _ => ⟨by norm_num, le_rfl⟩))
      _ ⊆ C.capacityRegion := hA.stabUnion_subset_capacity C
  · -- Show every x ∈ P.polytope Finset.univ is a limit of strictly interior points in stabFixed C 1
    rw [hCeq]
    intro x hx
    let u : Fin N → ℝ := fun i => (1 / (N : ℝ)) * P.q {i} i
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hu_pos : ∀ i, 0 < u i := fun i =>
      mul_pos (one_div_pos.mpr hNpos) (P.pos {i} i (Finset.mem_singleton_self i))
    have hu_le1 : ∀ k : Fin N, P.L k u ≤ 1 := by
      intro k
      have h1 : P.L k u = (1 / (N : ℝ)) * ∑ j : Fin N, P.L k (P.vertex {j}) := by
        conv_lhs => unfold MarginalProfile.L
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [P.L_vertex, Finset.sum_singleton]
        dsimp only [u]; ring
      rw [h1]
      have hsum : ∑ j : Fin N, P.L k (P.vertex {j}) ≤ (N : ℝ) := by
        calc ∑ j : Fin N, P.L k (P.vertex {j})
            ≤ ∑ _j : Fin N, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro j _
              by_cases hkj : k = j
              · subst hkj; exact le_of_eq (P.L_singleton_self k)
              · exact hCondB {j} k (by simp [hkj])
          _ = (N : ℝ) := by simp
      calc (1 / (N : ℝ)) * ∑ j : Fin N, P.L k (P.vertex {j})
          ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hNpos)
    let xSeq : ℕ → Fin N → ℝ := fun n =>
      (1 - 2 / ((n : ℝ) + 4)) • x + (1 / ((n : ℝ) + 4)) • u
    have hxSeq_mem : ∀ n, xSeq n ∈ hA.stabFixed C (fun _ => 1) := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have hpos_n : ∀ i, 0 < xSeq n i := by
        intro i
        simp only [xSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ (1 - 2 / ((n : ℝ) + 4)) * x i :=
          mul_nonneg (by rw [sub_nonneg, div_le_one hden]; linarith) (hx.1 i)
        have h2 : 0 < (1 / ((n : ℝ) + 4)) * u i := mul_pos (one_div_pos.mpr hden) (hu_pos i)
        linarith
      have hV_lt1 : P.lyapV (xSeq n) < 1 := by
        unfold MarginalProfile.lyapV
        rw [Finset.sup'_lt_iff]
        intro k _
        have hLk : P.L k (xSeq n) =
            (1 - 2 / ((n : ℝ) + 4)) * P.L k x + (1 / ((n : ℝ) + 4)) * P.L k u := by
          unfold MarginalProfile.L xSeq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; congr 1; ext j; ring
          · rw [Finset.mul_sum]; congr 1; ext j; ring
        rw [hLk]
        have h1 : P.L k x ≤ 1 := hx.2.2 k (Finset.mem_univ k)
        have h2 : P.L k u ≤ 1 := hu_le1 k
        have h3 : 0 ≤ 1 - 2 / ((n : ℝ) + 4) := by rw [sub_nonneg, div_le_one hden]; linarith
        have h4 : 0 < 1 / ((n : ℝ) + 4) := one_div_pos.mpr hden
        have h5 : (1 - 2 / ((n : ℝ) + 4)) * 1 + (1 / ((n : ℝ) + 4)) * 1 =
            1 - 1 / ((n : ℝ) + 4) := by ring
        nlinarith
      exact hStable (xSeq n) hpos_n hV_lt1
    have htend : Tendsto xSeq atTop (nhds x) := by
      have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hzero2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => (1 - 2 / ((n : ℝ) + 4)) • x) atTop (nhds ((1 - (0 : ℝ)) • x)) :=
        (tendsto_const_nhds.sub hzero2).smul_const x
      have h2 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 4)) • u) atTop (nhds ((0 : ℝ) • u)) :=
        hzero.smul_const u
      simpa [xSeq] using h1.add h2
    exact (hA.isClosed_stabFixed C (fun _ => 1)).mem_of_tendsto htend (Eventually.of_forall hxSeq_mem)

/-- Actual persistent ALOHA attains capacity whenever the two marginal
conditions hold. The stochastic input uses the countable-chain results. -/
theorem theorem4_operational_persistent_capacity {N : ℕ} [NeZero N] (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (A : MprFiniteSecondArrivalModel) (H : MprOperationalBaseCriteria A.toMprArrivalModel)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence) :
    mprFixedRegion C A.toMprArrivalModel.law (fun _ => 1) = C.capacityRegion := by
  apply theorem4_sufficiency_of_strict_persistent C (mpr_operational_base_input A.toMprArrivalModel H)
    hpos hmono hA hB
  intro lam hlam hV
  apply subset_closure
  exact ⟨fun i => (hlam i).le, fun _ => ⟨zero_le_one, le_rfl⟩,
    mpr_strict_persistent_stable C hpos hmono hA hB A lam (fun i => (hlam i).le) hV
      hFoster hConverge⟩

/-- The five equivalent MAC-optimality criteria with the operational
persistent-access fluid input discharged by the finite-horizon queue proof. -/
theorem theorem4_operational_with_foster {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (A : MprFiniteSecondArrivalModel) (H : MprOperationalBaseCriteria A.toMprArrivalModel)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence) :
    let P := MarginalProfile.ofChannel C hpos hmono
    let Z := A.toMprArrivalModel.law (N := N)
    (Convex ℝ (mprUnionRegion C Z) ↔ IsPolyhedron (mprUnionRegion C Z)) ∧
    (IsPolyhedron (mprUnionRegion C Z) ↔ mprUnionRegion C Z = C.capacityRegion) ∧
    (mprUnionRegion C Z = C.capacityRegion ↔ mprFixedRegion C Z (fun _ => 1) = C.capacityRegion) ∧
    (mprFixedRegion C Z (fun _ => 1) = C.capacityRegion ↔ P.CondA ∧ P.CondB) ∧
    ((P.CondA ∧ P.CondB) → C.capacityRegion = P.polytope Finset.univ) := by
  letI : NeZero N := ⟨by omega⟩
  let P := MarginalProfile.ofChannel C hpos hmono
  let Z := A.toMprArrivalModel.law (N := N)
  let hBase := mpr_operational_base_input A.toMprArrivalModel H
  have h3 := theorem3_part1_operational C Z
    (fun lam hn i => mpr_productArrivals_integrable_coordinate _ _ (A.integrable lam hn i))
    (fun lam hn i => (mpr_productArrivals_mean_coordinate _ _).trans (A.mean lam hn i))
    (H.dominant_vertex C hmono)
  have h34' : mprUnionRegion C Z = C.capacityRegion → P.CondA ∧ P.CondB :=
    theorem4_necessity hN C hBase hpos hmono
  have h43 : mprFixedRegion C Z (fun _ => 1) = C.capacityRegion → mprUnionRegion C Z = C.capacityRegion := by
    intro he
    apply Set.Subset.antisymm (hBase.stabUnion_subset_capacity C)
    rw [← he]
    exact mpr_fixedRegion_subset_union C Z _ (fun _ => ⟨zero_le_one, le_rfl⟩)
  have h54 : P.CondA ∧ P.CondB → mprFixedRegion C Z (fun _ => 1) = C.capacityRegion :=
    fun h => theorem4_operational_persistent_capacity C hpos hmono h.1 h.2 A H hFoster hConverge
  refine ⟨h3.2.1, h3.2.2, ⟨h54 ∘ h34', h43⟩, ⟨h34' ∘ h43, h54⟩, ?_⟩
  rintro ⟨h1, h2⟩
  have hcap : C.capacityRegion = P.subCapacityRegion Finset.univ := by
    unfold MprChannel.capacityRegion MarginalProfile.subCapacityRegion
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Finset.subset_univ, true_and]
    constructor <;> rintro ⟨S, rfl⟩ <;>
      exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
        MarginalProfile.vertex, C.vertex_eq_marginal]⟩
  rw [hcap, P.lemma3_polytope_identity h1 h2 Finset.univ]

/-- Every matching reception law attains the same capacity under all-ones
access when one channel with those marginals is operationally MAC-optimal. -/
theorem theorem4_operational_matching_joint_laws_with_foster {N : ℕ} (hN : 2 ≤ N)
    (C C' : MprChannel N) (A : MprFiniteSecondArrivalModel)
    (H : MprOperationalBaseCriteria A.toMprArrivalModel)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hmatch : ∀ S i, C'.marginal S i = C.marginal S i)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence)
    (hopt : mprUnionRegion C A.toMprArrivalModel.law = C.capacityRegion) :
    mprFixedRegion C' A.toMprArrivalModel.law (fun _ => 1) = C.capacityRegion := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hA, hB⟩ := theorem4_necessity hN C (mpr_operational_base_input A.toMprArrivalModel H)
    hpos hmono hopt
  have hpos' : C'.StrictlyPositiveMarginals := by
    intro S i hi
    rw [hmatch]
    exact hpos S i hi
  have hmono' : C'.InterferenceMonotone := by
    intro S S' hSS' i hi
    rw [hmatch, hmatch]
    exact hmono hSS' i hi
  have hprofiles : MarginalProfile.ofChannel C' hpos' hmono' =
      MarginalProfile.ofChannel C hpos hmono := by
    unfold MarginalProfile.ofChannel
    congr 1
    exact funext fun S => funext (hmatch S)
  have hvertices : C'.vertex = C.vertex := by
    funext S i
    simp only [MprChannel.vertex_eq_marginal, hmatch]
  have hcapacity : C'.capacityRegion = C.capacityRegion := by
    simp only [MprChannel.capacityRegion, hvertices]
  rw [← hcapacity]
  exact theorem4_operational_persistent_capacity C' hpos' hmono'
    (hprofiles.symm ▸ hA) (hprofiles.symm ▸ hB) A H hFoster hConverge

/-- Theorem 4 for the actual independent finite-second-moment arrival model. -/
theorem theorem4_actual {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (A : MprFiniteSecondArrivalModel) (hpos : C.StrictlyPositiveMarginals)
    (hmono : C.InterferenceMonotone) (hClass : MprCountableClassLimitInput)
    (hFoster : MprStateDependentFoster) (hConverge : MprCountableAperiodicConvergence) :
    let P := MarginalProfile.ofChannel C hpos hmono
    let Z := A.toMprArrivalModel.law (N := N)
    (Convex ℝ (mprUnionRegion C Z) ↔ IsPolyhedron (mprUnionRegion C Z)) ∧
    (IsPolyhedron (mprUnionRegion C Z) ↔ mprUnionRegion C Z = C.capacityRegion) ∧
    (mprUnionRegion C Z = C.capacityRegion ↔ mprFixedRegion C Z (fun _ => 1) = C.capacityRegion) ∧
    (mprFixedRegion C Z (fun _ => 1) = C.capacityRegion ↔ P.CondA ∧ P.CondB) ∧
    ((P.CondA ∧ P.CondB) → C.capacityRegion = P.polytope Finset.univ) :=
  theorem4_operational_with_foster hN C A (mpr_operational_base_criteria_of_foster A hClass hFoster hConverge)
    hpos hmono hFoster hConverge

/-- The operational matching-law clause, with all base criteria derived. -/
theorem theorem4_actual_all_matching {N : ℕ} (hN : 2 ≤ N) (C C' : MprChannel N)
    (A : MprFiniteSecondArrivalModel) (hpos : C.StrictlyPositiveMarginals)
    (hmono : C.InterferenceMonotone) (hmatch : ∀ S i, C'.marginal S i = C.marginal S i)
    (hClass : MprCountableClassLimitInput) (hFoster : MprStateDependentFoster)
    (hConverge : MprCountableAperiodicConvergence)
    (hopt : mprUnionRegion C A.toMprArrivalModel.law = C.capacityRegion) :
    mprFixedRegion C' A.toMprArrivalModel.law (fun _ => 1) = C.capacityRegion :=
  theorem4_operational_matching_joint_laws_with_foster hN C C' A
    (mpr_operational_base_criteria_of_foster A hClass hFoster hConverge)
    hpos hmono hmatch hFoster hConverge hopt

open Lean Elab Command in
run_cmd do
  for n in #[``mpr_operational_base_criteria_of_foster, ``mpr_strict_persistent_stable,
      ``theorem4_sufficiency_of_strict_persistent, ``theorem4_operational_persistent_capacity,
      ``theorem4_operational_with_foster, ``theorem4_operational_matching_joint_laws_with_foster,
      ``theorem4_actual, ``theorem4_actual_all_matching] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
