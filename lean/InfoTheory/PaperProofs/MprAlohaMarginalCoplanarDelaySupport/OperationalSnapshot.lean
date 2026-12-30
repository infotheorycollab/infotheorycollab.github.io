import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSnapshotPair
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSnapshotSupport
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms

/-! The synchronization snapshot obtained from an invariant law of the actual MPR kernel. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem mpr_pair_subset_sum {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {N : ℕ} (law : PMF Ω) (S : Ω → Finset (Fin N)) (j k : Fin N) (a b : Bool) :
    let code := fun s : Finset (Fin N) => (decide (j ∈ s), decide (k ∈ s))
    ∑ s ∈ Finset.univ.filter (fun s => code s = (a,b)),
      law.toMeasure.real {z | S z = s} =
        ((law.map (fun z => code (S z))) (a,b)).toReal := by
  classical
  let code := fun s : Finset (Fin N) => (decide (j ∈ s), decide (k ∈ s))
  let F := Finset.univ.filter (fun s => code s = (a,b))
  change (∑ s ∈ F, law.toMeasure.real (S ⁻¹' {s})) =
    ((law.map (fun z => code (S z))) (a,b)).toReal
  rw [sum_measureReal_preimage_singleton F (fun _ _ => MeasurableSet.of_discrete),
    ← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (a,b)),
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (MeasurableSet.singleton (a,b))]
  change law.toMeasure.real _ = law.toMeasure.real _
  congr 1
  ext z
  simp [F]

private theorem mpr_pair_queue_atom {N : ℕ} (π : PMF (Fin N → ℕ)) (j k : Fin N)
    (a b : Bool) :
    ((π.map (fun q : Fin N → ℕ => (decide (0 < q j), decide (0 < q k)))) (a,b)).toReal =
      π.toMeasure.real {q | decide (0 < q j) = a ∧ decide (0 < q k) = b} := by
  rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (a,b)),
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (MeasurableSet.singleton (a,b))]
  change π.toMeasure.real _ = π.toMeasure.real _
  congr 1
  ext q
  simp

/-- Every invariant law with independent arrivals supplies all the hypotheses
of the exact stationary synchronization snapshot. -/
def mpr_stationary_snapshot {N : ℕ} (C : MprChannel N) (A : Fin N → PMF ℕ)
    (π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C (mprProductArrivals A) p hp) = π)
    (hArr : ∀ i : Fin N, Integrable (fun a : Fin N → ℕ => (a i : ℝ))
      (mprProductArrivals A).toMeasure) (lam : Fin N → ℝ)
    (hMean : ∀ i, (∫ a, (a i : ℝ) ∂(mprProductArrivals A).toMeasure) = lam i) :
    StationaryAlohaSnapshot C p lam := by
  let qa := mprProductArrivals A
  let L := mprSlotLaw C qa π p hp
  let quadrant (j k : Fin N) (a b : Bool) : ℝ :=
    ((π.map (fun q : Fin N → ℕ => (decide (0 < q j), decide (0 < q k)))) (a,b)).toReal
  let weight (s : Finset (Fin N)) := L.toMeasure.real {z | mprSlotTransmit z = s}
  have hpair (j k : Fin N) (a b : Bool) :
      (∑ s ∈ Finset.univ.filter (fun s => (decide (j ∈ s), decide (k ∈ s)) = (a,b)),
        weight s) =
        ((L.map (fun z => (decide (j ∈ mprSlotTransmit z),
          decide (k ∈ mprSlotTransmit z)))) (a,b)).toReal :=
    mpr_pair_subset_sum L mprSlotTransmit j k a b
  refine {
    w := weight
    w_nonneg := fun _ => ENNReal.toReal_nonneg
    w_sum_one := mpr_transmit_weights_sum L.toMeasure mprSlotTransmit Measurable.of_discrete
    rhoPos := fun i => (A i).toMeasure.real {a | 0 < a}
    rhoZero := fun i => (A i).toMeasure.real {a | a = 0}
    rhoPos_nonneg := fun _ => ENNReal.toReal_nonneg
    rhoZero_nonneg := fun _ => ENNReal.toReal_nonneg
    flow_balance := fun i => (hMean i).symm.trans
      (mpr_invariant_flow_balance_weights C qa π p hp hInv hArr i)
    subset_active_lb := mpr_snapshot_subset_active_lb C A π p hp hInv
    pi00 := fun j k => quadrant j k false false
    pi10 := fun j k => quadrant j k true false
    pi01 := fun j k => quadrant j k false true
    pi11 := fun j k => quadrant j k true true
    pi_nonneg := fun _ _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
      ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    prob_T11 := fun j k hjk => ?_
    prob_T10 := fun j k hjk => ?_
    prob_T01 := fun j k hjk => ?_
    prob_T00 := fun j k hjk => ?_
    one_step_10 := fun j k hjk => ?_
  }
  · have he := (mpr_slot_transmit_pair_masses C qa π p hp j k hjk).1
    simpa [quadrant, Prod.mk.injEq] using (hpair j k true true).trans he
  · have he := (mpr_slot_transmit_pair_masses C qa π p hp j k hjk).2.1
    simpa [quadrant, Prod.mk.injEq] using (hpair j k true false).trans he
  · have he := (mpr_slot_transmit_pair_masses C qa π p hp j k hjk).2.2.1
    simpa [quadrant, Prod.mk.injEq] using (hpair j k false true).trans he
  · have he := (mpr_slot_transmit_pair_masses C qa π p hp j k hjk).2.2.2
    simpa [quadrant, Prod.mk.injEq] using (hpair j k false false).trans he
  · simp only [quadrant, mpr_pair_queue_atom]
    simpa using mpr_snapshot_one_step_10 C A π p hp hInv j k hjk

open Lean Elab Command in
run_cmd do
  let declaration := ``mpr_stationary_snapshot
  let extra := (← Lean.collectAxioms declaration).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
