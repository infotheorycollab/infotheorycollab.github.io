import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import Lean.Util.CollectAxioms

/-! Actual stationary-event bounds used by the synchronization argument. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem mpr_real_preimage_map {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] (p : PMF α) (f : α → β) (E : Set β) :
    p.toMeasure.real (f ⁻¹' E) = (p.map f).toMeasure.real E := by
  simp only [measureReal_def]
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete]

/-- The probability of an active subset is at least the product of arrival and
access probabilities of its members. -/
theorem mpr_snapshot_subset_active_lb {N : ℕ} (C : MprChannel N) (A : Fin N → PMF ℕ)
    (π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C (mprProductArrivals A) p hp) = π)
    (U : Finset (Fin N)) :
    let μ := (mprSlotLaw C (mprProductArrivals A) π p hp).toMeasure
    (∏ i ∈ U, p i * (A i).toMeasure.real {a | 0 < a}) ≤
      ∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), μ.real {z | mprSlotTransmit z = S} := by
  classical
  let qa := mprProductArrivals A
  let L := mprSlotLaw C qa π p hp
  let E : Set (Fin N → ℕ) := {q | ∀ i ∈ U, 0 < q i}
  let F : Set (Fin N → Bool) := {b | ∀ i ∈ U, b i = true}
  let H := Finset.univ.filter (fun S : Finset (Fin N) => U ⊆ S)
  change (∏ i ∈ U, p i * (A i).toMeasure.real {a | 0 < a}) ≤
    ∑ S ∈ H, L.toMeasure.real {z | mprSlotTransmit z = S}
  have hw : (∑ S ∈ H, L.toMeasure.real {z | mprSlotTransmit z = S}) =
      L.toMeasure.real {z | U ⊆ mprSlotTransmit z} := by
    have he : (mprSlotTransmit ⁻¹' (H : Set (Finset (Fin N)))) =
        {z | U ⊆ mprSlotTransmit z} := by
      ext z
      simp [H]
    rw [← he]
    exact sum_measureReal_preimage_singleton H (fun _ _ => MeasurableSet.of_discrete)
  have htrans : {z | U ⊆ mprSlotTransmit z} =
      (fun z => (mprSlotQueue z, mprSlotBits z)) ⁻¹' (E ×ˢ F) := by
    ext z
    change (∀ i ∈ U, i ∈ mprSlotTransmit z) ↔ _
    simp only [Set.mem_preimage, Set.mem_prod, E, F, Set.mem_setOf_eq,
      mprSlotTransmit, mprSlotQueue, mprSlotBits, mem_mprTransmitSet]
    exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  have hbits : (mprAttemptsPMF p hp).toMeasure.real F = ∏ i ∈ U, p i := by
    simpa [F, mprAttemptWeight] using mpr_attempts_pattern_mass p hp U (fun _ => true)
  have harr : qa.toMeasure.real E = ∏ i ∈ U, (A i).toMeasure.real {a | 0 < a} :=
    mpr_productArrivals_event_mass A U (fun _ => {a | 0 < a})
  have hdom : qa.toMeasure.real E ≤ π.toMeasure.real E := by
    have hsubset : mprSlotArrival ⁻¹' E ⊆ mprSlotNext ⁻¹' E := by
      intro z hz i hi
      have ha := hz i hi
      exact lt_of_lt_of_le ha (Nat.le_add_left _ _)
    calc
      qa.toMeasure.real E = L.toMeasure.real (mprSlotArrival ⁻¹' E) := by
        rw [mpr_real_preimage_map]
        simp only [L]
        rw [mprSlotLaw_map_arrival]
      _ ≤ L.toMeasure.real (mprSlotNext ⁻¹' E) := measureReal_mono hsubset
      _ = π.toMeasure.real E := by
        rw [mpr_real_preimage_map]
        simp only [L]
        rw [mprSlotLaw_map_next, hInv]
  rw [hw, htrans, mpr_real_preimage_map]
  simp only [L]
  rw [mprSlotLaw_map_queue_bits,
    mpr_independent_pair_mass, hbits, Finset.prod_mul_distrib, ← harr, mul_comm]
  exact mul_le_mul_of_nonneg_right hdom
    (Finset.prod_nonneg fun i _ => (hp i).1)

/-- An empty pair passes to the first-only quadrant whenever the first user
receives an arrival and the second receives none. -/
theorem mpr_snapshot_one_step_10 {N : ℕ} (C : MprChannel N) (A : Fin N → PMF ℕ)
    (π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C (mprProductArrivals A) p hp) = π)
    (j k : Fin N) (hjk : j ≠ k) :
    π.toMeasure.real {q | q j = 0 ∧ q k = 0} *
      (A j).toMeasure.real {a | 0 < a} * (A k).toMeasure.real {a | a = 0} ≤
      π.toMeasure.real {q | 0 < q j ∧ q k = 0} := by
  classical
  let qa := mprProductArrivals A
  let L := mprSlotLaw C qa π p hp
  let E : Set (Fin N → ℕ) := {q | q j = 0 ∧ q k = 0}
  let F : Set (Fin N → ℕ) := {a | 0 < a j ∧ a k = 0}
  let G : Set (Fin N → ℕ) := {q | 0 < q j ∧ q k = 0}
  have hsubset : (fun z => (mprSlotQueue z, mprSlotArrival z)) ⁻¹' (E ×ˢ F) ⊆
      mprSlotNext ⁻¹' G := by
    intro z hz
    change (mprSlotQueue z j = 0 ∧ mprSlotQueue z k = 0) ∧
      (0 < mprSlotArrival z j ∧ mprSlotArrival z k = 0) at hz
    rcases hz with ⟨⟨hj, hk⟩, hAj, hAk⟩
    show 0 < mprSlotNext z j ∧ mprSlotNext z k = 0
    simpa [mprSlotNext, queueStep, hj, hk] using And.intro hAj hAk
  let events (i : Fin N) : Set ℕ := if i = j then {a | 0 < a} else {a | a = 0}
  have hF : F = {a | ∀ i ∈ ({j,k} : Finset (Fin N)), a i ∈ events i} := by
    ext a
    simp [F, events, hjk.symm]
  have hFmass : qa.toMeasure.real F =
      (A j).toMeasure.real {a | 0 < a} * (A k).toMeasure.real {a | a = 0} := by
    rw [hF]
    simpa [qa, events, hjk, hjk.symm, Finset.prod_pair] using
      mpr_productArrivals_event_mass A {j,k} events
  change π.toMeasure.real E * _ * _ ≤ π.toMeasure.real G
  rw [mul_assoc, ← hFmass, ← mpr_independent_pair_mass]
  calc
    (mprTaggedBind π (fun _ => qa)).toMeasure.real (E ×ˢ F) =
        L.toMeasure.real ((fun z => (mprSlotQueue z, mprSlotArrival z)) ⁻¹' (E ×ˢ F)) := by
      rw [mpr_real_preimage_map]
      simp only [L]
      rw [mprSlotLaw_map_queue_arrival]
    _ ≤ L.toMeasure.real (mprSlotNext ⁻¹' G) := measureReal_mono hsubset
    _ = π.toMeasure.real G := by
      rw [mpr_real_preimage_map]
      simp only [L]
      rw [mprSlotLaw_map_next, hInv]

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_snapshot_subset_active_lb, ``mpr_snapshot_one_step_10] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
