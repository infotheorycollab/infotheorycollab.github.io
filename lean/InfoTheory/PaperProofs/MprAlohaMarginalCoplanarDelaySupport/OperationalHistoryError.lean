import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFiniteHistory
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalReceptionKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalEmptyAccessibility
import Lean.Util.CollectAxioms

/-! The laws of arrivals and departures tagged with the actual recorded past. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Recorded finite histories carry the discrete measurable structure. -/
scoped instance mprHistoryMeasurableSpace (N : ℕ) : MeasurableSpace (List (MprSlot N)) := ⊤
scoped instance mprHistoryDiscreteMeasurableSpace (N : ℕ) :
    DiscreteMeasurableSpace (List (MprSlot N)) :=
  show @DiscreteMeasurableSpace (List (MprSlot N)) ⊤ from inferInstance

private theorem mprTaggedBind_map_right {X Y Z : Type*} (p : PMF X) (K : X → PMF Y)
    (f : Y → Z) :
    (mprTaggedBind p K).map (fun z => (z.1, f z.2)) =
      mprTaggedBind p (fun x => (K x).map f) := by
  simp only [mprTaggedBind, PMF.map_bind, PMF.map_comp] <;> rfl

/-- At persistent access the decoded set has exactly the kernel indexed by
the nonempty queues. -/
theorem mpr_persistent_slot_receive {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Icc 0 1)
    (Q : Fin N → ℕ) :
    (mprSlotLaw C arrivals (PMF.pure Q) (fun _ => 1) hp).map mprSlotReceive =
      mprReceptionPMF C (mprTransmitSet Q (fun _ => true)) := by
  let f : (Fin N → Bool) × Finset (Fin N) × (Fin N → ℕ) → Finset (Fin N) :=
    fun z => z.2.1
  change (mprSlotLaw C arrivals (PMF.pure Q) (fun _ => 1) hp).map
    (f ∘ fun z => (mprSlotBits z, mprSlotReceive z, mprSlotArrival z)) = _
  rw [← PMF.map_comp, mprSlotLaw_given_queue_project, mpr_persistent_attempts_eq_pure hp]
  simp only [mprTaggedBind, PMF.pure_bind, PMF.map_comp]
  change (mprTaggedBind (mprReceptionPMF C (mprTransmitSet Q (fun _ => true)))
    (fun _ => arrivals)).map Prod.fst = _
  rw [mprTaggedBind_map_fst]

/-- The actual arrival sample is independent of the entire past, even when
it is observed in a longer recorded path. -/
theorem mprHistoryLaw_map_past_arrival {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (initial : Fin N → ℕ) (n m : ℕ) :
    (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).map
      (fun h => ((h.drop m).tail, mprSlotArrival ((h.drop m).headD default))) =
      mprTaggedBind (mprHistoryLaw C arrivals p hp initial n) (fun _ => arrivals) := by
  change (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).map
    ((fun z : List (MprSlot N) × MprSlot N => (z.1, mprSlotArrival z.2)) ∘
      fun h => ((h.drop m).tail, (h.drop m).headD default)) = _
  rw [← PMF.map_comp, mprHistoryLaw_map_past_slot, mprTaggedBind_map_right]
  simp only [mprSlotLaw_map_arrival]

/-- At persistent access a later finite path records a reception with the
correct conditional law given its full past. -/
theorem mprHistoryLaw_map_past_receive {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Icc 0 1)
    (initial : Fin N → ℕ) (n m : ℕ) :
    (mprHistoryLaw C arrivals (fun _ => 1) hp initial (n + 1 + m)).map
      (fun h => ((h.drop m).tail, mprSlotReceive ((h.drop m).headD default))) =
      mprTaggedBind (mprHistoryLaw C arrivals (fun _ => 1) hp initial n)
        (fun h => mprReceptionPMF C (mprTransmitSet (mprHistoryQueue initial h) (fun _ => true))) := by
  change (mprHistoryLaw C arrivals (fun _ => 1) hp initial (n + 1 + m)).map
    ((fun z : List (MprSlot N) × MprSlot N => (z.1, mprSlotReceive z.2)) ∘
      fun h => ((h.drop m).tail, (h.drop m).headD default)) = _
  rw [← PMF.map_comp, mprHistoryLaw_map_past_slot, mprTaggedBind_map_right]
  simp only [mpr_persistent_slot_receive]

private theorem mpr_tagged_const_setIntegral {H X : Type*} [Countable H] [Countable X]
    [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (p : PMF H) (q : PMF X) (f : X → ℝ) (hf : Integrable f q.toMeasure) (E : Set H) :
    let μ := (mprTaggedBind p (fun _ => q)).toMeasure
    (∫ z in Prod.fst ⁻¹' E, f z.2 ∂μ) =
      ∫ z in Prod.fst ⁻¹' E, (∫ x, f x ∂q.toMeasure) ∂μ := by
  let μ := (mprTaggedBind p (fun _ => q)).toMeasure
  have hmap : μ.map (Prod.snd : H × X → X) = q.toMeasure := by
    simp only [μ]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprTaggedBind_map_snd, PMF.bind_const]
  have hi : Integrable f (μ.map (Prod.snd : H × X → X)) := by simpa only [hmap] using hf
  have hleft : Integrable (fun z : H × X => f z.2) μ :=
    hi.comp_measurable Measurable.of_discrete
  have hright : Integrable (fun _ : H × X => ∫ x, f x ∂q.toMeasure) μ := integrable_const _
  have hμ : μ = p.toMeasure ⊗ₘ mprPMFKernel (fun _ => q) :=
    mprTaggedBind_toMeasure_compProd p (fun _ => q)
  change (∫ z in Prod.fst ⁻¹' E, f z.2 ∂μ) =
    ∫ z in Prod.fst ⁻¹' E, (∫ x, f x ∂q.toMeasure) ∂μ
  rw [show (Prod.fst : H × X → H) ⁻¹' E = E ×ˢ Set.univ by ext z; simp]
  rw [hμ] at hleft hright ⊢
  rw [Measure.setIntegral_compProd MeasurableSet.of_discrete MeasurableSet.univ hleft.integrableOn,
    Measure.setIntegral_compProd MeasurableSet.of_discrete MeasurableSet.univ hright.integrableOn]
  simp [mprPMFKernel]

/-- The fresh-arrival mean is unchanged on every event decided before
the sampled slot. -/
theorem mpr_history_arrival_setIntegral {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (initial : Fin N → ℕ) (n m : ℕ)
    (f : (Fin N → ℕ) → ℝ) (hf : Integrable f arrivals.toMeasure)
    (E : Set (List (MprSlot N))) :
    let μ := (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).toMeasure
    (∫ h in {h | (h.drop m).tail ∈ E}, f (mprSlotArrival ((h.drop m).headD default)) ∂μ) =
      ∫ h in {h | (h.drop m).tail ∈ E}, (∫ x, f x ∂arrivals.toMeasure) ∂μ := by
  let μ := (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).toMeasure
  let g (h : List (MprSlot N)) := ((h.drop m).tail, mprSlotArrival ((h.drop m).headD default))
  have he : μ.map g =
      (mprTaggedBind (mprHistoryLaw C arrivals p hp initial n) (fun _ => arrivals)).toMeasure := by
    simp only [μ, g]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprHistoryLaw_map_past_arrival]
  have hh := mpr_tagged_const_setIntegral (mprHistoryLaw C arrivals p hp initial n) arrivals f hf E
  change (∫ z in Prod.fst ⁻¹' E, f z.2
      ∂(mprTaggedBind (mprHistoryLaw C arrivals p hp initial n) (fun _ => arrivals)).toMeasure) = _ at hh
  rw [← he, setIntegral_map MeasurableSet.of_discrete
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable,
    setIntegral_map MeasurableSet.of_discrete
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable] at hh
  exact hh

/-- At persistent access the reception error is centered on every event
decided before the sampled slot. -/
theorem mpr_history_receive_setIntegral {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Icc 0 1)
    (initial : Fin N → ℕ) (n m : ℕ) (i : Fin N) (E : Set (List (MprSlot N))) :
    let μ := (mprHistoryLaw C arrivals (fun _ => 1) hp initial (n + 1 + m)).toMeasure
    (∫ h in {h | (h.drop m).tail ∈ E}, (if i ∈ mprSlotReceive ((h.drop m).headD default)
      then (1 : ℝ) else 0) ∂μ) =
      ∫ h in {h | (h.drop m).tail ∈ E},
        C.vertex (mprTransmitSet (mprHistoryQueue initial (h.drop m).tail) (fun _ => true)) i ∂μ := by
  let P := mprHistoryLaw C arrivals (fun _ => 1) hp initial n
  let μ := (mprHistoryLaw C arrivals (fun _ => 1) hp initial (n + 1 + m)).toMeasure
  let g (h : List (MprSlot N)) := ((h.drop m).tail, mprSlotReceive ((h.drop m).headD default))
  let S (h : List (MprSlot N)) := mprTransmitSet (mprHistoryQueue initial h) (fun _ => true)
  have he : μ.map g = (mprTaggedBind P (fun h => mprReceptionPMF C (S h))).toMeasure := by
    simp only [μ, g]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprHistoryLaw_map_past_receive] <;> rfl
  have hh := mpr_reception_centered_on_history P C S i E
  change (∫ z in Prod.fst ⁻¹' E,
    ({z | i ∈ z.2} : Set (List (MprSlot N) × Finset (Fin N))).indicator (fun _ => (1 : ℝ)) z
      ∂(mprTaggedBind P (fun h => mprReceptionPMF C (S h))).toMeasure) = _ at hh
  rw [← he, setIntegral_map MeasurableSet.of_discrete
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable,
    setIntegral_map MeasurableSet.of_discrete
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable] at hh
  have hEvent : g ⁻¹' ((Prod.fst : List (MprSlot N) × Finset (Fin N) → _) ⁻¹' E) =
      {h | (h.drop m).tail ∈ E} := rfl
  rw [hEvent] at hh
  simpa only [g, S, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using hh

open Lean Elab Command in
run_cmd do
  for n in #[``mpr_persistent_slot_receive, ``mprHistoryLaw_map_past_arrival,
      ``mprHistoryLaw_map_past_receive, ``mpr_history_arrival_setIntegral,
      ``mpr_history_receive_setIntegral] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
