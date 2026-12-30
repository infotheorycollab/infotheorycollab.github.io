import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MaximalCoupling

/-! Event and clipping bounds in the total variation convention of Lemma 7. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private theorem preimage_probability_le (P : Measure A) [IsProbabilityMeasure P]
    (f g : A → B) (s : Set B) :
    P.real (f ⁻¹' s) ≤ P.real (g ⁻¹' s) + P.real {x | f x ≠ g x} := by
  have hsub : f ⁻¹' s ⊆ (g ⁻¹' s) ∪ {x | f x ≠ g x} := by
    intro x hx
    by_cases h : f x = g x
    · have hx' : f x ∈ s := hx
      exact Or.inl (show g x ∈ s from h ▸ hx')
    · exact Or.inr h
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Coupling the two observations on the original experiment bounds the
clipping cost by the probability that the observations differ. -/
theorem half_tv_map_le_mismatch (P : Measure A) [IsProbabilityMeasure P]
    (f g : A → B) (hf : Measurable f) (hg : Measurable g) :
    tvDist (P.map f) (P.map g) / 2 ≤ P.real {x | f x ≠ g x} := by
  have hfP : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hgP : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (P.map f) (P.map g)
  rw [hs.tvDist_eq, measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet]
  simp only [probReal_univ]
  have hp := preimage_probability_le P g f s
  have hset : {x | g x ≠ f x} = {x | f x ≠ g x} := by ext x; exact ne_comm
  rw [hset] at hp
  have hfS : (P.map f).real s = P.real (f ⁻¹' s) := by
    simp only [measureReal_def, Measure.map_apply hf hs.measurableSet]
  have hgS : (P.map g).real s = P.real (g ⁻¹' s) := by
    simp only [measureReal_def, Measure.map_apply hg hs.measurableSet]
  rw [hfS,hgS]
  linarith

/-- A change of probability law can increase the probability of a measurable
error or outage event by at most its half total variation. -/
theorem event_probability_le_add_half_tv [MeasurableEq A] (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : Set A} (hs : MeasurableSet s) :
    P.real s ≤ Q.real s + tvDist P Q / 2 := by
  obtain ⟨C, hP, hQ, he⟩ := exists_mismatch_eq_half_tv P Q
  have hC : IsProbabilityMeasure C := ⟨by rw [← Measure.fst_univ, hP, measure_univ]⟩
  have hf : C.real (Prod.fst ⁻¹' s) = P.real s := by
    rw [measureReal_def, ← Measure.fst_apply hs, hP]
    rfl
  have hg : C.real (Prod.snd ⁻¹' s) = Q.real s := by
    rw [measureReal_def, ← Measure.snd_apply hs, hQ]
    rfl
  simpa only [hf, hg, he] using preimage_probability_le C Prod.fst Prod.snd s

/-- A measurable observation contracts the half total variation between laws. -/
theorem half_tv_map_le [MeasurableEq A] (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : A → B) (hf : Measurable f) :
    tvDist (P.map f) (Q.map f) / 2 ≤ tvDist P Q / 2 := by
  letI : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (Q.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (P.map f) (Q.map f)
  rw [hs.tvDist_eq, measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet]
  simp only [probReal_univ]
  have h := event_probability_le_add_half_tv Q P (hf hs.measurableSet)
  have hP : (P.map f).real s = P.real (f ⁻¹' s) := by
    simp only [measureReal_def, Measure.map_apply hf hs.measurableSet]
  have hQ : (Q.map f).real s = Q.real (f ⁻¹' s) := by
    simp only [measureReal_def, Measure.map_apply hf hs.measurableSet]
  rw [hP,hQ]
  rw [tvDist_comm Q P] at h
  linarith

/-- The clipped error and warden discrepancies pay the same finite-block
cost: ideal outage plus twice the ideal-to-intermediate discrepancy. -/
theorem clipped_experiment_bounds {D : Type*} [MeasurableSpace D]
    [MeasurableEq A] [MeasurableEq B] (mid ideal : Measure A)
    [IsProbabilityMeasure mid] [IsProbabilityMeasure ideal]
    (unclipped clipped : A → B) (hu : Measurable unclipped) (hc : Measurable clipped)
    {outage : Set A} (ho : MeasurableSet outage) (hclip : ∀ x, x ∉ outage → clipped x = unclipped x)
    {err : Set B} (he : MeasurableSet err) (view : B → D) (hv : Measurable view)
    (reference : Measure D) :
    let transfer := ideal.real outage + 2 * (tvDist mid ideal / 2)
    (mid.map clipped).real err ≤ (ideal.map unclipped).real err + transfer ∧
    tvDist ((mid.map clipped).map view) reference / 2 ≤
      tvDist ((ideal.map unclipped).map view) reference / 2 + transfer := by
  intro transfer
  letI : IsProbabilityMeasure (mid.map clipped) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (mid.map unclipped) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (ideal.map unclipped) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((ideal.map unclipped).map view) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hout := event_probability_le_add_half_tv mid ideal ho
  have hsub : {x | clipped x ≠ unclipped x} ⊆ outage :=
    fun x hx => Classical.byContradiction fun hn => hx (hclip x hn)
  have hclipped := (half_tv_map_le_mismatch mid clipped unclipped hc hu).trans (measureReal_mono hsub)
  have hbase := half_tv_map_le mid ideal unclipped hu
  have htri := tvDist_triangle (mid.map clipped) (mid.map unclipped) (ideal.map unclipped)
  have hbudget : tvDist (mid.map clipped) (ideal.map unclipped) / 2 ≤ transfer := by
    dsimp [transfer]
    linarith
  have hreceiver := event_probability_le_add_half_tv (mid.map clipped) (ideal.map unclipped) he
  have hview := (half_tv_map_le (mid.map clipped) (ideal.map unclipped) view hv).trans hbudget
  have hwarden := tvDist_triangle ((mid.map clipped).map view) ((ideal.map unclipped).map view) reference
  exact ⟨by linarith, by linarith⟩

open Lean in
run_cmd do
  for result in #[``half_tv_map_le_mismatch, ``event_probability_le_add_half_tv,
      ``half_tv_map_le, ``clipped_experiment_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
