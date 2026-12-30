import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BookDecoders

/-! Combining the failure events using the actual independent receiver seeds. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {B Z : Type} [MeasurableSpace B] [MeasurableSpace Z]

/-- One outage event on the book and one decoding event per receiver. -/
def fadingJointFailure (A : Set B) (F G : Set (B × Z)) : Set (B × Z × Z) :=
  {z | z.1 ∈ A ∨ (z.1,z.2.1) ∈ F ∨ (z.1,z.2.2) ∈ G}

theorem fadingJointFailure_measurable {A : Set B} {F G : Set (B × Z)}
    (hA : MeasurableSet A) (hF : MeasurableSet F) (hG : MeasurableSet G) :
    MeasurableSet (fadingJointFailure A F G) :=
  (measurable_fst hA).union
    (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hF).union
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hG))

private theorem event_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (h : MeasurePreserving f μ ν) {D : Set Y} (hD : MeasurableSet D) :
    μ.real (f ⁻¹' D) = ν.real D := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply h.measurable hD, h.map_eq]

theorem fadingJointFailure_le (β : Measure B) (ν₁ ν₂ : Measure Z)
    [IsProbabilityMeasure β] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {A : Set B} {F G : Set (B × Z)}
    (hA : MeasurableSet A) (hF : MeasurableSet F) (hG : MeasurableSet G) :
    (β.prod (ν₁.prod ν₂)).real (fadingJointFailure A F G) ≤
      β.real A + ((β.prod ν₁).real F + (β.prod ν₂).real G) := by
  let μ := β.prod (ν₁.prod ν₂)
  have ha : MeasurePreserving Prod.fst μ β := measurePreserving_fst
  have h₁ : MeasurePreserving (fun z : B × Z × Z => (z.1,z.2.1)) μ (β.prod ν₁) :=
    (MeasurePreserving.id β).prod measurePreserving_fst
  have h₂ : MeasurePreserving (fun z : B × Z × Z => (z.1,z.2.2)) μ (β.prod ν₂) :=
    (MeasurePreserving.id β).prod measurePreserving_snd
  rw [← event_map ha hA, ← event_map h₁ hF, ← event_map h₂ hG]
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U] {C S n : ℕ}
local notation "Books" => Fin n → FadingBook U C S
local notation "Seeds" => Fin n → ℂ × ℂ
local notation "Obs" => Fin n → CoherentOutput

/-- The original word of a particular label pair. -/
noncomputable def fadingBookWord (c : Fin C) (s : Fin S) (b : Books) : Fin n → ℂ :=
  fun i => (b i c).2 s

theorem fadingBookWord_measurable (c : Fin C) (s : Fin S) :
    Measurable (fadingBookWord (U := U) (n := n) c s) := by
  unfold fadingBookWord
  fun_prop

set_option maxHeartbeats 500000 in
private theorem outage_iid {X : Type} [MeasurableSpace X] {β : Measure X}
    [IsProbabilityMeasure β] {ν : Measure ℂ} [IsProbabilityMeasure ν] {f : X → ℂ}
    (h : MeasurePreserving f β ν) (p : ℝ) :
    (Measure.pi fun _ : Fin n => β).real
        {b | (n : ℝ)*p < fadingWordEnergy (fun i => f (b i))} =
      (Measure.pi fun _ : Fin n => ν).real {x | (n : ℝ)*p < fadingWordEnergy x} := by
  have hw := measurePreserving_pi (fun _ : Fin n => β) (fun _ => ν)
    (f := fun _ => f) (fun _ => h)
  have hD : MeasurableSet {x : Fin n → ℂ | (n : ℝ)*p < fadingWordEnergy x} :=
    measurableSet_lt measurable_const (fadingWordEnergy_measurable n)
  rw [measureReal_def, measureReal_def, ← hw.map_eq, Measure.map_apply hw.measurable hD]
  rfl

theorem fadingBookWord_outage (ρ : Measure U) [IsProbabilityMeasure ρ]
    (P : Kernel U ℂ) [IsMarkovKernel P] (c : Fin C) (s : Fin S) (p : ℝ) :
    (Measure.pi fun _ : Fin n => fadingBookLaw ρ P C S).real
        {b | (n : ℝ)*p < fadingWordEnergy (fadingBookWord c s b)} =
      (Measure.pi fun _ : Fin n => P ∘ₘ ρ).real
        {x | (n : ℝ)*p < fadingWordEnergy x} := by
  exact outage_iid (n := n) (fadingBook_input ρ P c s) p

/-- For each fixed book, independent receiver seeds realize the physical
block channel used to define the probability of a joint decoding error. -/
theorem fadingBookWord_physical (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (c : Fin C) (s : Fin S) (b : Books) :
    MeasurePreserving (fun z : Seeds × Seeds =>
      (fadingBookObservation c s (b,z.1), fadingBookObservation c s (b,z.2)))
      ((Measure.pi fun _ : Fin n => μ₁.prod circularNoise).prod
        (Measure.pi fun _ : Fin n => μ₂.prod circularNoise))
      (fadingBroadcastBlockLaw μ₁ μ₂ (fadingBookWord c s b)) := by
  have h (μ : Measure ℂ) [IsProbabilityMeasure μ] :
      MeasurePreserving (fun z : Seeds => fadingBookObservation c s (b,z))
        (Measure.pi fun _ : Fin n => μ.prod circularNoise)
        (Measure.pi fun i : Fin n => fadingReceiverKernel μ (fadingBookWord c s b i)) := by
    refine measurePreserving_pi _ _
      (f := fun i => fadingSample (fadingBookWord c s b i)) (fun i => ?_)
    rw [fadingReceiverKernel_apply]
    exact ⟨by unfold fadingSample; fun_prop, rfl⟩
  exact (h μ₁).prod (h μ₂)

open Lean in
run_cmd do
  for result in #[``fadingJointFailure, ``fadingJointFailure_measurable,
      ``fadingJointFailure_le, ``fadingBookWord, ``fadingBookWord_measurable,
      ``fadingBookWord_outage, ``fadingBookWord_physical] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
