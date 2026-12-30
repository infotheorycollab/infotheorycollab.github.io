import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookObservationTransfer
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianIdealBookState

/-! The fixed-book error and leakage budgets after the physical peak clip. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Pack (M J : Type) (n : ℕ) := ((M × V n) × J) × (V n × V n)

variable {M J : Type} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}

/-- A fixed ideal book including both independent standard receiver noises. -/
def idealBookPrimitives (U : Measure M) (ν : Measure J) [IsProbabilityMeasure ν]
    (d : ℝ) (v : NNReal) (w : M × J → V n) : Measure (Pack M J n) :=
  ((U ⊗ₘ idealBookStateKernel ν d v w).map MeasurableEquiv.prodAssoc.symm).prod
    ((books (normalSD 1) n).prod (books (normalSD 1) n))

instance idealBookPrimitives_probability (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν] (d : ℝ) (v : NNReal)
    (w : M × J → V n) : IsProbabilityMeasure (idealBookPrimitives U ν d v w) := by
  unfold idealBookPrimitives
  have : IsProbabilityMeasure ((U ⊗ₘ idealBookStateKernel ν d v w).map
      MeasurableEquiv.prodAssoc.symm) :=
    (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable).mpr
      inferInstance
  infer_instance

/-- Comparing the actual intermediate and ideal books pays exactly the
message-weighted state covering discrepancy, even after adding noise. -/
theorem bookPrimitive_tv (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {r : ℝ} (hr : 0 < r) (k ℓ : ℝ) (w : M × J → V n) :
    let u := r+(k-ℓ)^2
    let a := Real.sqrt u
    let ρ := (k-ℓ)/a
    let c := Real.sqrt (r/u)
    let G := books (normalSD 1) n
    let cover := bookStateCoverKernel ν a 1 ρ c w
    let post := (bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)
    let mid := (((U.prod G) ⊗ₘ post).prod (G.prod G))
    tvDist mid (idealBookPrimitives U ν ((k-ℓ)/u) (r/u).toNNReal w) =
      ∑ m, (U {m}).toReal * tvDist (cover m) G := by
  intro u a ρ c G cover post mid
  have hc : 0 < c := by unfold c u; positivity
  have : IsMarkovKernel cover := bookStateCover_markov ν hν one_pos hc w
  have : IsMarkovKernel (bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c) :=
    bookPosteriorKernel_markov ν hν a 1 ρ c
  have : IsMarkovKernel post := inferInstanceAs (IsMarkovKernel
    ((bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)))
  have hIdeal : idealBookStateKernel ν ((k-ℓ)/u) (r/u).toNNReal w = cover ⊗ₖ post :=
    idealBookState_factor ν hν hr k ℓ w
  unfold idealBookPrimitives mid
  rw [hIdeal, Measure.compProd_assoc,
    ← Measure.compProd_const (μ := ((U.prod G) ⊗ₘ post)),
    ← Measure.compProd_const (μ := ((U ⊗ₘ cover) ⊗ₘ post)),
    tvDist_common_conditional_kernel, tvDist_comm]
  exact bookState_tv U ν hν one_pos hc w

/-- The shared posterior and peak clip transfer the ideal decoding error and
Eve TV with the same state-covering and energy-outage costs. -/
theorem clippedBook_bounds (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {r : ℝ} (hr : 0 < r) (P Q k ℓ A B : ℝ) (w : M × J → V n)
    (f : V n × V n → ℝ) (hf : Measurable f) (t : ℝ) (N₀ : Measure (V n)) :
    let u := r+(k-ℓ)^2
    let a := Real.sqrt u
    let ρ := (k-ℓ)/a
    let c := Real.sqrt (r/u)
    let G := books (normalSD 1) n
    let cover := bookStateCoverKernel ν a 1 ρ c w
    let post := (bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)
    let mid := (((U.prod G) ⊗ₘ post).prod (G.prod G))
    let ideal := idealBookPrimitives U ν ((k-ℓ)/u) (r/u).toNNReal w
    let clip := clippedBookObservations P Q ℓ A B w
    let obs := idealBookObservations ℓ A B w
    let err := {p : M × V n × V n | packingDecoder f t (p.2.1,w) ≠ some p.1}
    let eve := fun p : M × V n × V n => (p.1,p.2.2)
    let δ := ideal.real {x | (n:ℝ)*P < blockPower (rawBookInput Q ℓ w x)} +
      ∑ m, (U {m}).toReal * tvDist (cover m) G
    (mid.map clip).real err ≤ (ideal.map obs).real err + δ ∧
      tvDist ((mid.map clip).map eve) (U.prod N₀) / 2 ≤
        tvDist ((ideal.map obs).map eve) (U.prod N₀) / 2 + δ := by
  intro u a ρ c G cover post mid ideal clip obs err eve δ
  have : IsMarkovKernel (bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c) :=
    bookPosteriorKernel_markov ν hν a 1 ρ c
  have : IsMarkovKernel post := inferInstanceAs (IsMarkovKernel
    ((bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)))
  have : IsProbabilityMeasure mid := inferInstanceAs
    (IsProbabilityMeasure (((U.prod G) ⊗ₘ post).prod (G.prod G)))
  have : IsProbabilityMeasure ideal := idealBookPrimitives_probability U ν _ _ w
  have hPower : Measurable (blockPower (n := n)) := by unfold blockPower; fun_prop
  have hOut := measurableSet_lt (f := fun _ : Pack M J n => (n:ℝ)*P) measurable_const
    (hPower.comp (rawBookInput_measurable Q ℓ w))
  letI : MeasurableSpace (Option M) := ⊤
  letI : MeasurableSingletonClass (Option M) := ⟨fun _ => trivial⟩
  have hD := packingDecoder_measurable (M := M) (J := J) hf t
  have hE : MeasurableSet err :=
    (measurableSet_eq_fun (hD.comp (by fun_prop))
      ((measurable_of_countable (some : M → Option M)).comp measurable_fst)).compl
  have hV : Measurable eve := by unfold eve; fun_prop
  have hClip (x : Pack M J n) (hx : ¬ (n:ℝ)*P < blockPower (rawBookInput Q ℓ w x)) :
      clip x = obs x := clippedBookObservations_eq P Q ℓ A B w x (le_of_not_gt hx)
  have h := clipped_experiment_bounds mid ideal obs clip
    (idealBookObservations_measurable ℓ A B w)
    (clippedBookObservations_measurable P Q ℓ A B w) hOut hClip hE eve hV (U.prod N₀)
  have hTV : tvDist mid ideal = ∑ m, (U {m}).toReal * tvDist (cover m) G :=
    bookPrimitive_tv U ν hν hr k ℓ w
  have hTransfer : ideal.real {x | (n:ℝ)*P < blockPower (rawBookInput Q ℓ w x)} +
      2 * (tvDist mid ideal / 2) = δ := by
    unfold δ
    rw [hTV]
    ring
  simpa only [Function.comp_apply, hTransfer] using h

open Lean in
run_cmd do
  for decl in #[``idealBookPrimitives, ``idealBookPrimitives_probability, ``bookPrimitive_tv,
      ``clippedBook_bounds] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
