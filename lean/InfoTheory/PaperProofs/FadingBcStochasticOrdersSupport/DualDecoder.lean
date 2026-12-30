import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TestDecoder

/-! A two-test decoder with separate rival classes. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {A B Ω : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    {C S : ℕ}

/-- A measurable selector for the strong receiver. -/
theorem fadingDualDecoder [NeZero C] [NeZero S] {F : Set A} {G : Set B}
    (hf : MeasurableSet F) (hg : MeasurableSet G) :
    ∃ d : (Fin C × Fin S → A × B) → Fin C × Fin S, Measurable d ∧
      ∀ v w, d v ≠ w → v w ∉ F ×ˢ G ∨ ∃ u, u ≠ w ∧ v u ∈ F ×ˢ G := by
  classical
  let a : (Fin C × Fin S → A × B) → Fin C × Fin S → Bool :=
    fun v w => if v w ∈ F ×ˢ G then true else false
  let pick : (Fin C × Fin S → Bool) → Fin C × Fin S :=
    fun b => if h : ∃ i, b i = true then h.choose else (0,0)
  have ha : Measurable a := measurable_pi_iff.mpr fun i =>
    Measurable.ite ((measurable_pi_apply i) (hf.prod hg)) measurable_const measurable_const
  refine ⟨pick ∘ a, (measurable_of_countable pick).comp ha, ?_⟩
  intro v w hw
  by_cases h : v w ∈ F ×ˢ G
  · have hp : ∃ i, a v i = true := ⟨w, by simp only [a, ite_eq_left h]⟩
    have ht : a v (pick (a v)) = true := by
      unfold pick
      rw [dite_eq_left hp]
      exact hp.choose_spec
    exact Or.inr ⟨_, hw, by simpa [a, Function.comp] using ht⟩
  · exact Or.inl h

private theorem mapped_event {μ : Measure Ω} {P : Measure A}
    {f : Ω → A} (hf : MeasurePreserving f μ P)
    {F : Set A} (hs : MeasurableSet F) : μ.real (f ⁻¹' F) = P.real F := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf.measurable hs, hf.map_eq]

private theorem rival_events {I : Type} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Measure A) (D : Finset I) (v : I → Ω → A)
    {F : Set A} (hF : MeasurableSet F)
    (h : ∀ i ∈ D, MeasurePreserving (v i) μ Q) :
    μ.real (⋃ i ∈ D, (v i) ⁻¹' F) ≤ (D.card : ℝ) * Q.real F := by
  refine (measureReal_biUnion_finset_le D (fun i => v i ⁻¹' F)).trans ?_
  have he (i) (hi : i ∈ D) : μ.real (v i ⁻¹' F) = Q.real F := mapped_event (h i hi) hF
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]

/-- For a rival in the true cloud only the satellite test is needed.
For every other rival only the total-information test is needed. -/
theorem fadingDualDecoder_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P Q : Measure A) (R T : Measure B) {F : Set A} {G : Set B}
    (hf : MeasurableSet F) (hg : MeasurableSet G)
    (d : (Fin C × Fin S → A × B) → Fin C × Fin S)
    (hd : ∀ v w, d v ≠ w → v w ∉ F ×ˢ G ∨ ∃ u, u ≠ w ∧ v u ∈ F ×ˢ G)
    (v : Ω → Fin C × Fin S → A × B) (c : Fin C) (s : Fin S)
    (hP : MeasurePreserving (fun b => (v b (c,s)).1) μ P)
    (hQ : ∀ t, t ≠ s → MeasurePreserving (fun b => (v b (c,t)).1) μ Q)
    (hR : MeasurePreserving (fun b => (v b (c,s)).2) μ R)
    (hT : ∀ e, e ≠ c → ∀ t, MeasurePreserving (fun b => (v b (e,t)).2) μ T) :
    μ.real {b | d (v b) ≠ (c,s)} ≤
      (P.real Fᶜ + ((S - 1 : ℕ) : ℝ) * Q.real F) +
      (R.real Gᶜ + (((C - 1)*S : ℕ) : ℝ) * T.real G) := by
  let I := Finset.univ.erase s
  let J := (Finset.univ.erase c) ×ˢ (Finset.univ : Finset (Fin S))
  let A₀ := (fun b => (v b (c,s)).1) ⁻¹' Fᶜ
  let B₀ := (fun b => (v b (c,s)).2) ⁻¹' Gᶜ
  let A₁ := fun t b => (v b (c,t)).1
  let B₁ := fun i b => (v b i).2
  have hsub : {b | d (v b) ≠ (c,s)} ⊆
      (A₀ ∪ ⋃ i ∈ I, A₁ i ⁻¹' F) ∪ (B₀ ∪ ⋃ i ∈ J, B₁ i ⁻¹' G) := by
    intro b hb
    rcases hd _ _ hb with hm | ⟨⟨e,t⟩,hne,hb⟩
    · by_cases ha : (v b (c,s)).1 ∈ F
      · exact Or.inr (Or.inl (fun h => hm ⟨ha,h⟩))
      · exact Or.inl (Or.inl ha)
    · by_cases he : e = c
      · subst e
        have ht : t ≠ s := fun h => hne (by rw [h])
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨t, by simp [I,ht], hb.1⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨(e,t), by simp [J,he], hb.2⟩))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (mapped_event hP hf.compl).le ?_))
      ((measureReal_union_le _ _).trans (add_le_add (mapped_event hR hg.compl).le ?_))))
  · simpa [I] using rival_events μ Q I A₁ hf (fun i hi => hQ i (Finset.mem_erase.mp hi).1)
  · have h (i) (hi : i ∈ J) : MeasurePreserving (B₁ i) μ T :=
      hT i.1 (Finset.mem_erase.mp (Finset.mem_product.mp hi).1).1 i.2
    simpa [J] using rival_events μ T J B₁ hg h

open Lean in
run_cmd do
  for result in #[``fadingDualDecoder, ``fadingDualDecoder_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
