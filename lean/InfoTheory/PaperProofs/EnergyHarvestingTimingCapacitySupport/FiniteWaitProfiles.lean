import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedPhysicalEntropy

/-! A finite list of realized wait profiles bounds the alphabet of the
countable causal strategy obtained by encoding those profiles. -/

noncomputable section

open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The code law assigns zero mass to every code outside the given list of
realized profiles, so the actual causal strategy uses at most that many letters. -/
theorem MeasurableCausalLaw.encodedProfileStrategy_support {q : ℝ} {α : Type*}
    [MeasurableSpace α] (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (P : Finset (Fin n → ℕ))
    (hP : ∀ᵐ a ∂(L.auxiliaryLaw : Measure α), L.waitProfile n a ∈ P) :
    (L.encodedProfileStrategy hq0 hq1 n).SupportLe P.card := by
  classical
  let S := P.image (Encodable.encode : (Fin n → ℕ) → ℕ)
  refine ⟨S, Finset.card_image_le, fun u hu => ?_⟩
  have hSubset : L.encodedWaitProfile n ⁻¹' ({u} : Set ℕ) ⊆ {a | L.waitProfile n a ∉ P} := by
    intro a ha haP
    exact hu (Finset.mem_image.mpr ⟨L.waitProfile n a, haP, ha⟩)
  change ((Measure.map (L.encodedWaitProfile n) (L.auxiliaryLaw : Measure α)) {u}).toReal = 0
  rw [Measure.map_apply (L.measurable_encodedWaitProfile n) (measurableSet_singleton _),
    measure_mono_null hSubset (ae_iff.mp hP), ENNReal.toReal_zero]

/-- When the original law transmits immediately at and above the cutoff,
encoding the retained window leaves its full timing rate unchanged. -/
theorem MeasurableCausalLaw.encodedProfileStrategy_rate_eq {q : ℝ} {α : Type*}
    [MeasurableSpace α] (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hTail : ∀ a g, n ≤ g → L.wait a g = g) :
    (L.encodedProfileStrategy hq0 hq1 n).rate = L.mutualInfo / L.mean := by
  let D := L.encodedProfileStrategy hq0 hq1 n
  have hWait (a : α) : L.truncateWait n a = L.wait a := by
    funext g
    by_cases hg : g < n
    · simp [MeasurableCausalLaw.truncateWait, MeasurableCausalLaw.waitProfile, hg]
    · simp [MeasurableCausalLaw.truncateWait, hg, hTail a g (le_of_not_gt hg)]
  have hOut (t : ℕ) : D.outP t = L.output t := by
    change (∑' u, L.encodedProfileWeight n u * causalWaitMass q (MeasurableCausalLaw.decodedWait n u) t) = _
    rw [L.encodedProfile_output hq0 hq1 n t]
    simp only [hWait, MeasurableCausalLaw.output]
  let f (u : ℕ) := ∑' t, negMulLog (D.condOut u t)
  let ν := (L.encodedProfileLaw n : Measure ℕ)
  have hMeas : Measurable f := measurable_of_countable _
  have hRow (a : α) (t : ℕ) : D.condOut (L.encodedWaitProfile n a) t =
      causalWaitMass q (L.wait a) t := by
    change causalWaitMass q (MeasurableCausalLaw.decodedWait n (L.encodedWaitProfile n a)) t = _
    rw [show MeasurableCausalLaw.decodedWait n (L.encodedWaitProfile n a) = L.wait a from
      (funext (L.decodedWait_encodedProfile n a)).trans (hWait a)]
  have hComp : f ∘ L.encodedWaitProfile n = fun a => (L.conditionalOutputDist hq0 hq1 a).entropy := by
    funext a
    simp only [Function.comp_apply, f, DistN.entropy, MeasurableCausalLaw.conditionalOutputDist, hRow]
  have hInt : Integrable f ν :=
    (integrable_map_measure hMeas.aestronglyMeasurable (L.measurable_encodedWaitProfile n).aemeasurable).mpr
      (hComp.symm ▸ (L.conditionalOutputDist_integrable hq0 hq1).2.2)
  have hSum : (∫ u, f u ∂ν) = ∑' u, D.prob u * f u := by
    simpa only [D, MeasurableCausalLaw.encodedProfileStrategy, MeasurableCausalLaw.encodedProfileWeight,
      ν, measureReal_def, smul_eq_mul] using integral_countable hInt
  have hCond : (∑' u, D.prob u * f u) =
      ∫ a, ∑' t, negMulLog (causalWaitMass q (L.wait a) t) ∂(L.auxiliaryLaw : Measure α) := by
    rw [← hSum]
    change (∫ u, f u ∂Measure.map (L.encodedWaitProfile n) (L.auxiliaryLaw : Measure α)) = _
    rw [integral_map (L.measurable_encodedWaitProfile n).aemeasurable hMeas.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (congrFun hComp))
  change D.rate = L.mutualInfo / L.mean
  simp only [DiscreteStrategy.rate, DiscreteStrategy.mutualInfo, DiscreteStrategy.meanT, hOut,
    MeasurableCausalLaw.mutualInfo, MeasurableCausalLaw.mean]
  rw [show (∑' u, D.prob u * (∑' t, negMulLog (D.condOut u t))) = _ from hCond]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``MeasurableCausalLaw.encodedProfileStrategy_support,
      ``MeasurableCausalLaw.encodedProfileStrategy_rate_eq] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
