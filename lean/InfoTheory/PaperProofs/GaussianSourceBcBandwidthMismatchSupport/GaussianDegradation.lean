import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations

/-! A degraded coupling for the channel observations at `s ≤ w`. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

abbrev DegradedSnrSample {P N1 N2 : ℝ} {k n : ℕ} (code : JsccCode 2 P (noisePair N1 N2) k n) :=
  DualSnrSample code × (Fin n → ℝ)

def degradedSnrMeasure {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) : Measure (DegradedSnrSample code) :=
  (dualSnrMeasure code).prod (awgnNoise n 1)

instance {P N1 N2 : ℝ} {k n : ℕ} (code : JsccCode 2 P (noisePair N1 N2) k n) :
    IsProbabilityMeasure (degradedSnrMeasure code) := by
  unfold degradedSnrMeasure
  infer_instance

/-- The standard Gaussian channel noise for the recoupled observation. -/
def mixedDegradationNoise {n : ℕ} (w s : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun j => Real.sqrt (s / w) * p.1 j + Real.sqrt (1 - s / w) * p.2 j

theorem mixedDegradationNoise_preserving {n : ℕ} {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hsw : s ≤ w) :
    MeasurePreserving (mixedDegradationNoise (n := n) w s)
      ((awgnNoise n 1).prod (awgnNoise n 1)) (awgnNoise n 1) := by
  let ν := awgnNoise n 1
  have hUnit : Real.sqrt (s / w) ^ 2 + Real.sqrt (1 - s / w) ^ 2 = 1 := by
    rw [Real.sq_sqrt (div_nonneg hs hw.le),
      Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hw).mpr hsw))]
    ring
  have hRotate := Bridge.measurePreserving_rot2D_awgnNoise (n := n)
    (Real.sqrt (s / w)) (Real.sqrt (1 - s / w)) hUnit (N := 1) zero_lt_one
  have hFirst : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
  exact hFirst.comp hRotate

/-- Keep the code and source-observation noises and replace the channel noise by
the Gaussian mixture that realizes degradation from `w` to `s`. -/
def mixDegradedSnrSample {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (w s : ℝ) (ω : DegradedSnrSample code) : DualSnrSample code :=
  (ω.1.1, (ω.1.2.1, mixedDegradationNoise w s (ω.1.2.2, ω.2)))

theorem mixDegradedSnrSample_preserving {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hsw : s ≤ w) :
    MeasurePreserving (mixDegradedSnrSample (code := code) w s)
      (degradedSnrMeasure code) (dualSnrMeasure code) := by
  let ν := awgnNoise n 1
  let σ := awgnNoise k 1
  have hAssoc := measurePreserving_prodAssoc code.prob (σ.prod ν) ν
  have hInner := (MeasurePreserving.id code.prob).prod (measurePreserving_prodAssoc σ ν ν)
  have hMix := (MeasurePreserving.id code.prob).prod
    ((MeasurePreserving.id σ).prod (mixedDegradationNoise_preserving (n := n) hw hs hsw))
  exact hMix.comp (hInner.comp hAssoc)

/-- A sample from the weak observation is garbled using fresh independent noise. -/
def degradedSnrObservation {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (t w s : ℝ) (ω : DegradedSnrSample code) : (Fin k → ℝ) × (Fin n → ℝ) :=
  let weak := dualSnrObservation (code := code) t w ω.1
  (weak.1, mixedDegradationNoise w s (weak.2, ω.2))

theorem degradedSnrObservation_eq {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) :
    dualSnrObservation (code := code) t s ∘ mixDegradedSnrSample w s =
      degradedSnrObservation t w s := by
  have hScale : Real.sqrt (s / w) * Real.sqrt w = Real.sqrt s := by
    rw [Real.sqrt_div hs, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw).ne']
  funext ω
  apply Prod.ext
  · rfl
  · funext j
    change Real.sqrt s * dualSnrStrongOutput ω.1 j +
        (Real.sqrt (s / w) * ω.1.2.2 j + Real.sqrt (1 - s / w) * ω.2 j) =
      Real.sqrt (s / w) * (Real.sqrt w * dualSnrStrongOutput ω.1 j + ω.1.2.2 j) +
        Real.sqrt (1 - s / w) * ω.2 j
    rw [← hScale]
    ring

/-- The code sample and the garbled weak observation have the same joint law as
the code sample and the canonical observation at the smaller SNR. -/
theorem degradedSnrObservation_jointLaw {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hsw : s ≤ w) :
    Measure.map (fun ω : DegradedSnrSample code => (ω.1.1, degradedSnrObservation t w s ω))
        (degradedSnrMeasure code) =
      Measure.map (fun ω : DualSnrSample code => (ω.1, dualSnrObservation t s ω))
        (dualSnrMeasure code) := by
  have hMix := mixDegradedSnrSample_preserving code hw hs hsw
  have hObs := dualSnrObservation_measurable code t s
  rw [← hMix.map_eq, Measure.map_map (measurable_fst.prodMk hObs) hMix.measurable]
  congr 1
  funext ω
  exact Prod.ext rfl (congrFun (degradedSnrObservation_eq code t hw hs).symm ω)

/-- Conditional expectation pulls back under a measure-preserving map when the
conditioning sigma-algebra is also pulled back. -/
theorem condExp_comp_of_measurePreserving {A B : Type*} [mA : MeasurableSpace A]
    [mB : MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : A → B} (hf : MeasurePreserving f μ ν)
    {m : MeasurableSpace B} (hm : m ≤ mB) {Y : B → ℝ} (hY : Integrable Y ν) :
    μ[Y ∘ f | m.comap f] =ᵐ[μ] ν[Y | m] ∘ f := by
  letI : MeasurableSpace B := mB
  have hPullback : m.comap f ≤ mA := (MeasurableSpace.comap_mono hm).trans hf.measurable.comap_le
  have hComp : @Measurable A B (m.comap f) m f := Measurable.of_comap_le le_rfl
  have hCond : Integrable (ν[Y | m]) ν := integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hPullback (hf.integrable_comp_of_integrable hY)
    (fun _ _ _ => (hf.integrable_comp_of_integrable hCond).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable hComp).aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hCondMap : AEStronglyMeasurable (ν[Y | m]) (Measure.map f μ) := by
    rw [hf.map_eq]
    exact hCond.aestronglyMeasurable
  have hYMap : AEStronglyMeasurable Y (Measure.map f μ) := by
    rw [hf.map_eq]
    exact hY.aestronglyMeasurable
  change (∫ x in f ⁻¹' u, ν[Y | m] (f x) ∂μ) = ∫ x in f ⁻¹' u, Y (f x) ∂μ
  rw [← setIntegral_map (hm u hu) hCondMap hf.measurable.aemeasurable,
    ← setIntegral_map (hm u hu) hYMap hf.measurable.aemeasurable, hf.map_eq]
  exact setIntegral_condExp hm hY hu

/-- Conditioning on independent product noise preserves the conditional mean of
the first coordinate. Each measurable section has the same two integrals. -/
theorem condExp_prod_fst {A B : Type*} [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {m : MeasurableSpace A} (hm : m ≤ mA) {Y : A → ℝ} (hY : Integrable Y μ) :
    let joint := @Measure.prod A B mA mB μ ν
    joint[Y ∘ Prod.fst | m.prod mB] =ᵐ[joint] μ[Y | m] ∘ Prod.fst := by
  intro joint
  letI : MeasurableSpace A := mA
  let Z := μ[Y | m]
  have hZ : Integrable Z μ := integrable_condExp
  have hFst : @Measurable (A × B) A (m.prod mB) m Prod.fst := @measurable_fst A B m mB
  have hProd : m.prod mB ≤ inferInstanceAs (MeasurableSpace (A × B)) :=
    MeasurableSpace.prod_mono hm le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hProd (hY.comp_fst ν)
    (fun _ _ _ => (hZ.comp_fst ν).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable hFst).aestronglyMeasurable).symm
  intro s hs _
  have hsAmbient := hProd s hs
  change (∫ ω in s, Z ω.1 ∂(μ.prod ν)) = ∫ ω in s, Y ω.1 ∂(μ.prod ν)
  rw [← integral_indicator hsAmbient, ← integral_indicator hsAmbient,
    integral_prod_symm _ ((hZ.comp_fst ν).indicator hsAmbient),
    integral_prod_symm _ ((hY.comp_fst ν).indicator hsAmbient)]
  apply integral_congr_ae
  filter_upwards with b
  let slice : Set A := (fun a => (a, b)) ⁻¹' s
  have hSection : MeasurableSet[m] slice := (@measurable_prodMk_right A B m mB b) hs
  have hIndicator (f : A → ℝ) :
      (fun a => s.indicator (fun p => f p.1) (a, b)) = slice.indicator f := by
    funext a
    by_cases ha : (a, b) ∈ s
    · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ slice from ha)]
    · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ slice from ha)]
  rw [hIndicator Z, hIndicator Y, integral_indicator (hm _ hSection), integral_indicator (hm _ hSection)]
  exact setIntegral_condExp hm hY hSection

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
