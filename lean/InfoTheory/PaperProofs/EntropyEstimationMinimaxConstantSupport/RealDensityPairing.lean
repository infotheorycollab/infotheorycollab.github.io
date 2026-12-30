import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineWitnessApproximation

/-! Signed-density pairing for the inverse-cosine witness. -/
open Filter MeasureTheory Real Set
open scoped ENNReal NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem realDensityPositiveFinite (μ : Measure ℝ) {ψ : ℝ → ℝ}
    (hi : Integrable ψ μ) :
    IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (ψ z)) := by
  apply isFiniteMeasure_withDensity
  have he : (∫⁻ z, ENNReal.ofReal (ψ z) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (max (ψ z) 0) ∂μ := by simp
  have hp : Integrable (fun z => max (ψ z) 0) μ := hi.pos_part
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  exact ENNReal.ofReal_ne_top

private theorem realDensity_eq (μ : Measure ℝ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hi : Integrable ψ μ) :
    haveI := realDensityPositiveFinite μ hi
    haveI := realDensityPositiveFinite μ (ψ := fun z => -ψ z) hi.neg
    μ.withDensityᵥ ψ = (μ.withDensity fun z => ENNReal.ofReal (ψ z)).toSignedMeasure -
      (μ.withDensity fun z => ENNReal.ofReal (-ψ z)).toSignedMeasure := by
  let instP : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (ψ z)) :=
    realDensityPositiveFinite μ hi
  let instQ : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (-ψ z)) :=
    realDensityPositiveFinite μ (ψ := fun z => -ψ z) hi.neg
  ext s hs
  rw [withDensityᵥ_apply hi hs, Measure.toSignedMeasure_sub_apply hs]
  have hp : ((μ.withDensity fun z => ENNReal.ofReal (ψ z)).real s) =
      ∫ z in s, max (ψ z) 0 ∂μ := by
    have hm : Measurable (fun z => max (ψ z) 0) := hψ.max measurable_const
    rw [measureReal_def, withDensity_apply _ hs,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun z => le_max_right (ψ z) 0))
        hm.aestronglyMeasurable]
    simp
  have hn : ((μ.withDensity fun z => ENNReal.ofReal (-ψ z)).real s) =
      ∫ z in s, max (-ψ z) 0 ∂μ := by
    have hm : Measurable (fun z => max (-ψ z) 0) := hψ.neg.max measurable_const
    rw [measureReal_def, withDensity_apply _ hs,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun z => le_max_right (-ψ z) 0))
        hm.aestronglyMeasurable]
    simp
  have hpos : Integrable (fun z => max (ψ z) 0) (μ.restrict s) := hi.pos_part.restrict
  have hneg : Integrable (fun z => max (-ψ z) 0) (μ.restrict s) := hi.neg.pos_part.restrict
  rw [hp,hn, ← integral_sub hpos hneg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ψ z = max (ψ z) 0 - max (-ψ z) 0
    by_cases hz : 0 ≤ ψ z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · have hzn := neg_pos.mpr (lt_of_not_ge hz)
      rw [max_eq_right (le_of_not_ge hz), max_eq_left hzn.le, zero_sub, neg_neg]

private theorem signedReal_integrable_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (σ : SignedMeasure ℝ) {f : ℝ → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) : σ.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation σ]
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

private theorem realDensity_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure ℝ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hi : Integrable ψ μ) {f : ℝ → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ᵛ z, f z ∂<•(μ.withDensityᵥ ψ)) = ∫ z, ψ z • f z ∂μ := by
  let p := μ.withDensity (fun z => ENNReal.ofReal (ψ z))
  let q := μ.withDensity (fun z => ENNReal.ofReal (-ψ z))
  let instP : IsFiniteMeasure p := realDensityPositiveFinite μ hi
  let instQ : IsFiniteMeasure q := realDensityPositiveFinite μ (ψ := fun z => -ψ z) hi.neg
  have he : μ.withDensityᵥ ψ = p.toSignedMeasure - q.toSignedMeasure :=
    realDensity_eq μ hψ hi
  rw [he, VectorMeasure.integral_sub_vectorMeasure (signedReal_integrable_bounded _ hf hC)
    (signedReal_integrable_bounded _ hf hC), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  dsimp only [p,q]
  have hnMeas : Measurable (fun z => ENNReal.ofReal (-ψ z)) := hψ.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hψ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hnMeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  have hmax (z : ℝ) : max (ψ z) 0 - max (-ψ z) 0 = ψ z := by
    by_cases hz : 0 ≤ ψ z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · have hzn := neg_pos.mpr (lt_of_not_ge hz)
      rw [max_eq_right (le_of_not_ge hz), max_eq_left hzn.le, zero_sub, neg_neg]
  have hInt {g : ℝ → ℝ} (hg : Measurable g) (hgI : Integrable g μ) :
      Integrable (fun z => g z • f z) μ := by
    have hI : Integrable (fun z => ‖g z‖ * C) μ := hgI.norm.mul_const C
    refine hI.mono' (hg.smul hf).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
  have hmP : Measurable (fun z => max (ψ z) 0) := hψ.max measurable_const
  have hmQ : Measurable (fun z => max (-ψ z) 0) := hψ.neg.max measurable_const
  rw [← integral_sub (hInt hmP hi.pos_part) (hInt hmQ hi.neg.pos_part)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change max (ψ z) 0 • f z - max (-ψ z) 0 • f z = ψ z • f z
    rw [← sub_smul, hmax]

/-- An even integrable density defines an even signed measure. -/
theorem realDensity_even (g : ℝ → ℝ) (hi : Integrable g)
    (heven : ∀ x, g (-x) = g x) :
    ((volume : Measure ℝ).withDensityᵥ g).map (fun x => -x) =
      (volume : Measure ℝ).withDensityᵥ g := by
  ext A hA
  rw [VectorMeasure.map_apply _ measurable_neg hA,
    withDensityᵥ_apply hi (measurable_neg hA), withDensityᵥ_apply hi hA]
  calc
    (∫ x in (fun x : ℝ => -x) ⁻¹' A, g x) =
        ∫ x in (fun x : ℝ => -x) ⁻¹' A, g (-x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (heven x).symm)
    _ = ∫ x in A, g x :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        measurableEmbedding_neg g A

/-- The cosine transform of an integrable signed density is its usual cosine integral. -/
theorem realSignedCosineTransform_withDensity (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable g) (s : ℝ) :
    realSignedCosineTransform ((volume : Measure ℝ).withDensityᵥ g) s =
      ∫ r : ℝ, g r * cos (s*r) := by
  unfold realSignedCosineTransform
  rw [realDensity_integral volume hg hi (by fun_prop : Measurable (fun r : ℝ => cos (s*r)))
    (C := 1) (fun r => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)]
  simp only [smul_eq_mul]

/-- An even density whose cosine integral is the planar projected spectrum
is exactly the projected planar signed measure. -/
theorem evenRealProjection_eq_density (σ : SignedMeasure ℂ) (g : ℝ → ℝ)
    (hg : Measurable g) (hi : Integrable g) (heven : ∀ x, g (-x) = g x)
    (hcos : ∀ s : ℝ, (∫ r : ℝ, g r * cos (s*r)) =
      (planarWitnessFourier σ (s : ℂ)).re) :
    (volume : Measure ℝ).withDensityᵥ g = evenRealProjection σ := by
  apply evenRealProjection_eq_of_cosine σ _ (realDensity_even g hi heven)
  intro s
  rw [realSignedCosineTransform_withDensity g hg hi, hcos s]

run_cmd do
  for declaration in #[``realDensity_even, ``realSignedCosineTransform_withDensity, ``evenRealProjection_eq_density] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
