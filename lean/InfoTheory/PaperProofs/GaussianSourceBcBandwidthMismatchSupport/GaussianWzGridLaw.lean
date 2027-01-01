import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFiniteWynerZiv

/-! The actual product-space law of a finite quantized Gaussian test channel. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A finite prior pair on the given probability space is the PMF of the
measured quantizer. -/
def gaussianWzMeasuredPrior {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X × Y) (hf : Measurable f) : ProbDist (X × Y) :=
  letI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  cascadeFiniteLaw (μ.map f)

/-- Quantizing independent Gaussian test noise shifted by the first
quantized source value realizes the finite Markov channel law exactly. -/
theorem gaussianWzMeasuredPrior_quantized_gaussian_law {Ω X Y U : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype U]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X × Y) (hf : Measurable f) (m : X → ℝ)
    (q : ℝ → U) (hq : Measurable q) (v : ℝ≥0) :
    (μ.prod (gaussianReal 0 v)).map
      (fun z => ((f z.1).1, q (m (f z.1).1 + z.2), (f z.1).2)) =
      toMeasure (cascadeConditionalChannelJoint (gaussianWzMeasuredPrior μ f hf)
        (fun x _ => cascadeGaussianQuantizedOutput q hq (m x) v)) := by
  let b (x : X) (z : ℝ) := q (m x + z)
  let F (z : Ω × ℝ) := ((f z.1).1, b (f z.1).1 z.2, (f z.1).2)
  have hM : Measurable m := measurable_of_finite _
  have hb (x : X) : Measurable (b x) := hq.comp (measurable_const.add measurable_id)
  have hF : Measurable F := by
    unfold F b
    fun_prop
  have hB (x : X) : (gaussianReal 0 v).map (b x) = (gaussianReal (m x) v).map q := by
    let shift (z : ℝ) := m x + z
    have hShift : Measurable shift := measurable_const.add measurable_id
    have hLaw : (gaussianReal 0 v).map shift = gaussianReal (m x) v := by
      simpa only [shift, zero_add] using gaussianReal_map_const_add (μ := 0) (v := v) (m x)
    change (gaussianReal 0 v).map (q ∘ shift) = _
    exact (Measure.map_map hq hShift).symm.trans (congrArg (fun ν : Measure ℝ => ν.map q) hLaw)
  apply Measure.ext_of_singleton
  rintro ⟨x, u, y⟩
  change ((μ.prod (gaussianReal 0 v)).map F) {(x,u,y)} = _
  have hFiber : F ⁻¹' {(x,u,y)} = (f ⁻¹' {(x,y)}) ×ˢ (b x ⁻¹' {u}) := by
    ext z
    change ((f z.1).1, b (f z.1).1 z.2, (f z.1).2) = (x, u, y) ↔
      f z.1 = (x, y) ∧ b x z.2 = u
    constructor
    · intro hz
      have hx := congrArg Prod.fst hz
      have hu := congrArg (fun p : X × U × Y => p.2.1) hz
      have hy := congrArg (fun p : X × U × Y => p.2.2) hz
      change (f z.1).1 = x at hx
      change b (f z.1).1 z.2 = u at hu
      change (f z.1).2 = y at hy
      rw [hx] at hu
      exact ⟨Prod.ext hx hy, hu⟩
    · rintro ⟨hz, hu⟩
      rw [hz, hu]
  rw [Measure.map_apply hF (measurableSet_singleton _), hFiber, Measure.prod_prod,
    ← Measure.map_apply hf (measurableSet_singleton _),
    ← Measure.map_apply (hb x) (measurableSet_singleton _), hB, toMeasure_singleton]
  change _ = ENNReal.ofReal
    (((μ.map f) {(x,y)}).toReal * (((gaussianReal (m x) v).map q) {u}).toReal)
  have hPN : (μ.map f) {(x,y)} ≠ ∞ := by
    letI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    exact measure_ne_top _ _
  have hWN : ((gaussianReal (m x) v).map q) {u} ≠ ∞ := by
    letI : IsProbabilityMeasure ((gaussianReal (m x) v).map q) :=
      (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
    exact measure_ne_top _ _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hPN, ENNReal.ofReal_toReal hWN]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
