module
public import InfoTheory.External.ProbabilityApproximation.ChenShao.UniformBerryEsseen

@[expose] public section

/-! The uniform Berry–Esseen bound from the port of Asher Yan's
`ProbabilityApproximation`, with strict CDFs for laws that may have atoms. -/

namespace InfoTheory.External.ProbabilityApproximation

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem measureReal_Iio_eq_cdf_leftLim (P : Measure ℝ) [IsProbabilityMeasure P]
    (x : ℝ) : P.real (Iio x) = leftLim (cdf P : ℝ → ℝ) x := by
  have hnonneg : 0 ≤ leftLim (cdf P : ℝ → ℝ) x :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((monotone_cdf P).tendsto_leftLim x) (cdf_nonneg P)
  calc
    P.real (Iio x) = (cdf P).measure.real (Iio x) := by rw [measure_cdf P]
    _ = leftLim (cdf P : ℝ → ℝ) x := by
      rw [measureReal_def, (cdf P).measure_Iio (tendsto_cdf_atBot P) x,
        sub_zero, ENNReal.toReal_ofReal hnonneg]

/-- A Berry–Esseen bound for strict CDFs of sums of independent random variables,
normalized to total variance one. -/
theorem uniform_left_cdf_bound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX₂ : ∀ i, MemLp (X i) 2 μ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hVar : ∑ i, variance (X i) μ = 1)
    (hX₃ : ∀ i, Integrable (fun ω => |X i ω| ^ 3) μ) (x : ℝ) :
    |μ.real {ω | (∑ i, X i ω) < x} - (gaussianReal 0 1).real (Iio x)| ≤
      30 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ := by
  classical
  let f := fun ω => ∑ i, X i ω
  have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ => hX i
  let P := μ.map f
  haveI : IsProbabilityMeasure P := inferInstance
  change |μ.real (f ⁻¹' Iio x) - (gaussianReal 0 1).real (Iio x)| ≤ _
  rw [← map_measureReal_apply hf measurableSet_Iio]
  change |P.real (Iio x) - (gaussianReal 0 1).real (Iio x)| ≤ _
  rw [measureReal_Iio_eq_cdf_leftLim, measureReal_Iio_eq_cdf_leftLim]
  have hlim := (((monotone_cdf P).tendsto_leftLim x).sub
    ((monotone_cdf (gaussianReal 0 1)).tendsto_leftLim x)).abs
  apply le_of_tendsto hlim
  filter_upwards [] with y
  simpa only [P, f, thirdMomentBerryEsseenConstant, thirdMomentSum] using
    uniformBerryEsseen_thirdMoment hX₂ hX hIndep hMean hVar hX₃ y

run_cmd do
  let axioms ← Lean.collectAxioms ``uniform_left_cdf_bound
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "uniform_left_cdf_bound depends on disallowed axioms: {extra}"

end InfoTheory.External.ProbabilityApproximation
