import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Lean.Util.CollectAxioms

/-! The standard normal distribution function and its interior quantiles. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

noncomputable def standardNormalCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem standardNormalCdf_continuous : Continuous standardNormalCdf := by
  let μ := gaussianReal 0 1
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  apply continuous_iff_continuousAt.2
  intro x
  have hAtom : ENNReal.ofReal (cdf μ x - Function.leftLim (cdf μ) x) = 0 := by
    rw [← StieltjesFunction.measure_singleton,measure_cdf]
    exact measure_singleton x
  have hEq : Function.leftLim (cdf μ) x = cdf μ x :=
    le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
      (sub_nonpos.1 (ENNReal.ofReal_eq_zero.1 hAtom))
  have hLeft := (Monotone.continuousWithinAt_Iio_iff_leftLim_eq (cdf μ).mono).2 hEq
  have h := hLeft.union ((cdf μ).right_continuous x)
  rw [Iio_union_Ici, continuousWithinAt_univ] at h
  exact h

theorem standardNormalCdf_strictMono : StrictMono standardNormalCdf := by
  intro a b hab
  let μ := gaussianReal 0 1
  have hVol : 0 < volume (Ioc a b) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  have hμ : 0 < μ (Ioc a b) := pos_iff_ne_zero.2 fun h =>
    hVol.ne' (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0) h)
  rw [← measure_cdf μ,StieltjesFunction.measure_Ioc] at hμ
  exact sub_pos.1 (ENNReal.ofReal_pos.1 hμ)

theorem standardNormalCdf_mem_Ioo (x : ℝ) : standardNormalCdf x ∈ Ioo 0 1 :=
  ⟨(cdf_nonneg _ (x-1)).trans_lt (standardNormalCdf_strictMono (by linarith)),
    (standardNormalCdf_strictMono (show x<x+1 by linarith)).trans_le (cdf_le_one _ (x+1))⟩

theorem exists_standardNormalCdf_eq {R : ℝ} (hR : R ∈ Ioo 0 1) :
    ∃ q, standardNormalCdf q = R := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (eventually_lt_nhds hR.1)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (eventually_gt_nhds hR.2)).exists
  have hOrder : a ≤ b := by
    by_contra! h
    exact (not_lt_of_ge (standardNormalCdf_strictMono h).le) (ha.trans hb)
  have hMid := intermediate_value_Icc hOrder standardNormalCdf_continuous.continuousOn
    (show R ∈ Icc (standardNormalCdf a) (standardNormalCdf b) from ⟨ha.le,hb.le⟩)
  obtain ⟨q,_,hq⟩ := hMid
  exact ⟨q,hq⟩

open Lean in
run_cmd do
  for name in #[``standardNormalCdf_continuous, ``standardNormalCdf_strictMono,
      ``standardNormalCdf_mem_Ioo, ``exists_standardNormalCdf_eq] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
