import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeLikelihood
import Mathlib.Probability.ConditionalProbability

/-! The standardized posterior threshold under the tail-conditioned
input and independent Gaussian observation noise. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The conditional input pair ((G,W)) given (G ge Δ). The second
coordinate retains its independent standard Gaussian law. -/
noncomputable def tailSpikeConditionedPair (Δ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1)[|Ici Δ]).prod (gaussianReal 0 1)

private theorem standardGaussianTail_pos (x : ℝ) : 0 < standardGaussianTail x := by
  have h := lt_of_lt_of_le (by positivity) (standard_gaussian_tail_lower (le_max_right x 0))
  exact h.trans_le (measureReal_mono (Ici_subset_Ici.mpr (le_max_left x 0)))

instance (Δ : ℝ) : IsProbabilityMeasure (tailSpikeConditionedPair Δ) := by
  unfold tailSpikeConditionedPair
  letI : IsProbabilityMeasure ((gaussianReal 0 1)[|Ici Δ]) :=
    cond_isProbabilityMeasure (fun h => (standardGaussianTail_pos Δ).ne' (by
      change ((gaussianReal 0 1) (Ici Δ)).toReal = 0
      rw [h, ENNReal.toReal_zero]))
  infer_instance

private theorem tail_conditioned_tail (Δ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ((gaussianReal 0 1)[|Ici Δ]).real (Ici (Δ+u)) =
      standardGaussianTail (Δ+u)/standardGaussianTail Δ := by
  have hs : Ici Δ ∩ Ici (Δ+u) = Ici (Δ+u) :=
    inter_eq_right.mpr (Ici_subset_Ici.mpr (le_add_of_nonneg_right hu))
  rw [measureReal_def, cond_apply measurableSet_Ici, hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  dsimp [standardGaussianTail,measureReal_def]
  ring

private theorem tail_conditioned_below (Δ : ℝ) :
    ((gaussianReal 0 1)[|Ici Δ]).real (Iio Δ) = 0 := by
  rw [measureReal_def, cond_apply measurableSet_Ici]
  rw [show Ici Δ ∩ Iio Δ = ∅ by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Iio, notMem_empty, iff_false]
    exact fun h => not_lt_of_ge h.1 h.2, measure_empty, mul_zero, ENNReal.toReal_zero]

private theorem standardGaussian_abs_tail {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {w : ℝ | t ≤ |w|} ≤ 2*Real.exp (-t^2/2) := by
  let μ := gaussianReal 0 1
  have hm : μ.map (fun w : ℝ => -w) = μ := by
    simpa only [μ, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hsym : μ.real (Iic (-t)) = μ.real (Ici t) := by
    have h := congrArg (fun ν : Measure ℝ => ν.real (Ici t)) hm
    rw [measureReal_def, Measure.map_apply (measurable_neg) measurableSet_Ici] at h
    change μ.real ((fun w : ℝ => -w) ⁻¹' Ici t) = _ at h
    rw [show (fun w : ℝ => -w) ⁻¹' Ici t = Iic (-t) by
      ext w
      simp only [mem_preimage, mem_Ici, mem_Iic]
      constructor <;> intro h <;> linarith] at h
    exact h
  have heq : {w : ℝ | t ≤ |w|} = Ici t ∪ Iic (-t) := by
    ext w
    rw [mem_setOf_eq, le_abs]
    simp only [mem_union, mem_Ici, mem_Iic]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  rw [heq]
  have h := measureReal_union_le (μ := μ) (Ici t) (Iic (-t))
  rw [hsym] at h
  have hu := standard_gaussian_tail_upper t
  rw [max_eq_left ht] at hu
  change μ.real (Ici t) ≤ _ at hu
  linarith only [h,hu]

/-- The exact posterior threshold ((Δ-widehat G)/sqrt v), written
using the physical input and its independent observation noise. -/
noncomputable def tailSpikePosteriorThreshold (v Δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt v*Δ - (1-v)/Real.sqrt v*(z.1-Δ) - Real.sqrt (1-v)*z.2

theorem tailSpikePosteriorThreshold_measurable (v Δ : ℝ) :
    Measurable (tailSpikePosteriorThreshold v Δ) := by
  unfold tailSpikePosteriorThreshold
  fun_prop

/-- Under the actual Gaussian tail-conditioned laws, the standardized
posterior threshold divided by Δ converges in probability to √v. -/
theorem tailSpikePosteriorThreshold_tendsto {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun Δ => (tailSpikeConditionedPair Δ).real
      {z | η < |tailSpikePosteriorThreshold v Δ z / Δ-Real.sqrt v|})
      atTop (𝓝 0) := by
  let a := (1-v)/Real.sqrt v
  let b := Real.sqrt (1-v)
  let C := 1+a+b
  let c := η/(2*C)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hv₁) (Real.sqrt_nonneg v)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have h₁ : Tendsto (fun Δ : ℝ => Real.exp (-Δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_id)
  have h₂ : Tendsto (fun Δ : ℝ => Real.exp (-(c*Δ)/2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (show -(c/2) < 0 by linarith)).mpr tendsto_id)
    convert h using 1
    ext x
    congr 1
    change -(c*x)/2 = -(c/2)*x
    ring
  have hlim := h₁.add (h₂.const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  filter_upwards [eventually_ge_atTop (1/c)] with Δ hΔ
  have hΔ₀ : 0 < Δ := (one_div_pos.mpr hc).trans_le hΔ
  have ht : 1 ≤ c*Δ := by
    have h := (div_le_iff₀ hc).mp hΔ
    linarith
  let μ := gaussianReal 0 1
  let P := μ[|Ici Δ]
  letI : IsProbabilityMeasure P :=
    cond_isProbabilityMeasure (fun h => (standardGaussianTail_pos Δ).ne' (by
      change (μ (Ici Δ)).toReal = 0
      rw [h, ENNReal.toReal_zero]))
  let D : Set (ℝ × ℝ) := {z | η < |tailSpikePosteriorThreshold v Δ z / Δ-Real.sqrt v|}
  let E := (Iio Δ ×ˢ (univ : Set ℝ)) ∪ (Ici (Δ+1) ×ˢ univ)
  let F := (univ : Set ℝ) ×ˢ {w : ℝ | c*Δ ≤ |w|}
  have hsub : D ⊆ E ∪ F := by
    intro z hz
    by_contra hn
    simp only [E, F, mem_union, mem_prod, mem_univ, and_true, true_and,
      mem_Iio, mem_Ici, mem_setOf_eq, not_or, not_lt, not_le] at hn
    have he : |z.1-Δ| ≤ c*Δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hn.1.1)]
      linarith [hn.1.2]
    have hw := hn.2.le
    have herr : |tailSpikePosteriorThreshold v Δ z / Δ-Real.sqrt v| ≤ η := by
      rw [show tailSpikePosteriorThreshold v Δ z / Δ-Real.sqrt v =
        (-a*(z.1-Δ) - b*z.2)/Δ by
          unfold tailSpikePosteriorThreshold a b
          field_simp [hΔ₀.ne'] <;> ring, abs_div, abs_of_pos hΔ₀]
      apply (div_le_iff₀ hΔ₀).mpr
      calc
        _ ≤ a*|z.1-Δ|+b*|z.2| := by
          simpa only [sub_eq_add_neg, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
            using abs_add_le (-a*(z.1-Δ)) (-(b*z.2))
        _ ≤ (a+b)*(c*Δ) := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left he ha) (mul_le_mul_of_nonneg_left hw hb)
        _ ≤ C*(c*Δ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc.le hΔ₀.le)
          dsimp [C]
          linarith
        _ ≤ η*Δ := by
          have hce : C*c = η/2 := by dsimp [c]; field_simp [hC.ne'] <;> ring
          rw [← mul_assoc,hce]
          nlinarith only [mul_nonneg hη.le hΔ₀.le]
    exact not_lt_of_ge herr hz
  have hE : (P.prod μ).real E ≤ Real.exp (-Δ) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, mul_one,
      tail_conditioned_below Δ, zero_add, tail_conditioned_tail Δ (by norm_num : (0:ℝ) ≤ 1)]
    simpa only [mul_one] using standard_gaussian_tail_overshoot hΔ₀.le (by norm_num : (0:ℝ) ≤ 1)
  have hF : (P.prod μ).real F ≤ 2*Real.exp (-(c*Δ)/2) := by
    unfold F
    rw [measureReal_prod_prod, probReal_univ, one_mul]
    refine (standardGaussian_abs_tail (mul_nonneg hc.le hΔ₀.le)).trans ?_
    have hs : c*Δ ≤ (c*Δ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ c*Δ by positivity) (sub_nonneg.mpr ht)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  change (P.prod μ).real D ≤ _
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hE hF))

/-- The positive-part limit of the posterior log-likelihood averaged
under the actual tail-conditioned Gaussian law. -/
theorem tailSpike_conditioned_log_limit {β v : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hv₀ : 0 < v) (hv₁ : v ≤ 1) :
    Tendsto (fun Δ => ∫ z, tailSpikeNormalizedLog β Δ (tailSpikePosteriorThreshold v Δ z)
      ∂tailSpikeConditionedPair Δ) atTop (𝓝 (max (β-v) 0)) :=
  tailSpikeNormalizedLog_expectation_limit tailSpikeConditionedPair (fun _ => inferInstance)
    (tailSpikePosteriorThreshold v) (tailSpikePosteriorThreshold_measurable v) hβ₀ hβ₁ hv₀
    (fun _ hη => tailSpikePosteriorThreshold_tendsto hv₀ hv₁ hη)

open Lean in
run_cmd do
  for result in #[``tailSpikePosteriorThreshold_measurable, ``tailSpikePosteriorThreshold_tendsto,
      ``tailSpike_conditioned_log_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
