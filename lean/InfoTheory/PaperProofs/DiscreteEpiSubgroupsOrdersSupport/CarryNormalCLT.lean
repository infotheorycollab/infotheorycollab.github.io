import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryIrwinHallLaw
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Standardized Irwin–Hall CDF convergence to the Gaussian CDF

Apply the central limit theorem to centered and standardized independent uniforms.
The measure identity for the Irwin–Hall law identifies the resulting CDFs with
the analytic CDFs used in the carry-channel formulas.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MeasureTheory ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

/-- Standard Gaussian CDF. -/
noncomputable def carryStdNormalCDF (x : ℝ) : ℝ :=
  ((gaussianReal 0 1) (Set.Iic x)).toReal

private theorem uniform_integral_eq_irwinHallOne (f : ℝ → ℝ) :
    (∫ x in Set.Ico (0 : ℝ) 1, f x) = ∫ x : ℝ, f x * irwinHallPDF 1 x := by
  rw [← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      simp [irwinHallPDF, hx.1, hx.2]
    · rw [Set.indicator_of_notMem hx]
      simp [irwinHallPDF, show ¬ (0 ≤ x ∧ x < 1) from hx]

private noncomputable def centerUniform (x : ℝ) : ℝ :=
  (x - 1 / 2) / Real.sqrt (1 / 12)

private theorem centerUniform_continuous : Continuous centerUniform :=
  (continuous_id.sub continuous_const).div_const _

private theorem centerUniform_integral_zero :
    (∫ x in Set.Ico (0 : ℝ) 1, centerUniform x) = 0 := by
  rw [uniform_integral_eq_irwinHallOne]
  have hf (x : ℝ) : centerUniform x * irwinHallPDF 1 x =
      ((x - 1 / 2) * irwinHallPDF 1 x) / Real.sqrt (1 / 12) := by unfold centerUniform; ring
  simp_rw [hf]
  rw [integral_div]
  have hm := (irwinHall_mean_and_var 1 (by norm_num)).1
  simpa using congrArg (fun y : ℝ => y / Real.sqrt (1 / 12)) hm

private theorem centerUniform_integral_sq_one :
    (∫ x in Set.Ico (0 : ℝ) 1, centerUniform x ^ 2) = 1 := by
  rw [uniform_integral_eq_irwinHallOne]
  have hf (x : ℝ) : centerUniform x ^ 2 * irwinHallPDF 1 x =
      ((x - 1 / 2) ^ 2 * irwinHallPDF 1 x) / (1 / 12) := by
    unfold centerUniform
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 12)]
    ring
  simp_rw [hf]
  rw [integral_div]
  have hm := (irwinHall_mean_and_var 1 (by norm_num)).2
  have hm' : (∫ x : ℝ, (x - 1 / 2) ^ 2 * irwinHallPDF 1 x) = 1 / 12 := by simpa using hm
  rw [hm', div_self (by norm_num)]

private theorem normalized_uniform_sum {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, centerUniform (X j ω) =
      (Real.sqrt ((n : ℝ) / 12))⁻¹ *
        ((∑ j ∈ Finset.range n, X j ω) - (n : ℝ) / 2) := by
  simp only [centerUniform, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Real.sqrt_div (Nat.cast_nonneg n)]
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  have hstd : 0 < Real.sqrt (1 / 12 : ℝ) := by positivity
  have h12 : 0 < Real.sqrt (12 : ℝ) := by positivity
  have hd : Real.sqrt (1 / 12 : ℝ) = (Real.sqrt (12 : ℝ))⁻¹ := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  rw [hd]
  field_simp [hn'.ne', h12.ne']

/-- Pointwise central limit theorem for the analytically defined normalized
Irwin–Hall CDFs. -/
theorem irwinHallNormalizedCDF_tendsto_stdNormal (x : ℝ) :
    Tendsto (fun n : ℕ => irwinHallNormalizedCDF (n + 1) x) atTop (𝓝 (carryStdNormalCDF x)) := by
  let U : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure U := by
    change IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1))
    rw [← irwinHallLaw_one]
    exact irwinHallLaw_mass_one (by norm_num)
  obtain ⟨Ω, mΩ, P, X, hXm, hXlaw, hXind, hP⟩ := exists_iid ℕ U
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hP
  let Y (j : ℕ) (ω : Ω) := centerUniform (X j ω)
  let Z (n : ℕ) (ω : Ω) := (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Y j ω
  have hYmean : (∫ ω, Y 0 ω ∂P) = 0 :=
    ((hXlaw 0).integral_comp centerUniform_continuous.aestronglyMeasurable).trans
      centerUniform_integral_zero
  have hYvar : (∫ ω, (Y 0 ^ 2) ω ∂P) = 1 :=
    ((hXlaw 0).integral_comp (centerUniform_continuous.pow 2).aestronglyMeasurable).trans
      centerUniform_integral_sq_one
  have hYind : iIndepFun Y P :=
    hXind.comp (fun _ => centerUniform) (fun _ => centerUniform_continuous.measurable)
  have hYid (j : ℕ) : IdentDistrib (Y j) (Y 0) P P := by
    have h : IdentDistrib (X j) (X 0) P P :=
      ⟨(hXlaw j).aemeasurable, (hXlaw 0).aemeasurable,
        (hXlaw j).map_eq.trans (hXlaw 0).map_eq.symm⟩
    exact h.comp centerUniform_continuous.measurable
  have hCLT : TendstoInDistribution Z atTop id (fun _ => P) (gaussianReal 0 1) :=
    tendstoInDistribution_inv_sqrt_mul_sum HasLaw.id hYmean hYvar hYind hYid
  have hfront : gaussianReal 0 1 (frontier (Set.Iic x)) = 0 := by
    apply measure_mono_null (frontier_Iic_subset x)
    exact (gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : ℝ≥0) ≠ 0))
      (measure_singleton x)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hCLT.tendsto (E := Set.Iic x)
    (by simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using hfront)
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic x))).tendsto.comp
    (show Tendsto (fun n => P.map (Z n) (Set.Iic x)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Iic x))) from by
        simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using ht)
  have hshift := hreal.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => (P.map (Z (n + 1)) (Set.Iic x)).toReal)
    atTop (𝓝 (carryStdNormalCDF x)) at hshift
  refine hshift.congr fun n => ?_
  let m := n + 1
  let d := Real.sqrt ((m : ℝ) / 12)
  let S (ω : Ω) := ∑ j ∈ Finset.range m, X j ω
  have hd : 0 < d := by dsimp [d, m]; positivity
  have hZ : Z m = fun ω => d⁻¹ * (S ω - (m : ℝ) / 2) :=
    funext (normalized_uniform_sum X (by dsimp [m]; omega))
  have hZm : Measurable (Z m) :=
    (Finset.measurable_fun_sum _ fun j _ => centerUniform_continuous.measurable.comp (hXm j)).const_mul _
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ => hXm j
  have hset : Z m ⁻¹' Set.Iic x = S ⁻¹' Set.Iic ((m : ℝ) / 2 + d * x) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, hZ]
    rw [inv_mul_le_iff₀ hd, sub_le_iff_le_add']
  have hSlaw := hasLaw_sum_uniform_irwinHall hXm hXlaw hXind m (by dsimp [m]; omega)
  change (P.map (Z m) (Set.Iic x)).toReal =
    irwinHallCDF m ((m : ℝ) / 2 + d * x)
  rw [Measure.map_apply hZm measurableSet_Iic, hset, ← Measure.map_apply hSm measurableSet_Iic,
    hSlaw.map_eq, irwinHallLaw_Iic, ENNReal.toReal_ofReal (irwinHallCDF_nonneg _ _)]

/-- The cumulative paired entropy CLT limit with the factor from the original
unnormalized scale. -/
theorem cpe_irwinHall_tendsto :
    Tendsto (fun n : ℕ => cpe (irwinHallCDF (n + 1)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (cpe carryStdNormalCDF / Real.sqrt 12)) :=
  cpe_irwinHall_tendsto_of_normalizedCDF irwinHallNormalizedCDF_tendsto_stdNormal

private theorem gaussianReal_standard_pos_of_volume_pos (s : Set ℝ)
    (hs : 0 < volume s) : 0 < gaussianReal 0 1 s := by
  rw [gaussianReal_apply _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
  apply (setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).mpr
  have hsupp : Function.support (gaussianPDF 0 1) = Set.univ :=
    Set.eq_univ_of_forall fun x => (gaussianPDF_pos 0 (by norm_num) x).ne'
  simpa only [hsupp, Set.univ_inter] using hs

private theorem carryStdNormalCDF_inside (x : ℝ) :
    0 < carryStdNormalCDF x ∧ carryStdNormalCDF x < 1 := by
  let N := gaussianReal 0 1
  have h₁ : 0 < volume (Set.Iic x) := by
    have hvol : 0 < volume (Set.Ioo (x - 1) x) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact hvol.trans_le (measure_mono fun _ h => h.2.le)
  have h₂ : 0 < volume (Set.Ioi x) := by
    have hvol : 0 < volume (Set.Ioo x (x + 1)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact hvol.trans_le (measure_mono fun _ h => h.1)
  have hN₁ : 0 < N (Set.Iic x) := gaussianReal_standard_pos_of_volume_pos _ h₁
  have hN₂ : 0 < N (Set.Ioi x) := gaussianReal_standard_pos_of_volume_pos _ h₂
  have hsum : N (Set.Iic x) + N (Set.Ioi x) = 1 := by
    simpa only [Set.compl_Iic, measure_univ] using
      (measure_add_measure_compl (μ := N) (s := Set.Iic x) measurableSet_Iic)
  have hR₁ := ENNReal.toReal_pos hN₁.ne' (measure_ne_top N (Set.Iic x))
  have hR₂ := ENNReal.toReal_pos hN₂.ne' (measure_ne_top N (Set.Ioi x))
  have hRsum := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top N (Set.Iic x)) (measure_ne_top N (Set.Ioi x)),
    ENNReal.toReal_one] at hRsum
  exact ⟨hR₁, by change (N (Set.Iic x)).toReal < 1; linarith only [hRsum, hR₂]⟩

/-- The positive constant in the cumulative paired entropy limit. -/
theorem cpe_stdNormal_div_sqrt_twelve_pos : 0 < cpe carryStdNormalCDF / Real.sqrt 12 := by
  have hmono : Monotone carryStdNormalCDF := by
    intro a b hab
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact measure_mono fun _ hy => hy.trans hab
  have hG (x : ℝ) : carryStdNormalCDF x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(carryStdNormalCDF_inside x).1.le, (carryStdNormalCDF_inside x).2.le⟩
  have hleft (x : ℝ) (hx : x < -1) : carryStdNormalCDF x ≤ 1 / x ^ 2 :=
    le_of_tendsto (irwinHallNormalizedCDF_tendsto_stdNormal x)
      (Eventually.of_forall fun n => irwinHallNormalizedCDF_left_tail
        (n := n + 1) (by omega) (by linarith))
  have hright (x : ℝ) (hx : 1 < x) : 1 - carryStdNormalCDF x ≤ 1 / x ^ 2 :=
    le_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (irwinHallNormalizedCDF_tendsto_stdNormal x))
      (Eventually.of_forall fun n => irwinHallNormalizedCDF_right_tail
        (n := n + 1) (by omega) (by linarith))
  have hi := integrable_binEnt_of_cdf_chebyshev hmono.measurable hG hleft hright
  have hp (x : ℝ) : 0 < binEnt (carryStdNormalCDF x) := by
    have h := carryStdNormalCDF_inside x
    unfold binEnt
    have h' := entTerm_nonneg (sub_nonneg.mpr h.2.le) (by linarith [h.1])
    apply add_pos_of_pos_of_nonneg _ h'
    unfold entTerm
    rw [ite_eq_right (not_le.mpr h.1)]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr h.1) (Real.log_neg h.1 h.2)
  have hsupp : Function.support (fun x => binEnt (carryStdNormalCDF x)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hp x).ne'
  apply div_pos _ (by positivity)
  unfold cpe
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi, hsupp, Real.volume_univ]
  exact bot_lt_top

/-- Cumulative paired entropy CLT with the carry order and positive limit
as stated in the manuscript. -/
theorem cpe_irwinHall_carry_limit :
    Tendsto (fun k : ℕ => cpe (irwinHallCDF (k - 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ))
      atTop (𝓝 (cpe carryStdNormalCDF / Real.sqrt 12)) ∧
      0 < cpe carryStdNormalCDF / Real.sqrt 12 := by
  have hshift : Tendsto (fun k : ℕ => k - 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun k hk => ?_⟩
    omega
  refine ⟨(cpe_irwinHall_tendsto.comp hshift).congr' ?_, cpe_stdNormal_div_sqrt_twelve_pos⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  dsimp only [Function.comp_apply]
  rw [show k - 2 + 1 = k - 1 by omega]

run_cmd do
  for result in #[``irwinHallNormalizedCDF_tendsto_stdNormal, ``cpe_irwinHall_tendsto,
      ``cpe_stdNormal_div_sqrt_twelve_pos, ``cpe_irwinHall_carry_limit] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
