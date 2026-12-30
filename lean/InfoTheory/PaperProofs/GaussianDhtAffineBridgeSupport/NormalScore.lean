import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Gibbs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The normal score of a scalar law

For an atomless law `μ` on the line with distribution function `F`, the normal score is
`S = Φ⁻¹ ∘ F`. It has the standard normal law under `μ`, and its correlation with the identity is
at least the entropy-power ratio of `μ`. Nothing is differentiated: the correlation is
`∫ φ (S x) dx` by Fubini, and Gibbs' inequality against the density `φ ∘ S` finishes. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal Topology

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The standard normal law. -/
abbrev stdNormal : Measure ℝ := gaussianReal 0 1

/-- The standard normal density. -/
def stdPdf (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem stdPdf_eq (x : ℝ) : stdPdf x = (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := by
  simp [stdPdf, gaussianPDFReal]

theorem stdPdf_pos (x : ℝ) : 0 < stdPdf x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem continuous_stdPdf : Continuous stdPdf := by
  have : stdPdf = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := funext stdPdf_eq
  rw [this]; fun_prop

theorem hasDerivAt_stdPdf (x : ℝ) : HasDerivAt stdPdf (-(x * stdPdf x)) x := by
  have h : stdPdf = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := funext stdPdf_eq
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  convert (h1.exp).const_mul ((√(2 * π))⁻¹) using 1
  ring

theorem tendsto_stdPdf_atTop : Tendsto stdPdf atTop (𝓝 0) := by
  have h : stdPdf = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := funext stdPdf_eq
  rw [h]
  have h1 : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot := by
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun x => ?_
    simp only [Function.comp_apply]; ring
  simpa using (tendsto_exp_atBot.comp h1).const_mul ((√(2 * π))⁻¹)

theorem stdNormal_eq : stdNormal = volume.withDensity (fun x => ENNReal.ofReal (stdPdf x)) := by
  rw [stdNormal, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl

theorem integral_stdNormal (f : ℝ → ℝ) : ∫ x, f x ∂stdNormal = ∫ x, stdPdf x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

theorem integrable_id_stdNormal : Integrable (fun x : ℝ => x) stdNormal :=
  (memLp_id_gaussianReal 1).integrable le_rfl

theorem integrable_sq_stdNormal : Integrable (fun x : ℝ => x ^ 2) stdNormal :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integral_id_stdNormal : ∫ x : ℝ, x ∂stdNormal = 0 := integral_id_gaussianReal

theorem integral_sq_stdNormal : ∫ x : ℝ, x ^ 2 ∂stdNormal = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id'] at h
  simpa using h

/-- The truncated first moment of the standard normal law is its density. -/
theorem setIntegral_Ioi_stdNormal (c : ℝ) : ∫ x in Ioi c, x ∂stdNormal = stdPdf c := by
  have hint : Integrable (fun x : ℝ => stdPdf x * x) := by
    have h := integrable_id_stdNormal
    rw [stdNormal_eq, integrable_withDensity_iff_integrable_smul'
      (continuous_stdPdf.measurable.ennreal_ofReal) (by simp)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal (stdPdf_pos x).le]
  have h1 : ∫ x in Ioi c, x ∂stdNormal = ∫ x in Ioi c, stdPdf x * x := by
    rw [← integral_indicator measurableSet_Ioi, integral_stdNormal,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioi c <;> simp [hx]
  rw [h1]
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (m := 0)
    (f := fun x => -stdPdf x) (f' := fun x => stdPdf x * x)
    (fun x _ => by
      convert (hasDerivAt_stdPdf x).neg using 1
      ring) hint.integrableOn (by simpa using tendsto_stdPdf_atTop.neg)
  rw [h2]; ring

/-! ### The distribution function and its inverse -/

/-- A distribution function without atoms is continuous. -/
theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h : (cdf μ).measure {x} = 0 := by rw [measure_cdf]; exact measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (by linarith)

theorem noAtoms_of_ac {μ : Measure ℝ} (h : μ ≪ stdNormal) : NullSingletonClass μ :=
  ⟨fun x => h (by have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero; simp)⟩

/-- The standard normal distribution function. -/
def stdCdf (x : ℝ) : ℝ := cdf stdNormal x

theorem strictMono_stdCdf : StrictMono stdCdf := by
  intro x y hxy
  unfold stdCdf
  rw [cdf_eq_real, cdf_eq_real]
  have hd : Disjoint (Iic x) (Ioc x y) := by
    rw [Set.disjoint_left]; intro z hz hz'; exact absurd hz'.1 (not_lt.mpr hz)
  have hu : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy.le).symm
  rw [hu, measureReal_union hd measurableSet_Ioc]
  have hpos : 0 < stdNormal.real (Ioc x y) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [pos_iff_ne_zero]
    intro h0
    have := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  linarith

theorem continuous_stdCdf : Continuous stdCdf := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact continuous_cdf_of_noAtoms stdNormal

theorem exists_stdCdf_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ s, stdCdf s = p :=
  mem_range_of_exists_le_of_exists_ge continuous_stdCdf
    (((tendsto_cdf_atBot stdNormal).eventually_le_const h0).exists)
    (((tendsto_cdf_atTop stdNormal).eventually_const_le h1).exists)

/-- The standard normal quantile, set to zero outside the range of the distribution function. -/
def stdQuantile : ℝ → ℝ := Function.extend stdCdf id (fun _ => 0)

theorem stdQuantile_stdCdf (s : ℝ) : stdQuantile (stdCdf s) = s :=
  strictMono_stdCdf.injective.extend_apply _ _ s

theorem stdCdf_stdQuantile {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : stdCdf (stdQuantile p) = p := by
  obtain ⟨s, rfl⟩ := exists_stdCdf_eq h0 h1
  rw [stdQuantile_stdCdf]

theorem measurable_stdQuantile : Measurable stdQuantile :=
  (continuous_stdCdf.measurableEmbedding strictMono_stdCdf.injective).measurable_extend
    measurable_id measurable_const

/-- The normal score of a law on the line. -/
def normalScore (μ : Measure ℝ) (x : ℝ) : ℝ := stdQuantile (cdf μ x)

theorem measurable_normalScore (μ : Measure ℝ) : Measurable (normalScore μ) :=
  measurable_stdQuantile.comp (monotone_cdf μ).measurable

/-- The signed layer-cake kernel, whose integral over the level recovers the point. -/
def layerKernel (x y : ℝ) : ℝ := (if x < y then 1 else 0) - (if x < 0 then 1 else 0)

theorem measurable_layerKernel : Measurable (fun p : ℝ × ℝ => layerKernel p.1 p.2) :=
  (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
    measurable_const).sub (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const)

theorem layerKernel_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    (fun x => layerKernel x y) = (Ico 0 y).indicator (fun _ => 1) := by
  ext x
  simp only [layerKernel, indicator, mem_Ico]
  by_cases h1 : x < y <;> by_cases h2 : x < 0
  · rw [if_pos h1, if_pos h2, if_neg (by rintro ⟨h, -⟩; linarith)]; norm_num
  · rw [if_pos h1, if_neg h2, if_pos ⟨not_lt.mp h2, h1⟩]; norm_num
  · exact absurd (lt_of_lt_of_le h2 hy) h1
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.2)]; norm_num

theorem layerKernel_of_neg {y : ℝ} (hy : y < 0) :
    (fun x => layerKernel x y) = (Ico y 0).indicator (fun _ => -1) := by
  ext x
  simp only [layerKernel, indicator, mem_Ico]
  by_cases h1 : x < y <;> by_cases h2 : x < 0
  · rw [if_pos h1, if_pos h2, if_neg (by rintro ⟨h, -⟩; linarith)]; norm_num
  · exact absurd (h1.trans hy) h2
  · rw [if_neg h1, if_pos h2, if_pos ⟨not_lt.mp h1, h2⟩]; norm_num
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h2 h.2)]; norm_num

theorem integrable_layerKernel (y : ℝ) : Integrable (fun x => layerKernel x y) volume := by
  rcases le_or_gt 0 y with hy | hy
  · rw [layerKernel_of_nonneg hy]
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  · rw [layerKernel_of_neg hy]
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

theorem integral_layerKernel (y : ℝ) : ∫ x, layerKernel x y = y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [layerKernel_of_nonneg hy, integral_indicator_const _ measurableSet_Ico]; simp [hy]
  · rw [layerKernel_of_neg hy, integral_indicator_const _ measurableSet_Ico]; simp [hy.le]

theorem integral_norm_layerKernel (y : ℝ) : ∫ x, ‖layerKernel x y‖ = |y| := by
  rcases le_or_gt 0 y with hy | hy
  · have h : (fun x => ‖layerKernel x y‖) = fun x => layerKernel x y := by
      ext x
      have h1 := congrFun (layerKernel_of_nonneg hy) x
      rw [h1]
      by_cases hx : x ∈ Ico 0 y <;> simp [hx]
    rw [h, integral_layerKernel, abs_of_nonneg hy]
  · have h : (fun x => ‖layerKernel x y‖) = fun x => -layerKernel x y := by
      ext x
      have h1 := congrFun (layerKernel_of_neg hy) x
      rw [h1]
      by_cases hx : x ∈ Ico y 0 <;> simp [hx]
    rw [h, integral_neg, integral_layerKernel, abs_of_neg hy]

/-- Fubini for a centered test function against the identity. -/
theorem integral_mul_eq_layer (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : ℝ → ℝ}
    (hSm : Measurable S) (hSi : Integrable S μ) (hS0 : ∫ x, S x ∂μ = 0)
    (hxS : Integrable (fun x => x * S x) μ) :
    Integrable (fun x => ∫ y in Ioi x, S y ∂μ) volume ∧
    ∫ x, x * S x ∂μ = ∫ x, ∫ y in Ioi x, S y ∂μ := by
  have hGm : Measurable (fun p : ℝ × ℝ => S p.2 * layerKernel p.1 p.2) :=
    (hSm.comp measurable_snd).mul measurable_layerKernel
  have hG : Integrable (fun p : ℝ × ℝ => S p.2 * layerKernel p.1 p.2) (volume.prod μ) := by
    have hsec : ∀ y, Integrable (fun x => S y * layerKernel x y) volume :=
      fun y => Integrable.const_mul (integrable_layerKernel y) (S y)
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).mpr ⟨ae_of_all _ hsec, ?_⟩
    have he : (fun y => ∫ x, ‖S y * layerKernel x y‖) = fun y => ‖y * S y‖ := by
      ext y
      simp only [norm_mul]
      rw [integral_const_mul, integral_norm_layerKernel, mul_comm, Real.norm_eq_abs y]
    rw [he]; exact hxS.norm
  have hinner (x : ℝ) : ∫ y, S y * layerKernel x y ∂μ = ∫ y in Ioi x, S y ∂μ := by
    have h1 : (fun y => S y * layerKernel x y) =
        fun y => (Ioi x).indicator S y - S y * (if x < 0 then 1 else 0) := by
      ext y
      by_cases h : x < y <;> simp [layerKernel, h, indicator, mul_sub]
    rw [h1, integral_sub (hSi.indicator measurableSet_Ioi) (hSi.mul_const _), integral_mul_const,
      hS0, zero_mul, sub_zero, integral_indicator measurableSet_Ioi]
  refine ⟨hG.integral_prod_left.congr (ae_of_all _ hinner), ?_⟩
  calc ∫ x, x * S x ∂μ = ∫ y, (∫ x, S y * layerKernel x y) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        change y * S y = ∫ x, S y * layerKernel x y
        rw [integral_const_mul, integral_layerKernel, mul_comm]
    _ = ∫ x, ∫ y, S y * layerKernel x y ∂μ :=
        (integral_integral_swap (f := fun x y => S y * layerKernel x y) hG).symm
    _ = _ := integral_congr_ae (ae_of_all _ hinner)

section Atomless

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem measure_cdf_le {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    μ {x | cdf μ x ≤ p} = ENNReal.ofReal p := by
  have hc := continuous_cdf_of_noAtoms μ
  obtain ⟨c, hcp⟩ : ∃ c, cdf μ c = p := mem_range_of_exists_le_of_exists_ge hc
    (((tendsto_cdf_atBot μ).eventually_le_const h0).exists)
    (((tendsto_cdf_atTop μ).eventually_const_le h1).exists)
  -- the largest point of the level set
  let T := {x | cdf μ x ≤ p}
  have hcl : IsClosed T := isClosed_le hc continuous_const
  have hne : T.Nonempty := ⟨c, hcp.le⟩
  obtain ⟨B, hB⟩ : ∃ B, p < cdf μ B := ((tendsto_cdf_atTop μ).eventually_const_lt h1).exists
  have hbd : BddAbove T := ⟨B, fun x hx => by
    by_contra h
    exact absurd ((monotone_cdf μ) (not_le.mp h).le) (not_le.mpr (lt_of_le_of_lt hx hB))⟩
  have hm : sSup T ∈ T := hcl.csSup_mem hne hbd
  have hT : T = Iic (sSup T) := by
    ext x
    exact ⟨fun hx => le_csSup hbd hx, fun hx => ((monotone_cdf μ) hx).trans hm⟩
  have hval : cdf μ (sSup T) = p :=
    le_antisymm hm (hcp ▸ (monotone_cdf μ) (le_csSup hbd hcp.le))
  change μ T = _
  rw [hT, ← ofReal_cdf, hval]

theorem ae_cdf_mem_Ioo : ∀ᵐ x ∂μ, 0 < cdf μ x ∧ cdf μ x < 1 := by
  have hz : ∀ᵐ x ∂μ, 0 < cdf μ x := by
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    let p : ℝ := min ε (1/2)
    have hp0 : 0 < p := lt_min (by exact_mod_cast hε) (by norm_num)
    have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    calc μ {x | ¬ 0 < cdf μ x} ≤ μ {x | cdf μ x ≤ p} :=
          measure_mono fun x hx => (not_lt.mp hx).trans hp0.le
      _ = ENNReal.ofReal p := measure_cdf_le μ hp0 hp1
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = 0 + ε := by simp
  have ho : ∀ᵐ x ∂μ, cdf μ x < 1 := by
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    let p : ℝ := min ε (1/2)
    have hp0 : 0 < p := lt_min (by exact_mod_cast hε) (by norm_num)
    have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hm : MeasurableSet {x | cdf μ x ≤ 1 - p} :=
      measurableSet_le (monotone_cdf μ).measurable measurable_const
    calc μ {x | ¬ cdf μ x < 1} ≤ μ {x | cdf μ x ≤ 1 - p}ᶜ :=
          measure_mono fun x hx => by
            simp only [mem_compl_iff, mem_ofPred_eq, not_le]
            have := not_lt.mp hx
            linarith
      _ = 1 - ENNReal.ofReal (1 - p) := by
          rw [prob_compl_eq_one_sub hm, measure_cdf_le μ (by linarith) (by linarith)]
      _ = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = 0 + ε := by simp
  filter_upwards [hz, ho] with x h1 h2 using ⟨h1, h2⟩

/-- The normal score has the standard normal law. -/
theorem map_normalScore : μ.map (normalScore μ) = stdNormal := by
  have hprob : IsProbabilityMeasure (μ.map (normalScore μ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_normalScore μ).aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun s => ?_
  have hs0 : 0 < stdCdf s :=
    lt_of_le_of_lt (cdf_nonneg stdNormal (s - 1)) (strictMono_stdCdf (by linarith))
  have hs1 : stdCdf s < 1 :=
    lt_of_lt_of_le (strictMono_stdCdf (show s < s + 1 by linarith)) (cdf_le_one stdNormal (s + 1))
  rw [Measure.map_apply (measurable_normalScore μ) measurableSet_Iic, ← ofReal_cdf]
  change _ = ENNReal.ofReal (stdCdf s)
  rw [← measure_cdf_le μ hs0 hs1]
  refine measure_congr ?_
  filter_upwards [ae_cdf_mem_Ioo μ] with x hx
  change normalScore μ x ≤ s ↔ cdf μ x ≤ stdCdf s
  rw [← strictMono_stdCdf.le_iff_le, normalScore, stdCdf_stdQuantile hx.1 hx.2]

theorem integrable_normalScore_sq : Integrable (fun x => normalScore μ x ^ 2) μ := by
  have h := integrable_sq_stdNormal
  rw [← map_normalScore μ] at h
  exact h.comp_measurable (measurable_normalScore μ)

theorem integral_normalScore_sq : ∫ x, normalScore μ x ^ 2 ∂μ = 1 := by
  rw [← integral_sq_stdNormal, ← map_normalScore μ,
    integral_map (measurable_normalScore μ).aemeasurable (by fun_prop)]

theorem integrable_normalScore : Integrable (normalScore μ) μ := by
  have h := integrable_id_stdNormal
  rw [← map_normalScore μ] at h
  exact h.comp_measurable (measurable_normalScore μ)

theorem integral_normalScore : ∫ x, normalScore μ x ∂μ = 0 := by
  rw [← integral_id_stdNormal, ← map_normalScore μ,
    integral_map (measurable_normalScore μ).aemeasurable (by fun_prop)]

/-- The upper-tail mean of the score is the normal density at the score. -/
theorem setIntegral_normalScore {x : ℝ} (h0 : 0 < cdf μ x) (h1 : cdf μ x < 1) :
    ∫ y in Ioi x, normalScore μ y ∂μ = stdPdf (normalScore μ x) := by
  rw [← setIntegral_Ioi_stdNormal]
  conv_rhs => rw [← map_normalScore μ]
  rw [setIntegral_map measurableSet_Ioi (by fun_prop) (measurable_normalScore μ).aemeasurable]
  refine setIntegral_congr_set ?_
  -- the level set of the distribution function at `x` has no mass above `x`
  have hlevel : μ {y | cdf μ y ≤ cdf μ x} = μ (Iic x) := by
    rw [measure_cdf_le μ h0 h1, ofReal_cdf]
  have hsub : Iic x ⊆ {y | cdf μ y ≤ cdf μ x} := fun y hy => (monotone_cdf μ) hy
  have hae : (Iic x : Set ℝ) =ᵐ[μ] {y | cdf μ y ≤ cdf μ x} :=
    ae_eq_of_subset_of_measure_ge hsub hlevel.le measurableSet_Iic.nullMeasurableSet
      (measure_ne_top _ _)
  filter_upwards [hae, ae_cdf_mem_Ioo μ] with y hy hy'
  have hy2 : (y ≤ x) ↔ (cdf μ y ≤ cdf μ x) := hy
  change x < y ↔ normalScore μ x < normalScore μ y
  refine Iff.trans ?_ (strictMono_stdCdf.lt_iff_lt (a := normalScore μ x) (b := normalScore μ y))
  rw [normalScore, normalScore, stdCdf_stdQuantile h0 h1,
    stdCdf_stdQuantile hy'.1 hy'.2, ← not_le, ← not_le, hy2]

/-- Correlation of the score with the identity, as an integral of truncated means. -/
theorem integral_mul_normalScore (hx2 : Integrable (fun x : ℝ => x ^ 2) μ) :
    Integrable (fun x => x * normalScore μ x) μ ∧
    Integrable (fun x => ∫ y in Ioi x, normalScore μ y ∂μ) volume ∧
    ∫ x, x * normalScore μ x ∂μ = ∫ x, ∫ y in Ioi x, normalScore μ y ∂μ := by
  have hSm := measurable_normalScore μ
  have hxS : Integrable (fun x => x * normalScore μ x) μ := by
    refine ((hx2.add (integrable_normalScore_sq μ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|x| - |normalScore μ x|), sq_abs x, sq_abs (normalScore μ x),
      abs_nonneg x, abs_nonneg (normalScore μ x)]
  exact ⟨hxS, integral_mul_eq_layer μ hSm (integrable_normalScore μ) (integral_normalScore μ) hxS⟩

/-- Truncated means of the score are nonnegative at every threshold. -/
theorem setIntegral_normalScore_nonneg (x : ℝ) : 0 ≤ ∫ y in Ioi x, normalScore μ y ∂μ := by
  rcases eq_or_lt_of_le (cdf_nonneg μ x) with h0 | h0
  · have hz : μ (Iic x) = 0 := by rw [← ofReal_cdf, ← h0]; simp
    have : ∫ y in Ioi x, normalScore μ y ∂μ = ∫ y, normalScore μ y ∂μ := by
      rw [← setIntegral_univ (μ := μ)]
      refine setIntegral_congr_set ?_
      rw [← compl_Iic]
      exact (compl_mem_ae_iff.mpr hz |> eventuallyEqSet_univ.mpr)
    rw [this, integral_normalScore]
  · rcases eq_or_lt_of_le (cdf_le_one μ x) with h1 | h1
    · have hz : μ (Ioi x) = 0 := by
        rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, h1]; simp
      rw [Measure.restrict_eq_zero.mpr hz]; simp
    · rw [setIntegral_normalScore μ h0 h1]; exact (stdPdf_pos _).le

/-- **Monotone coupling inequality.** The normal score correlates with the identity at least as
strongly as the entropy power of the law allows, with entropy written relative to `N(0,1)`. -/
theorem exp_le_integral_mul_normalScore (hx2 : Integrable (fun x : ℝ => x ^ 2) μ)
    (hkl : klDiv μ stdNormal ≠ ∞) :
    exp ((∫ x, x ^ 2 ∂μ) / 2 - 1 / 2 - (klDiv μ stdNormal).toReal) ≤
      ∫ x, x * normalScore μ x ∂μ := by
  obtain ⟨-, hTi, hTe⟩ := integral_mul_normalScore μ hx2
  let T : ℝ → ℝ := fun x => ∫ y in Ioi x, normalScore μ y ∂μ
  have hT0 : ∀ x, 0 ≤ T x := setIntegral_normalScore_nonneg μ
  have hTm : Measurable T := by
    have h : StronglyMeasurable (fun x : ℝ => ∫ y, (Ioi x).indicator (normalScore μ) y ∂μ) := by
      refine StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ => (Ioi p.1).indicator (normalScore μ) p.2) ?_
      refine Measurable.stronglyMeasurable ?_
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((measurable_normalScore μ).comp measurable_snd) measurable_const
    have he : T = fun x : ℝ => ∫ y, (Ioi x).indicator (normalScore μ) y ∂μ := by
      ext x; exact (integral_indicator measurableSet_Ioi).symm
    rw [he]; exact h.measurable
  let g : ℝ → ℝ := fun x => T x / stdPdf x
  have hgm : Measurable g := hTm.div continuous_stdPdf.measurable
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (hT0 x) (stdPdf_pos x).le
  have hmul (x : ℝ) : stdPdf x * g x = T x := mul_div_cancel₀ _ (stdPdf_pos x).ne'
  have hgi : Integrable g stdNormal := by
    rw [stdNormal_eq, integrable_withDensity_iff_integrable_smul'
      (continuous_stdPdf.measurable.ennreal_ofReal) (by simp)]
    refine hTi.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (stdPdf_pos x).le]; exact (hmul x).symm
  have hgZ : ∫ x, g x ∂stdNormal = ∫ x, x * normalScore μ x ∂μ := by
    rw [integral_stdNormal, hTe]; exact integral_congr_ae (ae_of_all _ hmul)
  have hlogeq : ∀ᵐ x ∂μ, 0 < g x ∧ log (g x) = x ^ 2 / 2 - normalScore μ x ^ 2 / 2 := by
    filter_upwards [ae_cdf_mem_Ioo μ] with x hx
    have h1 : T x = stdPdf (normalScore μ x) := setIntegral_normalScore μ hx.1 hx.2
    refine ⟨div_pos (h1 ▸ stdPdf_pos _) (stdPdf_pos x), ?_⟩
    have hc : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
    change log (T x / stdPdf x) = _
    rw [h1, log_div (stdPdf_pos _).ne' (stdPdf_pos _).ne', stdPdf_eq, stdPdf_eq,
      log_mul hc.ne' (exp_pos _).ne', log_mul hc.ne' (exp_pos _).ne', log_exp, log_exp]
    ring
  have hS2 := integrable_normalScore_sq μ
  have hli : Integrable (fun x => log (g x)) μ :=
    ((hx2.div_const 2).sub (hS2.div_const 2)).congr (hlogeq.mono fun x hx => hx.2.symm)
  obtain ⟨hZ, hG⟩ := integral_log_le_klDiv_add_log hkl hgm hg0 hgi (hlogeq.mono fun x hx => hx.1) hli
  have hval : ∫ x, log (g x) ∂μ = (∫ x, x ^ 2 ∂μ) / 2 - 1 / 2 := by
    rw [integral_congr_ae (hlogeq.mono fun x hx => hx.2),
      integral_sub (hx2.div_const 2) (hS2.div_const 2), integral_div, integral_div,
      integral_normalScore_sq]
  rw [hval, hgZ] at hG
  rw [hgZ] at hZ
  rw [← le_log_iff_exp_le hZ]
  linarith

end Atomless

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
