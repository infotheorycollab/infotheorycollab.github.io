import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Moments.MGFAnalytic
import Lean.Util.CollectAxioms

/-! From the right derivative of the information-density log moment to a likelihood power moment. -/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem likelihood_power_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < 1 + s) :
    r ^ (1 + s) = r * Real.exp (s * Real.log r) := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h, zero_mul, Real.zero_rpow (by linarith : 1 + s ≠ 0)]
  rw [Real.rpow_add h, Real.rpow_one, Real.rpow_def_of_pos h, mul_comm (Real.log r) s]

/-- Exponential information-density moments under the joint law are power moments
of the likelihood ratio under the reference law. This includes zero likelihood ratios. -/
theorem likelihood_power_moment_of_logMoment (hac : μ ≪ ν) {s : ℝ} (hs : 0 < s)
    (hint : Integrable (fun x => Real.exp (s * llr μ ν x)) μ) :
    Integrable (fun x => (μ.rnDeriv ν x).toReal ^ (1 + s)) ν ∧
      (∫ x, (μ.rnDeriv ν x).toReal ^ (1 + s) ∂ν) = ∫ x, Real.exp (s * llr μ ν x) ∂μ := by
  have hfun : (fun x => (μ.rnDeriv ν x).toReal ^ (1 + s)) =
      fun x => (μ.rnDeriv ν x).toReal * Real.exp (s * llr μ ν x) := by
    funext x
    exact likelihood_power_eq ENNReal.toReal_nonneg (by linarith)
  rw [hfun]
  exact ⟨(integrable_toReal_rnDeriv_mul_iff hac).mpr hint, integral_toReal_rnDeriv_mul hac⟩

private theorem expMoment_integrable_of_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : Integrable (fun x => Real.exp (t * llr μ ν x)) μ) :
    Integrable (fun x => Real.exp (s * llr μ ν x)) μ := by
  have hm : Measurable (fun x => Real.exp (s * llr μ ν x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_llr μ ν))
  refine ((integrable_const 1).add h).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_total 0 (llr μ ν x) with hpos | hneg
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst hpos)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs hneg)).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _))

/-- For an absolutely continuous probability law, the negative half exponent of
the log likelihood is always integrable. The density factor is then its square root. -/
theorem information_density_negative_half_integrable (hac : μ ≪ ν) :
    Integrable (fun x => Real.exp (-(1 / 2 : ℝ) * llr μ ν x)) μ := by
  let r := fun x => (μ.rnDeriv ν x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hSqrt : Integrable (fun x => Real.sqrt (r x)) ν := by
    refine ((integrable_const 1).add (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν))).mono'
      (Real.continuous_sqrt.measurable.comp hr).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (r x) ≤ 1 + r x
    have hr0 : 0 ≤ r x := ENNReal.toReal_nonneg
    have hSq := Real.sq_sqrt hr0
    nlinarith only [hSq, sq_nonneg (Real.sqrt (r x) - 1), hr0]
  have hIdentity : (fun x => Real.sqrt (r x)) =
      fun x => r x * Real.exp (-(1 / 2 : ℝ) * llr μ ν x) := by
    funext x
    calc
      _ = r x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = r x ^ (1 + -(1 / 2 : ℝ)) := by norm_num
      _ = _ := likelihood_power_eq ENNReal.toReal_nonneg (by norm_num)
  rw [hIdentity] at hSqrt
  exact (integrable_toReal_rnDeriv_mul_iff hac).mp hSqrt

/-- A positive exponential moment of the log likelihood guarantees finite KL and the
derivative at zero of its log moment, with no extra assumption on the negative tail. -/
theorem information_logMoment_derivative (hac : μ ≪ ν)
    (hMoment : ∃ t > 0, Integrable (fun x => Real.exp (t * llr μ ν x)) μ) :
    klDiv μ ν ≠ ∞ ∧
      HasDerivWithinAt (fun t => Real.log (∫ x, Real.exp (t * llr μ ν x) ∂μ))
        (klDiv μ ν).toReal (Set.Ici 0) 0 := by
  obtain ⟨t, ht, hInt⟩ := hMoment
  have hNeg := information_density_negative_half_integrable hac
  have hPos : t ∈ integrableExpSet (llr μ ν) μ := hInt
  have hLow : -(1 / 2 : ℝ) ∈ integrableExpSet (llr μ ν) μ := hNeg
  have hSeg := convex_integrableExpSet.segment_subset hLow hPos
  rw [segment_eq_Icc (by linarith)] at hSeg
  have hInterior : 0 ∈ interior (integrableExpSet (llr μ ν) μ) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds (by norm_num) ht) hSeg)
  have hFin : klDiv μ ν ≠ ∞ :=
    klDiv_ne_top_iff.mpr ⟨hac, integrable_of_mem_interior_integrableExpSet hInterior⟩
  have hD : HasDerivAt (mgf (llr μ ν) μ) (klDiv μ ν).toReal 0 := by
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    simpa only [zero_mul, Real.exp_zero, mul_one] using hasDerivAt_mgf hInterior
  have hAtZero : mgf (llr μ ν) μ 0 = 1 := by simp [mgf]
  have hLog := hD.log (by rw [hAtZero]; exact one_ne_zero)
  rw [hAtZero, div_one] at hLog
  exact ⟨hFin, hLog.hasDerivWithinAt⟩

/-- A finite positive information-density exponential moment and a right derivative
below the requested threshold give an integrable likelihood power moment below that threshold. -/
theorem exists_likelihood_power_moment (hac : μ ≪ ν) {I a : ℝ} (hIa : I < a)
    (hmoment : ∃ t > 0, Integrable (fun x => Real.exp (t * llr μ ν x)) μ)
    (hderiv : HasDerivWithinAt (fun t => Real.log (∫ x, Real.exp (t * llr μ ν x) ∂μ))
      I (Set.Ici 0) 0) :
    ∃ s > 0, Integrable (fun x => (μ.rnDeriv ν x).toReal ^ (1 + s)) ν ∧
      (∫ x, (μ.rnDeriv ν x).toReal ^ (1 + s) ∂ν) ≤ Real.exp (s * a) := by
  obtain ⟨t, ht, hint⟩ := hmoment
  let ψ : ℝ → ℝ := fun s => Real.log (∫ x, Real.exp (s * llr μ ν x) ∂μ)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ : HasDerivWithinAt ψ I (Set.Ici 0) 0 := hderiv
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨h, hn⟩
      exact lt_of_le_of_ne h (Ne.symm hn)
    · intro h
      exact ⟨h.le, h.ne'⟩
  have hLim := hasDerivWithinAt_iff_tendsto_slope.mp hψ
  rw [hset] at hLim
  have hSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht)
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hSlope, hsSmall, hsPos⟩ :=
    ((hLim.eventually (Iio_mem_nhds hIa)).and (hSmall.and hPos)).exists
  change slope ψ 0 s < a at hSlope
  rw [slope_def_field, sub_zero, hψ0, sub_zero] at hSlope
  have hψs : ψ s < s * a := by
    simpa only [mul_comm] using (div_lt_iff₀ hsPos).mp hSlope
  have hExp := expMoment_integrable_of_lt hsPos.le hsSmall.le hint
  obtain ⟨hPower, hEq⟩ := likelihood_power_moment_of_logMoment hac hsPos hExp
  refine ⟨s, hsPos, hPower, ?_⟩
  have hPositive : 0 < ∫ x, Real.exp (s * llr μ ν x) ∂μ := mgf_pos hExp
  have hlt := Real.exp_lt_exp.mpr hψs
  change Real.exp (Real.log (∫ x, Real.exp (s * llr μ ν x) ∂μ)) < Real.exp (s * a) at hlt
  rw [Real.exp_log hPositive] at hlt
  rw [hEq]
  exact hlt.le

/-- A channel's likelihood ratio against the product of its marginals has a version
normalized over inputs at every output. Altering rows on a null set leaves its moments intact. -/
theorem exists_normalized_likelihood {V U : Type*} [MeasurableSpace V] [MeasurableSpace U]
    (ρ : Measure (V × U)) [IsProbabilityMeasure ρ] (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    ∃ L : V × U → ℝ, Measurable L ∧ (∀ p, 0 ≤ L p) ∧
      (∀ y, Integrable (fun x => L (y, x)) ρ.snd) ∧
      (∀ y, (∫ x, L (y, x) ∂ρ.snd) = 1) ∧
      L =ᵐ[ρ.fst.prod ρ.snd] fun p => (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal := by
  classical
  let ref := ρ.fst.prod ρ.snd
  let r := ρ.rnDeriv ref
  let raw := fun p => (r p).toReal
  let mass := fun y => ∫⁻ x, r (y, x) ∂ρ.snd
  let mean := fun y => ∫ x, raw (y, x) ∂ρ.snd
  have hr : Measurable r := ρ.measurable_rnDeriv ref
  have hRaw : Measurable raw := hr.ennreal_toReal
  have hMass : Measurable mass := hr.lintegral_prod_right'
  have hDensity : ρ.fst.withDensity mass = ρ.fst := by
    ext A hA
    calc
      _ = ∫⁻ y in A, mass y ∂ρ.fst := withDensity_apply _ hA
      _ = ∫⁻ p in A ×ˢ Set.univ, r p ∂ref := by
        rw [setLIntegral_prod r hr.aemeasurable]
        simp only [Measure.restrict_univ]
        rfl
      _ = ρ (A ×ˢ Set.univ) := Measure.setLIntegral_rnDeriv hAC _
      _ = _ := by rw [Set.prod_univ, Measure.fst_apply hA]
  have hrn : (ρ.fst.withDensity mass).rnDeriv ρ.fst =ᵐ[ρ.fst] mass :=
    Measure.rnDeriv_withDensity ρ.fst hMass
  rw [hDensity] at hrn
  have hMassOne : mass =ᵐ[ρ.fst] 1 := hrn.symm.trans (Measure.rnDeriv_self ρ.fst)
  have hRowsFinite : ∀ᵐ y ∂ρ.fst, ∀ᵐ x ∂ρ.snd, r (y, x) ≠ ∞ :=
    Measure.ae_ae_of_ae_prod ((Measure.rnDeriv_lt_top ρ ref).mono fun _ h => h.ne)
  have hMeanOne : ∀ᵐ y ∂ρ.fst, mean y = 1 := by
    filter_upwards [hMassOne, hRowsFinite] with y hy hfin
    have hM : mass y = 1 := hy
    have hIntegrable : Integrable (fun x => raw (y, x)) ρ.snd :=
      integrable_toReal_of_lintegral_ne_top (hr.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (show mass y ≠ ∞ by rw [hM]; exact ENNReal.one_ne_top)
    apply ENNReal.ofReal_eq_one.mp
    rw [ofReal_integral_eq_lintegral_ofReal hIntegrable
      (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
    calc
      _ = mass y := lintegral_congr_ae (hfin.mono fun x hx => ENNReal.ofReal_toReal hx)
      _ = 1 := hM
  let L := fun p : V × U => if mean p.1 = 1 then raw p else 1
  have hMeanMeas : Measurable mean := hRaw.stronglyMeasurable.integral_prod_right'.measurable
  have hL : Measurable L := Measurable.ite
    (measurableSet_eq_fun (hMeanMeas.comp measurable_fst) measurable_const) hRaw measurable_const
  have hNorm (y : V) : (∫ x, L (y, x) ∂ρ.snd) = 1 := by
    by_cases h : mean y = 1
    · simpa only [L, if_pos h] using h
    · simp [L, h]
  refine ⟨L, hL, fun p => by unfold L; split_ifs <;> positivity, ?_, hNorm, ?_⟩
  · intro y
    by_contra h
    simpa only [integral_undef h, zero_ne_one] using hNorm y
  · apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hL hRaw)).mpr
    filter_upwards [hMeanOne] with y hy
    exact Eventually.of_forall fun x => if_pos hy

/-- A row-normalized likelihood can also be normalized in every column without
changing its joint law. The modified columns have input probability zero. -/
theorem normalize_likelihood_columns {V U : Type*} [MeasurableSpace V] [MeasurableSpace U]
    (ρ : Measure (V × U)) [IsProbabilityMeasure ρ] {L : V × U → ℝ}
    (hL : Measurable L) (hNonnegative : ∀ p, 0 ≤ L p)
    (hRows : ∀ y, (∫ x, L (y, x) ∂ρ.snd) = 1)
    (hDensity : (ρ.fst.prod ρ.snd).withDensity (fun p => ENNReal.ofReal (L p)) = ρ) :
    ∃ L' : V × U → ℝ, Measurable L' ∧ (∀ p, L' p = L p ∨ L' p = 1) ∧
      (∀ y, (∫ x, L' (y, x) ∂ρ.snd) = 1) ∧
      (∀ x, (∫ y, L' (y, x) ∂ρ.fst) = 1) ∧
      L' =ᵐ[ρ.fst.prod ρ.snd] L := by
  classical
  let W := fun p => ENNReal.ofReal (L p)
  let w := fun x => ∫⁻ y, W (y, x) ∂ρ.fst
  let c := fun x => ∫ y, L (y, x) ∂ρ.fst
  have hW : Measurable W := hL.ennreal_ofReal
  have hw : Measurable w := hW.lintegral_prod_left'
  have hMarginal : ρ.snd.withDensity w = ρ.snd := by
    ext S hS
    calc
      _ = ∫⁻ x in S, w x ∂ρ.snd := withDensity_apply _ hS
      _ = ∫⁻ p in Set.univ ×ˢ S, W p ∂ρ.fst.prod ρ.snd := by
        rw [setLIntegral_prod_symm W hW.aemeasurable]
        simp only [Measure.restrict_univ]
        rfl
      _ = ρ (Set.univ ×ˢ S) := by rw [← withDensity_apply _ (MeasurableSet.univ.prod hS), hDensity]
      _ = _ := by rw [Set.univ_prod, Measure.snd_apply hS]
  have hRw := Measure.rnDeriv_withDensity ρ.snd hw
  rw [hMarginal] at hRw
  have hwOne : w =ᵐ[ρ.snd] 1 := hRw.symm.trans (Measure.rnDeriv_self ρ.snd)
  have hcOne : ∀ᵐ x ∂ρ.snd, c x = 1 := by
    filter_upwards [hwOne] with x hx
    have hLW : Measurable (fun y => L (y, x)) := hL.comp (measurable_id.prodMk measurable_const)
    have hInt : Integrable (fun y => L (y, x)) ρ.fst := by
      have hFinite : w x ≠ ⊤ := by
        rw [hx]
        exact ENNReal.one_ne_top
      have h := integrable_toReal_of_lintegral_ne_top hLW.ennreal_ofReal.aemeasurable hFinite
      simpa only [ENNReal.toReal_ofReal (hNonnegative _)] using h
    apply ENNReal.ofReal_eq_one.mp
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun y => hNonnegative (y, x))]
    exact hx
  have hc : Measurable c := hL.stronglyMeasurable.integral_prod_left'.measurable
  let L' := fun p : V × U => if c p.2 = 1 then L p else 1
  have hL' : Measurable L' := Measurable.ite
    (measurableSet_eq_fun (hc.comp measurable_snd) measurable_const) hL measurable_const
  refine ⟨L', hL', fun p => ?_, fun y => ?_, fun x => ?_, ?_⟩
  · unfold L'
    split_ifs <;> simp
  · rw [integral_congr_ae (hcOne.mono fun x hx => show L' (y, x) = L (y, x) from if_pos hx)]
    exact hRows y
  · by_cases hx : c x = 1
    · simpa only [L', if_pos hx] using hx
    · simp [L', hx]
  · exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hL' hL)).mpr
      (Eventually.of_forall fun y => hcOne.mono fun x hx => if_pos hx)

open Lean in
run_cmd do
  for decl in [``likelihood_power_moment_of_logMoment, ``exists_likelihood_power_moment,
      ``exists_normalized_likelihood, ``normalize_likelihood_columns,
      ``information_density_negative_half_integrable, ``information_logMoment_derivative] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
