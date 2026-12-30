import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ConditionalScore
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.GaussianEpi
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarKL
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # One letter through an independent Gaussian relay

Two couplings with an independent standard normal relay `Z`: the relay is `c S + √(1-c²) N`,
with `S` the conditional normal score. The first couples the relay with the channel input, the
second with the channel output. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {A : Type*} [MeasurableSpace A]

/-- The relay drawn from the conditional normal score. -/
def scoreKernel (J : Measure (A × ℝ)) [IsProbabilityMeasure J] (c : ℝ) : Kernel (A × ℝ) ℝ :=
  (corrKernel c).comap (condScore J) (measurable_condScore J)

instance (J : Measure (A × ℝ)) [IsProbabilityMeasure J] (c : ℝ) : IsMarkovKernel (scoreKernel J c) :=
  Kernel.IsMarkovKernel.comap _ _

variable {J : Measure (A × ℝ)} [IsProbabilityMeasure J]

/-- The relay is standard normal and independent of the history. -/
theorem map_scoreKernel (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞) {c : ℝ} (hc : c ^ 2 ≤ 1) :
    (J ⊗ₘ scoreKernel J c).map (fun q => (q.1.1, q.2)) = J.fst.prod stdNormal := by
  have hm : Measurable fun q : (A × ℝ) × ℝ => (q.1.1, q.2) := by fun_prop
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hpre : (fun q : (A × ℝ) × ℝ => (q.1.1, q.2)) ⁻¹' s ×ˢ t = (Prod.fst ⁻¹' s) ×ˢ t := by
    ext q; simp
  rw [Measure.map_apply hm (hs.prod ht), hpre,
    Measure.compProd_apply_prod (measurable_fst hs) ht]
  have hF : Measurable fun p : A × ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
      corrKernel c p.2 t :=
    ((measurable_const.indicator hs).comp measurable_fst).mul
      (((corrKernel c).measurable_coe ht).comp measurable_snd)
  have h1 : ∫⁻ p in Prod.fst ⁻¹' s, scoreKernel J c p t ∂J =
      ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * corrKernel c p.2 t
        ∂(J.map fun p => (p.1, condScore J p)) := by
    rw [lintegral_map hF (measurable_fst.prodMk (measurable_condScore J)),
      ← lintegral_indicator (measurable_fst hs)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p.1 ∈ s
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' s from hp), indicator_of_mem hp, one_mul]; rfl
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' s from hp), indicator_of_notMem hp, zero_mul]
  rw [h1, map_condScore hkl, lintegral_prod_mul (measurable_const.indicator hs).aemeasurable
    ((corrKernel c).measurable_coe ht).aemeasurable, lintegral_indicator_const hs, one_mul]
  congr 1
  rw [← Measure.bind_apply ht (corrKernel c).aemeasurable, corrKernel_comp_stdNormal hc]

/-- Divergence of the relay channel from an arbitrary Gaussian channel. -/
theorem klDiv_scoreKernel_le (hX : J.snd = stdNormal) (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞)
    {c β s : ℝ} (hc : c ^ 2 < 1) (hs : 0 < s) (hcβ : 0 ≤ c * β) :
    0 ≤ (1 / 2) * (log (s / (1 - c ^ 2)) +
        (1 + β ^ 2 - 2 * (c * β) * exp (-letterInfo J)) / s - 1) ∧
    klDiv (J ⊗ₘ scoreKernel J c) (J ⊗ₘ onLast (affineKernel β s)) ≤
      ENNReal.ofReal ((1 / 2) * (log (s / (1 - c ^ 2)) +
        (1 + β ^ 2 - 2 * (c * β) * exp (-letterInfo J)) / s - 1)) := by
  have hc1 : 0 < 1 - c ^ 2 := by linarith
  have hS := condScore_sq hkl
  have hx := integrable_snd_sq hX
  have hxS := integrable_mul_condScore hX hkl
  let F : A × ℝ → ℝ := fun p => (1 / 2) * (log (s / (1 - c ^ 2)) +
    ((1 - c ^ 2) + (c * condScore J p - β * p.2) ^ 2) / s - 1)
  have hF0 (p : A × ℝ) : 0 ≤ F p := by
    have h1 : 0 ≤ (c * condScore J p - β * p.2) ^ 2 / s := by positivity
    have h2 := log_le_sub_one_of_pos (div_pos hc1 hs)
    have h3 : log (s / (1 - c ^ 2)) = -log ((1 - c ^ 2) / s) := by rw [← log_inv, inv_div]
    simp only [F]; rw [h3, add_div]; linarith
  have hexp (p : A × ℝ) : F p = (1 / 2) * (log (s / (1 - c ^ 2)) + (1 - c ^ 2) / s - 1) +
      (c ^ 2 / (2 * s) * condScore J p ^ 2 + β ^ 2 / (2 * s) * p.2 ^ 2 -
        c * β / s * (p.2 * condScore J p)) := by
    simp only [F]; field_simp; ring
  have i1 := (hS.1.const_mul (c ^ 2 / (2 * s))).add (hx.const_mul (β ^ 2 / (2 * s)))
  have i2 := hxS.const_mul (c * β / s)
  have hFi : Integrable F J :=
    ((integrable_const _).add (i1.sub i2)).congr (ae_of_all _ fun p => (hexp p).symm)
  have hFv : ∫ p, F p ∂J ≤ (1 / 2) * (log (s / (1 - c ^ 2)) +
      (1 + β ^ 2 - 2 * (c * β) * exp (-letterInfo J)) / s - 1) := by
    have e1 := integral_add (integrable_const (μ := J)
      ((1 / 2) * (log (s / (1 - c ^ 2)) + (1 - c ^ 2) / s - 1))) (i1.sub i2)
    have e2 := integral_sub i1 i2
    have e3 := integral_add (hS.1.const_mul (c ^ 2 / (2 * s))) (hx.const_mul (β ^ 2 / (2 * s)))
    simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
    simp_rw [hexp]
    rw [e1, e2, e3, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul, hS.2,
      integral_snd_sq hX]
    have h := mul_le_mul_of_nonneg_left (exp_neg_letterInfo_le hX hkl)
      (show 0 ≤ c * β / s by positivity)
    have hid : (1 / 2) * (log (s / (1 - c ^ 2)) +
        (1 + β ^ 2 - 2 * (c * β) * exp (-letterInfo J)) / s - 1) =
        (1 / 2) * (log (s / (1 - c ^ 2)) + (1 - c ^ 2) / s - 1) +
        (c ^ 2 / (2 * s) + β ^ 2 / (2 * s) - c * β / s * exp (-letterInfo J)) := by
      field_simp; ring
    rw [hid]
    linarith
  refine ⟨(integral_nonneg hF0).trans hFv, ?_⟩
  rw [klDiv_common_marginal_eq_lintegral]
  calc ∫⁻ p, klDiv (scoreKernel J c p) (onLast (affineKernel β s) p) ∂J
      = ∫⁻ p, ENNReal.ofReal (F p) ∂J := by
        refine lintegral_congr fun p => ?_
        rw [scoreKernel, Kernel.comap_apply, Kernel.comap_apply, affineKernel_apply,
          affineKernel_apply, CascadeRateDistortion.cascade_gaussian_scalar_kl _ _
            (Real.toNNReal_pos.mpr hc1) (Real.toNNReal_pos.mpr hs),
          Real.coe_toNNReal _ hc1.le, Real.coe_toNNReal _ hs.le]
    _ = ENNReal.ofReal (∫ p, F p ∂J) :=
        (ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hFv

/-! ### The second hop, read backwards through Bayes' rule -/

/-- Bayes' rule at the level of densities. -/
theorem gaussianPDF_bayes (δ : ℝ) {s V : ℝ} (hs : 0 < s) (hV : 0 < V) (hVd : V = δ ^ 2 + s)
    (z y : ℝ) : gaussianPDF 0 1 z * gaussianPDF (δ * z) s.toNNReal y =
      gaussianPDF 0 V.toNNReal y * gaussianPDF (δ / V * y) (s / V).toNNReal z := by
  have hsV : 0 < s / V := div_pos hs hV
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, Real.coe_toNNReal _ hs.le,
    Real.coe_toNNReal _ hV.le, Real.coe_toNNReal _ hsV.le]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * π * V))⁻¹, ← exp_add, ← exp_add,
    ← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 2
  · congr 1; field_simp
  · field_simp
    rw [hVd]; ring

set_option maxHeartbeats 800000 in
-- unfolding of Gaussian densities under two iterated integrals
/-- Bayes' rule for a scalar Gaussian channel with standard normal input. -/
theorem affineKernel_bayes (δ : ℝ) {s : ℝ} (hs : 0 < s) :
    (stdNormal ⊗ₘ affineKernel δ s).map Prod.swap =
      gaussianReal 0 (δ ^ 2 + s).toNNReal ⊗ₘ
        affineKernel (δ / (δ ^ 2 + s)) (s / (δ ^ 2 + s)) := by
  let V := δ ^ 2 + s
  have hV : 0 < V := by positivity
  have hsV : 0 < s / V := div_pos hs hV
  have n1 : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have n2 : V.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hV).ne'
  have n3 : (s / V).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hsV).ne'
  have hpt (z y : ℝ) := gaussianPDF_bayes δ hs hV rfl z y
  refine Measure.ext_prod fun {t u} ht hu => ?_
  rw [Measure.map_apply measurable_swap (ht.prod hu), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hu ht, Measure.compProd_apply_prod ht hu]
  have hz (z : ℝ) : affineKernel δ s z t = ∫⁻ y in t, gaussianPDF (δ * z) s.toNNReal y := by
    rw [affineKernel_apply, gaussianReal_apply _ n1]
  have hy (y : ℝ) : affineKernel (δ / V) (s / V) y u =
      ∫⁻ z in u, gaussianPDF (δ / V * y) (s / V).toNNReal z := by
    rw [affineKernel_apply, gaussianReal_apply _ n3]
  change ∫⁻ z in u, affineKernel δ s z t ∂stdNormal =
    ∫⁻ y in t, affineKernel (δ / V) (s / V) y u ∂gaussianReal 0 V.toNNReal
  rw [stdNormal, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero 0 n2,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
      ((affineKernel δ s).measurable_coe ht) hu,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
      ((affineKernel (δ / V) (s / V)).measurable_coe hu) ht]
  simp only [Pi.mul_apply, hz, hy]
  have hm1 : Measurable fun q : ℝ × ℝ =>
      gaussianPDF 0 1 q.1 * gaussianPDF (δ * q.1) s.toNNReal q.2 := by
    unfold gaussianPDF gaussianPDFReal; fun_prop
  have h1 (z : ℝ) : gaussianPDF 0 1 z * ∫⁻ y in t, gaussianPDF (δ * z) s.toNNReal y =
      ∫⁻ y in t, gaussianPDF 0 1 z * gaussianPDF (δ * z) s.toNNReal y :=
    (lintegral_const_mul _ (measurable_gaussianPDF _ _)).symm
  have h2 (y : ℝ) : gaussianPDF 0 V.toNNReal y *
      ∫⁻ z in u, gaussianPDF (δ / V * y) (s / V).toNNReal z =
      ∫⁻ z in u, gaussianPDF 0 1 z * gaussianPDF (δ * z) s.toNNReal y := by
    exact (lintegral_const_mul _ (measurable_gaussianPDF _ _)).symm.trans
      (lintegral_congr fun z => (hpt z y).symm)
  simp_rw [h1, h2]
  exact lintegral_lintegral_swap
    (f := fun z y => gaussianPDF 0 1 z * gaussianPDF (δ * z) s.toNNReal y) hm1.aemeasurable

/-- A centered Gaussian law as a reweighted standard normal law. -/
theorem gaussianReal_eq_withDensity {V : ℝ} (hV : 0 < V) :
    gaussianReal 0 V.toNNReal = stdNormal.withDensity fun y =>
      ENNReal.ofReal (exp ((1 - 1 / V) / 2 * y ^ 2) / √V) := by
  have n2 : V.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hV).ne'
  rw [gaussianReal_of_var_ne_zero 0 n2, stdNormal_eq, ← withDensity_mul _
    continuous_stdPdf.measurable.ennreal_ofReal (by fun_prop)]
  congr 1; ext y
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (stdPdf_pos y).le]
  congr 1
  rw [stdPdf_eq, gaussianPDFReal, Real.coe_toNNReal _ hV.le, sub_zero,
    Real.sqrt_mul (by positivity) V, mul_inv]
  have h : exp (-y ^ 2 / (2 * V)) = exp (-(y ^ 2) / 2) * exp ((1 - 1 / V) / 2 * y ^ 2) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [h]; ring

/-- Changing the reference variance costs an explicit constant. -/
theorem klDiv_prod_gaussianReal_le (hX : J.snd = stdNormal)
    (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞) {V : ℝ} (hV : 0 < V) :
    klDiv J (J.fst.prod (gaussianReal 0 V.toNNReal)) =
      ENNReal.ofReal (letterInfo J + (1 / 2) * (log V + 1 / V - 1)) := by
  let ν := J.fst.prod stdNormal
  let f : A × ℝ → ℝ := fun p => (1 - 1 / V) / 2 * p.2 ^ 2
  have hsV : 0 < √V := Real.sqrt_pos.mpr hV
  have hwm : Measurable fun y : ℝ => ENNReal.ofReal (exp ((1 - 1 / V) / 2 * y ^ 2) / √V) := by
    fun_prop
  have href : J.fst.prod (gaussianReal 0 V.toNNReal) =
      ν.withDensity fun p => ENNReal.ofReal (exp (f p) / √V) := by
    rw [gaussianReal_eq_withDensity hV, prod_withDensity_right hwm]
  have hmass : ∫⁻ p, ENNReal.ofReal (exp (f p) / √V) ∂ν = 1 := by
    have h : (J.fst.prod (gaussianReal 0 V.toNNReal)) univ = 1 := measure_univ
    rwa [href, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hfm : Measurable f := by fun_prop
  have hi1 : Integrable (fun p => exp (f p) / √V) ν :=
    ⟨by fun_prop, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => by positivity), hmass]; simp⟩
  have hi : Integrable (fun p => exp (f p)) ν := by
    refine (hi1.mul_const (√V)).congr (ae_of_all _ fun p => ?_)
    simp only; rw [div_mul_cancel₀ _ hsV.ne']
  have hZ : ∫ p, exp (f p) ∂ν = √V := by
    have h := ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun p => by positivity)
    rw [hmass, ENNReal.ofReal_eq_one, integral_div, div_eq_one_iff_eq hsV.ne'] at h
    exact h
  have htilt : J.fst.prod (gaussianReal 0 V.toNNReal) = ν.tilted f := by
    rw [href, Measure.tilted]; simp only [hZ]
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hfJ : Integrable f J := (integrable_snd_sq hX).const_mul _
  have hac' : J ≪ ν.tilted f := hac.trans (absolutelyContinuous_tilted hi)
  have hl' := integrable_llr_tilted_right hac hfJ hllr hi
  have hprob : IsProbabilityMeasure (ν.tilted f) := by rw [← htilt]; infer_instance
  rw [htilt, ← ENNReal.ofReal_toReal (klDiv_ne_top hac' hl'),
    toReal_klDiv_of_measure_eq hac' (by simp), integral_llr_tilted_right hac hfJ hi hllr, hZ,
    integral_const_mul, integral_snd_sq hX, log_sqrt hV.le, letterInfo,
    toReal_klDiv_of_measure_eq hac (by simp)]
  congr 1; ring

/-- Exchange the last two coordinates. -/
def swapLast : (A × ℝ) × ℝ ≃ᵐ (A × ℝ) × ℝ where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

theorem compProd_onLast_swap (μ : Measure A) [IsProbabilityMeasure μ] (δ : ℝ) {s : ℝ}
    (hs : 0 < s) :
    ((μ.prod (gaussianReal 0 (δ ^ 2 + s).toNNReal)) ⊗ₘ
      onLast (affineKernel (δ / (δ ^ 2 + s)) (s / (δ ^ 2 + s)))).map swapLast =
      (μ.prod stdNormal) ⊗ₘ onLast (affineKernel δ s) := by
  refine Measure.ext_prod₃' fun {a t u} ha ht hu => ?_
  have hpre : (swapLast (A := A)) ⁻¹' ((a ×ˢ t) ×ˢ u) = (a ×ˢ u) ×ˢ t := by
    ext q; simp only [swapLast, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_preimage, mem_prod]
    tauto
  have hgen (ν : Measure ℝ) [IsProbabilityMeasure ν] (K : Kernel ℝ ℝ) [IsMarkovKernel K]
      {t u : Set ℝ} (ht : MeasurableSet t) (hu : MeasurableSet u) :
      ((μ.prod ν) ⊗ₘ onLast K) ((a ×ˢ t) ×ˢ u) = μ a * (ν ⊗ₘ K) (t ×ˢ u) := by
    rw [Measure.compProd_apply_prod (ha.prod ht) hu, Measure.compProd_apply_prod ht hu,
      ← Measure.prod_restrict,
      lintegral_prod _ ((onLast (A := A) K).measurable_coe hu).aemeasurable]
    simp [onLast, Kernel.comap_apply, mul_comm]
  rw [Measure.map_apply (swapLast (A := A)).measurable ((ha.prod ht).prod hu), hpre,
    hgen _ _ hu ht, hgen _ _ ht hu]
  congr 1
  have h := congrArg (fun ρ : Measure (ℝ × ℝ) => ρ (u ×ˢ t)) (affineKernel_bayes δ hs)
  rw [← h, Measure.map_apply measurable_swap (hu.prod ht), Set.preimage_swap_prod]

/-- **Second hop.** The relay drawn from the conditional score of the output `y` couples it with
an independent standard normal relay at an explicit cost against the channel `z ↦ N(δ z, s)`. -/
theorem klDiv_secondHop_le (hX : J.snd = stdNormal) (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞)
    {c δ s : ℝ} (hc : c ^ 2 < 1) (hs : 0 < s) (hcδ : 0 ≤ c * δ) :
    klDiv ((J ⊗ₘ scoreKernel J c).map swapLast)
        ((J.fst.prod stdNormal) ⊗ₘ onLast (affineKernel δ s)) ≤
      ENNReal.ofReal (letterInfo J + (1 / 2) * log (s / (1 - c ^ 2)) + (1 + δ ^ 2) / (2 * s) -
        1 / 2 - c * δ / s * exp (-letterInfo J)) := by
  let V := δ ^ 2 + s
  have hV : 0 < V := by positivity
  have hc1 : 0 < 1 - c ^ 2 := by linarith
  obtain ⟨h0, h2⟩ := klDiv_scoreKernel_le (β := δ / V) (s := s / V) hX hkl hc (div_pos hs hV)
    (by rw [← mul_div_assoc]; positivity)
  have h1 := (klDiv_prod_gaussianReal_le hX hkl hV).le
  have hnn : 0 ≤ letterInfo J + (1 / 2) * (log V + 1 / V - 1) := by
    have h3 := log_le_sub_one_of_pos (inv_pos.mpr hV)
    rw [log_inv] at h3
    have h4 : 0 ≤ letterInfo J := ENNReal.toReal_nonneg
    rw [one_div V]; linarith
  rw [← compProd_onLast_swap J.fst δ hs, klDiv_map_measurableEquiv]
  refine (klDiv_compProd_le h1 h2).trans ?_
  rw [← ENNReal.ofReal_add hnn h0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hlog : log (s / V / (1 - c ^ 2)) = log (s / (1 - c ^ 2)) - log V := by
    rw [div_right_comm, log_div (div_pos hs hc1).ne' hV.ne']
  rw [hlog]
  have hVd : s = V - δ ^ 2 := by simp [V]
  have e : 1 / V + (1 + (δ / V) ^ 2 - 2 * (c * (δ / V)) * exp (-letterInfo J)) / (s / V) =
      (1 + δ ^ 2) / s + 1 - 2 * (c * δ / s) * exp (-letterInfo J) := by
    field_simp
    simp only [V]; ring
  linear_combination (1 / 2) * e

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
