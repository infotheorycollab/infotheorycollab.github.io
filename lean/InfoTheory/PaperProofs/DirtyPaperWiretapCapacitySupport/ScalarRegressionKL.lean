import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Scalar regression on an arbitrary observation. Mutual information is
the relative entropy of the joint law against the product of its marginals. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]

private def regDensity (m : E → ℝ) (u : ℝ) (p : E × ℝ) :=
  gaussianPDF (m p.1) u.toNNReal p.2

private lemma regDensity_meas {m : E → ℝ} (hm : Measurable m) (u : ℝ) :
    Measurable (regDensity m u) := by
  unfold regDensity gaussianPDF gaussianPDFReal
  fun_prop

private lemma regDensity_map (ν : Measure E) [IsProbabilityMeasure ν]
    {m : E → ℝ} (hm : Measurable m) {u : ℝ} (hu : 0 < u) :
    (ν.prod (gaussianReal 0 u.toNNReal)).map (fun p => (p.1, m p.1 + p.2)) =
    (ν.prod volume).withDensity (regDensity m u) := by
  ext s hs
  have hf : Measurable (fun p : E × ℝ => (p.1, m p.1 + p.2)) := by fun_prop
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _ (((regDensity_meas hm u).indicator hs).aemeasurable)]
  apply lintegral_congr
  intro x
  change gaussianReal 0 u.toNNReal ((m x + ·) ⁻¹' (Prod.mk x ⁻¹' s)) = _
  rw [← Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
    gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hu).ne',
    withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

private lemma regDensity_entropy {J : Measure (E × ℝ)} [IsProbabilityMeasure J]
    {m : E → ℝ} (hm : Measurable m) {u : ℝ} (hu : 0 < u)
    (h : J.map (fun p => p.2 - m p.1) = gaussianReal 0 u.toNNReal) :
    Integrable (fun p => Real.log (regDensity m u p).toReal) J ∧
    (∫ p, Real.log (regDensity m u p).toReal ∂J) = -Real.log (2*Real.pi*u)/2 - 1/2 := by
  let R := fun p : E × ℝ => p.2 - m p.1
  have hr : Measurable R := by unfold R; fun_prop
  have hi : Integrable (fun x : ℝ => x^2) (J.map R) := by
    rw [show J.map R = _ from h]
    exact (memLp_id_gaussianReal 2).integrable_sq
  have hs : Integrable (fun p => (R p)^2) J :=
    (integrable_map_measure (g := fun x : ℝ => x^2) (by fun_prop) hr.aemeasurable).mp hi
  have he : (∫ p, (R p)^2 ∂J) = u := by
    rw [← integral_map hr.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop),
      show J.map R = _ from h]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := u.toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa [Real.coe_toNNReal _ hu.le] using hv
  have hl : (fun p => Real.log (regDensity m u p).toReal) =
      fun p => -Real.log (2*Real.pi*u)/2 - (R p)^2/(2*u) := by
    funext p
    have hp := gaussianPDFReal_pos (m p.1) u.toNNReal p.2 (Real.toNNReal_pos.mpr hu).ne'
    rw [regDensity, gaussianPDF_def, ENNReal.toReal_ofReal hp.le, gaussianPDFReal_def,
      Real.coe_toNNReal _ hu.le, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    unfold R
    ring
  rw [hl]
  refine ⟨(integrable_const _).sub (hs.div_const _), ?_⟩
  rw [integral_sub (integrable_const _) (hs.div_const _), integral_const, probReal_univ,
    one_smul, integral_div, he]
  field_simp

/-- A centered Gaussian response of variance w whose regression error is
independent Gaussian of variance u gives exactly half the log variance ratio. -/
theorem scalar_regression_information {X : Ω → E} {Y : Ω → ℝ} {m : E → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hm : Measurable m)
    {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hwY : P.map Y = gaussianReal 0 w.toNNReal)
    (huR : P.map (fun z => Y z - m (X z)) = gaussianReal 0 u.toNNReal)
    (hind : IndepFun X (fun z => Y z - m (X z)) P) :
    let I := klDiv (P.map (fun z => (X z,Y z))) ((P.map X).prod (P.map Y))
    I ≠ ⊤ ∧ I.toReal = Real.log (w/u)/2 := by
  let J := P.map (fun z => (X z,Y z))
  let Q := (P.map X).prod (P.map Y)
  let B := (P.map X).prod (volume : Measure ℝ)
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hx.prodMk hy).aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hj : J = B.withDensity (regDensity m u) := by
    unfold B
    rw [← regDensity_map _ hm hu, ← huR,
      ← hind.map_prod_eq_prod_map_map hx.aemeasurable (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [J, Function.comp_def]
  have hq : Q = B.withDensity (regDensity (fun _ => 0) w) := by
    unfold Q B
    rw [← regDensity_map _ measurable_const hw, hwY]
    simp
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  haveI : SigmaFinite B := by unfold B; infer_instance
  have hjb : J ≪ B := by rw [hj]; exact withDensity_absolutelyContinuous _ _
  have hqb : Q ≪ B := by rw [hq]; exact withDensity_absolutelyContinuous _ _
  have hjq : J ≪ Q := by
    rw [hq]
    exact hjb.trans (withDensity_absolutelyContinuous' (regDensity_meas measurable_const w).aemeasurable
      (ae_of_all _ fun p => (ENNReal.ofReal_pos.mpr
        (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hw).ne')).ne'))
  have hl : llr J Q =ᵐ[J] (fun p => Real.log (regDensity m u p).toReal -
      Real.log (regDensity (fun _ => 0) w p).toReal) := by
    filter_upwards [llr_chain J Q B hjq hqb, hjb (llr_withDensity B (regDensity_meas hm u)),
      hjb (llr_withDensity B (regDensity_meas (m := fun _ => 0) measurable_const w))] with p hp ha hb
    rw [← hj] at ha
    rw [← hq] at hb
    rw [← ha, ← hb, hp, Pi.add_apply, add_sub_cancel_right]
  obtain ⟨ha, ea⟩ := regDensity_entropy (J := J) hm hu (by
    unfold J; rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact huR)
  obtain ⟨hb, eb⟩ := regDensity_entropy (J := J) (m := fun _ => 0) measurable_const hw (by
    unfold J; rw [Measure.map_map (by fun_prop) (by fun_prop)]; simpa [Function.comp_def] using hwY)
  refine ⟨klDiv_ne_top_iff.mpr ⟨hjq, (ha.sub hb).congr hl.symm⟩, ?_⟩
  change (klDiv J Q).toReal = _
  rw [toReal_klDiv_of_measure_eq hjq (by simp), integral_congr_ae hl,
    integral_sub ha hb, ea, eb, Real.log_div hw.ne' hu.ne',
    Real.log_mul (by positivity) hw.ne', Real.log_mul (by positivity) hu.ne']
  ring

open Lean in
run_cmd do
  for decl in #[``scalar_regression_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
