import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedEntropy
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikePosterior
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashCircular
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftEntropy

/-! The standardized Gaussian innovation becomes a translated residue
given the noisy observation. Removing the translation preserves Haar law. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1
local notation "H" => (AddCircle.haarAddCircle : Measure UnitAddCircle)
local notation "T" => UnitAddCircle

private noncomputable def residueShift (f : ℝ → T) (hf : Measurable f) : (ℝ × T) ≃ᵐ (ℝ × T) where
  toFun z := (z.1,f z.1+z.2)
  invFun z := (z.1,z.2-f z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))

private theorem residueShift_kl (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] {f : ℝ → T} (hf : Measurable f) :
    klDiv ((μ.prod ν).map (residueShift f hf)) (μ.prod H) = klDiv ν H := by
  have hg : Measurable (Function.uncurry (fun x : ℝ => fun y : T => f x + y)) :=
    (hf.comp measurable_fst).add measurable_snd
  have hm : (μ.prod H).map (residueShift f hf) = μ.prod H :=
    ((MeasurePreserving.id μ).skew_product hg (ae_of_all μ fun x =>
      (measurePreserving_add_left H (f x)).map_eq)).map_eq
  rw [← hm, flash_klDiv_map_equiv, klDiv_prod_common_left]

noncomputable def wrapScalarJoint (L a : ℝ) : Measure (ℝ × T) :=
  ((γ).prod γ).map (fun z => (a*z.1+z.2, normalizedWrap L z.1))

instance (L a : ℝ) : IsProbabilityMeasure (wrapScalarJoint L a) :=
  (Measure.isProbabilityMeasure_map_iff
    ((show Measurable (fun z : ℝ × ℝ => a*z.1+z.2) by fun_prop).prodMk
      ((normalizedWrap_measurable L).comp measurable_fst)).aemeasurable).mpr inferInstance

private theorem wrapScalar_reference {L : ℝ} (hL : 0 < L) (a : ℝ) :
    klDiv (wrapScalarJoint L a) ((wrapScalarJoint L a).fst.prod H) =
      klDiv ((γ).map (normalizedWrap (L*Real.sqrt (1+a^2)))) H := by
  let Y := fun z : ℝ × ℝ => a*z.1+z.2
  let d := Real.sqrt (1+a^2)
  let E := fun z : ℝ × ℝ => d⁻¹*(z.1-a*z.2)
  let D := L*d
  let f := fun y : ℝ => normalizedWrap L (a/(1+a^2)*y)
  let μ := ((γ).prod γ).map Y
  have hd : 0 < d := by unfold d; positivity
  have hy : Measurable Y := by unfold Y; fun_prop
  have he : Measurable E := by unfold E; fun_prop
  have hf : Measurable f := (normalizedWrap_measurable L).comp (by fun_prop)
  have hn : Measurable (fun z : ℝ × ℝ => normalizedWrap L z.1) :=
    (normalizedWrap_measurable L).comp measurable_fst
  haveI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ((γ).map (normalizedWrap D)) :=
    (Measure.isProbabilityMeasure_map_iff (normalizedWrap_measurable D).aemeasurable).mpr inferInstance
  have hfst : (wrapScalarJoint L a).fst = μ := Measure.fst_map_prodMk hy hn
  have hdis : ((γ).prod γ).map (fun z => (Y z,E z)) = μ.prod γ := tail_spike_innovation a
  have hpoint (z : ℝ × ℝ) : f (Y z) + normalizedWrap D (E z) = normalizedWrap L z.1 := by
    unfold f normalizedWrap D
    rw [← AddCircle.coe_add]
    congr 1
    rw [mul_comm L d,← div_div,← add_div]
    congr 1
    unfold Y E
    rw [inv_mul_eq_div,div_div,← sq,show d^2 = 1+a^2 from Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  have hmap : (μ.prod ((γ).map (normalizedWrap D))).map (residueShift f hf) =
      wrapScalarJoint L a := by
    have hm := Measure.map_prod_map μ γ measurable_id (normalizedWrap_measurable D)
    rw [Measure.map_id] at hm
    rw [hm,← hdis,Measure.map_map (measurable_id.prodMap (normalizedWrap_measurable D))
      (hy.prodMk he),Measure.map_map (residueShift f hf).measurable (by
        exact (measurable_id.prodMap (normalizedWrap_measurable D)).comp (hy.prodMk he))]
    unfold wrapScalarJoint
    congr 1
    funext z
    exact Prod.ext rfl (hpoint z)
  rw [hfst,← hmap,residueShift_kl]

theorem wrapScalar_information {L : ℝ} (hL : 0 < L) (a : ℝ) :
    jointInformation (wrapScalarJoint L a) ≠ ∞ ∧
    (jointInformation (wrapScalarJoint L a)).toReal =
      wrapEntropy L - wrapEntropy (L*Real.sqrt (1+a^2)) := by
  have h : jointInformation (wrapScalarJoint L a) + klDiv (wrapScalarJoint L a).snd H =
      klDiv (wrapScalarJoint L a) ((wrapScalarJoint L a).fst.prod H) :=
    jointMutualInformation_add_klDiv_output _ H
  have hs : (wrapScalarJoint L a).snd = (γ).map (normalizedWrap L) := by
    have hm : Measurable (fun z : ℝ × ℝ => normalizedWrap L z.1) :=
      (normalizedWrap_measurable L).comp measurable_fst
    rw [wrapScalarJoint, Measure.snd_map_prodMk (by fun_prop) hm]
    change ((γ).prod γ).map (normalizedWrap L ∘ Prod.fst) = _
    rw [← Measure.map_map (normalizedWrap_measurable L) measurable_fst]
    change ((γ).prod γ).fst.map _ = _
    rw [Measure.fst_prod]
  rw [hs,wrapScalar_reference hL] at h
  have hD := wrapEntropy_kl (show 0 < L*Real.sqrt (1+a^2) by positivity)
  have hne := (ENNReal.add_ne_top.mp (h.symm ▸ hD.1 :
    jointInformation (wrapScalarJoint L a) + klDiv ((γ).map (normalizedWrap L)) H ≠ ∞)).1
  refine ⟨hne,?_⟩
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hne (wrapEntropy_kl hL).1,(wrapEntropy_kl hL).2,hD.2] at hr
  linarith

open Lean in
run_cmd do
  for decl in [``wrapScalarJoint,``wrapScalar_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
