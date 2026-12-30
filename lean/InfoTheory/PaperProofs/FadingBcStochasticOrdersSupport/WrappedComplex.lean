import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedCoordinates

/-! The two-dimensional auxiliary and the complex AWGN observation at a
fixed squared gain, in the exact interval convention of Theorem 7. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem swapped_equivs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (J : Measure (A × B)) [IsProbabilityMeasure J] (e : B ≃ᵐ C) (f : A ≃ᵐ D) :
    jointInformation (J.map (fun z => (e z.2, f z.1))) = jointInformation J := by
  let F : (A × B) ≃ᵐ (C × D) := MeasurableEquiv.prodComm.trans (e.prodCongr f)
  have hf : (J.map F).fst = J.snd.map e := by
    unfold Measure.fst Measure.snd
    rw [Measure.map_map measurable_fst F.measurable, Measure.map_map e.measurable measurable_snd]
    rfl
  have hs : (J.map F).snd = J.fst.map f := by
    unfold Measure.fst Measure.snd
    rw [Measure.map_map measurable_snd F.measurable, Measure.map_map f.measurable measurable_fst]
    rfl
  change jointInformation (J.map F) = _
  rw [jointInformation,hf,hs,Measure.map_prod_map _ _ e.measurable f.measurable,
    ← Measure.prod_swap,Measure.map_map (e.measurable.prodMap f.measurable) measurable_swap]
  exact flash_klDiv_map_equiv J (J.fst.prod J.snd) F

variable (P : ℝ≥0) (L : ℝ) [Fact (0 < L)] (s : ℝ)

noncomputable def wrapPhysicalJoint : Measure
    ((Ico (0:ℝ) (0+L) × Ico (0:ℝ) (0+L)) × ℂ) :=
  ((circularPowerInput P).prod circularNoise).map (fun z =>
    ((wrapRepresentative L (Real.sqrt (2/(P:ℝ))*z.1.re),
      wrapRepresentative L (Real.sqrt (2/(P:ℝ))*z.1.im)), (Real.sqrt s:ℂ)*z.1+z.2))

private theorem wrappedPair_measurable :
    Measurable (fun z : ℂ × ℂ =>
      ((wrapRepresentative L (Real.sqrt (2/(P:ℝ))*z.1.re),
        wrapRepresentative L (Real.sqrt (2/(P:ℝ))*z.1.im)), (Real.sqrt s:ℂ)*z.1+z.2)) := by
  have h := wrapRepresentative_measurable L
  fun_prop

instance : IsProbabilityMeasure (wrapPhysicalJoint P L s) :=
  (Measure.isProbabilityMeasure_map_iff (wrappedPair_measurable P L s).aemeasurable).mpr inferInstance

private theorem wrapPhysical_reduction (hp : 0 < (P:ℝ)) :
    jointInformation (wrapPhysicalJoint P L s) =
      jointInformation (wrapScalarJoint L (Real.sqrt s * Real.sqrt P)) +
      jointInformation (wrapScalarJoint L (Real.sqrt s * Real.sqrt P)) := by
  let a := Real.sqrt s * Real.sqrt P
  let F := fun z : ℝ × ℝ => (a*z.1+z.2, normalizedWrap L z.1)
  let D := ((γ).prod γ).prod ((γ).prod γ)
  let M := (circularPowerInput P).prod circularNoise
  let r := Prod.map (wrapStandardize P) (wrapStandardize 1)
  let w := wrapInterleave ℝ ℝ
  let e := wrapOutputEquiv
  let f := (wrapUnitEquiv L).prodCongr (wrapUnitEquiv L)
  have hF : Measurable F := (show Measurable (fun z : ℝ × ℝ => a*z.1+z.2) by fun_prop).prodMk
    ((normalizedWrap_measurable L).comp measurable_fst)
  have hr : Measurable r := (wrapStandardize_measurable P).prodMap (wrapStandardize_measurable 1)
  have hm : M.map r = D := by
    unfold M r D
    rw [← Measure.map_prod_map _ _ (wrapStandardize_measurable P) (wrapStandardize_measurable 1),
      wrapStandardize_input P hp,wrapStandardize_noise]
  have hw : D.map w = D := (wrapInterleave_preserving γ γ).map_eq
  have hj : (wrapScalarJoint L a).prod (wrapScalarJoint L a) =
      M.map (Prod.map F F ∘ (w ∘ r)) := by
    rw [← Measure.map_map (hF.prodMap hF) (w.measurable.comp hr),
      ← Measure.map_map w.measurable hr,hm,hw]
    exact Measure.map_prod_map _ _ hF hF
  rw [← swapped_equivs (wrapPhysicalJoint P L s) e f,← wrapInterleave_information]
  apply congrArg jointInformation
  change _ = ((wrapScalarJoint L a).prod (wrapScalarJoint L a)).map _
  rw [hj,Measure.map_map (wrapInterleave ℝ UnitAddCircle).measurable
    ((hF.prodMap hF).comp (w.measurable.comp hr)),wrapPhysicalJoint,
    Measure.map_map (by fun_prop) (wrappedPair_measurable P L s)]
  congr 1
  funext z
  refine Prod.ext (wrapOutputEquiv_apply hp s z.1 z.2) ?_
  exact Prod.ext (wrapUnitEquiv_apply L _) (wrapUnitEquiv_apply L _)

/-- Wrapped Gaussian information at every squared gain. Entropy is in
unit coordinates at inverse standard deviations L and L√(1+sP). -/
theorem wrapPhysical_information (hp : 0 < (P:ℝ)) (hs : 0 ≤ s) :
    (jointInformation (wrapPhysicalJoint P L s)).toReal =
      2 * (wrapEntropy L - wrapEntropy (L*Real.sqrt (1+s*(P:ℝ)))) := by
  have h := wrapScalar_information (Fact.out : 0 < L) (Real.sqrt s * Real.sqrt P)
  rw [wrapPhysical_reduction P L s hp,ENNReal.toReal_add h.1 h.1,h.2,
    mul_pow,Real.sq_sqrt hs,Real.sq_sqrt hp.le,two_mul]

open Lean in
run_cmd do
  for decl in [``wrapPhysicalJoint,``wrapPhysical_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
