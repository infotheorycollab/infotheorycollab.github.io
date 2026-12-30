import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneChannel
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Both complex input and output can be re-expressed in real coordinates
without changing the KL definition of mutual information. -/
theorem plane_kernel_coordinates {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (u : Ω → U) (x : Ω → ℂ) (hu : Measurable u) (hx : Measurable x)
    (e : U ≃ᵐ V) (s : ℝ) :
    jointInformation (fixedGainJointKernel (ρ.map (fun a => (u a,x a))) (Real.sqrt s : ℂ)) =
    jointMutualInformation ((ρ.prod circularNoise).map (fun z =>
      (e (u z.1), Real.sqrt s • planeParts (x z.1) + planeParts z.2))) := by
  let f := fun a => (u a,x a)
  have hf : Measurable f := hu.prodMk hx
  haveI : IsProbabilityMeasure (ρ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let J := fixedGainJointKernel (ρ.map f) (Real.sqrt s : ℂ)
  let E := e.prodCongr planeParts
  haveI : IsProbabilityMeasure J := by unfold J; infer_instance
  have hfst : (J.map E).fst = J.fst.map e := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst E.measurable,
      Measure.map_map e.measurable measurable_fst]
    rfl
  have hsnd : (J.map E).snd = J.snd.map planeParts := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd E.measurable,
      Measure.map_map planeParts.measurable measurable_snd]
    rfl
  have hinfo : jointInformation (J.map E) = jointInformation J := by
    rw [jointInformation, jointInformation, hfst, hsnd,
      Measure.map_prod_map J.fst J.snd e.measurable planeParts.measurable]
    exact flash_klDiv_map_equiv _ _ E
  have hp := Measure.map_prod_map ρ circularNoise hf measurable_id
  rw [Measure.map_id] at hp
  change jointInformation J = _
  rw [← hinfo]
  unfold J
  rw [fixedGainJointKernel_apply, hp, Measure.map_map E.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
  apply congrArg (jointMutualInformation (X := V) (Y := Fin 2 → ℝ))
  congr 1
  funext z
  refine Prod.ext rfl ?_
  funext i
  change planeParts ((Real.sqrt s : ℂ) * x z.1 + z.2) i =
    Real.sqrt s * planeParts (x z.1) i + planeParts z.2 i
  fin_cases i
  · change ((Real.sqrt s : ℂ) * x z.1 + z.2).re = Real.sqrt s * (x z.1).re + z.2.re
    simp [Complex.mul_re]
  · change ((Real.sqrt s : ℂ) * x z.1 + z.2).im = Real.sqrt s * (x z.1).im + z.2.im
    simp [Complex.mul_im]

/-- The two fixed-gain kernel identities with a single covariance pair,
independent of the gain, and an exact physical power bound. -/
theorem gaussian_complex_kernel_rates {ι : Type*} [Fintype ι]
    (ρ : Measure ((ι → ℝ) × ℂ)) [IsProbabilityMeasure ρ]
    (h : HasGaussianLaw (fun z => (z.1,planeParts z.2)) ρ) :
    ∃ A B : Plane, A.PosSemidef ∧ B.PosSemidef ∧ (A-B).PosSemidef ∧
      A.trace ≤ 2 * ∫ x, ‖x‖^2 ∂ρ.snd ∧
      ∀ s : ℝ, 0 ≤ s →
        jointInformation (fixedGainJointKernel (ρ.snd.map (fun x => (x,x))) (Real.sqrt s : ℂ)) =
          ENNReal.ofReal (Real.log (1+s • A).det / 2) ∧
        jointInformation (fixedGainJointKernel ρ (Real.sqrt s : ℂ)) =
          ENNReal.ofReal ((Real.log (1+s • A).det - Real.log (1+s • B).det) / 2) := by
  let P := ρ.prod circularNoise
  let U := fun z : ((ι → ℝ) × ℂ) × ℂ => z.1.1
  let X := fun z : ((ι → ℝ) × ℂ) × ℂ => planeParts z.1.2
  let Z := fun z : ((ι → ℝ) × ℂ) × ℂ => planeParts z.2
  let F := fun z : (ι → ℝ) × ℂ => (z.1,planeParts z.2)
  have hu : Measurable U := measurable_fst.comp measurable_fst
  have hx : Measurable X := planeParts.measurable.comp (measurable_snd.comp measurable_fst)
  have hz : Measurable Z := planeParts.measurable.comp measurable_snd
  have hf : Measurable F := measurable_fst.prodMk (planeParts.measurable.comp measurable_snd)
  have hj : HasGaussianLaw (fun ω => (U ω,X ω)) P := by
    refine ⟨(hu.prodMk hx).aemeasurable, ?_⟩
    change IsGaussian ((ρ.prod circularNoise).map (F ∘ Prod.fst))
    rw [← Measure.map_map hf measurable_fst]
    change IsGaussian ((ρ.prod circularNoise).fst.map F)
    rw [Measure.fst_prod]
    exact h.isGaussian_map
  have hz' : P.map Z = vectorGaussian (0 : Fin 2 → ℝ) (1/2) := by
    change (ρ.prod circularNoise).map (planeParts ∘ Prod.snd) = _
    rw [← Measure.map_map planeParts.measurable measurable_snd]
    change (ρ.prod circularNoise).snd.map planeParts = _
    rw [Measure.snd_prod, circularNoise_plane]
  have hi : IndepFun (fun ω => (U ω,X ω)) Z P := indepFun_prod hf planeParts.measurable
  obtain ⟨_,R,_,_,_,ha,hb,hc,ht,hmi⟩ := gaussian_plane_cloud_information hj hu hx hz hz' hi
  refine ⟨_,_,ha,hb,hc,?_,?_⟩
  · have he : (∫ z, (X z 0)^2 + (X z 1)^2 ∂P) = ∫ x, ‖x‖^2 ∂ρ.snd := by
      have hp : P.map (fun z => z.1.2) = ρ.snd := by
        change (ρ.prod circularNoise).map (Prod.snd ∘ Prod.fst) = _
        rw [← Measure.map_map measurable_snd measurable_fst]
        change (ρ.prod circularNoise).fst.map Prod.snd = _
        rw [Measure.fst_prod]
        rfl
      rw [← hp, integral_map (show Measurable (fun z : ((ι → ℝ) × ℂ) × ℂ => z.1.2) by fun_prop).aemeasurable
        (show Measurable (fun z : ℂ => ‖z‖^2) by fun_prop).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with z
      change z.1.2.re^2 + z.1.2.im^2 = ‖z.1.2‖^2
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rwa [← he]
  intro s hs
  have ht' := plane_kernel_coordinates ρ Prod.snd Prod.snd measurable_snd measurable_snd planeParts s
  have hc' := plane_kernel_coordinates ρ Prod.fst Prod.snd measurable_fst measurable_snd
    (MeasurableEquiv.refl (ι → ℝ)) s
  have hd : ρ.map (fun a => (a.2,a.2)) = ρ.snd.map (fun x => (x,x)) := by
    rw [Measure.snd, Measure.map_map (by fun_prop) measurable_snd]
    rfl
  have he : ρ.map (fun a => (a.1,a.2)) = ρ := Measure.map_id
  rw [hd] at ht'
  rw [he] at hc'
  rw [ht', hc']
  exact hmi s hs

open Lean in
run_cmd do
  for decl in [``plane_kernel_coordinates, ``gaussian_complex_kernel_rates] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
