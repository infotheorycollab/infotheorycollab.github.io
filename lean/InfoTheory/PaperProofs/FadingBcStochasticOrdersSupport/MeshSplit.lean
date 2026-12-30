import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshComparison

/-! Exact law of the split complex Gaussian observations in Lemma 3(2).
Use standard noises on both branches and put the weights on their sum. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private noncomputable def meshObservation (s : ℝ) : Kernel ℂ ℂ :=
  ((Kernel.id : Kernel ℂ ℂ) ×ₖ Kernel.const ℂ circularNoise).map
    (fun z => (Real.sqrt s : ℂ)*z.1 + z.2)

private instance (s : ℝ) : IsMarkovKernel (meshObservation s) := by
  unfold meshObservation
  apply Kernel.IsMarkovKernel.map
  fun_prop

private theorem meshObservation_apply (s : ℝ) (x : ℂ) :
    meshObservation s x = circularNoise.map (fun z => (Real.sqrt s : ℂ)*x + z) := by
  unfold meshObservation
  rw [Kernel.map_apply _ (by fun_prop),Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

private theorem meshObservation_joint (ν : Measure ℂ) [IsProbabilityMeasure ν] (s : ℝ) :
    complexGainJoint ν s = ν ⊗ₘ meshObservation s := by
  ext A hA
  rw [complexGainJoint,Measure.map_apply (by fun_prop) hA,Measure.prod_apply
    ((show Measurable (fun p : ℂ × ℂ => (p.1,(Real.sqrt s : ℂ)*p.1+p.2)) by fun_prop) hA),
    Measure.compProd_apply hA]
  refine lintegral_congr fun x => ?_
  rw [meshObservation_apply,Measure.map_apply (by fun_prop) (measurable_prodMk_left hA)]
  rfl

private noncomputable def meshRecombine (η : ℝ) (z : ℂ × ℂ) :=
  (Real.sqrt (1-η) : ℂ)*z.1 + (Real.sqrt η : ℂ)*z.2

private theorem mesh_noise_law {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    (circularNoise.prod circularNoise).map (meshRecombine η) = circularNoise := by
  have h : ‖(Real.sqrt (1-η) : ℂ)‖^2 = 1-η := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (sub_nonneg.mpr hη'.le)]
  have he := gaussian_garbling_fixed_gains (h₁ := 1) (h₂ := Real.sqrt (1-η)) (x := 0)
    (by rw [h,norm_one,one_pow];linarith)
  unfold meshRecombine
  simpa only [degradeObservation,one_ne_zero,if_false,div_one,mul_zero,zero_add,
    h,norm_one,one_pow,sub_sub_cancel,show (fun z : ℂ => z) = id from rfl,Measure.map_id] using he

private theorem meshObservation_split {s η : ℝ} (_hs : 0 ≤ s) (hη : 0 < η) (hη' : η < 1)
    (x y : ℂ) :
    meshObservation s x =
      ((meshObservation (s/(1-η)) y).prod (meshObservation (s/η) (x-y))).map
        (meshRecombine η) := by
  have hm : Measurable (meshRecombine η) := by unfold meshRecombine; fun_prop
  have hh (t : ℝ) (ht : 0 < t) :
      (Real.sqrt t : ℂ) * Real.sqrt (s/t) = Real.sqrt s := by
    rw [← Complex.ofReal_mul,← Real.sqrt_mul ht.le,mul_div_cancel₀ _ ht.ne']
  simp only [meshObservation_apply]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),Measure.map_map hm (by fun_prop)]
  conv_lhs =>
    rw [← mesh_noise_law hη hη', Measure.map_map (by fun_prop) hm]
  congr 1
  funext z
  rcases z with ⟨z₁,z₂⟩
  simp only [Function.comp_apply,Prod.map_apply,meshRecombine,mul_add,← mul_assoc,
    hh η hη,hh (1-η) (sub_pos.mpr hη')]
  ring

theorem mesh_gain_split (ν : Measure ℂ) [IsProbabilityMeasure ν] {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hη' : η < 1) {e f : ℂ → ℂ}
    (he : Measurable e) (hf : Measurable f) :
    complexGainInformation (ν.map e) s ≤
      complexGainInformation (ν.map f) (s/(1-η)) +
        complexGainInformation (ν.map (fun x => e x - f x)) (s/η) := by
  have hg := he.sub hf
  haveI : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map (fun x => e x - f x)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  unfold complexGainInformation
  rw [meshObservation_joint,meshObservation_joint,meshObservation_joint]
  exact mesh_joint_comparison ν _ _ _ he hf hg
    (show Measurable (meshRecombine η) by unfold meshRecombine; fun_prop)
    (fun x => meshObservation_split hs hη hη' (e x) (f x))

open Lean in
run_cmd do
  let decl := ``mesh_gain_split
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
