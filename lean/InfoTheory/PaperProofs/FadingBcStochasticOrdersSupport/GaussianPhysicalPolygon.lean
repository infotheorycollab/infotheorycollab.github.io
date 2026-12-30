import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneAverage
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneKernel
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPhysicalEndpoint
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianMixture

open MeasureTheory ProbabilityTheory InformationTheory Set
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders


/-- Physical rate inequalities for an arbitrary finite-dimensional Gaussian
auxiliary. Neither centering nor a positive definite joint covariance is assumed. -/
def physicalGaussianPolygon (μ₁ μ₂ : Measure ℂ) (p : ℝ) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧
  ∃ (d : ℕ) (ν : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) ℂ),
    IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧
    HasGaussianLaw (fun z => (z.1, planeParts z.2)) (ν ⊗ₘ κ) ∧
    Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν) ∧ (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ p ∧
    ENNReal.ofReal r.2 ≤ fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ) ∧
    ENNReal.ofReal (r.1+r.2) ≤
      fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))) ∧
    ENNReal.ofReal (r.1+r.2) ≤
      fadingConditionalInformation μ₁ ν κ + fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)

/-- The component powers and the auxiliary dimensions can vary across
the finitely many time-sharing components. -/
def physicalGaussianMixtures (μ₁ μ₂ : Measure ℂ) (P : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ (n : ℕ) (w p : Fin n → ℝ) (q : Fin n → ℝ × ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∑ i, w i * p i) ≤ P ∧
    (∀ i, physicalGaussianPolygon μ₁ μ₂ (p i) (q i)) ∧
    r.1 = ∑ i, w i * (q i).1 ∧ r.2 = ∑ i, w i * (q i).2}

theorem physical_gaussian_polygon_le (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm₁ : Integrable id (μ₁.map (fun h : ℂ => ‖h‖^2))) (hm₂ : Integrable id (μ₂.map (fun h : ℂ => ‖h‖^2)))
    {p : ℝ} {r : ℝ × ℝ} (hr : physicalGaussianPolygon μ₁ μ₂ p r) :
    gaussianPolygon (μ₁.map (fun h : ℂ => ‖h‖^2)) (μ₂.map (fun h : ℂ => ‖h‖^2)) p r := by
  have hg : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  haveI : IsProbabilityMeasure (μ₁.map (fun h : ℂ => ‖h‖^2)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hs (μ : Measure ℂ) : ∀ᵐ s ∂(μ.map (fun h : ℂ => ‖h‖^2)), 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  obtain ⟨h₁,h₂,d,ν,κ,hν,hκ,hj,_,hp,hw,ht,hm⟩ := hr
  haveI : IsProbabilityMeasure ν := hν
  haveI : IsMarkovKernel κ := hκ
  obtain ⟨A,B,ha,hb,hc,htr,h⟩ := gaussian_complex_kernel_rates (ν ⊗ₘ κ) hj
  rw [Measure.snd_compProd] at htr h
  haveI : IsProbabilityMeasure ((κ ∘ₘ ν).map (fun x => (x,x))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  obtain ⟨htot,htp⟩ := gaussian_coherent_average μ₁ hm₁
    ((κ ∘ₘ ν).map (fun x => (x,x))) A 0 ha Matrix.PosSemidef.zero (by simpa using ha)
    (fun s hs' => by simpa using (h s hs').1)
  obtain ⟨hu₁,hp₁⟩ := gaussian_coherent_average μ₁ hm₁ (ν ⊗ₘ κ) A B ha hb hc
    (fun s hs' => (h s hs').2)
  obtain ⟨hu₂,hp₂⟩ := gaussian_coherent_average μ₂ hm₂ (ν ⊗ₘ κ) A B ha hb hc
    (fun s hs' => (h s hs').2)
  obtain ⟨hpriv,hpp⟩ := gaussian_coherent_conditional μ₁ hm₁ ν κ A B ha hb hc htot hu₁ hp₁
  rw [hu₂, ENNReal.ofReal_le_ofReal_iff hp₂] at hw
  rw [htot, ENNReal.ofReal_le_ofReal_iff htp] at ht
  rw [hpriv, hu₂, ← ENNReal.ofReal_add hpp hp₂,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hpp hp₂)] at hm
  exact gaussianPolygon_of_determinants _ _ (hs μ₁) (hs μ₂) A B ha hb hc
    (htr.trans (mul_le_mul_of_nonneg_left hp (by norm_num))) h₁ h₂ hw ht hm hm₁

/-- A deterministic zero vector and the circular input form a jointly
Gaussian pair, also in the zero-power case. -/
theorem circular_constant_joint_gaussian (P : ℝ≥0) :
    HasGaussianLaw (fun z => (z.1,planeParts z.2))
      ((Measure.dirac (0 : Fin 1 → ℝ)) ⊗ₘ Kernel.const _ (circularPowerInput P)) := by
  let ν := circularPowerInput P
  let x := fun (i : Fin 2) (z : ℂ) => planeParts z i
  have hm (i) : Measurable (x i) := (measurable_pi_apply i).comp planeParts.measurable
  have hl (i) : ν.map (x i) = gaussianReal 0 (P/2) := by
    change (circularPowerInput P).map ((fun z : Fin 2 → ℝ => z i) ∘ planeParts) = _
    rw [← Measure.map_map (measurable_pi_apply i) planeParts.measurable,
      circularPowerInput_parts, vectorGaussian, Measure.pi_map_eval]
    simp
  have hi : iIndepFun x ν := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
    simp_rw [hl]
    exact circularPowerInput_parts P
  have hx (i) : HasGaussianLaw (x i) ν :=
    ⟨(hm i).aemeasurable, by rw [hl]; infer_instance⟩
  have hg : HasGaussianLaw planeParts ν := hi.hasGaussianLaw hx
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) := 0
  have hj := hg.map_fun (L.prod (ContinuousLinearMap.id ℝ _))
  rw [Measure.compProd_const, Measure.dirac_prod]
  have hf : Measurable (fun z : (Fin 1 → ℝ) × ℂ => (z.1,planeParts z.2)) :=
    measurable_fst.prodMk (planeParts.measurable.comp measurable_snd)
  refine ⟨hf.aemeasurable, ?_⟩
  rw [Measure.map_map hf measurable_prodMk_left]
  exact hj.isGaussian_map

theorem physical_gaussian_endpoint (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm : Integrable id (μ₁.map (fun h : ℂ => ‖h‖^2))) (P : ℝ≥0) (hp : 0 < P) :
    (gainLogCapacity (μ₁.map (fun h : ℂ => ‖h‖^2)) P, 0) ∈ physicalGaussianMixtures μ₁ μ₂ P := by
  let C := gainLogCapacity (μ₁.map (fun h : ℂ => ‖h‖^2)) P
  let ν := Measure.dirac (0 : Fin 1 → ℝ)
  let κ := Kernel.const (Fin 1 → ℝ) (circularPowerInput P)
  have hg : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  have hs : ∀ᵐ s ∂(μ₁.map (fun h : ℂ => ‖h‖^2)), 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  have hc : 0 ≤ C := integral_nonneg_of_ae (hs.mono fun s h =>
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg h P.property)))
  obtain ⟨_,hi,he,_,_,ht,_⟩ := gaussian_physical_endpoint μ₁ μ₂ hm P hp
  have hk : κ ∘ₘ ν = circularPowerInput P := by
    unfold κ ν
    rw [Measure.const_comp, measure_univ, one_smul]
  have hf : fadingConditionalInformation μ₁ ν κ = ENNReal.ofReal C := by
    unfold ν κ
    rw [fadingConditionalInformation, lintegral_dirac, Kernel.const_apply]
    exact ht
  refine ⟨1, fun _ => 1, fun _ => (P : ℝ), fun _ => (C,0), fun _ => zero_le_one,
    by simp, by simp, fun _ => ?_, by simp [C], by simp⟩
  refine ⟨hc,le_rfl,1,ν,κ,inferInstance,inferInstance,circular_constant_joint_gaussian P,
    ?_,?_,?_,?_,?_⟩
  · rw [hk]; exact hi
  · rw [hk]; exact he.le
  · change ENNReal.ofReal 0 ≤ _
    rw [ENNReal.ofReal_zero, ← ENNReal.bot_eq_zero]
    exact bot_le
  · change ENNReal.ofReal (C + 0) ≤ _
    rw [hk, add_zero]
    exact ht.ge
  · change ENNReal.ofReal (C + 0) ≤ _
    rw [hf, add_zero]
    exact le_add_of_nonneg_right bot_le

/-- Theorem 5(i) for arbitrary finite-dimensional real Gaussian auxiliaries,
including noncentered and singular joint laws, finite time and power sharing
under an average power constraint, and closure. -/
theorem gaussian_physical_closed_face (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm₁ : Integrable id (μ₁.map (fun h : ℂ => ‖h‖^2)))
    (hmean : 0 < ∫ s, s ∂(μ₁.map (fun h : ℂ => ‖h‖^2)))
    (ho : ∀ t > 0, (∫ s, min s t ∂(μ₂.map (fun h : ℂ => ‖h‖^2))) ≤ ∫ s, min s t ∂(μ₁.map (fun h : ℂ => ‖h‖^2)))
    (hne : μ₁.map (fun h : ℂ => ‖h‖^2) ≠ μ₂.map (fun h : ℂ => ‖h‖^2)) {P : ℝ} (hP : 0 < P) :
    closure (physicalGaussianMixtures μ₁ μ₂ P) ∩
      {r : ℝ × ℝ | r.1+r.2 = gainLogCapacity (μ₁.map (fun h : ℂ => ‖h‖^2)) P} =
        {(gainLogCapacity (μ₁.map (fun h : ℂ => ‖h‖^2)) P,0)} := by
  have hg : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  haveI : IsProbabilityMeasure (μ₁.map (fun h : ℂ => ‖h‖^2)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (μ₂.map (fun h : ℂ => ‖h‖^2)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hs (μ : Measure ℂ) : ∀ᵐ s ∂(μ.map (fun h : ℂ => ‖h‖^2)), 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  have hm₂ := (integrable_and_mean_of_truncation_order _ _ (hs μ₁) (hs μ₂) hm₁ ho).1
  have hsub : physicalGaussianMixtures μ₁ μ₂ P ⊆ gaussianMixtures (μ₁.map (fun h : ℂ => ‖h‖^2)) (μ₂.map (fun h : ℂ => ‖h‖^2)) P := by
    rintro r ⟨n,w,p,q,hw,hsw,hp,hq,h₁,h₂⟩
    exact ⟨n,w,p,q,hw,hsw,hp,fun i => physical_gaussian_polygon_le μ₁ μ₂ hm₁ hm₂ (hq i),h₁,h₂⟩
  apply Set.Subset.antisymm
  · intro r hr
    rw [← gaussian_mixture_face _ _ (hs μ₁) (hs μ₂) hm₁ hmean ho hne hP]
    exact ⟨closure_mono hsub hr.1,hr.2⟩
  · intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    have he := physical_gaussian_endpoint μ₁ μ₂ hm₁ P.toNNReal (Real.toNNReal_pos.mpr hP)
    rw [Real.coe_toNNReal _ hP.le] at he
    exact ⟨subset_closure he, add_zero _⟩

open Lean in
run_cmd do
  for decl in [``physicalGaussianPolygon, ``physicalGaussianMixtures,
      ``physical_gaussian_polygon_le, ``circular_constant_joint_gaussian,
      ``physical_gaussian_endpoint, ``gaussian_physical_closed_face] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
