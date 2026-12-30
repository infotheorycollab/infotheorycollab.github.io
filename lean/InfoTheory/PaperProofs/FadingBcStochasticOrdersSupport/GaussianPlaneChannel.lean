import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneShear

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
local notation "Vec" => Fin 2 → ℝ

theorem plane_noise_covariance [IsProbabilityMeasure P] {Z : Ω → Vec}
    (hm : Measurable Z) (hz : P.map Z = vectorGaussian (0 : Fin 2 → ℝ) (1/2)) :
    HasGaussianLaw Z P ∧ twicePlaneCov P Z = 1 := by
  let z := fun (i : Fin 2) (ω : Ω) => Z ω i
  have h (i : Fin 2) : Measurable (z i) := (measurable_pi_apply i).comp hm
  have hl (i : Fin 2) : P.map (z i) = gaussianReal 0 (1/2) := by
    change P.map ((fun x : Fin 2 → ℝ => x i) ∘ Z) = _
    rw [← Measure.map_map (measurable_pi_apply i) hm, hz, vectorGaussian, Measure.pi_map_eval]
    simp
  have hi : iIndepFun z P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (h i).aemeasurable)]
    simp_rw [hl]
    exact hz
  have hg (i) : HasGaussianLaw (z i) P :=
    ⟨(h i).aemeasurable, by rw [hl]; infer_instance⟩
  refine ⟨hi.hasGaussianLaw hg, ?_⟩
  ext i j
  change 2 * cov[z i,z j; P] = _
  by_cases hij : i = j
  · subst j
    have hv := variance_map (μ := P) (X := fun x : ℝ => x) measurable_id.aemeasurable (h i).aemeasurable
    rw [hl, variance_fun_id_gaussianReal] at hv
    change _ = Var[z i; P] at hv
    rw [covariance_self (h i).aemeasurable, ← hv, Matrix.one_apply_eq]
    norm_num
  · rw [(hi.indepFun hij).covariance_eq_zero (hg i).memLp_two (hg j).memLp_two,
      Matrix.one_apply_ne hij, mul_zero]

theorem independent_plane_shift_law {Γ : Type*} [MeasurableSpace Γ]
    [IsProbabilityMeasure P] {U : Ω → Γ} {N Y : Ω → Vec}
    (hu : Measurable U) (hn : Measurable N) (hi : IndepFun U N P)
    (b : Γ → Vec) (hb : Measurable b) (hy : ∀ ω, Y ω = N ω + b (U ω)) :
    conditionalTranslate ((P.map U).prod (P.map N)) b = P.map (fun ω => (U ω,Y ω)) := by
  have ht : Measurable (fun z : Γ × (Fin 2 → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  rw [conditionalTranslate, ← hi.map_prod_eq_prod_map_map hu.aemeasurable hn.aemeasurable,
    Measure.map_map ht (hu.prodMk hn)]
  simp_rw [hy] <;> rfl

/-- At a fixed gain the signal may have a singular covariance, including zero. -/
theorem plane_input_information {X Z : Ω → Vec} (hX : HasGaussianLaw X P)
    (hm : Measurable X) (hn : Measurable Z)
    (hz : P.map Z = vectorGaussian (0 : Fin 2 → ℝ) (1/2)) (hi : IndepFun X Z P)
    {s : ℝ} (hs : 0 ≤ s) :
    let Y := Real.sqrt s • X + Z
    let D := (1 + s • twicePlaneCov P X).det
    HasGaussianLaw Y P ∧ twicePlaneCov P Y = 1 + s • twicePlaneCov P X ∧
    0 < (twicePlaneCov P Y).det ∧ PlaneEntropyData (P.map Y) D ∧
    jointMutualInformation (P.map (fun ω => (X ω,Y ω))) = ENNReal.ofReal (Real.log D / 2) := by
  haveI := hX.isProbabilityMeasure
  haveI : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let b : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := Real.sqrt s • ContinuousLinearMap.id ℝ _
  let Y := Real.sqrt s • X + Z
  have hym : Measurable Y := (b.measurable.comp hm).add hn
  obtain ⟨hZ,hcov⟩ := plane_noise_covariance hn hz
  obtain ⟨hc,hd⟩ := gaussian_output_covariance hX hZ hi hcov hs
  have hy : HasGaussianLaw Y P :=
    ((hi.comp b.measurable measurable_id).hasGaussianLaw (hX.map b) hZ).add
  have he := independent_plane_shift_law (Y := Y) hm hn hi b b.measurable
    (fun ω => add_comm (b (X ω)) (Z ω))
  rw [hz] at he
  have hh := plane_shift_information_det (P.map X) _ plane_noise_entropy_data b b.measurable
    hy hym hd (by rw [he, Measure.snd_map_prodMk hm hym])
  change twicePlaneCov P Y = _ at hc
  rw [he, hc, Real.log_one, sub_zero] at hh
  exact ⟨hy,hc,hd,hh⟩

theorem independent_plane_regroup {Γ : Type*} [MeasurableSpace Γ]
    [IsProbabilityMeasure P] {U : Ω → Γ} {R Z : Ω → Vec}
    (hu : Measurable U) (hr : Measurable R) (hz : Measurable Z)
    (hi : IndepFun U R P) (hn : IndepFun (fun ω => (U ω, R ω)) Z P) :
    IndepFun U (fun ω => (R ω, Z ω)) P := by
  have h := hn.map_prod_eq_prod_map_map (hu.prodMk hr).aemeasurable hz.aemeasurable
  rw [hi.map_prod_eq_prod_map_map hu.aemeasurable hr.aemeasurable] at h
  have hj : IndepFun R Z P := hn.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable (hr.prodMk hz).aemeasurable,
    hj.map_prod_eq_prod_map_map hr.aemeasurable hz.aemeasurable,
    ← Measure.prodAssoc_prod, ← h, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hu.prodMk hr).prodMk hz)] <;> rfl

/-- Fixed-gain determinant rates for the actual joint laws, with the same
regression matrix and private covariance at every squared gain. -/
theorem gaussian_plane_cloud_information {ι : Type*} [Fintype ι]
    {U : Ω → ι → ℝ} {X Z : Ω → Vec}
    (h : HasGaussianLaw (fun ω => (U ω, X ω)) P)
    (hu : Measurable U) (hx : Measurable X) (hn : Measurable Z)
    (hz : P.map Z = vectorGaussian (0 : Fin 2 → ℝ) (1/2))
    (hi : IndepFun (fun ω => (U ω, X ω)) Z P) :
    ∃ L : (ι → ℝ) →L[ℝ] (Fin 2 → ℝ), ∃ R : Ω → Vec,
      X = (L ∘ U) + R ∧ HasGaussianLaw R P ∧ IndepFun U R P ∧
      (twicePlaneCov P X).PosSemidef ∧ (twicePlaneCov P R).PosSemidef ∧
      (twicePlaneCov P X - twicePlaneCov P R).PosSemidef ∧
      (twicePlaneCov P X).trace ≤ 2 * ∫ ω, (X ω 0)^2 + (X ω 1)^2 ∂P ∧
      ∀ s : ℝ, 0 ≤ s →
      let Y := Real.sqrt s • X + Z
      let D := (1 + s • twicePlaneCov P X).det
      let E := (1 + s • twicePlaneCov P R).det
      jointMutualInformation (P.map (fun ω => (X ω,Y ω))) = ENNReal.ofReal (Real.log D / 2) ∧
      jointMutualInformation (P.map (fun ω => (U ω,Y ω))) =
        ENNReal.ofReal ((Real.log D - Real.log E) / 2) := by
  haveI := h.isProbabilityMeasure
  haveI : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  obtain ⟨L,R,he,hR,hIR,ha,hb,hc,ht⟩ := gaussian_innovation_covariances h
  refine ⟨L,R,he,hR,hIR,ha,hb,hc,ht,?_⟩
  have hX : HasGaussianLaw X P := h.map_fun (ContinuousLinearMap.snd ℝ _ _)
  have hr' (ω) : X ω - L (U ω) = R ω := by
    rw [he, Pi.add_apply, Function.comp_apply, add_sub_cancel_left]
  have hr : Measurable R := by
    rw [← show (fun ω => X ω - L (U ω)) = R from funext hr']
    fun_prop
  have hIZ : IndepFun (fun ω => (U ω, R ω)) Z P := by
    have hj := hi.comp (show Measurable (fun z : (ι → ℝ) × (Fin 2 → ℝ) =>
      (z.1, z.2 - L z.1)) by fun_prop) measurable_id
    simpa only [Function.comp_def, hr', id_eq] using hj
  have hiX : IndepFun X Z P := hi.comp measurable_snd measurable_id
  have hiR : IndepFun R Z P := hIZ.comp measurable_snd measurable_id
  intro s hs
  let Y := Real.sqrt s • X + Z
  let N := Real.sqrt s • R + Z
  let b := fun u => Real.sqrt s • L u
  have hbm : Measurable b := by unfold b; fun_prop
  have hs' : Measurable (fun _ : Ω => Real.sqrt s) := measurable_const
  have hym : Measurable Y := (hs'.smul hx).add hn
  have hnm : Measurable N := (hs'.smul hr).add hn
  haveI : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hnm.aemeasurable).mpr inferInstance
  have hin : IndepFun U N P :=
    (independent_plane_regroup hu hr hn hIR hIZ).comp measurable_id
      (show Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sqrt s • z.1 + z.2)
        by fun_prop)
  have heq := independent_plane_shift_law (Y := Y) hu hnm hin b hbm (by
    intro ω
    change Real.sqrt s • X ω + Z ω = Real.sqrt s • R ω + Z ω + Real.sqrt s • L (U ω)
    rw [he, Pi.add_apply, Function.comp_apply, smul_add]
    abel)
  obtain ⟨hy,hcov,hd,_,hix⟩ := plane_input_information hX hx hn hz hiX hs
  obtain ⟨_,_,_,hdn,_⟩ := plane_input_information hR hr hn hz hiR hs
  change HasGaussianLaw Y P at hy
  change twicePlaneCov P Y = _ at hcov
  have hmi := (plane_shift_information_det (P.map U) (P.map N) hdn b hbm hy hym hd
    (by rw [heq, Measure.snd_map_prodMk hu hym])).2
  rw [heq, hcov] at hmi
  exact ⟨hix,hmi⟩

open Lean in
run_cmd do
  for decl in [``plane_noise_covariance, ``independent_plane_shift_law,
      ``plane_input_information, ``independent_plane_regroup, ``gaussian_plane_cloud_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
