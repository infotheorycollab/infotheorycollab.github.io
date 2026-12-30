import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseShiftFiniteCanonical
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneEntropy
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCovariance
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockScaledEntropy

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem gaussian_scalar_surprisal (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (fun x => -Real.log (gaussianPDFReal a v x)) (gaussianReal a v) ∧
    (∫ x, -Real.log (gaussianPDFReal a v x) ∂gaussianReal a v) =
      Real.log (2 * Real.pi * (v : ℝ)) / 2 + 1/2 := by
  have hp : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  have he (x : ℝ) : -Real.log (gaussianPDFReal a v x) =
      Real.log (2 * Real.pi * (v : ℝ)) / 2 + (x-a)^2 / (2*(v : ℝ)) := by
    rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hm : Integrable (fun x => (x-a)^2) (gaussianReal a v) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const a)).integrable_sq
  have hvar := variance_fun_id_gaussianReal (μ := a) (v := v)
  rw [ProbabilityTheory.variance_eq_integral (X := fun z : ℝ => z) measurable_id.aemeasurable,
    integral_id_gaussianReal] at hvar
  simp_rw [he]
  refine ⟨(integrable_const _).add (hm.div_const _), ?_⟩
  rw [integral_add (integrable_const _) (hm.div_const _), integral_const, integral_div, hvar,
    probReal_univ, one_smul]
  field_simp <;> ring

/-- Differential entropy after a triangular change of variables. The shift may
depend measurably on the first coordinate, and both means are unrestricted. -/
theorem gaussian_shear_entropy (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (b : ℝ → ℝ) (hb : Measurable b) (a c : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : P.map (fun z => (z.1,z.2 + b z.1)) = (gaussianReal a v).prod (gaussianReal c w)) :
    canonicalDensityEntropy volume P =
      Real.log (2 * Real.pi) + 1 + Real.log ((v : ℝ) * (w : ℝ)) / 2 := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun z => (z.1, z.2 + b z.1)
      invFun := fun z => (z.1, z.2 - b z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hb.comp measurable_fst)) }
  have hvol : (volume : Measure (ℝ × ℝ)).map e = volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.volume_eq_prod,
      Measure.prod_apply (e.measurable hs), Measure.prod_apply hs]
    congr 1 with x
    have ht := congrArg (fun m : Measure ℝ => m (Prod.mk x ⁻¹' s))
      (map_add_right_eq_self (volume : Measure ℝ) (b x))
    rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)] at ht
    exact ht
  change P.map e = _ at he
  rw [← canonicalDensityEntropy_map_equiv volume P e, hvol, he]
  let μ := (gaussianReal a v).prod (gaussianReal c w)
  let g := fun z : ℝ × ℝ => gaussianPDFReal a v z.1 * gaussianPDFReal c w z.2
  have hg : Measurable (fun z => ENNReal.ofReal (g z)) := by unfold g; fun_prop
  have hg0 (z) : 0 ≤ g z := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (g z)) := by
    unfold μ g
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hw,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
      Measure.volume_eq_prod]
    simp_rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] <;> rfl
  have hE : canonicalDensityEntropy volume μ = ∫ z, -Real.log (g z) ∂μ := by
    unfold canonicalDensityEntropy
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hg
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (ℝ × ℝ)) hg] with z hz
    rw [hz, ENNReal.toReal_ofReal (hg0 z), smul_eq_mul, mul_neg]
  have hlog (z) : -Real.log (g z) =
      -Real.log (gaussianPDFReal a v z.1) + -Real.log (gaussianPDFReal c w z.2) := by
    unfold g
    rw [Real.log_mul (gaussianPDFReal_pos _ _ _ hv).ne' (gaussianPDFReal_pos _ _ _ hw).ne']
    ring
  obtain ⟨hi,hi'⟩ := gaussian_scalar_surprisal a v hv
  obtain ⟨hj,hj'⟩ := gaussian_scalar_surprisal c w hw
  rw [hE]
  unfold μ
  simp_rw [hlog]
  rw [integral_add (hi.comp_fst _) (hj.comp_snd _),
    integral_fun_fst (fun x => -Real.log (gaussianPDFReal a v x)),
    integral_fun_snd (fun x => -Real.log (gaussianPDFReal c w x)), hi', hj',
    probReal_univ, probReal_univ, one_smul, one_smul,
    Real.log_mul (by positivity) (NNReal.coe_ne_zero.mpr hv),
    Real.log_mul (by positivity) (NNReal.coe_ne_zero.mpr hw),
    Real.log_mul (NNReal.coe_ne_zero.mpr hv) (NNReal.coe_ne_zero.mpr hw)]
  ring


/-- Exact entropy of an arbitrary nondegenerate real planar Gaussian, in
the twice-covariance normalization used for the complex broadcast channel. -/
theorem gaussian_plane_entropy_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin 2 → ℝ} (hX : HasGaussianLaw X P) (hm : Measurable X)
    (hd : 0 < (twicePlaneCov P X).det) :
    canonicalDensityEntropy volume (P.map X) =
      Real.log Real.pi + 1 + Real.log (twicePlaneCov P X).det / 2 := by
  haveI := hX.isProbabilityMeasure
  haveI : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let x (ω : Ω) := X ω 0
  let y (ω : Ω) := X ω 1
  let F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let G := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have hx : HasGaussianLaw x P := hX.map_fun F
  have hy : HasGaussianLaw y P := hX.map_fun G
  have hdet : (twicePlaneCov P X).det =
      4 * (Var[x; P] * Var[y; P] - cov[x,y; P]^2) := by
    simp only [Matrix.det_fin_two, twicePlaneCov, Matrix.of_apply]
    change 2 * cov[x,x; P] * (2 * cov[y,y; P]) -
      2 * cov[x,y; P] * (2 * cov[y,x; P]) = _
    rw [covariance_comm y x, covariance_self hx.aemeasurable, covariance_self hy.aemeasurable]
    ring
  have hp : 0 < Var[x; P] := by
    by_contra! hh
    have hz := le_antisymm hh (variance_nonneg x P)
    rw [hdet, hz, zero_mul] at hd
    nlinarith [sq_nonneg cov[x,y; P]]
  let t := cov[x,y; P] / Var[x; P]
  let r := fun ω => y ω - t * x ω
  have hr : HasGaussianLaw r P := hX.map_fun (G - t • F)
  have hi : IndepFun x r P := by
    have hj : HasGaussianLaw (fun ω => (x ω,r ω)) P := hX.map_fun (F.prod (G - t • F))
    apply hj.indepFun_of_covariance_eq_zero
    unfold r
    rw [covariance_fun_sub_right hx.memLp_two hy.memLp_two (hx.memLp_two.const_mul t),
      covariance_const_mul_right, covariance_self hx.aemeasurable, show t * Var[x; P] = cov[x,y; P] from div_mul_cancel₀ _ hp.ne',
      sub_self]
  have he : (twicePlaneCov P X).det = 4 * (Var[x; P] * Var[r; P]) := by
    unfold r
    rw [hdet, variance_fun_sub hy.memLp_two (hx.memLp_two.const_mul t),
      variance_const_mul, covariance_const_mul_right, covariance_comm y x]
    unfold t
    field_simp <;> ring
  have hpr : 0 < Var[r; P] := by
    rw [he] at hd
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hp.le h))) hd
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hvol : (volume : Measure (Fin 2 → ℝ)).map e = volume :=
    (volume_preserving_finTwoArrow ℝ).map_eq
  haveI : IsProbabilityMeasure ((P.map X).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  rw [← canonicalDensityEntropy_map_equiv volume (P.map X) e, hvol]
  rw [gaussian_shear_entropy ((P.map X).map e) (fun z => -(t*z)) (by fun_prop) (∫ ω, x ω ∂P)
    (∫ ω, r ω ∂P) _ _ (Real.toNNReal_pos.mpr hp).ne' (Real.toNNReal_pos.mpr hpr).ne']
  · rw [Real.coe_toNNReal _ hp.le, Real.coe_toNNReal _ hpr.le, he,
      Real.log_mul (by positivity : (4:ℝ) ≠ 0) (mul_pos hp hpr).ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_pos.ne',
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    <;> ring
  · have hshift : Measurable (fun z : ℝ × ℝ => (z.1,z.2 + -(t*z.1))) := by fun_prop
    rw [Measure.map_map hshift e.measurable,
      Measure.map_map (hshift.comp e.measurable) hm, ← hx.map_eq_gaussianReal, ← hr.map_eq_gaussianReal,
      ← hi.map_prod_eq_prod_map_map hx.aemeasurable hr.aemeasurable]
    congr 1


/-- Data reusable across successive independent shifts, first adding a
private signal to circular noise and then adding a cloud center. -/
structure PlaneEntropyData (ν : Measure (Fin 2 → ℝ)) (D : ℝ) : Prop where
  moment : ∀ i, Integrable (fun x => (x i)^2) ν
  finiteKL : klDiv ν (vectorGaussian (0 : Fin 2 → ℝ) 1) ≠ ⊤
  entropy : canonicalDensityEntropy volume ν = Real.log Real.pi + 1 + Real.log D / 2

theorem plane_noise_entropy_data :
    PlaneEntropyData (vectorGaussian (0 : Fin 2 → ℝ) (1/2)) 1 := by
  refine ⟨varianceGaussian_coordinate_sq_integrable _, vectorGaussian_standard_kl_ne_top _
    (by norm_num), ?_⟩
  rw [gaussian_plane_entropy (1/2) (by norm_num), Real.log_one]
  push_cast
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  ring

/-- Mutual information of a shift with Gaussian output, retaining the
output data for the next independent shift. -/
theorem plane_shift_information_det {Γ Ω : Type*} [MeasurableSpace Γ]
    [StandardBorelSpace Γ] [MeasurableSpace Ω]
    (μ : Measure Γ) [IsProbabilityMeasure μ] (ν : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure ν] {D : ℝ} (hν : PlaneEntropyData ν D)
    (b : Γ → Fin 2 → ℝ) (hb : Measurable b)
    {P : Measure Ω} {Y : Ω → Fin 2 → ℝ} (hY : HasGaussianLaw Y P) (hm : Measurable Y)
    (hd : 0 < (twicePlaneCov P Y).det)
    (hout : (conditionalTranslate (μ.prod ν) b).snd = P.map Y) :
    PlaneEntropyData (P.map Y) (twicePlaneCov P Y).det ∧
    jointMutualInformation (conditionalTranslate (μ.prod ν) b) =
      ENNReal.ofReal ((Real.log (twicePlaneCov P Y).det - Real.log D) / 2) := by
  let T := conditionalTranslate (μ.prod ν) b
  let Q := vectorGaussian (0 : Fin 2 → ℝ) 1
  have hmap : Measurable (fun z : Γ × (Fin 2 → ℝ) => (z.1,z.2 + b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have hy (i : Fin 2) : Integrable (fun x => (x i)^2) (P.map Y) := by
    apply (integrable_map_measure (show Measurable (fun x : Fin 2 → ℝ => (x i)^2)
      by fun_prop).aestronglyMeasurable hm.aemeasurable).mpr
    exact (hY.map_fun (ContinuousLinearMap.proj i)).memLp_two.integrable_sq
  have ht (i : Fin 2) : Integrable (fun z => (z.2 i)^2) T := by
    apply (integrable_map_measure (show Measurable (fun x : Fin 2 → ℝ => (x i)^2)
      by fun_prop).aestronglyMeasurable measurable_snd.aemeasurable).mp
    change Integrable (fun x => (x i)^2) T.snd
    rw [show T.snd = _ from hout]
    exact hy i
  have hk := conditionalTranslate_finite_kl_ne_top μ ν b hb hν.moment hν.finiteKL ht
  have hc := jointMutualInformation_add_klDiv_output T Q
  change jointMutualInformation T + klDiv T.snd Q = conditionalReferenceKL T Q at hc
  have hh := gaussian_plane_entropy_det hY hm hd
  refine ⟨⟨hy, ?_, hh⟩, ?_⟩
  · intro he
    rw [show T.snd = _ from hout, show klDiv (P.map Y) Q = ⊤ from he, add_top] at hc
    exact hk hc.symm
  have hfin : jointMutualInformation T ≠ ⊤ := by
    intro he
    rw [he, top_add] at hc
    exact hk hc.symm
  have he := independent_shift_information_canonical μ ν b hb hν.moment ht hν.finiteKL hk
  change (jointMutualInformation T).toReal =
    canonicalDensityEntropy volume T.snd - canonicalDensityEntropy volume ν at he
  rw [show T.snd = _ from hout, hh, hν.entropy] at he
  change jointMutualInformation T = _
  rw [← ENNReal.ofReal_toReal hfin, he]
  congr 1
  ring

open Lean in
run_cmd do
  for decl in [``gaussian_scalar_surprisal, ``gaussian_shear_entropy, ``gaussian_plane_entropy_det,
      ``plane_noise_entropy_data, ``plane_shift_information_det] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
