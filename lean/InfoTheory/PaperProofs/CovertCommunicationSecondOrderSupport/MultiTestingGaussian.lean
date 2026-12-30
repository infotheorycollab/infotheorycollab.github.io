import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingSplit
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenShift
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Gaussian calibration of the deterministic split acceptance region. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open ProbabilityTheory Set
open scoped InnerProductSpace

theorem multiTesting_cdf_real (t : ℝ) :
    (gaussianReal 0 1).real (Iic t) = stdNormalCDF t := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num)]
  have hf : gaussianPdf1D 1 = gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  change _ = (∫ x, (Iic t).indicator (gaussianPdf1D 1) x)
  rw [integral_indicator measurableSet_Iic, hf, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem multiTesting_gaussian_map (g : E) (hg : ‖g‖ = 1) :
    (stdGaussian E).map (fun x => ⟪g,x⟫_ℝ) = gaussianReal 0 1 := by
  change (stdGaussian E).map (innerSL ℝ g) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [hg]

theorem multiTesting_gaussian_indep (g v : E) (hv : ⟪g,v⟫_ℝ = 0) :
    IndepFun (fun x => ⟪g,x⟫_ℝ) (fun x => ⟪v,x⟫_ℝ) (stdGaussian E) := by
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero
  · exact IsGaussian.hasGaussianLaw_id.map ((innerSL ℝ g).prod (innerSL ℝ v))
  · rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, innerSL_apply_apply]
    exact hv

def multiAccept (g v : E) (l h : ℝ) : Set E :=
  ((fun x => ⟪g,x⟫_ℝ) ⁻¹' Iic l) ∪
  ((fun x => ⟪g,x⟫_ℝ) ⁻¹' Ioc l h ∩ (fun x => ⟪v,x⟫_ℝ) ⁻¹' Ioc (-1) 1)

theorem multiAccept_measurable (g v : E) (l h : ℝ) :
    MeasurableSet (multiAccept g v l h) :=
  (measurableSet_Iic.preimage (by fun_prop)).union
    ((measurableSet_Ioc.preimage (by fun_prop)).inter (measurableSet_Ioc.preimage (by fun_prop)))

private theorem stdHalf (g : E) (hg : ‖g‖ = 1) (l : ℝ) :
    (stdGaussian E).real ((fun x => ⟪g,x⟫_ℝ) ⁻¹' Iic l) = stdNormalCDF l := by
  rw [← multiTesting_cdf_real, ← multiTesting_gaussian_map g hg, measureReal_def,
    measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]

private theorem stdSlab (g : E) (hg : ‖g‖ = 1) {l h : ℝ} (hl : l ≤ h) :
    (stdGaussian E).real ((fun x => ⟪g,x⟫_ℝ) ⁻¹' Ioc l h) =
      stdNormalCDF h - stdNormalCDF l := by
  rw [show Ioc l h = Iic h \ Iic l by ext; simp [and_comm],preimage_sdiff, measureReal_sdiff
    (preimage_mono (Iic_subset_Iic.mpr hl)) (measurableSet_Iic.preimage (by fun_prop)),
    stdHalf g hg, stdHalf g hg]

theorem multiAccept_gaussian (g v : E) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪g,v⟫_ℝ = 0) {l h : ℝ} (hl : l ≤ h) (y : E) :
    ((stdGaussian E).map (· + y)).real (multiAccept g v l h) =
      multiSplit l h ⟪g,y⟫_ℝ (multiStrip ⟪v,y⟫_ℝ) := by
  let a := ⟪g,y⟫_ℝ
  let b := ⟪v,y⟫_ℝ
  let F := fun x => ⟪g,x⟫_ℝ
  let G := fun x => ⟪v,x⟫_ℝ
  have he : (· + y) ⁻¹' multiAccept g v l h =
      (F ⁻¹' Iic (l-a)) ∪ ((F ⁻¹' Ioc (l-a) (h-a)) ∩ (G ⁻¹' Ioc (-1-b) (1-b))) := by
    ext x
    simp only [multiAccept,mem_preimage,mem_union,mem_inter_iff,mem_Iic,mem_Ioc,F,G,a,b,
      inner_add_right, le_sub_iff_add_le, sub_lt_iff_lt_add]
  have hd : Disjoint (F ⁻¹' Iic (l-a))
      ((F ⁻¹' Ioc (l-a) (h-a)) ∩ (G ⁻¹' Ioc (-1-b) (1-b))) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁) h₂.1.1
  have hi := (multiTesting_gaussian_indep g v ho).measure_inter_preimage_eq_mul
    (Ioc (l-a) (h-a)) (Ioc (-1-b) (1-b)) measurableSet_Ioc measurableSet_Ioc
  have hr := congrArg ENNReal.toReal hi
  rw [ENNReal.toReal_mul] at hr
  rw [measureReal_def,Measure.map_apply (by fun_prop) (multiAccept_measurable _ _ _ _), he,
    ← measureReal_def,measureReal_union hd
      ((measurableSet_Ioc.preimage (by unfold F; fun_prop)).inter
        (measurableSet_Ioc.preimage (by unfold G; fun_prop)))]
  unfold F G
  simp only [measureReal_def] at *
  rw [hr, ← measureReal_def, ← measureReal_def, ← measureReal_def, stdHalf g hg,
    stdSlab g hg (sub_le_sub hl le_rfl), stdSlab v hv (by linarith)]
  rfl

end
open Lean in
run_cmd do
  for decl in [``multiTesting_cdf_real,
      ``multiTesting_gaussian_map,
      ``multiTesting_gaussian_indep,
      ``multiAccept_measurable,
      ``multiAccept_gaussian] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

