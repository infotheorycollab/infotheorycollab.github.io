import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEntropyCeiling
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftCanonical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianProjectionShift

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Canonical differential entropy of a centered planar Gaussian whose two
real coordinates have variance v. -/
theorem gaussian_plane_entropy (v : ℝ≥0) (hv : v ≠ 0) :
    canonicalDensityEntropy volume (vectorGaussian (0 : Fin 2 → ℝ) v) =
      Real.log (2 * Real.pi * (v : ℝ)) + 1 := by
  let μ := vectorGaussian (0 : Fin 2 → ℝ) v
  let g := vectorGaussianPDF (0 : Fin 2 → ℝ) v
  have hg : Measurable g := by unfold g vectorGaussianPDF; fun_prop
  have hg0 (x) : 0 ≤ g x := by
    unfold g vectorGaussianPDF
    exact Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  have hmeas : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg
  have hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)) := vectorGaussian_eq_withDensity _ hv
  have he : canonicalDensityEntropy volume μ = ∫ x, -Real.log (g x) ∂μ := by
    unfold canonicalDensityEntropy
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (Fin 2 → ℝ)) hmeas] with x hx
    rw [hx, ENNReal.toReal_ofReal (hg0 x), smul_eq_mul, mul_neg]
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  have hlog (x) : -Real.log (g x) =
      ∑ i, ((1/2 : ℝ) * Real.log (2*Real.pi*(v : ℝ)) + (x i)^2 / (2*(v : ℝ))) :=
    scaled_vector_gaussian_log_density v hv' x
  rw [he]
  simp_rw [hlog]
  have hm := varianceGaussian_coordinate_sq_integrable (n := 2) v
  let c := (1/2 : ℝ) * Real.log (2*Real.pi*(v : ℝ))
  have hi (i : Fin 2) : Integrable (fun x => c + (x i)^2 / (2*(v : ℝ))) μ :=
    (integrable_const c).add ((hm i).div_const _)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hterm (i : Fin 2) :
      (∫ x, c + (x i)^2 / (2*(v : ℝ)) ∂μ) = c + 1/2 := by
    unfold μ
    rw [integral_add (integrable_const c) ((hm i).div_const _), integral_div,
      integral_const, vectorGaussian_coordinate_sq_integral]
    simp only [probReal_univ, one_smul]
    field_simp <;> ring
  change (∑ i : Fin 2, ∫ x, c + (x i)^2 / (2*(v : ℝ)) ∂μ) = _
  simp_rw [hterm]
  rw [Fin.sum_univ_two]
  unfold c
  ring

/-- A two-dimensional Gaussian shift with isotropic Gaussian output has
joint KL information equal to the logarithm of the variance ratio. -/
theorem gaussian_plane_shift_information {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (b : Γ → Fin 2 → ℝ) (hb : Measurable b)
    (hout : (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin 2 → ℝ) v)) b).snd =
      vectorGaussian (0 : Fin 2 → ℝ) w) :
    jointMutualInformation (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin 2 → ℝ) v)) b) =
      ENNReal.ofReal (Real.log (w : ℝ) - Real.log (v : ℝ)) := by
  let T := conditionalTranslate (μ.prod (vectorGaussian (0 : Fin 2 → ℝ) v)) b
  have hmap : Measurable (fun z : Γ × (Fin 2 → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have ht (i : Fin 2) : Integrable (fun z => (z.2 i)^2) T := by
    have hh : Integrable (fun x => (x i)^2) T.snd := by
      rw [show T.snd = _ from hout]
      exact varianceGaussian_coordinate_sq_integrable w i
    exact (integrable_map_measure (show Measurable (fun x : Fin 2 → ℝ => (x i)^2)
      by fun_prop).aestronglyMeasurable measurable_snd.aemeasurable).mp hh
  have hkt := conditionalTranslate_gaussian_kl_ne_top μ v hv b hb ht
  have hfin : jointMutualInformation T ≠ ⊤ := by
    have hchain := jointMutualInformation_add_klDiv_output T (vectorGaussian (0 : Fin 2 → ℝ) 1)
    intro he
    rw [he, top_add] at hchain
    exact hkt hchain.symm
  have hh := independent_shift_information_canonical μ (vectorGaussian (0 : Fin 2 → ℝ) v) b hb
    (varianceGaussian_coordinate_sq_integrable v) ht (vectorGaussian_standard_kl_ne_top v hv) hkt
  change (jointMutualInformation T).toReal = canonicalDensityEntropy volume T.snd -
    canonicalDensityEntropy volume (vectorGaussian (0 : Fin 2 → ℝ) v) at hh
  rw [show T.snd = _ from hout, gaussian_plane_entropy w hw, gaussian_plane_entropy v hv,
    Real.log_mul (by positivity) (NNReal.coe_ne_zero.mpr hw),
    Real.log_mul (by positivity) (NNReal.coe_ne_zero.mpr hv)] at hh
  change jointMutualInformation T = _
  rw [← ENNReal.ofReal_toReal hfin, hh]
  congr 1
  ring

open Lean in
run_cmd do
  for decl in [``gaussian_plane_entropy, ``gaussian_plane_shift_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
