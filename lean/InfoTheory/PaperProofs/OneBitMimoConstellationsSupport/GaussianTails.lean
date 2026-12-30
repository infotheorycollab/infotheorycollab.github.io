import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.NormalMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

/-! The product of the two shifted Gaussian tails used in the scalar curvature proof. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf normalCdf
  normalPdf_formula integrable_normalPdf normalPdf_pos)
open MeasureTheory Set

noncomputable section

private abbrev lowerHalfVolume : Measure ℝ := volume.restrict (Iic 0)

private def tiltedNormal (t x : ℝ) : ℝ := Real.exp (t * x) * normalPdf x

private theorem tiltedNormal_eq (t x : ℝ) :
    tiltedNormal t x = Real.exp (t ^ 2 / 2) * normalPdf (x - t) := by
  unfold tiltedNormal
  rw [normalPdf_formula, normalPdf_formula]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t * x - x ^ 2 / 2) := by
      rw [show t * x - x ^ 2 / 2 = t * x + (-(1 / 2 : ℝ) * x ^ 2) by ring, Real.exp_add]
      ring
    _ = _ := by
      rw [show t * x - x ^ 2 / 2 = t ^ 2 / 2 + (-(1 / 2 : ℝ) * (x - t) ^ 2) by ring,
        Real.exp_add]
      ring

private theorem integrable_tiltedNormal (t : ℝ) : Integrable (tiltedNormal t) := by
  have htranslate := (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_of_integrable
    integrable_normalPdf
  exact (htranslate.const_mul (Real.exp (t ^ 2 / 2))).congr
    (ae_of_all _ fun x => by simpa only [Function.comp_apply, sub_eq_add_neg] using (tiltedNormal_eq t x).symm)

private theorem integral_tiltedNormal (t : ℝ) :
    ∫ x, tiltedNormal t x ∂lowerHalfVolume = Real.exp (t ^ 2 / 2) * normalCdf (-t) := by
  have htrans : MeasurableEmbedding (fun x : ℝ => x + -t) :=
    (MeasurableEquiv.addRight (-t)).measurableEmbedding
  have hpre : (fun x : ℝ => x + -t) ⁻¹' Iic (-t) = Iic 0 := by
    ext x
    simp
  unfold lowerHalfVolume normalCdf
  simp_rw [tiltedNormal_eq, sub_eq_add_neg]
  rw [integral_const_mul, ← hpre,
    (measurePreserving_add_right (volume : Measure ℝ) (-t)).setIntegral_preimage_emb htrans]

private def symTilt (t : ℝ) (z : ℝ × ℝ) : ℝ :=
    normalPdf z.1 * normalPdf z.2 * Real.cosh (t * (z.1 - z.2))

private theorem symTilt_eq (t : ℝ) (z : ℝ × ℝ) :
    symTilt t z = (tiltedNormal t z.1 * tiltedNormal (-t) z.2 +
      tiltedNormal t z.2 * tiltedNormal (-t) z.1) / 2 := by
  unfold symTilt tiltedNormal
  rw [Real.cosh_eq, show t * (z.1 - z.2) = t * z.1 + -t * z.2 by ring,
    show -(t * z.1 + -t * z.2) = t * z.2 + -t * z.1 by ring,
    Real.exp_add, Real.exp_add]
  ring

private theorem integrable_symTilt (t : ℝ) :
    Integrable (symTilt t) (lowerHalfVolume.prod lowerHalfVolume) := by
  let f := fun z : ℝ × ℝ => tiltedNormal t z.1 * tiltedNormal (-t) z.2
  have hf : Integrable f (lowerHalfVolume.prod lowerHalfVolume) :=
    (integrable_tiltedNormal t).restrict.mul_prod (integrable_tiltedNormal (-t)).restrict
  exact ((hf.add hf.swap).div_const 2).congr (ae_of_all _ fun z => (symTilt_eq t z).symm)

private theorem integral_symTilt (t : ℝ) :
    ∫ z, symTilt t z ∂lowerHalfVolume.prod lowerHalfVolume =
      Real.exp (t ^ 2) * normalCdf (-t) * normalCdf t := by
  let f := fun z : ℝ × ℝ => tiltedNormal t z.1 * tiltedNormal (-t) z.2
  have hf : Integrable f (lowerHalfVolume.prod lowerHalfVolume) :=
    (integrable_tiltedNormal t).restrict.mul_prod (integrable_tiltedNormal (-t)).restrict
  have he : symTilt t = fun z => (f z + f z.swap) / 2 := funext (symTilt_eq t)
  have hsum := integral_add hf hf.swap
  simp only [Function.comp_apply] at hsum
  rw [he, integral_div, hsum, integral_prod_swap f]
  simp only [f, integral_prod_mul, integral_tiltedNormal, neg_neg, neg_sq]
  have hexp : Real.exp (t ^ 2) = Real.exp (t ^ 2 / 2) * Real.exp (t ^ 2 / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [hexp]
  ring

/-- The scaled product used in Lemma 2 is nondecreasing for nonnegative margins. -/
theorem monotoneOn_scaled_normalCdf_product : MonotoneOn
    (fun t => Real.exp (t ^ 2) * normalCdf (-t) * normalCdf t) (Ici 0) := by
  intro s hs t _ hst
  change Real.exp (s ^ 2) * normalCdf (-s) * normalCdf s ≤
    Real.exp (t ^ 2) * normalCdf (-t) * normalCdf t
  rw [← integral_symTilt s, ← integral_symTilt t]
  refine integral_mono (integrable_symTilt s) (integrable_symTilt t) fun z => ?_
  unfold symTilt
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (normalPdf_pos _).le (normalPdf_pos _).le)
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)]
  exact mul_le_mul_of_nonneg_right hst (abs_nonneg _)

end
end InfoTheory.PaperProofs.OneBitMimoConstellations

run_cmd do
  let result := ``InfoTheory.PaperProofs.OneBitMimoConstellations.monotoneOn_scaled_normalCdf_product
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
