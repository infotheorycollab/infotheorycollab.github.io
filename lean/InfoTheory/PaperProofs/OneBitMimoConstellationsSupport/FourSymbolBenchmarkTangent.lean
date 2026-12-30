import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkGap
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSecondDerivative

/-! The derivative used by the benchmark interval arithmetic is the directional
derivative of the entropy and sign-correlation part of the orthant payoff. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf normalCdf_pos)

theorem slope_eq (x : ℝ) : slope x = 2*logOdds (gaussianSignMean x) := by
  have h (t : ℝ) : 0 < gaussianPlus t := by
    rw [gaussianPlus_eq_normalCdf]
    exact normalCdf_pos t
  unfold slope logOdds
  rw [← bias_eq, bias, show 1+(1-2*gaussianPlus (-x)) = 2*(1-gaussianPlus (-x)) by ring,
    show 1-(1-2*gaussianPlus (-x)) = 2*gaussianPlus (-x) by ring,
    log_mul (by norm_num) (by rw [gaussianPlus_neg]; linarith [h x]),
    log_mul (by norm_num) (h (-x)).ne']
  ring

theorem entropy_derivative (x : ℝ) :
    HasDerivAt entropy (-(normalPdf x*slope x)) x := by
  have he : entropy = fun t => log 2 - gaussianDivergence t := by
    funext t
    rw [entropy_eq, gaussianDivergence]
    ring
  rw [he, slope_eq]
  convert (gaussianDivergence_hasDerivAt_sign x).const_sub (log 2) using 1
  unfold gaussianSignDensity
  ring

private theorem affine_derivative (x u : ℝ) :
    HasDerivAt (fun r : ℝ => x + (u-x)*r) (u-x) 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (u-x)).const_add x

theorem directional_derivative (b s x y u v : ℝ) :
    deriv ((fun z : ℝ × ℝ => loss z.1 z.2 + b*corr s z.1 z.2) ∘
      AffineMap.lineMap (x,y) (u,v)) (0 : ℝ) =
      gx b 0 s x y*(u-x) + gy b 0 s x y*(v-y) := by
  have hl : (AffineMap.lineMap (x,y) (u,v) : ℝ → ℝ × ℝ) =
      fun r => (x+(u-x)*r,y+(v-y)*r) := by
    funext r
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;> simp <;> ring
  let X := fun r : ℝ => x+(u-x)*r
  let Y := fun r : ℝ => y+(v-y)*r
  have hx : HasDerivAt X (u-x) 0 := affine_derivative x u
  have hy : HasDerivAt Y (v-y) 0 := affine_derivative y v
  have dh := ((entropy_derivative (X 0)).comp 0 hx).add ((entropy_derivative (Y 0)).comp 0 hy)
  have dq := ((((gaussianSignMean_hasDerivAt (X 0)).comp 0 hx).const_mul s).mul
    ((gaussianSignMean_hasDerivAt (Y 0)).comp 0 hy)).const_mul b
  rw [hl]
  simp only [Function.comp_def, loss, corr, bias_eq]
  convert (dh.add dq).deriv using 1 <;> try rfl
  simp only [gx, gy, X, Y, Pi.add_apply, Pi.mul_apply, Function.comp_apply, bias_eq,
    mul_zero, add_zero]
  ring

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``slope_eq, ``entropy_derivative, ``directional_derivative] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
