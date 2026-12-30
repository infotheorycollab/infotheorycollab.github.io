import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! Algebra of the symmetric boundary equation and the weight on its
upper contour. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The conjugate-kernel equation gives the claimed real oblique
condition on the normalized boundary series. -/
theorem symmetric_oblique_boundary_equation (p : ℝ) (u H : ℂ) (hu : u.im < 0)
    (h : (((p : ℂ)*u-((1-p : ℝ) : ℂ)*starRingEnd ℂ u)*H).re = (1-p)*u.re) :
    let κ := u.re / (-u.im)
    H.im+(2*p-1)*κ*H.re=(1-p)*κ := by
  have hden : 0 < -u.im := neg_pos.mpr hu
  dsimp
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    zero_mul, mul_zero, add_zero, sub_zero] at h
  field_simp [ne_of_lt hu]
  nlinarith only [h]

/-- The boundary phase of the weight makes the oblique inequality
identical to nonnegativity of the imaginary part of the weighted residual. -/
theorem symmetric_oblique_weighted_residual (p κ : ℝ) (W Ψ H : ℂ)
    (hw : 0 < W.re) (hphase : W.im = (2*p-1)*κ*W.re)
    (hH : H.im+(2*p-1)*κ*H.re=(1-p)*κ)
    (hΨ : (1-p)*κ ≤ Ψ.im+(2*p-1)*κ*Ψ.re) :
    0 ≤ (W*(Ψ-H)).im := by
  have hres : 0 ≤ Ψ.im-H.im+(2*p-1)*κ*(Ψ.re-H.re) := by
    nlinarith only [hH,hΨ]
  have hh := mul_nonneg hw.le hres
  rw [Complex.mul_im, Complex.sub_im, Complex.sub_re, hphase]
  nlinarith only [hh]

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_oblique_boundary_equation, ``symmetric_oblique_weighted_residual] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
