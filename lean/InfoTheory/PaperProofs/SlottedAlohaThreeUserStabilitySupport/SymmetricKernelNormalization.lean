import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricObliqueBoundary
import Lean.Util.CollectAxioms

/-! The normalized complex stationary equation on the conjugate
contour reduces to a real boundary equation. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem symmetric_normalized_kernel_oblique {p r : ℝ} (hr : 0 < r)
    {u H : ℂ} (hu : u.im < 0)
    (h :
      (((r*p : ℝ) : ℂ)*u-((r*(1-p) : ℝ) : ℂ)*starRingEnd ℂ u)*H +
      (((r*p : ℝ) : ℂ)*starRingEnd ℂ u-((r*(1-p) : ℝ) : ℂ)*u)*starRingEnd ℂ H -
      ((r*(1-p) : ℝ) : ℂ)*(u+starRingEnd ℂ u)=0) :
    let κ := u.re / (-u.im)
    H.im+(2*p-1)*κ*H.re=(1-p)*κ := by
  apply symmetric_oblique_boundary_equation p u H hu
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, zero_mul, mul_zero, zero_add, add_zero, sub_zero] at hre ⊢
  apply mul_left_cancel₀ (show (2*r : ℝ) ≠ 0 by positivity)
  linear_combination hre

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_normalized_kernel_oblique
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
