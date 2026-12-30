import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-! A rational coefficient bound for polynomial variation on an interval. -/
open Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rationalPolynomial_lipschitz {l u : ℚ} (hl : 0 ≤ l) (_hlu : l ≤ u)
    (p : ℚ[X]) {x y : ℝ} (hx : x ∈ Icc (l : ℝ) u) (hy : y ∈ Icc (l : ℝ) u) :
    |(p.map (Rat.castHom ℝ)).eval x - (p.map (Rat.castHom ℝ)).eval y| ≤
      (polynomialCoefficientMajorant p.derivative u : ℝ)*|x-y| := by
  let P := p.map (Rat.castHom ℝ)
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hb (z : ℝ) (hz : z ∈ Icc (l : ℝ) u) :
      ‖deriv (fun t : ℝ => P.eval t) z‖ ≤
        (polynomialCoefficientMajorant p.derivative u : ℝ) := by
    rw [Polynomial.deriv]
    have hz' : |z| ≤ (u : ℝ) := by rw [abs_of_nonneg (hl'.trans hz.1)]; exact hz.2
    have h := norm_rationalPolynomial_eval_le_majorant p.derivative hz'
    simpa only [P, Polynomial.derivative_map, Real.norm_eq_abs] using h
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (Polynomial.hasDerivAt P z).differentiableAt) hb (convex_Icc (l : ℝ) u) hy hx
  simpa only [P, Real.norm_eq_abs] using h

run_cmd do
  for declaration in #[``rationalPolynomial_lipschitz] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
