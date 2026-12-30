import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
open Polynomial Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def derivativeCoefficientMajorant (p : ℚ[X]) (B : ℚ) : ℚ :=
  p.sum fun n a => |a| * n * B ^ (n-1)

theorem derivative_eval_le_majorant (p : ℚ[X]) {B : ℚ} {x : ℝ}
    (hx : |x| ≤ (B : ℝ)) :
    |(p.map (Rat.castHom ℝ)).derivative.eval x| ≤ (derivativeCoefficientMajorant p B : ℝ) := by
  have he : (p.map (Rat.castHom ℝ)).derivative.eval x =
      ∑ i ∈ p.support, ((p.coeff i : ℝ) * i) * x^(i-1) := by
    rw [Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map, Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.sum]
  rw [he]
  unfold derivativeCoefficientMajorant Polynomial.sum
  push_cast
  calc
    _ ≤ ∑ i ∈ p.support, |((p.coeff i : ℝ) * i) * x^(i-1)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)


theorem rationalPolynomial_computable_lipschitz {l u : ℚ} (hl : 0 ≤ l)
    (p : ℚ[X]) {x y : ℝ} (hx : x ∈ Icc (l : ℝ) u) (hy : y ∈ Icc (l : ℝ) u) :
    |(p.map (Rat.castHom ℝ)).eval x - (p.map (Rat.castHom ℝ)).eval y| ≤
      (derivativeCoefficientMajorant p u : ℝ)*|x-y| := by
  let P := p.map (Rat.castHom ℝ)
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hb (z : ℝ) (hz : z ∈ Icc (l : ℝ) u) :
      ‖deriv (fun t : ℝ => P.eval t) z‖ ≤ (derivativeCoefficientMajorant p u : ℝ) := by
    rw [Polynomial.deriv, Real.norm_eq_abs]
    apply derivative_eval_le_majorant p
    rw [abs_of_nonneg (hl'.trans hz.1)]
    exact hz.2
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (Polynomial.hasDerivAt P z).differentiableAt) hb (convex_Icc (l : ℝ) u) hy hx
  simpa only [P, Real.norm_eq_abs] using h

run_cmd do
  for declaration in #[``derivativeCoefficientMajorant, ``derivative_eval_le_majorant, ``rationalPolynomial_computable_lipschitz] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
