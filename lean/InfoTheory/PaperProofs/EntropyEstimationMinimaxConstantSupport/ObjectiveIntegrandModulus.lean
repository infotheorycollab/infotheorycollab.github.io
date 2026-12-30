import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseCubeModulus

/-! Computable Lipschitz modulus for the lower-objective integrand. -/
open Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rationalPolynomial_inverseCube_lipschitz {l u : ℚ} (hl : 1 ≤ l)
    (p : ℚ[X]) {x y : ℝ} (hx : x ∈ Icc (l : ℝ) u) (hy : y ∈ Icc (l : ℝ) u) :
    |(p.map (Rat.castHom ℝ)).eval x * (1/x^3) -
      (p.map (Rat.castHom ℝ)).eval y * (1/y^3)| ≤
      ((derivativeCoefficientMajorant p u : ℝ) +
       (polynomialCoefficientMajorant p u : ℝ)*3*(u : ℝ)^2)*|x-y| := by
  let P := p.map (Rat.castHom ℝ)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 ≤ l := by linarith
  have hy' : |y| ≤ (u : ℝ) := by rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.2
  have hp : |P.eval y| ≤ (polynomialCoefficientMajorant p u : ℝ) :=
    norm_rationalPolynomial_eval_le_majorant p hy'
  have hd := rationalPolynomial_computable_lipschitz hl0 p hx hy
  have hc := inverseCube_lipschitz hl hx hy
  have hx1 : 1 ≤ x := hl'.trans hx.1
  have hinv : |1/x^3| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by simpa using (one_le_pow₀ hx1 : 1 ≤ x^3)) (by positivity)
  have ht := abs_add_le ((P.eval x-P.eval y)*(1/x^3))
    (P.eval y*(1/x^3-1/y^3))
  rw [abs_mul, abs_mul] at ht
  have hD : 0 ≤ (derivativeCoefficientMajorant p u : ℝ)*|x-y| := (abs_nonneg _).trans hd
  have ha := mul_le_mul hd hinv (abs_nonneg _) hD
  have hb := mul_le_mul hp hc (abs_nonneg _) ((abs_nonneg _).trans hp)
  have he : (P.eval x-P.eval y)*(1/x^3)+P.eval y*(1/x^3-1/y^3) =
      P.eval x*(1/x^3)-P.eval y*(1/y^3) := by ring
  rw [he] at ht
  dsimp [P] at ht
  nlinarith [ha, hb]

run_cmd do
  for declaration in #[``rationalPolynomial_inverseCube_lipschitz] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
