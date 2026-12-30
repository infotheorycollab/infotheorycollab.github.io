import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom
import Mathlib.Topology.Algebra.Order.Polynomial

/-! The actual cleared asymmetric kernel discriminant as a real polynomial. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Polynomial

variable {P : Params3}

private def discQuartic (a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ : ℝ) : ℝ[X] :=
  C (b₂ ^ 2 - 4 * a₂ * c₂) * X ^ 4 +
  C (2 * b₂ * b₁ - 4 * (a₂ * c₁ + a₁ * c₂)) * X ^ 3 +
  C (b₁ ^ 2 + 2 * b₂ * b₀ - 4 * (a₂ * c₀ + a₁ * c₁ + a₀ * c₂)) * X ^ 2 +
  C (2 * b₁ * b₀ - 4 * (a₁ * c₀ + a₀ * c₁)) * X +
  C (b₀ ^ 2 - 4 * a₀ * c₀)

/-- The same discriminant as `polyDx`, with the factors in the
denominators cancelled before evaluation at zero. -/
def kernelDiscriminantPolynomial (P : Params3) (law : ArrivalLaw) : ℝ[X] :=
  let t := 1 - P.s2 - P.s3
  match law with
  | .bernoulli =>
      let s := (1 - P.lam2) * t + P.lam2 * P.s2
      let u := (1 - P.lam2) * P.s3
      let g := 1 - P.lam3
      let c := (1 - P.lam2) * P.s2
      discQuartic
        (P.lam2 * t * P.lam3) (P.lam2 * (t * g + P.s3 * P.lam3)) (P.lam2 * P.s3 * g)
        (s * P.lam3) (s * g + u * P.lam3 - 1) (u * g)
        (c * P.lam3) (c * g) 0
  | .geometric =>
      discQuartic
        (-P.lam2 * P.lam3) (P.lam2 * (1 + P.lam3)) 0
        ((1 + P.lam2) * P.lam3) (t - (1 + P.lam2) * (1 + P.lam3)) P.s3
        0 P.s2 0

theorem kernelDiscriminantPolynomial_eval_of_lam3_lt_one (hlam3 : P.lam3 < 1)
    (law : ArrivalLaw)
    {y : ℝ} (hy : 0 < y) :
    (P.kernelDiscriminantPolynomial law).eval y = P.polyDx law y := by
  cases law
  · have hphi : 1 - P.lam3 + P.lam3 * y ≠ 0 := by
      have := mul_pos P.hlam3_pos hy
      linarith
    simp only [kernelDiscriminantPolynomial, discQuartic, eval_add, eval_mul, eval_pow,
      eval_X, eval_C, polyDx, discX, coeffA, coeffB, coeffC, arrivalPGFReal]
    field_simp [hphi, hy.ne']
    ring
  · simp only [kernelDiscriminantPolynomial, discQuartic, eval_add, eval_mul, eval_pow,
      eval_X, eval_C, polyDx, discX, coeffA, coeffB, coeffC]
    field_simp [hy.ne']
    ring

theorem kernelDiscriminantPolynomial_eval (hB1 : P.Branch1) (law : ArrivalLaw)
    {y : ℝ} (hy : 0 < y) :
    (P.kernelDiscriminantPolynomial law).eval y = P.polyDx law y :=
  kernelDiscriminantPolynomial_eval_of_lam3_lt_one (P.lam3_lt_one hB1) law hy

theorem kernelDiscriminantPolynomial_eval_zero_pos (hlam2 : P.lam2 < 1) (hlam3 : P.lam3 < 1)
    (law : ArrivalLaw) : 0 < (P.kernelDiscriminantPolynomial law).eval 0 := by
  cases law
  · have h := sq_pos_of_pos (mul_pos (mul_pos (sub_pos.mpr hlam2) P.s3_pos) (sub_pos.mpr hlam3))
    simpa only [kernelDiscriminantPolynomial, discQuartic, eval_add, eval_mul, eval_pow,
      eval_C, eval_X, zero_pow (show (4 : ℕ) ≠ 0 by decide), zero_pow (show (3 : ℕ) ≠ 0 by decide),
      zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, zero_mul, add_zero, zero_add, sub_zero] using h
  · simpa only [kernelDiscriminantPolynomial, discQuartic, eval_add, eval_mul, eval_pow,
      eval_C, eval_X, zero_pow (show (4 : ℕ) ≠ 0 by decide), zero_pow (show (3 : ℕ) ≠ 0 by decide),
      zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, zero_mul, add_zero, zero_add, sub_zero] using
      sq_pos_of_pos P.s3_pos

private lemma discQuartic_degree_le (a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ : ℝ) :
    (discQuartic a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀).natDegree ≤ 4 := by
  have h1 (c : ℝ) : (C c * X).natDegree ≤ 4 := by
    simpa only [pow_one] using (natDegree_C_mul_X_pow_le c 1).trans
      (show (1 : ℕ) ≤ 4 by decide)
  unfold discQuartic
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ 4)
          ((natDegree_C_mul_X_pow_le _ 3).trans (by decide)))
        ((natDegree_C_mul_X_pow_le _ 2).trans (by decide)))
      (h1 _))
    (by rw [natDegree_C]; decide)

theorem kernelDiscriminantPolynomial_degree_le (law : ArrivalLaw) :
    (P.kernelDiscriminantPolynomial law).natDegree ≤ 4 := by
  cases law <;> apply discQuartic_degree_le

theorem kernelDiscriminantPolynomial_coeff_four (law : ArrivalLaw) :
    0 ≤ (P.kernelDiscriminantPolynomial law).coeff 4 := by
  cases law
  · norm_num only [kernelDiscriminantPolynomial, discQuartic, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C, ite_eq_left, ite_eq_right, add_zero, zero_add]
    nlinarith [sq_nonneg
      (((1 - P.lam2) * (1 - P.s2 - P.s3) - P.lam2 * P.s2) * P.lam3)]
  · norm_num only [kernelDiscriminantPolynomial, discQuartic, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C, ite_eq_left, ite_eq_right, add_zero, zero_add, mul_zero, sub_zero]
    exact sq_nonneg _

end

open Lean Elab Command in
run_cmd do
  for n in [``kernelDiscriminantPolynomial_eval_of_lam3_lt_one, ``kernelDiscriminantPolynomial_eval,
      ``kernelDiscriminantPolynomial_eval_zero_pos, ``kernelDiscriminantPolynomial_degree_le,
      ``kernelDiscriminantPolynomial_coeff_four] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
