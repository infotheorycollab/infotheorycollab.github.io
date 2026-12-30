import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalDerivativeMajorant

/-! A rational Lipschitz bound for the inverse-cube objective integrand. -/
open Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem inverseCube_lipschitz {l u : ℚ} (hl : 1 ≤ l) {x y : ℝ}
    (hx : x ∈ Icc (l : ℝ) u) (hy : y ∈ Icc (l : ℝ) u) :
    |1/x^3-1/y^3| ≤ 3*(u : ℝ)^2*|x-y| := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hx1 : 1 ≤ x := hl'.trans hx.1
  have hy1 : 1 ≤ y := hl'.trans hy.1
  have hu1 : 1 ≤ (u : ℝ) := hx1.trans hx.2
  have hx3 : 1 ≤ x^3 := by exact one_le_pow₀ hx1
  have hy3 : 1 ≤ y^3 := by exact one_le_pow₀ hy1
  have hden : 1 ≤ x^3*y^3 := by nlinarith
  have hden0 : 0 < x^3*y^3 := by linarith
  have hmax : max |x| |y| ≤ (u : ℝ) := by
    simp only [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ y)]
    exact max_le hx.2 hy.2
  have hp := abs_pow_sub_pow_le x y 3
  norm_num at hp
  have hp' : |y^3-x^3| ≤ 3*(u : ℝ)^2*|x-y| := by
    rw [abs_sub_comm]
    have hm : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
    have hq : (max |x| |y|)^2 ≤ (u : ℝ)^2 := pow_le_pow_left₀ hm hmax _
    nlinarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (x-y))]
  have he : 1/x^3-1/y^3 = (y^3-x^3)/(x^3*y^3) := by field_simp
  rw [he, abs_div, abs_of_pos hden0]
  exact (div_le_self (abs_nonneg _) hden).trans hp'

run_cmd do
  for declaration in #[``inverseCube_lipschitz] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
