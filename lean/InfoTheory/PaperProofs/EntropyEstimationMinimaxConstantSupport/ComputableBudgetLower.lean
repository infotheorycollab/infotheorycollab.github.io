import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Analysis.SpecificLimits.Normed

/-! Draft: fast rational budget names admit convergent rational lower bounds. -/
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalBudgetLower (name : ℕ → ℕ) (m : ℕ) : ℚ :=
  decodeBudgetRational (name m) - (1/2 : ℚ)^m

theorem rationalBudgetLower_le {A : ℝ} (name : ℕ → ℕ)
    (hname : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m) :
    ∀ m, (rationalBudgetLower name m : ℝ) ≤ A := by
  intro m
  have h := (abs_le.mp (hname m)).2
  simp only [rationalBudgetLower, Rat.cast_sub, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  linarith

theorem rationalBudgetLower_tendsto {A : ℝ} (name : ℕ → ℕ)
    (hname : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m) :
    Tendsto (fun m => (rationalBudgetLower name m : ℝ)) atTop (𝓝 A) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : ∀ m, dist (rationalBudgetLower name m : ℝ) A ≤ 2*(1/2 : ℝ)^m := by
    intro m
    have h := hname m
    have hp : 0 ≤ (1/2 : ℝ)^m := by positivity
    simp only [Real.dist_eq, rationalBudgetLower, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1/2 : ℝ)) (by norm_num)
  exact squeeze_zero (fun m => dist_nonneg) hd (by simpa using hp.const_mul (2 : ℝ))

run_cmd do
  for declaration in #[``rationalBudgetLower, ``rationalBudgetLower_le,
      ``rationalBudgetLower_tendsto] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
