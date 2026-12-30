import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Explicit rational enclosures of π from the Leibniz series. -/
open Filter Real Finset
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Even and odd Leibniz partial sums, scaled to bound π. -/
def piLowerRational (n : ℕ) : ℚ :=
  4 * ∑ i ∈ Finset.range (2*n), (-1 : ℚ)^i / (2*i+1)

def piUpperRational (n : ℕ) : ℚ :=
  4 * ∑ i ∈ Finset.range (2*n+1), (-1 : ℚ)^i / (2*i+1)

/-- Every pair is a rigorous rational interval for π, with exact rational
width tending to zero. The slow Leibniz rate is sufficient for effectiveness. -/
theorem pi_rational_leibniz_certificate (n : ℕ) :
    (piLowerRational n : ℝ) ≤ π ∧ π ≤ (piUpperRational n : ℝ) ∧
      piUpperRational n - piLowerRational n = 4/(4*n+1 : ℚ) := by
  have ha : Antitone (fun i : ℕ => (1 : ℝ)/(2*i+1)) := by
    apply antitone_nat_of_succ_le
    intro i
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have hfl : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k,
      (-1 : ℝ)^i * ((1 : ℝ)/(2*i+1))) atTop (𝓝 (π/4)) := by
    simpa only [mul_one_div] using Real.tendsto_sum_pi_div_four
  have hl := ha.alternating_series_le_tendsto hfl n
  have hu := ha.tendsto_le_alternating_series hfl n
  constructor
  · unfold piLowerRational
    push_cast
    simp only [mul_one_div] at hl
    linarith
  constructor
  · unfold piUpperRational
    push_cast
    simp only [mul_one_div] at hu
    linarith
  · unfold piUpperRational piLowerRational
    rw [Finset.sum_range_succ]
    have hpow : (-1 : ℚ)^(2*n) = 1 := by simp
    rw [hpow]
    push_cast
    ring

run_cmd do
  for declaration in #[``piLowerRational, ``piUpperRational, ``pi_rational_leibniz_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
