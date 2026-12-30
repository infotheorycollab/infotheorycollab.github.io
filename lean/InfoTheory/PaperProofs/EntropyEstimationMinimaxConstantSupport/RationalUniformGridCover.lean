import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! An explicit finite rational grid covers its bounded positive interval. -/
open Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_uniform_grid_cover {Y : ℚ} (hY : 0 < Y) {N : ℕ} (hN : 0 < N)
    {y : ℝ} (hy : y ∈ Icc 0 (Y : ℝ)) :
    ∃ i : ℕ, i ≤ N ∧
      (0 : ℝ) ≤ (((i : ℚ)*Y/N : ℚ) : ℝ) ∧
      (((i : ℚ)*Y/N : ℚ) : ℝ) ≤ y ∧
      y < (((i : ℚ)*Y/N : ℚ) : ℝ) + (Y : ℝ)/N := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let x : ℝ := y*N/Y
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hy.1 hNr.le) hYr.le
  have hxN : x ≤ N := by
    dsimp [x]
    apply (div_le_iff₀ hYr).2
    nlinarith [hy.2]
  let i := ⌊x⌋₊
  have hiN : i ≤ N := Nat.floor_le_of_le hxN
  have hlo : (i : ℝ) ≤ x := Nat.floor_le hx
  have hhi : x < (i : ℝ)+1 := Nat.lt_floor_add_one x
  have hlo' : (i : ℝ)*(Y : ℝ) ≤ y*N := (le_div_iff₀ hYr).1 hlo
  have hhi' : y*N < ((i : ℝ)+1)*(Y : ℝ) := (div_lt_iff₀ hYr).1 hhi
  refine ⟨i, hiN, ?_, ?_, ?_⟩
  · push_cast
    positivity
  · push_cast
    apply (div_le_iff₀ hNr).2
    nlinarith
  · push_cast
    have hgoal : y*N < ((i : ℝ)*Y+Y) := by nlinarith
    have := (div_lt_div_iff_of_pos_right hNr).2 hgoal
    simpa [add_div, mul_div_cancel₀, hNr.ne'] using this

run_cmd do
  for declaration in #[``rational_uniform_grid_cover] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
