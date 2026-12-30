import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-- The triangular Toeplitz row-mass bound implies the strict bound for its
squared row mass times the non-repeat probability. -/
theorem squared_row_mass_lt {p w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hw0 : 0 ≤ w) (hw : w ≤ 1 / (2 * p) + p / 2) :
    w ^ 2 * (1 - p) < 1 / (4 * p ^ 2) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hs : 0 < (1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 4 := by positivity
  have hpoly : 1 - (1 + p ^ 2) ^ 2 * (1 - p) =
      p * ((1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 4) := by ring
  have hlt : (1 + p ^ 2) ^ 2 * (1 - p) < 1 :=
    sub_pos.mp (by rw [hpoly]; exact mul_pos hp hs)
  have hscale : 0 < 4 * p ^ 2 := by positivity
  calc
    w ^ 2 * (1 - p) ≤ (1 / (2 * p) + p / 2) ^ 2 * (1 - p) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw 2) hq.le
    _ = ((1 + p ^ 2) ^ 2 * (1 - p)) / (4 * p ^ 2) := by
      field_simp [hp.ne']
      <;> ring
    _ < _ := div_lt_div_of_pos_right hlt hscale

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``squared_row_mass_lt).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "squared_row_mass_lt depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
