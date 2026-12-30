import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalSlotWindow
import Mathlib.Analysis.Real.Sqrt

/-! The logarithmic cutoff balances the slack budget with the geometric
survival error in the countable atom bound. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A cutoff proportional to log accuracy has geometric survival at least
`√ε` and drops below `√ε` at the next slot. -/
theorem exists_atom_bound_cutoff {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hεsmall : ε < Real.exp (-4 * a)) : ∃ N : ℕ, 1 ≤ N ∧
      Real.log (1 / ε) / (4 * a) ≤ (N : ℝ) ∧ (N : ℝ) ≤ Real.log (1 / ε) / (2 * a) ∧
      Real.exp (-a * ((N + 1 : ℕ) : ℝ)) < Real.sqrt ε ∧ Real.sqrt ε ≤ Real.exp (-a * (N : ℝ)) := by
  let L := Real.log (1 / ε)
  let y := L / (2 * a)
  have hLog : L = -Real.log ε := by simp only [L, one_div, Real.log_inv]
  have hL : 4 * a < L := by
    have h := Real.log_lt_log hε hεsmall
    rw [Real.log_exp] at h
    linarith only [hLog, h]
  have hy : 2 < y := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith only [hL])
  let N := Nat.floor y
  have hLo : (N : ℝ) ≤ y := Nat.floor_le (by linarith only [hy])
  have hHi : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hNum : 0 < (N : ℝ) := by linarith only [hy, hHi]
  have hNp : 0 < N := Nat.cast_pos.1 hNum
  have hSqrtEq : (Real.exp (Real.log ε / 2)) ^ 2 = ε := by
    rw [pow_two, ← Real.exp_add, show Real.log ε / 2 + Real.log ε / 2 = Real.log ε by ring,
      Real.exp_log hε]
  have hSqrt : Real.sqrt ε = Real.exp (Real.log ε / 2) := by
    have heq := Real.sq_sqrt hε.le
    refine le_antisymm (le_of_sq_le_sq ?_ (Real.exp_pos _).le) (le_of_sq_le_sq ?_ (Real.sqrt_nonneg _))
    · rw [heq, hSqrtEq]
    · rw [heq, hSqrtEq]
  have hLower : L / (4 * a) ≤ (N : ℝ) := by
    have hScale : L / (4 * a) = y / 2 := by
      unfold y
      field_simp [ha.ne'] <;> ring
    rw [hScale]
    linarith only [hy, hHi]
  have hY : a * y = L / 2 := by unfold y; field_simp [ha.ne']
  refine ⟨N, hNp, hLower, hLo, ?_, ?_⟩
  · rw [hSqrt]
    apply Real.exp_lt_exp.mpr
    rw [Nat.cast_add, Nat.cast_one]
    have h := mul_lt_mul_of_pos_left hHi ha
    linarith only [h, hY, hLog]
  · rw [hSqrt]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hLo ha.le
    linarith only [h, hY, hLog]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_atom_bound_cutoff
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_atom_bound_cutoff depends on disallowed axioms: {extra}"
