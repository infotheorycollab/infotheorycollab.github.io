import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Bounds.Defs

/-!
# Exact Integer LP-Dual Certificates for Theorem 1(b) (`thm:rate-ceilings`)

Formalizes the rank-strengthened symplectic-projection LP (`I3`–`I8`, `I9''`, `I10`–`I13`)
of Appendix A (`app:duals`), its exact nonnegative integer dual multipliers for `w = 4`
(yielding `5/42`) and `w ≥ 5` (yielding `(w - 3)(w - 2) / (w^2 + 1)`), strict improvement
over `(w - 3) / (w + 2)` for all `w ≥ 4`, the `w = 4` structural lower bounds on `m₃`, `t`,
and `s - t`, and the integral `(5, 42)` LP extreme point proving `5/42` is the exact LP
optimum.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual

/-- Auxiliary parameter profile from the post-deletion Symplectic Projection on `W_J^0`.
`x` and `y` denote the light-good counts `n_{1,2}` and `n_{1,3}`, `u` denotes `n_2`,
`Q` denotes `Q_2`, `E` denotes `E_2`, and `p` denotes `p'_0`. -/
structure Profile where
  k : ℝ
  n : ℝ
  s : ℝ
  a : ℝ
  t : ℝ
  m3 : ℝ
  m4 : ℝ
  m5 : ℝ
  p : ℝ
  x : ℝ
  y : ℝ
  u : ℝ
  Q : ℝ
  E : ℝ

/-- The rank-strengthened symplectic-projection LP rows (`I3`–`I8`, `I9''`, `I10`–`I13`)
with common additive slack `ε` on `I3`–`I13` and separate non-light-good slack `D`. -/
structure Rows (z : Profile) (w ε D : ℝ) : Prop where
  budget : z.s ≤ z.n - z.k
  origin : z.k + z.s - (z.m3 + z.m4 + z.m5) ≤ D
  nonneg : 0 ≤ z.y
  i3 : 10 * z.k - (2 * w - 3) * z.s + (2 * w - 3) * z.t ≤ ε
  i4 : -z.s + z.t + z.p ≤ ε
  i5 : -w * z.s + 3 * z.m3 + 4 * z.m4 + 5 * z.m5 ≤ ε
  i6 : -z.a - z.t + 2 * z.m3 + z.m4 ≤ ε
  i7 : 2 * z.k - z.s + z.a - z.x - z.y - 2 * z.u + z.p ≤ ε
  i8 : 2 * z.x + 3 * z.y + z.Q - w * z.p ≤ ε
  i9 : z.x + 3 * z.y + z.Q - (w - 1) * z.p ≤ ε
  i10 : z.x + z.E - z.p ≤ ε
  i11 : 5 * z.u - z.Q - z.E ≤ ε
  i12 : -z.m4 - z.m5 + z.x + z.y + z.u ≤ ε
  i13 : -z.m5 + z.y + z.u ≤ ε

variable {z : Profile} {w ε D : ℝ}

/-- Exact `w = 4` integer dual certificate (Appendix A):
`1·I3 + 20·I4 + 25·I5 + 25·I6 + 25·I7 + 5·I8 + 5·I9'' + 10·I10 + 10·I11`
combined with `125·origin` and `25·budget`. -/
theorem dual_four (h : Rows z 4 ε D) :
    210 * z.k + 5 * z.y ≤ 25 * z.n + 126 * ε + 125 * D := by
  linarith only [h.i3, h.i4, h.i5, h.i6, h.i7, h.i8, h.i9, h.i10, h.i11, h.origin, h.budget]

/-- Exact `w ≥ 5` nonnegative integer dual certificate (Appendix A). -/
theorem dual_wide (hw : 5 ≤ w) (h : Rows z w ε D) :
    4 * (w ^ 2 + 1) * z.k + (2 * w - 7) * z.y ≤
      4 * (w - 3) * (w - 2) * z.n + (14 * w - 11) * ε + (16 * w - 22) * D := by
  have hA : 0 ≤ 2 * w + 1 := by linarith
  have hB : 0 ≤ 4 * w - 8 := by linarith
  have hC : 0 ≤ 2 * w - 9 := by linarith
  have hD : 0 ≤ 16 * w - 22 := by linarith
  have hN : 0 ≤ 4 * (w - 3) * (w - 2) := mul_nonneg (by linarith) (by linarith)
  have a := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h.i4 h.i6) h.i7) hA
  have b := mul_le_mul_of_nonneg_left h.i5 hB
  have c := mul_le_mul_of_nonneg_left (add_le_add h.i12 h.i13) hC
  have d := mul_le_mul_of_nonneg_left h.origin hD
  have n := mul_le_mul_of_nonneg_left h.budget hN
  linarith only [a, b, c, d, n, h.i8, h.i9, h.i10, h.i11]

/-- Exact `w = 3` cancellation: `3·I5 + 3·I6 + I3` (with `a ≤ s`) gives `25 k ≤ O(ε + D)`. -/
theorem dual_three (h : Rows z 3 ε D) (ha : z.a ≤ z.s) :
    25 * z.k ≤ 7 * ε + 15 * D := by
  linarith only [h.i3, h.i5, h.i6, h.origin, ha]

theorem ceiling_four (h : Rows z 4 0 0) (hn : 0 < z.n) :
    z.k / z.n ≤ 5 / 42 := by
  apply (div_le_iff₀ hn).mpr
  linarith only [dual_four h, h.nonneg]

theorem ceiling_wide (hw : 5 ≤ w) (h : Rows z w 0 0) (hn : 0 < z.n) :
    z.k / z.n ≤ (w - 3) * (w - 2) / (w ^ 2 + 1) := by
  have hp : 0 < w ^ 2 + 1 := by linarith [sq_nonneg w]
  have hy := mul_nonneg (show 0 ≤ 2 * w - 7 by linarith) h.nonneg
  apply (div_le_div_iff₀ hn hp).mpr
  linarith only [dual_wide hw h, hy]

/-- Strict improvement over the prior non-CSS bound `(w - 3) / (w + 2)` at `w = 4`. -/
theorem strict_improvement_four : (5 : ℝ) / 42 < ((4 : ℝ) - 3) / ((4 : ℝ) + 2) := by
  norm_num

/-- Strict improvement over the prior non-CSS bound `(w - 3) / (w + 2)` for every `w ≥ 5`. -/
theorem strict_improvement_wide (hw : 5 ≤ w) :
    (w - 3) * (w - 2) / (w ^ 2 + 1) < (w - 3) / (w + 2) := by
  have h1 : 0 < w ^ 2 + 1 := by nlinarith
  have h2 : 0 < w + 2 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Structural lower bounds at `w = 4` (Theorem 1(b)):
`m₃ ≥ 4 k - 4 D - ε`, `t ≥ 5 k - 5 D - 2 ε` (using `a ≤ s`), and `s - t ≥ 2 k - ε/5`. -/
theorem structural_four (h : Rows z 4 ε D) (ha : z.a ≤ z.s) (hm5 : 0 ≤ z.m5) :
    4 * z.k - 4 * D - ε ≤ z.m3 ∧
    5 * z.k - 5 * D - 2 * ε ≤ z.t ∧
    2 * z.k - ε / 5 ≤ z.s - z.t := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h.i5, h.origin, hm5]
  · linarith only [h.i5, h.i6, h.origin, ha]
  · linarith only [h.i3]

/-- Integral LP extreme point `(5, 42)` attaining `k / n = 5 / 42` (Appendix A). -/
def witness : Profile := ⟨5, 42, 37, 35, 27, 26, 10, 6, 10, 10, 0, 4, 20, 0⟩

theorem feasible : Rows witness 4 0 0 := by
  constructor <;> norm_num [witness]

theorem additional_checks :
    witness.x ≤ witness.m4 ∧ witness.t ≤ witness.m3 + witness.m4 ∧
    witness.m3 + witness.m4 - witness.t = 9 := by
  norm_num [witness]

def ratios : Set ℝ := {v | ∃ x : Profile, Rows x 4 0 0 ∧ 0 < x.n ∧ v = x.k / x.n}

theorem optimum : IsGreatest ratios (5 / 42) := by
  constructor
  · exact ⟨witness, feasible, by norm_num [witness], by norm_num [witness]⟩
  · rintro _ ⟨x, h, hx, rfl⟩
    exact ceiling_four h hx

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
