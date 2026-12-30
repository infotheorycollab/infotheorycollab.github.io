import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


/-- The success probability of a DEJMPS round at the interior face fixed point. -/
def Pstar : ℝ := (1 + √2 - √(2 * √2 - 1)) / 2

theorem Pstar_interval : 0.53101005 < Pstar ∧ Pstar < 0.53101006 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h1 : 1.41421356237 < √2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have h2 : √2 < 1.41421356238 := by nlinarith
  have hs := Real.sq_sqrt (show 0 ≤ 2 * √2 - 1 by linarith)
  have h3 : 1.35219344238 < √(2 * √2 - 1) := by
    nlinarith [Real.sqrt_nonneg (2 * √2 - 1)]
  have h4 : √(2 * √2 - 1) < 1.35219346237 := by nlinarith
  unfold Pstar
  constructor <;> linarith

theorem Pstar_pos : 0 < Pstar := by linarith [Pstar_interval.1]
theorem Pstar_lt : Pstar < 1 := by linarith [Pstar_interval.2]

theorem quadratic : Pstar ^ 2 + 1 = (1 + √2) * Pstar := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs := Real.sq_sqrt (show 0 ≤ 2 * √2 - 1 by nlinarith [Real.sqrt_nonneg 2])
  unfold Pstar
  linear_combination (hs - h) / 4

theorem quartic : Pstar ^ 2 * (1 - Pstar)^2 = 2 * Pstar - 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination (Pstar^2 + 1 - Pstar + √2 * Pstar) * quadratic + Pstar^2 * h

theorem unique_root {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (h : p^2 * (1-p)^2 = 2*p - 1) : p = Pstar := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : (p^2 + 1 - p)^2 = (√2 * p)^2 := by
    linear_combination h - p^2 * h2
  have hq : p^2 + 1 - p = √2 * p := by
    nlinarith [show 0 < √2 * p by positivity, sq_nonneg p]
  have hf : (p - Pstar) * (1 - p * Pstar) = 0 := by
    linear_combination p * quadratic - Pstar * hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
    (by nlinarith [Pstar_lt,mul_pos hp (sub_pos.mpr Pstar_lt)]))

open Lean in
run_cmd do
  for n in #[``Pstar_interval, ``Pstar_pos, ``Pstar_lt, ``quadratic, ``quartic, ``unique_root] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
