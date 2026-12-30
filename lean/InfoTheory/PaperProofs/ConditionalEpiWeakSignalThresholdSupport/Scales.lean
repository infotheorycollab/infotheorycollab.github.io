import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open Real Filter

open Set
namespace Bump
variable {j k : ℕ}

def radius (j : ℕ) : ℝ := if j = 0 then 0 else 2^(j^3)
def atom (j : ℕ) := (4*(j:ℝ)^2 * radius j ^ 2)⁻¹
def scale (j : ℕ) := (radius j)⁻¹

theorem large (hj : 0 < j) : 2 ≤ radius j := by
  rw [radius,if_neg hj.ne']
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ j^3 from Nat.one_le_pow _ _ hj)

theorem separated (h : k < j) : 2 * radius k ≤ radius j := by
  rw [radius,radius,if_neg (Nat.zero_lt_of_lt h).ne']
  split
  · rw [mul_zero]; positivity
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))

theorem positive (hj : 0 < j) : 0 < atom j := by
  have hr : 0 < radius j := by linarith [large hj]
  unfold atom
  positivity

theorem mass_gain (hj : 0 < j) :
    j * log 2 * scale j ^ 2 / 2 ≤ atom j * log (atom j)⁻¹ := by
  have ht : 0 < (j:ℝ) := by positivity
  have hr : 0 < radius j := by linarith [large hj]
  have hl : 0 ≤ log ((j:ℝ)^2*4) := Real.log_nonneg (by
    have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith)
  have he : log (radius j) = (j:ℝ)^3 * log 2 := by
    rw [radius,if_neg hj.ne',Real.log_pow,Nat.cast_pow]
  rw [atom,scale,inv_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow,he]
  push_cast
  field_simp
  <;> nlinarith

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.large, ``Bump.separated, ``Bump.positive, ``Bump.mass_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
