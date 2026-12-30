import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {ε : ℝ} {k r M : ℕ}

def retain (M k : ℕ) (ε : ℝ) :=
  if ε = 0 then M else min M ⌊((2*ε)⁻¹)^((k:ℝ)⁻¹)⌋₊

theorem retain_le (M k : ℕ) (ε : ℝ) : retain M k ε ≤ M := by
  unfold retain
  split
  · exact le_rfl
  exact min_le_left _ _

theorem retain_budget (hk : k ≠ 0) (he : 0 ≤ ε) (M : ℕ) :
    2*ε*(retain M k ε : ℝ)^k ≤ 1 := by
  rcases he.eq_or_lt with h|h
  · subst ε; norm_num
  have hp : 0 < 2*ε := by positivity
  have ht : (retain M k ε : ℝ) ≤ ((2*ε)⁻¹)^((k:ℝ)⁻¹) := by
    rw [retain,if_neg h.ne']
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by positivity))
  have hu := pow_le_pow_left₀ (by positivity) ht k
  rw [Real.rpow_inv_natCast_pow (by positivity) hk] at hu
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (mul_inv_cancel₀ hp.ne')

theorem count_budget {E C : ℕ} (he : (E:ℝ) ≤ ε*C)
    (h : 2*ε*(r:ℝ)^k ≤ 1) : 2*(E*r^k) ≤ C := by
  have h₁ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (r:ℝ)^k)
  have h₂ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (C:ℝ))
  have ht : 2*((E:ℝ)*r^k) ≤ C := by linarith only [h₁,h₂]
  exact_mod_cast ht

open Lean in
run_cmd do
  for n in #[``retain, ``retain_le, ``retain_budget, ``count_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
