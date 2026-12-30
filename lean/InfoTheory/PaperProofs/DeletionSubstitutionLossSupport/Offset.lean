import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real

noncomputable def mass (n k : ℕ) : ℝ := n.choose k / (2:ℝ)^n

theorem mass_nonneg (n k : ℕ) : 0 ≤ mass n k := by unfold mass; positivity

theorem mass_sum (n : ℕ) : ∑ k ∈ Finset.range (n+1), mass n k = 1 := by
  simp only [mass, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem odd_ratio (k : ℕ) :
    mass (2*k+1) k * (2*(k:ℝ)+2) = mass (2*k) k * (2*(k:ℝ)+1) := by
  have h := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at h
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  push_cast at he
  unfold mass
  rw [pow_succ]
  field_simp
  nlinarith

theorem even_ratio (k : ℕ) : mass (2*(k+1)) (k+1) = mass (2*k+1) k := by
  unfold mass
  rw [show 2*(k+1) = 2*k+1+1 by omega,Nat.choose_succ_succ',Nat.choose_symm_half,
    pow_succ (2:ℝ) (2*k+1)]
  push_cast
  ring

theorem peak_even (k : ℕ) : mass (2*k) k ^ 2 * (2*(k:ℝ)+1) ≤ 1 := by
  induction k with
  | zero => norm_num [mass]
  | succ k ih =>
    rw [even_ratio,Nat.cast_succ]
    have h := congrArg (fun x : ℝ => x ^ 2) (odd_ratio k)
    apply le_of_mul_le_mul_right _ (show 0 < (2*(k:ℝ)+2)^2 by positivity)
    calc
      _ = mass (2*k) k ^ 2 * (2*(k:ℝ)+1) * ((2*(k:ℝ)+1)*(2*((k:ℝ)+1)+1)) := by
        linear_combination (2*((k:ℝ)+1)+1) * h
      _ ≤ 1 * ((2*(k:ℝ)+1)*(2*((k:ℝ)+1)+1)) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by nlinarith

theorem peak (n : ℕ) : mass n (n/2) * √((n:ℝ)+1) ≤ 1 := by
  have he : mass n (n/2)^2 * ((n:ℝ)+1) ≤ 1 := by
    let k := n/2
    rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with hn|hn
    · change mass n k ^ 2 * _ ≤ _
      rw [hn]
      push_cast
      exact peak_even k
    change mass n k ^ 2 * _ ≤ _
    rw [hn,← even_ratio]
    push_cast
    apply le_trans _ (peak_even (k+1))
    push_cast
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith
  have h : (mass n (n/2) * √((n:ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact he
  nlinarith

run_cmd do
  for result in #[``mass_nonneg, ``mass_sum, ``odd_ratio, ``even_ratio, ``peak_even, ``peak] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
