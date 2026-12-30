import Mathlib.Tactic.LinearCombination
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Embedding
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Polynomial continuation of the conditional finite-window reward. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem marked_mask_sum (n : ℕ) (x y : ℝ) :
    (∑ D ∈ (univ : Finset (Fin n)).powerset, x^D.card * y^(n-D.card) * D.card) =
    n * x * (x+y)^(n-1) := by
  rw [sum_powerset_apply_card (fun j => x^j * y^(n-j) * j), card_univ, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.add_sub_cancel, add_pow, mul_sum]
    simp only [Nat.cast_zero, mul_zero, smul_zero, add_zero, nsmul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    have he : ((n+1:ℕ) : ℝ) * n.choose j = ((n+1).choose (j+1) : ℝ) * ((j+1:ℕ):ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    linear_combination -(x^j * x * y^(n-j)) * he

variable {n : ℕ}

def rawReward (x : Word n) (s : Finset (Fin n)) (d : ℂ) :=
  ∑ D ∈ (univ : Finset (Fin n)).powerset,
    d^D.card * (1-d)^(n-D.card) * (reward x s D : ℂ)

theorem raw_bound (x : Word n) (s : Finset (Fin n)) (d : ℂ) :
    ‖rawReward x s d‖ ≤ n * ‖d‖ * (‖d‖+‖1-d‖)^(n-1) * log n := by
  rw [← marked_mask_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun D _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc (_ * _) (D.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (reward_bound x s D) (by positivity)

def localReward (L : ℕ) (x : Word (6*L)) (d : ℂ) :=
  rawReward x (univ.filter fun i => i.val < 3*L) d / ((3*L : ℕ) : ℂ)

theorem local_bound (L : ℕ) (hl : 1 ≤ L) (x : Word (6*L)) (d : ℂ) :
    ‖localReward L x d‖ ≤ 2 * ‖d‖ * (‖d‖+‖1-d‖)^(6*L-1) * log (6*L) := by
  rw [localReward, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (raw_bound _ _ _).trans ?_
  push_cast
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for nm in #[``marked_mask_sum, ``raw_bound, ``local_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
