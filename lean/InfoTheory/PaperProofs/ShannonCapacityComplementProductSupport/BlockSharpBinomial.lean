import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Eberlein
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Quantitative binomial comparisons for the sharp block-fitting sequence
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

/-- Removing (k) points from the ground set loses at most (2mk/r) of its (m)-sets
under the stated size assumption. -/
theorem choose_remove_div_choose_ge (r k m : ℕ) (hr : 0 < r) (hrkm : 2 * (k + m) ≤ r) :
    1 - (2 * (m : ℝ) * (k : ℝ)) / (r : ℝ) ≤
      (Nat.choose (r - k) m : ℝ) / (Nat.choose r m : ℝ) := by
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hk : k ≤ r := by omega
  have hm : m ≤ r := by omega
  have hi : ∀ i ∈ Finset.range m, i < m := fun i h => Finset.mem_range.mp h
  have hri : ∀ i ∈ Finset.range m, 0 < (r : ℝ) - (i : ℝ) := by
    intro i h
    exact sub_pos.mpr (Nat.cast_lt.mpr (by have := hi i h; omega))
  have hki : ∀ i ∈ Finset.range m, (k : ℝ) ≤ (r : ℝ) - (i : ℝ) := by
    intro i h
    have hNat : k + i ≤ r := by have := hi i h; omega
    have hReal : (k : ℝ) + (i : ℝ) ≤ r := by exact_mod_cast hNat
    linarith only [hReal]
  have hratio : ∀ i ∈ Finset.range m,
      (((r - k - i : ℕ) : ℝ) / ((r - i : ℕ) : ℝ)) =
        1 - (k : ℝ) / ((r : ℝ) - (i : ℝ)) := by
    intro i h
    have hNat := hi i h
    rw [Nat.cast_sub (by omega : i ≤ r - k), Nat.cast_sub hk, Nat.cast_sub (by omega : i ≤ r)]
    field_simp [(hri i h).ne']
    ring
  have hsum : ∑ i ∈ Finset.range m, (k : ℝ) / ((r : ℝ) - (i : ℝ)) ≤
      (2 * (m : ℝ) * (k : ℝ)) / (r : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, 2 * (k : ℝ) / (r : ℝ) := by
        refine Finset.sum_le_sum fun i h => ?_
        have hiNat : 2 * i ≤ r := by have := hi i h; omega
        have hiReal : 2 * (i : ℝ) ≤ r := by exact_mod_cast hiNat
        have hdiv : (r : ℝ) / 2 ≤ (r : ℝ) - (i : ℝ) := by linarith only [hiReal]
        have h := div_le_div_of_nonneg_left (Nat.cast_nonneg k)
          (show 0 < (r : ℝ) / 2 by positivity) hdiv
        convert h using 1
        field_simp [hrPos.ne']
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    _ ≤ 1 - ∑ i ∈ Finset.range m, (k : ℝ) / ((r : ℝ) - (i : ℝ)) := by linarith only [hsum]
    _ ≤ ∏ i ∈ Finset.range m, (1 - (k : ℝ) / ((r : ℝ) - (i : ℝ))) :=
      one_sub_sum_le_prod_one_sub _ _ (fun i h => div_nonneg (Nat.cast_nonneg k) (hri i h).le)
        (fun i h => (div_le_one (hri i h)).mpr (hki i h))
    _ = _ := by
      rw [choose_div_choose_eq_prod (r - k) r m hm]
      exact Finset.prod_congr rfl fun i h => (hratio i h).symm

private lemma choose_mono_below_half (r : ℕ) {i m : ℕ}
    (him : i ≤ m) (hm : 2 * m ≤ r) : Nat.choose r i ≤ Nat.choose r m := by
  induction m with
  | zero =>
    have hi : i = 0 := by omega
    exact hi.symm ▸ le_rfl
  | succ m ih =>
    by_cases heq : i = m + 1
    · simp [heq]
    · refine (ih (by omega) (by omega)).trans ?_
      have hstep := Nat.choose_succ_right_eq r m
      have hmul : Nat.choose r m * (m + 1) ≤ Nat.choose r (m + 1) * (m + 1) := by
        rw [hstep]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)

/-- The sum below the (m)-th binomial coefficient is at most (m^2/(r-m+1))
times that coefficient. -/
theorem sum_choose_div_choose_le (r m : ℕ) (hm : 1 ≤ m) (hr : 2 * m ≤ r) :
    (↑(∑ i ∈ Finset.range (m + 1), Nat.choose r i) : ℝ) / (Nat.choose r m : ℝ) ≤
      1 + (m : ℝ) ^ 2 / ((r : ℝ) - (m : ℝ) + 1) := by
  have hrm : m ≤ r := by omega
  have hPos : 0 < (Nat.choose r m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrm)
  have hDenom : 0 < (r : ℝ) - (m : ℝ) + 1 := by
    have hrmR : (m : ℝ) ≤ r := by exact_mod_cast hrm
    linarith only [hrmR]
  have hSum : ∑ i ∈ Finset.range m, Nat.choose r i ≤ m * (Nat.choose r (m - 1)) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, Nat.choose r (m - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have him := Finset.mem_range.mp hi
        exact choose_mono_below_half r (by omega) (by omega)
      _ = _ := by simp [Finset.sum_const]
  have hSumR : (↑(∑ i ∈ Finset.range m, Nat.choose r i) : ℝ) ≤
      (m : ℝ) * (Nat.choose r (m - 1) : ℝ) := by exact_mod_cast hSum
  have hstep : (Nat.choose r m : ℝ) * (m : ℝ) =
      (Nat.choose r (m - 1) : ℝ) * ((r : ℝ) - (m : ℝ) + 1) := by
    have hstepNat := Nat.choose_succ_right_eq r (m - 1)
    rw [Nat.sub_add_cancel hm] at hstepNat
    have hstepR : (Nat.choose r m : ℝ) * (m : ℝ) =
        (Nat.choose r (m - 1) : ℝ) * ((r - (m - 1) : ℕ) : ℝ) := by exact_mod_cast hstepNat
    rw [Nat.cast_sub (by omega : m - 1 ≤ r), Nat.cast_sub hm, Nat.cast_one] at hstepR
    ring_nf at hstepR ⊢
    exact hstepR
  have hRatio : (Nat.choose r (m - 1) : ℝ) / (Nat.choose r m : ℝ) =
      (m : ℝ) / ((r : ℝ) - (m : ℝ) + 1) :=
    (div_eq_div_iff hPos.ne' hDenom.ne').mpr (by simpa only [mul_comm (m : ℝ)] using hstep.symm)
  rw [Finset.sum_range_succ, Nat.cast_add, add_div, div_self hPos.ne', add_comm _ 1]
  apply add_le_add_right
  calc
    _ ≤ ((m : ℝ) * (Nat.choose r (m - 1) : ℝ)) / (Nat.choose r m : ℝ) :=
      div_le_div_of_nonneg_right hSumR hPos.le
    _ = _ := by rw [mul_div_assoc, hRatio, ← mul_div_assoc, pow_two]

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in #[``choose_remove_div_choose_ge, ``sum_choose_div_choose_le] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
