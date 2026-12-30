import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAndFullAlphabet
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! Logarithmic error bounds for the candidate-count asymptotics. -/

noncomputable section

open scoped BigOperators
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Logarithmic factorial approximation with an error at most logarithmic
in its argument. -/
theorem log_factorial_linear_error {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log (m.factorial : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ∧
    Real.log (m.factorial : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
      Real.log (m : ℝ) + 1 := by
  have hL := Real.le_sum_log_nat m
  rw [Real.sum_log_eq_log_factorial] at hL
  have hU := Real.sum_log_le (x := (m : ℝ)) (by exact_mod_cast hm)
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at hU
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

/-- For a selection of at most half the alphabet, replacing a falling
factorial by the corresponding power costs at most quadratic over n in log. -/
theorem log_descFactorial_error {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * m ≤ n) :
    0 ≤ (m : ℝ) * Real.log (n : ℝ) - Real.log (n.descFactorial m : ℝ) ∧
    (m : ℝ) * Real.log (n : ℝ) - Real.log (n.descFactorial m : ℝ) ≤
      2 * (m : ℝ) ^ 2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : 2 * (m : ℝ) ≤ n := by exact_mod_cast hm
  have hlog_prod : Real.log (n.descFactorial m : ℝ) =
      ∑ i ∈ Finset.range m, Real.log ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.cast_sub (by have h := Finset.mem_range.mp hi; omega)]
    · intro i hi
      exact_mod_cast (show n - i ≠ 0 by have h := Finset.mem_range.mp hi; omega)
  rw [hlog_prod]
  have hpoint (i : ℕ) (hi : i ∈ Finset.range m) :
      0 ≤ Real.log (n : ℝ) - Real.log ((n : ℝ) - i) ∧
      Real.log (n : ℝ) - Real.log ((n : ℝ) - i) ≤ 2 * (m : ℝ) / (n : ℝ) := by
    have hiR : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hdiff : 0 < (n : ℝ) - i := by linarith
    have hratio := Real.log_le_sub_one_of_pos (div_pos hn0 hdiff)
    rw [Real.log_div hn0.ne' hdiff.ne'] at hratio
    refine ⟨sub_nonneg.mpr (Real.log_le_log hdiff (by linarith [Nat.cast_nonneg (α := ℝ) i])),
      hratio.trans ?_⟩
    have hrew : (n : ℝ) / ((n : ℝ) - i) - 1 = (i : ℝ) / ((n : ℝ) - i) := by
      field_simp [hdiff.ne'] <;> ring
    rw [hrew]
    have hden : (n : ℝ) / 2 ≤ (n : ℝ) - i := by linarith
    calc
      _ ≤ (m : ℝ) / ((n : ℝ) / 2) := div_le_div₀ (Nat.cast_nonneg _) hiR (by positivity) hden
      _ = _ := by rw [div_div_eq_mul_div, mul_comm]
  have hrewrite : (m : ℝ) * Real.log (n : ℝ) - ∑ i ∈ Finset.range m, Real.log ((n : ℝ) - i) =
      ∑ i ∈ Finset.range m, (Real.log (n : ℝ) - Real.log ((n : ℝ) - i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrewrite]
  refine ⟨Finset.sum_nonneg (fun i hi => (hpoint i hi).1), ?_⟩
  calc
    _ ≤ ∑ _i ∈ Finset.range m, (2 * (m : ℝ) / (n : ℝ)) :=
      Finset.sum_le_sum (fun i hi => (hpoint i hi).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The logarithmic error in the involution mean is one-sided. It comes
from the falling factorial for the support and the factorial of the
number of transpositions. -/
theorem lengthTwoMu_log_bounds {n m : ℕ} (hm : 2 ≤ m) (hmn : 2 * m ≤ n) :
    let a := m / 2
    let lead := (m : ℝ) * Real.log n - (a : ℝ) * Real.log 2 -
      ((a : ℝ) * Real.log a - (a : ℝ)) - (lengthTwoR m : ℝ) * Real.log 2
    lead - (2 * (m : ℝ) ^ 2 / (n : ℝ) + Real.log a + 1) ≤
        Real.log (lengthTwoMu n m) ∧
      Real.log (lengthTwoMu n m) ≤ lead := by
  let a := m / 2
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hfall := log_descFactorial_error (n := n) (m := m) (by omega) hmn
  have hfact := log_factorial_linear_error ha
  have hFallPos : 0 < (n.descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show m ≤ n by omega))
  have hFactPos : 0 < (a.factorial : ℝ) := by positivity
  have hTwoPos : 0 < (2 : ℝ) := by norm_num
  have hcount :
      Real.log (lengthTwoMu n m) =
        Real.log (n.descFactorial m : ℝ) -
          ((a : ℝ) * Real.log 2 + Real.log (a.factorial : ℝ)) -
          (lengthTwoR m : ℝ) * Real.log 2 := by
    unfold lengthTwoMu
    rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    change Real.log ((n.descFactorial m : ℝ) / ((2 : ℝ) ^ a * (a.factorial : ℝ)) /
        (2 : ℝ) ^ lengthTwoR m) = _
    rw [Real.log_div (div_pos hFallPos (mul_pos (pow_pos hTwoPos _) hFactPos)).ne'
      (pow_pos hTwoPos _).ne',
      Real.log_div hFallPos.ne' (mul_pos (pow_pos hTwoPos _) hFactPos).ne',
      Real.log_mul (pow_pos hTwoPos _).ne' hFactPos.ne']
    simp only [Real.log_pow]
  change _ ≤ Real.log (lengthTwoMu n m) ∧
    Real.log (lengthTwoMu n m) ≤ _
  rw [hcount]
  exact ⟨by linarith only [hfall.2, hfact.2], by linarith only [hfall.1, hfact.1]⟩


private theorem mul_log_sub_bounds {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    0 ≤ x * Real.log x - y * Real.log y ∧
    x * Real.log x - y * Real.log y ≤ (x - y) * (Real.log x + 1) := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := hy0.trans_le hyx
  have hlogxy := Real.log_le_log hy0 hyx
  have hlogx := Real.log_nonneg (hy.trans hyx)
  have hratio := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hx0.ne' hy0.ne'] at hratio
  have hscaled : (Real.log x - Real.log y) * y ≤ x - y := by
    calc
      _ ≤ (x / y - 1) * y := mul_le_mul_of_nonneg_right hratio hy0.le
      _ = _ := by field_simp
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hyx) hlogx,
      mul_nonneg (sub_nonneg.mpr hlogxy) hy0.le]
  · nlinarith only [hscaled]

private theorem lengthTwoR_real_bounds {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) - 1) ^ 2 / 4 - 1 ≤ (lengthTwoR m : ℝ) ∧
    (lengthTwoR m : ℝ) ≤ ((m : ℝ) - 1) ^ 2 / 4 := by
  let square := (m - 1) * (m - 1)
  have hmod := (Nat.div_add_mod square 4).symm
  have hR : 4 * lengthTwoR m ≤ square ∧ square ≤ 4 * lengthTwoR m + 4 := by
    change 4 * (square / 4) ≤ square ∧ square ≤ 4 * (square / 4) + 4
    omega
  have hL : ((4 * lengthTwoR m : ℕ) : ℝ) ≤ (square : ℝ) := by exact_mod_cast hR.1
  have hU : (square : ℝ) ≤ ((4 * lengthTwoR m + 4 : ℕ) : ℝ) := by exact_mod_cast hR.2
  have hsquare : (square : ℝ) = ((m : ℝ) - 1) ^ 2 := by
    simp [square, Nat.cast_sub hm, sq]
  rw [hsquare] at hL hU
  push_cast at hL hU
  exact ⟨by linarith only [hU], by linarith only [hL]⟩

/-- The length-two log mean with explicit bounds for the floor and parity corrections. -/
theorem lengthTwoMu_log_symmetric {n m : ℕ} (hm : 2 ≤ m) (hmn : 2 * m ≤ n) :
    let v := (m : ℝ)
    let lead := v * Real.log n - v / 2 * Real.log v + v / 2 -
      (v - 1) ^ 2 / 4 * Real.log 2
    let error := 2 * v ^ 2 / (n : ℝ) + Real.log v + 2
    lead - error ≤ Real.log (lengthTwoMu n m) ∧
      Real.log (lengthTwoMu n m) ≤ lead + error := by
  dsimp only
  let v := (m : ℝ)
  let a := ((m / 2 : ℕ) : ℝ)
  let c := Real.log (2 : ℝ)
  have hmc : 2 ≤ v := by
    change (2 : ℝ) ≤ (m : ℝ)
    exact_mod_cast hm
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hc1 : c ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith only [h]
  have ha : 1 ≤ a := by
    change (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ m / 2 by omega)
  have hp₁ : 2 * a ≤ v := by
    change (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ)
    exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
  have hp₂ : v ≤ 2 * a + 1 := by
    change (m : ℝ) ≤ (2 : ℝ) * ((m / 2 : ℕ) : ℝ) + 1
    exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
  have hla := Real.log_le_log (show 0 < a by linarith) (show a ≤ v by linarith)
  have hlv := Real.log_nonneg (show 1 ≤ v by linarith)
  have hmul := mul_log_sub_bounds (show 1 ≤ 2 * a by linarith) hp₁
  have hprod : (v - 2 * a) * (Real.log v + 1) ≤ Real.log v + 1 := by
    simpa using mul_le_mul_of_nonneg_right (show v - 2 * a ≤ 1 by linarith)
      (show 0 ≤ Real.log v + 1 by linarith)
  have hlogmul : Real.log (2 * a) = c + Real.log a :=
    Real.log_mul (by norm_num) (by linarith)
  rw [hlogmul] at hmul
  have hR := lengthTwoR_real_bounds (m := m) (by omega)
  have hRc₁ := mul_le_mul_of_nonneg_right hR.1 hc
  have hRc₂ := mul_le_mul_of_nonneg_right hR.2 hc
  have hfall := div_nonneg (show 0 ≤ 2 * v ^ 2 by positivity) hn.le
  have h := lengthTwoMu_log_bounds hm hmn
  change (v * Real.log n - a * c - (a * Real.log a - a) - (lengthTwoR m : ℝ) * c) -
      (2 * v ^ 2 / (n : ℝ) + Real.log a + 1) ≤ Real.log (lengthTwoMu n m) ∧
    Real.log (lengthTwoMu n m) ≤
      v * Real.log n - a * c - (a * Real.log a - a) - (lengthTwoR m : ℝ) * c at h
  change v * Real.log n - v / 2 * Real.log v + v / 2 - (v - 1) ^ 2 / 4 * c -
      (2 * v ^ 2 / (n : ℝ) + Real.log v + 2) ≤ Real.log (lengthTwoMu n m) ∧
    Real.log (lengthTwoMu n m) ≤
      v * Real.log n - v / 2 * Real.log v + v / 2 - (v - 1) ^ 2 / 4 * c +
        (2 * v ^ 2 / (n : ℝ) + Real.log v + 2)
  exact ⟨by nlinarith only [h.1, hp₂, hla, hmul.1, hRc₂],
    by nlinarith only [h.2, hp₁, hc1, hmul.2, hprod, hRc₁, hlv, hfall]⟩

/-- The smooth logarithmic mean agrees with the printed threshold after
accounting for the logarithmic difference between m and 4 log₂ n. -/
theorem lengthTwoMu_log_threshold_identity {n : ℕ} (hn : 1 < n) (v : ℝ) :
    v * Real.log n - v / 2 * Real.log v + v / 2 - (v - 1) ^ 2 / 4 * Real.log 2 =
      Real.log 2 * (v / 4 * (lengthTwoXn n - v)) +
      v / 2 * (Real.log (4 * log2 (n : ℝ)) - Real.log v) - Real.log 2 / 4 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL : 0 < log2 (n : ℝ) := div_pos (Real.log_pos hn') hc
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hconst : Real.log (4 / Real.exp 1) = 2 * Real.log 2 - 1 := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', hlog4, Real.log_exp]
  rw [Real.log_mul (by norm_num) hL.ne', hlog4]
  unfold lengthTwoXn
  unfold log2
  rw [hconst]
  field_simp [hc.ne'] <;> ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
