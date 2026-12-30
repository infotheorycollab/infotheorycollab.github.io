import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Lean.Util.CollectAxioms

/-! Rational approximations to the Fourier angles' common constant. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A finite arctangent sum over rational operands. -/
def arctanPartial (x : ℚ) (terms : ℕ) : ℚ :=
  ∑ j ∈ range terms, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * (j : ℚ) + 1)

theorem arctanPartial_error {x : ℚ} (hx : |(x : ℝ)| ≤ 1 / 2) (terms : ℕ) :
    |Real.arctan x - (arctanPartial x terms : ℝ)| ≤ (1 / 2 : ℝ) ^ terms := by
  let term := fun j : ℕ => (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hCast : (arctanPartial x terms : ℝ) = ∑ j ∈ range terms, term j := by
    simp [arctanPartial, term]
  have hLog : HasSum term (Real.arctan x) := by
    simpa only [term, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      Real.hasSum_arctan (by simpa only [Real.norm_eq_abs] using hx.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  let U := fun j : ℕ => (1 / 2 : ℝ) ^ (j + terms + 1)
  have hU : HasSum U ((1 / 2 : ℝ) ^ terms) := by
    have hGeom := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    convert hGeom.mul_right ((1 / 2 : ℝ) ^ (terms + 1)) using 1
    · funext j
      simp only [U, ← pow_add, Nat.add_assoc]
    · rw [pow_succ]
      ring
  have hPoint (j : ℕ) : ‖term (j + terms)‖ ≤ U j := by
    have hNum : |(x : ℝ)| ^ (2 * (j + terms) + 1) ≤ U j :=
      (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have hDen : (1 : ℝ) ≤ 2 * ((j + terms : ℕ) : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) (j + terms)]
    have hAbs : ‖term (j + terms)‖ = |(x : ℝ)| ^ (2 * (j + terms) + 1) /
        (2 * ((j + terms : ℕ) : ℝ) + 1) := by
      simp only [term, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (zero_lt_one.trans_le hDen)]
    rw [hAbs]
    exact (div_le_self (pow_nonneg (abs_nonneg _) _) hDen).trans hNum
  have hAbsSummable := hU.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPoint
  have hTail := norm_tsum_le_tsum_norm hAbsSummable
  have hCompare := hAbsSummable.tsum_le_tsum hPoint hU.summable
  rw [hU.tsum_eq] at hCompare
  have hSplit := hLog.summable.sum_add_tsum_nat_add terms
  rw [hLog.tsum_eq] at hSplit
  rw [hCast, ← hSplit, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact hTail.trans hCompare

/-- Machin's formula gives the requested binary precision with a linear term count. -/
def cayleyRationalPi (bits : ℕ) : ℚ :=
  16 * arctanPartial (1 / 5) (bits + 5) - 4 * arctanPartial (1 / 239) (bits + 5)

theorem cayleyRationalPi_error (bits : ℕ) :
    |Real.pi - (cayleyRationalPi bits : ℝ)| ≤ ((2 : ℝ) ^ bits)⁻¹ := by
  have h5 := arctanPartial_error (x := 1 / 5) (by norm_num) (bits + 5)
  have h239 := arctanPartial_error (x := 1 / 239) (by norm_num) (bits + 5)
  have hMachin : Real.pi = 16 * Real.arctan ((1 / 5 : ℚ) : ℝ) - 4 * Real.arctan ((1 / 239 : ℚ) : ℝ) := by
    have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    norm_num [one_div] at h ⊢
    linarith only [h]
  let a := Real.arctan ((1 / 5 : ℚ) : ℝ) - (arctanPartial (1 / 5) (bits + 5) : ℝ)
  let b := Real.arctan ((1 / 239 : ℚ) : ℝ) - (arctanPartial (1 / 239) (bits + 5) : ℝ)
  have hDiff : Real.pi - (cayleyRationalPi bits : ℝ) = 16 * a - 4 * b := by
    rw [hMachin]
    simp only [cayleyRationalPi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, a, b]
    ring
  rw [hDiff]
  have hTriangle : |16 * a - 4 * b| ≤ |16 * a| + |4 * b| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (16 * a) 0 (4 * b)
  refine hTriangle.trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hSum := add_le_add (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 16))
    (mul_le_mul_of_nonneg_left h239 (by norm_num : (0 : ℝ) ≤ 4))
  refine hSum.trans ?_
  rw [pow_add, one_div, inv_pow]
  norm_num
  nlinarith only [inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) bits)]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``arctanPartial_error, ``cayleyRationalPi_error] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
