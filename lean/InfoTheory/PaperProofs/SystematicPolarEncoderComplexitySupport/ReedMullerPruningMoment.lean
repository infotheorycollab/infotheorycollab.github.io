import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerPruningCost
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParityBlocks
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt

/-! Finite real averages for the exact Reed–Muller gate deficit. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The sum of the independent signed bits of a binary word. -/
def pruningCenteredWeight {m : ℕ} (w : Word m) : ℝ := 2 * (wordWeight w : ℝ) - m

theorem pruningWord_expect_eq_sum {m : ℕ} (f : Word m → ℝ) :
    (𝔼 w, f w) = (∑ w, f w) / 2 ^ m := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

private theorem pruningCenteredWeight_cons_left {m : ℕ} (w : Word m) :
    pruningCenteredWeight (Fin.cons false w) = pruningCenteredWeight w - 1 := by
  simp only [pruningCenteredWeight, wordWeight_cons, Bool.false_eq_true, ite_false, zero_add,
    Nat.cast_succ]
  ring

private theorem pruningCenteredWeight_cons_right {m : ℕ} (w : Word m) :
    pruningCenteredWeight (Fin.cons true w) = pruningCenteredWeight w + 1 := by
  simp only [pruningCenteredWeight, wordWeight_cons, ite_true, Nat.cast_add,
    Nat.cast_succ]
  ring

private theorem pruningCenteredWeight_square_sum (m : ℕ) :
    (∑ w : Word m, pruningCenteredWeight w ^ 2) = (m : ℝ) * 2 ^ m := by
  induction m with
  | zero => simp [pruningCenteredWeight, wordWeight]
  | succ m ih =>
    rw [← (headWords m).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have h (w : Word m) :
        pruningCenteredWeight (Fin.cons true w) ^ 2 +
          pruningCenteredWeight (Fin.cons false w) ^ 2 = 2 * pruningCenteredWeight w ^ 2 + 2 := by
      rw [pruningCenteredWeight_cons_left, pruningCenteredWeight_cons_right]
      ring
    change (∑ w : Word m, (pruningCenteredWeight (Fin.cons true w) ^ 2 +
      pruningCenteredWeight (Fin.cons false w) ^ 2)) = _
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, pow_succ]
    ring

theorem pruningCenteredWeight_expect_abs_le (m : ℕ) :
    (𝔼 w : Word m, |pruningCenteredWeight w|) ≤ Real.sqrt m := by
  have h : (𝔼 w : Word m, pruningCenteredWeight w ^ 2) = m := by
    rw [pruningWord_expect_eq_sum, pruningCenteredWeight_square_sum]
    field_simp
  have hCS := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset (Word m))
    (fun w => |pruningCenteredWeight w|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const, h] at hCS
  exact Real.le_sqrt_of_sq_le hCS

/-- Gate deficit in units of the blocklength. -/
noncomputable def reedMullerPruningDeficit (m r : ℕ) : ℝ :=
  (m : ℝ) - ((PrunedCircuit.compile m (reedMullerPruningPredicate (r : ℤ))).gates : ℝ) / 2 ^ m

theorem reedMullerPruningDeficit_eq_expect {m r : ℕ} (hr : r ≤ m) :
    reedMullerPruningDeficit m r + 1 =
      𝔼 w : Word m, |pruningCenteredWeight w - (2 * (r : ℝ) + 1 - m)| := by
  have h := reedMullerPruning_exact_gates m r (by omega) (by exact_mod_cast hr)
  have h' : ((PrunedCircuit.compile m (reedMullerPruningPredicate (r : ℤ))).gates : ℝ) +
      (∑ w : Word m, |2 * (wordWeight w : ℝ) - (2 * (r : ℝ) + 1)|) =
      ((m : ℝ) + 1) * 2 ^ m := by
    exact_mod_cast h
  rw [pruningWord_expect_eq_sum]
  have hs (w : Word m) :
      pruningCenteredWeight w - (2 * (r : ℝ) + 1 - m) = 2 * (wordWeight w : ℝ) - (2 * r + 1) := by
    unfold pruningCenteredWeight
    ring
  simp_rw [hs]
  unfold reedMullerPruningDeficit
  apply (eq_div_iff (by positivity : (2 : ℝ) ^ m ≠ 0)).mpr
  field_simp
  linarith

theorem reedMullerPruningDeficit_upper {m r : ℕ} (hr : r ≤ m) :
    reedMullerPruningDeficit m r + 1 ≤ Real.sqrt m + |2 * (r : ℝ) + 1 - m| := by
  rw [reedMullerPruningDeficit_eq_expect hr]
  calc
    _ ≤ (𝔼 w : Word m, (|pruningCenteredWeight w| + |2 * (r : ℝ) + 1 - m|)) :=
      Finset.expect_le_expect (s := (univ : Finset (Word m))) (fun w _ => by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (pruningCenteredWeight w) (-(2 * (r : ℝ) + 1 - m)))
    _ = (𝔼 w : Word m, |pruningCenteredWeight w|) + |2 * (r : ℝ) + 1 - m| := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
    _ ≤ _ := add_le_add (pruningCenteredWeight_expect_abs_le m) le_rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
