import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two-sided decay of sums of exponential DST rewards

The weighted summability estimate on the path expansion implies the
exponential decay needed for the Markov renewal theorem.
-/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem scaled_exp_neg_le_inverse_sqrt {t : ℝ} (ht : 0 < t) :
    t * Real.exp (-t) ≤ 4 / Real.sqrt t := by
  have h : t * Real.sqrt t ≤ 4 * Real.exp t := by
    by_cases hsmall : t ≤ 1
    · have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr hsmall
      have hm := mul_le_mul hsmall hs (Real.sqrt_nonneg t) (by norm_num : (0 : ℝ) ≤ 1)
      have he : 1 ≤ Real.exp t := Real.one_le_exp ht.le
      linarith
    · have hs : Real.sqrt t ≤ t := Real.sqrt_le_self_iff.mpr (Or.inr (le_of_not_ge hsmall))
      have hhalf : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) hhalf 2
      rw [pow_two (Real.exp (t / 2)), ← Real.exp_add, add_halves] at hsq
      have hm := mul_le_mul_of_nonneg_left hs ht.le
      nlinarith
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr
  rw [Real.exp_neg, mul_right_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos t)).mpr h

private theorem sqrt_exp_eq_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [← Real.sqrt_mul_self (Real.exp_pos (x / 2)).le, ← Real.exp_add, add_halves]

/-- An absolutely summable mixture of reward atoms with summable inverse
square-root-weighted coefficients has two-sided exponential decay. -/
theorem continuous_and_exp_decay_reward_series {ι : Type*}
    (r w : ι → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (hw : Summable (fun i => |w i| / Real.sqrt (r i))) :
    let f := fun x : ℝ => ∑' i, w i * (r i * Real.exp x * Real.exp (-(r i * Real.exp x)))
    Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * Real.exp (-|x| / 2) := by
  have hplain : Summable (fun i => |w i|) :=
    hw.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (hr i))).mpr
      simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (hr1 i)) (abs_nonneg (w i)))
  let A : ℝ := ∑' i, |w i|
  let B : ℝ := ∑' i, |w i| / Real.sqrt (r i)
  have hA : 0 ≤ A := tsum_nonneg fun i => abs_nonneg (w i)
  have hB : 0 ≤ B := tsum_nonneg fun i => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hAtom (i : ι) (x : ℝ) :
      |w i * (r i * Real.exp x * Real.exp (-(r i * Real.exp x)))| =
        |w i| * (r i * Real.exp x * Real.exp (-(r i * Real.exp x))) := by
    have hnonneg : 0 ≤ r i * Real.exp x * Real.exp (-(r i * Real.exp x)) :=
      mul_nonneg (mul_nonneg (hr i).le (Real.exp_pos x).le) (Real.exp_pos _).le
    rw [abs_mul, abs_of_nonneg hnonneg]
  refine ⟨?_, max A (4 * B), hA.trans (le_max_left _ _), ?_⟩
  · refine continuous_tsum (fun i => by fun_prop) hplain fun i x => ?_
    rw [Real.norm_eq_abs, hAtom]
    have ht : 0 < r i * Real.exp x := mul_pos (hr i) (Real.exp_pos x)
    have h : r i * Real.exp x ≤ Real.exp (r i * Real.exp x) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    calc
      _ ≤ |w i| * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr h) (abs_nonneg _)
      _ = _ := mul_one _
  · intro x
    rw [← Real.norm_eq_abs]
    by_cases hx : x ≤ 0
    · have hsum := (hplain.mul_right (Real.exp (-|x| / 2))).hasSum
      refine (tsum_of_norm_bounded hsum fun i => ?_).trans ?_
      · rw [Real.norm_eq_abs, hAtom]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          _ ≤ r i * Real.exp x * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hr i).le (Real.exp_pos x).le)))
            (mul_nonneg (hr i).le (Real.exp_pos x).le)
          _ ≤ Real.exp x := by
            simpa using mul_le_mul_of_nonneg_right (hr1 i) (Real.exp_pos x).le
          _ ≤ _ := Real.exp_le_exp.mpr (by rw [abs_of_nonpos hx, neg_neg]; linarith)
      · rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hx' : 0 ≤ x := le_of_not_ge hx
      have hsum := (hw.mul_right (4 * Real.exp (-|x| / 2))).hasSum
      refine (tsum_of_norm_bounded hsum fun i => ?_).trans ?_
      · rw [Real.norm_eq_abs, hAtom]
        have hi : 0 < r i * Real.exp x := mul_pos (hr i) (Real.exp_pos x)
        calc
          _ ≤ |w i| * (4 / Real.sqrt (r i * Real.exp x)) :=
            mul_le_mul_of_nonneg_left (scaled_exp_neg_le_inverse_sqrt hi) (abs_nonneg _)
          _ = _ := by
            rw [Real.sqrt_mul (hr i).le, sqrt_exp_eq_exp_half, abs_of_nonneg hx',
              neg_div, Real.exp_neg]
            ring
      · rw [tsum_mul_right, ← mul_assoc, mul_comm B 4]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end InfoTheory.PaperProofs.MarkovLz78Oscillations
