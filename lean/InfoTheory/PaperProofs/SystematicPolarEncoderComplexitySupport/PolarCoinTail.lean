import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit
import InfoTheory.Core.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite uniform-count proof of the quarter-tail estimate for fair polar choices. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Number of plus steps in a polar word. -/
def plusCount {n : ℕ} (w : Word n) : ℕ := ∑ i, if w i then 1 else 0

theorem plusCount_cons {n : ℕ} (b : Bool) (w : Word n) :
    plusCount (Fin.cons b w) = (if b then 1 else 0) + plusCount w := by
  unfold plusCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem plusCount_eq_list_count {n : ℕ} (w : Word n) : plusCount w = (List.ofFn w).count true := by
  induction n with
  | zero => simp [plusCount]
  | succ n ih =>
    obtain ⟨⟨b, u⟩, rfl⟩ := (headWords n).surjective w
    change plusCount (Fin.cons b u) = (List.ofFn (Fin.cons b u)).count true
    rw [List.ofFn_cons, plusCount_cons, ih u]
    cases b <;> simp [Nat.add_comm]

theorem plusCount_moment (r : ℝ) (n : ℕ) :
    (∑ w : Word n, r ^ plusCount w) = (1 + r) ^ n := by
  induction n with
  | zero => simp [plusCount]
  | succ n ih =>
    rw [← (headWords n).sum_comp, Fintype.sum_prod_type]
    simp only [headWords, Fin.consEquiv_apply, plusCount_cons, Fintype.sum_bool, Bool.false_eq_true,
      ite_false, ite_true, pow_add]
    simp only [← Finset.mul_sum, ih, pow_succ]
    ring

private theorem coinTail_factor : Real.exp (Real.log 3 / 4) * (2 / 3) ≤ Real.exp (-(1 / 8)) := by
  have hleft : Real.exp (Real.log 3 / 4) ≤ (33 / 25 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (Real.log 3 / 4) = Real.log 3 by push_cast; ring,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hright : (22 / 25 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (8 : ℕ) ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-(1 / 8)) = -1 by norm_num, Real.exp_neg]
    rw [← one_div]
    apply (le_div_iff₀ (Real.exp_pos 1)).2
    calc
      (22 / 25 : ℝ) ^ 8 * Real.exp 1 ≤ (22 / 25 : ℝ) ^ 8 * (11 / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_one_lt_d9.le.trans (by norm_num)) (by positivity)
      _ ≤ 1 := by norm_num
  exact (mul_le_mul_of_nonneg_right hleft (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
    (by norm_num at hright ⊢; exact hright)

/-- At most `exp (-n/8)` of the uniform polar words have at most a quarter plus steps. -/
theorem plusCount_quarter_tail (n : ℕ) :
    ((Finset.univ.filter fun w : Word n => 4 * plusCount w ≤ n).card : ℝ) / 2 ^ n ≤
      Real.exp (-(n : ℝ) / 8) := by
  classical
  let t := Real.exp (Real.log 3 / 4)
  have hpoint (w : Word n) : (if 4 * plusCount w ≤ n then (1 : ℝ) else 0) ≤
      t ^ n * (1 / 3 : ℝ) ^ plusCount w := by
    split_ifs with hw
    · have ht : (1 / 3 : ℝ) = Real.exp (-Real.log 3) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
      rw [ht, show t = Real.exp (Real.log 3 / 4) from rfl, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hw' : (4 : ℝ) * (plusCount w : ℝ) ≤ n := by exact_mod_cast hw
      have hp := mul_nonneg (sub_nonneg.mpr hw') (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
      nlinarith only [hp]
    · positivity
  have hc : ((Finset.univ.filter fun w : Word n => 4 * plusCount w ≤ n).card : ℝ) =
      ∑ w : Word n, if 4 * plusCount w ≤ n then (1 : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  calc
    _ ≤ (t ^ n * (1 + (1 / 3 : ℝ)) ^ n) / 2 ^ n := by
      rw [hc, ← plusCount_moment, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpoint w) (by positivity)
    _ = (t * (2 / 3)) ^ n := by
      rw [← mul_pow, ← div_pow]
      congr 1
      ring
    _ ≤ (Real.exp (-(1 / 8))) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by norm_num)) coinTail_factor _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The stated second-stage choice bounds the favorable-step failure fraction. -/
theorem plusCount_log_tail (n : ℕ) {m M : ℝ} (hm : 2 ≤ m) (hM : m + 2 ≤ M)
    (hn : 12 * InfoTheory.log2 (2 * M) ≤ n) :
    ((Finset.univ.filter fun w : Word n => (plusCount w : ℝ) ≤ InfoTheory.log2 M).card : ℝ) /
        2 ^ n ≤ 1 / (4 * m ^ 2) := by
  classical
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hmono := Real.log_le_log hM0 (show M ≤ 2 * M by linarith)
  have hlognonneg : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hsmall : 4 * InfoTheory.log2 M ≤ n := by
    unfold InfoTheory.log2 at hn ⊢
    have h₁ := div_le_div_of_nonneg_right hmono hlog₂.le
    have h₂ := div_nonneg hlognonneg hlog₂.le
    linarith only [hn, h₁, h₂]
  have hsub : (Finset.univ.filter fun w : Word n => (plusCount w : ℝ) ≤ InfoTheory.log2 M) ⊆
      (Finset.univ.filter fun w : Word n => 4 * plusCount w ≤ n) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hw' := (Finset.mem_filter.mp hw).2
    exact_mod_cast (show (4 : ℝ) * plusCount w ≤ n by linarith only [hw', hsmall])
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (show (0 : ℝ) ≤ 2 ^ n by positivity)).trans ((plusCount_quarter_tail n).trans ?_)
  have hlog_m := Real.log_le_log (show 0 < 2 * m by positivity) (show 2 * m ≤ 2 * M by linarith)
  have hlog₂_ub : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hn' : 12 * Real.log (2 * M) ≤ n * Real.log 2 := by
    unfold InfoTheory.log2 at hn
    rw [← mul_div_assoc] at hn
    exact (div_le_iff₀ hlog₂).1 hn
  have hexp : -(n : ℝ) / 8 ≤ -2 * Real.log (2 * m) := by
    nlinarith only [hn', hlog_m, mul_le_mul_of_nonneg_left hlog₂_ub (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ Real.exp (-2 * Real.log (2 * m)) := Real.exp_le_exp.mpr hexp
    _ = _ := by
      rw [show -2 * Real.log (2 * m) = -((2 : ℕ) * Real.log (2 * m)) by norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 2 * m), one_div]
      ring_nf

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
