import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Closed-walk sums for the dephasing kernel on the binary cube

`kern s x y = s ^ d_H(x,y)` is the dephasing kernel `K` and `offk s` is `J = K - I`.
Sums over closed walks factor over coordinates. The walk sums that enter the
fourth-order remainder of the log-determinant expansion contain only terms of total
Hamming length at least four, which gives the uniform `z²` scaling.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

/-- Binary words of length `k`. -/
abbrev Word (k : ℕ) := Fin k → Bool

variable {k : ℕ}

/-- The kernel `K_{xy} = s^{d_H(x,y)}`. -/
noncomputable def kern (s : ℝ) (x y : Word k) : ℝ := s ^ hammingDist x y

/-- The off-diagonal part `J = K - I`. -/
noncomputable def offk (s : ℝ) (x y : Word k) : ℝ := if x = y then 0 else kern s x y

/-- The candidate inverse kernel `(-s)^{d_H(x,y)}`. -/
noncomputable def kernInv (s : ℝ) (x y : Word k) : ℝ := (-s) ^ hammingDist x y

/-- One-coordinate factor of the kernel. -/
noncomputable def bitKern (s : ℝ) (a b : Bool) : ℝ := if a = b then 1 else s

theorem pow_hamming_eq_prod (s : ℝ) (x y : Word k) :
    s ^ hammingDist x y = ∏ i, bitKern s (x i) (y i) := by
  classical
  simp only [bitKern]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

theorem kern_eq_prod (s : ℝ) (x y : Word k) : kern s x y = ∏ i, bitKern s (x i) (y i) :=
  pow_hamming_eq_prod s x y

theorem kern_comm (s : ℝ) (x y : Word k) : kern s x y = kern s y x := by
  rw [kern, kern, hammingDist_comm]

theorem offk_comm (s : ℝ) (x y : Word k) : offk s x y = offk s y x := by
  simp only [offk, kern_comm s x y, eq_comm]

theorem kern_self (s : ℝ) (x : Word k) : kern s x x = 1 := by simp [kern]

theorem offk_of_eq {s : ℝ} {x y : Word k} (h : x = y) : offk s x y = 0 := if_pos h

theorem offk_of_ne {s : ℝ} {x y : Word k} (h : x ≠ y) : offk s x y = kern s x y := if_neg h

theorem kern_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : Word k) : 0 ≤ kern s x y :=
  pow_nonneg hs _

theorem offk_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : Word k) : 0 ≤ offk s x y := by
  unfold offk; split_ifs <;> simp [kern_nonneg hs]

theorem offk_le_kern {s : ℝ} (hs : 0 ≤ s) (x y : Word k) : offk s x y ≤ kern s x y := by
  unfold offk; split_ifs <;> simp [kern_nonneg hs]

/-- Sums over a word factor over coordinates. -/
theorem sum_word_prod (F : Fin k → Bool → ℝ) :
    ∑ y : Word k, ∏ i, F i (y i) = ∏ i, ∑ a, F i a :=
  (Fintype.prod_sum F).symm

/-! ### Coordinatewise walk sums -/

theorem sum_three_cycle (s : ℝ) (x : Word k) :
    ∑ y : Word k, ∑ w : Word k, kern s x y * kern s y w * kern s w x = (1 + 3 * s ^ 2) ^ k := by
  have hc : ∀ c : Bool, ∑ a, ∑ b, bitKern s c a * bitKern s a b * bitKern s b c =
      1 + 3 * s ^ 2 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ y : Word k, ∑ w : Word k, ∏ i, (bitKern s (x i) (y i) * bitKern s (y i) (w i) *
        bitKern s (w i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, ∑ b, bitKern s (x i) a * bitKern s a b * bitKern s b (x i) := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (x i))]; simp

theorem sum_four_cycle (s : ℝ) (x : Word k) :
    ∑ y : Word k, ∑ w : Word k, ∑ v : Word k,
      kern s x y * kern s y w * kern s w v * kern s v x =
      (1 + 6 * s ^ 2 + s ^ 4) ^ k := by
  have hc : ∀ c : Bool, ∑ a, ∑ b, ∑ e, bitKern s c a * bitKern s a b * bitKern s b e *
      bitKern s e c = 1 + 6 * s ^ 2 + s ^ 4 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ y : Word k, ∑ w : Word k, ∑ v : Word k, ∏ i, (bitKern s (x i) (y i) *
        bitKern s (y i) (w i) * bitKern s (w i) (v i) * bitKern s (v i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, ∑ b, ∑ e, bitKern s (x i) a * bitKern s a b * bitKern s b e *
        bitKern s e (x i) := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (x i))]; simp

theorem sum_five_cycle (s : ℝ) (x : Word k) :
    ∑ y : Word k, ∑ w : Word k, ∑ v : Word k, ∑ u : Word k,
      kern s x y * kern s y w * kern s w v * kern s v u * kern s u x =
      (1 + 10 * s ^ 2 + 5 * s ^ 4) ^ k := by
  have hc : ∀ c : Bool, ∑ a, ∑ b, ∑ e, ∑ g, bitKern s c a * bitKern s a b * bitKern s b e *
      bitKern s e g * bitKern s g c = 1 + 10 * s ^ 2 + 5 * s ^ 4 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ y : Word k, ∑ w : Word k, ∑ v : Word k, ∑ u : Word k, ∏ i, (bitKern s (x i) (y i) *
        bitKern s (y i) (w i) * bitKern s (w i) (v i) * bitKern s (v i) (u i) *
        bitKern s (u i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, ∑ b, ∑ e, ∑ g, bitKern s (x i) a * bitKern s a b * bitKern s b e *
        bitKern s e g * bitKern s g (x i) := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (x i))]; simp

theorem sum_kern_sq (s : ℝ) (x : Word k) :
    ∑ y : Word k, kern s x y = (1 + s) ^ k := by
  simp_rw [kern_eq_prod]
  rw [sum_word_prod (fun i a => bitKern s (x i) a)]
  rw [show (1 + s) ^ k = ∏ _i : Fin k, (1 + s) by simp]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp [bitKern, Fintype.sum_bool] <;> ring

/-- `K · K_inv = (1 - s²)^k I`. -/
theorem sum_kern_mul_kernInv (s : ℝ) (x w : Word k) :
    ∑ y : Word k, kern s x y * kernInv s y w = if x = w then (1 - s ^ 2) ^ k else 0 := by
  simp_rw [kern_eq_prod, kernInv, pow_hamming_eq_prod, ← Finset.prod_mul_distrib]
  rw [sum_word_prod (fun i a => bitKern s (x i) a * bitKern (-s) a (w i))]
  have hcoord (i : Fin k) : ∑ a, bitKern s (x i) a * bitKern (-s) a (w i) =
      if x i = w i then 1 - s ^ 2 else 0 := by
    cases hx : x i <;> cases hw : w i <;> simp [bitKern, Fintype.sum_bool] <;> ring
  simp_rw [hcoord]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ w i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem abs_kernInv (s : ℝ) (x y : Word k) : |kernInv s x y| = |kern s x y| := by
  simp [kernInv, kern, abs_pow]

/-! ### Parity of closed walks -/

private noncomputable def bitSign (b : Bool) : ℤ := if b then -1 else 1

private theorem neg_one_pow_hamming (x y : Word k) :
    (-1 : ℤ) ^ hammingDist x y = (∏ i, bitSign (x i)) * ∏ i, bitSign (y i) := by
  rw [show ((-1 : ℤ)) ^ hammingDist x y = ∏ i, (if x i = y i then 1 else -1) by
    classical
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; rfl]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [bitSign]

theorem even_three_cycle (x y w : Word k) :
    Even (hammingDist x y + hammingDist y w + hammingDist w x) := by
  rw [← neg_one_pow_eq_one_iff_even (show (-1 : ℤ) ≠ 1 by decide), pow_add, pow_add,
    neg_one_pow_hamming, neg_one_pow_hamming, neg_one_pow_hamming]
  have hsq (v : Word k) : (∏ i, bitSign (v i)) * (∏ i, bitSign (v i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases v i <;> simp [bitSign]
  calc _ = ((∏ i, bitSign (x i)) * (∏ i, bitSign (x i))) *
        ((∏ i, bitSign (y i)) * (∏ i, bitSign (y i))) *
        ((∏ i, bitSign (w i)) * (∏ i, bitSign (w i))) := by ring
    _ = 1 := by rw [hsq, hsq, hsq]; ring

/-! ### Fourth-order scaling of walk sums -/

theorem pow_le_ratio_four {r s₀ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) {N : ℕ}
    (hN : 4 ≤ N) : (r * s₀) ^ N ≤ r ^ 4 * s₀ ^ N := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 hN) (pow_nonneg hs₀ _)

private theorem hamming_pos {x y : Word k} (h : x ≠ y) : 1 ≤ hammingDist x y :=
  Nat.one_le_iff_ne_zero.mpr (fun h0 => h (hammingDist_eq_zero.mp h0))

theorem three_cycle_term_le {r s₀ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀)
    (x y w : Word k) :
    offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w x ≤
      r ^ 4 * (kern s₀ x y * kern s₀ y w * kern s₀ w x) := by
  have hk := mul_nonneg (mul_nonneg (kern_nonneg hs₀ x y) (kern_nonneg hs₀ y w))
    (kern_nonneg hs₀ w x)
  by_cases h1 : x = y
  · rw [offk_of_eq h1]; simp only [zero_mul]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h2 : y = w
  · rw [offk_of_eq h2]; simp only [zero_mul, mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h3 : w = x
  · rw [offk_of_eq h3]; simp only [mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  rw [offk_of_ne h1, offk_of_ne h2, offk_of_ne h3]
  have hev := even_three_cycle x y w
  have h3' : 3 ≤ hammingDist x y + hammingDist y w + hammingDist w x := by
    have := hamming_pos h1; have := hamming_pos h2; have := hamming_pos h3; omega
  have h4 : 4 ≤ hammingDist x y + hammingDist y w + hammingDist w x := by
    obtain ⟨m, hm⟩ := hev; omega
  simp only [kern, ← pow_add]
  exact pow_le_ratio_four hr hr1 hs₀ h4

theorem four_cycle_term_le {r s₀ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀)
    (x y w v : Word k) :
    offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w v * offk (r * s₀) v x ≤
      r ^ 4 * (kern s₀ x y * kern s₀ y w * kern s₀ w v * kern s₀ v x) := by
  have hk := mul_nonneg (mul_nonneg (mul_nonneg (kern_nonneg hs₀ x y) (kern_nonneg hs₀ y w))
    (kern_nonneg hs₀ w v)) (kern_nonneg hs₀ v x)
  by_cases h1 : x = y
  · rw [offk_of_eq h1]; simp only [zero_mul]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h2 : y = w
  · rw [offk_of_eq h2]; simp only [zero_mul, mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h3 : w = v
  · rw [offk_of_eq h3]; simp only [zero_mul, mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h4 : v = x
  · rw [offk_of_eq h4]; simp only [mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  rw [offk_of_ne h1, offk_of_ne h2, offk_of_ne h3, offk_of_ne h4]
  have h4' : 4 ≤ hammingDist x y + hammingDist y w + hammingDist w v + hammingDist v x := by
    have := hamming_pos h1; have := hamming_pos h2; have := hamming_pos h3
    have := hamming_pos h4; omega
  simp only [kern, ← pow_add]
  exact pow_le_ratio_four hr hr1 hs₀ h4'

/-- Five-step closed walks with one unrestricted kernel step. The position of the
kernel step is arbitrary. -/
theorem five_cycle_term_le {r s₀ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀)
    (a b c e g : Word k) :
    offk (r * s₀) a b * offk (r * s₀) b c * offk (r * s₀) c e * kern (r * s₀) e g *
        offk (r * s₀) g a ≤
      r ^ 4 * (kern s₀ a b * kern s₀ b c * kern s₀ c e * kern s₀ e g * kern s₀ g a) := by
  have hk := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (kern_nonneg hs₀ a b)
    (kern_nonneg hs₀ b c)) (kern_nonneg hs₀ c e)) (kern_nonneg hs₀ e g)) (kern_nonneg hs₀ g a)
  by_cases h1 : a = b
  · rw [offk_of_eq h1]; simp only [zero_mul]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h2 : b = c
  · rw [offk_of_eq h2]; simp only [zero_mul, mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h3 : c = e
  · rw [offk_of_eq h3]; simp only [zero_mul, mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  by_cases h4 : g = a
  · rw [offk_of_eq h4]; simp only [mul_zero]; exact mul_nonneg (pow_nonneg hr 4) hk
  rw [offk_of_ne h1, offk_of_ne h2, offk_of_ne h3, offk_of_ne h4]
  have h4' : 4 ≤ hammingDist a b + hammingDist b c + hammingDist c e + hammingDist e g +
      hammingDist g a := by
    have := hamming_pos h1; have := hamming_pos h2; have := hamming_pos h3
    have := hamming_pos h4; omega
  simp only [kern, ← pow_add]
  exact pow_le_ratio_four hr hr1 hs₀ h4'

/-- Pairs at Hamming distance at least two. -/
theorem far_pair_term_le {r s₀ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀)
    {x y : Word k} (h : 2 ≤ hammingDist x y) :
    kern ((r * s₀) ^ 2) x y ≤ r ^ 4 * kern (s₀ ^ 2) x y := by
  simp only [kern, ← pow_mul]
  rw [show (r * s₀) ^ (2 * hammingDist x y) = (r * s₀) ^ (2 * hammingDist x y) from rfl]
  exact pow_le_ratio_four hr hr1 hs₀ (by omega)

/-! ### Exponential bounds at the reference scale `s₀² = 1/k` -/

theorem pow_le_exp_of_le {P y : ℝ} (hP : 0 ≤ P) (h : P ≤ Real.exp y) (n : ℕ) :
    P ^ n ≤ Real.exp (n * y) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hP h n

end InfoTheory.PaperProofs.QubitUnboundedHorizon
