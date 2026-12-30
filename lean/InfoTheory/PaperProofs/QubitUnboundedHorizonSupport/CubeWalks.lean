import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Cube

/-!
# Walk sums through a fixed vertex in every placement

The vertex weights of the log-determinant bound use closed walks through a fixed vertex
in several positions. Each kernel walk sum factors over coordinates, and each off-diagonal
walk sum is at most `r⁴` times the kernel walk sum at the reference scale `s₀`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

variable {k : ℕ}

/-! ### Kernel walk sums in the placements used by the vertex weights -/

theorem kern_three_b (s : ℝ) (y : Word k) :
    ∑ x : Word k, ∑ w : Word k, kern s x y * kern s y w * kern s w x = (1 + 3 * s ^ 2) ^ k := by
  have hc : ∀ c : Bool, ∑ a, ∑ b, bitKern s a c * bitKern s c b * bitKern s b a =
      1 + 3 * s ^ 2 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ x : Word k, ∑ w : Word k, ∏ i, (bitKern s (x i) (y i) * bitKern s (y i) (w i) *
        bitKern s (w i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, ∑ b, bitKern s a (y i) * bitKern s (y i) b * bitKern s b a := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (y i))]; simp

theorem kern_four_a (s : ℝ) (x : Word k) :
    ∑ v : Word k, ∑ w : Word k, ∑ y : Word k,
      kern s x y * kern s y w * kern s w v * kern s v x = (1 + 6 * s ^ 2 + s ^ 4) ^ k := by
  have hc : ∀ c : Bool, ∑ e, ∑ b, ∑ a, bitKern s c a * bitKern s a b * bitKern s b e *
      bitKern s e c = 1 + 6 * s ^ 2 + s ^ 4 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ v : Word k, ∑ w : Word k, ∑ y : Word k, ∏ i, (bitKern s (x i) (y i) *
        bitKern s (y i) (w i) * bitKern s (w i) (v i) * bitKern s (v i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ e, ∑ b, ∑ a, bitKern s (x i) a * bitKern s a b * bitKern s b e *
        bitKern s e (x i) := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (x i))]; simp

theorem kern_four_b (s : ℝ) (v : Word k) :
    ∑ x : Word k, ∑ w : Word k, ∑ y : Word k,
      kern s x y * kern s y w * kern s w v * kern s v x = (1 + 6 * s ^ 2 + s ^ 4) ^ k := by
  have hc : ∀ c : Bool, ∑ e, ∑ b, ∑ a, bitKern s e a * bitKern s a b * bitKern s b c *
      bitKern s c e = 1 + 6 * s ^ 2 + s ^ 4 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ x : Word k, ∑ w : Word k, ∑ y : Word k, ∏ i, (bitKern s (x i) (y i) *
        bitKern s (y i) (w i) * bitKern s (w i) (v i) * bitKern s (v i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ e, ∑ b, ∑ a, bitKern s e a * bitKern s a b * bitKern s b (v i) *
        bitKern s (v i) e := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (v i))]; simp

theorem kern_five_a (s : ℝ) (v : Word k) :
    ∑ x : Word k, ∑ u : Word k, ∑ w : Word k, ∑ y : Word k,
      kern s x y * kern s y w * kern s w v * kern s v u * kern s u x =
      (1 + 10 * s ^ 2 + 5 * s ^ 4) ^ k := by
  have hc : ∀ c : Bool, ∑ e, ∑ g, ∑ b, ∑ a, bitKern s e a * bitKern s a b * bitKern s b c *
      bitKern s c g * bitKern s g e = 1 + 10 * s ^ 2 + 5 * s ^ 4 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ x : Word k, ∑ u : Word k, ∑ w : Word k, ∑ y : Word k, ∏ i,
        (bitKern s (x i) (y i) * bitKern s (y i) (w i) * bitKern s (w i) (v i) *
          bitKern s (v i) (u i) * bitKern s (u i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ e, ∑ g, ∑ b, ∑ a, bitKern s e a * bitKern s a b * bitKern s b (v i) *
        bitKern s (v i) g * bitKern s g e := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (v i))]; simp

theorem kern_five_b (s : ℝ) (w : Word k) :
    ∑ x : Word k, ∑ u : Word k, ∑ v : Word k, ∑ y : Word k,
      kern s x y * kern s y w * kern s w v * kern s v u * kern s u x =
      (1 + 10 * s ^ 2 + 5 * s ^ 4) ^ k := by
  have hc : ∀ c : Bool, ∑ e, ∑ g, ∑ b, ∑ a, bitKern s e a * bitKern s a c * bitKern s c b *
      bitKern s b g * bitKern s g e = 1 + 10 * s ^ 2 + 5 * s ^ 4 := by
    intro c; cases c <;> simp [bitKern, Fintype.sum_bool] <;> ring
  calc _ = ∑ x : Word k, ∑ u : Word k, ∑ v : Word k, ∑ y : Word k, ∏ i,
        (bitKern s (x i) (y i) * bitKern s (y i) (w i) * bitKern s (w i) (v i) *
          bitKern s (v i) (u i) * bitKern s (u i) (x i)) := by
        simp_rw [kern_eq_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ e, ∑ g, ∑ b, ∑ a, bitKern s e a * bitKern s a (w i) * bitKern s (w i) b *
        bitKern s b g * bitKern s g e := by
        simp_rw [Fintype.prod_sum]
    _ = _ := by rw [Finset.prod_congr rfl (fun i _ => hc (w i))]; simp

/-! ### Off-diagonal walk sums: the `r⁴` scaling -/

variable {r s₀ : ℝ}

theorem walk3a_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (x : Word k) :
    ∑ y : Word k, ∑ w : Word k, offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w x ≤
      r ^ 4 * (1 + 3 * s₀ ^ 2) ^ k := by
  rw [← sum_three_cycle, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => three_cycle_term_le hr hr1 hs₀ x y w

theorem walk3b_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (y : Word k) :
    ∑ x : Word k, ∑ w : Word k, offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w x ≤
      r ^ 4 * (1 + 3 * s₀ ^ 2) ^ k := by
  rw [← kern_three_b, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => three_cycle_term_le hr hr1 hs₀ x y w

theorem walk4a_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (x : Word k) :
    ∑ v : Word k, ∑ w : Word k, ∑ y : Word k, offk (r * s₀) x y * offk (r * s₀) y w *
      offk (r * s₀) w v * offk (r * s₀) v x ≤ r ^ 4 * (1 + 6 * s₀ ^ 2 + s₀ ^ 4) ^ k := by
  rw [← kern_four_a, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => four_cycle_term_le hr hr1 hs₀ x y w v

theorem walk4b_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (v : Word k) :
    ∑ x : Word k, ∑ w : Word k, ∑ y : Word k, offk (r * s₀) x y * offk (r * s₀) y w *
      offk (r * s₀) w v * offk (r * s₀) v x ≤ r ^ 4 * (1 + 6 * s₀ ^ 2 + s₀ ^ 4) ^ k := by
  rw [← kern_four_b, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => four_cycle_term_le hr hr1 hs₀ x y w v

/-- The kernel step `δ + J` equals `K`. -/
theorem delta_add_offk (s : ℝ) (u x : Word k) :
    (if u = x then (1 : ℝ) else 0) + offk s u x = kern s u x := by
  by_cases h : u = x
  · subst h; simp [offk, kern_self]
  · simp [offk, h]

private theorem five_term_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (x u v w y : Word k) :
    offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w v * offk (r * s₀) v u *
      ((if u = x then (1 : ℝ) else 0) + offk (r * s₀) u x) ≤
      r ^ 4 * (kern s₀ x y * kern s₀ y w * kern s₀ w v * kern s₀ v u * kern s₀ u x) := by
  rw [delta_add_offk]
  have h := five_cycle_term_le hr hr1 hs₀ y w v u x
  have e1 : offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w v * offk (r * s₀) v u *
      kern (r * s₀) u x = offk (r * s₀) y w * offk (r * s₀) w v * offk (r * s₀) v u *
      kern (r * s₀) u x * offk (r * s₀) x y := by ring
  have e2 : kern s₀ x y * kern s₀ y w * kern s₀ w v * kern s₀ v u * kern s₀ u x =
      kern s₀ y w * kern s₀ w v * kern s₀ v u * kern s₀ u x * kern s₀ x y := by ring
  rw [e1, e2]; exact h

theorem walk5a_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (v : Word k) :
    ∑ x : Word k, ∑ u : Word k, ∑ w : Word k, ∑ y : Word k,
      offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w v * offk (r * s₀) v u *
        ((if u = x then (1 : ℝ) else 0) + offk (r * s₀) u x) ≤
      r ^ 4 * (1 + 10 * s₀ ^ 2 + 5 * s₀ ^ 4) ^ k := by
  rw [← kern_five_a, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => five_term_le hr hr1 hs₀ x u v w y

theorem walk5b_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (w : Word k) :
    ∑ x : Word k, ∑ u : Word k, ∑ v : Word k, ∑ y : Word k,
      offk (r * s₀) x y * offk (r * s₀) y w * offk (r * s₀) w v * offk (r * s₀) v u *
        ((if u = x then (1 : ℝ) else 0) + offk (r * s₀) u x) ≤
      r ^ 4 * (1 + 10 * s₀ ^ 2 + 5 * s₀ ^ 4) ^ k := by
  rw [← kern_five_b, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => five_term_le hr hr1 hs₀ x u v w y

/-- Pairs at Hamming distance at least two. -/
theorem far_sum_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs₀ : 0 ≤ s₀) (x : Word k) :
    ∑ y : Word k, (if hammingDist x y = 1 then 0 else offk (r * s₀) x y ^ 2) ≤
      r ^ 4 * (1 + s₀ ^ 2) ^ k := by
  rw [← sum_kern_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hk : 0 ≤ kern (s₀ ^ 2) x y := kern_nonneg (sq_nonneg _) x y
  by_cases h1 : hammingDist x y = 1
  · simp only [h1, if_true]; positivity
  by_cases h0 : x = y
  · simp only [h1, if_false, offk_of_eq h0]; simp; positivity
  simp only [h1, if_false, offk_of_ne h0]
  have h2 : 2 ≤ hammingDist x y := by
    have := Nat.one_le_iff_ne_zero.mpr (fun h => h0 (hammingDist_eq_zero.mp h)); omega
  have := far_pair_term_le hr hr1 hs₀ h2
  simp only [kern] at this ⊢
  calc ((r * s₀) ^ hammingDist x y) ^ 2 = ((r * s₀) ^ 2) ^ hammingDist x y := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := this

end InfoTheory.PaperProofs.QubitUnboundedHorizon
