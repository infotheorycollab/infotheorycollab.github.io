import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.HypercubeData

/-!
# Lemma 3: the uniform log-determinant quadratic reduction

For `k ≥ 1` uses of `Z_p ∘ X_q` with `s = 1 - 2p ≥ 0`, `z = k s² ≤ 1/2`, and any input `ρ`,
`(S(B) - S(A)) ln 2 ≤ E z² + (s²/2) Σ_{x∼y} W(d_x,d_y)(1 - |C_{xy}|²)` with
`E = (2/3)e^{9/2} + e^8/4 + e^{25/2}/2 + 1 < 1.35 · 10^5`.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp QubitShortBlock QubitEdgePenalty Bridge

variable {k : ℕ}

/-- The constant `E` of Lemma 3. -/
noncomputable def logdetConst : ℝ :=
  2 / 3 * Real.exp (9 / 2) + Real.exp 8 / 4 + Real.exp (25 / 2) / 2 + 1

theorem exp_half_lt : Real.exp (1 / 2) < 1.64873 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem logdetConst_lt : logdetConst < 135000 := by
  have ht := exp_half_lt
  have h0 := (Real.exp_pos (1 / 2)).le
  have e9 : Real.exp (9 / 2) = Real.exp (1 / 2) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  have e8 : Real.exp 8 = Real.exp (1 / 2) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
  have e25 : Real.exp (25 / 2) = Real.exp (1 / 2) ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
  have p9 := pow_le_pow_left₀ h0 ht.le 9
  have p16 := pow_le_pow_left₀ h0 ht.le 16
  have p25 := pow_le_pow_left₀ h0 ht.le 25
  unfold logdetConst
  rw [e9, e8, e25]
  norm_num at p9 p16 p25 ⊢
  linarith

theorem logdetConst_le : logdetConst ≤ 10 ^ 6 := by linarith [logdetConst_lt]

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]; nlinarith [Real.exp_pos 1]

/-! ### Walk bounds at `s₀ = 1/√k` -/

section Walks

variable {s : ℝ} (hk : 0 < k) (hs0 : 0 ≤ s)

private theorem exp_bound {a b c : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpoly : ∀ x : ℝ, 0 ≤ x → 1 + a * x + b * x ^ 2 ≤ Real.exp (c * x)) :
    (1 + a * (1 / (k : ℝ)) + b * (1 / (k : ℝ)) ^ 2) ^ k ≤ Real.exp c := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := pow_le_exp_of_le (by positivity) (hpoly (1 / k) (by positivity)) k
  rwa [show (k : ℝ) * (c * (1 / k)) = c by field_simp] at h

include hk hs0 in
theorem vertexWeight_hypercube_le (hz : (k : ℝ) * s ^ 2 ≤ 1) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (x : Word k) :
    vertexWeight (offk s) κ x ≤
      (2 / 3 * Real.exp (9 / 2) + Real.exp 8 / 4 + Real.exp (25 / 2) / 2) * ((k : ℝ) * s ^ 2) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk := Real.sqrt_pos.2 hk'
  have hsq := Real.sq_sqrt hk'.le
  set r := s * Real.sqrt k with hr_def
  set s₀ := 1 / Real.sqrt k with hs₀_def
  have hrs : r * s₀ = s := by rw [hr_def, hs₀_def]; field_simp
  have hr : 0 ≤ r := mul_nonneg hs0 hsk.le
  have hr2 : r ^ 2 = (k : ℝ) * s ^ 2 := by rw [hr_def, mul_pow, hsq]; ring
  have hr1 : r ≤ 1 := by nlinarith
  have hs₀ : 0 ≤ s₀ := by positivity
  have hs₀2 : s₀ ^ 2 = 1 / (k : ℝ) := by rw [hs₀_def, div_pow, hsq]; ring
  have hr4 : r ^ 4 = ((k : ℝ) * s ^ 2) ^ 2 := by rw [← hr2]; ring
  have hj := offk_nonneg hs0 (k := k)
  have E3 : (1 + 3 * s₀ ^ 2) ^ k ≤ Real.exp (9 / 2) := by
    have := exp_bound (a := 3) (b := 0) (c := 9 / 2) hk (by norm_num) le_rfl fun y hy => by
      have := Real.add_one_le_exp (9 / 2 * y); nlinarith
    rw [hs₀2]; simpa using this
  have E4 : (1 + 6 * s₀ ^ 2 + s₀ ^ 4) ^ k ≤ Real.exp 8 := by
    have := exp_bound (a := 6) (b := 1) (c := 8) hk (by norm_num) (by norm_num) fun y hy => by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 8 * y by linarith); nlinarith
    rw [show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring, hs₀2]; simpa using this
  have E5 : (1 + 10 * s₀ ^ 2 + 5 * s₀ ^ 4) ^ k ≤ Real.exp (25 / 2) := by
    have := exp_bound (a := 10) (b := 5) (c := 25 / 2) hk (by norm_num) (by norm_num) fun y hy => by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 25 / 2 * y by linarith); nlinarith
    rw [show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring, hs₀2]; simpa using this
  have h3a : walk3a (offk s) x ≤ r ^ 4 * Real.exp (9 / 2) := by
    have h := walk3a_le hr hr1 hs₀ x; rw [hrs] at h
    exact h.trans (mul_le_mul_of_nonneg_left E3 (by positivity))
  have h3b : walk3b (offk s) x ≤ r ^ 4 * Real.exp (9 / 2) := by
    have h := walk3b_le hr hr1 hs₀ x; rw [hrs] at h
    exact h.trans (mul_le_mul_of_nonneg_left E3 (by positivity))
  have h4a : walk4a (offk s) x ≤ r ^ 4 * Real.exp 8 := by
    have h := walk4a_le hr hr1 hs₀ x; rw [hrs] at h
    exact h.trans (mul_le_mul_of_nonneg_left E4 (by positivity))
  have h4b : walk4b (offk s) x ≤ r ^ 4 * Real.exp 8 := by
    have h := walk4b_le hr hr1 hs₀ x; rw [hrs] at h
    exact h.trans (mul_le_mul_of_nonneg_left E4 (by positivity))
  have h5a : walk5a (offk s) x ≤ r ^ 4 * Real.exp (25 / 2) := by
    have h := walk5a_le hr hr1 hs₀ x; rw [hrs] at h
    exact h.trans (mul_le_mul_of_nonneg_left E5 (by positivity))
  have h5b : walk5b (offk s) x ≤ r ^ 4 * Real.exp (25 / 2) := by
    have h := walk5b_le hr hr1 hs₀ x; rw [hrs] at h
    exact h.trans (mul_le_mul_of_nonneg_left E5 (by positivity))
  have hdel (u v : Word k) : 0 ≤ (if u = v then (1 : ℝ) else 0) + offk s u v :=
    add_nonneg (by split_ifs <;> norm_num) (hj _ _)
  have h5a0 : 0 ≤ walk5a (offk s) x := by
    unfold walk5a
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hj _ _)
        (hj _ _)) (hj _ _)) (hj _ _)) (hdel _ _)
  have h5b0 : 0 ≤ walk5b (offk s) x := by
    unfold walk5b
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hj _ _)
        (hj _ _)) (hj _ _)) (hj _ _)) (hdel _ _)
  have hκ5 := mul_le_mul hκ (add_le_add h5a h5b) (add_nonneg h5a0 h5b0) (by norm_num : (0 : ℝ) ≤ 2)
  unfold vertexWeight
  rw [← hr4]
  linarith

include hk hs0 in
theorem far_hypercube_le (hz : (k : ℝ) * s ^ 2 ≤ 2) (x : Word k) :
    ∑ y : Word k, (if hammingDist x y = 1 then 0 else offk s x y ^ 2) ≤
      Real.exp 2 / 4 * ((k : ℝ) * s ^ 2) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk := Real.sqrt_pos.2 hk'
  have hsq := Real.sq_sqrt hk'.le
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  set r := s * Real.sqrt k / Real.sqrt 2 with hr_def
  set s₀ := Real.sqrt 2 / Real.sqrt k with hs₀_def
  have hrs : r * s₀ = s := by rw [hr_def, hs₀_def]; field_simp
  have hr : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = (k : ℝ) * s ^ 2 / 2 := by rw [hr_def, div_pow, mul_pow, hsq, h2]; ring
  have hr1 : r ≤ 1 := by nlinarith
  have hs₀ : 0 ≤ s₀ := by positivity
  have hs₀2 : s₀ ^ 2 = 2 / (k : ℝ) := by rw [hs₀_def, div_pow, hsq, h2]
  have hr4 : r ^ 4 = ((k : ℝ) * s ^ 2) ^ 2 / 4 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; ring
  have E : (1 + s₀ ^ 2) ^ k ≤ Real.exp 2 := by
    have := pow_le_exp_of_le (by positivity) (show 1 + s₀ ^ 2 ≤ Real.exp (2 / k) by
      rw [hs₀2]; linarith [Real.add_one_le_exp (2 / (k : ℝ))]) k
    rwa [show (k : ℝ) * (2 / k) = 2 by field_simp] at this
  have h := far_sum_le hr hr1 hs₀ x
  rw [hrs] at h
  calc _ ≤ _ := h
    _ ≤ r ^ 4 * Real.exp 2 := mul_le_mul_of_nonneg_left E (by positivity)
    _ = _ := by rw [hr4]; ring

end Walks

/-! ### Lemma 3 -/

section Main

variable {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1)
  (ρ : DensityMatrix (2 ^ k))

/-- The quadratic adjacent-pair sum of Lemma 3: `Σ_{x∼y} W(d_x,d_y)(1 - |C_{xy}|²)`. -/
noncomputable def adjacentDeficit (q : ℝ) (ρ : DensityMatrix (2 ^ k)) : ℝ :=
  ∑ x : Word k, ∑ y : Word k, if hammingDist x y = 1 then
    edgeWeight (flipMass q ρ.mat x) (flipMass q ρ.mat y) * (1 - ‖overlapC q ρ x y‖ ^ 2) else 0

include hp₀ hp₁ hq₀ hq₁ in
/-- **Lemma 3** (uniform log-determinant quadratic reduction), in nats. -/
theorem logdet_quadratic_reduction (hk : 0 < k) (hs0 : 0 ≤ 1 - 2 * p)
    (hz : (k : ℝ) * (1 - 2 * p) ^ 2 ≤ 1 / 2) :
    (matEntropy (channelPowerApply (biasedPauli p q hp₀ hp₁ hq₀.le hq₁.le) k ρ.mat) -
        matEntropy (kernelState (1 - 2 * p) (flipMass q ρ.mat))) * Real.log 2 ≤
      logdetConst * ((k : ℝ) * (1 - 2 * p) ^ 2) ^ 2 +
        (1 - 2 * p) ^ 2 / 2 * adjacentDeficit q ρ := by
  set s := 1 - 2 * p with hs
  set Z := (k : ℝ) * s ^ 2 with hZ
  set d := flipMass q ρ.mat with hd_def
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hss : s ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg s]
  have hs1 : s < 1 := by nlinarith
  have H := hypercube_twoMatrixData hp₀ hp₁ hq₀ hq₁ ρ hs1 hs0
  have hpow : (2 : ℝ)⁻¹ ≤ (1 - s ^ 2) ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -s ^ 2 by nlinarith) k
    rw [← sub_eq_add_neg] at this
    linarith
  have hpos : 0 < (1 - s ^ 2) ^ k := lt_of_lt_of_le (by norm_num) hpow
  have hκ0 : 0 ≤ ((1 - s ^ 2) ^ k)⁻¹ := (inv_pos.2 hpos).le
  have hκ2 : ((1 - s ^ 2) ^ k)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) hpow
  have hG := entropy_gap_le H hκ0
  have hdpos (x : Word k) : 0 < d x := flipMass_pos ρ hq₀ hq₁ x
  -- reindex to words
  set g : Word k → Word k → ℝ := fun x y => offk s x y ^ 2 * (1 - ‖overlapC q ρ x y‖ ^ 2) *
    edgeWeight (d x) (d y) with hg
  have hquad : (∑ i, ∑ j, (offk s (wordOf k i) (wordOf k j) ^ 2 *
      (1 - ‖overlapC q ρ (wordOf k i) (wordOf k j)‖ ^ 2)) *
        edgeWeight (d (wordOf k i)) (d (wordOf k j))) = ∑ x, ∑ y, g x y :=
    Fintype.sum_equiv (wordOf k) _ _ fun i => Fintype.sum_equiv (wordOf k) _ _ fun j => rfl
  have hvert : (∑ i, vertexWeight (fun a b => offk s (wordOf k a) (wordOf k b))
      ((1 - s ^ 2) ^ k)⁻¹ i * d (wordOf k i)) =
      ∑ x, vertexWeight (offk s) ((1 - s ^ 2) ^ k)⁻¹ x * d x :=
    Fintype.sum_equiv (wordOf k) _ _ fun i => by rw [vertexWeight_comp]
  rw [hquad, hvert] at hG
  -- vertex part
  set V := 2 / 3 * Real.exp (9 / 2) + Real.exp 8 / 4 + Real.exp (25 / 2) / 2 with hV_def
  have hV : ∑ x, vertexWeight (offk s) ((1 - s ^ 2) ^ k)⁻¹ x * d x ≤ V * Z ^ 2 := by
    calc _ ≤ ∑ x, V * Z ^ 2 * d x := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (vertexWeight_hypercube_le hk hs0 (by linarith) hκ0 hκ2 x)
            (hdpos x).le
      _ = V * Z ^ 2 := by rw [← Finset.mul_sum, flipMass_sum, mul_one]
  -- split the quadratic part
  have hC (x y : Word k) : 0 ≤ 1 - ‖overlapC q ρ x y‖ ^ 2 ∧ 1 - ‖overlapC q ρ x y‖ ^ 2 ≤ 1 := by
    have := overlapC_norm_le hq₀ hq₁ ρ x y
    constructor <;> nlinarith [norm_nonneg (overlapC q ρ x y)]
  set F : Word k → Word k → ℝ := fun x y => if hammingDist x y = 1 then 0 else offk s x y ^ 2
    with hF
  have hsplit (x y : Word k) : g x y = (if hammingDist x y = 1 then
      s ^ 2 * (edgeWeight (d x) (d y) * (1 - ‖overlapC q ρ x y‖ ^ 2)) else 0) +
      (if hammingDist x y = 1 then 0 else g x y) := by
    by_cases h : hammingDist x y = 1
    · have hne : x ≠ y := fun h' => by simp [h'] at h
      simp only [h, ite_true, add_zero, hg, offk_of_ne hne, kern, pow_one]
      ring
    · simp [h]
  have hfar (x y : Word k) : (if hammingDist x y = 1 then 0 else g x y) ≤
      F x y * ((d x + d y) / 2) := by
    by_cases h : hammingDist x y = 1
    · simp [hF, h]
    · simp only [h, if_false, hF, hg]
      have hW := edgeWeight_le_mean (hdpos x) (hdpos y)
      have hW0 := edgeWeight_nonneg (hdpos x) (hdpos y)
      have hsq0 := sq_nonneg (offk s x y)
      calc offk s x y ^ 2 * (1 - ‖overlapC q ρ x y‖ ^ 2) * edgeWeight (d x) (d y)
          ≤ offk s x y ^ 2 * 1 * edgeWeight (d x) (d y) := by
            gcongr; exact (hC x y).2
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hW hsq0
  have hFsym (x y : Word k) : F x y = F y x := by
    simp only [hF, hammingDist_comm x y, offk_comm s x y]
  have hFsum : ∑ x, ∑ y, F x y * ((d x + d y) / 2) = ∑ x, d x * ∑ y, F x y := by
    have h1 : ∑ x, ∑ y, F x y * d y = ∑ x, ∑ y, F x y * d x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hFsym]
    have h2 : ∑ x, ∑ y, F x y * ((d x + d y) / 2) =
        (∑ x, ∑ y, F x y * d x + ∑ x, ∑ y, F x y * d y) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h2, h1, add_self_div_two]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hfarB : ∑ x, d x * ∑ y, F x y ≤ Real.exp 2 / 4 * Z ^ 2 := by
    calc _ ≤ ∑ x, d x * (Real.exp 2 / 4 * Z ^ 2) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (far_hypercube_le hk hs0 (by linarith) x) (hdpos x).le
      _ = _ := by rw [← Finset.sum_mul, flipMass_sum, one_mul]
  have hfarTot : ∑ x, ∑ y, (if hammingDist x y = 1 then 0 else g x y) ≤
      Real.exp 2 / 4 * Z ^ 2 := by
    calc _ ≤ ∑ x, ∑ y, F x y * ((d x + d y) / 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hfar x y
      _ ≤ _ := by rw [hFsum]; exact hfarB
  have hnear : ∑ x, ∑ y, (if hammingDist x y = 1 then
      s ^ 2 * (edgeWeight (d x) (d y) * (1 - ‖overlapC q ρ x y‖ ^ 2)) else 0) =
      s ^ 2 * adjacentDeficit q ρ := by
    unfold adjacentDeficit
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [hd_def]
  have htot : ∑ x, ∑ y, g x y ≤ s ^ 2 * adjacentDeficit q ρ + Real.exp 2 / 4 * Z ^ 2 := by
    calc ∑ x, ∑ y, g x y = ∑ x, ∑ y, ((if hammingDist x y = 1 then
          s ^ 2 * (edgeWeight (d x) (d y) * (1 - ‖overlapC q ρ x y‖ ^ 2)) else 0) +
          (if hammingDist x y = 1 then 0 else g x y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y
      _ = _ := by simp only [Finset.sum_add_distrib]; rw [hnear]
      _ ≤ _ := by linarith [hfarTot]
  have he2 := exp_two_le_eight
  have hZ2 : 0 ≤ Z ^ 2 := sq_nonneg Z
  have hLD : logdetConst = V + 1 := by rw [logdetConst, hV_def]
  rw [hLD]
  nlinarith [hG, hV, htot]

end Main

end InfoTheory.PaperProofs.QubitUnboundedHorizon
