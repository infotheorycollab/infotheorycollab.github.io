import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.RFunction

/-!
# Theorem 2, Step 6: the `3 × 3` Fourier–Walsh quadratic form

`core_ineq` is inequality (b2-quad) of the paper, in the coordinates
`x = p_+`, `a = E[z_2 | z_1 = +1]`, `b = E[z_2 | z_1 = -1]`, `c = (c_1, c_2, c_12)`:
`κ η p_+ p_- (2 c_1 + (a - b) c_2 + δ (a + b) c_12)^2 ≤ x Q(a, +1) + (1 - x) Q(b, -1)`,
proved from `R(p_+, a, b; η) ≤ R_ub(η)` by completing squares and Cauchy–Schwarz.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

/-- Weighted Cauchy–Schwarz for three terms. -/
theorem wcs3 (w1 w2 w3 r1 r2 r3 u1 u2 u3 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) :
    (w1 * r1 * u1 + w2 * r2 * u2 + w3 * r3 * u3) ^ 2 ≤
      (w1 * r1 ^ 2 + w2 * r2 ^ 2 + w3 * r3 ^ 2) * (w1 * u1 ^ 2 + w2 * u2 ^ 2 + w3 * u3 ^ 2) := by
  nlinarith [mul_nonneg (mul_nonneg hw1 hw2) (sq_nonneg (r1 * u2 - r2 * u1)),
    mul_nonneg (mul_nonneg hw1 hw3) (sq_nonneg (r1 * u3 - r3 * u1)),
    mul_nonneg (mul_nonneg hw2 hw3) (sq_nonneg (r2 * u3 - r3 * u2))]

/-- Cauchy–Schwarz `(Σ s_i u_i)^2 ≤ (Σ s_i^2 q_i)(Σ p_i u_i^2)` with `p_i q_i = 1`. -/
theorem wcs3' (p1 p2 p3 q1 q2 q3 s1 s2 s3 u1 u2 u3 : ℝ) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hp3 : 0 ≤ p3) (h1 : p1 * q1 = 1) (h2 : p2 * q2 = 1) (h3 : p3 * q3 = 1) :
    (s1 * u1 + s2 * u2 + s3 * u3) ^ 2 ≤
      (s1 ^ 2 * q1 + s2 ^ 2 * q2 + s3 ^ 2 * q3) * (p1 * u1 ^ 2 + p2 * u2 ^ 2 + p3 * u3 ^ 2) := by
  have h := wcs3 p1 p2 p3 (s1 * q1) (s2 * q2) (s3 * q3) u1 u2 u3 hp1 hp2 hp3
  have e1 : p1 * (s1 * q1) * u1 + p2 * (s2 * q2) * u2 + p3 * (s3 * q3) * u3
      = s1 * u1 + s2 * u2 + s3 * u3 := by
    linear_combination (s1 * u1) * h1 + (s2 * u2) * h2 + (s3 * u3) * h3
  have e2 : p1 * (s1 * q1) ^ 2 + p2 * (s2 * q2) ^ 2 + p3 * (s3 * q3) ^ 2
      = s1 ^ 2 * q1 + s2 ^ 2 * q2 + s3 ^ 2 * q3 := by
    linear_combination (s1 ^ 2 * q1) * h1 + (s2 ^ 2 * q2) * h2 + (s3 ^ 2 * q3) * h3
  rw [e1, e2] at h; exact h

theorem two_le_Rub (η : ℝ) : 2 ≤ Rub η := by
  unfold Rub
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- The final chain of inequalities in Step 6. -/
theorem core_chain (κη xy L Lp Q Qp S R Rb : ℝ) (hL : L = Lp) (hQ : Q = Qp)
    (hCS : Lp ^ 2 ≤ S * Qp) (hS : xy * S = R) (hR : R ≤ Rb) (hk : κη * Rb ≤ 1)
    (hk0 : 0 ≤ κη) (hxy : 0 ≤ xy) (hQ0 : 0 ≤ Q) : κη * xy * L ^ 2 ≤ Q := by
  rw [hL]
  rw [hQ] at hQ0 ⊢
  have h1 : κη * xy * Lp ^ 2 ≤ κη * xy * (S * Qp) :=
    mul_le_mul_of_nonneg_left hCS (mul_nonneg hk0 hxy)
  have h2 : κη * xy * (S * Qp) = κη * R * Qp := by rw [← hS]; ring
  have h3 : κη * R * Qp ≤ κη * Rb * Qp :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hk0) hQ0
  have h4 := mul_le_mul_of_nonneg_right hk hQ0
  linarith

set_option maxHeartbeats 2000000 in
/-- Inequality (b2-quad). -/
theorem core_ineq (x a b δ c1 c2 c12 κ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hκ0 : 0 ≤ κ) (hκ : κ * δ ^ 2 * Rub (δ ^ 2) ≤ 1) :
    κ * δ ^ 2 * (x * (1 - x)) * (2 * c1 + (a - b) * c2 + δ * (a + b) * c12) ^ 2 ≤
      (x * ((c1 + δ * c12 * a) ^ 2 + (c2 + δ * c12) ^ 2 * a ^ 2 + (1 - δ ^ 2 * a ^ 2) * c12 ^ 2)
      + (1 - x) * ((c1 + δ * c12 * b) ^ 2 + (c2 - δ * c12) ^ 2 * b ^ 2
        + (1 - δ ^ 2 * b ^ 2) * c12 ^ 2)) := by
  have hη0 : 0 < δ ^ 2 := by positivity
  have hη1 : δ ^ 2 < 1 := by nlinarith
  have hRub := two_le_Rub (δ ^ 2)
  have hk0 : 0 ≤ κ * δ ^ 2 := mul_nonneg hκ0 hη0.le
  have hκη : κ * δ ^ 2 ≤ 1 / 2 := by
    have : κ * δ ^ 2 * 2 ≤ κ * δ ^ 2 * Rub (δ ^ 2) := mul_le_mul_of_nonneg_left hRub hk0
    linarith
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hpa : 0 ≤ 1 - δ ^ 2 * a ^ 2 := by
    have := mul_le_mul hη1.le ha2 (sq_nonneg a) zero_le_one
    linarith
  have hpb : 0 ≤ 1 - δ ^ 2 * b ^ 2 := by
    have := mul_le_mul hη1.le hb2 (sq_nonneg b) zero_le_one
    linarith
  have hy0' : 0 ≤ 1 - x := by linarith
  have hQ0 : 0 ≤ (x * ((c1 + δ * c12 * a) ^ 2 + (c2 + δ * c12) ^ 2 * a ^ 2 + (1 - δ ^ 2 * a ^ 2) * c12 ^ 2)
      + (1 - x) * ((c1 + δ * c12 * b) ^ 2 + (c2 - δ * c12) ^ 2 * b ^ 2
        + (1 - δ ^ 2 * b ^ 2) * c12 ^ 2)) := by
    apply add_nonneg
    · exact mul_nonneg hx0 (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg hpa (sq_nonneg _)))
    · exact mul_nonneg hy0' (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg hpb (sq_nonneg _)))
  -- the degenerate cases `x ∈ {0, 1}`
  rcases eq_or_lt_of_le hx0 with hx | hx0'
  · have e : κ * δ ^ 2 * (x * (1 - x)) * (2 * c1 + (a - b) * c2 + δ * (a + b) * c12) ^ 2 = 0 := by rw [← hx]; ring
    rw [e]; exact hQ0
  rcases eq_or_lt_of_le hx1 with hx | hx1'
  · have e : κ * δ ^ 2 * (x * (1 - x)) * (2 * c1 + (a - b) * c2 + δ * (a + b) * c12) ^ 2 = 0 := by rw [hx]; ring
    rw [e]; exact hQ0
  have hy0 : 0 < 1 - x := by linarith
  have hxy : 0 ≤ x * (1 - x) := mul_nonneg hx0 hy0'
  by_cases hA : (x * a ^ 2 + (1 - x) * b ^ 2) = 0
  · have hxa : x * a ^ 2 = 0 := by
      nlinarith [mul_nonneg hx0 (sq_nonneg a), mul_nonneg hy0.le (sq_nonneg b)]
    have hyb : (1 - x) * b ^ 2 = 0 := by linarith
    have ha : a = 0 := by
      rcases mul_eq_zero.mp hxa with h | h
      · linarith
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
    have hb : b = 0 := by
      rcases mul_eq_zero.mp hyb with h | h
      · linarith
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
    subst ha hb
    have hxy4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - (1 - x))]
    have h1 : 4 * (κ * δ ^ 2) * (x * (1 - x)) ≤ 1 / 2 := by
      linarith [mul_le_mul hκη hxy4 hxy (by norm_num : (0:ℝ) ≤ 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg c1), sq_nonneg c1, sq_nonneg c12]
  -- main case `A_2 > 0`
  have hA2 : 0 < (x * a ^ 2 + (1 - x) * b ^ 2) := lt_of_le_of_ne
    (add_nonneg (mul_nonneg hx0 (sq_nonneg a)) (mul_nonneg hy0.le (sq_nonneg b))) (Ne.symm hA)
  have hN3 : 0 < ((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) := by
    have e : ((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) = (x * a ^ 2 + (1 - x) * b ^ 2) * (1 - δ ^ 2 * (x * a + (1 - x) * b) ^ 2) + 4 * δ ^ 2 * x * (1 - x) * a ^ 2 * b ^ 2 := by
      ring
    have hA1 : (x * a + (1 - x) * b) ^ 2 ≤ 1 := by
      have : (x * a ^ 2 + (1 - x) * b ^ 2) - (x * a + (1 - x) * b) ^ 2 = x * (1 - x) * (a - b) ^ 2 := by ring
      have : (x * a ^ 2 + (1 - x) * b ^ 2) ≤ 1 := by
        linarith [mul_le_mul_of_nonneg_left ha2 hx0, mul_le_mul_of_nonneg_left hb2 hy0.le]
      linarith [mul_nonneg hxy (sq_nonneg (a - b))]
    rw [e]
    have : 0 < 1 - δ ^ 2 * (x * a + (1 - x) * b) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hA1 hη0.le
      linarith
    have : 0 ≤ 4 * δ ^ 2 * x * (1 - x) * a ^ 2 * b ^ 2 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
        hη0.le) hx0) hy0.le) (sq_nonneg a)) (sq_nonneg b)
      exact this
    have : 0 < (x * a ^ 2 + (1 - x) * b ^ 2) * (1 - δ ^ 2 * (x * a + (1 - x) * b) ^ 2) := mul_pos hA2 (by assumption)
    linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = (x * a ^ 2 + (1 - x) * b ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2))⁻¹ := ⟨_, rfl⟩
  have hβ1 : (x * a ^ 2 + (1 - x) * b ^ 2) * β = 1 := by rw [hβ]; exact mul_inv_cancel₀ hA2.ne'
  have hν1 : ((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) * ν = 1 := by rw [hν]; exact mul_inv_cancel₀ hN3.ne'
  have hβ0 : 0 < β := by rw [hβ]; exact inv_pos.mpr hA2
  have hS3 : 0 < ((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) * β := mul_pos hN3 hβ0
  have hq3 : (((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) * β) * ((x * a ^ 2 + (1 - x) * b ^ 2) * ν) = 1 := by
    linear_combination ((x * a ^ 2 + (1 - x) * b ^ 2) * β) * hν1 + hβ1
  have hI1 : (x * ((c1 + δ * c12 * a) ^ 2 + (c2 + δ * c12) ^ 2 * a ^ 2 + (1 - δ ^ 2 * a ^ 2) * c12 ^ 2)
      + (1 - x) * ((c1 + δ * c12 * b) ^ 2 + (c2 - δ * c12) ^ 2 * b ^ 2
        + (1 - δ ^ 2 * b ^ 2) * c12 ^ 2))
      = 1 * (c1 + δ * (x * a + (1 - x) * b) * c12) ^ 2 + (x * a ^ 2 + (1 - x) * b ^ 2) * (c2 + δ * (x * a ^ 2 - (1 - x) * b ^ 2) * β * c12) ^ 2 + (((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) * β) * c12 ^ 2 := by
    linear_combination (β*(-a^4*c12^2*δ^2*x^3 + 2*a^4*c12*c2*δ*x^2 + 2*a^3*b*c12^2*δ^2*x^3 - 2*a^3*b*c12^2*δ^2*x^2 - 3*a^2*b^2*c12^2*δ^2*x^2 + 3*a^2*b^2*c12^2*δ^2*x + a^2*c12^2*x - 2*a*b^3*c12^2*δ^2*x^3 + 4*a*b^3*c12^2*δ^2*x^2 - 2*a*b^3*c12^2*δ^2*x + b^4*c12^2*δ^2*x^3 - 3*b^4*c12^2*δ^2*x^2 + 3*b^4*c12^2*δ^2*x - b^4*c12^2*δ^2 - 2*b^4*c12*c2*δ*x^2 + 4*b^4*c12*c2*δ*x - 2*b^4*c12*c2*δ - b^2*c12^2*x + b^2*c12^2) + (β*(a^2*x + b^2*(1 - x)) + 1)*(a^2*c12^2*δ^2*x^2 - a^2*c12^2*δ^2*x - 2*a^2*c12*c2*δ*x - 2*a*b*c12^2*δ^2*x^2 + 2*a*b*c12^2*δ^2*x + b^2*c12^2*δ^2*x^2 - b^2*c12^2*δ^2*x - 2*b^2*c12*c2*δ*x + 2*b^2*c12*c2*δ - c12^2)) * hβ1
  have hI2 : (2 * c1 + (a - b) * c2 + δ * (a + b) * c12) = 2 * (c1 + δ * (x * a + (1 - x) * b) * c12) + (a - b) * (c2 + δ * (x * a ^ 2 - (1 - x) * b ^ 2) * β * c12) + δ * ((a + b) - 2 * (x * a + (1 - x) * b) - (a - b) * (x * a ^ 2 - (1 - x) * b ^ 2) * β) * c12 := by ring
  have hI3 : x * (1 - x) * (2 ^ 2 * 1 + (a - b) ^ 2 * β + (δ * ((a + b) - 2 * (x * a + (1 - x) * b) - (a - b) * (x * a ^ 2 - (1 - x) * b ^ 2) * β)) ^ 2 * ((x * a ^ 2 + (1 - x) * b ^ 2) * ν))
      = Rfun x a b (δ ^ 2) := by
    rw [Rfun_eq, ← hβ, ← hν]
    linear_combination (β*(-4*a^6*δ^2*ν*x^6 + 8*a^6*δ^2*ν*x^5 - 6*a^6*δ^2*ν*x^4 + 2*a^6*δ^2*ν*x^3 + 8*a^5*b*δ^2*ν*x^6 - 16*a^5*b*δ^2*ν*x^5 + 12*a^5*b*δ^2*ν*x^4 - 4*a^5*b*δ^2*ν*x^3 + 4*a^4*b^2*δ^2*ν*x^6 - 16*a^4*b^2*δ^2*ν*x^5 + 18*a^4*b^2*δ^2*ν*x^4 - 6*a^4*b^2*δ^2*ν*x^3 - 16*a^3*b^3*δ^2*ν*x^6 + 48*a^3*b^3*δ^2*ν*x^5 - 48*a^3*b^3*δ^2*ν*x^4 + 16*a^3*b^3*δ^2*ν*x^3 + 4*a^2*b^4*δ^2*ν*x^6 - 8*a^2*b^4*δ^2*ν*x^5 - 2*a^2*b^4*δ^2*ν*x^4 + 14*a^2*b^4*δ^2*ν*x^3 - 10*a^2*b^4*δ^2*ν*x^2 + 2*a^2*b^4*δ^2*ν*x - a^2*x + 8*a*b^5*δ^2*ν*x^6 - 32*a*b^5*δ^2*ν*x^5 + 52*a*b^5*δ^2*ν*x^4 - 44*a*b^5*δ^2*ν*x^3 + 20*a*b^5*δ^2*ν*x^2 - 4*a*b^5*δ^2*ν*x - 4*b^6*δ^2*ν*x^6 + 16*b^6*δ^2*ν*x^5 - 26*b^6*δ^2*ν*x^4 + 22*b^6*δ^2*ν*x^3 - 10*b^6*δ^2*ν*x^2 + 2*b^6*δ^2*ν*x + b^2*x - b^2) + (β*(a^2*x + b^2*(1 - x)) + 1)*(4*a^4*δ^2*ν*x^5 - 8*a^4*δ^2*ν*x^4 + 5*a^4*δ^2*ν*x^3 - a^4*δ^2*ν*x^2 - 8*a^3*b*δ^2*ν*x^5 + 16*a^3*b*δ^2*ν*x^4 - 10*a^3*b*δ^2*ν*x^3 + 2*a^3*b*δ^2*ν*x^2 + 4*a^2*b^2*δ^2*ν*x^4 - 8*a^2*b^2*δ^2*ν*x^3 + 5*a^2*b^2*δ^2*ν*x^2 - a^2*b^2*δ^2*ν*x + 8*a*b^3*δ^2*ν*x^5 - 24*a*b^3*δ^2*ν*x^4 + 26*a*b^3*δ^2*ν*x^3 - 12*a*b^3*δ^2*ν*x^2 + 2*a*b^3*δ^2*ν*x - 4*b^4*δ^2*ν*x^5 + 12*b^4*δ^2*ν*x^4 - 13*b^4*δ^2*ν*x^3 + 6*b^4*δ^2*ν*x^2 - b^4*δ^2*ν*x + 1)) * hβ1
  have hCS := wcs3' 1 (x * a ^ 2 + (1 - x) * b ^ 2) (((x * a ^ 2 + (1 - x) * b ^ 2) + δ ^ 2 * (4 * x * (1 - x) * a ^ 2 * b ^ 2 - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2)) * β) 1 β ((x * a ^ 2 + (1 - x) * b ^ 2) * ν) 2 (a - b) (δ * ((a + b) - 2 * (x * a + (1 - x) * b) - (a - b) * (x * a ^ 2 - (1 - x) * b ^ 2) * β))
    (c1 + δ * (x * a + (1 - x) * b) * c12) (c2 + δ * (x * a ^ 2 - (1 - x) * b ^ 2) * β * c12) c12 zero_le_one hA2.le hS3.le (by norm_num) hβ1 hq3
  have hR := Rfun_le_Rub x a b (δ ^ 2) hx0' hx1' ha0 ha1 hb0 hb1 hA2 hη0.le hη1.le
  exact core_chain _ _ _ _ _ _ _ _ _ hI2 hI1 hCS hI3 hR hκ hk0 hxy hQ0

end InfoTheory.PaperProofs.InformationVelocityBscTandem
