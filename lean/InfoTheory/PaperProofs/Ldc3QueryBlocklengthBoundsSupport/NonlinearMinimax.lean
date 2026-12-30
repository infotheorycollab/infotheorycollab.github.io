import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearIdentities

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Appendix B: Regime-by-Regime Minimax Verification for Theorem 2 -/

/-- Breakpoint `a_1 = 1 / (2 (1 + 5^(1/3))) ≈ 0.184503`. -/
noncomputable def aBreak1 : ℝ := 1 / (2 * (1 + (5 : ℝ) ^ ((1 : ℝ) / 3)))

/-- Breakpoint `a_2 = 1 / (2 (1 + (4√2 - 3)^(1/3))) ≈ 0.209642`. -/
noncomputable def aBreak2 : ℝ := 1 / (2 * (1 + (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)))

/-- Auxiliary breakpoint `a_zero = 1 / (2 (1 + 3^(1/3))) ≈ 0.204729`. -/
noncomputable def aZero : ℝ := 1 / (2 * (1 + (3 : ℝ) ^ ((1 : ℝ) / 3)))

/-- Auxiliary breakpoint `a_mid = (√2 - 1) / 2 ≈ 0.207107`. -/
noncomputable def aMid : ℝ := (Real.sqrt 2 - 1) / 2

/-- Bias bound `β_3(a) = 1 - 6a + 12a^2 - 64a^3` on `(0, 1/8]`. -/
def beta3 (a : ℝ) : ℝ := 1 - 6 * a + 12 * a ^ 2 - 64 * a ^ 3

/-- Bias bound `β_{12}(a)` on `(0, 1/4]`. -/
noncomputable def beta12 (a : ℝ) : ℝ :=
  if a ≤ aBreak1 then
    1 - 6 * a + 12 * a ^ 2 - 32 * a ^ 3
  else if a ≤ aBreak2 then
    ((1 - 2 * a) ^ 3 - (2 * a) ^ 3) ^ 2 / (8 * (2 * a) ^ 3)
  else
    ((Real.sqrt 2 - 1) / 2) * ((1 - 2 * a) ^ 3 - (2 * a) ^ 3)

/-- Combined nonlinear bias bound `β_nl(δ) = min(β_3(min(δ, 1/8)), β_{12}(δ))`. -/
noncomputable def betaNL (δ : ℝ) : ℝ :=
  min (beta3 (min δ (1 / 8))) (beta12 δ)

/-- Closed-form nonlinear adaptive threshold `P_nl(δ) = (1 + β_nl(δ)) / 2`. -/
noncomputable def Pnl (δ : ℝ) : ℝ := (1 + betaNL δ) / 2

/-- Gál–Mills independent-noise threshold `P_GM(δ) = (1 + (1 - 2δ)^3) / 2`. -/
noncomputable def Pgm (δ : ℝ) : ℝ := (1 + (1 - 2 * δ) ^ 3) / 2

/-- Optimal convex mixture weight `θ*(a) = min(1, ((1 + √2)/4) * (c_0^3 - d^3) / d^3)`. -/
noncomputable def thetaStar (a : ℝ) : ℝ :=
  min 1 (((1 + Real.sqrt 2) / 4) * (((1 - 2 * a) ^ 3 - (2 * a) ^ 3) / (2 * a) ^ 3))

/-! #### Breakpoint inequalities -/

lemma sqrt2_bounds : (14142 : ℝ) / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < (14143 : ℝ) / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma cbrt5_cube : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

lemma cbrt3_cube : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

lemma cbrt4s2m3_pos : 0 < 4 * Real.sqrt 2 - 3 := by
  have := sqrt2_bounds.1; linarith

lemma cbrt4s2m3_cube : ((4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)) ^ 3 = 4 * Real.sqrt 2 - 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul cbrt4s2m3_pos.le]; norm_num

lemma breakpoints_order :
    (1 : ℝ) / 8 < 3 / 20 ∧ (3 : ℝ) / 20 < 1 / 6 ∧ (1 : ℝ) / 6 < aBreak1 ∧
    aBreak1 < 1 / 5 ∧ (1 : ℝ) / 5 < aZero ∧ aZero < aMid ∧ aMid < aBreak2 ∧
    aBreak2 < 21 / 100 ∧ (21 : ℝ) / 100 < 1 / 4 := by
  have hs := sqrt2_bounds
  have h5pos : 0 < (5 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h3pos : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h4pos : 0 < (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos cbrt4s2m3_pos _
  -- Bounds on 5^(1/3): 1.70 < 5^(1/3) < 1.72
  have h5_lo : (17 : ℝ) / 10 < (5 : ℝ) ^ ((1 : ℝ) / 3) := by
    have : ((17 : ℝ) / 10) ^ 3 < ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by rw [cbrt5_cube]; norm_num
    nlinarith [sq_nonneg ((5 : ℝ) ^ ((1 : ℝ) / 3) - 17 / 10)]
  have h5_hi : (5 : ℝ) ^ ((1 : ℝ) / 3) < (172 : ℝ) / 100 := by
    have : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < ((172 : ℝ) / 100) ^ 3 := by rw [cbrt5_cube]; norm_num
    nlinarith [sq_nonneg (172 / 100 - (5 : ℝ) ^ ((1 : ℝ) / 3))]
  -- Bounds on 3^(1/3): 1.44 < 3^(1/3) < 1.45
  have h3_lo : (144 : ℝ) / 100 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    have : ((144 : ℝ) / 100) ^ 3 < ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by rw [cbrt3_cube]; norm_num
    nlinarith [sq_nonneg ((3 : ℝ) ^ ((1 : ℝ) / 3) - 144 / 100)]
  have h3_hi : (3 : ℝ) ^ ((1 : ℝ) / 3) < (145 : ℝ) / 100 := by
    have : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < ((145 : ℝ) / 100) ^ 3 := by rw [cbrt3_cube]; norm_num
    nlinarith [sq_nonneg (145 / 100 - (3 : ℝ) ^ ((1 : ℝ) / 3))]
  -- Bounds on (4√2 - 3)^(1/3): 1.38 < (4√2 - 3)^(1/3) < 1.39
  have h4_lo : (1384 : ℝ) / 1000 < (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3) := by
    have : ((1384 : ℝ) / 1000) ^ 3 < ((4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [cbrt4s2m3_cube]; linarith
    nlinarith [sq_nonneg ((4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3) - 1384 / 1000)]
  have h4_hi : (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3) < (139 : ℝ) / 100 := by
    have : ((4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)) ^ 3 < ((139 : ℝ) / 100) ^ 3 := by
      rw [cbrt4s2m3_cube]; linarith
    nlinarith [sq_nonneg (139 / 100 - (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3))]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · unfold aBreak1; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · unfold aBreak1; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · unfold aZero; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · unfold aZero aMid; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · unfold aMid aBreak2; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · unfold aBreak2; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma c0_d_ratio_at_aBreak1 :
    (1 - 2 * aBreak1) ^ 3 = 5 * (2 * aBreak1) ^ 3 := by
  unfold aBreak1
  have hpos : 0 < 1 + (5 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have h1 : 1 - 2 * (1 / (2 * (1 + (5 : ℝ) ^ ((1 : ℝ) / 3)))) =
      (5 : ℝ) ^ ((1 : ℝ) / 3) / (1 + (5 : ℝ) ^ ((1 : ℝ) / 3)) := by
    field_simp [hpos.ne']; ring
  have h2 : 2 * (1 / (2 * (1 + (5 : ℝ) ^ ((1 : ℝ) / 3)))) =
      1 / (1 + (5 : ℝ) ^ ((1 : ℝ) / 3)) := by
    field_simp [hpos.ne']
  rw [h1, h2, div_pow, div_pow, one_pow, cbrt5_cube]; ring

lemma c0_d_ratio_at_aBreak2 :
    (1 - 2 * aBreak2) ^ 3 = (4 * Real.sqrt 2 - 3) * (2 * aBreak2) ^ 3 := by
  unfold aBreak2
  have hpos : 0 < 1 + (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3) :=
    add_pos one_pos (Real.rpow_pos_of_pos cbrt4s2m3_pos _)
  have h1 : 1 - 2 * (1 / (2 * (1 + (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)))) =
      (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3) / (1 + (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)) := by
    field_simp [hpos.ne']; ring
  have h2 : 2 * (1 / (2 * (1 + (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)))) =
      1 / (1 + (4 * Real.sqrt 2 - 3) ^ ((1 : ℝ) / 3)) := by
    field_simp [hpos.ne']
  rw [h1, h2, div_pow, div_pow, one_pow, cbrt4s2m3_cube]; ring

lemma c0_d_ratio_at_aZero :
    (1 - 2 * aZero) ^ 3 = 3 * (2 * aZero) ^ 3 := by
  unfold aZero
  have hpos : 0 < 1 + (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have h1 : 1 - 2 * (1 / (2 * (1 + (3 : ℝ) ^ ((1 : ℝ) / 3)))) =
      (3 : ℝ) ^ ((1 : ℝ) / 3) / (1 + (3 : ℝ) ^ ((1 : ℝ) / 3)) := by
    field_simp [hpos.ne']; ring
  have h2 : 2 * (1 / (2 * (1 + (3 : ℝ) ^ ((1 : ℝ) / 3)))) =
      1 / (1 + (3 : ℝ) ^ ((1 : ℝ) / 3)) := by
    field_simp [hpos.ne']
  rw [h1, h2, div_pow, div_pow, one_pow, cbrt3_cube]; ring

lemma c0_d_ratio_le_iff {a R : ℝ} (ha0 : 0 < a) (hR : 0 < R) :
    (1 - 2 * a) ^ 3 ≤ R * (2 * a) ^ 3 ↔ 1 / (2 * (1 + R ^ ((1 : ℝ) / 3))) ≤ a := by
  set r := R ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hR _
  have hr3 : r ^ 3 = R := by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
  have hcube : (1 - 2 * a) ^ 3 ≤ R * (2 * a) ^ 3 ↔ 1 - 2 * a ≤ r * (2 * a) := by
    rw [← hr3, ← mul_pow]
    constructor
    · intro h
      by_contra hlt; push_neg at hlt
      have hdiff : 0 < (1 - 2 * a) - r * (2 * a) := by linarith
      have hfac : (1 - 2 * a) ^ 3 - (r * (2 * a)) ^ 3 =
          ((1 - 2 * a) - r * (2 * a)) *
          ((1 - 2 * a) ^ 2 + (1 - 2 * a) * (r * (2 * a)) + (r * (2 * a)) ^ 2) := by ring
      have hquad : 0 < (1 - 2 * a) ^ 2 + (1 - 2 * a) * (r * (2 * a)) + (r * (2 * a)) ^ 2 := by
        have hpos2 : 0 < r * (2 * a) := by positivity
        nlinarith [sq_nonneg ((1 - 2 * a) + r * (2 * a) / 2)]
      nlinarith
    · intro h
      have hfac : (r * (2 * a)) ^ 3 - (1 - 2 * a) ^ 3 =
          (r * (2 * a) - (1 - 2 * a)) *
          ((r * (2 * a)) ^ 2 + (r * (2 * a)) * (1 - 2 * a) + (1 - 2 * a) ^ 2) := by ring
      have hquad : 0 ≤ (r * (2 * a)) ^ 2 + (r * (2 * a)) * (1 - 2 * a) + (1 - 2 * a) ^ 2 := by
        nlinarith [sq_nonneg ((r * (2 * a)) + (1 - 2 * a) / 2)]
      nlinarith
  rw [hcube, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + r))]
  constructor <;> intro h <;> linarith

/-! #### Regime I: `a ∈ (0, 1/8]` using `C_3(a)` -/

set_option maxHeartbeats 1200000 in
/-- **Appendix B, Regime I**: For `a ∈ (0, 1/8]`, `t ∈ [0, 1]`, and any distribution `q` on
    `{±1}^3` with `m_U = (1 - t) E_q[x_U]`, `|E_3(a; t, q)| ≤ β_3(a)`. -/
theorem minimax_regime1 {a t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 8)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (q : (Fin 3 → Bool) → ℝ) (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1) :
    let s := 1 - t
    let m0 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0)
    let m1 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 1)
    let m2 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 2)
    let m01 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1)
    let m02 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 2)
    let m12 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 1) * bitSign (x 2)
    let m012 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)
    |unanimousTripleCorr 3 a m0 m1 m2 m01 m02 m12 m012 t Finset.univ| ≤ beta3 a := by
  intro s m0 m1 m2 m01 m02 m12 m012
  rw [lem_M3_id]
  set u0 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0)
  set u1 := ∑ x : Fin 3 → Bool, q x * bitSign (x 1)
  set u2 := ∑ x : Fin 3 → Bool, q x * bitSign (x 2)
  set v01 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1)
  set v02 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 2)
  set v12 := ∑ x : Fin 3 → Bool, q x * bitSign (x 1) * bitSign (x 2)
  set S1 := u0 ^ 2 + u1 ^ 2 + u2 ^ 2
  set S2 := v01 ^ 2 + v02 ^ 2 + v12 ^ 2
  have hmom := lem_moment_ineq q hq_nn hq_sum
  have hvprod : -(1 : ℝ) / 27 ≤ v01 * v02 * v12 := hmom.2.2
  have hu_le1 : |u0| ≤ 1 ∧ |u1| ≤ 1 ∧ |u2| ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> {
      calc |∑ x : Fin 3 → Bool, q x * bitSign _|
          ≤ ∑ x : Fin 3 → Bool, |q x * bitSign _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin 3 → Bool, q x := by
            apply Finset.sum_congr rfl; intro x _
            rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (hq_nn x)]
        _ = 1 := hq_sum }
  have hv_le1 : |v01| ≤ 1 ∧ |v02| ≤ 1 ∧ |v12| ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> {
      calc |∑ x : Fin 3 → Bool, q x * bitSign _ * bitSign _|
          ≤ ∑ x : Fin 3 → Bool, |q x * bitSign _ * bitSign _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin 3 → Bool, q x := by
            apply Finset.sum_congr rfl; intro x _
            rw [abs_mul, abs_mul, abs_bitSign, abs_bitSign, mul_one, mul_one, abs_of_nonneg (hq_nn x)]
        _ = 1 := hq_sum }
  have hS1_nn : 0 ≤ S1 := by positivity
  have hS1_le3 : S1 ≤ 3 := by
    nlinarith [sq_abs u0, sq_abs u1, sq_abs u2, hu_le1.1, hu_le1.2.1, hu_le1.2.2,
      abs_nonneg u0, abs_nonneg u1, abs_nonneg u2]
  have hS2_nn : 0 ≤ S2 := by positivity
  have hS2_le3 : S2 ≤ 3 := by
    nlinarith [sq_abs v01, sq_abs v02, sq_abs v12, hv_le1.1, hv_le1.2.1, hv_le1.2.2,
      abs_nonneg v01, abs_nonneg v02, abs_nonneg v12]
  have hvprod_le1 : v01 * v02 * v12 ≤ 1 := by
    have h1 : |v01 * v02 * v12| = |v01| * |v02| * |v12| := by rw [abs_mul, abs_mul]
    have h12 : |v01| * |v02| ≤ 1 := by nlinarith [hv_le1.1, hv_le1.2.1, abs_nonneg v01, abs_nonneg v02]
    have h2 : |v01| * |v02| * |v12| ≤ 1 := by nlinarith [hv_le1.2.2, abs_nonneg v01, abs_nonneg v02, abs_nonneg v12]
    linarith [le_abs_self (v01 * v02 * v12)]
  -- |u0 u1 v01 + u0 u2 v02 + u1 u2 v12| ≤ S1
  have htau12_abs : |u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12| ≤ S1 := by
    have h01 : |u0 * u1 * v01| ≤ (u0 ^ 2 + u1 ^ 2) / 2 := by
      rw [abs_mul, abs_mul]
      have hmul : |u0| * |u1| * |v01| ≤ |u0| * |u1| * 1 :=
        mul_le_mul_of_nonneg_left hv_le1.1 (mul_nonneg (abs_nonneg u0) (abs_nonneg u1))
      nlinarith [sq_nonneg (|u0| - |u1|), sq_abs u0, sq_abs u1]
    have h02 : |u0 * u2 * v02| ≤ (u0 ^ 2 + u2 ^ 2) / 2 := by
      rw [abs_mul, abs_mul]
      have hmul : |u0| * |u2| * |v02| ≤ |u0| * |u2| * 1 :=
        mul_le_mul_of_nonneg_left hv_le1.2.1 (mul_nonneg (abs_nonneg u0) (abs_nonneg u2))
      nlinarith [sq_nonneg (|u0| - |u2|), sq_abs u0, sq_abs u2]
    have h12 : |u1 * u2 * v12| ≤ (u1 ^ 2 + u2 ^ 2) / 2 := by
      rw [abs_mul, abs_mul]
      have hmul : |u1| * |u2| * |v12| ≤ |u1| * |u2| * 1 :=
        mul_le_mul_of_nonneg_left hv_le1.2.2 (mul_nonneg (abs_nonneg u1) (abs_nonneg u2))
      nlinarith [sq_nonneg (|u1| - |u2|), sq_abs u1, sq_abs u2]
    have htri1 := abs_add_le (u0 * u1 * v01 + u0 * u2 * v02) (u1 * u2 * v12)
    have htri2 := abs_add_le (u0 * u1 * v01) (u0 * u2 * v02)
    linarith
  have hbeta3_ge : (5 : ℝ) / 16 ≤ beta3 a := by
    unfold beta3
    have hdiff : 1 - 6 * a + 12 * a ^ 2 - 64 * a ^ 3 - 5 / 16 =
        (1 / 8 - a) * (11 / 2 - 4 * a + 64 * a ^ 2) := by ring
    have h1 : 0 ≤ (1 / 8 - a) * (11 / 2 - 4 * a + 64 * a ^ 2) := by nlinarith
    linarith
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  -- Rewrite E3 in terms of u, v, s
  set Q3 := (4 * a - 1) * s ^ 2 * S1 + 2 * a * (1 - 8 * a) * s ^ 2 * S2 +
      4 * a * s ^ 3 * (u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12) -
      32 * a ^ 2 * s ^ 3 * (v01 * v02 * v12)
  have hE3 :
      t * (1 - 6 * a + 12 * a ^ 2 - 32 * a ^ 3 - 32 * a ^ 3 * t ^ 2 +
        6 * a * ((4 * a - 1) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) +
          2 * a * (1 - 8 * a) * (m01 ^ 2 + m02 ^ 2 + m12 ^ 2) +
          4 * a * (m0 * m1 * m01 + m0 * m2 * m02 + m1 * m2 * m12) -
          32 * a ^ 2 * (m01 * m02 * m12))) =
      t * (beta3 a + 32 * a ^ 3 * (1 - t ^ 2) + 6 * a * Q3) := by
    unfold beta3; simp only [Q3, S1, S2, m0, m1, m2, m01, m02, m12, u0, u1, u2, v01, v02, v12]; ring
  rw [hE3, abs_le]
  constructor
  · -- Lower bound: -beta3 a ≤ E3
    have htau_lo : -S1 ≤ u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12 := (abs_le.mp htau12_abs).1
    have hQ3_lo : -3 * s ^ 2 - 32 * a ^ 2 * s ^ 3 ≤ Q3 := by
      have h1 : (4 * a - 1) * s ^ 2 * S1 + 4 * a * s ^ 3 * (u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12) ≥
          (4 * a - 1 - 4 * a * s) * s ^ 2 * S1 := by
        have hm := mul_le_mul_of_nonneg_left htau_lo (by positivity : 0 ≤ 4 * a * s ^ 3)
        linarith
      have h2 : (4 * a - 1 - 4 * a * s) * s ^ 2 * S1 ≥ -3 * s ^ 2 := by
        have hcoef : 4 * a - 1 - 4 * a * s = 4 * a * t - 1 := by simp only [s]; ring
        rw [hcoef]
        have hgt : -1 ≤ 4 * a * t - 1 := by
          have : 0 ≤ 4 * a * t := by positivity
          linarith
        have h4at : 4 * a * t - 1 ≤ 0 := by
          have : 4 * a * t ≤ 4 * (1 / 8) * 1 := by nlinarith only [ha0, ha1, ht0, ht1]
          linarith
        have hle0 : (4 * a * t - 1) * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4at (sq_nonneg s)
        have hm1 : (-1 : ℝ) * s ^ 2 ≤ (4 * a * t - 1) * s ^ 2 := mul_le_mul_of_nonneg_right hgt (sq_nonneg s)
        have hm2 : (4 * a * t - 1) * s ^ 2 * 3 ≤ (4 * a * t - 1) * s ^ 2 * S1 :=
          mul_le_mul_of_nonpos_left hS1_le3 hle0
        linarith
      have h3 : 0 ≤ 2 * a * (1 - 8 * a) * s ^ 2 * S2 := by
        have : 0 ≤ 1 - 8 * a := by linarith
        positivity
      have h4 : -32 * a ^ 2 * s ^ 3 * (v01 * v02 * v12) ≥ -32 * a ^ 2 * s ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hvprod_le1 (by positivity : 0 ≤ 32 * a ^ 2 * s ^ 3)
        linarith
      simp only [Q3]; linarith
    have h6Q : 6 * a * Q3 ≥ -((21 : ℝ) / 8) * s ^ 2 := by
      have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith only [hs0, hs1]
      have h1 : 6 * a * Q3 ≥ -(18 * a) * s ^ 2 - 192 * a ^ 3 * s ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hQ3_lo (by linarith : 0 ≤ 6 * a)
        linarith
      have h2 : 18 * a ≤ 9 / 4 := by linarith
      have h3 : 192 * a ^ 3 ≤ 3 / 8 := by
        have : a ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ ha0.le ha1 3
        linarith
      have h4 : 18 * a * s ^ 2 ≤ (9 / 4) * s ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
      have h5 : 192 * a ^ 3 * s ^ 3 ≤ (3 / 8) * s ^ 2 := by
        calc 192 * a ^ 3 * s ^ 3 ≤ 192 * a ^ 3 * s ^ 2 := mul_le_mul_of_nonneg_left hs3 (by positivity)
          _ ≤ (3 / 8) * s ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
      linarith
    have hpoly : 0 ≤ 5 * (1 + t) - 42 * t * (1 - t) ^ 2 := by
      -- Check 4 subintervals: [0, 1/6], [1/6, 1/5], [1/5, 1/4], [1/4, 1]
      have hmax : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * (1 - x) ^ 2 ≤ 4 / 27 := by
        intro x hx0 hx1
        have hfact : 4 / 27 - x * (1 - x) ^ 2 = (1 / 3 - x) ^ 2 * (4 / 3 - x) := by ring
        have hnn : 0 ≤ (1 / 3 - x) ^ 2 * (4 / 3 - x) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have hinc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 3 → x * (1 - x) ^ 2 ≤ y * (1 - y) ^ 2 := by
        intro x y hx0 hxy hy
        have hfact : y * (1 - y) ^ 2 - x * (1 - x) ^ 2 =
            (y - x) * ((1 / 3 - x) * (5 / 3 - x - y) + (1 / 3 - y) * (4 / 3 - y)) := by ring
        have hpos : 0 ≤ (1 / 3 - x) * (5 / 3 - x - y) + (1 / 3 - y) * (4 / 3 - y) :=
          add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
        have hnn : 0 ≤ (y - x) * ((1 / 3 - x) * (5 / 3 - x - y) + (1 / 3 - y) * (4 / 3 - y)) :=
          mul_nonneg (by linarith) hpos
        linarith
      by_cases hc1 : t ≤ 1 / 6
      · have h := hinc t (1 / 6) ht0 hc1 (by norm_num); norm_num at h; linarith
      · push_neg at hc1
        by_cases hc2 : t ≤ 1 / 5
        · have h := hinc t (1 / 5) ht0 hc2 (by norm_num); norm_num at h; linarith
        · push_neg at hc2
          by_cases hc3 : t ≤ 1 / 4
          · have h := hinc t (1 / 4) ht0 hc3 (by norm_num); norm_num at h; linarith
          · push_neg at hc3
            have h := hmax t ht0 ht1; linarith
    have h32 : 0 ≤ 32 * a ^ 3 * (1 - t ^ 2) := by
      have : 0 ≤ 1 - t ^ 2 := by nlinarith
      positivity
    have hstep : 16 * (t * (beta3 a + 32 * a ^ 3 * (1 - t ^ 2) + 6 * a * Q3) + beta3 a) ≥
        5 * (1 + t) - 42 * t * (1 - t) ^ 2 := by
      have hs_eq : s = 1 - t := rfl
      have h1 : t * (6 * a * Q3) ≥ t * (-((21 : ℝ) / 8) * s ^ 2) := mul_le_mul_of_nonneg_left h6Q ht0
      have h2 : t * beta3 a ≥ t * (5 / 16) := mul_le_mul_of_nonneg_left hbeta3_ge ht0
      have h3 : t * (32 * a ^ 3 * (1 - t ^ 2)) ≥ 0 := mul_nonneg ht0 h32
      rw [hs_eq] at h1
      linarith
    linarith
  · -- Upper bound: E3 ≤ beta3 a
    have htau_hi : u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12 ≤ S1 := (abs_le.mp htau12_abs).2
    have hQ3_hi : 6 * a * Q3 ≤ 36 * a ^ 2 * (1 - 8 * a) * s ^ 2 + (64 / 9) * a ^ 3 * s ^ 3 := by
      have h1 : (4 * a - 1) * s ^ 2 * S1 + 4 * a * s ^ 3 * (u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12) ≤ 0 := by
        have hpos : 0 ≤ 4 * a * s ^ 3 := by positivity
        have hstep : 4 * a * s ^ 3 * (u0 * u1 * v01 + u0 * u2 * v02 + u1 * u2 * v12) ≤ 4 * a * s ^ 3 * S1 :=
          mul_le_mul_of_nonneg_left htau_hi hpos
        have hneg : 4 * a - 1 + 4 * a * s ≤ 0 := by
          have h4as : 4 * a * s ≤ 4 * (1 / 8) * 1 := by
            calc 4 * a * s ≤ 4 * (1 / 8) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
              _ ≤ 4 * (1 / 8) * 1 := mul_le_mul_of_nonneg_left hs1 (by norm_num)
          linarith
        have hprod : (4 * a - 1 + 4 * a * s) * (s ^ 2 * S1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (mul_nonneg (sq_nonneg s) hS1_nn)
        have heq : (4 * a - 1) * s ^ 2 * S1 + 4 * a * s ^ 3 * S1 = (4 * a - 1 + 4 * a * s) * (s ^ 2 * S1) := by ring
        linarith
      have h2 : 2 * a * (1 - 8 * a) * s ^ 2 * S2 ≤ 6 * a * (1 - 8 * a) * s ^ 2 := by
        have hnn : 0 ≤ 2 * a * (1 - 8 * a) * s ^ 2 := by
          have : 0 ≤ 1 - 8 * a := by linarith
          positivity
        have hm := mul_le_mul_of_nonneg_left hS2_le3 hnn
        linarith
      have h3 : -32 * a ^ 2 * s ^ 3 * (v01 * v02 * v12) ≤ (32 / 27) * a ^ 2 * s ^ 3 := by
        have hnn : 0 ≤ 32 * a ^ 2 * s ^ 3 := by positivity
        have hm := mul_le_mul_of_nonneg_left hvprod hnn
        linarith
      have hQle : Q3 ≤ 6 * a * (1 - 8 * a) * s ^ 2 + (32 / 27) * a ^ 2 * s ^ 3 := by
        simp only [Q3]; linarith
      have hm := mul_le_mul_of_nonneg_left hQle (by linarith : 0 ≤ 6 * a)
      linarith
    have hb1 : 32 * a ^ 3 * t * (1 + t) ≤ 1 / 8 := by
      have ha3 : a ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ ha0.le ha1 3
      have ht2 : t * (1 + t) ≤ 2 := by
        calc t * (1 + t) ≤ 1 * (1 + 1) := mul_le_mul ht1 (by linarith) (by linarith) (by norm_num)
          _ = 2 := by norm_num
      have hmul : (32 * a ^ 3) * (t * (1 + t)) ≤ (32 * (1 / 8) ^ 3) * 2 :=
        mul_le_mul (by linarith) ht2 (by positivity) (by norm_num)
      linarith
    have hb2 : 36 * a ^ 2 * (1 - 8 * a) * t * (1 - t) ≤ 1 / 48 := by
      have htt : t * (1 - t) ≤ 1 / 4 := by
        have : 1 / 4 - t * (1 - t) = (t - 1 / 2) ^ 2 := by ring
        linarith [sq_nonneg (t - 1 / 2)]
      have h1 : 0 ≤ 36 * a ^ 2 * (1 - 8 * a) := by
        have : 0 ≤ 1 - 8 * a := by linarith
        positivity
      have h2 : 9 * a ^ 2 * (1 - 8 * a) ≤ 1 / 48 := by
        have hfact : 1 / 48 - 9 * a ^ 2 * (1 - 8 * a) = (a - 1 / 12) ^ 2 * (72 * a + 3) := by ring
        have hnn : 0 ≤ (a - 1 / 12) ^ 2 * (72 * a + 3) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have hmul : (36 * a ^ 2 * (1 - 8 * a)) * (t * (1 - t)) ≤ (36 * a ^ 2 * (1 - 8 * a)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left htt h1
      linarith
    have hb3 : (64 / 9) * a ^ 3 * t * (1 - t) ^ 2 ≤ 1 / 486 := by
      have ha3 : a ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ ha0.le ha1 3
      have htt : t * (1 - t) ^ 2 ≤ 4 / 27 := by
        have hfact : 4 / 27 - t * (1 - t) ^ 2 = (1 / 3 - t) ^ 2 * (4 / 3 - t) := by ring
        have hnn : 0 ≤ (1 / 3 - t) ^ 2 * (4 / 3 - t) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have hpos : 0 ≤ t * (1 - t) ^ 2 := by positivity
      have hmul : ((64 / 9) * a ^ 3) * (t * (1 - t) ^ 2) ≤ ((64 / 9) * (1 / 8) ^ 3) * (4 / 27) :=
        mul_le_mul (by linarith) htt hpos (by norm_num)
      linarith
    have hbracket : 0 ≤ beta3 a - 32 * a ^ 3 * t * (1 + t) -
        36 * a ^ 2 * (1 - 8 * a) * t * (1 - t) - (64 / 9) * a ^ 3 * t * (1 - t) ^ 2 := by
      linarith
    have hfac : beta3 a - t * (beta3 a + 32 * a ^ 3 * (1 - t ^ 2) + 6 * a * Q3) ≥
        (1 - t) * (beta3 a - 32 * a ^ 3 * t * (1 + t) -
          36 * a ^ 2 * (1 - 8 * a) * t * (1 - t) - (64 / 9) * a ^ 3 * t * (1 - t) ^ 2) := by
      have h1 : beta3 a - t * (beta3 a + 32 * a ^ 3 * (1 - t ^ 2) + 6 * a * Q3) ≥
          beta3 a - t * (beta3 a + 32 * a ^ 3 * (1 - t ^ 2) +
            (36 * a ^ 2 * (1 - 8 * a) * s ^ 2 + (64 / 9) * a ^ 3 * s ^ 3)) := by
        have hm := mul_le_mul_of_nonneg_left hQ3_hi ht0
        linarith
      have h2 : beta3 a - t * (beta3 a + 32 * a ^ 3 * (1 - t ^ 2) +
            (36 * a ^ 2 * (1 - 8 * a) * s ^ 2 + (64 / 9) * a ^ 3 * s ^ 3)) =
          (1 - t) * (beta3 a - 32 * a ^ 3 * t * (1 + t) -
            36 * a ^ 2 * (1 - 8 * a) * t * (1 - t) - (64 / 9) * a ^ 3 * t * (1 - t) ^ 2) := by
        simp only [s]; ring
      linarith
    have hnn : 0 ≤ (1 - t) * (beta3 a - 32 * a ^ 3 * t * (1 + t) -
        36 * a ^ 2 * (1 - 8 * a) * t * (1 - t) - (64 / 9) * a ^ 3 * t * (1 - t) ^ 2) :=
      mul_nonneg (by linarith) hbracket
    linarith

/-! #### Regimes II–IV: `a ∈ [1/8, 1/4]` using `(1 - θ*) C_1(a) + θ* C_2(a)` -/

lemma thetaStar_eq_one_of_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ aBreak2) :
    thetaStar a = 1 := by
  unfold thetaStar
  apply min_eq_left
  have hd_pos : 0 < (2 * a) ^ 3 := by positivity
  -- Need 1 ≤ ((1 + √2)/4) * ((c0^3 - d^3) / d^3) ↔ 4 d^3 ≤ (1 + √2)(c0^3 - d^3)
  -- ↔ (4√2 - 3) d^3 ≤ c0^3 (since 4/(1+√2) + 1 = 4(√2 - 1) + 1 = 4√2 - 3)
  have hle : (4 * Real.sqrt 2 - 3) * (2 * a) ^ 3 ≤ (1 - 2 * a) ^ 3 := by
    by_contra hlt; push_neg at hlt
    have := (c0_d_ratio_le_iff ha0 cbrt4s2m3_pos).mp hlt.le
    have hlt2 : aBreak2 < a := by
      -- Strict version: if a ≤ aBreak2 then (1-2a)^3 ≥ (4√2-3)(2a)^3
      by_cases heq : a = aBreak2
      · subst heq; linarith [c0_d_ratio_at_aBreak2]
      · exact lt_of_le_of_ne this (Ne.symm heq)
    linarith
  have h1s2 : (1 + Real.sqrt 2) * (4 * Real.sqrt 2 - 4) = 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hd_pos]
  have hpos : 0 < 1 + Real.sqrt 2 := by linarith [sqrt2_bounds.1]
  nlinarith

lemma thetaStar_eq_formula_of_ge {a : ℝ} (ha0 : 0 < a) (ha : aBreak2 ≤ a) (ha4 : a ≤ 1 / 4) :
    thetaStar a = ((1 + Real.sqrt 2) / 4) * (((1 - 2 * a) ^ 3 - (2 * a) ^ 3) / (2 * a) ^ 3) ∧
    0 ≤ thetaStar a ∧ thetaStar a ≤ 1 := by
  have hd_pos : 0 < (2 * a) ^ 3 := by positivity
  have hle : (1 - 2 * a) ^ 3 ≤ (4 * Real.sqrt 2 - 3) * (2 * a) ^ 3 :=
    (c0_d_ratio_le_iff ha0 cbrt4s2m3_pos).mpr ha
  have h1s2 : (1 + Real.sqrt 2) * (4 * Real.sqrt 2 - 4) = 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hle1 : ((1 + Real.sqrt 2) / 4) * (((1 - 2 * a) ^ 3 - (2 * a) ^ 3) / (2 * a) ^ 3) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hd_pos]
    have hpos : 0 < 1 + Real.sqrt 2 := by linarith [sqrt2_bounds.1]
    nlinarith
  have hnn : 0 ≤ ((1 + Real.sqrt 2) / 4) * (((1 - 2 * a) ^ 3 - (2 * a) ^ 3) / (2 * a) ^ 3) := by
    have hc : 2 * a ≤ 1 - 2 * a := by linarith
    have hc3 : (2 * a) ^ 3 ≤ (1 - 2 * a) ^ 3 := pow_le_pow_left₀ (by linarith) hc 3
    have hpos : 0 < 1 + Real.sqrt 2 := by linarith [sqrt2_bounds.1]
    exact mul_nonneg (by positivity) (div_nonneg (by linarith) hd_pos.le)
  unfold thetaStar
  rw [min_eq_right hle1]
  exact ⟨rfl, hnn, hle1⟩

set_option maxHeartbeats 1200000 in
/-- **Appendix B, Regimes II–IV**: For `a ∈ [1/8, 1/4]`, `t ∈ [0, 1]`, and any distribution `q`
    on `{±1}^3` with `m_U = (1 - t) E_q[x_U]`,
    `|(1 - θ*(a)) E_1 + θ*(a) E_2| ≤ β_{12}(a)`. -/
theorem minimax_regimes234 {a t : ℝ} (ha0 : 1 / 8 ≤ a) (ha1 : a ≤ 1 / 4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (q : (Fin 3 → Bool) → ℝ) (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1) :
    let s := 1 - t
    let m0 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0)
    let m1 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 1)
    let m2 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 2)
    let m01 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1)
    let m02 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 2)
    let m12 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 1) * bitSign (x 2)
    let m012 := s * ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)
    |(1 - thetaStar a) * unanimousTripleCorr 1 a m0 m1 m2 m01 m02 m12 m012 t Finset.univ +
      thetaStar a * unanimousTripleCorr 2 a m0 m1 m2 m01 m02 m12 m012 t Finset.univ| ≤
      beta12 a := by
  intro s m0 m1 m2 m01 m02 m12 m012
  rw [lem_M1_id, lem_M2_id]
  have hord := breakpoints_order
  have hs2 := sqrt2_bounds
  have hapos : 0 < a := by linarith
  set c0 := 1 - 2 * a
  set d := 2 * a
  have hc0_ge_d : d ≤ c0 := by simp only [c0, d]; linarith
  have hd_pos : 0 < d := by simp only [d]; linarith
  have hc0_pos : 0 < c0 := by linarith
  have hc3_ge_d3 : d ^ 3 ≤ c0 ^ 3 := pow_le_pow_left₀ hd_pos.le hc0_ge_d 3
  set u0 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0)
  set u1 := ∑ x : Fin 3 → Bool, q x * bitSign (x 1)
  set u2 := ∑ x : Fin 3 → Bool, q x * bitSign (x 2)
  set v01 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1)
  set v02 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 2)
  set v12 := ∑ x : Fin 3 → Bool, q x * bitSign (x 1) * bitSign (x 2)
  set w := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)
  set S1 := u0 ^ 2 + u1 ^ 2 + u2 ^ 2
  set S2 := v01 ^ 2 + v02 ^ 2 + v12 ^ 2
  set W2 := w ^ 2
  have hmom := lem_moment_ineq q hq_nn hq_sum
  have hparseval : S1 + W2 ≤ 1 + S2 := hmom.1
  have hparity : |S2 - S1| ≤ 3 * (1 - W2) := hmom.2.1
  have hu_le1 : |u0| ≤ 1 ∧ |u1| ≤ 1 ∧ |u2| ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> {
      calc |∑ x : Fin 3 → Bool, q x * bitSign _|
          ≤ ∑ x : Fin 3 → Bool, |q x * bitSign _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin 3 → Bool, q x := by
            apply Finset.sum_congr rfl; intro x _
            rw [abs_mul, abs_bitSign, mul_one, abs_of_nonneg (hq_nn x)]
        _ = 1 := hq_sum }
  have hv_le1 : |v01| ≤ 1 ∧ |v02| ≤ 1 ∧ |v12| ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> {
      calc |∑ x : Fin 3 → Bool, q x * bitSign _ * bitSign _|
          ≤ ∑ x : Fin 3 → Bool, |q x * bitSign _ * bitSign _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin 3 → Bool, q x := by
            apply Finset.sum_congr rfl; intro x _
            rw [abs_mul, abs_mul, abs_bitSign, abs_bitSign, mul_one, mul_one, abs_of_nonneg (hq_nn x)]
        _ = 1 := hq_sum }
  have hw_le1 : |w| ≤ 1 := by
    calc |∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)|
        ≤ ∑ x : Fin 3 → Bool, |q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin 3 → Bool, q x := by
          apply Finset.sum_congr rfl; intro x _
          rw [abs_mul, abs_mul, abs_mul, abs_bitSign, abs_bitSign, abs_bitSign,
              mul_one, mul_one, mul_one, abs_of_nonneg (hq_nn x)]
      _ = 1 := hq_sum
  have hS1_nn : 0 ≤ S1 := by positivity
  have hS1_le3 : S1 ≤ 3 := by
    nlinarith [sq_abs u0, sq_abs u1, sq_abs u2, hu_le1.1, hu_le1.2.1, hu_le1.2.2,
      abs_nonneg u0, abs_nonneg u1, abs_nonneg u2]
  have hS2_nn : 0 ≤ S2 := by positivity
  have hS2_le3 : S2 ≤ 3 := by
    nlinarith [sq_abs v01, sq_abs v02, sq_abs v12, hv_le1.1, hv_le1.2.1, hv_le1.2.2,
      abs_nonneg v01, abs_nonneg v02, abs_nonneg v12]
  have hW2_nn : 0 ≤ W2 := sq_nonneg w
  have hW2_le1 : W2 ≤ 1 := by nlinarith [sq_abs w, hw_le1, abs_nonneg w]
  set α := d * (2 * d ^ 2 - c0 ^ 2)
  set β := d ^ 2 * (c0 - 2 * d)
  set Φ := α * S1 + β * S2 + d ^ 3 * W2
  have hαβ_le0 : α + β ≤ 0 := by
    have : α + β = d * c0 * (d - c0) := by simp only [α, β]; ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd_pos.le hc0_pos.le) (by linarith)
  have hγmα_ge0 : 0 ≤ d ^ 3 - α := by
    have : d ^ 3 - α = d * (c0 - d) * (c0 + d) := by simp only [α]; ring
    rw [this]; exact mul_nonneg (mul_nonneg hd_pos.le (by linarith)) (by linarith)
  -- Sign of α and β
  have hα_sign : (a ≤ aMid → α ≤ 0) ∧ (aMid ≤ a → 0 ≤ α) := by
    have hfac : 2 * d ^ 2 - c0 ^ 2 = (Real.sqrt 2 * d - c0) * (Real.sqrt 2 * d + c0) := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlin : Real.sqrt 2 * d - c0 = 2 * (Real.sqrt 2 + 1) * (a - aMid) := by
      simp only [d, c0, aMid]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hpos1 : 0 < Real.sqrt 2 * d + c0 := by nlinarith
    have hpos2 : 0 < 2 * (Real.sqrt 2 + 1) := by linarith
    constructor
    · intro hle
      have h1 : Real.sqrt 2 * d - c0 ≤ 0 := by
        rw [hlin]; exact mul_nonpos_of_nonneg_of_nonpos hpos2.le (by linarith)
      simp only [α, hfac]
      exact mul_nonpos_of_nonneg_of_nonpos hd_pos.le (mul_nonpos_of_nonpos_of_nonneg h1 hpos1.le)
    · intro hge
      have h1 : 0 ≤ Real.sqrt 2 * d - c0 := by
        rw [hlin]; exact mul_nonneg hpos2.le (by linarith)
      simp only [α, hfac]
      exact mul_nonneg hd_pos.le (mul_nonneg h1 hpos1.le)
  have hβ_sign : (a ≤ 1 / 6 → 0 ≤ β) ∧ (1 / 6 ≤ a → β ≤ 0) := by
    have h1 : c0 - 2 * d = 1 - 6 * a := by simp only [c0, d]; ring
    constructor <;> intro h <;> simp only [β, h1] <;> nlinarith [sq_nonneg d]
  -- Rewrite Emix in terms of Φ
  set θ := thetaStar a
  have hθ_bds : 0 ≤ θ ∧ θ ≤ 1 := by
    by_cases h2 : a ≤ aBreak2
    · rw [show θ = 1 from thetaStar_eq_one_of_le hapos h2]; norm_num
    · push_neg at h2
      exact (thetaStar_eq_formula_of_ge hapos h2.le ha1).2
  have hEmix :
      (1 - θ) * (t * (c0 ^ 3 - d ^ 3)) +
      θ * (t * (c0 ^ 3 - 2 * d ^ 3 + d * (2 * d ^ 2 - c0 ^ 2) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) +
        d ^ 2 * (c0 - 2 * d) * (m01 ^ 2 + m02 ^ 2 + m12 ^ 2) + d ^ 3 * (m012 ^ 2 - t ^ 2))) =
      t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * Φ - d ^ 3 * t ^ 2)) := by
    simp only [Φ, α, β, S1, S2, W2, m0, m1, m2, m01, m02, m12, m012, s, u0, u1, u2, v01, v02, v12, w]
    ring
  rw [hEmix]
  -- Upper envelope on Φ: Φ ≤ d^3 on [3/20, 1/4], and Φ ≤ 3β on [1/8, 3/20]
  have hΦ_hi_ge : 3 / 20 ≤ a → Φ ≤ d ^ 3 := by
    intro h320
    by_cases h16 : a ≤ 1 / 6
    · have hβnn : 0 ≤ β := hβ_sign.1 h16
      have h3β_le : 3 * β ≤ d ^ 3 := by
        simp only [β, c0, d]
        have : d ^ 3 - 3 * d ^ 2 * (1 - 6 * a) = d ^ 2 * (20 * a - 3) := by simp only [d]; ring
        have hnn : 0 ≤ d ^ 2 * (20 * a - 3) := mul_nonneg (sq_nonneg d) (by linarith)
        nlinarith
      have hS2mS1 : S2 - S1 ≤ 3 * (1 - W2) := (abs_le.mp hparity).2
      have hΦeq : Φ = β * (S2 - S1) + (α + β) * S1 + d ^ 3 * W2 := by simp only [Φ]; ring
      rw [hΦeq]
      have h1 : β * (S2 - S1) ≤ β * (3 * (1 - W2)) := mul_le_mul_of_nonneg_left hS2mS1 hβnn
      have h2 : (α + β) * S1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hαβ_le0 hS1_nn
      have h3 : 3 * β * (1 - W2) ≤ d ^ 3 * (1 - W2) := mul_le_mul_of_nonneg_right h3β_le (by linarith)
      linarith
    · push_neg at h16
      by_cases hmid : a ≤ aMid
      · have hαle := hα_sign.1 hmid
        have hβle := hβ_sign.2 h16.le
        simp only [Φ]
        have h1 := mul_nonpos_of_nonpos_of_nonneg hαle hS1_nn
        have h2 := mul_nonpos_of_nonpos_of_nonneg hβle hS2_nn
        have h3 : d ^ 3 * W2 ≤ d ^ 3 := mul_le_of_le_one_right (pow_nonneg hd_pos.le 3) hW2_le1
        linarith
      · push_neg at hmid
        have hαge := hα_sign.2 hmid.le
        have hΦeq : Φ = α * (S1 - S2 + W2) + (α + β) * S2 + (d ^ 3 - α) * W2 := by
          simp only [Φ]; ring
        rw [hΦeq]
        have h1 := mul_nonpos_of_nonpos_of_nonneg hαβ_le0 hS2_nn
        have h2 : α * (S1 - S2 + W2) ≤ α * 1 := mul_le_mul_of_nonneg_left (by linarith only [hparseval]) hαge
        have hd3_ge_α : 0 ≤ d ^ 3 - α := by
          have : d ^ 3 - α = d * (c0 ^ 2 - d ^ 2) := by simp only [α]; ring
          have hc2d2 : d ^ 2 ≤ c0 ^ 2 := pow_le_pow_left₀ hd_pos.le hc0_ge_d 2
          rw [this]; exact mul_nonneg hd_pos.le (by linarith only [hc2d2])
        have h3 : (d ^ 3 - α) * W2 ≤ (d ^ 3 - α) * 1 := mul_le_mul_of_nonneg_left hW2_le1 hd3_ge_α
        linarith only [h1, h2, h3]
  have hΦ_hi_le : a ≤ 3 / 20 → Φ ≤ 3 * β := by
    intro h320
    have h16 : a ≤ 1 / 6 := by linarith
    have hβnn : 0 ≤ β := hβ_sign.1 h16
    have hd3_le : d ^ 3 ≤ 3 * β := by
      have : 3 * β - d ^ 3 = d ^ 2 * (3 - 20 * a) := by simp only [β, c0, d]; ring
      have hnn : 0 ≤ d ^ 2 * (3 - 20 * a) := mul_nonneg (sq_nonneg d) (by linarith)
      linarith
    have hS2mS1 : S2 - S1 ≤ 3 * (1 - W2) := (abs_le.mp hparity).2
    have hΦeq : Φ = β * (S2 - S1) + (α + β) * S1 + d ^ 3 * W2 := by simp only [Φ]; ring
    rw [hΦeq]
    have h1 : β * (S2 - S1) ≤ β * (3 * (1 - W2)) := mul_le_mul_of_nonneg_left hS2mS1 hβnn
    have h2 : (α + β) * S1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hαβ_le0 hS1_nn
    have h3 : d ^ 3 * W2 ≤ 3 * β * W2 := mul_le_mul_of_nonneg_right hd3_le hW2_nn
    linarith only [h1, h2, h3]
  -- Lower envelope on Φ: Φ ≥ L(a)
  set L : ℝ := if a ≤ 1 / 6 then 3 * α else if a ≤ aMid then 3 * (α + β) else 3 * β
  have hΦ_lo : L ≤ Φ := by
    simp only [L, Φ]
    split_ifs with h16 hmid
    · have hαle := hα_sign.1 (by linarith)
      have hβge := hβ_sign.1 h16
      have h1 : 3 * α ≤ α * S1 := by linarith [mul_le_mul_of_nonpos_left hS1_le3 hαle]
      have h2 : 0 ≤ β * S2 := mul_nonneg hβge hS2_nn
      have h3 : 0 ≤ d ^ 3 * W2 := mul_nonneg (pow_nonneg hd_pos.le 3) hW2_nn
      linarith only [h1, h2, h3]
    · have hαle := hα_sign.1 hmid
      have hβle := hβ_sign.2 (by linarith)
      have h1 : 3 * α ≤ α * S1 := by linarith [mul_le_mul_of_nonpos_left hS1_le3 hαle]
      have h2 : 3 * β ≤ β * S2 := by linarith [mul_le_mul_of_nonpos_left hS2_le3 hβle]
      have h3 : 0 ≤ d ^ 3 * W2 := mul_nonneg (pow_nonneg hd_pos.le 3) hW2_nn
      linarith only [h1, h2, h3]
    · have hαge := hα_sign.2 (by linarith)
      have hβle := hβ_sign.2 (by linarith)
      have h1 : 0 ≤ α * S1 := mul_nonneg hαge hS1_nn
      have h2 : 3 * β ≤ β * S2 := by linarith [mul_le_mul_of_nonpos_left hS2_le3 hβle]
      have h3 : 0 ≤ d ^ 3 * W2 := mul_nonneg (pow_nonneg hd_pos.le 3) hW2_nn
      linarith only [h1, h2, h3]
  rw [abs_le]
  constructor
  · -- Lower bound: -beta12 a ≤ Emix
    have hEmix_ge_elo :
        t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) ≤
        t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * Φ - d ^ 3 * t ^ 2)) := by
      have hnn : 0 ≤ t * (θ * (1 - t) ^ 2) := mul_nonneg ht0 (mul_nonneg hθ_bds.1 (sq_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hΦ_lo hnn
      linarith only [hmul]
    suffices hlo : -beta12 a ≤
        t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) by
      linarith
    by_cases h16 : a ≤ 1 / 6
    · -- [1/8, 1/6]: θ = 1, L = 3α, e_lo ≥ 0 ≥ -beta12 a
      have hθ1 : θ = 1 := thetaStar_eq_one_of_le hapos (by linarith)
      have hL : L = 3 * α := if_pos h16
      have h1 : c0 ^ 3 - 2 * d ^ 3 + 3 * α = (1 - 6 * a) ^ 2 := by
        simp only [α, c0, d]; ring
      have hc3_3d3 : 0 ≤ c0 ^ 3 - 3 * d ^ 3 := by
        have hc0 : (2 / 3 : ℝ) ^ 3 ≤ c0 ^ 3 := pow_le_pow_left₀ (by norm_num) (by simp only [c0]; linarith) 3
        have hd3 : d ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hd_pos.le (by simp only [d]; linarith) 3
        norm_num at hc0 hd3; linarith only [hc0, hd3]
      have h2 : 0 ≤ 2 * (c0 ^ 3 - 2 * d ^ 3) - (c0 ^ 3 - d ^ 3) * t := by
        have h1t := mul_le_mul_of_nonneg_left ht1 (by linarith only [hc3_ge_d3] : 0 ≤ c0 ^ 3 - d ^ 3)
        linarith only [hc3_3d3, h1t]
      have helo_eq :
          t * ((1 - 1) * (c0 ^ 3 - d ^ 3) + 1 * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * (3 * α) - d ^ 3 * t ^ 2)) =
          (c0 ^ 3 - 2 * d ^ 3 + 3 * α) * t * (1 - t) ^ 2 +
            t ^ 2 * (2 * (c0 ^ 3 - 2 * d ^ 3) - (c0 ^ 3 - d ^ 3) * t) := by ring
      have helo_nn : 0 ≤ t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) := by
        rw [hθ1, hL, helo_eq, h1]; positivity
      have hb_nn : 0 ≤ beta12 a := by
        unfold beta12
        rw [if_pos (by linarith)]
        have : 1 - 6 * a + 12 * a ^ 2 - 32 * a ^ 3 = c0 ^ 3 - 3 * d ^ 3 := by simp only [c0, d]; ring
        rw [this]; exact hc3_3d3
      linarith
    · push_neg at h16
      by_cases h2 : a ≤ aBreak2
      · -- [1/6, a_2]: θ = 1
        have hθ1 : θ = 1 := thetaStar_eq_one_of_le hapos h2
        rw [hθ1]
        have helo_eq :
            t * ((1 - 1) * (c0 ^ 3 - d ^ 3) + 1 * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) =
            (c0 ^ 3 - 2 * d ^ 3 + L) * t * (1 - t) ^ 2 +
              t ^ 2 * (2 * (c0 ^ 3 - 2 * d ^ 3) - (c0 ^ 3 - d ^ 3) * t) := by ring
        -- Bound c0^3 - 2 d^3 + L ≥ -1/10 on [1/6, a_2]
        have hcoeff_ge : -(1 : ℝ) / 10 ≤ c0 ^ 3 - 2 * d ^ 3 + L := by
          simp only [L, if_neg (not_le.mpr h16)]
          split_ifs with hmid
          · have hid : c0 ^ 3 - 2 * d ^ 3 + 3 * (α + β) = (1 - 4 * a) ^ 3 - (2 * a) ^ 3 := by
              simp only [α, β, c0, d]; ring
            rw [hid]
            have ha_hi : a ≤ 21 / 100 := by linarith
            have h1 : 1 - 4 * a ≥ 16 / 100 := by linarith
            have h2' : 2 * a ≤ 42 / 100 := by linarith
            have h3 : (16 / 100 : ℝ) ^ 3 ≤ (1 - 4 * a) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            have h4 : (2 * a) ^ 3 ≤ (42 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) h2' 3
            norm_num at h3 h4; linarith
          · have hid : c0 ^ 3 - 2 * d ^ 3 + 3 * β = c0 ^ 3 + 3 * c0 * d ^ 2 - 8 * d ^ 3 := by
              simp only [β]; ring
            rw [hid]
            -- Decreasing in d on [0, 1], check at d = 21/50 (a < 21/100)
            have hd_hi : d ≤ 21 / 50 := by simp only [d]; linarith
            have hd_eq : c0 = 1 - d := by simp only [c0, d]
            rw [hd_eq]
            have hval : ((1 - (21 / 50 : ℝ)) ^ 3 + 3 * (1 - 21 / 50) * (21 / 50) ^ 2 - 8 * (21 / 50) ^ 3) =
                -11332 / 125000 := by norm_num
            have hdiff : ((1 - d) ^ 3 + 3 * (1 - d) * d ^ 2 - 8 * d ^ 3) -
                ((1 - (21 / 50 : ℝ)) ^ 3 + 3 * (1 - 21 / 50) * (21 / 50) ^ 2 - 8 * (21 / 50) ^ 3) =
                (21 / 50 - d) * (3 - 6 * (d + 21 / 50) + 12 * (d ^ 2 + d * (21 / 50) + (21 / 50) ^ 2)) := by
              ring
            have hquad : 0 ≤ 3 - 6 * (d + 21 / 50) + 12 * (d ^ 2 + d * (21 / 50) + (21 / 50) ^ 2) := by
              have hq : 3 - 6 * (d + 21 / 50) + 12 * (d ^ 2 + d * (21 / 50) + (21 / 50) ^ 2) =
                  12 * (d - 1 / 25) ^ 2 + 1611 / 625 := by ring
              linarith only [hq, sq_nonneg (d - 1 / 25)]
            have hnn : 0 ≤ (21 / 50 - d) * (3 - 6 * (d + 21 / 50) + 12 * (d ^ 2 + d * (21 / 50) + (21 / 50) ^ 2)) :=
              mul_nonneg (by linarith only [hd_hi]) hquad
            linarith only [hval, hdiff, hnn]
        -- Lower bound beta12 a ≥ 2/135 on [1/6, a_2]
        have hbeta12_ge : (2 : ℝ) / 135 ≤ beta12 a := by
          unfold beta12
          split_ifs with h1
          · -- a ∈ (1/6, a1]: beta12 a = c0^3 - 3 d^3 ≥ 2 d^3 ≥ 2 (1/3)^3 = 2/27 > 2/135
            have : 1 - 6 * a + 12 * a ^ 2 - 32 * a ^ 3 = c0 ^ 3 - 3 * d ^ 3 := by simp only [c0, d]; ring
            rw [this]
            have hc5 : 5 * d ^ 3 ≤ c0 ^ 3 := by
              by_contra hlt; push_neg at hlt
              have := (c0_d_ratio_le_iff hapos (by norm_num : (0 : ℝ) < 5)).mp hlt.le
              by_cases heq : a = aBreak1
              · subst heq; linarith [c0_d_ratio_at_aBreak1]
              · exact absurd (lt_of_le_of_ne this (Ne.symm heq)) (not_lt.mpr h1)
            have hd3 : (1 / 3 : ℝ) ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (by norm_num) (by simp only [d]; linarith) 3
            norm_num at hd3; linarith only [hc5, hd3]
          · -- a ∈ (a1, a2]: beta12 a = (c0^3 - d^3)^2 / (8 d^3) ≥ (4√2 - 4)^2 / 8 * d^3 ≥ (1/3)*(11/30)^3 > 2/135
            have hc4 : (4 * Real.sqrt 2 - 3) * d ^ 3 ≤ c0 ^ 3 := by
              by_contra hlt; push_neg at hlt
              have := (c0_d_ratio_le_iff hapos cbrt4s2m3_pos).mp hlt.le
              by_cases heq : a = aBreak2
              · subst heq; linarith [c0_d_ratio_at_aBreak2]
              · exact absurd (lt_of_le_of_ne this (Ne.symm heq)) (not_lt.mpr h2)
            have hdiff : (4 * Real.sqrt 2 - 4) * d ^ 3 ≤ c0 ^ 3 - d ^ 3 := by linarith only [hc4]
            have hd3_pos : 0 < d ^ 3 := pow_pos hd_pos 3
            have hsq : ((4 * Real.sqrt 2 - 4) * d ^ 3) ^ 2 ≤ (c0 ^ 3 - d ^ 3) ^ 2 := by
              have hnn : 0 ≤ (4 * Real.sqrt 2 - 4) * d ^ 3 := mul_nonneg (by linarith only [hs2.1]) hd3_pos.le
              exact pow_le_pow_left₀ hnn hdiff 2
            have hdiv : ((4 * Real.sqrt 2 - 4) ^ 2 / 8) * d ^ 3 ≤ (c0 ^ 3 - d ^ 3) ^ 2 / (8 * d ^ 3) := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * d ^ 3)]
              have heq : ((4 * Real.sqrt 2 - 4) ^ 2 / 8) * d ^ 3 * (8 * d ^ 3) = ((4 * Real.sqrt 2 - 4) * d ^ 3) ^ 2 := by ring
              linarith only [hsq, heq]
            have ha_gt : (11 : ℝ) / 60 < a := by
              have h5 : (5 : ℝ) ^ ((1 : ℝ) / 3) < 172 / 100 := by
                have hc : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < ((172 : ℝ) / 100) ^ 3 := by rw [cbrt5_cube]; norm_num
                by_contra hge; push Not at hge
                have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 172 / 100) hge 3
                linarith only [hc, this]
              have h11 : (11 : ℝ) / 60 < aBreak1 := by
                unfold aBreak1; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith only [h5]
              linarith only [h11, not_le.mp h1]
            have hd3_lo : (11 / 30 : ℝ) ^ 3 ≤ d ^ 3 :=
              pow_le_pow_left₀ (by norm_num) (by simp only [d]; linarith only [ha_gt]) 3
            have hcst : (1 : ℝ) / 3 ≤ (4 * Real.sqrt 2 - 4) ^ 2 / 8 := by
              have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              have hexp : (4 * Real.sqrt 2 - 4) ^ 2 / 8 = 6 - 4 * Real.sqrt 2 := by linear_combination 2 * hsq2
              linarith only [hexp, hs2.2]
            norm_num at hd3_lo
            have hmul : (1 / 3 : ℝ) * (1331 / 27000) ≤ ((4 * Real.sqrt 2 - 4) ^ 2 / 8) * d ^ 3 :=
              mul_le_mul hcst hd3_lo (by norm_num) (by linarith only [hcst])
            linarith only [hdiv, hmul]
        have htt_max : t * (1 - t) ^ 2 ≤ 4 / 27 := by
          have hfact : 4 / 27 - t * (1 - t) ^ 2 = (1 / 3 - t) ^ 2 * (4 / 3 - t) := by ring
          have hnn : 0 ≤ (1 / 3 - t) ^ 2 * (4 / 3 - t) := mul_nonneg (sq_nonneg _) (by linarith only [ht1])
          linarith only [hfact, hnn]
        have htt_nn : 0 ≤ t * (1 - t) ^ 2 := by positivity
        by_cases hzero : a ≤ aZero
        · -- [1/6, aZero]: c0^3 ≥ 3 d^3 so second term ≥ 0
          have hc3 : 3 * d ^ 3 ≤ c0 ^ 3 := by
            by_contra hlt; push_neg at hlt
            have := (c0_d_ratio_le_iff hapos (by norm_num : (0 : ℝ) < 3)).mp hlt.le
            by_cases heq : a = aZero
            · subst heq; linarith [c0_d_ratio_at_aZero]
            · exact absurd (lt_of_le_of_ne this (Ne.symm heq)) (not_lt.mpr hzero)
          have hsec : 0 ≤ t ^ 2 * (2 * (c0 ^ 3 - 2 * d ^ 3) - (c0 ^ 3 - d ^ 3) * t) := by
            apply mul_nonneg (sq_nonneg t)
            have h1t := mul_le_mul_of_nonneg_left ht1 (by linarith only [hc3_ge_d3] : 0 ≤ c0 ^ 3 - d ^ 3)
            linarith only [hc3, h1t]
          rw [helo_eq]
          have h1 : (-1 / 10 : ℝ) * (t * (1 - t) ^ 2) ≤ (c0 ^ 3 - 2 * d ^ 3 + L) * (t * (1 - t) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff_ge htt_nn
          have h2 : (-1 / 10 : ℝ) * (4 / 27) ≤ (-1 / 10 : ℝ) * (t * (1 - t) ^ 2) :=
            mul_le_mul_of_nonpos_left htt_max (by norm_num)
          have hrew : (c0 ^ 3 - 2 * d ^ 3 + L) * t * (1 - t) ^ 2 = (c0 ^ 3 - 2 * d ^ 3 + L) * (t * (1 - t) ^ 2) := by ring
          linarith only [h1, h2, hrew, hsec, hbeta12_ge]
        · push_neg at hzero
          -- [aZero, a2]: first note L ≥ -3 d^3
          have hL_ge : -3 * d ^ 3 ≤ L := by
            simp only [L, if_neg (not_le.mpr h16)]
            split_ifs with hmid
            · -- [aZero, aMid]: 3(α + β) = 3 d c0 (d - c0) ≥ -3 d^3 ↔ c0 (c0 - d) ≤ d^2
              have hid : 3 * (α + β) + 3 * d ^ 3 = 3 * d * (d ^ 2 + d * c0 - c0 ^ 2) := by
                simp only [α, β]; ring
              have hratio : c0 ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) * d := by
                have hc3 := (c0_d_ratio_le_iff hapos (by norm_num : (0 : ℝ) < 3)).mpr hzero.le
                have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 3) * d) ^ 3 = 3 * d ^ 3 := by
                  rw [mul_pow, cbrt3_cube]
                by_contra hlt; push_neg at hlt
                have : ((3 : ℝ) ^ ((1 : ℝ) / 3) * d) ^ 3 < c0 ^ 3 :=
                  pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
                linarith only [hc3, h3, this]
              have h3hi : (3 : ℝ) ^ ((1 : ℝ) / 3) < 145 / 100 := by
                have hc : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < ((145 : ℝ) / 100) ^ 3 := by rw [cbrt3_cube]; norm_num
                by_contra hge; push Not at hge
                have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 145 / 100) hge 3
                linarith only [hc, this]
              have hc0_le : c0 ≤ (145 / 100) * d :=
                hratio.trans (mul_le_mul_of_nonneg_right h3hi.le hd_pos.le)
              have hquad : 0 ≤ d ^ 2 + d * c0 - c0 ^ 2 := by
                have h1 : c0 * (c0 - d) ≤ ((145 / 100) * d) * ((45 / 100) * d) :=
                  mul_le_mul hc0_le (by linarith only [hc0_le]) (by linarith only [hc0_ge_d]) (by positivity)
                have h2 : ((145 / 100 : ℝ) * d) * ((45 / 100) * d) ≤ d ^ 2 := by
                  have := sq_nonneg d; linarith only [this]
                linarith only [h1, h2]
              have hnn : 0 ≤ 3 * d * (d ^ 2 + d * c0 - c0 ^ 2) := mul_nonneg (by linarith only [hd_pos]) hquad
              linarith only [hid, hnn]
            · -- [aMid, a2]: 3 β = 3 d^2 (c0 - 2 d) ≥ -3 d^3 ↔ c0 ≥ d
              have hid : 3 * β + 3 * d ^ 3 = 3 * d ^ 2 * (c0 - d) := by simp only [β]; ring
              have hnn : 0 ≤ 3 * d ^ 2 * (c0 - d) := mul_nonneg (by positivity) (by linarith only [hc0_ge_d])
              linarith only [hid, hnn]
          by_cases ht23 : t ≤ 2 / 3
          · have h2c5d : 0 ≤ 2 * c0 ^ 3 - 5 * d ^ 3 := by
              have ha_hi : a ≤ 21 / 100 := by linarith
              have hc_lo : (29 / 50 : ℝ) ≤ c0 := by simp only [c0]; linarith
              have hd_hi : d ≤ 21 / 50 := by simp only [d]; linarith
              have hc3 : (29 / 50 : ℝ) ^ 3 ≤ c0 ^ 3 := pow_le_pow_left₀ (by norm_num) hc_lo 3
              have hd3 : d ^ 3 ≤ (21 / 50 : ℝ) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_hi 3
              norm_num at hc3 hd3; linarith only [hc3, hd3]
            have hsec : 0 ≤ t ^ 2 * (2 * (c0 ^ 3 - 2 * d ^ 3) - (c0 ^ 3 - d ^ 3) * t) := by
              apply mul_nonneg (sq_nonneg t)
              have h1t := mul_le_mul_of_nonneg_left ht23 (by linarith only [hc3_ge_d3] : 0 ≤ c0 ^ 3 - d ^ 3)
              linarith only [h2c5d, h1t]
            rw [helo_eq]
            have h1 : (-1 / 10 : ℝ) * (t * (1 - t) ^ 2) ≤ (c0 ^ 3 - 2 * d ^ 3 + L) * (t * (1 - t) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff_ge htt_nn
            have h2 : (-1 / 10 : ℝ) * (4 / 27) ≤ (-1 / 10 : ℝ) * (t * (1 - t) ^ 2) :=
              mul_le_mul_of_nonpos_left htt_max (by norm_num)
            have hrew : (c0 ^ 3 - 2 * d ^ 3 + L) * t * (1 - t) ^ 2 = (c0 ^ 3 - 2 * d ^ 3 + L) * (t * (1 - t) ^ 2) := by ring
            linarith only [h1, h2, hrew, hsec, hbeta12_ge]
          · push_neg at ht23
            -- t ∈ (2/3, 1]: e_lo(t) ≥ e_lo(1) = c0^3 - 3 d^3 ≥ -beta12 a
            have hdiff_fac :
                t * ((1 - 1) * (c0 ^ 3 - d ^ 3) + 1 * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) -
                (c0 ^ 3 - 3 * d ^ 3) =
                (1 - t) * ((3 * d ^ 3 - c0 ^ 3) + d ^ 3 * (t + t ^ 2) + L * t * (1 - t)) := by ring
            have h3dc : 0 ≤ 3 * d ^ 3 - c0 ^ 3 := by
              have := (c0_d_ratio_le_iff hapos (by norm_num : (0 : ℝ) < 3)).mpr hzero.le
              linarith
            have htt1 : t * (1 - t) ≤ 2 / 9 := by nlinarith only [ht23, ht1]
            have ht_sum : 10 / 9 ≤ t + t ^ 2 := by nlinarith only [ht23]
            have hbrack : 0 ≤ (3 * d ^ 3 - c0 ^ 3) + d ^ 3 * (t + t ^ 2) + L * t * (1 - t) := by
              have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith only [ht1])
              have h1 : -3 * d ^ 3 * (t * (1 - t)) ≤ L * (t * (1 - t)) :=
                mul_le_mul_of_nonneg_right hL_ge hnn
              have hd3p : 0 < d ^ 3 := pow_pos hd_pos 3
              have h2 : d ^ 3 * (10 / 9) ≤ d ^ 3 * (t + t ^ 2) :=
                mul_le_mul_of_nonneg_left ht_sum hd3p.le
              have h3 : -3 * d ^ 3 * (2 / 9) ≤ -3 * d ^ 3 * (t * (1 - t)) :=
                mul_le_mul_of_nonpos_left htt1 (by linarith only [hd3p])
              have hrew : L * t * (1 - t) = L * (t * (1 - t)) := by ring
              linarith only [h3dc, h1, h2, h3, hrew, hd3p]
            have hge1 : c0 ^ 3 - 3 * d ^ 3 ≤
                t * ((1 - 1) * (c0 ^ 3 - d ^ 3) + 1 * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) := by
              have hnn := mul_nonneg (by linarith only [ht1] : 0 ≤ 1 - t) hbrack
              linarith only [hdiff_fac, hnn]
            have h1_ge_neg_beta : -beta12 a ≤ c0 ^ 3 - 3 * d ^ 3 := by
              unfold beta12
              have hnot1 : ¬ a ≤ aBreak1 := by
                have hord := breakpoints_order
                linarith only [hzero, hord]
              rw [if_neg hnot1, if_pos h2]
              have hc4 : (4 * Real.sqrt 2 - 3) * d ^ 3 ≤ c0 ^ 3 := by
                by_contra hlt; push_neg at hlt
                have := (c0_d_ratio_le_iff hapos cbrt4s2m3_pos).mp hlt.le
                by_cases heq : a = aBreak2
                · subst heq; linarith [c0_d_ratio_at_aBreak2]
                · exact absurd (lt_of_le_of_ne this (Ne.symm heq)) (not_lt.mpr h2)
              have hR : (4 * Real.sqrt 2 - 4) * d ^ 3 ≤ c0 ^ 3 - d ^ 3 := by linarith only [hc4]
              have hsq2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
                nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
              have hroot : (4 * Real.sqrt 2 - 4) ^ 2 + 8 * (4 * Real.sqrt 2 - 4) - 16 = 0 := by
                have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                nlinarith only [hsq]
              have hquad : 0 ≤ (c0 ^ 3 - d ^ 3) ^ 2 + 8 * d ^ 3 * (c0 ^ 3 - 3 * d ^ 3) := by
                set X := c0 ^ 3 - d ^ 3
                set X0 := (4 * Real.sqrt 2 - 4) * d ^ 3
                have hXeq : X ^ 2 + 8 * d ^ 3 * (c0 ^ 3 - 3 * d ^ 3) =
                    X ^ 2 + 8 * d ^ 3 * X - 16 * (d ^ 3) ^ 2 := by simp only [X]; ring
                have hX0eq : X0 ^ 2 + 8 * d ^ 3 * X0 - 16 * (d ^ 3) ^ 2 = 0 := by
                  simp only [X0]; linear_combination (d ^ 3) ^ 2 * hroot
                rw [hXeq]
                have hd3p : 0 < d ^ 3 := pow_pos hd_pos 3
                have hX0nn : 0 ≤ X0 := mul_nonneg (by linarith only [hsq2_lo]) hd3p.le
                have hXsq : X0 ^ 2 ≤ X ^ 2 := by nlinarith only [hR, hX0nn]
                have hXlin : 8 * d ^ 3 * X0 ≤ 8 * d ^ 3 * X :=
                  mul_le_mul_of_nonneg_left hR (by linarith only [hd3p])
                linarith only [hX0eq, hXsq, hXlin]
              rw [neg_le_iff_add_nonneg]
              have hden : 0 < 8 * d ^ 3 := by positivity
              have hcomb : (c0 ^ 3 - d ^ 3) ^ 2 / (8 * d ^ 3) + (c0 ^ 3 - 3 * d ^ 3) =
                  ((c0 ^ 3 - d ^ 3) ^ 2 + 8 * d ^ 3 * (c0 ^ 3 - 3 * d ^ 3)) / (8 * d ^ 3) := by
                field_simp [hden.ne']
              rw [add_comm]
              change 0 ≤ (c0 ^ 3 - d ^ 3) ^ 2 / (8 * d ^ 3) + (c0 ^ 3 - 3 * d ^ 3)
              rw [hcomb]; exact div_nonneg hquad hden.le
            linarith only [hge1, h1_ge_neg_beta]
      · push_neg at h2
        -- [a_2, 1/4]: θ = ((1 + √2)/4) * (c0^3 - d^3) / d^3, L = 3 β ≥ -3 d^3
        have hord := breakpoints_order
        have hθf := (thetaStar_eq_formula_of_ge hapos h2.le ha1).1
        have hL : L = 3 * β := by
          simp only [L, if_neg (by linarith only [h2, hord] : ¬ a ≤ 1 / 6),
            if_neg (by linarith only [h2, hord] : ¬ a ≤ aMid)]
        have hL_ge : -3 * d ^ 3 ≤ L := by
          rw [hL]
          have : 3 * β + 3 * d ^ 3 = 3 * d ^ 2 * (c0 - d) := by simp only [β]; ring
          have hnn : 0 ≤ 3 * d ^ 2 * (c0 - d) := mul_nonneg (by positivity) (by linarith only [hc0_ge_d])
          linarith only [this, hnn]
        have hβ12 : beta12 a = ((Real.sqrt 2 - 1) / 2) * (c0 ^ 3 - d ^ 3) := by
          unfold beta12
          rw [if_neg (by linarith only [h2, hord] : ¬ a ≤ aBreak1),
            if_neg (by linarith only [h2] : ¬ a ≤ aBreak2)]
        have hθd3 : θ * d ^ 3 = ((1 + Real.sqrt 2) / 4) * (c0 ^ 3 - d ^ 3) := by
          change thetaStar a * (2 * a) ^ 3 = ((1 + Real.sqrt 2) / 4) * ((1 - 2 * a) ^ 3 - (2 * a) ^ 3)
          rw [hθf]
          have hd3ne : (2 * a) ^ 3 ≠ 0 := (pow_pos hd_pos 3).ne'
          field_simp [hd3ne]
        have hat1 : (1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 3 * d ^ 3) = -beta12 a := by
          rw [hβ12]
          have : (1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 3 * d ^ 3) =
              (c0 ^ 3 - d ^ 3) - 2 * (θ * d ^ 3) := by ring
          rw [this, hθd3]; ring
        have hdiff_fac :
            t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * L - d ^ 3 * t ^ 2)) -
            (-beta12 a) =
            (1 - t) * (beta12 a + θ * d ^ 3 * (t + t ^ 2) + θ * L * t * (1 - t)) := by
          have hb_eq : beta12 a = -((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 3 * d ^ 3)) := by
            linarith only [hat1]
          rw [hb_eq]; ring
        have hbrack : 0 ≤ beta12 a + θ * d ^ 3 * (t + t ^ 2) + θ * L * t * (1 - t) := by
          have h1 : θ * (-3 * d ^ 3) * t * (1 - t) ≤ θ * L * t * (1 - t) := by
            have hnn : 0 ≤ θ * t * (1 - t) := mul_nonneg (mul_nonneg hθ_bds.1 ht0) (by linarith only [ht1])
            have hmul := mul_le_mul_of_nonneg_right hL_ge hnn
            linarith only [hmul]
          have h2' : beta12 a + θ * d ^ 3 * (t + t ^ 2) + θ * (-3 * d ^ 3) * t * (1 - t) =
              (c0 ^ 3 - d ^ 3) * ((Real.sqrt 2 - 1) / 2 + ((1 + Real.sqrt 2) / 4) * (4 * t ^ 2 - 2 * t)) := by
            rw [hβ12]
            have : θ * (-3 * d ^ 3) * t * (1 - t) = -3 * (θ * d ^ 3) * t * (1 - t) := by ring
            rw [this, hθd3]; ring
          have h4t : -(1 : ℝ) / 4 ≤ 4 * t ^ 2 - 2 * t := by nlinarith only [sq_nonneg (2 * t - 1 / 2)]
          have hsq2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
            nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
          have hpos_coeff : 0 ≤ (Real.sqrt 2 - 1) / 2 + ((1 + Real.sqrt 2) / 4) * (4 * t ^ 2 - 2 * t) := by
            have hmul : ((1 + Real.sqrt 2) / 4) * (-(1 : ℝ) / 4) ≤ ((1 + Real.sqrt 2) / 4) * (4 * t ^ 2 - 2 * t) :=
              mul_le_mul_of_nonneg_left h4t (by linarith only [hsq2_lo])
            linarith only [hmul, hsq2_lo]
          have hnn : 0 ≤ (c0 ^ 3 - d ^ 3) * ((Real.sqrt 2 - 1) / 2 + ((1 + Real.sqrt 2) / 4) * (4 * t ^ 2 - 2 * t)) :=
            mul_nonneg (by linarith only [hc3_ge_d3]) hpos_coeff
          linarith only [h1, h2', hnn]
        have hnn := mul_nonneg (by linarith only [ht1] : 0 ≤ 1 - t) hbrack
        linarith only [hdiff_fac, hnn]
  · -- Upper bound: Emix ≤ beta12 a
    by_cases h320 : a ≤ 3 / 20
    · -- [1/8, 3/20]: θ = 1, Φ ≤ 3 β, beta12 a = c0^3 - 3 d^3
      have hθ1 : θ = 1 := thetaStar_eq_one_of_le hapos (by linarith)
      have hΦ := hΦ_hi_le h320
      have hb12 : beta12 a = c0 ^ 3 - 3 * d ^ 3 := by
        unfold beta12; rw [if_pos (by linarith)]; simp only [c0, d]; ring
      rw [hθ1, hb12]
      have hfac :
          (c0 ^ 3 - 3 * d ^ 3) -
          t * ((1 - 1) * (c0 ^ 3 - d ^ 3) + 1 * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * Φ - d ^ 3 * t ^ 2)) ≥
          (1 - t) * ((c0 ^ 3 - 3 * d ^ 3) - d ^ 3 * t * (1 + t) - 3 * β * t * (1 - t)) := by
        have h1 : t * (1 - t) ^ 2 * Φ ≤ t * (1 - t) ^ 2 * (3 * β) :=
          mul_le_mul_of_nonneg_left hΦ (by positivity)
        have hident :
            ((c0 ^ 3 - 3 * d ^ 3) -
              t * ((1 - 1) * (c0 ^ 3 - d ^ 3) + 1 * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * Φ - d ^ 3 * t ^ 2))) -
            (1 - t) * ((c0 ^ 3 - 3 * d ^ 3) - d ^ 3 * t * (1 + t) - 3 * β * t * (1 - t)) =
            t * (1 - t) ^ 2 * (3 * β) - t * (1 - t) ^ 2 * Φ := by ring
        linarith only [h1, hident]
      have hc0_lo : (7 / 10 : ℝ) ≤ c0 := by simp only [c0]; linarith only [h320]
      have hd_hi : d ≤ 3 / 10 := by simp only [d]; linarith only [h320]
      have hc3 : (7 / 10 : ℝ) ^ 3 ≤ c0 ^ 3 := pow_le_pow_left₀ (by norm_num) hc0_lo 3
      have hd3 : d ^ 3 ≤ (3 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_hi 3
      have hβ_hi : β ≤ (3 / 10 : ℝ) ^ 2 * (1 / 4) := by
        simp only [β]
        have h1 : d ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_hi 2
        have h2 : c0 - 2 * d ≤ 1 / 4 := by simp only [c0, d]; linarith only [ha0]
        have h3 : 0 ≤ c0 - 2 * d := by simp only [c0, d]; linarith only [h320]
        exact mul_le_mul h1 h2 h3 (by norm_num)
      have hβ_nn : 0 ≤ β := hβ_sign.1 (by linarith only [h320])
      have htt : t * (1 - t) ≤ 1 / 4 := by nlinarith only [sq_nonneg (t - 1 / 2)]
      have ht1t : t * (1 + t) ≤ 2 := by nlinarith only [ht0, ht1]
      have hbrack : 0 ≤ (c0 ^ 3 - 3 * d ^ 3) - d ^ 3 * t * (1 + t) - 3 * β * t * (1 - t) := by
        norm_num at hc3 hd3 hβ_hi
        have hd3p : 0 < d ^ 3 := pow_pos hd_pos 3
        have hterm1 : d ^ 3 * (t * (1 + t)) ≤ (27 / 1000 : ℝ) * 2 :=
          mul_le_mul hd3 ht1t (by nlinarith only [ht0]) (by norm_num)
        have hterm2 : 3 * β * (t * (1 - t)) ≤ 3 * (9 / 400 : ℝ) * (1 / 4) :=
          mul_le_mul (by linarith only [hβ_hi]) htt (mul_nonneg ht0 (by linarith only [ht1])) (by norm_num)
        have hr1 : d ^ 3 * t * (1 + t) = d ^ 3 * (t * (1 + t)) := by ring
        have hr2 : 3 * β * t * (1 - t) = 3 * β * (t * (1 - t)) := by ring
        linarith only [hc3, hd3, hterm1, hterm2, hr1, hr2]
      have hnn := mul_nonneg (by linarith only [ht1] : 0 ≤ 1 - t) hbrack
      linarith only [hfac, hnn]
    · push_neg at h320
      -- [3/20, 1/4]: Φ ≤ d^3, so Emix ≤ t * ((c0^3 - d^3) - 2 θ d^3 t)
      have hΦ := hΦ_hi_ge h320.le
      have hstep :
          t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * Φ - d ^ 3 * t ^ 2)) ≤
          t * ((c0 ^ 3 - d ^ 3) - 2 * θ * d ^ 3 * t) := by
        have h1 : (1 - t) ^ 2 * Φ ≤ (1 - t) ^ 2 * d ^ 3 :=
          mul_le_mul_of_nonneg_left hΦ (sq_nonneg _)
        have h2 : 0 ≤ t * θ := mul_nonneg ht0 hθ_bds.1
        have h3 := mul_le_mul_of_nonneg_left h1 h2
        have hident :
            t * ((c0 ^ 3 - d ^ 3) - 2 * θ * d ^ 3 * t) -
            t * ((1 - θ) * (c0 ^ 3 - d ^ 3) + θ * (c0 ^ 3 - 2 * d ^ 3 + (1 - t) ^ 2 * Φ - d ^ 3 * t ^ 2)) =
            t * θ * ((1 - t) ^ 2 * d ^ 3) - t * θ * ((1 - t) ^ 2 * Φ) := by ring
        linarith only [h3, hident]
      suffices hhi : t * ((c0 ^ 3 - d ^ 3) - 2 * θ * d ^ 3 * t) ≤ beta12 a by linarith
      by_cases h1 : a ≤ aBreak1
      · -- [3/20, a_1]: θ = 1, c0^3 - d^3 ≥ 4 d^3, max at t = 1 gives c0^3 - 3 d^3 = beta12 a
        have hθ1 : θ = 1 := thetaStar_eq_one_of_le hapos (by linarith)
        have hb12 : beta12 a = c0 ^ 3 - 3 * d ^ 3 := by
          unfold beta12; rw [if_pos h1]; simp only [c0, d]; ring
        have hc5 : 5 * d ^ 3 ≤ c0 ^ 3 := by
          by_contra hlt; push_neg at hlt
          have := (c0_d_ratio_le_iff hapos (by norm_num : (0 : ℝ) < 5)).mp hlt.le
          by_cases heq : a = aBreak1
          · subst heq; linarith [c0_d_ratio_at_aBreak1]
          · exact absurd (lt_of_le_of_ne this (Ne.symm heq)) (not_lt.mpr h1)
        rw [hθ1, hb12]
        have hfac : (c0 ^ 3 - 3 * d ^ 3) - t * ((c0 ^ 3 - d ^ 3) - 2 * 1 * d ^ 3 * t) =
            (1 - t) * ((c0 ^ 3 - 3 * d ^ 3) - 2 * d ^ 3 * t) := by ring
        have hnn : 0 ≤ (1 - t) * ((c0 ^ 3 - 3 * d ^ 3) - 2 * d ^ 3 * t) :=
          mul_nonneg (by linarith only [ht1]) (by nlinarith only [hc5, ht1, pow_pos hd_pos 3])
        linarith only [hfac, hnn]
      · push_neg at h1
        have hsq_bound : ∀ (X A : ℝ), 0 < A → t * (X - 2 * A * t) ≤ X ^ 2 / (8 * A) := by
          intro X A hA
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * A)]
          nlinarith only [sq_nonneg (X - 4 * A * t)]
        by_cases h2 : a ≤ aBreak2
        · have hθ1 : θ = 1 := thetaStar_eq_one_of_le hapos h2
          have hb12 : beta12 a = (c0 ^ 3 - d ^ 3) ^ 2 / (8 * d ^ 3) := by
            unfold beta12; rw [if_neg (not_le.mpr h1), if_pos h2]
          rw [hθ1, hb12]
          simpa using hsq_bound (c0 ^ 3 - d ^ 3) (d ^ 3) (pow_pos hd_pos 3)
        · push_neg at h2
          have hθf := (thetaStar_eq_formula_of_ge hapos h2.le ha1).1
          have hb12 : beta12 a = ((Real.sqrt 2 - 1) / 2) * (c0 ^ 3 - d ^ 3) := by
            unfold beta12; rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
          by_cases ha_eq : a = 1 / 4
          · subst ha_eq
            have hc0d : c0 ^ 3 - d ^ 3 = 0 := by simp only [c0, d]; norm_num
            rw [hb12, hc0d]; simp only [mul_zero, zero_sub]
            have : 0 ≤ t * (2 * θ * d ^ 3 * t) :=
              mul_nonneg ht0 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hθ_bds.1) (pow_nonneg hd_pos.le 3)) ht0)
            linarith only [this]
          · have ha_lt : a < 1 / 4 := lt_of_le_of_ne ha1 ha_eq
            have hc3_gt : d ^ 3 < c0 ^ 3 := pow_lt_pow_left₀ (by simp only [c0, d]; linarith only [ha_lt]) hd_pos.le (by norm_num)
            have hθd3 : θ * d ^ 3 = ((1 + Real.sqrt 2) / 4) * (c0 ^ 3 - d ^ 3) := by
              change thetaStar a * (2 * a) ^ 3 = ((1 + Real.sqrt 2) / 4) * ((1 - 2 * a) ^ 3 - (2 * a) ^ 3)
              rw [hθf]
              have hd3ne : (2 * a) ^ 3 ≠ 0 := (pow_pos hd_pos 3).ne'
              field_simp [hd3ne]
            have hApos : 0 < θ * d ^ 3 := by rw [hθd3]; positivity
            have h1' := hsq_bound (c0 ^ 3 - d ^ 3) (θ * d ^ 3) hApos
            have hrhs : (c0 ^ 3 - d ^ 3) ^ 2 / (8 * (θ * d ^ 3)) = beta12 a := by
              rw [hθd3, hb12]
              have hne : c0 ^ 3 - d ^ 3 ≠ 0 := by linarith only [hc3_gt]
              have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              have hpos : 1 + Real.sqrt 2 ≠ 0 := by
                have := Real.sqrt_nonneg 2
                linarith only [this]
              field_simp [hne, hpos]
              have hgoal : ((1 - 2 * a) ^ 3 - (2 * a) ^ 3) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) =
                  (1 - 2 * a) ^ 3 - (2 * a) ^ 3 := by
                have h1s2 : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith only [hsq]
                linear_combination ((1 - 2 * a) ^ 3 - (2 * a) ^ 3) * h1s2
              nlinarith only [hsq, hgoal]
            linarith only [h1', hrhs]

/-! #### Exact values, strict improvement over Gál–Mills, monotonicity, and continuity -/

theorem Pnl_at_eighth : Pnl (1 / 8) = 21 / 32 := by
  unfold Pnl betaNL beta3 beta12
  have hord := breakpoints_order
  have h1 : (1 : ℝ) / 8 ≤ aBreak1 := by linarith
  rw [min_self, if_pos h1]
  norm_num

theorem Pnl_at_fifth : Pnl (1 / 5) = 8361 / 16000 := by
  unfold Pnl betaNL beta3 beta12
  have hord := breakpoints_order
  have hmin : min ((1 : ℝ) / 5) (1 / 8) = 1 / 8 := min_eq_right (by norm_num)
  rw [hmin, if_neg (by linarith), if_pos (by linarith)]
  norm_num

theorem Pnl_at_quarter : Pnl (1 / 4) = 1 / 2 := by
  unfold Pnl betaNL beta3 beta12
  have hord := breakpoints_order
  have hmin : min ((1 : ℝ) / 4) (1 / 8) = 1 / 8 := min_eq_right (by norm_num)
  rw [hmin, if_neg (by linarith), if_neg (by linarith)]
  norm_num

theorem Pnl_lt_Pgm {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : Pnl δ < Pgm δ := by
  unfold Pnl Pgm betaNL
  suffices h : min (beta3 (min δ (1 / 8))) (beta12 δ) < (1 - 2 * δ) ^ 3 by linarith
  by_cases h8 : δ ≤ 1 / 8
  · apply lt_of_le_of_lt (min_le_left _ _)
    rw [min_eq_left h8]; unfold beta3
    have : (1 - 2 * δ) ^ 3 - (1 - 6 * δ + 12 * δ ^ 2 - 64 * δ ^ 3) = 56 * δ ^ 3 := by ring
    have : 0 < 56 * δ ^ 3 := by positivity
    linarith
  · push_neg at h8
    apply lt_of_le_of_lt (min_le_right _ _)
    unfold beta12
    have hord := breakpoints_order
    have hs2 := sqrt2_bounds
    split_ifs with h1 h2
    · have : (1 - 2 * δ) ^ 3 - (1 - 6 * δ + 12 * δ ^ 2 - 32 * δ ^ 3) = 24 * δ ^ 3 := by ring
      have : 0 < 24 * δ ^ 3 := by positivity
      linarith
    · -- ((c0^3 - d^3)^2) / (8 d^3) < c0^3 on (a1, a2]
      set c0 := 1 - 2 * δ
      set d := 2 * δ
      have hd_pos : 0 < d := by simp only [d]; linarith
      have hc0_gt : d ≤ c0 := by simp only [c0, d]; linarith
      have hc5 : c0 ^ 3 ≤ 5 * d ^ 3 := (c0_d_ratio_le_iff hδ0 (by norm_num : (0 : ℝ) < 5)).mpr (by
        have h1 : aBreak1 ≤ δ := le_of_not_ge h1
        exact h1)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * d ^ 3)]
      -- Need (c0^3 - d^3)^2 < 8 d^3 c0^3 ↔ (c0^3)^2 - 10 d^3 c0^3 + (d^3)^2 < 0
      have hd3_pos : 0 < d ^ 3 := pow_pos hd_pos 3
      have hc3_ge : d ^ 3 ≤ c0 ^ 3 := pow_le_pow_left₀ hd_pos.le hc0_gt 3
      nlinarith
    · -- ((√2 - 1)/2) (c0^3 - d^3) < c0^3
      have hc0_pos : 0 < 1 - 2 * δ := by linarith
      have hd_pos : 0 < 2 * δ := by linarith
      have : 0 < (2 * δ) ^ 3 := by positivity
      have : 0 < (1 - 2 * δ) ^ 3 := by positivity
      nlinarith

lemma beta12_continuousOn : ContinuousOn beta12 (Set.Ioc 0 (1 / 4)) := by
  have hord := breakpoints_order
  have hs2 := sqrt2_bounds
  -- Agreement at aBreak1 and aBreak2
  have hjoin1 : 1 - 6 * aBreak1 + 12 * aBreak1 ^ 2 - 32 * aBreak1 ^ 3 =
      ((1 - 2 * aBreak1) ^ 3 - (2 * aBreak1) ^ 3) ^ 2 / (8 * (2 * aBreak1) ^ 3) := by
    have h1 : 1 - 6 * aBreak1 + 12 * aBreak1 ^ 2 - 32 * aBreak1 ^ 3 =
        (1 - 2 * aBreak1) ^ 3 - 3 * (2 * aBreak1) ^ 3 := by ring
    rw [h1, c0_d_ratio_at_aBreak1]
    have hab1 : 0 < aBreak1 := by linarith
    have hd : (2 * aBreak1) ^ 3 ≠ 0 := by positivity
    field_simp [hd]; ring
  have hjoin2 : ((1 - 2 * aBreak2) ^ 3 - (2 * aBreak2) ^ 3) ^ 2 / (8 * (2 * aBreak2) ^ 3) =
      ((Real.sqrt 2 - 1) / 2) * ((1 - 2 * aBreak2) ^ 3 - (2 * aBreak2) ^ 3) := by
    rw [c0_d_ratio_at_aBreak2]
    have hab2 : 0 < aBreak2 := by linarith
    have hd : (2 * aBreak2) ^ 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hd]
    nlinarith
  -- Piece 12: continuous on (0, a2] via ContinuousOn.if_le
  set f1 : ℝ → ℝ := fun a => 1 - 6 * a + 12 * a ^ 2 - 32 * a ^ 3
  set f2 : ℝ → ℝ := fun a => ((1 - 2 * a) ^ 3 - (2 * a) ^ 3) ^ 2 / (8 * (2 * a) ^ 3)
  set f3 : ℝ → ℝ := fun a => ((Real.sqrt 2 - 1) / 2) * ((1 - 2 * a) ^ 3 - (2 * a) ^ 3)
  have hf1 : ContinuousOn f1 (Set.Ioc 0 (1 / 4)) :=
    (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))).sub
      (continuousOn_const.mul (continuousOn_id.pow 3)))
  have hf2 : ContinuousOn f2 (Set.Ioc 0 (1 / 4)) := by
    intro a ha
    have hne : 8 * (2 * a) ^ 3 ≠ 0 := by have := ha.1; positivity
    exact ((continuous_const.sub (continuous_const.mul continuous_id) |>.pow 3 |>.sub
      ((continuous_const.mul continuous_id).pow 3) |>.pow 2).continuousWithinAt.div
      ((continuous_const.mul ((continuous_const.mul continuous_id).pow 3)).continuousWithinAt) hne)
  have hf3 : ContinuousOn f3 (Set.Ioc 0 (1 / 4)) :=
    continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 3).sub
      ((continuousOn_const.mul continuousOn_id).pow 3))
  -- Helper: pasting two ContinuousOn functions at a threshold c ∈ (0, 1/4)
  have hpast : ∀ (f g : ℝ → ℝ) (c : ℝ),
      ContinuousOn f (Set.Ioc 0 (1 / 4)) → ContinuousOn g (Set.Ioc 0 (1 / 4)) →
      0 < c → c < 1 / 4 → f c = g c →
      ContinuousOn (fun a => if a ≤ c then f a else g a) (Set.Ioc 0 (1 / 4)) := by
    intro f g c hf hg hc0 hc1 hfcg
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases lt_trichotomy a c with hlt | rfl | hgt
    · have hfa := Metric.continuousWithinAt_iff.mp (hf a ha) ε hε
      rcases hfa with ⟨δ1, hδ1, h1⟩
      refine ⟨min δ1 (c - a), lt_min hδ1 (sub_pos.mpr hlt), fun b hb hdist => ?_⟩
      have hbc : b ≤ c := by
        have : |b - a| < c - a := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp this).2]
      simp only [if_pos hlt.le, if_pos hbc]
      exact h1 hb (lt_of_lt_of_le hdist (min_le_left _ _))
    · have hfa := Metric.continuousWithinAt_iff.mp (hf a ha) ε hε
      have hga := Metric.continuousWithinAt_iff.mp (hg a ha) ε hε
      rcases hfa with ⟨δ1, hδ1, h1⟩
      rcases hga with ⟨δ2, hδ2, h2⟩
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun b hb hdist => ?_⟩
      by_cases hbc : b ≤ a
      · simp only [if_pos (le_refl a), if_pos hbc]
        exact h1 hb (lt_of_lt_of_le hdist (min_le_left _ _))
      · simp only [if_pos (le_refl a), if_neg hbc, hfcg]
        exact h2 hb (lt_of_lt_of_le hdist (min_le_right _ _))
    · have hga := Metric.continuousWithinAt_iff.mp (hg a ha) ε hε
      rcases hga with ⟨δ1, hδ1, h1⟩
      refine ⟨min δ1 (a - c), lt_min hδ1 (sub_pos.mpr hgt), fun b hb hdist => ?_⟩
      have hbc : ¬ b ≤ c := by
        have : |b - a| < a - c := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp this).1]
      simp only [if_neg (not_le.mpr hgt), if_neg hbc]
      exact h1 hb (lt_of_lt_of_le hdist (min_le_left _ _))
  -- Combine f2 and f3 at aBreak2, then f1 and (f2/f3) at aBreak1
  set g23 : ℝ → ℝ := fun a => if a ≤ aBreak2 then f2 a else f3 a
  have hg23 : ContinuousOn g23 (Set.Ioc 0 (1 / 4)) :=
    hpast f2 f3 aBreak2 hf2 hf3 (by linarith) (by linarith) hjoin2
  have heq_beta12 : beta12 = fun a => if a ≤ aBreak1 then f1 a else g23 a := rfl
  rw [heq_beta12]
  exact hpast f1 g23 aBreak1 hf1 hg23 (by linarith) (by linarith) (by
    simp only [g23, if_pos (by linarith : aBreak1 ≤ aBreak2)]; exact hjoin1)

theorem Pnl_continuousOn : ContinuousOn Pnl (Set.Ioc 0 (1 / 4)) := by
  unfold Pnl betaNL
  have hmin : ContinuousOn (fun δ : ℝ => min δ (1 / 8)) (Set.Ioc 0 (1 / 4)) :=
    continuousOn_id.inf continuousOn_const
  have h1 : ContinuousOn (fun δ : ℝ => beta3 (min δ (1 / 8))) (Set.Ioc 0 (1 / 4)) :=
    (((continuousOn_const.sub (continuousOn_const.mul hmin)).add
      (continuousOn_const.mul (hmin.pow 2))).sub
      (continuousOn_const.mul (hmin.pow 3)))
  exact (continuousOn_const.add (h1.inf beta12_continuousOn)).div_const 2

theorem Pnl_antitoneOn : AntitoneOn Pnl (Set.Ioc 0 (1 / 4)) := by
  -- Show beta3(min · (1/8)) and beta12 are both antitone on (0, 1/4]
  have hord := breakpoints_order
  have hs2 := sqrt2_bounds
  have hbeta3_anti : AntitoneOn (fun δ : ℝ => beta3 (min δ (1 / 8))) (Set.Ioc 0 (1 / 4)) := by
    intro x hx y hy hxy
    set u := min x (1 / 8)
    set v := min y (1 / 8)
    have huv : u ≤ v := min_le_min hxy le_rfl
    have hu0 : 0 < u := lt_min hx.1 (by norm_num)
    have hv8 : v ≤ 1 / 8 := min_le_right _ _
    unfold beta3
    have hdiff : (1 - 6 * u + 12 * u ^ 2 - 64 * u ^ 3) - (1 - 6 * v + 12 * v ^ 2 - 64 * v ^ 3) =
        (v - u) * (6 - 12 * (u + v) + 64 * (u ^ 2 + u * v + v ^ 2)) := by ring
    have hpos : 0 ≤ 6 - 12 * (u + v) + 64 * (u ^ 2 + u * v + v ^ 2) := by
      have : u + v ≤ 1 / 4 := by linarith
      nlinarith [sq_nonneg (u - v)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ v - u) hpos]
  have hf1_anti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 4 →
      1 - 6 * y + 12 * y ^ 2 - 32 * y ^ 3 ≤ 1 - 6 * x + 12 * x ^ 2 - 32 * x ^ 3 := by
    intro x y hx0 hxy hy
    have hdiff : (1 - 6 * x + 12 * x ^ 2 - 32 * x ^ 3) - (1 - 6 * y + 12 * y ^ 2 - 32 * y ^ 3) =
        (y - x) * (6 - 12 * (x + y) + 32 * (x ^ 2 + x * y + y ^ 2)) := by ring
    have hpos : 0 ≤ 6 - 12 * (x + y) + 32 * (x ^ 2 + x * y + y ^ 2) := by
      have : x + y ≤ 1 / 2 := by linarith
      nlinarith [sq_nonneg (x - y)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ y - x) hpos]
  have hf2_anti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 4 →
      ((1 - 2 * y) ^ 3 - (2 * y) ^ 3) ^ 2 / (8 * (2 * y) ^ 3) ≤
      ((1 - 2 * x) ^ 3 - (2 * x) ^ 3) ^ 2 / (8 * (2 * x) ^ 3) := by
    intro x y hx0 hxy hy
    have hx_d : 0 < 2 * x := by linarith
    have hy_d : 0 < 2 * y := by linarith
    have hc_y : 0 ≤ (1 - 2 * y) ^ 3 - (2 * y) ^ 3 := by
      have : 2 * y ≤ 1 - 2 * y := by linarith
      linarith [pow_le_pow_left₀ hy_d.le this 3]
    have hnum : (1 - 2 * y) ^ 3 - (2 * y) ^ 3 ≤ (1 - 2 * x) ^ 3 - (2 * x) ^ 3 := by
      have h1 : (1 - 2 * y) ^ 3 ≤ (1 - 2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h2 : (2 * x) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ hx_d.le (by linarith) 3
      linarith
    have hnum2 : ((1 - 2 * y) ^ 3 - (2 * y) ^ 3) ^ 2 ≤ ((1 - 2 * x) ^ 3 - (2 * x) ^ 3) ^ 2 := by
      nlinarith
    have hden : 8 * (2 * x) ^ 3 ≤ 8 * (2 * y) ^ 3 := by
      have : (2 * x) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ hx_d.le (by linarith) 3
      linarith
    exact div_le_div₀ (sq_nonneg _) hnum2 (by positivity) hden
  have hf3_anti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 4 →
      ((Real.sqrt 2 - 1) / 2) * ((1 - 2 * y) ^ 3 - (2 * y) ^ 3) ≤
      ((Real.sqrt 2 - 1) / 2) * ((1 - 2 * x) ^ 3 - (2 * x) ^ 3) := by
    intro x y hx0 hxy hy
    have h1 : (1 - 2 * y) ^ 3 ≤ (1 - 2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : (2 * x) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  have hjoin1 : 1 - 6 * aBreak1 + 12 * aBreak1 ^ 2 - 32 * aBreak1 ^ 3 =
      ((1 - 2 * aBreak1) ^ 3 - (2 * aBreak1) ^ 3) ^ 2 / (8 * (2 * aBreak1) ^ 3) := by
    have h1 : 1 - 6 * aBreak1 + 12 * aBreak1 ^ 2 - 32 * aBreak1 ^ 3 =
        (1 - 2 * aBreak1) ^ 3 - 3 * (2 * aBreak1) ^ 3 := by ring
    rw [h1, c0_d_ratio_at_aBreak1]
    have hab1 : 0 < aBreak1 := by linarith
    have hd : (2 * aBreak1) ^ 3 ≠ 0 := by positivity
    field_simp [hd]; ring
  have hjoin2 : ((1 - 2 * aBreak2) ^ 3 - (2 * aBreak2) ^ 3) ^ 2 / (8 * (2 * aBreak2) ^ 3) =
      ((Real.sqrt 2 - 1) / 2) * ((1 - 2 * aBreak2) ^ 3 - (2 * aBreak2) ^ 3) := by
    rw [c0_d_ratio_at_aBreak2]
    have hab2 : 0 < aBreak2 := by linarith
    have hd : (2 * aBreak2) ^ 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hd]; nlinarith
  have hbeta12_anti : AntitoneOn beta12 (Set.Ioc 0 (1 / 4)) := by
    intro x hx y hy hxy
    unfold beta12
    by_cases hy1 : y ≤ aBreak1
    · have hx1 : x ≤ aBreak1 := hxy.trans hy1
      simp only [if_pos hy1, if_pos hx1]; exact hf1_anti x y hx.1 hxy hy.2
    · by_cases hy2 : y ≤ aBreak2
      · by_cases hx1 : x ≤ aBreak1
        · simp only [if_neg hy1, if_pos hy2, if_pos hx1]
          exact (hf2_anti aBreak1 y (by linarith) (by linarith) hy.2).trans
            (hjoin1.symm ▸ hf1_anti x aBreak1 hx.1 hx1 (by linarith))
        · have hx2 : x ≤ aBreak2 := hxy.trans hy2
          simp only [if_neg hy1, if_pos hy2, if_neg hx1, if_pos hx2]
          exact hf2_anti x y hx.1 hxy hy.2
      · by_cases hx1 : x ≤ aBreak1
        · simp only [if_neg hy1, if_neg hy2, if_pos hx1]
          have h1 := hf3_anti aBreak2 y (by linarith) (by linarith) hy.2
          have h2 := hf2_anti aBreak1 aBreak2 (by linarith) (by linarith) (by linarith)
          have h3 := hf1_anti x aBreak1 hx.1 hx1 (by linarith)
          linarith
        · by_cases hx2 : x ≤ aBreak2
          · simp only [if_neg hy1, if_neg hy2, if_neg hx1, if_pos hx2]
            have h1 := hf3_anti aBreak2 y (by linarith) (by linarith) hy.2
            have h2 := hf2_anti x aBreak2 hx.1 hx2 (by linarith)
            linarith
          · simp only [if_neg hy1, if_neg hy2, if_neg hx1, if_neg hx2]
            exact hf3_anti x y hx.1 hxy hy.2
  intro x hx y hy hxy
  unfold Pnl betaNL
  have h1 := hbeta3_anti hx hy hxy
  have h2 := hbeta12_anti hx hy hxy
  linarith [min_le_min h1 h2]

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
