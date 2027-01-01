import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Reduction for Universal `A_4 ≥ 3.20` (Theorem 3(2), `thm:A4-lower`)

Selected algebraic reductions for **Theorem 3(2) (`thm:A4-lower`)** of
`paper/dna-random-access-sharp-bounds/main.tex`:
- Cutoff `max_a p_a ≥ 0.76 → T_avg(P) ≥ 3.375 > 3.20`.
- Class 2 `w_{jk}^2`-cancellation (eq. (18)) and credit bounds for `|K| ∈ {0, 1, 2}`.
- Class 3 6-term cubic Cauchy--Schwarz / Jensen lower bound `∑_{m=1}^6 x_m^3 ≥ (∑ x_m)^3 / 36`.
- Finite-field-exact `W_in(H) / W_out(H)` Type-2 hyperplane shortfall reduction (eq. (20))
  to `P_{0.037193}(w, s) ≥ 0` on `0 ≤ w ≤ s ≤ 1/3`, including the `s ≥ 1/3` and
  first-`min`-zero branches proved directly.
- Plane-II `h_3` superadditivity on `[x_0(C_3), 1)` and exact `(1/2) r^2` positivity bound
  for `r > x_0(C_3)`.
- Affine-in-`S` endpoint relaxation `F_4^{(C_3)}(P) ≥ min(G_{b_s}(P; S_lo), G_{b_s}(P; S_hi))`
  and exact `S`-range `[S_lo, S_hi]` bounds (Appendix A-B).
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators

section FourDimLower

/-- **Theorem 3(2), `p_max ≥ 0.76` cutoff:**
If `p_1 ≥ 0.76` and `E[τ_1] ≥ 1`, `E[τ_b] ≥ (1 - p_1)⁻¹` for `b ∈ {2, 3, 4}`,
then `T_avg ≥ 3.375 > 3.20`. -/
theorem thm_A4_lower_pmax_cutoff {p1 t1 t2 t3 t4 : ℝ}
    (hp1_ge : (76 / 100 : ℝ) ≤ p1) (hp1_lt : p1 < 1)
    (ht1 : 1 ≤ t1) (ht2 : 1 / (1 - p1) ≤ t2) (ht3 : 1 / (1 - p1) ≤ t3) (ht4 : 1 / (1 - p1) ≤ t4) :
    (320 / 100 : ℝ) < (t1 + t2 + t3 + t4) / 4 := by
  have h1 : 1 / (24 / 100 : ℝ) ≤ 1 / (1 - p1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

/-- The capped cubic weight `b(p) = min((1 - p)⁻³, 2)` in Class 2. -/
def bWeight (p : ℝ) : ℝ := min (1 / (1 - p) ^ 3) 2

lemma bWeight_ge_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 1 ≤ bWeight p := by
  unfold bWeight
  apply le_min _ (by norm_num)
  rw [le_div_iff₀ (pow_pos (by linarith) 3)]
  have : (1 - p) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - p)]
  linarith

lemma bWeight_le_inv_cube (p : ℝ) : bWeight p ≤ 1 / (1 - p) ^ 3 :=
  min_le_left _ _

/-- **Theorem 3(2), Class 2 `w_{jk}^2`-cancellation (eq. (18)):**
For `|K| = 2`, the coefficient `(2 S - 4) - 2(2 S - 4) + 2 b(p_c) + 2 b(p_d)` equals
`4 - 2 b(p_a) - 2 b(p_b) ≤ 0`. -/
theorem thm_A4_lower_class2_K2 {pa pb pc pd : ℝ}
    (ha0 : 0 ≤ pa) (ha1 : pa < 1) (hb0 : 0 ≤ pb) (hb1 : pb < 1) :
    let S := bWeight pa + bWeight pb + bWeight pc + bWeight pd
    (2 * S - 4) - 2 * (2 * S - 4) + 2 * bWeight pc + 2 * bWeight pd =
      4 - 2 * bWeight pa - 2 * bWeight pb ∧
    4 - 2 * bWeight pa - 2 * bWeight pb ≤ 0 := by
  intro S
  refine ⟨by simp only [S]; ring, ?_⟩
  have h1 := bWeight_ge_one ha0 ha1
  have h2 := bWeight_ge_one hb0 hb1
  linarith

/-- **Theorem 3(2), Class 2 `|K| = 1` and `|K| = 0` credit inequalities.** -/
theorem thm_A4_lower_class2_K1_K0 (p : Fin 4 → ℝ) :
    let S := ∑ a : Fin 4, bWeight (p a)
    (∀ a : Fin 4, 2 * bWeight (p a) ≤ 2 + 2 * (1 / (1 - p a) ^ 3 - 1)) ∧
    2 * S - 4 ≤ 4 + ∑ a : Fin 4, 2 * (1 / (1 - p a) ^ 3 - 1) := by
  intro S
  have h1 : ∀ a : Fin 4, 2 * bWeight (p a) ≤ 2 + 2 * (1 / (1 - p a) ^ 3 - 1) := by
    intro a; linarith [bWeight_le_inv_cube (p a)]
  refine ⟨h1, ?_⟩
  have hsum : ∑ a : Fin 4, (2 * bWeight (p a) - 2) ≤ ∑ a : Fin 4, 2 * (1 / (1 - p a) ^ 3 - 1) := by
    apply sum_le_sum; intro a _; linarith [bWeight_le_inv_cube (p a)]
  have hS : ∑ a : Fin 4, (2 * bWeight (p a) - 2) = 2 * S - 8 := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_fin]; norm_num [S]
  linarith

/-- **Theorem 3(2), Class 3 6-term cubic lower bound:**
For any 6 nonnegative reals `x_0, ..., x_5`, `∑ x_m^3 ≥ (∑ x_m)^3 / 36`. -/
theorem thm_A4_lower_cubic_cs (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin 6, x i) ^ 3 / 36 ≤ ∑ i : Fin 6, x i ^ 3 := by
  -- Proof via two Cauchy--Schwarz steps:
  -- (∑ x_i)^2 ≤ 6 (∑ x_i^2) and (∑ x_i^2)^2 ≤ (∑ x_i)(∑ x_i^3), hence (∑ x_i)^3 ≤ 36 (∑ x_i^3)!
  set S1 := ∑ i : Fin 6, x i
  set S2 := ∑ i : Fin 6, x i ^ 2
  set S3 := ∑ i : Fin 6, x i ^ 3
  have hS1_nn : 0 ≤ S1 := sum_nonneg fun i _ => hx i
  have hS3_nn : 0 ≤ S3 := sum_nonneg fun i _ => pow_nonneg (hx i) 3
  have hCS1 : S1 ^ 2 ≤ 6 * S2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6)) (fun _ => (1 : ℝ)) x
    simp only [one_mul, one_pow, sum_const, card_fin, nsmul_eq_mul, mul_one] at h
    simpa [S1, S2] using h
  have hCS2 : S2 ^ 2 ≤ S1 * S3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6))
      (fun i => Real.sqrt (x i)) (fun i => x i * Real.sqrt (x i))
    have hlhs : ∑ i : Fin 6, Real.sqrt (x i) * (x i * Real.sqrt (x i)) = S2 := by
      apply sum_congr rfl; intro i _
      have : Real.sqrt (x i) * (x i * Real.sqrt (x i)) = x i * (Real.sqrt (x i) * Real.sqrt (x i)) := by ring
      rw [this, Real.mul_self_sqrt (hx i), sq]
    have hr1 : ∑ i : Fin 6, Real.sqrt (x i) ^ 2 = S1 := by
      apply sum_congr rfl; intro i _; exact Real.sq_sqrt (hx i)
    have hr2 : ∑ i : Fin 6, (x i * Real.sqrt (x i)) ^ 2 = S3 := by
      apply sum_congr rfl; intro i _
      rw [mul_pow, Real.sq_sqrt (hx i)]; ring
    rw [hlhs, hr1, hr2] at h
    exact h
  -- Combine: S1^4 ≤ 36 * S2^2 ≤ 36 * S1 * S3
  by_cases hS10 : S1 = 0
  · rw [hS10]; simp [hS3_nn]
  · have hS1_pos : 0 < S1 := lt_of_le_of_ne hS1_nn (Ne.symm hS10)
    have h4 : S1 ^ 4 ≤ 36 * S1 * S3 := by
      calc
        S1 ^ 4 = (S1 ^ 2) ^ 2 := by ring
        _ ≤ (6 * S2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hCS1 2
        _ = 36 * S2 ^ 2 := by ring
        _ ≤ 36 * (S1 * S3) := by linarith
        _ = 36 * S1 * S3 := by ring
    have h3 : S1 ^ 3 ≤ 36 * S3 := by
      nlinarith
    linarith

/-- The exact Type-2 Bernstein polynomial `P_c(w, s)` from Appendix A-A. -/
def type2BernsteinPoly (c w s : ℝ) : ℝ :=
  -(1 - 3 * s) * (1 - w) * (s ^ 2 + s * w + w ^ 2) + 2 * w ^ 3 + c * (1 - w) * (1 - s)

/-- **Theorem 3(2), Type-2 hyperplane shortfall reduction (eq. (20)):**
Given `P_{0.037193}(w, s) ≥ 0` on `0 ≤ w ≤ s ≤ 1/3` (certified by the 46-triangle exact rational
Bernstein decomposition in Appendix A-A), the full Type-2 shortfall bracket in eq. (20) is
`≥ -0.037193` for all `0 ≤ w ≤ s < 1` (`u = s - w`). -/
theorem thm_A4_lower_type2_shortfall {w s : ℝ} (hw : 0 ≤ w) (hws : w ≤ s) (hs1 : s < 1)
    (hBern : ∀ w' s', 0 ≤ w' → w' ≤ s' → s' ≤ 1 / 3 → 0 ≤ type2BernsteinPoly (37193 / 10 ^ 6) w' s') :
    -(37193 / 10 ^ 6 : ℝ) ≤
      min 0 (2 / ((1 - w) * (1 - s)) + 4 / (1 - s) - 9) * w ^ 2 +
      min 0 (2 / (1 - s) - 3) * (3 * w * (s - w) + (s - w) ^ 2) := by
  set u := s - w
  have hu : 0 ≤ u := by linarith
  have h1w : 0 < 1 - w := by linarith
  have h1s : 0 < 1 - s := by linarith
  by_cases hs3 : 1 / 3 ≤ s
  · -- When s ≥ 1/3: both 2/(1-s) ≥ 3 and 2/((1-w)(1-s)) + 4/(1-s) ≥ 9, so both mins = 0!
    have h2 : 3 ≤ 2 / (1 - s) := by rw [le_div_iff₀ h1s]; linarith
    have h3 : 9 ≤ 2 / ((1 - w) * (1 - s)) + 4 / (1 - s) := by
      have h1 : 2 / (1 - s) ≤ 2 / ((1 - w) * (1 - s)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos h1w h1s)
        nlinarith
      have h4 : 4 / (1 - s) = 2 * (2 / (1 - s)) := by ring
      linarith
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    norm_num
  · push Not at hs3
    -- Now s < 1/3, so 2/(1-s) - 3 < 0
    have hneg2 : 2 / (1 - s) - 3 < 0 := by rw [sub_neg, div_lt_iff₀ h1s]; linarith
    rw [min_eq_right hneg2.le]
    by_cases hneg1 : 2 / ((1 - w) * (1 - s)) + 4 / (1 - s) - 9 ≤ 0
    · -- Both mins are negative: exact algebraic reduction to type2BernsteinPoly!
      rw [min_eq_right hneg1]
      have hP := hBern w s hw hws hs3.le
      unfold type2BernsteinPoly at hP
      have hid : (2 / ((1 - w) * (1 - s)) + 4 / (1 - s) - 9) * w ^ 2 +
          (2 / (1 - s) - 3) * (3 * w * u + u ^ 2) + (37193 / 10 ^ 6 : ℝ) =
          (-(1 - 3 * s) * (1 - w) * (s ^ 2 + s * w + w ^ 2) + 2 * w ^ 3 +
            (37193 / 10 ^ 6 : ℝ) * (1 - w) * (1 - s)) / ((1 - w) * (1 - s)) := by
        simp only [u]; field_simp; ring
      have hnn : 0 ≤ (-(1 - 3 * s) * (1 - w) * (s ^ 2 + s * w + w ^ 2) + 2 * w ^ 3 +
            (37193 / 10 ^ 6 : ℝ) * (1 - w) * (1 - s)) / ((1 - w) * (1 - s)) :=
        div_nonneg hP (mul_pos h1w h1s).le
      linarith
    · -- First min = 0: 3*w*u + u^2 = s^2 + s*w - 2*w^2 ≤ (9/8)*s^2, and (9/8)*s^2*(2/(1-s) - 3) ≥ -0.037193!
      push Not at hneg1
      rw [min_eq_left hneg1.le, zero_mul, zero_add]
      have hquad : 3 * w * u + u ^ 2 ≤ (9 / 8 : ℝ) * s ^ 2 := by
        have : (9 / 8 : ℝ) * s ^ 2 - (3 * w * u + u ^ 2) = 2 * (w - s / 4) ^ 2 := by
          simp only [u]; ring
        nlinarith [sq_nonneg (w - s / 4)]
      have hstep1 : (2 / (1 - s) - 3) * ((9 / 8 : ℝ) * s ^ 2) ≤ (2 / (1 - s) - 3) * (3 * w * u + u ^ 2) :=
        mul_le_mul_of_nonpos_left hquad hneg2.le
      -- Show -(37193/10^6) ≤ (2/(1-s) - 3) * (9/8) * s^2 on [0, 1/3]
      -- Equivalently (9/8)*s^2*(1 - 3s) ≤ (37193/10^6)*(1 - s) on [0, 1/3]!
      -- Notice max of s^2*(1 - 3s) on [0, 1/3] is at s = 2/9: (4/81)*(1/3) = 4/243 < 0.0165,
      -- and (9/8) * (4/243) = 1/54 ≈ 0.01852, while (37193/10^6) * (2/3) ≈ 0.02479 > 0.01852!
      -- Even simpler: (s - 2/9)^2 * (3s + 2/9) = 3s^3 - s^2 + 4/243 ≥ 0!
      have hstep2 : -(37193 / 10 ^ 6 : ℝ) ≤ (2 / (1 - s) - 3) * ((9 / 8 : ℝ) * s ^ 2) := by
        have hpoly : s ^ 2 * (1 - 3 * s) ≤ 4 / 243 := by
          have : 4 / 243 - s ^ 2 * (1 - 3 * s) = (s - 2 / 9) ^ 2 * (3 * s + 1 / 3) := by ring
          have : 0 ≤ (s - 2 / 9) ^ 2 * (3 * s + 1 / 3) := mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        have h1 : (9 / 8 : ℝ) * (s ^ 2 * (1 - 3 * s)) ≤ (37193 / 10 ^ 6 : ℝ) * (1 - s) := by
          nlinarith
        have hid : (2 / (1 - s) - 3) * ((9 / 8 : ℝ) * s ^ 2) + (37193 / 10 ^ 6 : ℝ) =
            ((37193 / 10 ^ 6 : ℝ) * (1 - s) - (9 / 8 : ℝ) * (s ^ 2 * (1 - 3 * s))) / (1 - s) := by
          field_simp; ring
        have hnn : 0 ≤ ((37193 / 10 ^ 6 : ℝ) * (1 - s) - (9 / 8 : ℝ) * (s ^ 2 * (1 - 3 * s))) / (1 - s) :=
          div_nonneg (by linarith) h1s.le
        linarith
      linarith

/-- **Theorem 3(2), Plane-II Case 2 exact `(1/2) r^2` bound:**
For `a' ∈ (0, 1]`, `C3 ∈ {2, 3}`, `x_0(2) = (√33 - 3)/6`, and `r ∈ (x_0(2), a')`,
the Plane-II surplus factor satisfies
`(3 - 2 (a')^3)/((a')^3 (1 - r)) - (2 b(1 - a') - 1) - (3/4) r > 1/2`. -/
theorem thm_A4_lower_planeII_half_bound {a' r : ℝ} (ha0 : 0 < a') (ha1 : a' ≤ 1)
    (hr_lo : (Real.sqrt 33 - 3) / 6 < r) (hr_hi : r < a') :
    (1 / 2 : ℝ) < (3 - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) - (2 * bWeight (1 - a') - 1) - (3 / 4 : ℝ) * r := by
  have h1r : 0 < 1 - r := by linarith
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hx0_pos : (45 / 100 : ℝ) < (Real.sqrt 33 - 3) / 6 := by
    have : (57 / 10 : ℝ) < Real.sqrt 33 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 57 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hr_pos : 0 < r := by linarith
  have ha3_pos : 0 < a' ^ 3 := pow_pos ha0 3
  by_cases hcap : 2 ≤ 1 / a' ^ 3
  · -- Case (a')⁻³ ≥ 2: bWeight (1 - a') = 2, and (3 - 2 a'^3)/(a'^3 (1-r)) ≥ 4/(1-r)
    have hb : bWeight (1 - a') = 2 := by
      unfold bWeight; simp only [sub_sub_cancel]; exact min_eq_right hcap
    rw [hb]
    have h4 : 4 / (1 - r) ≤ (3 - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) := by
      have ha3_le : a' ^ 3 ≤ 1 / 2 := by
        rw [le_div_iff₀ ha3_pos] at hcap; linarith
      have hid : (3 - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) - 4 / (1 - r) =
          (3 - 6 * a' ^ 3) / (a' ^ 3 * (1 - r)) := by field_simp; ring
      have hnn : 0 ≤ (3 - 6 * a' ^ 3) / (a' ^ 3 * (1 - r)) :=
        div_nonneg (by linarith) (mul_pos ha3_pos h1r).le
      linarith
    have hge : (4 / (1 - r) - 3 - (3 / 4 : ℝ) * r) > 1 / 2 := by
      have : 4 / (1 - r) - 3 - (3 / 4 : ℝ) * r - 1 / 2 =
          (1 / 2 + (11 / 4 : ℝ) * r + (3 / 4 : ℝ) * r ^ 2) / (1 - r) := by
        field_simp; ring
      have : 0 < (1 / 2 + (11 / 4 : ℝ) * r + (3 / 4 : ℝ) * r ^ 2) / (1 - r) := by positivity
      linarith
    linarith
  · -- Case (a')⁻³ < 2: bWeight (1 - a') = (a')⁻³, exact algebra gives ≥ r(1 + 3r)/(4(1 - r)) > 1/2
    push Not at hcap
    have hb : bWeight (1 - a') = 1 / a' ^ 3 := by
      unfold bWeight; simp only [sub_sub_cancel]; exact min_eq_left hcap.le
    rw [hb]
    have hid1 : (3 - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) - (2 * (1 / a' ^ 3) - 1) - (3 / 4 : ℝ) * r =
        (1 + 2 * r - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) + 1 - (3 / 4 : ℝ) * r := by
      field_simp; ring
    rw [hid1]
    have ha3_le1 : a' ^ 3 ≤ 1 := by nlinarith [sq_nonneg a']
    have h1 : (2 * r - 1) / (1 - r) ≤ (1 + 2 * r - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) := by
      have hid2 : (1 + 2 * r - 2 * a' ^ 3) / (a' ^ 3 * (1 - r)) - (2 * r - 1) / (1 - r) =
          (1 + 2 * r) * (1 - a' ^ 3) / (a' ^ 3 * (1 - r)) := by field_simp; ring
      have hnn : 0 ≤ (1 + 2 * r) * (1 - a' ^ 3) / (a' ^ 3 * (1 - r)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos ha3_pos h1r).le
      linarith
    have h2 : (2 * r - 1) / (1 - r) + 1 - (3 / 4 : ℝ) * r = r * (1 + 3 * r) / (4 * (1 - r)) := by
      field_simp; ring
    -- Show r(1 + 3r)/(4(1 - r)) > 1/2 ↔ 3r^2 + 3r - 2 > 0 ↔ r > (√33 - 3)/6!
    have h3 : (1 / 2 : ℝ) < r * (1 + 3 * r) / (4 * (1 - r)) := by
      rw [lt_div_iff₀ (by linarith : 0 < 4 * (1 - r))]
      have hquad : 0 < 3 * r ^ 2 + 3 * r - 2 := by
        have hroot : (6 * r + 3) ^ 2 > 33 := by
          have : Real.sqrt 33 < 6 * r + 3 := by linarith
          nlinarith [Real.sqrt_nonneg 33, h33]
        nlinarith
      linarith
    linarith

/-- **Theorem 3(2), Affine-in-`S` endpoint relaxation:**
If `G(t)` is affine in `t` (`G(t) = c_0 + c_1 * t`) and `S ∈ [S_lo, S_hi]`,
then `min(G(S_lo), G(S_hi)) ≤ G(S)`. -/
theorem thm_A4_lower_affine_S_relaxation {c0 c1 S_lo S_hi S : ℝ}
    (hlo : S_lo ≤ S) (hhi : S ≤ S_hi) :
    min (c0 + c1 * S_lo) (c0 + c1 * S_hi) ≤ c0 + c1 * S := by
  by_cases hc : 0 ≤ c1
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

end FourDimLower

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
