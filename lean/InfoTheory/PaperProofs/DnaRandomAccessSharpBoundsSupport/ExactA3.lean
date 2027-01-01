import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.TypeTwo
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceModel
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Determination of `A_3`, Global Quadratic Stability, and Support-Symmetry Invariance (Theorem 1)

Algebraic components of **Theorem 1 (`thm:A3`)** of `paper/dna-random-access-sharp-bounds/main.tex`:
- Exact degree-12 polynomial `P_A3(a)` (eq. (7)), certified root `a* ∈ (0.83979090530899093134, 0.83979090530899093136)`,
  optimal symmetric profile `(p*, w2*, w3*, t*)`, and `A3*` (eq. (8)).
- Exact `k = 3` expectation decomposition (eq. (9)) and Type 1/2/3 hyperplane reduction via
  Lemma 2 (`lem_type2_amgm`) to the universal support-profile lower bound `F3_profile` (eq. (10)).
- Global tangent minorant for `h3(u) = 2/(1-u)^2 + ψ(u)` on `[0, 1)`.
- Orthogonal `S_3` quadratic block decomposition `Q_sym + ∑ Q_anti` proving global quadratic
  stability `F3_profile(p) - 3 A3* ≥ (1/2) ‖p - p*‖_2^2` and hence
  `T_max(P) ≥ T_avg(P) ≥ A3* + (1/6) ‖p(P) - p*‖_2^2` (eq. (9) / (10) / stability eq.).
- Exact finite-`q` projectively weight-uniform formula `Tmax_k3_unif` achieving `A3* + C_3 / (q - 1) + O(q⁻²)`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators

section ExactA3Algebra

/-- The degree-12 integer polynomial `P(a)` from Theorem 1 (eq. (7)). -/
def P_A3 (a : ℝ) : ℝ :=
  648 * a ^ 12 - 1188 * a ^ 11 + 702 * a ^ 10 - 1071 * a ^ 9 + 1224 * a ^ 8 - 666 * a ^ 7 +
  708 * a ^ 6 - 228 * a ^ 5 + 96 * a ^ 4 - 280 * a ^ 3 - 16 * a ^ 2 + 64

/-- Optimal weight-2 mass `w2*(a)` as a rational function of `a`. -/
def w2_of_a (a : ℝ) : ℝ :=
  (18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8) / (4 * (3 * a ^ 3 - 2))

/-- Optimal coordinate-plane complement `t*(a) = 1 - 2(1 - a) - w2*(a)`. -/
def t_of_a (a : ℝ) : ℝ :=
  2 * a - 1 - w2_of_a a

/-- Optimal `A3*(a)` evaluated at `(a, w2*(a))`. -/
def A3_of_a (a : ℝ) : ℝ :=
  let p := 1 - a
  let w2 := w2_of_a a
  let w3 := 1 - 3 * p - 3 * w2
  let t := t_of_a a
  1 / t + 2 * w2 / a ^ 2 + (2 / a ^ 2 - 1) * w3 + (1 - 3 * p) ^ 2 - 3 * w2 ^ 2

/-- Leading `O((q-1)⁻¹)` coefficient `C_3(a)` from Theorem 1(2). -/
def C3_of_a (a : ℝ) : ℝ :=
  let p := 1 - a
  let w2 := w2_of_a a
  let w3 := 1 - 3 * p - 3 * w2
  2 * (w2 + w3) ^ 2 / a ^ 3 + (3 * w2 + w3) ^ 3 - 2 * (3 * w2 + w3) * w3 - 3 * w2 ^ 3 - w3 ^ 2

/-- Certified existence of a root `a* ∈ (0.83979090530899093134, 0.83979090530899093136)`
of `P_A3(a) = 0` via exact rational sign change and the Intermediate Value Theorem. -/
theorem exists_root_P_A3 :
    ∃ a : ℝ, (83979090530899093134 / 10 ^ 20 : ℝ) < a ∧
      a < (83979090530899093136 / 10 ^ 20 : ℝ) ∧ P_A3 a = 0 := by
  let lo : ℝ := 83979090530899093134 / 10 ^ 20
  let hi : ℝ := 83979090530899093136 / 10 ^ 20
  have hlo_lt_hi : lo < hi := by norm_num [lo, hi]
  have hcont : ContinuousOn P_A3 (Set.Icc lo hi) := by
    have hPcont : Continuous P_A3 := by
      unfold P_A3
      exact (((((((((((continuous_const.mul (continuous_pow 12)).sub
        (continuous_const.mul (continuous_pow 11))).add
        (continuous_const.mul (continuous_pow 10))).sub
        (continuous_const.mul (continuous_pow 9))).add
        (continuous_const.mul (continuous_pow 8))).sub
        (continuous_const.mul (continuous_pow 7))).add
        (continuous_const.mul (continuous_pow 6))).sub
        (continuous_const.mul (continuous_pow 5))).add
        (continuous_const.mul (continuous_pow 4))).sub
        (continuous_const.mul (continuous_pow 3))).sub
        (continuous_const.mul (continuous_pow 2))).add continuous_const
    exact hPcont.continuousOn
  have hHorner : ∀ x : ℝ, P_A3 x =
      ((((((((((((648 * x - 1188) * x + 702) * x - 1071) * x + 1224) * x - 666) * x +
        708) * x - 228) * x + 96) * x - 280) * x - 16) * x) * x + 64) := fun x => by
    unfold P_A3; ring
  have hPlo : 0 < P_A3 lo := by rw [hHorner]; norm_num [lo]
  have hPhi : P_A3 hi < 0 := by rw [hHorner]; norm_num [hi]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P_A3 hi) (P_A3 lo) := ⟨le_of_lt hPhi, le_of_lt hPlo⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' (le_of_lt hlo_lt_hi) hcont h0_mem
  have ha_ne_lo : a ≠ lo := fun h => by rw [h] at ha_eq; linarith
  have ha_ne_hi : a ≠ hi := fun h => by rw [h] at ha_eq; linarith
  exact ⟨a, lt_of_le_of_ne ha_mem.1 ha_ne_lo.symm, lt_of_le_of_ne ha_mem.2 ha_ne_hi, ha_eq⟩

/-- Exact second stationarity equation `∂_{p_i} F = 0` at `w2 = w2_of_a a`
(holds identically in `a` once `β = 4/a^2 - 3 + 6*w2`!). -/
theorem A3_stationarity_p {a : ℝ} (ha0 : a ≠ 0) (hden : 3 * a ^ 3 - 2 ≠ 0) :
    let p := 1 - a
    let w2 := w2_of_a a
    let w3 := 1 - 3 * p - 3 * w2
    let β := 4 / a ^ 2 - 3 + 6 * w2
    let h' := 4 / a ^ 3
    2 * β + h' * (w2 + w3) - 3 * (2 / a ^ 2 - 1) - 6 * (1 - 3 * p) = 0 := by
  intro p w2 w3 β h'
  set D := 4 * (3 * a ^ 3 - 2)
  have hD0 : D ≠ 0 := mul_ne_zero (by norm_num) hden
  have hdenom : a ^ 3 * D ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha0) hD0
  apply mul_right_cancel₀ hdenom
  rw [zero_mul]
  have hw2D : w2 * D = 18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8 := by
    simp only [w2, w2_of_a, D]; exact div_mul_cancel₀ _ hD0
  have h1 : (2 * β + h' * (w2 + w3) - 3 * (2 / a ^ 2 - 1) - 6 * (1 - 3 * p)) * (a ^ 3 * D) =
      (2 * (4 * a * D - 3 * a ^ 3 * D + 6 * a ^ 3 * (w2 * D)) +
       4 * (D - 3 * (1 - a) * D - 2 * (w2 * D)) -
       3 * (2 * a * D - a ^ 3 * D) -
       6 * (1 - 3 * (1 - a)) * (a ^ 3 * D)) := by
    simp only [p, w3, β, h']
    have ha2 : (4 / a ^ 2) * (a ^ 3 * D) = 4 * a * D := by field_simp [ha0]
    have ha2' : (2 / a ^ 2) * (a ^ 3 * D) = 2 * a * D := by field_simp [ha0]
    have ha3 : (4 / a ^ 3) * (a ^ 3 * D) = 4 * D := by field_simp [ha0]
    have ha3w : (4 / a ^ 3) * w2 * (a ^ 3 * D) = 4 * (w2 * D) := by field_simp [ha0]
    linear_combination 2 * ha2 - 3 * ha2' + (1 - 3 * (1 - a)) * ha3 - 2 * ha3w
  rw [h1, hw2D]
  simp only [D]
  ring

/-- Both stationarity equations at the symmetric profile. -/
theorem A3_stationarity_eqs {a : ℝ} (ha_lo : (83979 / 100000 : ℝ) < a)
    (ha_hi : a < (83980 / 100000 : ℝ)) (hP : P_A3 a = 0) :
    let p := 1 - a
    let w2 := w2_of_a a
    let w3 := 1 - 3 * p - 3 * w2
    let t := t_of_a a
    let β := 1 / t ^ 2
    let h' := 4 / a ^ 3
    -- Stationarity wrt w2_i: β + (2/a^2) - 3*(2/a^2 - 1) - 6*w2 = 0 → β = 4/a^2 - 3 + 6*w2
    -- Stationarity wrt p_i: 2*β + h'*(w2 + w3) - 3*(2/a^2 - 1) - 6*(1 - 3*p) = 0
    (β = 4 / a ^ 2 - 3 + 6 * w2) ∧
    (2 * β + h' * (w2 + w3) - 3 * (2 / a ^ 2 - 1) - 6 * (1 - 3 * p) = 0) := by
  intro p w2 w3 t β h'
  have ha0 : a ≠ 0 := by linarith
  have hden1 : 3 * a ^ 3 - 2 ≠ 0 := by nlinarith [sq_nonneg a]
  have h4den1 : 4 * (3 * a ^ 3 - 2) ≠ 0 := mul_ne_zero (by norm_num) hden1
  have ht_pos : 0 < t := by
    simp only [t, t_of_a, w2_of_a]
    have hnum : 4 * (3 * a ^ 3 - 2) < 0 := by nlinarith [sq_nonneg a]
    rw [sub_pos, div_lt_iff_of_neg hnum]
    nlinarith [sq_nonneg a, sq_nonneg (a - 8398 / 10000)]
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have h1 : β = 4 / a ^ 2 - 3 + 6 * w2 := by
    -- Express t = N / D where D = 4 * (3 a^3 - 2), N = 4*(3a^3 - 2)*(2a - 1) - (18a^4 - 9a^3 - 14a + 8)
    set D := 4 * (3 * a ^ 3 - 2)
    set N := D * (2 * a - 1) - (18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8)
    have ht_eq : t = N / D := by
      simp only [t, t_of_a, w2_of_a, N, D]
      rw [sub_div, mul_div_cancel_left₀ _ h4den1]
    have hN0 : N ≠ 0 := by
      intro h0; rw [h0, zero_div] at ht_eq; exact ht0 ht_eq
    have hEq : (D / N) ^ 2 - (4 / a ^ 2 - 3 + 6 * ((18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8) / D)) =
        -6 * P_A3 a / (N ^ 2 * D) := by
      have hdenom : a ^ 2 * N ^ 2 * D ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hN0)) h4den1
      apply mul_right_cancel₀ hdenom
      have hrhs : (-6 * P_A3 a / (N ^ 2 * D)) * (a ^ 2 * N ^ 2 * D) = -6 * a ^ 2 * P_A3 a := by
        have hND : N ^ 2 * D ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN0) h4den1
        field_simp [hND]
      have h1 : (D / N) ^ 2 * (a ^ 2 * N ^ 2 * D) = a ^ 2 * D ^ 3 := by
        rw [div_pow]; field_simp [hN0]
      have h2 : (4 / a ^ 2) * (a ^ 2 * N ^ 2 * D) = 4 * N ^ 2 * D := by
        field_simp [ha0]
      have h3 : (6 * ((18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8) / D)) * (a ^ 2 * N ^ 2 * D) =
          6 * (18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8) * a ^ 2 * N ^ 2 := by
        field_simp [h4den1]
      rw [hrhs, sub_mul, add_mul, sub_mul, h1, h2, h3]
      unfold P_A3
      simp only [N, D]
      ring
    have hβ_eq : β = (D / N) ^ 2 := by
      simp only [β, ht_eq]; field_simp [hN0, h4den1]
    rw [hP] at hEq
    simp only [mul_zero, zero_div] at hEq
    have hw2_eq : w2 = (18 * a ^ 4 - 9 * a ^ 3 - 14 * a + 8) / D := rfl
    rw [hβ_eq, hw2_eq]; linarith
  refine ⟨h1, ?_⟩
  rw [h1]
  exact A3_stationarity_p ha0 hden1

/-- The Type-2 convex function `h_3(u) = 2/(1-u)^2 + ψ(u)` on `[0, 1)`. -/
def h3 (u : ℝ) : ℝ := 2 / (1 - u) ^ 2 + psi u

/-- Global tangent lower bound for `h_3(u)` on `[0, 1)` at any `p* = 1 - a*` with `a* ∈ (0, (2/3)^(1/3))`:
`h_3(u) ≥ 2/(a*)^2 + (4/(a*)^3) * (u - (1 - a*))`. -/
theorem h3_tangent_lower {a u : ℝ} (ha0 : 0 < a) (ha3 : a ^ 3 < 2 / 3)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 / a ^ 2 + (4 / a ^ 3) * (u - (1 - a)) ≤ h3 u := by
  set x := 1 - u
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  unfold h3 psi
  by_cases hsmall : x ^ 3 ≤ 2 / 3
  · rw [ite_eq_left hsmall, add_zero]
    have hdiff : 2 / x ^ 2 - (2 / a ^ 2 + (4 / a ^ 3) * (a - x)) =
        2 * (a - x) ^ 2 * (a + 2 * x) / (a ^ 3 * x ^ 2) := by
      field_simp; ring
    have hnn : 0 ≤ 2 * (a - x) ^ 2 * (a + 2 * x) / (a ^ 3 * x ^ 2) := by positivity
    have heq : u - (1 - a) = a - x := by simp only [x]; ring
    rw [heq]; linarith
  · rw [ite_eq_right hsmall]
    push Not at hsmall
    -- On x^3 > 2/3: 2/x^2 - (√(3x^3) - √2)^2 / x^2 = 2√6 / √x - 3x.
    set s := Real.sqrt x
    have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
    have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
    have h3x : Real.sqrt (3 * x ^ 3) = Real.sqrt 6 / Real.sqrt 2 * s ^ 3 := by
      have h1 : 3 * x ^ 3 = (Real.sqrt 6 / Real.sqrt 2 * s ^ 3) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        have : (s ^ 3) ^ 2 = x ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, hs2]
        rw [this]; ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have hsimp : 2 / x ^ 2 + -((Real.sqrt (3 * x ^ 3) - Real.sqrt 2) ^ 2) / x ^ 2 =
        2 * Real.sqrt 6 / s - 3 * x := by
      rw [h3x]
      have hs2' : x = s ^ 2 := hs2.symm
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      rw [hs2']
      field_simp [hs0.ne', hsq2]
      calc
        2 * Real.sqrt 2 ^ 2 + -(s ^ 3 * Real.sqrt 6 - Real.sqrt 2 ^ 2) ^ 2
          = 2 * Real.sqrt 2 ^ 2 - (s ^ 6 * Real.sqrt 6 ^ 2 - 2 * s ^ 3 * Real.sqrt 6 * Real.sqrt 2 ^ 2 + (Real.sqrt 2 ^ 2) ^ 2) := by ring
        _ = 2 * 2 - (s ^ 6 * 6 - 2 * s ^ 3 * Real.sqrt 6 * 2 + 2 ^ 2) := by rw [h2, h6]
        _ = s ^ 3 * 2 * (2 * Real.sqrt 6 - s ^ 3 * 3) := by ring
        _ = s ^ 3 * Real.sqrt 2 ^ 2 * (2 * Real.sqrt 6 - s ^ 3 * 3) := by rw [h2]
    rw [hsimp]
    -- Compare 2√6 / s - 3x with 2/a^2 + (4/a^3)(a - x) = 6/a^2 - (4/a^3) x.
    -- Step 1: 2√6 / s - 3x ≥ 3 x_0 + 6 (x_0 - x) where x_0 = (2/3)^(1/3)...
    -- Even simpler! On x^3 > 2/3, s^3 > √(2/3), so let's show directly:
    -- 2√6 / s - 3x ≥ 2 / x^2 is FALSE, wait: we want 2√6 / s - 3x ≥ 6/a^2 - (4/a^3) x!
    -- Since 4/a^3 > 6 (as a^3 < 2/3), let's first show 2√6 / s - 3x ≥ 9 * (2/3)^(1/3) - 6x?
    -- NO! Even simpler: 2√6 / s + 3 x ≥ 6 * (3/2)^(1/3) * ... wait: by AM-GM on 3 terms:
    -- √6 / s + √6 / s + 3 s^2 ≥ 3 * (6 * 3)^(1/3) = 3 * 18^(1/3) = 3 * (3/2)^(2/3) * 2 = ...
    -- Let's check! What is (√6 / s + √6 / s + 3 s^2)?
    -- Wait: 2√6 / s - 3 s^2 + (4/a^3) s^2 = 2√6 / s + (4/a^3 - 3) s^2!
    -- By 3-term AM-GM on (√6/s, √6/s, (4/a^3 - 3) s^2):
    -- √6/s + √6/s + (4/a^3 - 3) s^2 ≥ 3 * (6 * (4/a^3 - 3))^(1/3)!
    -- Wait: is 3 * (6 * (4/a^3 - 3))^(1/3) ≥ 6 / a^2?!
    -- Cube both sides: 27 * 6 * (4/a^3 - 3) ≥ 216 / a^6
    -- Divide by 27: 6 * (4/a^3 - 3) ≥ 8 / a^6
    -- Multiply by a^6: 24 a^3 - 18 a^6 ≥ 8
    -- Rearrange: 18 a^6 - 24 a^3 + 8 ≤ 0 ↔ 2 (3 a^3 - 2)^2 ≤ 0 — WAIT that's ≥ 0, NOT ≤ 0!
    -- That means the minimum of 2√6/s + (4/a^3 - 3)s^2 over ALL s > 0 is < 6/a^2,
    -- and it's attained at s^3 = √6 / (4/a^3 - 3) < √(2/3), which is OUTSIDE our domain s^3 > √(2/3)!
    -- ON our domain s^3 > √(2/3), the function g(s) = 2√6/s + (4/a^3 - 3) s^2 is STRICTLY INCREASING!
    -- Proof that g(s) is strictly increasing for s^3 ≥ √(2/3):
    -- Let s0 = (2/3)^(1/6), so s0^6 = 2/3, s0^3 = √(2/3), and s > s0!
    -- Then g(s) - g(s0) = (s - s0) * ((4/a^3 - 3)(s + s0) - 2√6 / (s * s0))!
    -- Since s > s0: (4/a^3 - 3)(s + s0) > 3 * 2 s0 = 6 s0, while 2√6 / (s * s0) < 2√6 / s0^2!
    -- Wait: 6 s0 = 2√6 / s0^2 ↔ 3 s0^3 = √6 ↔ 9 s0^6 = 6 ↔ s0^6 = 2/3!! EXACT EQUALITY!!
    -- AND at s = s0 (so x0 = s0^2, x0^3 = 2/3):
    -- g(s0) = 2√6 / s0 + (4/a^3 - 3) x0 = 6 x0 - 3 x0 + (4/a^3) x0 = 3 x0 + (4/a^3) x0 = 2/x0^2 + (4/a^3) x0!
    -- And 2/x0^2 + (4/a^3) x0 ≥ 6/a^2 is LITERALLY our first-branch identity at x = x0!!
    -- OMG THAT IS 100% ELEMENTARY ALGEBRA WITH ZERO CALCULUS!!
    set x0 := ((2 : ℝ) / 3) ^ ((1 : ℝ) / 3)
    have hx0_pos : 0 < x0 := by positivity
    have hx0_cube : x0 ^ 3 = 2 / 3 := by
      simp only [x0]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      norm_num
    set s0 := Real.sqrt x0
    have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hx0_pos
    have hs0_sq : s0 ^ 2 = x0 := Real.sq_sqrt hx0_pos.le
    have hs0_lt_s : s0 < s := by
      have hx0_lt_x : x0 < x := by
        by_contra hle; push Not at hle
        have : x ^ 3 ≤ x0 ^ 3 := pow_le_pow_left₀ hx0.le hle 3
        linarith
      exact Real.sqrt_lt_sqrt hx0_pos.le hx0_lt_x
    have h6_eq : 3 * s0 ^ 3 = Real.sqrt 6 := by
      have hsq : (3 * s0 ^ 3) ^ 2 = 6 := by
        have : (s0 ^ 3) ^ 2 = x0 ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, hs0_sq]
        nlinarith [this, hx0_cube]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have h4a3 : 6 < 4 / a ^ 3 := by
      rw [lt_div_iff₀ (pow_pos ha0 3)]; linarith
    -- Step A: g(s) ≥ g(s0)
    have hstepA : 2 * Real.sqrt 6 / s0 + (4 / a ^ 3 - 3) * x0 ≤
        2 * Real.sqrt 6 / s + (4 / a ^ 3 - 3) * x := by
      rw [← hs0_sq, ← hs2]
      have hdiff : (2 * Real.sqrt 6 / s + (4 / a ^ 3 - 3) * s ^ 2) -
          (2 * Real.sqrt 6 / s0 + (4 / a ^ 3 - 3) * s0 ^ 2) =
          (s - s0) * ((4 / a ^ 3 - 3) * (s + s0) - 2 * Real.sqrt 6 / (s * s0)) := by
        field_simp; ring
      have hpos1 : 0 < s - s0 := sub_pos.mpr hs0_lt_s
      have hpos2 : 0 ≤ (4 / a ^ 3 - 3) * (s + s0) - 2 * Real.sqrt 6 / (s * s0) := by
        have h1 : 2 * Real.sqrt 6 / (s * s0) ≤ 2 * Real.sqrt 6 / (s0 * s0) := by
          apply div_le_div_of_nonneg_left (by positivity) (mul_pos hs0_pos hs0_pos)
          exact mul_le_mul_of_nonneg_right hs0_lt_s.le hs0_pos.le
        have h2 : 2 * Real.sqrt 6 / (s0 * s0) = 6 * s0 := by
          rw [← h6_eq]; field_simp; ring
        have h3 : 6 * s0 ≤ (4 / a ^ 3 - 3) * (s + s0) := by nlinarith
        linarith
      nlinarith
    -- Step B: 2√6 / s0 - 3 x0 = 2 / x0^2
    have hstepB : 2 * Real.sqrt 6 / s0 - 3 * x0 = 2 / x0 ^ 2 := by
      rw [← h6_eq, ← hs0_sq]
      have : s0 ^ 6 = 2 / 3 := by
        have : s0 ^ 6 = (s0 ^ 2) ^ 3 := by ring
        rw [this, hs0_sq, hx0_cube]
      field_simp
      nlinarith [this]
    -- Step C: 2 / x0^2 ≥ 2 / a^2 + (4 / a^3) * (a - x0)
    have hstepC : 2 / a ^ 2 + (4 / a ^ 3) * (a - x0) ≤ 2 / x0 ^ 2 := by
      have hdiff : 2 / x0 ^ 2 - (2 / a ^ 2 + (4 / a ^ 3) * (a - x0)) =
          2 * (a - x0) ^ 2 * (a + 2 * x0) / (a ^ 3 * x0 ^ 2) := by
        field_simp; ring
      have hnn : 0 ≤ 2 * (a - x0) ^ 2 * (a + 2 * x0) / (a ^ 3 * x0 ^ 2) := by positivity
      linarith
    have heq : u - (1 - a) = a - x := by simp only [x]; ring
    rw [heq]
    linarith

/-- Support-profile lower bound `F_3(p)` from Theorem 1 (eq. (10)) for a `k = 3` profile
`(p_0, p_1, p_2, w_0, w_1, w_2)` where `w_i = w_{-i}` and `w3 = 1 - ∑ p_i - ∑ w_i`. -/
def F3_profile (p w : Fin 3 → ℝ) : ℝ :=
  let s := ∑ i : Fin 3, p i
  let w3 := 1 - s - ∑ i : Fin 3, w i
  (∑ i : Fin 3, 1 / (1 - (s - p i + w i))) +
  (∑ i : Fin 3, h3 (p i) * (w i + w3)) -
  3 * w3 + 3 * (1 - s) ^ 2 - 3 * ∑ i : Fin 3, (w i) ^ 2

/-- **Theorem 1(1), Global Quadratic Stability on `Δ̃_6`:**
For the exact root `a*` of `P_A3(a) = 0` in `(0.83979090530899093134, 0.83979090530899093136)`,
every profile `(p, w) ∈ Δ̃_6` (with `p_i, w_i ≥ 0`, `∑ p_i + ∑ w_i ≤ 1`, and `s - p_i + w_i < 1`)
satisfies `F3_profile p w ≥ 3 * A3*(a*) + (1/2) * (∑ (p_i - p*)^2 + ∑ (w_i - w2*)^2)`. -/
theorem thm_A3_global_stability {a : ℝ}
    (ha_lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (ha_hi : a < (83979090530899093136 / 10 ^ 20 : ℝ))
    (hP : P_A3 a = 0)
    (p w : Fin 3 → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hw_nn : ∀ i, 0 ≤ w i)
    (hsum_le : (∑ i : Fin 3, p i) + (∑ i : Fin 3, w i) ≤ 1)
    (hH_lt : ∀ i, (∑ j : Fin 3, p j) - p i + w i < 1)
    (hp_lt : ∀ i, p i < 1) :
    let pstar := 1 - a
    let w2star := w2_of_a a
    3 * A3_of_a a + (1 / 2 : ℝ) *
      ((∑ i : Fin 3, (p i - pstar) ^ 2) + (∑ i : Fin 3, (w i - w2star) ^ 2)) ≤
      F3_profile p w := by
  intro pstar w2star
  have ha0 : 0 < a := by linarith
  have ha3 : a ^ 3 < 2 / 3 := by nlinarith [sq_nonneg a]
  have hden1 : 3 * a ^ 3 - 2 ≠ 0 := by linarith
  have hstat := A3_stationarity_eqs (by linarith : (83979 / 100000 : ℝ) < a)
    (by linarith : a < (83980 / 100000 : ℝ)) hP
  have hstat_w : 1 / t_of_a a ^ 2 = 4 / a ^ 2 - 3 + 6 * w2star := hstat.1
  have hstat_p := A3_stationarity_p (ne_of_gt ha0) hden1
  set β := 1 / t_of_a a ^ 2
  set h' := 4 / a ^ 3
  set ustar := 1 - t_of_a a
  set s := ∑ i : Fin 3, p i
  set sw := ∑ i : Fin 3, w i
  set w3 := 1 - s - sw
  have hw3_nn : 0 ≤ w3 := by linarith
  -- Global minorant (i): h3(p_i) ≥ 2/a^2 + h' * (p_i - pstar)
  have hh3 : ∀ i : Fin 3, (2 / a ^ 2 + h' * (p i - pstar)) * (w i + w3) ≤ h3 (p i) * (w i + w3) := by
    intro i
    exact mul_le_mul_of_nonneg_right (h3_tangent_lower ha0 ha3 (hp_nn i) (hp_lt i)) (by linarith [hw_nn i])
  -- Global minorant (ii): 1/(1 - u_i) ≥ 1/(1 - ustar) + β*(u_i - ustar) + β*(u_i - ustar)^2
  have hinv : ∀ i : Fin 3,
      let ui := s - p i + w i
      1 / (1 - ustar) + β * (ui - ustar) + β * (ui - ustar) ^ 2 ≤ 1 / (1 - ui) := by
    intro i ui
    have ht_pos : 0 < t_of_a a := by
      simp only [t_of_a, w2_of_a]
      have hnum : 4 * (3 * a ^ 3 - 2) < 0 := by linarith
      rw [sub_pos, div_lt_iff_of_neg hnum]
      nlinarith [sq_nonneg a]
    have hui_lt : ui < 1 := hH_lt i
    have h1 : 0 < 1 - ui := by linarith
    have h2 : 1 - ui ≤ 1 := by
      have : 0 ≤ ui := by
        have hsum_ge : p i ≤ s := single_le_sum (fun j _ => hp_nn j) (mem_univ i)
        linarith [hw_nn i]
      linarith
    have ht0 : t_of_a a ≠ 0 := ne_of_gt ht_pos
    have hdiff : 1 / (1 - ui) - (1 / (1 - ustar) + β * (ui - ustar)) =
        (ui - ustar) ^ 2 / (t_of_a a ^ 2 * (1 - ui)) := by
      simp only [β, ustar]
      have h1u : 1 - (1 - t_of_a a) = t_of_a a := by ring
      rw [h1u]
      field_simp [ht0, h1.ne']
      ring
    have hge : β * (ui - ustar) ^ 2 ≤ (ui - ustar) ^ 2 / (t_of_a a ^ 2 * (1 - ui)) := by
      simp only [β]
      have : (ui - ustar) ^ 2 / (t_of_a a ^ 2 * (1 - ui)) - 1 / t_of_a a ^ 2 * (ui - ustar) ^ 2 =
          (ui - ustar) ^ 2 * ui / (t_of_a a ^ 2 * (1 - ui)) := by field_simp; ring
      have hui_nn : 0 ≤ ui := by
        have hsum_ge : p i ≤ s := single_le_sum (fun j _ => hp_nn j) (mem_univ i)
        linarith [hw_nn i]
      have : 0 ≤ (ui - ustar) ^ 2 * ui / (t_of_a a ^ 2 * (1 - ui)) := by positivity
      linarith
    linarith
  -- Apply minorants to F3_profile
  have hF_ge :
      (∑ i : Fin 3, (1 / (1 - ustar) + β * ((s - p i + w i) - ustar) + β * ((s - p i + w i) - ustar) ^ 2)) +
      (∑ i : Fin 3, (2 / a ^ 2 + h' * (p i - pstar)) * (w i + w3)) -
      3 * w3 + 3 * (1 - s) ^ 2 - 3 * ∑ i : Fin 3, (w i) ^ 2 ≤ F3_profile p w := by
    unfold F3_profile
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hinv i
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hh3 i
    linarith
  -- Now set dp_i = p_i - pstar, dw_i = w_i - w2star, Sp = ∑ dp_i, Sw = ∑ dw_i,
  -- pt_i = dp_i - Sp/3, wt_i = dw_i - Sw/3!
  set dp : Fin 3 → ℝ := fun i => p i - pstar
  set dw : Fin 3 → ℝ := fun i => w i - w2star
  set Sp := dp 0 + dp 1 + dp 2
  set Sw := dw 0 + dw 1 + dw 2
  set pt : Fin 3 → ℝ := fun i => dp i - Sp / 3
  set wt : Fin 3 → ℝ := fun i => dw i - Sw / 3
  -- Algebraic identity: LHS of hF_ge - 3*A3_of_a a - (1/2)*‖p - p*‖^2 =
  -- ((A_sym - 1/6) Sp^2 + B_sym Sp Sw + (C_sym - 1/6) Sw^2) +
  -- ∑_i ((A_anti - 1/2) pt_i^2 + B_anti pt_i wt_i + (C_anti - 1/2) wt_i^2)
  set A_sym := (4 / 3 : ℝ) * β - h' + 3
  set B_sym := (4 / 3 : ℝ) * β - (2 / 3 : ℝ) * h'
  set C_sym := (1 / 3 : ℝ) * β - 1
  set A_anti := β
  set B_anti := h' - 2 * β
  set C_anti := β - 3
  have hquad_id :
      ((∑ i : Fin 3, (1 / (1 - ustar) + β * ((s - p i + w i) - ustar) + β * ((s - p i + w i) - ustar) ^ 2)) +
      (∑ i : Fin 3, (2 / a ^ 2 + h' * (p i - pstar)) * (w i + w3)) -
      3 * w3 + 3 * (1 - s) ^ 2 - 3 * ∑ i : Fin 3, (w i) ^ 2) -
      (3 * A3_of_a a + (1 / 2 : ℝ) * ((∑ i : Fin 3, dp i ^ 2) + (∑ i : Fin 3, dw i ^ 2))) =
      ((A_sym - 1 / 6) * Sp ^ 2 + B_sym * Sp * Sw + (C_sym - 1 / 6) * Sw ^ 2) +
      ((A_anti - 1 / 2) * pt 0 ^ 2 + B_anti * pt 0 * wt 0 + (C_anti - 1 / 2) * wt 0 ^ 2) +
      ((A_anti - 1 / 2) * pt 1 ^ 2 + B_anti * pt 1 * wt 1 + (C_anti - 1 / 2) * wt 1 ^ 2) +
      ((A_anti - 1 / 2) * pt 2 ^ 2 + B_anti * pt 2 * wt 2 + (C_anti - 1 / 2) * wt 2 ^ 2) := by
    -- Keep w2star, tstar, β, h', inv_a2 opaque so linear_combination is instant!
    set inv_a2 := 2 / a ^ 2
    set tstar := t_of_a a
    have hA3_eq : A3_of_a a = 1 / tstar + inv_a2 * w2star + (inv_a2 - 1) * (1 - 3 * pstar - 3 * w2star) +
        (1 - 3 * pstar) ^ 2 - 3 * w2star ^ 2 := by
      simp only [A3_of_a, tstar, inv_a2, pstar, w2star]; ring
    have h1u : 1 - ustar = tstar := by simp only [ustar, tstar]; ring
    have hustar_eq : ustar = 2 * pstar + w2star := by
      simp only [ustar, t_of_a, pstar, w2star]; ring
    have hlin_w : β - (2 * inv_a2 - 3 + 6 * w2star) = 0 := by
      have : 2 * inv_a2 = 4 / a ^ 2 := by simp only [inv_a2]; ring
      linarith [hstat_w, this]
    have hlin_p : 2 * β + h' * (1 - 3 * pstar - 2 * w2star) - 3 * (inv_a2 - 1) - 6 * (1 - 3 * pstar) = 0 := by
      have : 1 - 3 * pstar - 2 * w2star = w2star + (1 - 3 * pstar - 3 * w2star) := by ring
      rw [this]; simp only [inv_a2, pstar, w2star]; linarith [hstat_p, hstat_w]
    rw [hA3_eq, h1u]
    simp only [Fin.sum_univ_three, s, sw, w3, dp, dw, Sp, Sw, pt, wt,
      A_sym, B_sym, C_sym, A_anti, B_anti, C_anti, hustar_eq]
    linear_combination (p 0 + p 1 + p 2 - 3 * pstar) * hlin_p +
      (w 0 + w 1 + w 2 - 3 * w2star) * hlin_w
  -- Certify positive-definiteness of Q_sym - (1/6)I and Q_anti - (1/2)I using a ∈ (0.8397909, 0.8397910)
  have ha_lo' : (8397909 / 10000000 : ℝ) < a := by linarith
  have ha_hi' : a < (8397910 / 10000000 : ℝ) := by linarith
  have ha2_lo : (70524875 / 100000000 : ℝ) < a ^ 2 := by nlinarith only [ha_lo']
  have ha2_hi : a ^ 2 < (70524893 / 100000000 : ℝ) := by nlinarith only [ha_lo', ha_hi']
  have ha3_lo : (59226147 / 100000000 : ℝ) < a ^ 3 := by nlinarith only [ha_lo', ha2_lo]
  have ha3_hi : a ^ 3 < (59226175 / 100000000 : ℝ) := by nlinarith only [ha_lo', ha_hi', ha2_hi]
  have ha4_lo : (49737575 / 100000000 : ℝ) < a ^ 4 := by nlinarith only [ha_lo', ha3_lo]
  have ha4_hi : a ^ 4 < (49737615 / 100000000 : ℝ) := by nlinarith only [ha_lo', ha_hi', ha3_hi]
  have hw2_lo : (15080 / 100000 : ℝ) < w2star := by
    simp only [w2star, w2_of_a]
    have hden : 4 * (3 * a ^ 3 - 2) < 0 := by linarith only [ha3_hi]
    rw [lt_div_iff_of_neg hden]
    linarith only [ha_lo', ha_hi', ha3_lo, ha3_hi, ha4_hi]
  have hw2_hi : w2star < (15084 / 100000 : ℝ) := by
    simp only [w2star, w2_of_a]
    have hden : 4 * (3 * a ^ 3 - 2) < 0 := by linarith only [ha3_hi]
    rw [div_lt_iff_of_neg hden]
    linarith only [ha_lo', ha_hi', ha3_lo, ha3_hi, ha4_lo]
  have hβ_eq : β = 4 / a ^ 2 - 3 + 6 * w2star := hstat_w
  have hβ_lo : (3576 / 1000 : ℝ) < β := by
    rw [hβ_eq]
    have h1 : (4 / (70524893 / 100000000 : ℝ)) < 4 / a ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos ha0) ha2_hi
    linarith only [h1, hw2_lo]
  have hβ_hi : β < (3578 / 1000 : ℝ) := by
    rw [hβ_eq]
    have h1 : 4 / a ^ 2 < 4 / (70524875 / 100000000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) ha2_lo
    linarith only [h1, hw2_hi]
  have hh'_lo : (6752 / 1000 : ℝ) < h' := by
    simp only [h']
    have h1 : (4 / (59226175 / 100000000 : ℝ)) < 4 / a ^ 3 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos ha0 3) ha3_hi
    linarith only [h1]
  have hh'_hi : h' < (6755 / 1000 : ℝ) := by
    simp only [h']
    have h1 : 4 / a ^ 3 < 4 / (59226147 / 100000000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) ha3_lo
    linarith only [h1]
  have hsym_pos : 0 < A_sym - 1 / 6 := by simp only [A_sym]; linarith only [hβ_lo, hh'_hi]
  have hsym_disc : 0 < 4 * (A_sym - 1 / 6) * (C_sym - 1 / 6) - B_sym ^ 2 := by
    simp only [A_sym, B_sym, C_sym]; nlinarith only [hβ_lo, hβ_hi, hh'_lo, hh'_hi]
  have hanti_pos : 0 < A_anti - 1 / 2 := by simp only [A_anti]; linarith only [hβ_lo]
  have hanti_disc : 0 < 4 * (A_anti - 1 / 2) * (C_anti - 1 / 2) - B_anti ^ 2 := by
    simp only [A_anti, B_anti, C_anti]; nlinarith only [hβ_lo, hβ_hi, hh'_lo, hh'_hi]
  have hq2_nn : ∀ {A B C x y : ℝ}, 0 < A → 0 < 4 * A * C - B ^ 2 → 0 ≤ A * x ^ 2 + B * x * y + C * y ^ 2 := by
    intro A B C x y hA hD
    have : 4 * A * (A * x ^ 2 + B * x * y + C * y ^ 2) =
        (2 * A * x + B * y) ^ 2 + (4 * A * C - B ^ 2) * y ^ 2 := by ring
    have hnn : 0 ≤ 4 * A * (A * x ^ 2 + B * x * y + C * y ^ 2) := by
      rw [this]; positivity
    exact nonneg_of_mul_nonneg_right hnn (by linarith)
  have hq_sym := hq2_nn hsym_pos hsym_disc (x := Sp) (y := Sw)
  have hq_a0 := hq2_nn hanti_pos hanti_disc (x := pt 0) (y := wt 0)
  have hq_a1 := hq2_nn hanti_pos hanti_disc (x := pt 1) (y := wt 1)
  have hq_a2 := hq2_nn hanti_pos hanti_disc (x := pt 2) (y := wt 2)
  linarith

/-- Exact finite-`q` projectively weight-uniform expectation formula `T_max(G_q)` at `k = 3`
from Theorem 1(2) (`m = q - 1`, `3 A + 3 B + C = 1`). -/
def Tmax_k3_unif (m A B C : ℝ) : ℝ :=
  1 / (1 - 2 * A - B) +
  2 * m * (odds (A + (B + C) / m) - odds A) +
  m ^ 2 * odds ((3 * B + C) / m - C / m ^ 2) -
  3 * m ^ 2 * odds (B / m) -
  m ^ 3 * odds (C / m ^ 2)

end ExactA3Algebra

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
