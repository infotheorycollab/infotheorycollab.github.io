import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Bernstein

/-!
# The `B = 2` Fourier–Walsh function `R(p_+, a, b; η)` (eq. (R-def)) and its bounds

* `Rfun x a b η` is `R(p_+, a, b; η)` with `p_+ = x`, `p_- = 1 - x`.
* `Rub η` is `2` for `η ≤ 1/3` and `(12 + 20 η) / (7 (1 + η))` otherwise.
* `Rfun_le_Rub`: `R ≤ Rub η` for `x ∈ (0,1)`, `a, b ∈ [-1,1]`, `A_2 > 0`, `η ∈ [0,1]`.
* `Rfun_rep`, `Rfun_phase`: `R(1/2, 1, -1; η) = 2`, and `R(1/2, 1, -1 + ε; η) > 2` for some
  `ε ∈ (0,1)` when `η ∈ (1/3, 1]`.

Rational identities are proved by `linear_combination` against the defining equations
`d * d⁻¹ = 1` of the denominators.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

/-- `R(p_+, a, b; η)` of eq. (R-def), with `p_+ = x` and `p_- = 1 - x`. -/
noncomputable def Rfun (x a b η : ℝ) : ℝ :=
  4 * x * (1 - x) + 1 - (x * a + (1 - x) * b) ^ 2 / (x * a ^ 2 + (1 - x) * b ^ 2)
  + 4 * η * x * (1 - x) * (a - b) ^ 2 * ((1 - x) * b - x * a) ^ 2 * (x * a + (1 - x) * b) ^ 2
    / ((x * a ^ 2 + (1 - x) * b ^ 2) *
      ((x * a ^ 2 + (1 - x) * b ^ 2) * (1 - η * (x * a + (1 - x) * b) ^ 2)
        + 4 * η * x * (1 - x) * a ^ 2 * b ^ 2))

/-- The upper bound `R_ub(η)` used in Theorem 2. -/
noncomputable def Rub (η : ℝ) : ℝ := if η ≤ 1 / 3 then 2 else (12 + 20 * η) / (7 * (1 + η))

theorem Rfun_neg (x a b η : ℝ) : Rfun x (-a) (-b) η = Rfun x a b η := by
  unfold Rfun; ring

theorem Rfun_swap (x a b η : ℝ) : Rfun (1 - x) b a η = Rfun x a b η := by
  unfold Rfun; ring

/-- `R` with the denominators written as inverses. -/
theorem Rfun_eq (x a b η : ℝ) : Rfun x a b η =
    4 * x * (1 - x) + 1 - (x * a + (1 - x) * b) ^ 2 * (x * a ^ 2 + (1 - x) * b ^ 2)⁻¹
    + η * (4 * x * (1 - x) * (a - b) ^ 2 * ((1 - x) * b - x * a) ^ 2 * (x * a + (1 - x) * b) ^ 2)
      * (x * a ^ 2 + (1 - x) * b ^ 2)⁻¹
      * ((x * a ^ 2 + (1 - x) * b ^ 2) + η * (4 * x * (1 - x) * a ^ 2 * b ^ 2
          - (x * a ^ 2 + (1 - x) * b ^ 2) * (x * a + (1 - x) * b) ^ 2))⁻¹ := by
  unfold Rfun
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem Rub_mono {η₁ η₂ : ℝ} (h0 : 0 ≤ η₁) (h : η₁ ≤ η₂) : Rub η₁ ≤ Rub η₂ := by
  unfold Rub
  by_cases h1 : η₁ ≤ 1 / 3
  · by_cases h2 : η₂ ≤ 1 / 3
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2]
      push_neg at h2
      rw [le_div_iff₀ (by linarith)]; linarith
  · have h2 : ¬ η₂ ≤ 1 / 3 := fun h2 => h1 (h.trans h2)
    rw [if_neg h1, if_neg h2]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-! ### The case `a = 1` -/

/-- `A_1` at `a = 1`. -/
def A1f (x b : ℝ) : ℝ := x + (1 - x) * b
/-- `A_2` at `a = 1`. -/
def A2f (x b : ℝ) : ℝ := x + (1 - x) * b ^ 2
/-- `C_0 = 4 x y b^2 - A_2 A_1^2` at `a = 1`. -/
def C0f (x b : ℝ) : ℝ := 4 * x * (1 - x) * b ^ 2 - A2f x b * A1f x b ^ 2
/-- `N_0 = 4 x y (1 - b)^2 (y b - x)^2 A_1^2` at `a = 1`. -/
def Nf (x b : ℝ) : ℝ := 4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2 * A1f x b ^ 2
/-- The bracket of Step 2. -/
def Brf (x b : ℝ) : ℝ := A2f x b * A1f x b ^ 2 - 4 * x * (1 - x) * b ^ 2
    + 4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2

theorem Rfun_a1_eq (x b η : ℝ) : Rfun x 1 b η = 4 * x * (1 - x) + 1 - A1f x b ^ 2 * (A2f x b)⁻¹
    + η * Nf x b * (A2f x b)⁻¹ * (A2f x b + η * C0f x b)⁻¹ := by
  rw [Rfun_eq]; simp only [A1f, A2f, C0f, Nf]; ring

theorem A2f_pos (x b : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < A2f x b := by
  unfold A2f
  have := mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg b)
  linarith

theorem A2f_le_one (x b : ℝ) (hx1 : x ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) : A2f x b ≤ 1 := by
  unfold A2f
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have := mul_le_of_le_one_right (sub_nonneg.mpr hx1) hb2
  linarith

theorem Nf_nonneg (x b : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ Nf x b := by
  unfold Nf
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0)
    (sub_nonneg.mpr hx1)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

/-- Positivity of `A_2 + η C_0` at `a = 1`. -/
theorem den_a1_pos (x b η : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 < (x + (1 - x) * b ^ 2) * (1 - η * (x + (1 - x) * b) ^ 2) + 4 * η * x * (1 - x) * b ^ 2 := by
  have hy : 0 < 1 - x := by linarith
  have hA2 : x ≤ x + (1 - x) * b ^ 2 := by nlinarith [sq_nonneg b]
  have hA1 : 1 - (x + (1 - x) * b) ^ 2 = (1 - x) * (1 - b) * (2 * x + (1 - x) * (1 + b)) := by ring
  have hpos : 0 ≤ (1 - x) * (1 - b) * (2 * x + (1 - x) * (1 + b)) := by
    apply mul_nonneg (mul_nonneg hy.le (by linarith))
    nlinarith
  -- the value at η = 1 is positive
  have h1 : 0 < (x + (1 - x) * b ^ 2) * (1 - (x + (1 - x) * b) ^ 2) + 4 * x * (1 - x) * b ^ 2 := by
    rcases lt_or_eq_of_le hb1 with hb | hb
    · have : 0 < (1 - x) * (1 - b) * (2 * x + (1 - x) * (1 + b)) := by
        apply mul_pos (mul_pos hy (by linarith)); nlinarith
      rw [hA1]
      have : 0 ≤ 4 * x * (1 - x) * b ^ 2 := by positivity
      nlinarith
    · subst hb; nlinarith
  have e : (x + (1 - x) * b ^ 2) * (1 - η * (x + (1 - x) * b) ^ 2) + 4 * η * x * (1 - x) * b ^ 2
      = (1 - η) * (x + (1 - x) * b ^ 2)
        + η * ((x + (1 - x) * b ^ 2) * (1 - (x + (1 - x) * b) ^ 2) + 4 * x * (1 - x) * b ^ 2) := by
    ring
  rw [e]
  rcases lt_or_eq_of_le hη1 with h | h
  · have : 0 < (1 - η) * (x + (1 - x) * b ^ 2) := mul_pos (by linarith) (by linarith)
    have : 0 ≤ η * ((x + (1 - x) * b ^ 2) * (1 - (x + (1 - x) * b) ^ 2)
        + 4 * x * (1 - x) * b ^ 2) := mul_nonneg hη0 h1.le
    linarith
  · subst h; simpa using h1

/-- `E(x, b) ≥ 0` (Step 4). -/

theorem Dpos (x b η : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 < A2f x b + η * C0f x b := by
  have h := den_a1_pos x b η hx0 hx1 hb0 hb1 hη0 hη1
  have e : A2f x b + η * C0f x b = (x + (1 - x) * b ^ 2) * (1 - η * (x + (1 - x) * b) ^ 2)
      + 4 * η * x * (1 - x) * b ^ 2 := by simp only [A2f, C0f, A1f]; ring
  rw [e]; exact h

/-- `E(x, b) ≥ 0` (Step 2). -/
theorem E_nonneg (x b : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ 3 * (x + (1 - x) * b ^ 2) - ((x + (1 - x) * b ^ 2) * (x + (1 - x) * b) ^ 2
      - 4 * x * (1 - x) * b ^ 2 + 4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2) := by
  set y := 1 - x with hy
  have hy0 : 0 ≤ y := by linarith
  set A1 := x + y * b with hA1
  set A2 := x + y * b ^ 2 with hA2
  have hA2le : A2 ≤ 1 := by
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have : y * b ^ 2 ≤ y := mul_le_of_le_one_right hy0 hb2
    linarith
  have hA2ge : 0 ≤ A2 := by positivity
  have i4 : x - y * b ^ 2 = (x - y * b) * A1 + x * y * (1 - b ^ 2) := by
    simp only [hA1, hy]; ring
  have hE : 3 * A2 - (A2 * A1 ^ 2 - 4 * x * y * b ^ 2 + 4 * x * y * (1 - b) ^ 2 * (y * b - x) ^ 2)
      = 3 * A2 * (1 - A2) + 3 * A2 * A1 ^ 2 + 4 * x ^ 2 * y ^ 2 * (1 - b ^ 2) ^ 2
        - (x - y * b ^ 2) ^ 2 := by
    simp only [hA1, hA2, hy]; ring
  have h1 : (x - y * b ^ 2) ^ 2 ≤ 2 * ((x - y * b) * A1) ^ 2 + 2 * (x * y * (1 - b ^ 2)) ^ 2 := by
    rw [i4]; nlinarith [sq_nonneg ((x - y * b) * A1 - x * y * (1 - b ^ 2))]
  have h2 : (x - y * b) ^ 2 ≤ A2 := by
    have : A2 - (x - y * b) ^ 2 = x * y * (1 + b) ^ 2 := by simp only [hA2, hy]; ring
    have : 0 ≤ x * y * (1 + b) ^ 2 := by positivity
    linarith
  have h3 : ((x - y * b) * A1) ^ 2 ≤ A2 * A1 ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rw [hE]
  have : 0 ≤ 3 * A2 * (1 - A2) := by nlinarith
  have : 0 ≤ A2 * A1 ^ 2 := by positivity
  nlinarith [sq_nonneg (x * y * (1 - b ^ 2))]


theorem E_nonneg' (x b : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ 3 * A2f x b - Brf x b := by
  have := E_nonneg x b hx0 hx1 hb0 hb1
  simp only [Brf, A2f, A1f]
  linarith

/-- Step 2: `R(x, 1, b; η) ≤ 2` for `η ∈ [0, 1/3]`. -/
theorem Rfun_a1_le_two (x b η : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 3) : Rfun x 1 b η ≤ 2 := by
  have hA2 := A2f_pos x b hx0 hx1.le
  have hD := Dpos x b η hx0 hx1 hb0 hb1 hη0 (by linarith)
  have hw := mul_inv_cancel₀ hD.ne'
  have key : 2 - Rfun x 1 b η = (x - (1 - x)) ^ 2 + (A2f x b)⁻¹ * (A2f x b + η * C0f x b)⁻¹
      * (A1f x b ^ 2 * (A2f x b - η * Brf x b)) := by
    rw [Rfun_a1_eq]
    simp only [A1f, A2f, C0f, Nf, Brf] at hw ⊢
    linear_combination (-((x + (1 - x) * b) ^ 2 * (x + (1 - x) * b ^ 2)⁻¹)) * hw
  have hE := E_nonneg' x b hx0.le hx1.le hb0 hb1
  have hnum : 0 ≤ A2f x b - η * Brf x b := by
    rcases le_total (Brf x b) 0 with h | h
    · nlinarith
    · nlinarith
  have h1 : 0 ≤ (A2f x b)⁻¹ * (A2f x b + η * C0f x b)⁻¹ * (A1f x b ^ 2 * (A2f x b - η * Brf x b)) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hA2.le) (inv_nonneg.mpr hD.le))
      (mul_nonneg (sq_nonneg _) hnum)
  have h2 := sq_nonneg (x - (1 - x))
  linarith

/-- Appendix A: `R(x, 1, b; 1) ≤ 16/7`. -/
theorem Rfun_a1_eta1 (x b : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    Rfun x 1 b 1 ≤ 16 / 7 := by
  have hy : 0 < 1 - x := by linarith
  have hA2 := A2f_pos x b hx0 hx1.le
  have hD := Dpos x b 1 hx0 hx1 hb0 hb1 zero_le_one le_rfl
  have hb := mul_inv_cancel₀ hA2.ne'
  have hw := mul_inv_cancel₀ hD.ne'
  have key : 16 / 7 - Rfun x 1 b 1 = (1 - x) * Ppoly (1 - x) b / 7 * (A2f x b)⁻¹
      * (A2f x b + 1 * C0f x b)⁻¹ := by
    rw [Rfun_a1_eq]
    simp only [A1f, A2f, C0f, Nf, Ppoly] at hb hw ⊢
    linear_combination (-(16 / 7 - 4 * x * (1 - x) - 1)) * hb
      + (-(16 / 7 - 4 * x * (1 - x) - 1) * (x + (1 - x) * b ^ 2) * (x + (1 - x) * b ^ 2)⁻¹
        - (x + (1 - x) * b) ^ 2 * (x + (1 - x) * b ^ 2)⁻¹) * hw
  have hP := Ppoly_nonneg (1 - x) b hy.le (by linarith) hb0 hb1
  have : 0 ≤ (1 - x) * Ppoly (1 - x) b / 7 * (A2f x b)⁻¹ * (A2f x b + 1 * C0f x b)⁻¹ :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hy.le hP) (by norm_num))
      (inv_nonneg.mpr hA2.le)) (inv_nonneg.mpr hD.le)
  linarith

/-- Möbius interpolation of the last term (Step 3), multiplied by `1 + η`. -/
theorem T_interp (A2 C0 η : ℝ) (hA2 : 0 < A2) (hC : C0 ≤ A2) (h1 : 0 < A2 + 1 * C0)
    (h3 : 0 < A2 + 1 / 3 * C0) (hdη : 0 < A2 + η * C0) (hη0 : 1 / 3 ≤ η) (hη1 : η ≤ 1) :
    (1 + η) * (η * (A2 + η * C0)⁻¹) ≤
      2 * (1 - η) * (1 / 3 * (A2 + 1 / 3 * C0)⁻¹) + (3 * η - 1) * (1 * (A2 + 1 * C0)⁻¹) := by
  have hu := mul_inv_cancel₀ h3.ne'
  have hv := mul_inv_cancel₀ h1.ne'
  have hw := mul_inv_cancel₀ hdη.ne'
  have key : 2 * (1 - η) * (1 / 3 * (A2 + 1 / 3 * C0)⁻¹) + (3 * η - 1) * (1 * (A2 + 1 * C0)⁻¹)
      - (1 + η) * (η * (A2 + η * C0)⁻¹)
      = A2 * (A2 - C0) * (1 - η) * (3 * η - 1) / 3
        * ((A2 + 1 / 3 * C0)⁻¹ * (A2 + 1 * C0)⁻¹ * (A2 + η * C0)⁻¹) := by
    linear_combination
      (-(2 * (1 - η) / 3) * (A2 + 1 / 3 * C0)⁻¹
        + (1 + η) * η * (A2 + η * C0)⁻¹ * (A2 + 1 / 3 * C0) * (A2 + 1 / 3 * C0)⁻¹) * hv
      + (-(2 * (1 - η) / 3) * (A2 + 1 / 3 * C0)⁻¹ * (A2 + 1 * C0) * (A2 + 1 * C0)⁻¹
        - (3 * η - 1) * (A2 + 1 * C0)⁻¹ * (A2 + 1 / 3 * C0) * (A2 + 1 / 3 * C0)⁻¹) * hw
      + (-(3 * η - 1) * (A2 + 1 * C0)⁻¹ + (1 + η) * η * (A2 + η * C0)⁻¹) * hu
  have : 0 ≤ A2 * (A2 - C0) * (1 - η) * (3 * η - 1) / 3
      * ((A2 + 1 / 3 * C0)⁻¹ * (A2 + 1 * C0)⁻¹ * (A2 + η * C0)⁻¹) := by
    apply mul_nonneg
    · apply div_nonneg _ (by norm_num)
      exact mul_nonneg (mul_nonneg (mul_nonneg hA2.le (by linarith)) (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr h3.le) (inv_nonneg.mpr h1.le))
        (inv_nonneg.mpr hdη.le)
  linarith

/-- Steps 2–3: `R(x, 1, b; η) ≤ R_ub(η)` for `η ∈ [0, 1]`. -/
theorem Rfun_a1_le_Rub (x b η : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Rfun x 1 b η ≤ Rub η := by
  unfold Rub
  split_ifs with h
  · exact Rfun_a1_le_two x b η hx0 hx1 hb0 hb1 hη0 h
  push_neg at h
  have hA2 := A2f_pos x b hx0 hx1.le
  have hA2le := A2f_le_one x b hx1.le hb0 hb1
  have hC : C0f x b ≤ A2f x b := by
    have e : 4 * x * (1 - x) * b ^ 2 = A2f x b ^ 2 - (x - (1 - x) * b ^ 2) ^ 2 := by
      unfold A2f; ring
    have h1 : 0 ≤ A2f x b * A1f x b ^ 2 := mul_nonneg hA2.le (sq_nonneg _)
    have h2 := mul_nonneg hA2.le (sub_nonneg.mpr hA2le)
    have h3 := sq_nonneg (x - (1 - x) * b ^ 2)
    unfold C0f
    nlinarith
  have hN := Nf_nonneg x b hx0.le hx1.le
  have hT := T_interp (A2f x b) (C0f x b) η hA2 hC (Dpos x b 1 hx0 hx1 hb0 hb1 zero_le_one le_rfl)
    (Dpos x b (1 / 3) hx0 hx1 hb0 hb1 (by norm_num) (by norm_num))
    (Dpos x b η hx0 hx1 hb0 hb1 hη0 hη1) h.le hη1
  have hR13 := Rfun_a1_le_two x b (1 / 3) hx0 hx1 hb0 hb1 (by norm_num) le_rfl
  have hR1 := Rfun_a1_eta1 x b hx0 hx1 hb0 hb1
  rw [Rfun_a1_eq] at hR13 hR1 ⊢
  have hK : 0 ≤ Nf x b * (A2f x b)⁻¹ := mul_nonneg hN (inv_nonneg.mpr hA2.le)
  have ha := mul_le_mul_of_nonneg_left hT hK
  have hb := mul_le_mul_of_nonneg_left hR13 (show (0 : ℝ) ≤ 2 * (1 - η) by linarith)
  have hc := mul_le_mul_of_nonneg_left hR1 (show (0 : ℝ) ≤ 3 * η - 1 by linarith)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 7 * (1 + η))]
  linarith [ha, hb, hc]

/-! ### Reduction to `a = 1` (Step 1) -/

/-- Scaling identity: `R(x, l, l b; η) = R(x, 1, b; η l^2)`. -/
theorem Rfun_scale_eq (x b η l : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    Rfun x l (l * b) η = Rfun x 1 b (η * l ^ 2) := by
  have hA2 := A2f_pos x b hx0 hx1.le
  have hl2 : 0 < l ^ 2 := pow_pos hl0 2
  have hl21 : l ^ 2 ≤ 1 := by nlinarith
  have hDp := Dpos x b (η * l ^ 2) hx0 hx1 hb0 hb1 (mul_nonneg hη0 (sq_nonneg l))
    (by nlinarith [mul_le_mul hη1 hl21 hl2.le zero_le_one])
  have eA : x * l ^ 2 + (1 - x) * (l * b) ^ 2 = l ^ 2 * A2f x b := by unfold A2f; ring
  have eD : x * l ^ 2 + (1 - x) * (l * b) ^ 2 + η * (4 * x * (1 - x) * l ^ 2 * (l * b) ^ 2
      - (x * l ^ 2 + (1 - x) * (l * b) ^ 2) * (x * l + (1 - x) * (l * b)) ^ 2)
      = l ^ 2 * (A2f x b + η * l ^ 2 * C0f x b) := by simp only [A2f, C0f, A1f]; ring
  have ha := mul_inv_cancel₀ (show x * l ^ 2 + (1 - x) * (l * b) ^ 2 ≠ 0 by
    rw [eA]; exact (mul_pos hl2 hA2).ne')
  have hdl := mul_inv_cancel₀ (show x * l ^ 2 + (1 - x) * (l * b) ^ 2 + η * (4 * x * (1 - x)
      * l ^ 2 * (l * b) ^ 2 - (x * l ^ 2 + (1 - x) * (l * b) ^ 2) * (x * l + (1 - x) * (l * b)) ^ 2)
      ≠ 0 by rw [eD]; exact (mul_pos hl2 hDp).ne')
  have hb := mul_inv_cancel₀ hA2.ne'
  have hdp := mul_inv_cancel₀ hDp.ne'
  rw [Rfun_eq, Rfun_eq]
  simp only [A1f, A2f, C0f] at hb hdp
  linear_combination
    ((x + (1 - x) * b) ^ 2 * (-(x + (1 - x) * b ^ 2)⁻¹)
      + η * (4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2 * (x + (1 - x) * b) ^ 2) * l ^ 2
        * ((x + (1 - x) * b ^ 2)⁻¹ * l ^ 2 * (x * l ^ 2 + (1 - x) * (l * b) ^ 2 + η * (4 * x * (1 - x)
      * l ^ 2 * (l * b) ^ 2 - (x * l ^ 2 + (1 - x) * (l * b) ^ 2) * (x * l + (1 - x) * (l * b)) ^ 2))⁻¹))
      * ha
    + ((x + (1 - x) * b) ^ 2 * l ^ 2 * (x * l ^ 2 + (1 - x) * (l * b) ^ 2)⁻¹
      + η * (4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2 * (x + (1 - x) * b) ^ 2) * l ^ 2
        * (-(l ^ 2 * (x * l ^ 2 + (1 - x) * (l * b) ^ 2)⁻¹) * l ^ 2 * (x * l ^ 2 + (1 - x) * (l * b) ^ 2
      + η * (4 * x * (1 - x) * l ^ 2 * (l * b) ^ 2 - (x * l ^ 2 + (1 - x) * (l * b) ^ 2)
        * (x * l + (1 - x) * (l * b)) ^ 2))⁻¹)) * hb
    + (η * (4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2 * (x + (1 - x) * b) ^ 2) * l ^ 2
        * (x + (1 - x) * b ^ 2)⁻¹ * (x + (1 - x) * b ^ 2 + η * l ^ 2 * (4 * x * (1 - x) * b ^ 2
          - (x + (1 - x) * b ^ 2) * (x + (1 - x) * b) ^ 2))⁻¹) * hdl
    + (η * (4 * x * (1 - x) * (1 - b) ^ 2 * ((1 - x) * b - x) ^ 2 * (x + (1 - x) * b) ^ 2) * l ^ 2
        * (-(x + (1 - x) * b ^ 2)⁻¹ * l ^ 2 * (x * l ^ 2 + (1 - x) * (l * b) ^ 2
      + η * (4 * x * (1 - x) * l ^ 2 * (l * b) ^ 2 - (x * l ^ 2 + (1 - x) * (l * b) ^ 2)
        * (x * l + (1 - x) * (l * b)) ^ 2))⁻¹)) * hdp

/-- Steps 1–3 combined: `R(x, a, b; η) ≤ R_ub(η)` on the whole admissible domain. -/
theorem Rfun_le_Rub (x a b η : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (ha0 : -1 ≤ a) (ha1 : a ≤ 1)
    (hb0 : -1 ≤ b) (hb1 : b ≤ 1) (hA2 : 0 < x * a ^ 2 + (1 - x) * b ^ 2)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Rfun x a b η ≤ Rub η := by
  have main : ∀ x a b : ℝ, 0 < x → x < 1 → 0 < a → a ≤ 1 → |b| ≤ a →
      Rfun x a b η ≤ Rub η := by
    intro x a b hx0 hx1 ha0 ha1 hba
    have hb : |b / a| ≤ 1 := by rw [abs_div, abs_of_pos ha0, div_le_one ha0]; exact hba
    have e : b = a * (b / a) := (mul_div_cancel₀ b ha0.ne').symm
    rw [e]
    have hb' := abs_le.mp hb
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    rw [Rfun_scale_eq x (b / a) η a hx0 hx1 hb'.1 hb'.2 hη0 hη1 ha0 ha1]
    exact (Rfun_a1_le_Rub x (b / a) (η * a ^ 2) hx0 hx1 hb'.1 hb'.2
      (mul_nonneg hη0 (sq_nonneg a)) (by nlinarith [mul_le_mul hη1 ha2 (sq_nonneg a) zero_le_one])).trans
      (Rub_mono (mul_nonneg hη0 (sq_nonneg a)) (mul_le_of_le_one_right hη0 ha2))
  have main2 : ∀ x a b : ℝ, 0 < x → x < 1 → |a| ≤ 1 → |b| ≤ |a| → a ≠ 0 →
      Rfun x a b η ≤ Rub η := by
    intro x a b hx0 hx1 ha hba ha0
    rcases lt_or_gt_of_ne ha0 with h | h
    · rw [← Rfun_neg]
      apply main x (-a) (-b) hx0 hx1 (by linarith) (by rw [abs_of_neg h] at ha; linarith)
      rw [abs_neg]; rw [abs_of_neg h] at hba; exact hba
    · apply main x a b hx0 hx1 h (by rw [abs_of_pos h] at ha; exact ha)
      rw [abs_of_pos h] at hba; exact hba
  rcases le_total |b| |a| with h | h
  · apply main2 x a b hx0 hx1 (abs_le.mpr ⟨ha0, ha1⟩) h
    intro ha; subst ha
    have : b = 0 := by simpa using le_antisymm h (abs_nonneg b)
    subst this; simp at hA2
  · rw [← Rfun_swap]
    apply main2 (1 - x) b a (by linarith) (by linarith) (abs_le.mpr ⟨hb0, hb1⟩) h
    intro hb; subst hb
    have : a = 0 := by simpa using le_antisymm h (abs_nonneg a)
    subst this; simp at hA2

/-! ### Phase transition at `η = 1/3` (Theorem 2(2)) -/

theorem Rfun_rep (η : ℝ) : Rfun (1 / 2) 1 (-1) η = 2 := by
  unfold Rfun; norm_num

/-- For `η ∈ (1/3, 1]`, `R(1/2, 1, -1 + ε; η) > 2` with `ε = (3η - 1)/16 ∈ (0, 1)`. -/
theorem Rfun_phase (η : ℝ) (hη0 : 1 / 3 < η) (hη1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2 < Rfun (1 / 2) 1 (-1 + ε) η := by
  refine ⟨(3 * η - 1) / 16, by linarith, by linarith, ?_⟩
  have he0 : 0 < (3 * η - 1) / 16 := by linarith
  have he1 : (3 * η - 1) / 16 ≤ 1 / 8 := by linarith
  generalize hε : (3 * η - 1) / 16 = ε at he0 he1 ⊢
  have hA2p : 0 < 1 / 2 + 1 / 2 * (-1 + ε) ^ 2 := by positivity
  have hA2le : 1 / 2 + 1 / 2 * (-1 + ε) ^ 2 ≤ 1 := by nlinarith
  have hs : (ε / 2) ^ 2 ≤ 1 := by nlinarith
  have hηs := mul_le_mul hη1 hs (sq_nonneg _) zero_le_one
  have ht0 : 0 ≤ 1 - η * (ε / 2) ^ 2 := by linarith
  have hDen : 0 < (1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2 := by
    have h1 : 0 < η * (1 - ε) ^ 2 := by
      have : 0 < 1 - ε := by linarith
      exact mul_pos (by linarith) (pow_pos this 2)
    have h2 := mul_nonneg hA2p.le ht0
    linarith
  have hDle : (1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2
      ≤ 1 + η := by
    have h1 := mul_le_mul_of_nonneg_right hA2le ht0
    have h2 : η * (1 - ε) ^ 2 ≤ η * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h3 : 0 ≤ η * (ε / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have h4 : 16 - 32 * ε ≤ (2 - ε) ^ 4 := by
    have e : (2 - ε) ^ 4 - (16 - 32 * ε) = ε ^ 2 * ((ε - 4) ^ 2 + 8) := by ring
    have : 0 ≤ ε ^ 2 * ((ε - 4) ^ 2 + 8) := by positivity
    linarith
  have hF : 0 < η * (2 - ε) ^ 4 / 4
      - ((1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2) := by
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ η by linarith)
    have h6 : η * ε = η * (3 * η - 1) / 16 := by rw [← hε]; ring
    nlinarith [mul_pos (show (0 : ℝ) < 3 * η - 1 by linarith)
      (show (0 : ℝ) < 1 - η / 2 by linarith)]
  have hw := mul_inv_cancel₀ hDen.ne'
  have key : Rfun (1 / 2) 1 (-1 + ε) η - 2 = (ε / 2) ^ 2 * (η * (2 - ε) ^ 4 / 4
      - ((1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2))
      * (1 / 2 + 1 / 2 * (-1 + ε) ^ 2)⁻¹
      * ((1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2)⁻¹ := by
    rw [Rfun_eq]
    linear_combination ((ε / 2) ^ 2 * (1 / 2 + 1 / 2 * (-1 + ε) ^ 2)⁻¹) * hw
  have : 0 < (ε / 2) ^ 2 * (η * (2 - ε) ^ 4 / 4
      - ((1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2))
      * (1 / 2 + 1 / 2 * (-1 + ε) ^ 2)⁻¹
      * ((1 / 2 + 1 / 2 * (-1 + ε) ^ 2) * (1 - η * (ε / 2) ^ 2) + η * (1 - ε) ^ 2)⁻¹ :=
    mul_pos (mul_pos (mul_pos (pow_pos (by linarith) 2) hF) (inv_pos.mpr hA2p)) (inv_pos.mpr hDen)
  linarith

end InfoTheory.PaperProofs.InformationVelocityBscTandem
