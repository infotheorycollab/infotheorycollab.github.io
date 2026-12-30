import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs

/-!
# Lemma 1: Asymmetric Curve Geometry and Analytic Continuation

Formalization of Lemma 1 (`lem:curve-geom`) and Appendix A.1 of
`paper/slotted-aloha-three-user-stability/main.tex`:
- Step 1: Branch-1 positivity identities (eqs. (32)–(33)) `C(y_max) > A(y_max) > 0`,
  sign pattern of the degree-≤4 discriminant polynomial `D_x(y)`, existence of the
  unique negative-discriminant interval `(y₁, y₂) ⊂ (0, y_max)`, strict ordering
  `x₁ < 0 < 1 < x₂ < x_eq` (uniform across `λ₃ < s₃`, `λ₃ = s₃`, `λ₃ > s₃`),
  and Bernoulli `φ₂(x₁) > 0`.
- Step 2: Strict monotonicity of `|x_+(y)|² = C(y) / A(y)` on `[y₁, y₂]`,
  implying injectivity of `y ↦ x_+(y)` and `|x_+(y)| ≤ x₂ < x_eq`.
- Step 3: Dual quadratic `A_y(x) y² + B_y(x) y + C_y(x) = 0`:
  for every `x ∈ (1, x_eq)`, one root in `(0, 1)`, one root in `(1, ∞)`, and zero
  negative roots; Rouché strict inequality on `|x| = 1, x ≠ 1, |y| = 1`;
  and pole-freeness of `y₀` at `x_A` (Bernoulli) and everywhere on `overline(Ω₂)` (Geometric).
-/

noncomputable section

open Real Complex Set Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

namespace Params3

variable {P : Params3}

/-! ### Equilibrium points and Branch-1 positivity (eqs. (32)–(33)) -/

lemma xEq_gt_one (hB1 : P.Branch1) (law : ArrivalLaw) : 1 < P.xEq law := by
  have hlam2 := P.lam2_lt_s2 hB1
  have hs2_lt1 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  cases law with
  | bernoulli =>
    unfold xEq
    have hden : 0 < P.lam2 * (1 - P.s2) := mul_pos P.hlam2_pos (by linarith)
    rw [one_lt_div hden]
    nlinarith
  | geometric =>
    unfold xEq
    exact (one_lt_div P.hlam2_pos).mpr hlam2

lemma yEq_pos (hB1 : P.Branch1) (law : ArrivalLaw) : 0 < P.yEq law := by
  have hlam3_lt1 := P.lam3_lt_one hB1
  have hs3_lt1 : P.s3 < 1 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
  cases law with
  | bernoulli =>
    unfold yEq
    exact div_pos (mul_pos P.s3_pos (by linarith)) (mul_pos P.hlam3_pos (by linarith))
  | geometric =>
    unfold yEq
    exact div_pos P.s3_pos P.hlam3_pos

lemma yMax_pos (hB1 : P.Branch1) (law : ArrivalLaw) : 0 < P.yMax law :=
  lt_min zero_lt_one (yEq_pos hB1 law)

lemma yMax_le_one (law : ArrivalLaw) : P.yMax law ≤ 1 := min_le_left _ _

lemma yEq_lt_one_iff (hB1 : P.Branch1) (law : ArrivalLaw) :
    P.yEq law < 1 ↔ P.s3 < P.lam3 := by
  have hlam3_lt1 := P.lam3_lt_one hB1
  have hs3_lt1 : P.s3 < 1 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
  cases law with
  | bernoulli =>
    unfold yEq
    have hden : 0 < P.lam3 * (1 - P.s3) := mul_pos P.hlam3_pos (by linarith)
    rw [div_lt_one hden]
    constructor <;> intro h <;> nlinarith
  | geometric =>
    unfold yEq
    exact div_lt_one P.hlam3_pos

/-- Exact Branch-1 positivity identity (eq. (32), Bernoulli). -/
lemma branch1_pos_bernoulli (hB1 : P.Branch1) :
    P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3) =
      (1 - P.q1 * P.p3) * (P.s2 - P.lam2) +
        P.q1 * P.p3 * P.s2 * (1 - P.a2 / (1 - P.p3) - P.a3 / P.p3) ∧
    0 < P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3) := by
  have hid : P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3) =
      (1 - P.q1 * P.p3) * (P.s2 - P.lam2) +
        P.q1 * P.p3 * P.s2 * (1 - P.a2 / (1 - P.p3) - P.a3 / P.p3) := by
    have h1 : 1 - P.p3 ≠ 0 := by linarith [P.hp3_lt]
    have h2 : P.p3 ≠ 0 := P.hp3_pos.ne'
    have hq1 : P.q1 ≠ 0 := P.q1_pos.ne'
    unfold s2 s3 a2 a3
    field_simp [h1, h2, hq1]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 0 < 1 - P.q1 * P.p3 := by nlinarith [P.q1_le_one, P.hp3_lt, P.q1_pos, P.hp3_pos]
  have h2 : 0 < P.s2 - P.lam2 := by linarith [P.lam2_lt_s2 hB1]
  have h3 : 0 < 1 - P.a2 / (1 - P.p3) - P.a3 / P.p3 := by linarith [hB1.2]
  have h4 : 0 < P.q1 * P.p3 * P.s2 := mul_pos (mul_pos P.q1_pos P.hp3_pos) P.s2_pos
  nlinarith

/-- Exact Branch-1 positivity identity (eq. (33), Geometric). -/
lemma branch1_pos_geometric (hB1 : P.Branch1) :
    P.s2 - P.lam2 * (1 + P.lam3 - P.s3) =
      (P.s2 - P.lam2) * (1 - P.p3 / (1 - P.p3) * P.lam2) +
        P.lam2 * P.q1 * P.p3 * (1 - P.a2 / (1 - P.p3) - P.a3 / P.p3) ∧
    0 < P.s2 - P.lam2 * (1 + P.lam3 - P.s3) := by
  have hid : P.s2 - P.lam2 * (1 + P.lam3 - P.s3) =
      (P.s2 - P.lam2) * (1 - P.p3 / (1 - P.p3) * P.lam2) +
        P.lam2 * P.q1 * P.p3 * (1 - P.a2 / (1 - P.p3) - P.a3 / P.p3) := by
    have h1 : 1 - P.p3 ≠ 0 := by linarith [P.hp3_lt]
    have h2 : P.p3 ≠ 0 := P.hp3_pos.ne'
    have hq1 : P.q1 ≠ 0 := P.q1_pos.ne'
    unfold s2 s3 a2 a3
    field_simp [h1, h2, hq1]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hlam2 := P.lam2_lt_s2 hB1
  have h1 : 0 < 1 - P.p3 / (1 - P.p3) * P.lam2 := by
    have hmul : P.p3 / (1 - P.p3) * P.lam2 < P.c := by
      have h1' : 0 < 1 - P.p3 := by linarith [P.hp3_lt]
      have h2' : P.p3 / (1 - P.p3) * P.s2 = P.c := by
        unfold s2 c; field_simp [h1'.ne']
      have hp3_div : 0 < P.p3 / (1 - P.p3) := div_pos P.hp3_pos h1'
      nlinarith
    have hc_lt1 : P.c < 1 := by
      unfold c
      have h1 : P.q1 * P.p2 ≤ 1 * P.p2 := mul_le_mul_of_nonneg_right P.q1_le_one P.hp2_pos.le
      have h2 : P.q1 * P.p2 < 1 := by linarith [P.hp2_lt]
      have h3 : P.q1 * P.p2 * P.p3 < 1 * 1 :=
        mul_lt_mul'' h2 P.hp3_lt (mul_nonneg P.q1_pos.le P.hp2_pos.le) P.hp3_pos.le
      linarith
    linarith
  have h2 : 0 < P.s2 - P.lam2 := by linarith
  have h3 : 0 < 1 - P.a2 / (1 - P.p3) - P.a3 / P.p3 := by linarith [hB1.2]
  have h4 : 0 < P.lam2 * P.q1 * P.p3 := mul_pos (mul_pos P.hlam2_pos P.q1_pos) P.hp3_pos
  exact add_pos (mul_pos h2 h1) (mul_pos h4 h3)

/-- `C(y) > 0` for all `y` and `A(y) > 0` for all `y ∈ (0, 1]`. -/
lemma coeffC_pos (hB1 : P.Branch1) (law : ArrivalLaw) (y : ℝ) : 0 < P.coeffC law y := by
  cases law with
  | bernoulli =>
    unfold coeffC
    exact mul_pos (by linarith [P.lam2_lt_one hB1]) P.s2_pos
  | geometric =>
    unfold coeffC; exact P.s2_pos

lemma coeffA_pos_of_mem_Ioc (law : ArrivalLaw) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < P.coeffA law y := by
  cases law with
  | bernoulli =>
    unfold coeffA
    have hs2 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
    have hv : 0 ≤ y⁻¹ - 1 := by
      have : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
      linarith
    exact mul_pos P.hlam2_pos (by nlinarith [P.s3_pos])
  | geometric =>
    unfold coeffA
    exact mul_pos P.hlam2_pos (by nlinarith [P.hlam3_pos])

/-- `C(y_max) > A(y_max) > 0` under Branch 1 (Step 1 of Lemma 1). -/
lemma coeffC_gt_coeffA_yMax (hB1 : P.Branch1) (law : ArrivalLaw) :
    P.coeffA law (P.yMax law) < P.coeffC law (P.yMax law) ∧
    0 < P.coeffA law (P.yMax law) := by
  have hypos := yMax_pos hB1 law
  have hyle1 := yMax_le_one (P := P) law
  have hApos := P.coeffA_pos_of_mem_Ioc law hypos hyle1
  refine ⟨?_, hApos⟩
  by_cases hle : P.lam3 ≤ P.s3
  · have hy1 : P.yMax law = 1 := by
      unfold yMax
      apply min_eq_left
      by_contra hlt
      push_neg at hlt
      have := (yEq_lt_one_iff hB1 law).mp hlt
      linarith
    rw [hy1]
    have hlam2 := P.lam2_lt_s2 hB1
    cases law with
    | bernoulli =>
      unfold coeffA coeffC; simp; nlinarith
    | geometric =>
      unfold coeffA coeffC; simp; linarith
  · push_neg at hle
    have hy_eq : P.yMax law = P.yEq law := by
      unfold yMax
      exact min_eq_right ((yEq_lt_one_iff hB1 law).mpr hle).le
    rw [hy_eq]
    cases law with
    | bernoulli =>
      unfold coeffA coeffC yEq
      have hlam3_lt1 := P.lam3_lt_one hB1
      have hs3_pos := P.s3_pos
      have hlam3_pos := P.hlam3_pos
      have h1ms3 : 0 < 1 - P.s3 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
      have h1ml3 : 0 < 1 - P.lam3 := by linarith
      have hsub : (1 - P.lam2) * P.s2 -
          P.lam2 * (1 - P.s2 + P.s3 * ((P.s3 * (1 - P.lam3) / (P.lam3 * (1 - P.s3)))⁻¹ - 1)) =
          (P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3)) / (1 - P.lam3) := by
        field_simp [hs3_pos.ne', hlam3_pos.ne', h1ms3.ne', h1ml3.ne']
        ring
      have hpos : 0 < (P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3)) / (1 - P.lam3) :=
        div_pos (branch1_pos_bernoulli hB1).2 h1ml3
      linarith
    | geometric =>
      unfold coeffA coeffC yEq
      have hsub : P.s2 - P.lam2 * (1 + P.lam3 * (1 - P.s3 / P.lam3)) =
          P.s2 - P.lam2 * (1 + P.lam3 - P.s3) := by
        field_simp [P.hlam3_pos.ne']
        ring
      linarith [(branch1_pos_geometric hB1).2]

/-- Exact sum `A(y) + B(y) + C(y)` factored by `(y - 1)` and `(y - y_eq)`:
- `A(y_max) + B(y_max) + C(y_max) = 0`,
- `A(y) + B(y) + C(y) > 0` for all `y ∈ (0, y_max)`. -/
lemma coeff_sum_yMax_eq_zero (hB1 : P.Branch1) (law : ArrivalLaw) :
    P.coeffA law (P.yMax law) + P.coeffB law (P.yMax law) + P.coeffC law (P.yMax law) = 0 := by
  by_cases hle : P.lam3 ≤ P.s3
  · have hy1 : P.yMax law = 1 := by
      unfold yMax
      apply min_eq_left
      by_contra hlt; push_neg at hlt
      exact absurd ((yEq_lt_one_iff hB1 law).mp hlt) (not_lt.mpr hle)
    rw [hy1]
    cases law with
    | bernoulli => unfold coeffA coeffB coeffC arrivalPGFReal; norm_num; ring
    | geometric => unfold coeffA coeffB coeffC; norm_num; ring
  · push_neg at hle
    have hy_eq : P.yMax law = P.yEq law :=
      min_eq_right ((yEq_lt_one_iff hB1 law).mpr hle).le
    rw [hy_eq]
    cases law with
    | bernoulli =>
      unfold coeffA coeffB coeffC arrivalPGFReal yEq
      have h1ms3 : 1 - P.s3 ≠ 0 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
      have h1ml3 : 1 - P.lam3 ≠ 0 := by linarith [P.lam3_lt_one hB1]
      have hphi_ne : 1 - P.lam3 + P.lam3 * (P.s3 * (1 - P.lam3) / (P.lam3 * (1 - P.s3))) ≠ 0 := by
        have : 1 - P.lam3 + P.lam3 * (P.s3 * (1 - P.lam3) / (P.lam3 * (1 - P.s3))) =
            (1 - P.lam3) / (1 - P.s3) := by
          field_simp [P.hlam3_pos.ne', h1ms3]; ring
        rw [this]
        exact div_ne_zero h1ml3 h1ms3
      field_simp [P.s3_pos.ne', P.hlam3_pos.ne', h1ms3, h1ml3, hphi_ne]
      ring
    | geometric =>
      unfold coeffA coeffB coeffC yEq
      field_simp [P.s3_pos.ne', P.hlam3_pos.ne']
      ring

lemma coeff_sum_pos_of_lt_yMax (hB1 : P.Branch1) (law : ArrivalLaw) {y : ℝ}
    (hy0 : 0 < y) (hy_lt : y < P.yMax law) :
    0 < P.coeffA law y + P.coeffB law y + P.coeffC law y := by
  have hy_lt1 : y < 1 := lt_of_lt_of_le hy_lt (yMax_le_one law)
  have hy_lt_yeq : y < P.yEq law := lt_of_lt_of_le hy_lt (min_le_right _ _)
  cases law with
  | bernoulli =>
    unfold coeffA coeffB coeffC arrivalPGFReal
    have h1ml3 : 0 < 1 - P.lam3 := by linarith [P.lam3_lt_one hB1]
    have h1ms3 : 0 < 1 - P.s3 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
    have hphi : 0 < 1 - P.lam3 + P.lam3 * y := by nlinarith [P.hlam3_pos]
    have hfac : P.lam2 * (1 - P.s2 + P.s3 * (y⁻¹ - 1)) +
        ((1 - P.lam2) * (1 - P.s2 + P.s3 * (y⁻¹ - 1)) + P.lam2 * P.s2 -
          (1 - P.lam3 + P.lam3 * y)⁻¹) + (1 - P.lam2) * P.s2 =
        (1 - y) * (P.s3 * (1 - P.lam3) - P.lam3 * (1 - P.s3) * y) /
          (y * (1 - P.lam3 + P.lam3 * y)) := by
      have hyne : y ≠ 0 := hy0.ne'
      have hphine : 1 - P.lam3 + P.lam3 * y ≠ 0 := hphi.ne'
      rw [eq_div_iff (mul_ne_zero hyne hphine)]
      have h1 : y⁻¹ * y = 1 := inv_mul_cancel₀ hyne
      have h2 : (1 - P.lam3 + P.lam3 * y)⁻¹ * (1 - P.lam3 + P.lam3 * y) = 1 :=
        inv_mul_cancel₀ hphine
      linear_combination P.s3 * (1 - P.lam3 + P.lam3 * y) * h1 - y * h2
    rw [hfac]
    have hnum2 : 0 < P.s3 * (1 - P.lam3) - P.lam3 * (1 - P.s3) * y := by
      unfold yEq at hy_lt_yeq
      have hden : 0 < P.lam3 * (1 - P.s3) := mul_pos P.hlam3_pos h1ms3
      rw [lt_div_iff₀ hden] at hy_lt_yeq
      linarith
    exact div_pos (mul_pos (by linarith) hnum2) (mul_pos hy0 hphi)
  | geometric =>
    unfold coeffA coeffB coeffC
    have hfac : P.lam2 * (1 + P.lam3 * (1 - y)) +
        (1 - P.s2 + P.s3 * (y⁻¹ - 1) - (1 + P.lam2) * (1 + P.lam3 * (1 - y))) + P.s2 =
        (1 - y) * (P.s3 - P.lam3 * y) / y := by
      field_simp [hy0.ne']
      ring
    rw [hfac]
    have hnum2 : 0 < P.s3 - P.lam3 * y := by
      unfold yEq at hy_lt_yeq
      rw [lt_div_iff₀ P.hlam3_pos] at hy_lt_yeq
      linarith
    exact div_pos (mul_pos (by linarith) hnum2) hy0

/-! ### Step 1 & Step 2: Uniform `x₁ < 0 < 1 < x₂ < x_eq`, `φ₂(x₁) > 0`, and `|x_+(y)|²` monotonicity -/

/-- Whenever `0 < y₁ < y₂ < y_max` are the endpoints of the negative-discriminant interval
with `B(y₁) > 0`, `B(y₂) < 0`, `Δ_x(y₁) = Δ_x(y₂) = 0`, and `Δ_x(y) ≥ 0` on `[y₂, y_max]`,
we have `x₁ < 0 < 1 < x₂ < x_eq` uniformly across all three regimes `λ₃ < s₃`, `λ₃ = s₃`,
`λ₃ > s₃`, and in the Bernoulli case `φ₂(x₁) > 0`. -/
theorem lemma1_x1_x2_order (hB1 : P.Branch1) (law : ArrivalLaw)
    {y1 y2 : ℝ} (hy1_pos : 0 < y1) (hy1_lt_y2 : y1 < y2) (hy2_lt : y2 < P.yMax law)
    (hB_y1 : 0 < P.coeffB law y1) (hB_y2 : P.coeffB law y2 < 0)
    (hD_y1 : P.discX law y1 = 0) (hD_y2 : P.discX law y2 = 0)
    (hD_ge : ∀ y ∈ Set.Icc y2 (P.yMax law), 0 ≤ P.discX law y) :
    let x1 := -P.coeffB law y1 / (2 * P.coeffA law y1)
    let x2 := -P.coeffB law y2 / (2 * P.coeffA law y2)
    x1 < 0 ∧ (1 : ℝ) < x2 ∧ x2 < P.xEq law ∧
    (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 x1) := by
  have hy1_le1 : y1 ≤ 1 := le_trans hy1_lt_y2.le (le_trans hy2_lt.le (yMax_le_one law))
  have hy2_pos : 0 < y2 := lt_trans hy1_pos hy1_lt_y2
  have hy2_le1 : y2 ≤ 1 := le_trans hy2_lt.le (yMax_le_one law)
  have hA1 : 0 < P.coeffA law y1 := coeffA_pos_of_mem_Ioc law hy1_pos hy1_le1
  have hA2 : 0 < P.coeffA law y2 := coeffA_pos_of_mem_Ioc law hy2_pos hy2_le1
  have hC2 : 0 < P.coeffC law y2 := coeffC_pos hB1 law y2
  set x1 := -P.coeffB law y1 / (2 * P.coeffA law y1)
  set x2 := -P.coeffB law y2 / (2 * P.coeffA law y2)
  have hx1_neg : x1 < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  -- Uniform derivative-free proof of `x₂ > 1`:
  -- On `[y₂, y_max]`, `x_+(y) = (-B(y) + √Δ_x(y)) / (2 A(y))` and `x_-(y) = (-B(y) - √Δ_x(y)) / (2 A(y))`
  -- are continuous and satisfy `A(y)(1 - x_-(y))(1 - x_+(y)) = A(y) + B(y) + C(y) > 0` on `[y₂, y_max)`.
  -- At `y_max`, `x_+(y_max) = C(y_max)/A(y_max) > 1`, so by IVT `x_+(y) > 1` on `[y₂, y_max)`,
  -- hence `1 - x_-(y) < 0`, i.e., `x_-(y) > 1` on `[y₂, y_max)`, giving `x₂ = x_-(y₂) > 1`!
  have hx2_gt1 : 1 < x2 := by
    let xP : ℝ → ℝ := fun y => (-P.coeffB law y + Real.sqrt (P.discX law y)) / (2 * P.coeffA law y)
    let xM : ℝ → ℝ := fun y => (-P.coeffB law y - Real.sqrt (P.discX law y)) / (2 * P.coeffA law y)
    have hA_pos_Icc : ∀ y ∈ Set.Icc y2 (P.yMax law), 0 < P.coeffA law y := fun y hy =>
      coeffA_pos_of_mem_Ioc law (lt_of_lt_of_le hy2_pos hy.1) (le_trans hy.2 (yMax_le_one law))
    have hprod : ∀ y ∈ Set.Icc y2 (P.yMax law),
        P.coeffA law y * (1 - xM y) * (1 - xP y) =
          P.coeffA law y + P.coeffB law y + P.coeffC law y := by
      intro y hy
      have hAy := (hA_pos_Icc y hy).ne'
      have hsq : Real.sqrt (P.discX law y) ^ 2 =
          (P.coeffB law y) ^ 2 - 4 * P.coeffA law y * P.coeffC law y :=
        Real.sq_sqrt (hD_ge y hy)
      dsimp only [xM, xP]
      field_simp [hAy]
      linear_combination -hsq
    have hxP_ymax : 1 < xP (P.yMax law) := by
      have ⟨hCA, hAym⟩ := coeffC_gt_coeffA_yMax hB1 law
      have hsum0 := coeff_sum_yMax_eq_zero hB1 law
      have hBym : P.coeffB law (P.yMax law) = -(P.coeffA law (P.yMax law) + P.coeffC law (P.yMax law)) := by
        linarith
      have hDym : P.discX law (P.yMax law) =
          (P.coeffC law (P.yMax law) - P.coeffA law (P.yMax law)) ^ 2 := by
        unfold discX; rw [hBym]; ring
      dsimp only [xP]
      rw [hBym, hDym, Real.sqrt_sq (by linarith)]
      rw [one_lt_div (by linarith)]
      linarith
    have hxP_ne1 : ∀ y ∈ Set.Ico y2 (P.yMax law), xP y ≠ 1 := by
      intro y hy h1
      have hsum_pos := coeff_sum_pos_of_lt_yMax hB1 law (lt_of_lt_of_le hy2_pos hy.1) hy.2
      have hp := hprod y ⟨hy.1, hy.2.le⟩
      rw [h1] at hp
      linarith
    -- Continuity of `xP` on `[y₂, y_max]`
    have hxP_cont : ContinuousOn xP (Set.Icc y2 (P.yMax law)) := by
      have hA_cont : ContinuousOn (P.coeffA law) (Set.Icc y2 (P.yMax law)) := by
        cases law with
        | bernoulli =>
          unfold coeffA
          exact continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.mul ((continuousOn_inv₀.mono fun y (hy : y ∈ Set.Icc y2 (P.yMax .bernoulli)) =>
              (lt_of_lt_of_le hy2_pos hy.1).ne').sub continuousOn_const)))
        | geometric =>
          unfold coeffA
          exact continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
      have hB_cont : ContinuousOn (P.coeffB law) (Set.Icc y2 (P.yMax law)) := by
        cases law with
        | bernoulli =>
          unfold coeffB arrivalPGFReal
          have hphi_ne : ∀ y ∈ Set.Icc y2 (P.yMax .bernoulli), 1 - P.lam3 + P.lam3 * y ≠ 0 := by
            intro y hy
            have : 0 < 1 - P.lam3 + P.lam3 * y := by
              nlinarith [P.lam3_lt_one hB1, P.hlam3_pos, lt_of_lt_of_le hy2_pos hy.1]
            exact this.ne'
          exact ((continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.mul ((continuousOn_inv₀.mono fun y (hy : y ∈ Set.Icc y2 (P.yMax .bernoulli)) =>
              (lt_of_lt_of_le hy2_pos hy.1).ne').sub continuousOn_const)))).add
            continuousOn_const).sub
            (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hphi_ne)
        | geometric =>
          unfold coeffB
          exact (continuousOn_const.add
            (continuousOn_const.mul ((continuousOn_inv₀.mono fun y (hy : y ∈ Set.Icc y2 (P.yMax .geometric)) =>
              (lt_of_lt_of_le hy2_pos hy.1).ne').sub continuousOn_const))).sub
            (continuousOn_const.mul (continuousOn_const.add
              (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))))
      have hC_cont : ContinuousOn (P.coeffC law) (Set.Icc y2 (P.yMax law)) := by
        cases law <;> exact continuousOn_const
      have hD_cont : ContinuousOn (P.discX law) (Set.Icc y2 (P.yMax law)) :=
        (hB_cont.pow 2).sub ((continuousOn_const.mul hA_cont).mul hC_cont)
      exact (hB_cont.neg.add hD_cont.sqrt).div (continuousOn_const.mul hA_cont)
        (fun y hy => (mul_pos two_pos (hA_pos_Icc y hy)).ne')
    have hxP_gt1_y2 : 1 < xP y2 := by
      by_contra hle
      push_neg at hle
      have hne : xP y2 ≠ 1 := hxP_ne1 y2 ⟨le_rfl, hy2_lt⟩
      have hlt : xP y2 < 1 := lt_of_le_of_ne hle hne
      have h1mem : (1 : ℝ) ∈ Set.Icc (xP y2) (xP (P.yMax law)) := ⟨hlt.le, hxP_ymax.le⟩
      rcases intermediate_value_Icc hy2_lt.le hxP_cont h1mem with ⟨y, hy, hy1⟩
      by_cases heq : y = P.yMax law
      · rw [heq] at hy1; linarith
      · exact hxP_ne1 y ⟨hy.1, lt_of_le_of_ne hy.2 heq⟩ hy1
    have hxP_eq_x2 : xP y2 = x2 := by
      dsimp only [xP, x2]; rw [hD_y2, Real.sqrt_zero, add_zero]
    rwa [← hxP_eq_x2]
  -- Now `x₂² = C(y₂)/A(y₂) < C(1)/A(1) = x_eq`, so `1 < x₂ < x₂² < x_eq`.
  have hx2_sq : x2 ^ 2 = P.coeffC law y2 / P.coeffA law y2 := by
    dsimp only [x2]
    unfold discX at hD_y2
    have hA2ne := hA2.ne'
    field_simp [hA2ne]
    linarith
  have hx2_lt_xeq : x2 < P.xEq law := by
    have hx2_lt_sq : x2 < x2 ^ 2 := by nlinarith
    have hsq_lt : P.coeffC law y2 / P.coeffA law y2 < P.xEq law := by
      have hy2_lt1 : y2 < 1 := lt_of_lt_of_le hy2_lt (yMax_le_one law)
      cases law with
      | bernoulli =>
        unfold coeffC coeffA xEq
        have h1 : 1 - P.s2 < 1 - P.s2 + P.s3 * (y2⁻¹ - 1) := by
          have : 1 < y2⁻¹ := (one_lt_inv₀ hy2_pos).mpr hy2_lt1
          nlinarith [P.s3_pos]
        have hden1 : 0 < P.lam2 * (1 - P.s2) :=
          mul_pos P.hlam2_pos (by linarith [P.s2_add_s3_lt_one, P.s3_pos])
        have hden2 : 0 < P.lam2 * (1 - P.s2 + P.s3 * (y2⁻¹ - 1)) := by nlinarith [P.hlam2_pos]
        have hnum : 0 < (1 - P.lam2) * P.s2 := mul_pos (by linarith [P.lam2_lt_one hB1]) P.s2_pos
        rw [div_lt_div_iff₀ hden2 hden1]
        have hlt_den : P.lam2 * (1 - P.s2) < P.lam2 * (1 - P.s2 + P.s3 * (y2⁻¹ - 1)) :=
          mul_lt_mul_of_pos_left h1 P.hlam2_pos
        have : P.s2 * (1 - P.lam2) = (1 - P.lam2) * P.s2 := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left hlt_den hnum
      | geometric =>
        unfold coeffC coeffA xEq
        have h1 : 1 < 1 + P.lam3 * (1 - y2) := by nlinarith [P.hlam3_pos]
        have hden2 : 0 < P.lam2 * (1 + P.lam3 * (1 - y2)) := mul_pos P.hlam2_pos (by linarith)
        rw [div_lt_div_iff₀ hden2 P.hlam2_pos]
        have hlt_den : P.lam2 < P.lam2 * (1 + P.lam3 * (1 - y2)) := by nlinarith [P.hlam2_pos]
        exact mul_lt_mul_of_pos_left hlt_den P.s2_pos
    linarith
  -- Bernoulli `φ₂(x₁) > 0`
  refine ⟨hx1_neg, hx2_gt1, hx2_lt_xeq, ?_⟩
  intro hlaw
  subst hlaw
  unfold arrivalPGFReal
  -- `x₁ = -√(C(y₁)/A(y₁))` since `x₁ < 0` and `x₁² = C(y₁)/A(y₁)`
  have hx1_sq : x1 ^ 2 = P.coeffC .bernoulli y1 / P.coeffA .bernoulli y1 := by
    dsimp only [x1]; unfold discX at hD_y1; field_simp [hA1.ne']; linarith
  -- Double-root equation: `B(y₁) = 2 √(A(y₁) C(y₁)) = 2 √(U V)` where
  -- `U = (1 - λ₂)(1 - s₂ + s₃ v₁)` and `V = λ₂ s₂ ∈ (0, 1)`.
  set U := (1 - P.lam2) * (1 - P.s2 + P.s3 * (y1⁻¹ - 1))
  set V := P.lam2 * P.s2
  have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
  have hU_pos : 0 < U := by
    have : 0 < 1 - P.s2 + P.s3 * (y1⁻¹ - 1) := by
      have : 0 ≤ y1⁻¹ - 1 := by linarith [(one_le_inv₀ hy1_pos).mpr hy1_le1]
      have hs2_lt1 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
      nlinarith [P.s3_pos]
    exact mul_pos h1ml2 this
  have hV_pos : 0 < V := mul_pos P.hlam2_pos P.s2_pos
  have hV_lt1 : V < 1 := by
    have hs2_lt1 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
    nlinarith [P.lam2_lt_one hB1, P.hlam2_pos]
  have hUV : P.coeffA .bernoulli y1 * P.coeffC .bernoulli y1 = U * V := by
    unfold coeffA coeffC; dsimp only [U, V]; ring
  have hB1_eq : P.coeffB .bernoulli y1 = 2 * Real.sqrt (U * V) := by
    unfold discX at hD_y1
    have hD2 : P.coeffB .bernoulli y1 ^ 2 = 4 * (U * V) := by
      have : 4 * P.coeffA .bernoulli y1 * P.coeffC .bernoulli y1 = 4 * (U * V) := by
        rw [mul_assoc, hUV]
      linarith
    have hsq : P.coeffB .bernoulli y1 ^ 2 = (2 * Real.sqrt (U * V)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hU_pos hV_pos).le]; linarith
    nlinarith [Real.sqrt_nonneg (U * V)]
  have hphi3_lt1 : arrivalPGFReal .bernoulli P.lam3 y1 < 1 := by
    unfold arrivalPGFReal
    have hy1_lt1 : y1 < 1 := lt_of_lt_of_le (lt_trans hy1_lt_y2 hy2_lt) (yMax_le_one .bernoulli)
    nlinarith [P.hlam3_pos]
  have hphi3_pos : 0 < arrivalPGFReal .bernoulli P.lam3 y1 := by
    unfold arrivalPGFReal; nlinarith [P.lam3_lt_one hB1, P.hlam3_pos]
  have hinv_gt1 : 1 < (arrivalPGFReal .bernoulli P.lam3 y1)⁻¹ :=
    (one_lt_inv₀ hphi3_pos).mpr hphi3_lt1
  have hdiff_sq : (Real.sqrt U - Real.sqrt V) ^ 2 = (arrivalPGFReal .bernoulli P.lam3 y1)⁻¹ := by
    rw [sub_sq, Real.sq_sqrt hU_pos.le, Real.sq_sqrt hV_pos.le, mul_assoc, ← Real.sqrt_mul hU_pos.le]
    unfold coeffB at hB1_eq
    dsimp only [U, V] at hB1_eq ⊢
    linarith
  have hsqrtV_lt1 : Real.sqrt V < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hsqrtU_gt : Real.sqrt V < Real.sqrt U := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ Real.sqrt V - Real.sqrt U := by linarith
    have h2 : Real.sqrt V - Real.sqrt U < 1 := by linarith [Real.sqrt_nonneg U]
    have h3 : (Real.sqrt V - Real.sqrt U) ^ 2 < 1 := by
      have := mul_lt_mul'' h2 h2 h1 h1; linarith
    have h4 : (Real.sqrt U - Real.sqrt V) ^ 2 = (Real.sqrt V - Real.sqrt U) ^ 2 := by ring
    linarith
  have hU_gt_V : V < U := by
    rw [← Real.sq_sqrt hU_pos.le, ← Real.sq_sqrt hV_pos.le]
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg U, Real.sqrt_nonneg V]) hsqrtU_gt
  have hx1_sq_lt : x1 ^ 2 < ((1 - P.lam2) / P.lam2) ^ 2 := by
    rw [hx1_sq]
    unfold coeffC coeffA
    have hden : 1 - P.s2 + P.s3 * (y1⁻¹ - 1) ≠ 0 := by
      have : 0 < 1 - P.s2 + P.s3 * (y1⁻¹ - 1) := by
        have : 0 ≤ y1⁻¹ - 1 := by linarith [(one_le_inv₀ hy1_pos).mpr hy1_le1]
        have hs2_lt1 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
        have : 0 ≤ P.s3 * (y1⁻¹ - 1) := mul_nonneg P.s3_pos.le this
        linarith
      exact this.ne'
    have h1 : (1 - P.lam2) * P.s2 / (P.lam2 * (1 - P.s2 + P.s3 * (y1⁻¹ - 1))) =
        ((1 - P.lam2) / P.lam2) ^ 2 * (V / U) := by
      dsimp only [U, V]
      field_simp [P.hlam2_pos.ne', h1ml2.ne', hden]
    rw [h1]
    have hVU : V / U < 1 := (div_lt_one hU_pos).mpr hU_gt_V
    have hsq_pos : 0 < ((1 - P.lam2) / P.lam2) ^ 2 := sq_pos_of_pos (div_pos h1ml2 P.hlam2_pos)
    have := mul_lt_mul_of_pos_left hVU hsq_pos
    linarith
  have hx1_gt : -((1 - P.lam2) / P.lam2) < x1 := by
    have hpos : 0 < (1 - P.lam2) / P.lam2 := div_pos h1ml2 P.hlam2_pos
    have h1 : (-x1) ^ 2 < ((1 - P.lam2) / P.lam2) ^ 2 := by linarith
    have h2 : -x1 < (1 - P.lam2) / P.lam2 := by
      by_contra hge; push Not at hge
      have := mul_le_mul hge hge hpos.le (by linarith)
      linarith
    linarith
  have : 0 < (1 - P.lam2) + P.lam2 * x1 := by
    have h1 := mul_lt_mul_of_pos_left hx1_gt P.hlam2_pos
    have h2 : P.lam2 * -((1 - P.lam2) / P.lam2) = -(1 - P.lam2) := by
      field_simp [P.hlam2_pos.ne']
    linarith
  exact this

/-- Step 2 of Lemma 1: `|x_+(y)|² = C(y) / A(y)` is strictly increasing on `(0, 1]`. -/
theorem lemma1_normSq_strictMono (hB1 : P.Branch1) (law : ArrivalLaw) :
    StrictMonoOn (fun y => P.coeffC law y / P.coeffA law y) (Set.Ioc 0 1) := by
  intro y1 hy1 y2 hy2 hlt
  have hA1 := P.coeffA_pos_of_mem_Ioc law hy1.1 hy1.2
  have hA2 := P.coeffA_pos_of_mem_Ioc law hy2.1 hy2.2
  have hC1 := coeffC_pos hB1 law y1
  have hC_eq : P.coeffC law y1 = P.coeffC law y2 := by cases law <;> rfl
  dsimp only
  rw [hC_eq, div_lt_div_iff₀ hA1 hA2]
  have hA_lt : P.coeffA law y2 < P.coeffA law y1 := by
    cases law with
    | bernoulli =>
      unfold coeffA
      have hinv : y2⁻¹ < y1⁻¹ := inv_strictAnti₀ hy1.1 hlt
      have h1 : P.s3 * (y2⁻¹ - 1) < P.s3 * (y1⁻¹ - 1) := mul_lt_mul_of_pos_left (by linarith) P.s3_pos
      exact mul_lt_mul_of_pos_left (by linarith) P.hlam2_pos
    | geometric =>
      unfold coeffA
      have h1 : P.lam3 * (1 - y2) < P.lam3 * (1 - y1) := mul_lt_mul_of_pos_left (by linarith) P.hlam3_pos
      exact mul_lt_mul_of_pos_left (by linarith) P.hlam2_pos
  exact mul_lt_mul_of_pos_left hA_lt (coeffC_pos hB1 law y2)

/-- On `Δ_x(y) ≤ 0`, `‖x_+(y)‖² = C(y) / A(y)`. -/
lemma xPlusCurve_normSq (law : ArrivalLaw) {y : ℝ} (hA : 0 < P.coeffA law y)
    (hD : P.discX law y ≤ 0) :
    Complex.normSq (P.xPlusCurve law y) = P.coeffC law y / P.coeffA law y := by
  unfold xPlusCurve Complex.normSq
  simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  have hsq : Real.sqrt (-P.discX law y) ^ 2 =
      -((P.coeffB law y) ^ 2 - 4 * P.coeffA law y * P.coeffC law y) :=
    Real.sq_sqrt (by linarith)
  field_simp [hA.ne']
  linear_combination hsq

/-! ### Step 3: Dual quadratic roots on `(1, x_eq)` and Rouché strict inequality -/

/-- For every `x ∈ (1, x_eq)`, the dual quadratic `A_y(x) y² + B_y(x) y + C_y(x) = 0`
has `A_y(x) > 0`, `C_y(x) > 0`, and `A_y(x) + B_y(x) + C_y(x) < 0`.
Hence it has one root in `(0, 1)`, one root in `(1, ∞)`, and zero negative roots! -/
theorem lemma1_dual_roots_on_Ioo (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℝ} (hx1 : 1 < x) (hx_lt : x < P.xEq law) :
    0 < P.coeffAy law x ∧
    0 < P.coeffCy law x ∧
    P.coeffAy law x + P.coeffBy law x + P.coeffCy law x < 0 ∧
    (∀ y : ℝ, y ≤ 0 → P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x ≠ 0) ∧
    (∃ y ∈ Set.Ioo (0 : ℝ) 1,
      P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x = 0) ∧
    (∃ y : ℝ, 1 < y ∧
      P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x = 0) := by
  have hAy : 0 < P.coeffAy law x := by
    cases law with
    | bernoulli =>
      unfold coeffAy coeffA swap23 s2 s3
      have hx_pos : 0 < x := by linarith
      have hs : P.s2 + P.s3 < 1 := P.s2_add_s3_lt_one
      have h1 : 0 < 1 - P.s3 + P.s2 * (x⁻¹ - 1) := by
        have hxinv : 0 < x⁻¹ := inv_pos.mpr hx_pos
        nlinarith [P.s2_pos]
      exact mul_pos P.hlam3_pos h1
    | geometric =>
      unfold coeffAy coeffA swap23
      unfold xEq at hx_lt
      have hs2_lt1 : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
      have h1 : x * P.lam2 < P.s2 := (lt_div_iff₀ P.hlam2_pos).mp hx_lt
      exact mul_pos P.hlam3_pos (by linarith [P.hlam2_pos])
  have hCy : 0 < P.coeffCy law x := by
    cases law with
    | bernoulli =>
      unfold coeffCy coeffC swap23
      exact mul_pos (by linarith [P.lam3_lt_one hB1]) P.s3_pos
    | geometric =>
      unfold coeffCy coeffC swap23; exact P.s3_pos
  have hsum_neg : P.coeffAy law x + P.coeffBy law x + P.coeffCy law x < 0 := by
    have hx_pos : 0 < x := by linarith
    have hs2_sw : P.swap23.s2 = P.s3 := rfl
    have hs3_sw : P.swap23.s3 = P.s2 := rfl
    cases law with
    | bernoulli =>
      unfold coeffAy coeffBy coeffCy coeffA coeffB coeffC arrivalPGFReal
      rw [hs2_sw, hs3_sw]
      change P.lam3 * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) +
        ((1 - P.lam3) * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) + P.lam3 * P.s3 -
          (1 - P.lam2 + P.lam2 * x)⁻¹) + (1 - P.lam3) * P.s3 < 0
      have hphi2 : 0 < 1 - P.lam2 + P.lam2 * x := by
        nlinarith [P.lam2_lt_one hB1, P.hlam2_pos]
      have hfac : P.lam3 * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) +
          ((1 - P.lam3) * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) + P.lam3 * P.s3 -
            (1 - P.lam2 + P.lam2 * x)⁻¹) + (1 - P.lam3) * P.s3 =
          -((x - 1) * (P.s2 * (1 - P.lam2) - P.lam2 * (1 - P.s2) * x) /
            (x * (1 - P.lam2 + P.lam2 * x))) := by
        have hxne : x ≠ 0 := hx_pos.ne'
        have hphine : 1 - P.lam2 + P.lam2 * x ≠ 0 := hphi2.ne'
        rw [← neg_div, eq_div_iff (mul_ne_zero hxne hphine)]
        have h1 : x⁻¹ * x = 1 := inv_mul_cancel₀ hxne
        have h2 : (1 - P.lam2 + P.lam2 * x)⁻¹ * (1 - P.lam2 + P.lam2 * x) = 1 :=
          inv_mul_cancel₀ hphine
        linear_combination P.s2 * (1 - P.lam2 + P.lam2 * x) * h1 - x * h2
      rw [hfac]
      unfold xEq at hx_lt
      have hden : 0 < P.lam2 * (1 - P.s2) :=
        mul_pos P.hlam2_pos (by linarith [P.s2_add_s3_lt_one, P.s3_pos])
      rw [lt_div_iff₀ hden] at hx_lt
      have hnum : 0 < (x - 1) * (P.s2 * (1 - P.lam2) - P.lam2 * (1 - P.s2) * x) :=
        mul_pos (by linarith) (by linarith)
      have := div_pos hnum (mul_pos hx_pos hphi2)
      linarith
    | geometric =>
      unfold coeffAy coeffBy coeffCy coeffA coeffB coeffC
      rw [hs2_sw, hs3_sw]
      change P.lam3 * (1 + P.lam2 * (1 - x)) +
        (1 - P.s3 + P.s2 * (x⁻¹ - 1) - (1 + P.lam3) * (1 + P.lam2 * (1 - x))) + P.s3 < 0
      have hfac : P.lam3 * (1 + P.lam2 * (1 - x)) +
          (1 - P.s3 + P.s2 * (x⁻¹ - 1) - (1 + P.lam3) * (1 + P.lam2 * (1 - x))) + P.s3 =
          -((x - 1) * (P.s2 - P.lam2 * x) / x) := by
        have hxne : x ≠ 0 := hx_pos.ne'
        field_simp [hxne]; ring
      rw [hfac]
      unfold xEq at hx_lt
      have hlt : x * P.lam2 < P.s2 := (lt_div_iff₀ P.hlam2_pos).mp hx_lt
      have hpos1 : 0 < x - 1 := by linarith
      have hpos2 : 0 < P.s2 - P.lam2 * x := by linarith
      have := div_pos (mul_pos hpos1 hpos2) hx_pos
      linarith
  have hBy_neg : P.coeffBy law x < 0 := by linarith
  have hno_neg : ∀ y ≤ 0,
      P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x ≠ 0 := by
    intro y hy
    have : 0 < P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x := by
      nlinarith [sq_nonneg y]
    exact this.ne'
  -- IVT on `[0, 1]` gives a root in `(0, 1)`, and on `[1, M]` gives a root in `(1, ∞)`.
  let q : ℝ → ℝ := fun y => P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x
  have hq_cont : Continuous q := by fun_prop
  have hq0 : 0 < q 0 := by dsimp only [q]; linarith
  have hq1 : q 1 < 0 := by dsimp only [q]; linarith
  have hroot01 : ∃ y ∈ Set.Ioo (0 : ℝ) 1, q y = 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (q 1) (q 0) := ⟨hq1.le, hq0.le⟩
    rcases intermediate_value_Icc' (zero_le_one) hq_cont.continuousOn h0mem with ⟨y, hy, hqy⟩
    have hy0 : 0 < y := lt_of_le_of_ne hy.1 (fun h => by rw [← h] at hqy; linarith)
    have hy1 : y < 1 := lt_of_le_of_ne hy.2 (fun h => by rw [h] at hqy; linarith)
    exact ⟨y, ⟨hy0, hy1⟩, hqy⟩
  have hroot1inf : ∃ y : ℝ, 1 < y ∧ q y = 0 := by
    set M := max 2 (1 - P.coeffBy law x / P.coeffAy law x)
    have hM1 : 1 < M := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have hqM : 0 < q M := by
      dsimp only [q]
      have h1 : -P.coeffBy law x / P.coeffAy law x < M := by
        rw [neg_div]
        have := le_max_right 2 (1 - P.coeffBy law x / P.coeffAy law x); linarith
      have h2 : -P.coeffBy law x < P.coeffAy law x * M := by
        have := (div_lt_iff₀ hAy).mp h1
        linarith
      have hM_pos : 0 < M := by linarith
      have h1' : 0 < (P.coeffAy law x * M + P.coeffBy law x) * M := mul_pos (by linarith) hM_pos
      nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (q 1) (q M) := ⟨hq1.le, hqM.le⟩
    rcases intermediate_value_Icc hM1.le hq_cont.continuousOn h0mem with ⟨y, hy, hqy⟩
    have hy1 : 1 < y := lt_of_le_of_ne hy.1 (fun h => by rw [← h] at hqy; linarith)
    exact ⟨y, hy1, hqy⟩
  exact ⟨hAy, hCy, hsum_neg, hno_neg, hroot01, hroot1inf⟩

/-- Rouché strict inequality on `|x| = 1, x ≠ 1, |y| = 1` (Step 3 of Lemma 1):
`|φ₂(x) φ₃(y) ((1 - s₂ - s₃ + s₂/x) y + s₃)| < 1`. -/
theorem lemma1_rouche_ineq (hB1 : P.Branch1) (law : ArrivalLaw)
    {x y : ℂ} (hx : ‖x‖ = 1) (hxne : x ≠ 1) (hy : ‖y‖ = 1) :
    ‖arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y *
      (((1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y + (P.s3 : ℂ)))‖ < 1 := by
  have hphi2_lt : ‖arrivalPGF law P.lam2 x‖ < 1 := by
    have hlam2_pos := P.hlam2_pos
    have hlam2_lt1 := P.lam2_lt_one hB1
    have hx_re_lt1 : x.re < 1 := by
      have hsq : x.re ^ 2 + x.im ^ 2 = 1 := by
        have := congr_arg (· ^ 2) hx
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), one_pow] at this
        exact this
      have hle : x.re ≤ 1 := by nlinarith [sq_nonneg x.im]
      refine lt_of_le_of_ne hle fun h => hxne ?_
      have him : x.im = 0 := by nlinarith
      exact Complex.ext h him
    cases law with
    | bernoulli =>
      unfold arrivalPGF
      have hsq : ‖(1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero]
        have hxsq : x.re ^ 2 + x.im ^ 2 = 1 := by
          have := congr_arg (· ^ 2) hx
          rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), one_pow] at this
          exact this
        have h1 : ((1 - P.lam2) + P.lam2 * x.re) * ((1 - P.lam2) + P.lam2 * x.re) +
            (P.lam2 * x.im) * (P.lam2 * x.im) =
            1 - 2 * P.lam2 * (1 - P.lam2) * (1 - x.re) := by
          linear_combination P.lam2 ^ 2 * hxsq
        have h2 : 0 < 2 * P.lam2 * (1 - P.lam2) * (1 - x.re) :=
          mul_pos (mul_pos (mul_pos two_pos hlam2_pos) (by linarith)) (by linarith)
        linarith
      nlinarith [norm_nonneg ((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x)]
    | geometric =>
      unfold arrivalPGF
      rw [norm_inv]
      have hgt1 : 1 < ‖(1 : ℂ) + (P.lam2 : ℂ) * (1 - x)‖ := by
        have hre : 1 < ((1 : ℂ) + (P.lam2 : ℂ) * (1 - x)).re := by
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
          have : 0 < P.lam2 * (1 - x.re) := mul_pos hlam2_pos (by linarith)
          linarith
        exact lt_of_lt_of_le hre (Complex.re_le_norm _)
      exact inv_lt_one_of_one_lt₀ hgt1
  have hphi3_le : ‖arrivalPGF law P.lam3 y‖ ≤ 1 := by
    have hlam3_pos := P.hlam3_pos
    have hlam3_lt1 := P.lam3_lt_one hB1
    have hy_re_le1 : y.re ≤ 1 := by
      calc y.re ≤ ‖y‖ := Complex.re_le_norm y
        _ = 1 := hy
    cases law with
    | bernoulli =>
      unfold arrivalPGF
      calc ‖(1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * y‖
          ≤ ‖(1 - (P.lam3 : ℂ))‖ + ‖(P.lam3 : ℂ) * y‖ := norm_add_le _ _
        _ = (1 - P.lam3) + P.lam3 * 1 := by
            rw [show (1 - (P.lam3 : ℂ)) = ((1 - P.lam3 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam3_pos, hy]
        _ = 1 := by ring
    | geometric =>
      unfold arrivalPGF
      rw [norm_inv]
      have hge1 : 1 ≤ ‖(1 : ℂ) + (P.lam3 : ℂ) * (1 - y)‖ := by
        have hre : 1 ≤ ((1 : ℂ) + (P.lam3 : ℂ) * (1 - y)).re := by
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
          nlinarith
        exact le_trans hre (Complex.re_le_norm _)
      exact inv_le_one_of_one_le₀ hge1
  have hmid_le : ‖((1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y + (P.s3 : ℂ))‖ ≤ 1 := by
    have hs1 : 0 < 1 - P.s2 - P.s3 := by linarith [P.s2_add_s3_lt_one]
    calc ‖(1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y + (P.s3 : ℂ)‖
        ≤ ‖(1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y‖ + ‖(P.s3 : ℂ)‖ := norm_add_le _ _
      _ = ‖(1 - (P.s2 : ℂ) - (P.s3 : ℂ)) + (P.s2 : ℂ) / x‖ * 1 + P.s3 := by
          rw [norm_mul, hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.s3_pos]
      _ ≤ (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ)‖ + ‖(P.s2 : ℂ) / x‖) + P.s3 := by
          rw [mul_one]; gcongr; exact norm_add_le _ _
      _ = (1 - P.s2 - P.s3) + P.s2 + P.s3 := by
          rw [show (1 - (P.s2 : ℂ) - (P.s3 : ℂ)) = ((1 - P.s2 - P.s3 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1,
            norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.s2_pos, hx, div_one]
      _ = 1 := by ring
  rw [norm_mul, norm_mul]
  have h1 : ‖arrivalPGF law P.lam2 x‖ * ‖arrivalPGF law P.lam3 y‖ < 1 := by
    nlinarith [norm_nonneg (arrivalPGF law P.lam2 x), norm_nonneg (arrivalPGF law P.lam3 y)]
  nlinarith [norm_nonneg ((1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y + (P.s3 : ℂ)),
    mul_nonneg (norm_nonneg (arrivalPGF law P.lam2 x)) (norm_nonneg (arrivalPGF law P.lam3 y))]

end Params3

open Lean Elab Command in
run_cmd do
  for n in [``Params3.lemma1_x1_x2_order, ``Params3.lemma1_normSq_strictMono,
      ``Params3.xPlusCurve_normSq, ``Params3.lemma1_dual_roots_on_Ioo,
      ``Params3.lemma1_rouche_ineq] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
