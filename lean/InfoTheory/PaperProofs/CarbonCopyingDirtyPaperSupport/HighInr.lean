import Mathlib

/-!
# The broadcast-DPC rate and the high-INR reduction (Lemma `lem:high-inr`)

`a = σ₁²`, `b = σ₂²`.  `uStar P a b` is the positive root of `(u + a)(u + b) = a(P + b)`
(equation (ustar)) and `Rbcdpc P a b = ½ log₂(1 + u*/a)` (equation (Rbcdpc)).
-/

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- Positive root `u*` of `(u + a)(u + b) = a(P + b)`. -/
noncomputable def uStar (P a b : ℝ) : ℝ := (-(a + b) + Real.sqrt ((a + b) ^ 2 + 4 * a * P)) / 2

/-- Broadcast dirty-paper coding rate `R_BC-DPC = ½ log₂(1 + u*/σ₁²)` (bits). -/
noncomputable def Rbcdpc (P a b : ℝ) : ℝ := 1 / 2 * logb 2 (1 + uStar P a b / a)

section
variable {P a b : ℝ}

lemma uStar_sqrt_gt (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    a + b < Real.sqrt ((a + b) ^ 2 + 4 * a * P) := by
  rw [Real.lt_sqrt (by positivity)]
  nlinarith [mul_pos ha hP]

/-- `u*` solves `(u* + a)(u* + b) = a(P + b)`. -/
theorem uStar_eq (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    (uStar P a b + a) * (uStar P a b + b) = a * (P + b) := by
  unfold uStar
  have hr := Real.sq_sqrt (show 0 ≤ (a + b) ^ 2 + 4 * a * P by positivity)
  nlinarith [hr]

/-- `0 < u* < P`. -/
theorem uStar_mem (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    0 < uStar P a b ∧ uStar P a b < P := by
  have h1 := uStar_sqrt_gt hP ha hb
  refine ⟨by unfold uStar; linarith, ?_⟩
  unfold uStar
  have : Real.sqrt ((a + b) ^ 2 + 4 * a * P) < 2 * P + a + b := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [mul_pos hb hP, mul_pos hP hP]
  linarith

/-- The closed form of equation (Rbcdpc). -/
theorem one_add_uStar_div (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    1 + uStar P a b / a = (a - b + Real.sqrt ((a + b) ^ 2 + 4 * a * P)) / (2 * a) := by
  unfold uStar
  field_simp
  ring

/-- Equation after (Rbcdpc): `(P + b)/(u* + b) = 1 + u*/a`. -/
theorem ratio_eq (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    (P + b) / (uStar P a b + b) = 1 + uStar P a b / a := by
  have hu := (uStar_mem hP ha hb).1
  have he := uStar_eq hP ha hb
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith [he]

/-- Lemma (high-INR reduction), part 1: `R_BC-DPC` is the max-min value, attained at `u*`. -/
theorem maxmin_le (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu0 : 0 ≤ u) :
    min (1 / 2 * logb 2 ((P + b) / (u + b))) (1 / 2 * logb 2 (1 + u / a)) ≤ Rbcdpc P a b := by
  have hus := (uStar_mem hP ha hb).1
  unfold Rbcdpc
  rcases le_total u (uStar P a b) with h | h
  · apply (min_le_right _ _).trans
    have : 1 + u / a ≤ 1 + uStar P a b / a := by
      have := div_le_div_of_nonneg_right h ha.le; linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
    linarith
  · apply (min_le_left _ _).trans
    rw [← ratio_eq hP ha hb]
    have : (P + b) / (u + b) ≤ (P + b) / (uStar P a b + b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
    linarith

theorem maxmin_at_uStar (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    1 / 2 * logb 2 ((P + b) / (uStar P a b + b)) = Rbcdpc P a b ∧
    1 / 2 * logb 2 (1 + uStar P a b / a) = Rbcdpc P a b := by
  unfold Rbcdpc
  rw [ratio_eq hP ha hb]
  exact ⟨rfl, rfl⟩

/-- `δ(Q₁) = (P + σ₁² + 2√(PQ₁))/Q₁`. -/
noncomputable def deltaQ (P a Q1 : ℝ) : ℝ := (P + a + 2 * Real.sqrt (P * Q1)) / Q1

/-- Lemma (high-INR reduction), part 2: the finite-`Q₁` objective is at most
`R_BC-DPC + ½ log₂(1 + δ(Q₁))` on the whole optimization domain. -/
theorem finiteQ1_objective_le (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) {Q1 P' r1 r2 u : ℝ}
    (hQ : 0 < Q1) (hP'0 : 0 ≤ P') (hP'1 : P' ≤ P) (hr : r1 ^ 2 + r2 ^ 2 ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ P' * (1 - r2 ^ 2)) :
    min (1 / 2 * logb 2 ((P' * (1 - r2 ^ 2) + b) / (u + b)))
      (1 / 2 * logb 2 ((P' + Q1 + a + 2 * r1 * Real.sqrt (P' * Q1)) / Q1)
        + 1 / 2 * logb 2 (1 + u / a))
      ≤ Rbcdpc P a b + 1 / 2 * logb 2 (1 + deltaQ P a Q1) := by
  have hr2 : 0 ≤ 1 - r2 ^ 2 := by nlinarith [sq_nonneg r1]
  have hr2' : 1 - r2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg r2]
  have hr1 : r1 ≤ 1 := by nlinarith [sq_nonneg r2, sq_nonneg (r1 - 1)]
  have hr1' : -1 ≤ r1 := by nlinarith [sq_nonneg r2, sq_nonneg (r1 + 1)]
  have hPr : P' * (1 - r2 ^ 2) ≤ P := by nlinarith
  have hs : Real.sqrt (P' * Q1) ≤ Real.sqrt (P * Q1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hs0 := Real.sqrt_nonneg (P' * Q1)
  have hsP : Real.sqrt (P' * Q1) = Real.sqrt P' * Real.sqrt Q1 := Real.sqrt_mul hP'0 Q1
  have hP'2 := Real.sq_sqrt hP'0
  have hQ2 := Real.sq_sqrt hQ.le
  -- the argument of the second logarithm is positive and at most `1 + δ`
  have hXpos : 0 < P' + Q1 + a + 2 * r1 * Real.sqrt (P' * Q1) := by
    have : -Real.sqrt (P' * Q1) ≤ r1 * Real.sqrt (P' * Q1) := by nlinarith
    rw [hsP] at this ⊢
    nlinarith [sq_nonneg (Real.sqrt P' - Real.sqrt Q1)]
  have hXle : (P' + Q1 + a + 2 * r1 * Real.sqrt (P' * Q1)) / Q1 ≤ 1 + deltaQ P a Q1 := by
    have e : 1 + deltaQ P a Q1 = (Q1 + (P + a + 2 * Real.sqrt (P * Q1))) / Q1 := by
      unfold deltaQ; rw [eq_div_iff hQ.ne', add_mul, one_mul, div_mul_cancel₀ _ hQ.ne']
    rw [e]
    apply div_le_div_of_nonneg_right _ hQ.le
    have := mul_le_mul_of_nonneg_right hr1 hs0
    nlinarith
  have hdelta0 : 0 ≤ deltaQ P a Q1 := by unfold deltaQ; positivity
  have hc0 : 0 ≤ 1 / 2 * logb 2 (1 + deltaQ P a Q1) := by
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ 1 + deltaQ P a Q1 by linarith)
    linarith
  have h2 : 1 / 2 * logb 2 ((P' + Q1 + a + 2 * r1 * Real.sqrt (P' * Q1)) / Q1)
      ≤ 1 / 2 * logb 2 (1 + deltaQ P a Q1) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hXle
    linarith
  have h1 : 1 / 2 * logb 2 ((P' * (1 - r2 ^ 2) + b) / (u + b))
      ≤ 1 / 2 * logb 2 ((P + b) / (u + b)) := by
    have : (P' * (1 - r2 ^ 2) + b) / (u + b) ≤ (P + b) / (u + b) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
    linarith
  have hmm := maxmin_le hP ha hb hu0 (u := u)
  -- `min(x', y'+c') ≤ min(x, y) + c`
  have : min (1 / 2 * logb 2 ((P' * (1 - r2 ^ 2) + b) / (u + b)))
      (1 / 2 * logb 2 ((P' + Q1 + a + 2 * r1 * Real.sqrt (P' * Q1)) / Q1)
        + 1 / 2 * logb 2 (1 + u / a))
      ≤ min (1 / 2 * logb 2 ((P + b) / (u + b))) (1 / 2 * logb 2 (1 + u / a))
        + 1 / 2 * logb 2 (1 + deltaQ P a Q1) := by
    rw [← min_add_add_right]
    apply min_le_min <;> linarith
  linarith

/-- `δ(Q₁) → 0` as `Q₁ → ∞`. -/
theorem deltaQ_tendsto (hP : 0 < P) (ha : 0 < a) :
    Tendsto (fun Q1 => deltaQ P a Q1) atTop (𝓝 0) := by
  have e : ∀ᶠ Q1 in atTop, (P + a) / Q1 + 2 * (Real.sqrt P / Real.sqrt Q1) = deltaQ P a Q1 := by
    filter_upwards [eventually_gt_atTop 0] with Q1 hQ
    have hsQ := Real.sqrt_pos.2 hQ
    have h1 : Real.sqrt P / Real.sqrt Q1 = Real.sqrt P * Real.sqrt Q1 / Q1 := by
      rw [div_eq_div_iff hsQ.ne' hQ.ne', mul_assoc, Real.mul_self_sqrt hQ.le]
    unfold deltaQ
    rw [Real.sqrt_mul hP.le, h1]
    ring
  refine Tendsto.congr' e ?_
  have t1 : Tendsto (fun Q1 : ℝ => (P + a) / Q1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have t2 : Tendsto (fun Q1 : ℝ => Real.sqrt P / Real.sqrt Q1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  simpa using t1.add (t2.const_mul 2)

end

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
