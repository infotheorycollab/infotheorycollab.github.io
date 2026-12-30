import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Moments and square-root error of a Poisson count. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

/-- The Poisson law with a real mean parameter. -/
abbrev Po (m : ℝ) : Measure ℕ := poissonMeasure m.toNNReal

lemma po_real_singleton {m : ℝ} (hm : 0 ≤ m) (y : ℕ) :
    (Po m).real {y} = Real.exp (-m) * m ^ y / (y ! : ℝ) := by
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal m hm]

/-- The size-bias identity `E[Y g(Y)] = m E[g(Y + 1)]`. -/
lemma po_shift {m : ℝ} (hm : 0 ≤ m) {g : ℕ → ℝ} (h : Integrable (fun y => g (y + 1)) (Po m)) :
    Integrable (fun y : ℕ => (y : ℝ) * g y) (Po m) ∧
      ∫ y : ℕ, (y : ℝ) * g y ∂Po m = m * ∫ y, g (y + 1) ∂Po m := by
  have key : ∀ (c : ℝ) (y : ℕ), Real.exp (-m) * m ^ (y + 1) / ((y + 1)! : ℝ) *
      (((y + 1 : ℕ) : ℝ) * c) = m * (Real.exp (-m) * m ^ y / (y ! : ℝ) * c) := by
    intro c y
    rw [Nat.factorial_succ]; push_cast
    have : ((y : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [integrable_poissonMeasure_iff, Real.coe_toNNReal m hm] at h
  have hs : Summable fun y : ℕ => Real.exp (-m) * m ^ y / (y ! : ℝ) * ‖(y : ℝ) * g y‖ := by
    rw [← summable_nat_add_iff 1]
    refine (h.mul_left m).congr fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), key]
  have hi : Integrable (fun y : ℕ => (y : ℝ) * g y) (Po m) := by
    rw [integrable_poissonMeasure_iff, Real.coe_toNNReal m hm]; exact hs
  refine ⟨hi, ?_⟩
  have hs' : Summable fun y : ℕ => Real.exp (-m) * m ^ y / (y ! : ℝ) * ((y : ℝ) * g y) := by
    refine Summable.of_norm (hs.congr fun y => ?_)
    have h0 : 0 ≤ Real.exp (-m) * m ^ y / (y ! : ℝ) := by positivity
    rw [norm_mul (Real.exp (-m) * m ^ y / (y ! : ℝ)) ((y : ℝ) * g y), Real.norm_of_nonneg h0]
  rw [integral_poissonMeasure, integral_poissonMeasure, Real.coe_toNNReal m hm]
  simp only [smul_eq_mul]
  rw [hs'.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [key]; simp

lemma po_mean {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => (y : ℝ)) (Po m) ∧ ∫ y : ℕ, (y : ℝ) ∂Po m = m := by
  have h := po_shift hm (g := fun _ => 1) (integrable_const _)
  simpa using h

lemma po_second {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => (y : ℝ) ^ 2) (Po m) ∧ ∫ y : ℕ, (y : ℝ) ^ 2 ∂Po m = m ^ 2 + m := by
  obtain ⟨h1, h1'⟩ := po_mean hm
  have e : (fun y : ℕ => (((y + 1 : ℕ) : ℝ))) = fun y : ℕ => (y : ℝ) + 1 := by ext y; push_cast; ring
  have h := po_shift hm (g := fun y => (y : ℝ)) (by rw [e]; exact h1.add (integrable_const _))
  have e2 : (fun y : ℕ => (y : ℝ) ^ 2) = fun y : ℕ => (y : ℝ) * (y : ℝ) := by ext y; ring
  rw [e2]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [e, integral_add h1 (integrable_const _), h1']
  simp only [integral_const, probReal_univ, one_smul]; ring

lemma po_third {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => (y : ℝ) ^ 3) (Po m) ∧
      ∫ y : ℕ, (y : ℝ) ^ 3 ∂Po m = m ^ 3 + 3 * m ^ 2 + m := by
  obtain ⟨h1, h1'⟩ := po_mean hm
  obtain ⟨h2, h2'⟩ := po_second hm
  have e : (fun y : ℕ => (((y + 1 : ℕ) : ℝ)) ^ 2) =
      fun y : ℕ => ((y : ℝ) ^ 2 + 2 * (y : ℝ)) + 1 := by ext y; push_cast; ring
  have i1 : Integrable (fun y : ℕ => (y : ℝ) ^ 2 + 2 * (y : ℝ)) (Po m) := h2.add (h1.const_mul _)
  have h := po_shift hm (g := fun y => (y : ℝ) ^ 2) (by rw [e]; exact i1.add (integrable_const _))
  have e2 : (fun y : ℕ => (y : ℝ) ^ 3) = fun y : ℕ => (y : ℝ) * (y : ℝ) ^ 2 := by ext y; ring
  rw [e2]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [e, integral_add i1 (integrable_const _), integral_add h2 (h1.const_mul _),
    integral_const_mul, h1', h2']
  simp only [integral_const, probReal_univ, one_smul]; ring

lemma po_fourth {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => (y : ℝ) ^ 4) (Po m) ∧
      ∫ y : ℕ, (y : ℝ) ^ 4 ∂Po m = m ^ 4 + 6 * m ^ 3 + 7 * m ^ 2 + m := by
  obtain ⟨h1, h1'⟩ := po_mean hm
  obtain ⟨h2, h2'⟩ := po_second hm
  obtain ⟨h3, h3'⟩ := po_third hm
  have e : (fun y : ℕ => (((y + 1 : ℕ) : ℝ)) ^ 3) =
      fun y : ℕ => (((y : ℝ) ^ 3 + 3 * (y : ℝ) ^ 2) + 3 * (y : ℝ)) + 1 := by
    ext y; push_cast; ring
  have i1 : Integrable (fun y : ℕ => (y : ℝ) ^ 3 + 3 * (y : ℝ) ^ 2) (Po m) :=
    h3.add (h2.const_mul _)
  have i2 : Integrable (fun y : ℕ => (y : ℝ) ^ 3 + 3 * (y : ℝ) ^ 2 + 3 * (y : ℝ)) (Po m) :=
    i1.add (h1.const_mul _)
  have h := po_shift hm (g := fun y => (y : ℝ) ^ 3) (by rw [e]; exact i2.add (integrable_const _))
  have e2 : (fun y : ℕ => (y : ℝ) ^ 4) = fun y : ℕ => (y : ℝ) * (y : ℝ) ^ 3 := by ext y; ring
  rw [e2]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [e, integral_add i2 (integrable_const _), integral_add i1 (h1.const_mul _),
    integral_add h3 (h2.const_mul _), integral_const_mul, integral_const_mul, h1', h2', h3']
  simp only [integral_const, probReal_univ, one_smul]; ring

lemma po_central_two {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => ((y : ℝ) - m) ^ 2) (Po m) ∧
      ∫ y : ℕ, ((y : ℝ) - m) ^ 2 ∂Po m = m := by
  obtain ⟨h1, h1'⟩ := po_mean hm
  obtain ⟨h2, h2'⟩ := po_second hm
  have e : (fun y : ℕ => ((y : ℝ) - m) ^ 2) = fun y : ℕ =>
      ((y : ℝ) ^ 2 - 2 * m * (y : ℝ)) + m ^ 2 := by ext y; ring
  have i1 : Integrable (fun y : ℕ => (y : ℝ) ^ 2 - 2 * m * (y : ℝ)) (Po m) :=
    h2.sub (h1.const_mul _)
  rw [e]
  refine ⟨i1.add (integrable_const _), ?_⟩
  rw [integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, h1', h2']
  simp only [integral_const, probReal_univ, one_smul]; ring

lemma po_central_four {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => ((y : ℝ) - m) ^ 4) (Po m) ∧
      ∫ y : ℕ, ((y : ℝ) - m) ^ 4 ∂Po m = m + 3 * m ^ 2 := by
  obtain ⟨h1, h1'⟩ := po_mean hm
  obtain ⟨h2, h2'⟩ := po_second hm
  obtain ⟨h3, h3'⟩ := po_third hm
  obtain ⟨h4, h4'⟩ := po_fourth hm
  have e : (fun y : ℕ => ((y : ℝ) - m) ^ 4) = fun y : ℕ =>
      (((y : ℝ) ^ 4 - 4 * m * (y : ℝ) ^ 3) + 6 * m ^ 2 * (y : ℝ) ^ 2 - 4 * m ^ 3 * (y : ℝ))
        + m ^ 4 := by ext y; ring
  have i1 : Integrable (fun y : ℕ => (y : ℝ) ^ 4 - 4 * m * (y : ℝ) ^ 3) (Po m) :=
    h4.sub (h3.const_mul _)
  have i2 : Integrable (fun y : ℕ => (y : ℝ) ^ 4 - 4 * m * (y : ℝ) ^ 3 + 6 * m ^ 2 * (y : ℝ) ^ 2)
      (Po m) := i1.add (h2.const_mul _)
  have i3 : Integrable (fun y : ℕ => (y : ℝ) ^ 4 - 4 * m * (y : ℝ) ^ 3 + 6 * m ^ 2 * (y : ℝ) ^ 2
      - 4 * m ^ 3 * (y : ℝ)) (Po m) := i2.sub (h1.const_mul _)
  rw [e]
  refine ⟨i3.add (integrable_const _), ?_⟩
  rw [integral_add i3 (integrable_const _), integral_sub i2 (h1.const_mul _),
    integral_add i1 (h2.const_mul _), integral_sub h4 (h3.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, h1', h2', h3', h4']
  simp only [integral_const, probReal_univ, one_smul]; ring

lemma po_central_one {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => (y : ℝ) - m) (Po m) ∧ ∫ y : ℕ, ((y : ℝ) - m) ∂Po m = 0 := by
  obtain ⟨h1, h2⟩ := po_mean hm
  refine ⟨h1.sub (integrable_const _), ?_⟩
  rw [integral_sub h1 (integrable_const _), h2]; simp

lemma po_central_three {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => ((y : ℝ) - m) ^ 3) (Po m) ∧
      ∫ y : ℕ, ((y : ℝ) - m) ^ 3 ∂Po m = m := by
  obtain ⟨h1, h1'⟩ := po_mean hm
  obtain ⟨h2, h2'⟩ := po_second hm
  obtain ⟨h3, h3'⟩ := po_third hm
  have e : (fun y : ℕ => ((y : ℝ) - m) ^ 3) = fun y : ℕ =>
      ((y : ℝ) ^ 3 - 3 * m * (y : ℝ) ^ 2 + 3 * m ^ 2 * (y : ℝ)) - m ^ 3 := by
    ext y; ring
  have i1 : Integrable (fun y : ℕ => (y : ℝ) ^ 3 - 3 * m * (y : ℝ) ^ 2) (Po m) :=
    h3.sub (h2.const_mul _)
  have i2 : Integrable (fun y : ℕ => 3 * m ^ 2 * (y : ℝ)) (Po m) := h1.const_mul _
  have i3 : Integrable (fun y : ℕ => (y : ℝ) ^ 3 - 3 * m * (y : ℝ) ^ 2 + 3 * m ^ 2 * (y : ℝ))
      (Po m) := i1.add i2
  rw [e]
  refine ⟨i3.sub (integrable_const _), ?_⟩
  rw [integral_sub i3 (integrable_const _), integral_add i1 i2,
    integral_sub h3 (h2.const_mul _), integral_const_mul, integral_const_mul, h1', h2', h3']
  simp only [integral_const, probReal_univ, one_smul]; ring

lemma po_abs {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => |(y : ℝ) - m|) (Po m) ∧
      ∫ y : ℕ, |(y : ℝ) - m| ∂Po m ≤ Real.sqrt m := by
  have hi := (po_central_one hm).1.abs
  refine ⟨hi, ?_⟩
  obtain ⟨h2, h2'⟩ := po_central_two hm
  set I := ∫ y : ℕ, |(y : ℝ) - m| ∂Po m with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  -- variance of the absolute deviation is nonnegative
  have h : 0 ≤ ∫ y : ℕ, (|(y : ℝ) - m| - I) ^ 2 ∂Po m := integral_nonneg fun _ => sq_nonneg _
  have e : (fun y : ℕ => (|(y : ℝ) - m| - I) ^ 2) = fun y : ℕ =>
      (((y : ℝ) - m) ^ 2 - 2 * I * |(y : ℝ) - m|) + I ^ 2 := by
    ext y; rw [← sq_abs ((y : ℝ) - m)]; ring
  have i1 : Integrable (fun y : ℕ => ((y : ℝ) - m) ^ 2 - 2 * I * |(y : ℝ) - m|) (Po m) :=
    h2.sub (hi.const_mul _)
  rw [e, integral_add i1 (integrable_const _), integral_sub h2 (hi.const_mul _),
    integral_const_mul, h2', ← hI] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Jensen's inequality for the logarithm of a shifted Poisson count. -/
lemma po_log {m c : ℝ} (hm : 0 ≤ m) (hc : 1 ≤ c) :
    Integrable (fun y : ℕ => Real.log ((y : ℝ) + c)) (Po m) ∧
      ∫ y : ℕ, Real.log ((y : ℝ) + c) ∂Po m ≤ Real.log (m + c) := by
  have hmc : 0 < m + c := by linarith
  have hpt : ∀ y : ℕ, Real.log ((y : ℝ) + c) ≤ Real.log (m + c) + (m + c)⁻¹ * ((y : ℝ) - m) := by
    intro y
    have hy : 0 < (y : ℝ) + c := by positivity
    have := Real.log_le_sub_one_of_pos (div_pos hy hmc)
    rw [Real.log_div hy.ne' hmc.ne'] at this
    have e : ((y : ℝ) + c) / (m + c) - 1 = (m + c)⁻¹ * ((y : ℝ) - m) := by field_simp; ring
    linarith
  have hnn : ∀ y : ℕ, 0 ≤ Real.log ((y : ℝ) + c) := fun y =>
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])
  have i1 : Integrable (fun y : ℕ => Real.log (m + c) + (m + c)⁻¹ * ((y : ℝ) - m)) (Po m) :=
    (integrable_const _).add ((po_central_one hm).1.const_mul _)
  have hi : Integrable (fun y : ℕ => Real.log ((y : ℝ) + c)) (Po m) :=
    i1.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hnn y)]; exact hpt y)
  refine ⟨hi, (integral_mono hi i1 hpt).trans ?_⟩
  rw [integral_add (integrable_const _) ((po_central_one hm).1.const_mul _), integral_const_mul,
    (po_central_one hm).2]
  simp

/-! ### The square-root error -/

private lemma sqrt_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (2 * a - 2 * b) ^ 2 ≤ (b ^ 2)⁻¹ * (a ^ 2 - b ^ 2) ^ 2 - (2 * b ^ 4)⁻¹ * (a ^ 2 - b ^ 2) ^ 3
      + 5 * (2 * b ^ 6)⁻¹ * (a ^ 2 - b ^ 2) ^ 4 := by
  have key : 0 ≤ (a - b) ^ 4 * (5 * (a + b) ^ 4 - (a ^ 2 + 4 * a * b + 5 * b ^ 2) * b ^ 2) := by
    refine mul_nonneg (by positivity) ?_
    have hab := mul_nonneg ha hb.le
    have e : 5 * (a + b) ^ 4 - (a ^ 2 + 4 * a * b + 5 * b ^ 2) * b ^ 2 =
        5 * a ^ 4 + 20 * a ^ 2 * (a * b) + 29 * (a * b) ^ 2 + 16 * (a * b) * b ^ 2 := by ring
    rw [e]; positivity
  have e : (b ^ 2)⁻¹ * (a ^ 2 - b ^ 2) ^ 2 - (2 * b ^ 4)⁻¹ * (a ^ 2 - b ^ 2) ^ 3
      + 5 * (2 * b ^ 6)⁻¹ * (a ^ 2 - b ^ 2) ^ 4 - (2 * a - 2 * b) ^ 2 =
      (2 * b ^ 6)⁻¹ *
        ((a - b) ^ 4 * (5 * (a + b) ^ 4 - (a ^ 2 + 4 * a * b + 5 * b ^ 2) * b ^ 2)) := by
    field_simp; ring
  have := mul_nonneg (show 0 ≤ (2 * b ^ 6)⁻¹ by positivity) key
  linarith

private lemma sqrt_pointwise_four {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (2 * a - 2 * b) ^ 2 ≤ 4 * (b ^ 2)⁻¹ * (a ^ 2 - b ^ 2) ^ 2 := by
  have e : 4 * (b ^ 2)⁻¹ * (a ^ 2 - b ^ 2) ^ 2 - (2 * a - 2 * b) ^ 2 =
      (b ^ 2)⁻¹ * (4 * (a - b) ^ 2 * ((a + b) ^ 2 - b ^ 2)) := by field_simp; ring
  have : 0 ≤ (b ^ 2)⁻¹ * (4 * (a - b) ^ 2 * ((a + b) ^ 2 - b ^ 2)) := by
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    nlinarith [mul_nonneg ha hb.le]
  linarith

lemma sqrtError_integrable {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => (2 * Real.sqrt y - 2 * Real.sqrt m) ^ 2) (Po m) := by
  refine ((((po_mean hm).1.const_mul 8).add (integrable_const (8 * m)))).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) y)
  have h2 := Real.sq_sqrt hm
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (Real.sqrt y + Real.sqrt m)]

/-- **Variance stabilization**: `β(m) ≤ 1 + min(3, 8/m)` for every mean `m > 0`. -/
theorem sqrtError_le {m : ℝ} (hm : 0 < m) : sqrtError m ≤ 1 + min 3 (8 / m) := by
  have hb : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hb2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hb4 : Real.sqrt m ^ 4 = m ^ 2 := by
    calc _ = (Real.sqrt m ^ 2) ^ 2 := by ring
      _ = _ := by rw [hb2]
  have hb6 : Real.sqrt m ^ 6 = m ^ 3 := by
    calc _ = (Real.sqrt m ^ 2) ^ 3 := by ring
      _ = _ := by rw [hb2]
  have hy2 : ∀ y : ℕ, Real.sqrt (y : ℝ) ^ 2 = y := fun y => Real.sq_sqrt (Nat.cast_nonneg y)
  obtain ⟨h2, h2'⟩ := po_central_two hm.le
  obtain ⟨h3, h3'⟩ := po_central_three hm.le
  obtain ⟨h4, h4'⟩ := po_central_four hm.le
  have hfour : sqrtError m ≤ 4 := by
    have hle : sqrtError m ≤ ∫ y : ℕ, 4 * m⁻¹ * ((y : ℝ) - m) ^ 2 ∂Po m :=
      integral_mono (sqrtError_integrable hm.le) (h2.const_mul _) fun y => by
        have := sqrt_pointwise_four (Real.sqrt_nonneg (y : ℝ)) hb
        rwa [hb2, hy2] at this
    rw [integral_const_mul, h2'] at hle
    have : 4 * m⁻¹ * m = 4 := by field_simp
    linarith
  have hfine : sqrtError m ≤ 1 + 7 / m + 5 / (2 * m ^ 2) := by
    have i1 : Integrable (fun y : ℕ => m⁻¹ * ((y : ℝ) - m) ^ 2 -
        (2 * m ^ 2)⁻¹ * ((y : ℝ) - m) ^ 3) (Po m) := (h2.const_mul _).sub (h3.const_mul _)
    have hle : sqrtError m ≤ ∫ y : ℕ, (m⁻¹ * ((y : ℝ) - m) ^ 2 -
        (2 * m ^ 2)⁻¹ * ((y : ℝ) - m) ^ 3 + 5 * (2 * m ^ 3)⁻¹ * ((y : ℝ) - m) ^ 4) ∂Po m :=
      integral_mono (sqrtError_integrable hm.le) (i1.add (h4.const_mul _)) fun y => by
        have := sqrt_pointwise (Real.sqrt_nonneg (y : ℝ)) hb
        rwa [hb2, hy2, hb4, hb6] at this
    rw [integral_add i1 (h4.const_mul _), integral_sub (h2.const_mul _) (h3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, h2', h3', h4'] at hle
    refine hle.trans (le_of_eq ?_)
    field_simp; ring
  rcases le_total m (5 / 2) with h | h
  · rw [min_eq_left]
    · linarith
    · rw [le_div_iff₀ hm]; linarith
  · have h5 : 5 / (2 * m ^ 2) ≤ 1 / m := by
      rw [div_le_div_iff₀ (by positivity) hm]; nlinarith
    have e : 7 / m + 1 / m = 8 / m := by ring
    rcases min_cases 3 (8 / m) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6] <;> linarith

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
