import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Scalar
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The logistic coordinate for the one-bit constant `c(p)`: Lemma 2(a) and Lemma 2(b). -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Set Real MeasureTheory

/-- Derivative `w = s' = s (1 - s)` of the logistic function `s = Real.sigmoid`. -/
noncomputable def logisticDeriv (z : ℝ) : ℝ := sigmoid z * (1 - sigmoid z)

/-- The one-bit quotient `F(a,t)` in logistic coordinates, with `F(a,0) = 2`. -/
noncomputable def logisticQuotient (a t : ℝ) : ℝ :=
  if t = 0 then 2 else
    (sigmoid (a + t) - sigmoid a) * t / binaryKL (sigmoid (a + t)) (sigmoid a)

theorem sigmoid_mem (a : ℝ) : sigmoid a ∈ Ioo (0 : ℝ) 1 := ⟨sigmoid_pos a, sigmoid_lt_one a⟩

theorem logOdds_sigmoid (a : ℝ) : logOdds (sigmoid a) = a := by
  have h : sigmoid a / (1 - sigmoid a) = exp a := by
    have h1 : 0 < 1 + exp (-a) := by positivity
    have h2 : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
    rw [sigmoid_def]
    rw [div_eq_iff (by
      have : (1 + exp (-a))⁻¹ < 1 := sigmoid_lt_one a
      linarith)]
    field_simp
    linarith
  rw [logOdds, h, log_exp]

theorem sigmoid_logOdds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : sigmoid (logOdds x) = x := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h0 := hx.1
  rw [sigmoid_def, logOdds, exp_neg, exp_log (div_pos h0 h1)]
  field_simp
  ring

theorem binaryKL_self {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : binaryKL q q = 0 := by
  simp [binaryKL, div_self hq.1.ne', div_self (sub_pos.mpr hq.2).ne']

theorem binaryKL_pos {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (hne : x ≠ q) :
    0 < binaryKL x q :=
  (mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).trans_le
    (binaryKL_quadratic_lower hx hq).1

theorem binaryKL_nonneg' {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 ≤ binaryKL x q :=
  (mul_nonneg two_pos.le (sq_nonneg _)).trans (binaryKL_quadratic_lower hx hq).1

theorem logisticDeriv_pos (z : ℝ) : 0 < logisticDeriv z :=
  mul_pos (sigmoid_pos z) (sub_pos.mpr (sigmoid_lt_one z))

theorem continuous_logisticDeriv : Continuous logisticDeriv :=
  continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

theorem logisticDeriv_eq (z : ℝ) : logisticDeriv z = (exp z + 2 + exp (-z))⁻¹ := by
  have h1 : 0 < 1 + exp (-z) := by positivity
  have h2 : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp z + 2 + exp (-z) := by positivity
  have h4 : 1 - sigmoid z = exp (-z) * sigmoid z := by
    rw [sigmoid_def]; field_simp; ring
  rw [logisticDeriv, h4, sigmoid_def]
  field_simp
  nlinarith [h2]

/-- The logistic derivative changes by at most `exp |z - z'|` as a factor. -/
theorem logisticDeriv_le_exp {z z' δ : ℝ} (h : |z - z'| ≤ δ) :
    logisticDeriv z ≤ exp δ * logisticDeriv z' := by
  have h' := abs_le.mp h
  rw [logisticDeriv_eq, logisticDeriv_eq]
  have p1 : 0 < exp z + 2 + exp (-z) := by positivity
  have p2 : 0 < exp z' + 2 + exp (-z') := by positivity
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ p1 p2, one_mul]
  have e1 : exp z' ≤ exp δ * exp z := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have e2 : exp (-z') ≤ exp δ * exp (-z) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have e3 : 1 ≤ exp δ := one_le_exp ((abs_nonneg _).trans h)
  nlinarith

theorem hasDerivAt_sigmoid_line (a t u : ℝ) :
    HasDerivAt (fun u => sigmoid (a + u * t)) (logisticDeriv (a + u * t) * t) u := by
  have h : HasDerivAt (fun u : ℝ => a + u * t) t u := by
    simpa using ((hasDerivAt_id u).mul_const t).const_add a
  exact HasDerivAt.comp (h₂ := sigmoid) u (hasDerivAt_sigmoid (a + u * t)) h

theorem continuous_logisticDeriv_line (a t : ℝ) :
    Continuous fun u => logisticDeriv (a + u * t) :=
  continuous_logisticDeriv.comp (by fun_prop)

/-- `s(a+t) - s(a) = t ∫₀¹ w(a+ut) du`. -/
theorem sigmoid_sub_eq_integral (a t : ℝ) :
    sigmoid (a + t) - sigmoid a = t * ∫ u in (0 : ℝ)..1, logisticDeriv (a + u * t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => sigmoid (a + u * t)) (f' := fun u => logisticDeriv (a + u * t) * t)
    (a := 0) (b := 1) (fun u _ => hasDerivAt_sigmoid_line a t u)
    (((continuous_logisticDeriv_line a t).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at h
  simp only [one_mul, zero_mul, add_zero] at h
  linarith

/-- `d(s(a+t), s(a)) = t² ∫₀¹ u w(a+ut) du`. -/
theorem binaryKL_eq_integral (a t : ℝ) :
    binaryKL (sigmoid (a + t)) (sigmoid a) =
      t ^ 2 * ∫ u in (0 : ℝ)..1, u * logisticDeriv (a + u * t) := by
  have hd (u : ℝ) : HasDerivAt (fun u => binaryKL (sigmoid (a + u * t)) (sigmoid a))
      (t ^ 2 * (u * logisticDeriv (a + u * t))) u := by
    have h := HasDerivAt.comp (h₂ := fun z => binaryKL z (sigmoid a)) u
      (binaryKL_hasDerivAt (sigmoid_mem (a + u * t)) (sigmoid_mem a))
      (hasDerivAt_sigmoid_line a t u)
    rw [logOdds_sigmoid, logOdds_sigmoid] at h
    exact HasDerivAt.congr_deriv h (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun u _ => hd u)
    ((continuous_const.mul (continuous_id.mul
      (continuous_logisticDeriv_line a t))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [one_mul, zero_mul, add_zero, binaryKL_self (sigmoid_mem a), sub_zero] at h
  exact h.symm

theorem integral_logisticDeriv_pos (a t : ℝ) :
    0 < ∫ u in (0 : ℝ)..1, logisticDeriv (a + u * t) :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_logisticDeriv_line a t).intervalIntegrable _ _)
    (fun _ => logisticDeriv_pos _) one_pos

theorem integral_mul_logisticDeriv_pos (a t : ℝ) :
    0 < ∫ u in (0 : ℝ)..1, u * logisticDeriv (a + u * t) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_id.mul (continuous_logisticDeriv_line a t)).intervalIntegrable _ _)
    (fun _ hu => mul_pos hu.1 (logisticDeriv_pos _)) one_pos

/-- Lemma 2(a), first part: the integral representation of `F(a,t)` for all real `a` and `t`. -/
theorem logisticQuotient_eq_integral (a t : ℝ) :
    logisticQuotient a t =
      (∫ u in (0 : ℝ)..1, logisticDeriv (a + u * t)) /
        ∫ u in (0 : ℝ)..1, u * logisticDeriv (a + u * t) := by
  unfold logisticQuotient
  split_ifs with ht
  · subst ht
    have hw := (logisticDeriv_pos a).ne'
    simp only [mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_mul_const, integral_id]
    field_simp
    norm_num
  · rw [sigmoid_sub_eq_integral, binaryKL_eq_integral]
    have h2 := (integral_mul_logisticDeriv_pos a t).ne'
    field_simp

/-- A perturbation of the segment `u ↦ a + ut` by at most `δ` changes `F` by at most `exp (2δ)`. -/
theorem logisticQuotient_le_exp {a t a' t' δ : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, |(a + u * t) - (a' + u * t')| ≤ δ) :
    logisticQuotient a t ≤ exp (2 * δ) * logisticQuotient a' t' := by
  rw [logisticQuotient_eq_integral, logisticQuotient_eq_integral]
  have hN : (∫ u in (0 : ℝ)..1, logisticDeriv (a + u * t)) ≤
      exp δ * ∫ u in (0 : ℝ)..1, logisticDeriv (a' + u * t') := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_logisticDeriv_line a t).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_logisticDeriv_line a' t')).intervalIntegrable _ _)
      (fun u hu => logisticDeriv_le_exp (h u hu))
  have hD : (∫ u in (0 : ℝ)..1, u * logisticDeriv (a' + u * t')) ≤
      exp δ * ∫ u in (0 : ℝ)..1, u * logisticDeriv (a + u * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_id.mul (continuous_logisticDeriv_line a' t')).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.mul
        (continuous_logisticDeriv_line a t))).intervalIntegrable _ _) (fun u hu => ?_)
    have := logisticDeriv_le_exp (z := a' + u * t') (z' := a + u * t) (δ := δ)
      (by rw [abs_sub_comm]; exact h u hu)
    change u * logisticDeriv (a' + u * t') ≤ exp δ * (u * logisticDeriv (a + u * t))
    nlinarith [mul_le_mul_of_nonneg_left this hu.1]
  have p1 := integral_mul_logisticDeriv_pos a t
  have p2 := integral_mul_logisticDeriv_pos a' t'
  have p3 := integral_logisticDeriv_pos a' t'
  rw [mul_div_assoc', div_le_div_iff₀ p1 p2, two_mul, exp_add]
  have e := exp_pos δ
  calc _ ≤ (exp δ * ∫ u in (0 : ℝ)..1, logisticDeriv (a' + u * t')) *
        (exp δ * ∫ u in (0 : ℝ)..1, u * logisticDeriv (a + u * t)) :=
        mul_le_mul hN hD p2.le (by positivity)
    _ = _ := by ring

/-- Lemma 2(b): shifting the first argument of `F`. -/
theorem logisticQuotient_shift_left (a t h : ℝ) :
    exp (-(2 * |h|)) * logisticQuotient a t ≤ logisticQuotient (a + h) t ∧
      logisticQuotient (a + h) t ≤ exp (2 * |h|) * logisticQuotient a t := by
  constructor
  · rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    refine logisticQuotient_le_exp fun u _ => le_of_eq ?_
    rw [show a + u * t - (a + h + u * t) = -h by ring, abs_neg]
  · refine logisticQuotient_le_exp fun u _ => le_of_eq ?_
    rw [show a + h + u * t - (a + u * t) = h by ring]

/-- Lemma 2(b): shifting the second argument of `F`. -/
theorem logisticQuotient_shift_right (a t h : ℝ) :
    exp (-(2 * |h|)) * logisticQuotient a t ≤ logisticQuotient a (t + h) ∧
      logisticQuotient a (t + h) ≤ exp (2 * |h|) * logisticQuotient a t := by
  have hu (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |u * h| ≤ |h| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg h) hu.2
  constructor
  · rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    refine logisticQuotient_le_exp fun u hu' => ?_
    rw [show a + u * t - (a + u * (t + h)) = -(u * h) by ring, abs_neg]
    exact hu u hu'
  · refine logisticQuotient_le_exp fun u hu' => ?_
    rw [show a + u * (t + h) - (a + u * t) = u * h by ring]
    exact hu u hu'

theorem logisticQuotient_pos (a t : ℝ) : 0 < logisticQuotient a t := by
  rw [logisticQuotient_eq_integral]
  exact div_pos (integral_logisticDeriv_pos a t) (integral_mul_logisticDeriv_pos a t)

theorem binaryKL_one_sub (x q : ℝ) : binaryKL (1 - x) (1 - q) = binaryKL x q := by
  simp only [binaryKL, sub_sub_cancel]
  ring

/-- `F(-a,-t) = F(a,t)`. -/
theorem logisticQuotient_neg (a t : ℝ) : logisticQuotient (-a) (-t) = logisticQuotient a t := by
  unfold logisticQuotient
  by_cases ht : t = 0
  · simp [ht]
  · rw [ite_eq_right (neg_ne_zero.mpr ht), ite_eq_right ht, ← neg_add, sigmoid_neg, sigmoid_neg,
      binaryKL_one_sub]
    ring

/-- The dictator quotient at `x` is `F` at the logistic coordinate of `x`. -/
theorem quotient_eq_logisticQuotient {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ q) :
    (x - q) * (logOdds x - logOdds q) / binaryKL x q =
      logisticQuotient (logOdds q) (logOdds x - logOdds q) := by
  have ht : logOdds x - logOdds q ≠ 0 := by
    intro h
    apply hne
    rw [← sigmoid_logOdds hx, ← sigmoid_logOdds hq, sub_eq_zero.mp h]
  rw [logisticQuotient, ite_eq_right ht, add_sub_cancel, sigmoid_logOdds hx, sigmoid_logOdds hq]

theorem dictator_quotient_ge_one {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ q) : 1 ≤ (x - q) * (logOdds x - logOdds q) / binaryKL x q := by
  rw [binaryKL_symmetrized hx hq, le_div_iff₀ (binaryKL_pos hx hq hne)]
  linarith [binaryKL_nonneg' hq hx]

theorem dictatorSet_bddBelow {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    BddBelow {v | ∃ x ∈ Ioo (0 : ℝ) 1, x ≠ q ∧
      v = (x - q) * (logOdds x - logOdds q) / binaryKL x q} :=
  ⟨1, by rintro _ ⟨x, hx, hne, rfl⟩; exact dictator_quotient_ge_one hx hq hne⟩

theorem dictatorSet_nonempty {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    {v | ∃ x ∈ Ioo (0 : ℝ) 1, x ≠ q ∧
      v = (x - q) * (logOdds x - logOdds q) / binaryKL x q}.Nonempty :=
  ⟨_, (q + 1) / 2, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by intro h; linarith [hq.2], rfl⟩

theorem dictatorConstant_le {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ q) :
    dictatorConstant q ≤ (x - q) * (logOdds x - logOdds q) / binaryKL x q :=
  csInf_le (dictatorSet_bddBelow hq) ⟨x, hx, hne, rfl⟩

theorem le_dictatorConstant {q b : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ q → b ≤ (x - q) * (logOdds x - logOdds q) / binaryKL x q) :
    b ≤ dictatorConstant q :=
  le_csInf (dictatorSet_nonempty hq) (by rintro _ ⟨x, hx, hne, rfl⟩; exact h x hx hne)

/-- `c(q) d(x,q)` is dominated by the one-bit energy, for every interior `x`. -/
theorem dictatorConstant_mul_le {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    dictatorConstant q * binaryKL x q ≤ (x - q) * (logOdds x - logOdds q) := by
  by_cases hne : x = q
  · subst hne; simp [binaryKL_self hq]
  · exact (le_div_iff₀ (binaryKL_pos hx hq hne)).mp (dictatorConstant_le hx hq hne)

theorem dictatorConstant_le_logisticQuotient_of_ne {q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (ht : t ≠ 0) : dictatorConstant q ≤ logisticQuotient (logOdds q) t := by
  have hne : sigmoid (logOdds q + t) ≠ q := by
    intro h
    have := congrArg logOdds h
    rw [logOdds_sigmoid] at this
    exact ht (by linarith)
  have h := dictatorConstant_le (sigmoid_mem (logOdds q + t)) hq hne
  rw [quotient_eq_logisticQuotient (sigmoid_mem _) hq hne, logOdds_sigmoid,
    add_sub_cancel_left] at h
  exact h

theorem dictatorConstant_le_two {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : dictatorConstant q ≤ 2 := by
  have hbound (h : ℝ) (hh : 0 < h) : dictatorConstant q ≤ exp (2 * h) * 2 := by
    have h1 := dictatorConstant_le_logisticQuotient_of_ne hq hh.ne'
    have h2 := (logisticQuotient_shift_right (logOdds q) 0 h).2
    rw [zero_add, abs_of_pos hh] at h2
    simpa [logisticQuotient] using h1.trans h2
  have hcont : Filter.Tendsto (fun h : ℝ => exp (2 * h) * 2) (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
    have : Continuous fun h : ℝ => exp (2 * h) * 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => hbound h hh)

theorem dictatorConstant_le_logisticQuotient {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    dictatorConstant q ≤ logisticQuotient (logOdds q) t := by
  by_cases ht : t = 0
  · simpa [logisticQuotient, ht] using dictatorConstant_le_two hq
  · exact dictatorConstant_le_logisticQuotient_of_ne hq ht

theorem one_le_dictatorConstant {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : 1 ≤ dictatorConstant q :=
  le_dictatorConstant hq fun _ hx hne => dictator_quotient_ge_one hx hq hne

theorem le_dictatorConstant_of_logistic {q b : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : ∀ t, b ≤ logisticQuotient (logOdds q) t) : b ≤ dictatorConstant q :=
  le_dictatorConstant hq fun x hx hne => by
    rw [quotient_eq_logisticQuotient hx hq hne]; exact h _

/-- Lemma 2(a): `c(p) = inf_t F(ℓ(p), t)`. -/
theorem dictatorConstant_eq_iInf {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    dictatorConstant q = ⨅ t : ℝ, logisticQuotient (logOdds q) t :=
  le_antisymm (le_ciInf fun t => dictatorConstant_le_logisticQuotient hq t)
    (le_dictatorConstant_of_logistic hq fun t =>
      ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact (logisticQuotient_pos _ t).le⟩ t)

/-- The second expression for `c(p)` in its definition. -/
theorem dictatorConstant_eq_one_add {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    dictatorConstant q =
      1 + sInf {v | ∃ x ∈ Ioo (0 : ℝ) 1, x ≠ q ∧ v = binaryKL q x / binaryKL x q} := by
  have hform {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hne : x ≠ q) :
      (x - q) * (logOdds x - logOdds q) / binaryKL x q = 1 + binaryKL q x / binaryKL x q := by
    rw [binaryKL_symmetrized hx hq, add_div, div_self (binaryKL_pos hx hq hne).ne']
  have hne' : {v | ∃ x ∈ Ioo (0 : ℝ) 1, x ≠ q ∧ v = binaryKL q x / binaryKL x q}.Nonempty :=
    ⟨_, (q + 1) / 2, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by intro h; linarith [hq.2], rfl⟩
  have hbdd : BddBelow {v | ∃ x ∈ Ioo (0 : ℝ) 1, x ≠ q ∧ v = binaryKL q x / binaryKL x q} :=
    ⟨0, by
      rintro _ ⟨x, hx, _, rfl⟩
      exact div_nonneg (binaryKL_nonneg' hq hx) (binaryKL_nonneg' hx hq)⟩
  apply le_antisymm
  · rw [← sub_le_iff_le_add']
    refine le_csInf hne' ?_
    rintro _ ⟨x, hx, hne, rfl⟩
    have := dictatorConstant_le hx hq hne
    rw [hform hx hne] at this
    linarith
  · refine le_dictatorConstant hq fun x hx hne => ?_
    rw [hform hx hne]
    exact add_le_add le_rfl (csInf_le hbdd ⟨x, hx, hne, rfl⟩)

theorem one_sub_mem {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : 1 - q ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hq.2, by linarith [hq.1]⟩

theorem logOdds_one_sub {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : logOdds (1 - q) = -logOdds q := by
  rw [logOdds_eq hq, logOdds_eq (one_sub_mem hq), sub_sub_cancel]
  ring

/-- Lemma 2(a): `c(p) = c(1-p)`. -/
theorem dictatorConstant_one_sub {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    dictatorConstant (1 - q) = dictatorConstant q := by
  have key {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : dictatorConstant (1 - p) ≤ dictatorConstant p := by
    refine le_dictatorConstant_of_logistic hp fun t => ?_
    rw [← logisticQuotient_neg, ← logOdds_one_sub hp]
    exact dictatorConstant_le_logisticQuotient (one_sub_mem hp) (-t)
  apply le_antisymm (key hq)
  simpa using key (one_sub_mem hq)

/-- Lemma 2(b), last part, in exponential form. -/
theorem dictatorConstant_le_exp {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    dictatorConstant p ≤ exp (2 * |logOdds p - logOdds q|) * dictatorConstant q := by
  rw [← inv_mul_le_iff₀ (exp_pos _)]
  refine le_dictatorConstant_of_logistic hq fun t => ?_
  rw [inv_mul_le_iff₀ (exp_pos _)]
  have h := (logisticQuotient_shift_left (logOdds q) t (logOdds p - logOdds q)).2
  rw [add_sub_cancel] at h
  exact (dictatorConstant_le_logisticQuotient hp t).trans h

/-- Lemma 2(b), last part: `|log c(p) - log c(q)| ≤ 2 |ℓ(p) - ℓ(q)|`. -/
theorem abs_log_dictatorConstant_sub_le {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    |log (dictatorConstant p) - log (dictatorConstant q)| ≤ 2 * |logOdds p - logOdds q| := by
  have key {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
      log (dictatorConstant p) - log (dictatorConstant q) ≤ 2 * |logOdds p - logOdds q| := by
    have cp := one_pos.trans_le (one_le_dictatorConstant hp)
    have cq := one_pos.trans_le (one_le_dictatorConstant hq)
    have h := log_le_log cp (dictatorConstant_le_exp hp hq)
    rw [log_mul (exp_pos _).ne' cq.ne', log_exp] at h
    linarith
  rw [abs_le]
  constructor
  · have := key hq hp
    rw [abs_sub_comm] at this
    linarith
  · exact key hp hq

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
