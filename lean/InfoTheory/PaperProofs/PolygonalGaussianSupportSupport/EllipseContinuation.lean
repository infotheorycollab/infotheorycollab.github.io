import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseBinary
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseContour

/-!
# The entire continuation on the binary ellipse (Proposition 2)

On the planar ellipse with semiaxes `1/2` and `1/4` the pair `±e₁/2` is optimal.  The entire
continuation `J` of `J_{1/2}` satisfies the residue identity (eq:J), `|J(2πi)| > 14`, and grows
faster than every polynomial along the imaginary axis.  It has no representation as the average of a
pointwise complex logarithm.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- **The binary law is optimal on the ellipse with semiaxes `(1/2, 1/4)`.** -/
theorem ellipse_binary_opt : (eu 2).IsOpt (ell ![1 / 2, 1 / 4]) (pr 0 (1 / 2)) := by
  have ha : Antitone ![(1 / 2 : ℝ), 1 / 4] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hp : ∀ j, 0 < ![(1 / 2 : ℝ), 1 / 4] j := by intro j; fin_cases j <;> norm_num
  refine (pr_opt_iff (n := 0) (a := ![1 / 2, 1 / 4]) ha hp).mpr ?_
  obtain ⟨-, h, -⟩ := test_bounds (a := 1 / 2) (by norm_num) (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num at h ⊢
  linarith

variable {J : ℂ → ℂ}

/-- The summand of (eq:J). -/
noncomputable def gi (U : ℝ) (j : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..U, Real.exp ((x - (2 * j + 1) * Real.pi) ^ 2 / 2)

/-- **The residue identity (eq:J).** -/
theorem residue_identity (h : Ext (1 / 2) J) (k : ℕ) :
    J (Complex.I * (2 * Real.pi * k : ℝ)) - J 0 =
      ((-(√(2 * Real.pi) / 2) * ∑ j ∈ Finset.range k, gi (2 * Real.pi * k) j : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  set U : ℝ := 2 * Real.pi * k with hU
  set T := kn fun y => (1 / 2) * Real.tanh ((1 / 2) * y) with hT
  set S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range k,
    Real.exp ((x - (2 * j + 1) * Real.pi) ^ 2 / 2) with hS
  have hd : ∀ c x : ℝ, HasDerivAt (fun x : ℝ => J ((x - c : ℝ) * Complex.I))
      (T ((x - c : ℝ) * Complex.I) * Complex.I) x := fun c x => by
    have h1 : HasDerivAt (fun x : ℝ => ((x - c : ℝ) : ℂ) * Complex.I) (1 * Complex.I) x :=
      (((hasDerivAt_id x).sub_const c).ofReal_comp).mul_const Complex.I |>.congr_deriv (by simp)
    have h2 := (ext_deriv h (((x - c : ℝ) : ℂ) * Complex.I)).comp x h1
    exact h2.congr_deriv (by rw [one_mul])
  have hJump : ∀ x : ℝ, T (x * Complex.I) * Complex.I - T ((x - U : ℝ) * Complex.I) * Complex.I =
      ((-√(2 * Real.pi) * S x : ℝ) : ℂ) := fun x => by
    rw [← sub_mul, hT, kn_axis, kn_axis, ← mul_sub, hU, At_shifts]
    have hs : (√(2 * Real.pi))⁻¹ * (2 * Real.pi) = √(2 * Real.pi) := by
      have h0 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h1 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 * Real.pi by positivity)
      field_simp
      linarith [h1]
    have hs' : ((√(2 * Real.pi))⁻¹ : ℝ) * (2 * Real.pi : ℂ) = (√(2 * Real.pi) : ℝ) := by
      have h2 := congrArg (Complex.ofReal) hs
      push_cast at h2 ⊢
      exact h2
    have hSx : ((S x : ℝ) : ℂ) = ∑ j ∈ Finset.range k,
        Complex.exp (((x : ℂ) - (2 * j + 1) * Real.pi) ^ 2 / 2) := by
      simp only [hS]; push_cast; rfl
    push_cast at hs' ⊢
    rw [← hSx]
    linear_combination (hs' * Complex.I * Complex.I * (S x : ℂ)) + (√(2 * Real.pi) : ℂ) * (S x : ℂ) * Complex.I_mul_I
  have hD : ∀ x : ℝ, HasDerivAt (fun x : ℝ => J (x * Complex.I) - J ((x - U : ℝ) * Complex.I))
      ((-√(2 * Real.pi) * S x : ℝ) : ℂ) x := fun x => by
    have h0 := (hd 0 x).sub (hd U x)
    simp only [sub_zero] at h0
    exact h0.congr_deriv (hJump x)
  have hSc : Continuous S := by simp only [hS]; fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := U)
    (fun x _ => hD x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at hint
  have hsum : ∫ x in (0:ℝ)..U, S x = ∑ j ∈ Finset.range k, gi U j := by
    simp only [hS, gi]
    exact intervalIntegral.integral_finsetSum fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsum] at hint
  have e1 : J ((0 - U : ℝ) * Complex.I) = J (U * Complex.I) := by
    rw [← ext_even h]; congr 1; push_cast; ring
  simp only [sub_self, Complex.ofReal_zero, zero_mul] at hint
  rw [e1] at hint
  rw [mul_comm Complex.I]
  push_cast at hint ⊢
  linear_combination -(1 / 2 : ℂ) * hint

lemma ext_zero (h : Ext (1 / 2) J) : ∃ c : ℝ, J 0 = c ∧ 0 ≤ c ∧ c ≤ 1 / 8 := by
  obtain ⟨h0, h1⟩ := Jc_zero_bounds (1 / 2)
  exact ⟨Jc (1 / 2) 0, by simpa using h.real 0, h0, by linarith⟩

lemma sqrt_two_pi : 12 / 5 < √(2 * Real.pi) := by
  rw [Real.lt_sqrt (by norm_num)]
  have := Real.pi_gt_three; norm_num; linarith

/-- `J` is real and below `-14` at `2πi`. -/
theorem ext_two_pi (h : Ext (1 / 2) J) :
    ∃ v : ℝ, J (2 * Real.pi * Complex.I) = v ∧ v < -14 := by
  have hp := Real.pi_gt_three
  obtain ⟨c, hc, -, hc2⟩ := ext_zero h
  have h1 := residue_identity h 1
  have e : Complex.I * ((2 * Real.pi * (1 : ℕ) : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [e, hc, Finset.sum_range_one, Nat.cast_one, mul_one] at h1
  refine ⟨c + -(√(2 * Real.pi) / 2) * gi (2 * Real.pi) 0, by
    push_cast at h1 ⊢; linear_combination h1, ?_⟩
  have hg : 2 * Real.pi + Real.pi ^ 3 / 3 ≤ gi (2 * Real.pi) 0 := by
    have hle : ∫ x in (0:ℝ)..(2 * Real.pi), (1 + (x - Real.pi) ^ 2 / 2) ≤ gi (2 * Real.pi) 0 := by
      refine intervalIntegral.integral_mono_on (by positivity)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
      have := Real.add_one_le_exp ((x - (2 * (0 : ℕ) + 1) * Real.pi) ^ 2 / 2)
      have e2 : x - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi = x - Real.pi := by push_cast; ring
      rw [e2] at this ⊢; linarith
    refine le_trans (le_of_eq ?_) hle
    have hF : ∀ x : ℝ, HasDerivAt (fun x => x + (x - Real.pi) ^ 3 / 6)
        (1 + (x - Real.pi) ^ 2 / 2) x := fun x => by
      refine ((hasDerivAt_id x).add ((((hasDerivAt_id x).sub_const Real.pi).pow 3).div_const
        6)).congr_deriv ?_
      simp only [id]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hs := sqrt_two_pi
  have h3 : (27 : ℝ) ≤ Real.pi ^ 3 := by nlinarith [mul_pos Real.pi_pos Real.pi_pos]
  have hg' : 15 ≤ gi (2 * Real.pi) 0 := by linarith
  nlinarith

/-- **`|J(2πi)| > 14`.** -/
theorem ext_two_pi_norm (h : Ext (1 / 2) J) : 14 < ‖J (2 * Real.pi * Complex.I)‖ := by
  obtain ⟨v, hv, hv'⟩ := ext_two_pi h
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

/-- **Proposition 2.**  On the ellipse with semiaxes `1/2`, `1/4` the binary law is optimal.  The
function `J_{1/2}` has a unique entire continuation `J`; it satisfies (eq:J) at `U = 2πk` for every
positive integer `k`, and `|J(2πi)| > 14`. -/
theorem continuation :
    (eu 2).IsOpt (ell ![1 / 2, 1 / 4]) (pr 0 (1 / 2)) ∧
      (∃! J : ℂ → ℂ, Ext (1 / 2) J) ∧
      ∀ J : ℂ → ℂ, Ext (1 / 2) J →
        (∀ k : ℕ, 0 < k → J (Complex.I * (2 * Real.pi * k : ℝ)) - J 0 =
          ((-(√(2 * Real.pi) / 2) * ∑ j ∈ Finset.range k, ∫ x in (0:ℝ)..(2 * Real.pi * k),
            Real.exp ((x - (2 * j + 1) * Real.pi) ^ 2 / 2) : ℝ) : ℂ)) ∧
        14 < ‖J (2 * Real.pi * Complex.I)‖ :=
  ⟨ellipse_binary_opt, ext_exists_unique _, fun _ h =>
    ⟨fun k _ => residue_identity h k, ext_two_pi_norm h⟩⟩

/-! ### Growth, and the two disproved steps -/

lemma gi_nonneg {U : ℝ} (hU : 0 ≤ U) (j : ℕ) : 0 ≤ gi U j :=
  intervalIntegral.integral_nonneg hU fun _ _ => Real.exp_nonneg _

/-- The first integral of (eq:J) over `[U-1, U]`. -/
lemma tail_lower {U : ℝ} (hU : 1 ≤ U) :
    Real.exp (U - 1 - Real.pi - 1 / 2) ≤
        ∫ x in (U - 1)..U, Real.exp ((x - Real.pi) ^ 2 / 2) ∧
      ∫ x in (U - 1)..U, Real.exp ((x - Real.pi) ^ 2 / 2) ≤ gi U 0 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => Real.exp ((x - Real.pi) ^ 2 / 2)) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) (a := U - 1) (b := U) (by linarith)
      (intervalIntegrable_const (c := Real.exp (U - 1 - Real.pi - 1 / 2))) (hi _ _) fun x hx =>
        Real.exp_le_exp.mpr (by nlinarith [hx.1, sq_nonneg (x - Real.pi - 1)])
    simpa using h
  · have e : gi U 0 = ∫ x in (0:ℝ)..U, Real.exp ((x - Real.pi) ^ 2 / 2) := by
      unfold gi; push_cast; simp only [mul_zero, zero_add, one_mul]
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (U - 1)) (hi (U - 1) U)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (show (0:ℝ) ≤ U - 1 by linarith)
      fun x (_ : x ∈ Icc 0 (U - 1)) => Real.exp_nonneg ((x - Real.pi) ^ 2 / 2)]

/-- **Growth faster than every polynomial along the imaginary axis.** -/
theorem ext_growth (h : Ext (1 / 2) J) (n : ℕ) :
    Tendsto (fun k : ℕ => ‖J (Complex.I * (2 * Real.pi * k : ℝ))‖ / (2 * Real.pi * k) ^ n)
      atTop atTop := by
  have hp := Real.pi_gt_three
  obtain ⟨c, hc, hc1, hc2⟩ := ext_zero h
  have hU : Tendsto (fun k : ℕ => 2 * Real.pi * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have h1 := ((Real.tendsto_exp_div_pow_atTop n).comp hU).const_mul_atTop
    (Real.exp_pos (-1 - Real.pi - 1 / 2))
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(1 / 8 : ℝ)) h1)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set U : ℝ := 2 * Real.pi * k with hUd
  have hU1 : 1 ≤ U := by nlinarith
  obtain ⟨t1, t2⟩ := tail_lower hU1
  have hsum : gi U 0 ≤ ∑ j ∈ Finset.range k, gi U j :=
    Finset.single_le_sum (f := fun j => gi U j) (fun j _ => gi_nonneg (by linarith) j)
      (Finset.mem_range.mpr hk)
  have hv : J (Complex.I * (U : ℝ)) =
      ((c - √(2 * Real.pi) / 2 * ∑ j ∈ Finset.range k, gi U j : ℝ) : ℂ) := by
    have := residue_identity h k
    rw [hc, ← hUd] at this
    push_cast at this ⊢; linear_combination this
  have hs := sqrt_two_pi
  have hE : Real.exp (-1 - Real.pi - 1 / 2) * Real.exp U = Real.exp (U - 1 - Real.pi - 1 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hUn : 1 ≤ U ^ n := one_le_pow₀ hU1
  have hE0 := Real.exp_pos (U - 1 - Real.pi - 1 / 2)
  have key : Real.exp (U - 1 - Real.pi - 1 / 2) - 1 / 8 ≤ ‖J (Complex.I * (U : ℝ))‖ := by
    rw [hv, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (neg_le_abs _)
    nlinarith
  rw [Function.comp_apply, ← mul_div_assoc, hE, le_div_iff₀ (by linarith), add_mul,
    div_mul_cancel₀ _ (by linarith)]
  nlinarith

/-- **No pointwise complex logarithm represents the continuation at `2πi`.**  Whatever values `ℓ(z)`
of the logarithm of `E e^{(z+2πi)X̄} = cosh((z+2πi)/2)` are chosen, `J(2πi)` is not `E ℓ(Z₁)`. -/
theorem no_pointwise_log (h : Ext (1 / 2) J) (l : ℝ → ℂ)
    (hl : ∀ z : ℝ, Complex.exp (l z) = Complex.cosh ((z + 2 * Real.pi * Complex.I) / 2)) :
    J (2 * Real.pi * Complex.I) ≠ ∫ z, l z ∂(gaussianReal 0 1) := by
  intro he
  obtain ⟨v, hv, hv'⟩ := ext_two_pi h
  have hre : ∀ z : ℝ, (l z).re = Real.log (Real.cosh (1 / 2 * (0 + z))) := fun z => by
    have h1 : Complex.cosh ((z + 2 * Real.pi * Complex.I) / 2) =
        ((-Real.cosh (1 / 2 * (0 + z)) : ℝ) : ℂ) := by
      rw [show ((z : ℂ) + 2 * Real.pi * Complex.I) / 2 = ((1 / 2 * (0 + z) : ℝ) : ℂ) +
        Real.pi * Complex.I by push_cast; ring, Complex.cosh_add, Complex.cosh_mul_I,
        Complex.sinh_mul_I]
      push_cast; simp
    have h2 := congrArg norm (hl z)
    rw [h1, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (Real.cosh_pos _)] at h2
    rw [← h2, Real.log_exp]
  by_cases hi : Integrable l (gaussianReal 0 1)
  · have h1 : (∫ z, l z ∂(gaussianReal 0 1)).re = Jc (1 / 2) 0 := by
      have := integral_re hi
      simp only [RCLike.re_eq_complex_re, hre] at this
      rw [Jc]; exact this.symm
    rw [← he, hv, Complex.ofReal_re] at h1
    linarith [(Jc_zero_bounds (1 / 2)).1]
  · rw [integral_undef hi, hv] at he
    have : v = 0 := by exact_mod_cast he
    linarith

/-- The growth bound proposed in the literature evaluates to less than `8` at this point. -/
theorem proposed_bound_lt :
    1 / 8 + 1 / 32 + √(1 + 16 * Real.pi ^ 2) / 16 + 2 * Real.pi < 8 := by
  have h1 := Real.pi_lt_d2
  have h2 : √(1 + 16 * Real.pi ^ 2) ≤ 1 + 4 * Real.pi := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.pi_pos]
  linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
