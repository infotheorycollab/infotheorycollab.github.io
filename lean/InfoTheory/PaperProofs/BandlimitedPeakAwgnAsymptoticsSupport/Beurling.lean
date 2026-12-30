import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Poisson

/-! # The upper bound `D < 7 / 4`: Beurling's interpolation of the sign function -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology

/-! ### Two series -/

lemma hs_congr {ι : Type*} {f f' : ι → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ i, f' i = f i) :
    HasSum f' a := by rwa [show f' = f from funext e]

/-- `∑ 1 / ((x + j)² (x + j + 1)²)`. -/
noncomputable def bs (x : ℝ) : ℝ := ∑' j : ℕ, 1 / ((x + j) ^ 2 * (x + j + 1) ^ 2)

lemma telescope_hasSum {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hm : ∀ n, f (n + 1) ≤ f n) :
    HasSum (fun n => f n - f (n + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => sub_nonneg.2 (hm n)]
  have h1 : ∀ n, ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := fun n =>
    Finset.sum_range_sub' f n
  simp_rw [h1]
  simpa using hf.const_sub (f 0)

lemma tendsto_shift (x : ℝ) : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

lemma one_div_tendsto {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => 1 / f n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h

lemma hasSum_first {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => 1 / (x + j) - 1 / (x + j + 1)) (1 / x) := by
  have h := telescope_hasSum (f := fun n : ℕ => 1 / (x + (n : ℝ)))
    (one_div_tendsto (tendsto_shift x)) fun n => by
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  simpa [add_assoc] using h

lemma hasSum_cubes {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => 1 / (3 * (x + j) ^ 3) - 1 / (3 * (x + j + 1) ^ 3)) (1 / (3 * x ^ 3)) := by
  have h := telescope_hasSum (f := fun n : ℕ => 1 / (3 * (x + (n : ℝ)) ^ 3))
    (by
      have h1 : Tendsto (fun n : ℕ => 3 * (x + (n : ℝ)) ^ 3) atTop atTop :=
        ((tendsto_pow_atTop three_ne_zero).comp (tendsto_shift x)).const_mul_atTop (by norm_num)
      exact one_div_tendsto h1) fun n => by
      push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      gcongr; linarith
  simpa [add_assoc] using h

lemma bs_term_le {a : ℝ} (ha : 0 < a) :
    1 / (a ^ 2 * (a + 1) ^ 2) ≤ 1 / (3 * a ^ 3) - 1 / (3 * (a + 1) ^ 3) := by
  have h1 : 1 / (3 * a ^ 3) - 1 / (3 * (a + 1) ^ 3) - 1 / (a ^ 2 * (a + 1) ^ 2)
      = 1 / (3 * a ^ 3 * (a + 1) ^ 3) := by field_simp; ring
  have h2 : 0 < 1 / (3 * a ^ 3 * (a + 1) ^ 3) := by positivity
  linarith

lemma summable_bs {x : ℝ} (hx : 0 < x) :
    Summable fun j : ℕ => 1 / ((x + j) ^ 2 * (x + j + 1) ^ 2) :=
  Summable.of_nonneg_of_le (fun j => by positivity) (fun j => bs_term_le (by positivity))
    (hasSum_cubes hx).summable

lemma bs_nonneg (x : ℝ) : 0 ≤ bs x := tsum_nonneg fun j => by positivity

lemma bs_le {x : ℝ} (hx : 0 < x) : bs x ≤ 1 / (3 * x ^ 3) := by
  rw [← (hasSum_cubes hx).tsum_eq]
  exact (summable_bs hx).tsum_le_tsum (fun j => bs_term_le (by positivity))
    (hasSum_cubes hx).summable

lemma bs_succ {x : ℝ} (hx : 0 < x) : bs x = 1 / (x ^ 2 * (x + 1) ^ 2) + bs (x + 1) := by
  unfold bs
  rw [(summable_bs hx).tsum_eq_zero_add]
  congr 1
  · simp
  · refine tsum_congr fun j => ?_
    push_cast; ring_nf

/-! ### The squared sinc kernel -/

/-- `sinc²(π t)`. -/
noncomputable def qk (t : ℝ) : ℝ := Real.sinc (Real.pi * t) ^ 2

lemma sinc_bernstein : IsBernstein Real.pi fun t => Real.sinc (Real.pi * t) := by
  have h0 : (fun t => Real.sinc (Real.pi * t)) = snc 0 := by funext t; simp [snc]
  rw [h0]; exact (snc_paleyWiener 0).isBernstein

lemma qk_bernstein : IsBernstein (2 * Real.pi) qk := by
  have h := sinc_bernstein.mul sinc_bernstein
  convert h using 1
  · ring
  · funext t; exact sq _

lemma qk_nonneg (t : ℝ) : 0 ≤ qk t := sq_nonneg _

lemma qk_of_ne {t : ℝ} (ht : t ≠ 0) : qk t = (Real.sin (Real.pi * t) / Real.pi) ^ 2 * (1 / t ^ 2) := by
  rw [qk, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
  have := Real.pi_ne_zero
  field_simp

lemma sin_shift_sq (x : ℝ) (k : ℤ) :
    Real.sin (Real.pi * (x + k)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have h : Real.pi * (x + k) = Real.pi * x + k * Real.pi := by ring
  rw [h, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]
  norm_num

lemma qk_int {k : ℤ} (hk : k ≠ 0) : qk k = 0 := by
  rw [qk_of_ne (by exact_mod_cast hk)]
  have h := sin_shift_sq 0 k
  rw [zero_add, mul_zero, Real.sin_zero] at h
  rw [div_pow, h]; simp

lemma qk_neg (t : ℝ) : qk (-t) = qk t := by unfold qk; rw [mul_neg, Real.sinc_neg]

lemma qk_decay (t : ℝ) : (1 + t ^ 2) * |qk t| ≤ 2 := by
  rw [abs_of_nonneg (qk_nonneg t)]
  have h1 : qk t ≤ 1 := by
    rw [qk, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  have h2 : t ^ 2 * qk t ≤ 1 := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [qk_of_ne ht]
      have h3 : t ^ 2 * ((Real.sin (Real.pi * t) / Real.pi) ^ 2 * (1 / t ^ 2))
          = Real.sin (Real.pi * t) ^ 2 / Real.pi ^ 2 := by field_simp
      rw [h3, div_le_one (by positivity)]
      have h4 := Real.sin_sq_le_one (Real.pi * t)
      have h5 := Real.pi_gt_three
      nlinarith
  linarith

/-- Partition of unity by the translates of the kernel. -/
lemma hasSum_qk (x : ℝ) : HasSum (fun k : ℤ => qk (x + k)) 1 := by
  have h := hasSum_int_eq_integral qk_bernstein qk_decay
  have h0 := h 0
  have h1 : HasSum (fun k : ℤ => qk (0 + k)) 1 := by
    have h2 := hasSum_single (f := fun k : ℤ => qk (0 + k)) 0 fun k hk => by
      simpa using qk_int hk
    simpa [qk] using h2
  rw [h0.unique h1] at h
  exact h x

/-! ### Beurling's function -/

/-- Odd entire interpolation of the sign function at the integers, with error `O(|x|^{-3})`. -/
noncomputable def beu (x : ℝ) : ℝ :=
  ∑' j : ℤ, (Int.sign j : ℝ) * qk (x - j) + 2 * x * qk x

lemma abs_sign_le (j : ℤ) : |(Int.sign j : ℝ)| ≤ 1 := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · rw [h]; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

lemma beu_neg (x : ℝ) : beu (-x) = -beu x := by
  unfold beu
  have h : ∑' j : ℤ, (Int.sign j : ℝ) * qk (-x - j)
      = -∑' j : ℤ, (Int.sign j : ℝ) * qk (x - j) := by
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    refine tsum_congr fun j => ?_
    have e : -x - ((-j : ℤ) : ℝ) = -(x - j) := by push_cast; ring
    rw [Equiv.neg_apply, Int.sign_neg, e, qk_neg]; push_cast; ring
  rw [h, qk_neg]; ring

/-- The signed series has exponential type `2 π`. -/
lemma series_bernstein :
    IsBernstein (2 * Real.pi) fun x => ∑' j : ℤ, (Int.sign j : ℝ) * qk (x - j) := by
  have hπ := Real.pi_pos
  obtain ⟨Q, hQd, hQx, C, hC⟩ := qk_bernstein
  have hdec := decay_strip hQd hC (B := 2) fun t => by
    rw [hQx, Complex.norm_real]; exact qk_decay t
  set u : ℤ → ℂ → ℂ := fun j z => ((Int.sign j : ℝ) : ℂ) * Q (z - ((j : ℝ) : ℂ)) with hu
  have hub : ∀ j z, ‖u j z‖ ≤ 2 * Real.exp (2 * Real.pi * |z.im|) * (1 + (z.re - j) ^ 2)⁻¹ :=
    fun j z => by
      rw [hu]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hdec (z - ((j : ℝ) : ℂ))
      rw [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, sub_zero] at h1
      calc _ ≤ 1 * ‖Q (z - ((j : ℝ) : ℂ))‖ := by gcongr; exact abs_sign_le j
        _ ≤ _ := by rw [one_mul, ← div_eq_mul_inv]; exact h1
  refine ⟨fun z => ∑' j, u j z, ?_, fun x => ?_, 2 * (8 * ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹),
    fun z => ?_⟩
  · intro z₀
    set R := ‖z₀‖ + 1 with hR
    have hR0 : 0 < R := by positivity
    have h1 : DifferentiableOn ℂ (fun z => ∑' j, u j z) (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun j : ℤ => 2 * Real.exp (2 * Real.pi * R) * (2 * (1 + R ^ 2) * (1 + (j : ℝ) ^ 2)⁻¹))
        ((summable_int_inv.mul_left _).mul_left _) (fun j => ?_) Metric.isOpen_ball
        fun j z hz => ?_
      · exact ((hQd.comp (differentiable_id.sub_const _)).const_mul _).differentiableOn
      · have hzR : ‖z‖ < R := by simpa using hz
        have h2 : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hzR.le
        have h3 : z.re ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs]; have := (Complex.abs_re_le_norm z).trans hzR.le; gcongr
        refine (hub j z).trans ?_
        have h4 := shift_inv_le z.re j
        have h5 : 2 * (1 + z.re ^ 2) * (1 + (j : ℝ) ^ 2)⁻¹ ≤ 2 * (1 + R ^ 2) * (1 + (j : ℝ) ^ 2)⁻¹ := by
          gcongr
        have h6 := h4.trans h5
        gcongr
    exact h1.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [hR]))
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [hu]; simp only
    rw [← Complex.ofReal_sub, hQx]; push_cast; rfl
  · -- compare with the nearest integer
    set n := round z.re with hn
    have h1 : ∀ j : ℤ, (1 + (z.re - j) ^ 2)⁻¹ ≤ 4 * (1 + ((n - j : ℤ) : ℝ) ^ 2)⁻¹ := fun j => by
      have h2 := abs_le.1 (abs_sub_round z.re)
      rw [← hn] at h2
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [sq_nonneg ((z.re - j) + (z.re - n)), sq_nonneg (z.re - j), h2.1, h2.2]
    have h3 : Summable fun j : ℤ => (1 + ((n - j : ℤ) : ℝ) ^ 2)⁻¹ :=
      (Equiv.subLeft n).summable_iff.2 summable_int_inv
    have h4 : ∑' j : ℤ, (1 + ((n - j : ℤ) : ℝ) ^ 2)⁻¹ = ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹ :=
      (Equiv.subLeft n).tsum_eq fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹
    set A := ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹ with hA
    have hA0 : 0 ≤ A := tsum_nonneg fun k => by positivity
    set e := Real.exp (2 * Real.pi * |z.im|) with he
    have he0 : 0 < e := Real.exp_pos _
    have h5 : ∀ j, ‖u j z‖ ≤ 2 * e * (4 * (1 + ((n - j : ℤ) : ℝ) ^ 2)⁻¹) := fun j =>
      (hub j z).trans (by have := h1 j; gcongr)
    have h6 := tsum_of_norm_bounded (((h3.mul_left 4).mul_left (2 * e)).hasSum) h5
    refine h6.trans ?_
    rw [tsum_mul_left, tsum_mul_left, h4]
    nlinarith [mul_nonneg hA0 he0.le]

lemma beu_bernstein : IsBernstein (2 * Real.pi) beu := by
  have hs : IsBernstein Real.pi fun t => Real.sin (Real.pi * t) := by
    refine ⟨fun z => Complex.sin (Real.pi * z), by fun_prop, fun x => by push_cast; rfl, 1,
      fun z => ?_⟩
    have hsin : Complex.sin (Real.pi * z) = (Complex.exp (-(Real.pi * z) * Complex.I)
        - Complex.exp (Real.pi * z * Complex.I)) * Complex.I / 2 := rfl
    change ‖Complex.sin (Real.pi * z)‖ ≤ _
    rw [one_mul, hsin]
    have h1 : ∀ w : ℂ, ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp
    have h2 : ‖(Complex.exp (-(Real.pi * z) * Complex.I) - Complex.exp (Real.pi * z * Complex.I))
        * Complex.I / 2‖ ≤ (Real.exp (Real.pi * |z.im|) + Real.exp (Real.pi * |z.im|)) / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
      · rw [h1]; refine Real.exp_le_exp.2 ?_
        have : (-(Real.pi * z) * Complex.I).re = Real.pi * z.im := by simp
        rw [this]; exact mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
      · rw [h1]; refine Real.exp_le_exp.2 ?_
        have : (Real.pi * z * Complex.I).re = Real.pi * (-z.im) := by simp
        rw [this]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
    refine h2.trans (le_of_eq (by ring))
  have h1 := (hs.mul sinc_bernstein).const_mul (2 / Real.pi)
  have e : Real.pi + Real.pi = 2 * Real.pi := by ring
  rw [e] at h1
  have h2 := series_bernstein.add h1
  have e3 : ∀ x, 2 * x * qk x
      = 2 / Real.pi * (Real.sin (Real.pi * x) * Real.sinc (Real.pi * x)) := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hp := Real.pi_ne_zero
      unfold qk
      rw [Real.sinc_of_ne_zero (mul_ne_zero hp hx)]; field_simp
  have e4 : beu = fun x => ∑' j : ℤ, (Int.sign j : ℝ) * qk (x - j)
      + 2 / Real.pi * (Real.sin (Real.pi * x) * Real.sinc (Real.pi * x)) := by
    funext x; rw [← e3]; rfl
  rw [e4]; exact h2

/-- Closed form of the error on the right half-line. -/
theorem beu_pos {x : ℝ} (hx : 0 < x) :
    beu x = 1 - (Real.sin (Real.pi * x) / Real.pi) ^ 2 * bs x := by
  set σ := (Real.sin (Real.pi * x) / Real.pi) ^ 2 with hσ
  have hq : ∀ n : ℕ, qk (x + n) = σ * (1 / (x + n) ^ 2) := fun n => by
    have hne : x + (n : ℝ) ≠ 0 := by positivity
    rw [qk_of_ne hne, hσ, div_pow, div_pow]
    have := sin_shift_sq x n
    rw [Int.cast_natCast] at this
    rw [this]
  -- the signed series as a sum over translates
  have hsgn : Summable fun k : ℤ => (Int.sign k : ℝ) * qk (x + k) :=
    Summable.of_norm_bounded (hasSum_qk x).summable fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (qk_nonneg _)]
      exact mul_le_of_le_one_left (qk_nonneg _) (abs_sign_le k)
  have h1 : ∑' j : ℤ, (Int.sign j : ℝ) * qk (x - j) = -∑' k : ℤ, (Int.sign k : ℝ) * qk (x + k) := by
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    refine tsum_congr fun j => ?_
    rw [Equiv.neg_apply, Int.sign_neg]; push_cast; rw [sub_neg_eq_add]; ring
  set A := ∑' k : ℤ, (Int.sign k : ℝ) * qk (x + k) with hA
  have h2 : HasSum (fun k : ℤ => (1 + (Int.sign k : ℝ)) * qk (x + k)) (1 + A) := by
    have := (hasSum_qk x).add hsgn.hasSum
    refine hs_congr this fun k => ?_
    ring
  -- only nonnegative translates contribute
  have hS : Summable fun n : ℕ => 1 / (x + (n : ℝ)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
        |>.mul_left (1 + 1 / x) |>.mul_left (1 + 1 / x))
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ (1 + 1 / x) * (x + n) := by
      have : (1 + 1 / x) * (x + n) = x + n + 1 + n / x := by field_simp; ring
      rw [this]; push_cast; have : 0 ≤ (n : ℝ) / x := by positivity
      linarith
    rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((1 + 1 / x) * (x + n)) ^ 2 := by gcongr
      _ = _ := by ring
  set R := ∑' n : ℕ, 1 / (x + (n : ℝ)) ^ 2 with hR
  have h4 : HasSum (fun n : ℕ => (1 + (Int.sign (n : ℤ) : ℝ)) * qk (x + ((n : ℤ) : ℝ)))
      (2 * σ * R - σ * (1 / x ^ 2)) := by
    have h5 : HasSum (fun n : ℕ => 2 * σ * (1 / (x + (n : ℝ)) ^ 2)
        - (if n = 0 then σ * (1 / x ^ 2) else 0)) (2 * σ * R - σ * (1 / x ^ 2)) :=
      (hS.hasSum.mul_left (2 * σ)).sub (hasSum_ite_eq 0 _)
    refine hs_congr h5 fun n => ?_
    rw [Int.cast_natCast, hq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; ring
    · rw [if_neg hn.ne', Int.sign_eq_one_of_pos (by exact_mod_cast hn)]; push_cast; ring
  have h6 : HasSum (fun n : ℕ => (1 + (Int.sign (-((n : ℤ) + 1)) : ℝ))
      * qk (x + ((-((n : ℤ) + 1) : ℤ) : ℝ))) 0 := by
    refine hs_congr hasSum_zero fun n => ?_
    rw [Int.sign_eq_neg_one_of_neg (by omega)]; push_cast; ring
  have h7 := h2.unique (HasSum.of_nat_of_neg_add_one h4 h6)
  -- the closed form of `bs`
  have h8 : bs x = 2 * R - 1 / x ^ 2 - 2 * (1 / x) := by
    have h9 : HasSum (fun n : ℕ => 1 / (x + (n : ℝ) + 1) ^ 2) (R - 1 / x ^ 2) := by
      have h10 := (hasSum_nat_add_iff' 1).2 hS.hasSum
      rw [← hR] at h10
      simpa [add_assoc] using h10
    have h11 := (hS.hasSum.add h9).sub ((hasSum_first hx).mul_left 2)
    have h12 : HasSum (fun j : ℕ => 1 / ((x + j) ^ 2 * (x + j + 1) ^ 2))
        (R + (R - 1 / x ^ 2) - 2 * (1 / x)) := by
      refine hs_congr h11 fun j => ?_
      have ha : 0 < x + (j : ℝ) := by positivity
      field_simp; ring
    rw [bs, h12.tsum_eq]; ring
  have h13 := hq 0
  simp only [Nat.cast_zero, add_zero] at h13
  unfold beu
  rw [h1, h13, h8]
  have h14 : A = 2 * σ * R - σ * (1 / x ^ 2) - 1 := by linarith
  rw [h14]
  field_simp
  ring

lemma sin_sq_le (x : ℝ) : (Real.sin (Real.pi * x) / Real.pi) ^ 2 ≤ x ^ 2 := by
  have h1 : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  rw [← sq_abs, abs_div, abs_of_pos Real.pi_pos, ← sq_abs x]
  have : |Real.sin (Real.pi * x)| / Real.pi ≤ |x| := by
    rw [div_le_iff₀ Real.pi_pos]; linarith
  gcongr

lemma sin_sq_le' (x : ℝ) : (Real.sin (Real.pi * x) / Real.pi) ^ 2 ≤ 1 := by
  rw [div_pow, div_le_one (by positivity)]
  nlinarith [Real.sin_sq_le_one (Real.pi * x), Real.pi_gt_three]

/-- The error on the right half-line. -/
lemma beu_error {x : ℝ} (hx : 0 < x) : 0 ≤ 1 - beu x ∧ 1 - beu x ≤ 4 / 3 ∧
    1 - beu x ≤ 1 / (3 * x ^ 3) := by
  have hb := bs_nonneg x
  have hs : 0 ≤ (Real.sin (Real.pi * x) / Real.pi) ^ 2 := sq_nonneg _
  have e : 1 - beu x = (Real.sin (Real.pi * x) / Real.pi) ^ 2 * bs x := by rw [beu_pos hx]; ring
  rw [e]
  refine ⟨mul_nonneg hs hb, ?_, ?_⟩
  · rw [bs_succ hx, mul_add]
    have h1 : (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / (x ^ 2 * (x + 1) ^ 2)) ≤ 1 := by
      calc _ ≤ x ^ 2 * (1 / (x ^ 2 * (x + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right (sin_sq_le x) (by positivity)
        _ = 1 / (x + 1) ^ 2 := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h2 : bs (x + 1) ≤ 1 / 3 := by
      refine (bs_le (by linarith)).trans ?_
      have : (1 : ℝ) ≤ (x + 1) ^ 3 := one_le_pow₀ (by linarith)
      gcongr; linarith
    have h3 : (Real.sin (Real.pi * x) / Real.pi) ^ 2 * bs (x + 1) ≤ 1 * (1 / 3) :=
      mul_le_mul (sin_sq_le' x) h2 (bs_nonneg _) zero_le_one
    linarith
  · calc _ ≤ 1 * bs x := by gcongr; exact sin_sq_le' x
      _ ≤ _ := by rw [one_mul]; exact bs_le hx

lemma beu_zero : beu 0 = 0 := by
  have h := beu_neg 0
  rw [neg_zero] at h; linarith

lemma abs_beu_le (x : ℝ) : |beu x| ≤ 1 := by
  have key : ∀ x, 0 < x → |beu x| ≤ 1 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := beu_error hx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases lt_trichotomy x 0 with h | h | h
  · have := key (-x) (by linarith)
    rwa [beu_neg, abs_neg] at this
  · rw [h, beu_zero]; simp
  · exact key x h

/-! ### The competitor and its cost -/

/-- Beurling's function in time units of Nyquist intervals. -/
noncomputable def comp (t : ℝ) : ℝ := beu (1 / 2 * t)

lemma comp_neg (t : ℝ) : comp (-t) = -comp t := by
  unfold comp; rw [← beu_neg]; congr 1; ring

lemma comp_right {t : ℝ} (ht : 0 < t) : 0 ≤ 1 - comp t ∧ 1 - comp t ≤ 4 / 3 ∧
    1 - comp t ≤ 8 / (3 * t ^ 3) := by
  obtain ⟨h1, h2, h3⟩ := beu_error (show 0 < 1 / 2 * t by linarith)
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  field_simp; ring

lemma comp_atTop : Tendsto comp atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => 1 - 3 / t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_id |>.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    have h2 := (comp_right ht0).2.2
    have h3 : 8 / (3 * t ^ 3) ≤ 3 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith [sq_nonneg (t - 1), mul_pos ht0 ht0]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    linarith [(comp_right ht).1]

lemma comp_transition : IsTransition comp where
  bernstein := by
    have h := beu_bernstein.comp_affine (show (0 : ℝ) ≤ 1 / 2 by norm_num) 0
    have e : 1 / 2 * (2 * Real.pi) = Real.pi := by ring
    rw [e] at h
    have e2 : comp = fun t => beu (1 / 2 * t + 0) := by funext t; rw [add_zero]; rfl
    rw [e2]; exact h
  bound t := abs_beu_le _
  atTop := comp_atTop
  atBot := by
    have h := (comp_atTop.comp tendsto_neg_atBot_atTop).neg
    refine h.congr fun t => ?_
    simp [comp_neg]

lemma comp_deficit_decay (t : ℝ) : (1 + t ^ 2) * |1 - comp t ^ 2| ≤ 16 := by
  rw [abs_of_nonneg (deficit_nonneg comp_transition.bound t)]
  have key : ∀ t, 0 < t → (1 + t ^ 2) * (1 - comp t ^ 2) ≤ 16 := fun t ht => by
    obtain ⟨h1, -, h3⟩ := comp_right ht
    have hb := abs_le.1 (comp_transition.bound t)
    have h4 : 1 - comp t ^ 2 ≤ 2 * (1 - comp t) := by nlinarith
    rcases le_total t 1 with h | h
    · have h5 : 1 - comp t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (comp t)]
      have h6 : 1 + t ^ 2 ≤ 2 := by nlinarith
      nlinarith [sq_nonneg t]
    · have h5 : 1 - comp t ^ 2 ≤ 16 / (3 * t ^ 3) := by
        refine h4.trans ?_
        have : 16 / (3 * t ^ 3) = 2 * (8 / (3 * t ^ 3)) := by ring
        rw [this]; linarith
      have h7 : (1 + t ^ 2) ≤ 2 * t ^ 3 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 h)]
      calc _ ≤ 2 * t ^ 3 * (16 / (3 * t ^ 3)) :=
            mul_le_mul h7 h5 (deficit_nonneg comp_transition.bound t) (by positivity)
        _ = 32 / 3 := by field_simp; norm_num
        _ ≤ 16 := by norm_num
  rcases lt_trichotomy t 0 with h | h | h
  · have := key (-t) (by linarith)
    rwa [comp_neg, neg_sq, neg_sq] at this
  · rw [h]; nlinarith [sq_nonneg (comp 0)]
  · exact key t h

lemma sin_half_sq (m : ℕ) : Real.sin (Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 = 1 := by
  have h := sin_shift_sq (1 / 2) m
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow] at h
  have e : Real.pi * ((m : ℝ) + 1 / 2) = Real.pi * (1 / 2 + ((m : ℤ) : ℝ)) := by push_cast; ring
  rw [e]; exact h

/-- Deficit at even samples. -/
lemma deficit_even (m : ℕ) : 1 - comp ((2 * m : ℕ) : ℝ) ^ 2 = if m = 0 then 1 else 0 := by
  have e : comp ((2 * m : ℕ) : ℝ) = beu m := by unfold comp; congr 1; push_cast; ring
  rw [e]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [beu_zero]
  · have h := sin_shift_sq 0 m
    rw [zero_add, mul_zero, Real.sin_zero, Int.cast_natCast] at h
    rw [if_neg hm.ne', beu_pos (by exact_mod_cast hm), div_pow, h]; simp

/-- Deficit at odd samples. -/
lemma deficit_odd (m : ℕ) : 1 - comp ((2 * m + 1 : ℕ) : ℝ) ^ 2
    = 2 * (bs (m + 1 / 2) / Real.pi ^ 2) - (bs (m + 1 / 2) / Real.pi ^ 2) ^ 2 := by
  have e : comp ((2 * m + 1 : ℕ) : ℝ) = beu (m + 1 / 2) := by unfold comp; congr 1; push_cast; ring
  rw [e, beu_pos (by positivity), div_pow, sin_half_sq]; ring

lemma pi_sq_gt : (9.869 : ℝ) < Real.pi ^ 2 := by
  have h := Real.pi_gt_d4
  nlinarith

/-- Sum of the deficits at the odd samples. -/
lemma sum_odd {f : ℕ → ℝ} (hf : f = fun m : ℕ => 1 - comp ((2 * m + 1 : ℕ) : ℝ) ^ 2)
    (hs : Summable f) : ∑' m, f m ≤ 0.3735 := by
  have hp := pi_sq_gt
  have hp0 : 0 < Real.pi ^ 2 := by positivity
  have hgen : ∀ m : ℕ, f m ≤ 2 / (3 * 9.869) * (1 / ((m : ℝ) + 1 / 2) ^ 3) := fun m => by
    rw [hf]; simp only; rw [deficit_odd]
    have h1 := bs_le (show (0 : ℝ) < (m : ℝ) + 1 / 2 by positivity)
    have h2 := bs_nonneg ((m : ℝ) + 1 / 2)
    have h3 : bs (m + 1 / 2) / Real.pi ^ 2 ≤ 1 / (3 * ((m : ℝ) + 1 / 2) ^ 3) / 9.869 := by gcongr
    have h4 : 2 / (3 * 9.869) * (1 / ((m : ℝ) + 1 / 2) ^ 3)
        = 2 * (1 / (3 * ((m : ℝ) + 1 / 2) ^ 3) / 9.869) := by field_simp
    rw [h4]
    nlinarith [sq_nonneg (bs (m + 1 / 2) / Real.pi ^ 2)]
  have h0 : f 0 ≤ 0.3442 := by
    rw [hf]; simp only; rw [deficit_odd]
    have h1 : bs (((0 : ℕ) : ℝ) + 1 / 2) ≤ 1.87655 := by
      rw [Nat.cast_zero, zero_add, bs_succ (by norm_num)]
      have := bs_le (show (0 : ℝ) < 1 / 2 + 1 by norm_num)
      norm_num at this ⊢; linarith
    have h2 := bs_nonneg (((0 : ℕ) : ℝ) + 1 / 2)
    have h3 : bs (((0 : ℕ) : ℝ) + 1 / 2) / Real.pi ^ 2 ≤ 0.19015 := by
      rw [div_le_iff₀ hp0]; nlinarith
    have h4 : 0 ≤ bs (((0 : ℕ) : ℝ) + 1 / 2) / Real.pi ^ 2 := by positivity
    nlinarith
  have h1 := hgen 1
  have h2 := hgen 2
  -- the tail telescopes
  have hT := telescope_hasSum (f := fun n : ℕ => 1 / (2 * ((n : ℝ) + 3) ^ 2))
    (by
      have h3 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 3) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _
          tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num)
      exact one_div_tendsto h3) fun n => by
      push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      gcongr; linarith
  have htail : ∑' m : ℕ, f (m + 3) ≤ 2 / (3 * 9.869) * (1 / 18) := by
    have h4 := hT.mul_left (2 / (3 * 9.869))
    have h5 : 2 / (3 * 9.869) * (1 / (2 * (((0 : ℕ) : ℝ) + 3) ^ 2)) = 2 / (3 * 9.869) * (1 / 18 : ℝ) := by
      norm_num
    rw [h5] at h4
    rw [← h4.tsum_eq]
    refine ((summable_nat_add_iff 3).2 hs).tsum_le_tsum (fun m => ?_) h4.summable
    refine (hgen (m + 3)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    push_cast
    set a := (m : ℝ) + 3 with ha
    have ha0 : 3 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have e1 : (m : ℝ) + 1 + 3 = a + 1 := by rw [ha]; ring
    rw [e1]
    have e2 : 1 / (2 * a ^ 2) - 1 / (2 * (a + 1) ^ 2) = (2 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 2) := by
      field_simp; ring
    rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg a, mul_pos (show 0 < a by linarith) (show 0 < a by linarith)]
  rw [← hs.sum_add_tsum_nat_add 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num at h1 h2 htail ⊢
  linarith

/-- **Upper bound on the transition cost.** -/
theorem transitionCost_lt : transitionCost < 7 / 4 := by
  have hT := comp_transition
  have hsum := hasSum_int_eq_integral (deficit_bernstein hT.bernstein Real.pi_pos.le le_rfl)
    comp_deficit_decay 0
  simp only [zero_add] at hsum
  have hcont := continuous_deficit hT.bernstein.continuous
  have hint : Integrable fun t => 1 - comp t ^ 2 := by
    refine (integrable_inv_one_add_sq.const_mul 16).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact comp_deficit_decay t
  have hle : transitionCost ≤ ∫ t, (1 - comp t ^ 2) :=
    csInf_le ⟨0, transitionCosts_nonneg⟩ ⟨comp, hT, hint, rfl⟩
  refine lt_of_le_of_lt hle ?_
  -- positive samples
  have hnat : Summable fun n : ℕ => 1 - comp (n : ℝ) ^ 2 := by
    have := hsum.summable.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
    simpa [Function.comp_def] using this
  have hev : Summable fun m : ℕ => 1 - comp ((2 * m : ℕ) : ℝ) ^ 2 :=
    hnat.comp_injective (i := fun m : ℕ => 2 * m) fun a b h => by simpa using h
  have hod : Summable fun m : ℕ => 1 - comp ((2 * m + 1 : ℕ) : ℝ) ^ 2 :=
    hnat.comp_injective (i := fun m : ℕ => 2 * m + 1) fun a b h => by simpa using h
  have h1 : ∑' n : ℕ, (1 - comp (n : ℝ) ^ 2) ≤ 1.3735 := by
    have h2 := tsum_even_add_odd (f := fun n : ℕ => 1 - comp (n : ℝ) ^ 2) hev hod
    rw [← h2]
    have h3 : ∑' m : ℕ, (1 - comp ((2 * m : ℕ) : ℝ) ^ 2) = 1 := by
      simp_rw [deficit_even]; exact tsum_ite_eq 0 _
    have h4 := sum_odd rfl hod
    rw [h3]; norm_num at h4 ⊢; linarith
  -- negative samples are the mirror image
  have h5 : HasSum (fun n : ℕ => 1 - comp ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2)
      (∑' n : ℕ, (1 - comp (n : ℝ) ^ 2) - 1) := by
    have h6 := (hasSum_nat_add_iff' 1).2 hnat.hasSum
    have h7 : ∑ i ∈ Finset.range 1, (1 - comp ((i : ℕ) : ℝ) ^ 2) = 1 := by
      simp [comp, beu_zero]
    rw [h7] at h6
    refine hs_congr h6 fun n => ?_
    have e : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, comp_neg, neg_sq]
  have h8 := hsum.unique (HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => 1 - comp (k : ℝ) ^ 2)
    (by simpa using hnat.hasSum) h5)
  rw [h8]
  norm_num at h1 ⊢
  linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
