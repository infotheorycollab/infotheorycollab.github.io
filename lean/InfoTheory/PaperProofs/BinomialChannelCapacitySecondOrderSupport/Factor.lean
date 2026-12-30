import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Stirling

/-! # Lemma 2: factorization of the reference, two-sided bounds, and the pointwise limit -/

open Filter Topology
open scoped BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-- `A_n = n! exp((1+γ)n - h_n)`. -/
noncomputable def AA (n : ℕ) : ℝ :=
  (n ! : ℝ) * Real.exp ((1 + Real.eulerMascheroniConstant) * n - hh n)

lemma AA_pos (n : ℕ) : 0 < AA n := by unfold AA; positivity

lemma AA_mul_dd (n : ℕ) : AA n * dd n = 1 := by
  unfold AA dd
  have : (n ! : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc', mul_assoc, ← Real.exp_add, div_eq_one_iff_eq this]
  simp

lemma AA_eq (n : ℕ) : AA n = (dd n)⁻¹ := eq_inv_of_mul_eq_one_left (AA_mul_dd n)

/-- **Lemma 2, factorization**: `v_{n,s} = A_n d_s d_{n-s}`. -/
theorem vv_factor {n s : ℕ} (hs : s ≤ n) : vv n s = AA n * dd s * dd (n - s) := by
  unfold vv AA dd
  rw [Nat.cast_choose ℝ hs, Nat.cast_sub hs]
  have e : Real.exp (hh s + hh (n - s) - hh n) =
      Real.exp ((1 + Real.eulerMascheroniConstant) * n - hh n) *
        Real.exp (hh s - (1 + Real.eulerMascheroniConstant) * s) *
        Real.exp (hh (n - s) - (1 + Real.eulerMascheroniConstant) * ((n : ℝ) - s)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]; field_simp

/-! ### Elementary two-sided bounds for `d_s` -/

lemma exp_le_one_add_two_mul {x : ℝ} (h1 : x ≤ 1 / 2) (h0 : 0 ≤ x) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have he := Real.exp_pos x
  have h2 : (-x + 1) * Real.exp x ≤ 1 := by
    calc (-x + 1) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x := by gcongr
      _ = 1 := inv_mul_cancel₀ he.ne'
  nlinarith

lemma cc_le {s : ℕ} (hs : 1 ≤ s) : cc s ≤ 1 / √((s : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hpi := Real.pi_gt_three
  have he := Real.add_one_le_exp (1 : ℝ)
  unfold cc
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  have : 6 ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
  nlinarith

lemma le_cc {s : ℕ} (hs : 1 ≤ s) : 1 / (5 * √((s : ℝ) + 1)) ≤ cc s := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  unfold cc
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (5 : ℝ) = √(25) by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have : 2 * Real.pi * Real.exp 1 ≤ 25 := by nlinarith
  nlinarith

lemma dd_ge_cc {s : ℕ} (hs : 1 ≤ s) : 5 / 6 * cc s ≤ dd s := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h := (dd_bounds hs).1
  have h2 := Real.add_one_le_exp (Real.log (dd s / cc s))
  rw [Real.exp_log (div_pos (dd_pos s) (cc_pos hs))] at h2
  have h3 : -(1 / 6) ≤ -1 / (6 * (s : ℝ)) := by
    rw [neg_div, neg_le_neg_iff]; apply one_div_le_one_div_of_le <;> linarith
  rw [← le_div_iff₀ (cc_pos hs)]; linarith

/-- `d_s ≤ (s+1)^{-1/2}`. -/
lemma dd_le (s : ℕ) : dd s ≤ 1 / √((s : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [dd_zero]
  · exact (dd_le_cc hs).trans (cc_le hs)

/-- `d_s ≥ (s+1)^{-1/2}/10`. -/
lemma le_dd (s : ℕ) : 1 / (10 * √((s : ℝ) + 1)) ≤ dd s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [dd_zero]; norm_num
  · have h := le_cc hs
    have h2 := dd_ge_cc hs
    have : 1 / (10 * √((s : ℝ) + 1)) = 1 / 2 * (1 / (5 * √((s : ℝ) + 1))) := by field_simp; norm_num
    rw [this]; have := cc_pos hs; linarith

lemma dd_le_one (s : ℕ) : dd s ≤ 1 := (dd_le s).trans (by
  rw [div_le_one (by positivity)]; rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) s])

/-! ### Two-sided bounds for `v_{n,s}` -/

lemma vv_bounds_left {n s : ℕ} (hs : 2 * s ≤ n) :
    1 / (100 * √((s : ℝ) + 1)) ≤ vv n s ∧ vv n s ≤ 20 / √((s : ℝ) + 1) := by
  have hsn : s ≤ n := by omega
  have hc : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := Nat.cast_sub hsn
  have h2 : 2 * (s : ℝ) ≤ n := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have a1 := dd_le s
  have a2 := le_dd s
  have b1 := dd_le (n - s)
  have b2 := le_dd (n - s)
  have c1 := dd_le n
  have c2 := le_dd n
  rw [hc] at b1 b2
  have hd := dd_pos n
  have hd1 := dd_pos s
  have hd2 := dd_pos (n - s)
  have x1 : √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) - s + 1) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt; linarith
  have x2 : √((n : ℝ) - s + 1) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have p1 : 0 < √((s : ℝ) + 1) := by positivity
  have p2 : 0 < √((n : ℝ) - s + 1) := Real.sqrt_pos.2 (by linarith)
  have p3 : 0 < √((n : ℝ) + 1) := by positivity
  have i1 : (dd n)⁻¹ ≤ 10 * √((n : ℝ) + 1) := by
    rw [inv_le_comm₀ hd (by positivity)]; simpa using c2
  have i2 : √((n : ℝ) + 1) ≤ (dd n)⁻¹ := by
    rw [le_inv_comm₀ p3 hd]; simpa using c1
  rw [vv_factor hsn, AA_eq]
  constructor
  · calc 1 / (100 * √((s : ℝ) + 1))
        = √((n : ℝ) - s + 1) * (1 / (10 * √((s : ℝ) + 1))) * (1 / (10 * √((n : ℝ) - s + 1))) := by
          field_simp; norm_num
      _ ≤ (dd n)⁻¹ * dd s * dd (n - s) := by gcongr; exact x2.trans i2
  · calc (dd n)⁻¹ * dd s * dd (n - s)
        ≤ (10 * (2 * √((n : ℝ) - s + 1))) * (1 / √((s : ℝ) + 1)) * (1 / √((n : ℝ) - s + 1)) := by
          gcongr; exact i1.trans (by gcongr)
      _ = 20 / √((s : ℝ) + 1) := by field_simp; norm_num

/-- **Lemma 2**: `c (m+1)^{-1/2} ≤ v_{n,s} ≤ C (m+1)^{-1/2}` with `m = min(s, n-s)`; here
`c = 1/100` and `C = 20`. -/
theorem vv_bounds {n s : ℕ} (hs : s ≤ n) :
    1 / (100 * √(((min s (n - s) : ℕ) : ℝ) + 1)) ≤ vv n s ∧
      vv n s ≤ 20 / √(((min s (n - s) : ℕ) : ℝ) + 1) := by
  rcases le_total s (n - s) with h | h
  · rw [min_eq_left h]; exact vv_bounds_left (by omega)
  · rw [min_eq_right h, ← vv_symm hs]; exact vv_bounds_left (by omega)

lemma vv_le_twenty {n s : ℕ} (hs : s ≤ n) : vv n s ≤ 20 := by
  refine (vv_bounds hs).2.trans (div_le_self (by norm_num) ?_)
  rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) (min s (n - s))]

/-! ### Pointwise limit -/

lemma tendsto_dd_div_cc : Tendsto (fun s => dd s / cc s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℕ => Real.log (dd s / cc s)) atTop (𝓝 0) := by
    have a : Tendsto (fun s : ℕ => -1 / (6 * (s : ℝ))) atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (-1 / 6 : ℝ)
      exact this.congr fun s => by rw [div_div]
    have b : Tendsto (fun s : ℕ => -1 / (6 * (s : ℝ)) + 1 / (90 * (s : ℝ) ^ 3)) atTop (𝓝 0) := by
      have := a.add (tendsto_inv_pow (1 / 90) three_ne_zero)
      rw [add_zero] at this
      exact this.congr fun s => by rw [div_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs using (dd_bounds hs).1
    · filter_upwards [eventually_ge_atTop 1] with s hs using (dd_bounds hs).2
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact Real.exp_log (div_pos (dd_pos s) (cc_pos hs))

lemma tendsto_cc_ratio (s : ℕ) : Tendsto (fun n : ℕ => cc (n - s) / cc n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - s)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 - (s : ℝ) / n)) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)))
        (by norm_num)
    rw [sub_zero, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop s] with n hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le s).trans_lt hn
    have h3 : (s : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) - s ≠ 0 := by linarith
    field_simp
  have h2 := h1.sqrt
  rw [Real.sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop s] with n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le s).trans_lt hn
  have h3 : (s : ℝ) < n := by exact_mod_cast hn
  have h4 : (0 : ℝ) < (n : ℝ) - s := by linarith
  have hpi := Real.pi_pos
  unfold cc
  have e : 1 / √(2 * Real.pi * Real.exp 1 * ((n : ℝ) - s)) / (1 / √(2 * Real.pi * Real.exp 1 * n)) =
      √(2 * Real.pi * Real.exp 1 * n) / √(2 * Real.pi * Real.exp 1 * ((n : ℝ) - s)) := by
    have h5 : 0 < √(2 * Real.pi * Real.exp 1 * ((n : ℝ) - s)) := by positivity
    have h6 : 0 < √(2 * Real.pi * Real.exp 1 * n) := by positivity
    field_simp
  rw [Nat.cast_sub hn.le, e, ← Real.sqrt_div (by positivity)]
  congr 1; field_simp

/-- **Lemma 2**: `v_{n,s} → d_s` for fixed `s`. -/
theorem tendsto_vv (s : ℕ) : Tendsto (fun n => vv n s) atTop (𝓝 (dd s)) := by
  have h1 : Tendsto (fun n : ℕ => dd (n - s) / cc (n - s)) atTop (𝓝 1) :=
    tendsto_dd_div_cc.comp (tendsto_sub_atTop_nat s)
  have h2 := ((h1.mul (tendsto_cc_ratio s)).div tendsto_dd_div_cc one_ne_zero).const_mul (dd s)
  rw [one_mul, div_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop s] with n hn
  have a := cc_pos (s := n) (by omega)
  have b := cc_pos (s := n - s) (by omega)
  have c := dd_pos n
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [vv_factor hn.le, AA_eq]
  field_simp

lemma tendsto_vv_right (s : ℕ) : Tendsto (fun n => vv n (n - s)) atTop (𝓝 (dd s)) :=
  (tendsto_vv s).congr' ((eventually_ge_atTop s).mono fun _ hn => (vv_symm hn).symm)

/-- **Lemma 2**: `A_n = √(2πen) (1 + O(1/n))`. -/
theorem AA_asymp {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ AA n * cc n - 1 ∧ AA n * cc n - 1 ≤ 1 / n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := dd_pos n
  have hc := cc_pos hn
  have h := (dd_bounds hn).1
  have e : AA n * cc n = Real.exp (-Real.log (dd n / cc n)) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hd hc), AA_eq, inv_div]; field_simp
  have h0 : Real.log (dd n / cc n) ≤ 0 :=
    Real.log_nonpos (div_pos hd hc).le ((div_le_one hc).2 (dd_le_cc hn))
  have h2 : -Real.log (dd n / cc n) ≤ 1 / (6 * n) := by
    rw [neg_div] at h; linarith
  have h3 : 1 / (6 * (n : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 := exp_le_one_add_two_mul (h2.trans h3) (by linarith)
  have h5 := Real.add_one_le_exp (-Real.log (dd n / cc n))
  have h6 : 2 * (1 / (6 * (n : ℝ))) ≤ 1 / n := by
    rw [show 2 * (1 / (6 * (n : ℝ))) = 1 / 3 * (1 / n) by field_simp; norm_num]
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  rw [e]; constructor <;> linarith

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
