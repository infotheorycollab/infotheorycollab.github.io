import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Factor

/-! # Lemma 2, eq. (13): the expansion of `Z_n` -/

open Filter Topology
open scoped BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Central binomial weights and their convolution -/

/-- `u_s = 4^{-s} C(2s,s)`. -/
noncomputable def uu (s : ℕ) : ℝ := ((2 * s).choose s : ℝ) / 4 ^ s

lemma uu_pos (s : ℕ) : 0 < uu s := by
  have : (0 : ℝ) < (2 * s).choose s := by exact_mod_cast Nat.choose_pos (by omega)
  unfold uu; positivity

lemma uu_zero : uu 0 = 1 := by simp [uu]

lemma uu_succ (s : ℕ) : ((s : ℝ) + 1) * uu (s + 1) = ((s : ℝ) + 1 / 2) * uu s := by
  have h := Nat.succ_mul_centralBinom_succ s
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((s : ℝ) + 1) * ((2 * (s + 1)).choose (s + 1) : ℝ) =
      2 * (2 * s + 1) * ((2 * s).choose s : ℝ) := by exact_mod_cast h
  unfold uu
  rw [mul_div_assoc', h', pow_succ]; field_simp; ring

lemma uu_conv (n : ℕ) : ∑ s ∈ Finset.range (n + 1), uu s * uu (n - s) = 1 := by
  have hsym : ∀ n : ℕ, ∑ s ∈ Finset.range (n + 1), (s : ℝ) * (uu s * uu (n - s)) =
      (n : ℝ) / 2 * ∑ s ∈ Finset.range (n + 1), uu s * uu (n - s) := by
    intro n
    have h := Finset.sum_range_reflect (fun s => (s : ℝ) * (uu s * uu (n - s))) (n + 1)
    have h2 : ∑ s ∈ Finset.range (n + 1), (((n + 1 - 1 - s : ℕ) : ℝ) *
        (uu (n + 1 - 1 - s) * uu (n - (n + 1 - 1 - s)))) =
        ∑ s ∈ Finset.range (n + 1), ((n : ℝ) - s) * (uu s * uu (n - s)) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
      rw [show n + 1 - 1 - s = n - s by omega, Nat.sub_sub_self hs', Nat.cast_sub hs']; ring
    rw [h2] at h
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    linarith
  induction n with
  | zero => simp [uu_zero]
  | succ n ih =>
    have h1 := hsym (n + 1)
    rw [Finset.sum_range_succ'] at h1
    have h2 : ∑ s ∈ Finset.range (n + 1), (((s + 1 : ℕ) : ℝ) * (uu (s + 1) * uu (n + 1 - (s + 1)))) =
        ∑ s ∈ Finset.range (n + 1), (s : ℝ) * (uu s * uu (n - s)) +
          1 / 2 * ∑ s ∈ Finset.range (n + 1), uu s * uu (n - s) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.add_sub_add_right]; push_cast
      linear_combination (uu (n - s)) * uu_succ s
    rw [h2, hsym n, ih] at h1
    push_cast at h1
    have h3 : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h3
    linarith

/-- `β = (2e)^{-1/2}`. -/
noncomputable def bet : ℝ := 1 / √(2 * Real.exp 1)

lemma bet_pos : 0 < bet := by unfold bet; positivity
lemma qq_eq (s : ℕ) : qq s = bet * uu s := rfl
lemma bet_sq : bet ^ 2 = 1 / (2 * Real.exp 1) := by
  unfold bet; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
lemma bet_le_one : bet ≤ 1 := by
  unfold bet; rw [div_le_one (by positivity), Real.one_le_sqrt]
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- `(πn)^{1/2} u_n` as an exponential of `ln(q_n/c_n)`. -/
lemma sqrt_mul_uu {j : ℕ} (hj : 1 ≤ j) : √(Real.pi * j) * uu j = qq j / cc j := by
  have h0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hpi := Real.pi_pos
  rw [qq_eq, bet, cc, show 2 * Real.pi * Real.exp 1 * j = (2 * Real.exp 1) * (Real.pi * j) by ring,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)]
  have hA : √(2 * Real.exp 1) ≠ 0 := by positivity
  rw [div_div_eq_mul_div, div_one]
  rw [one_div, mul_comm (√(2 * Real.exp 1))⁻¹, mul_assoc, ← mul_assoc _ (√(2 * Real.exp 1)),
    inv_mul_cancel₀ hA, one_mul, mul_comm]

lemma uu_upper {j : ℕ} (hj : 1 ≤ j) : √(Real.pi * j) * uu j ≤ 1 := by
  rw [sqrt_mul_uu hj, div_le_one (cc_pos hj)]; exact qq_le_cc hj

lemma uu_lower {j : ℕ} (hj : 1 ≤ j) : 1 - 1 / (j : ℝ) ≤ √(Real.pi * j) * uu j := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h0 : (0 : ℝ) < j := by linarith
  rw [sqrt_mul_uu hj]
  have h := (qq_bounds hj).1
  have h2 := Real.add_one_le_exp (Real.log (qq j / cc j))
  rw [Real.exp_log (div_pos (qq_pos j) (cc_pos hj))] at h2
  have h3 : 1 / (2880 * (j : ℝ) ^ 3) ≤ 1 / (2 * j) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [one_le_pow₀ (n := 2) h1]
  have h4 : -1 / (8 * (j : ℝ)) - 1 / (2 * j) = -(5 / 8 * (1 / (j : ℝ))) := by field_simp; norm_num
  have : 0 < 1 / (j : ℝ) := by positivity
  linarith

lemma uu_le (s : ℕ) : uu s ≤ 1 / √((s : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [uu_zero]
  · have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h := uu_upper hs
    have hpi := Real.pi_gt_three
    have h2 : √((s : ℝ) + 1) ≤ √(Real.pi * s) := Real.sqrt_le_sqrt (by nlinarith)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (uu_pos s).le).trans h

/-! ### Elementary sums -/

/-- `w_s = (s+1)^{-3/2}`. -/
noncomputable def ww (s : ℕ) : ℝ := 1 / (((s : ℝ) + 1) * √((s : ℝ) + 1))

lemma ww_pos (s : ℕ) : 0 < ww s := by unfold ww; positivity

lemma sum_inv_sqrt_le (N : ℕ) : ∑ s ∈ Finset.range N, 1 / √((s : ℝ) + 1) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]; push_cast
    have a : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    have b : 0 < √((N : ℝ) + 1) := by positivity
    have a2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    have b2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    have h : 1 / √((N : ℝ) + 1) ≤ 2 * (√((N : ℝ) + 1) - √(N : ℝ)) := by
      rw [div_le_iff₀ b]
      nlinarith [sq_nonneg (√((N : ℝ) + 1) - √(N : ℝ))]
    linarith

lemma ww_le_telescope {k : ℕ} (hk : 1 ≤ k) : ww k ≤ 2 / √(k : ℝ) - 2 / √((k : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have a : 0 < √(k : ℝ) := by positivity
  have b : 0 < √((k : ℝ) + 1) := by positivity
  have a2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k)
  have b2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
  have hab : √(k : ℝ) ≤ √((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  unfold ww
  set x := √(k : ℝ)
  set y := √((k : ℝ) + 1)
  rw [← b2, div_sub_div _ _ a.ne' b.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (y - x) * (y + x) = 1 := by nlinarith
  have hyx : 0 ≤ y - x := by linarith
  have key : x * y ≤ (y - x) * (2 * (y ^ 2 * y)) := by
    have h3 : x * y * ((y - x) * (y + x)) ≤ (y - x) * (2 * (y ^ 2 * y)) := by
      have h4 : x * y * (y + x) ≤ 2 * (y ^ 2 * y) := by
        nlinarith [mul_nonneg a.le b.le, mul_nonneg (mul_nonneg b.le b.le) hyx,
          mul_nonneg (mul_nonneg a.le b.le) hyx]
      nlinarith [mul_le_mul_of_nonneg_left h4 hyx]
    rwa [e, mul_one] at h3
  nlinarith

lemma sum_ww_shift_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∑ i ∈ Finset.range m, ww (i + N) ≤ 2 / √(N : ℝ) := by
  have h : ∑ i ∈ Finset.range m, ww (i + N) ≤ 2 / √(N : ℝ) - 2 / √((m + N : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := ww_le_telescope (k := m + N) (by omega)
      have e : ((m + N : ℕ) : ℝ) + 1 = ((m + 1 + N : ℕ) : ℝ) := by push_cast; ring
      rw [e] at this
      linarith
  have : 0 ≤ 2 / √((m + N : ℕ) : ℝ) := by positivity
  linarith

lemma summable_ww : Summable ww := by
  rw [← summable_nat_add_iff 1]
  exact summable_of_sum_range_le (fun _ => (ww_pos _).le) (sum_ww_shift_le le_rfl)

lemma tsum_ww_shift_le {N : ℕ} (hN : 1 ≤ N) : ∑' i, ww (i + N) ≤ 2 / √(N : ℝ) :=
  Real.tsum_le_of_sum_range_le (fun _ => (ww_pos _).le) (sum_ww_shift_le hN)

lemma tsum_ww_le : ∑' i, ww i ≤ 3 := by
  rw [summable_ww.tsum_eq_zero_add]
  have := tsum_ww_shift_le le_rfl
  have h0 : ww 0 = 1 := by simp [ww]
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at this
  rw [h0]; linarith

/-! ### The correction sequence `e_s = d_s - q_s` -/

/-- `e_s = d_s - q_s`. -/
noncomputable def ee (s : ℕ) : ℝ := dd s - qq s

lemma abs_ee_le (s : ℕ) : |ee s| ≤ ww s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : ww 0 = 1 := by simp [ww]
    have h1 : ee 0 = 1 - bet := by simp [ee, dd_zero, qq_eq, uu_zero]
    rw [h0, h1, abs_le]
    constructor <;> linarith [bet_pos, bet_le_one]
  · have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h0 : (0 : ℝ) < s := by linarith
    refine (abs_dd_sub_qq_le hs).trans ?_
    have hc := cc_le hs
    have hcp := cc_pos hs
    have a : cc s / (24 * s) + cc s / (85 * (s : ℝ) ^ 3) ≤ cc s * (1 / (2 * s)) := by
      have : 1 / (85 * (s : ℝ) ^ 3) ≤ 1 / (4 * s) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [one_le_pow₀ (n := 2) h1])
      have h3 : 1 / (24 * (s : ℝ)) ≤ 1 / (4 * s) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : 1 / (2 * (s : ℝ)) = 1 / (4 * s) + 1 / (4 * s) := by field_simp; norm_num
      calc cc s / (24 * s) + cc s / (85 * (s : ℝ) ^ 3)
          = cc s * (1 / (24 * (s : ℝ)) + 1 / (85 * (s : ℝ) ^ 3)) := by ring
        _ ≤ _ := by rw [h4]; gcongr
    refine a.trans ?_
    unfold ww
    calc cc s * (1 / (2 * s)) ≤ 1 / √((s : ℝ) + 1) * (1 / ((s : ℝ) + 1)) := by
          gcongr; linarith
      _ = _ := by field_simp

/-- **Lemma 2**: the series `∑ (d_s - q_s)` converges absolutely. -/
theorem summable_abs_ee : Summable fun s => |ee s| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) abs_ee_le summable_ww

lemma summable_ee : Summable ee := summable_abs_ee.of_abs

/-- `∑_s (d_s - q_s)`. -/
noncomputable def EE : ℝ := ∑' s, ee s

lemma abs_EE_le : |EE| ≤ 3 := by
  have h := summable_ee.norm
  have : ‖EE‖ ≤ ∑' s, ‖ee s‖ := norm_tsum_le_tsum_norm h
  rw [Real.norm_eq_abs] at this
  exact this.trans ((summable_abs_ee.tsum_le_tsum abs_ee_le summable_ww).trans tsum_ww_le)

/-! ### The two convolution estimates -/

lemma uu_far {n s : ℕ} (hn : 1 ≤ n) (hs : 2 * s ≤ n) :
    |√(Real.pi * n) * uu (n - s) - 1| ≤ 2 * ((s : ℝ) + 1) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : 1 ≤ n - s := by omega
  have hjc : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := Nat.cast_sub (by omega)
  have h2 : 2 * (s : ℝ) ≤ n := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hj0 : (0 : ℝ) < (n : ℝ) - s := by linarith
  have hpi := Real.pi_pos
  have a := uu_upper hj
  have b := uu_lower hj
  rw [hjc] at a b
  set θ := √(Real.pi * ((n : ℝ) - s)) * uu (n - s) with hθ
  have hθ0 : 0 ≤ θ := by have := uu_pos (n - s); positivity
  have e : √(Real.pi * n) * uu (n - s) = √((n : ℝ) / ((n : ℝ) - s)) * θ := by
    rw [hθ, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp
  have r1 : 1 ≤ (n : ℝ) / ((n : ℝ) - s) := by rw [le_div_iff₀ hj0]; linarith
  have r2 : 1 ≤ √((n : ℝ) / ((n : ℝ) - s)) := by rwa [Real.one_le_sqrt]
  have r3 : √((n : ℝ) / ((n : ℝ) - s)) ≤ (n : ℝ) / ((n : ℝ) - s) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have r4 : (n : ℝ) / ((n : ℝ) - s) ≤ 1 + 2 * s / n := by
    rw [div_le_iff₀ hj0]
    have : (1 + 2 * (s : ℝ) / n) * ((n : ℝ) - s) = n + s * (n - 2 * s) / n := by field_simp; ring
    rw [this]
    have : 0 ≤ s * ((n : ℝ) - 2 * s) / n := by
      apply div_nonneg (mul_nonneg hs0 (by linarith)) hn0.le
    linarith
  have r5 : 1 / ((n : ℝ) - s) ≤ 2 / n := by
    rw [div_le_div_iff₀ hj0 hn0]; linarith
  have r6 : 2 * ((s : ℝ) + 1) / n = 2 * s / n + 2 / n := by ring
  have r7 : 0 ≤ 2 / (n : ℝ) := by positivity
  have r8 : 0 ≤ 2 * (s : ℝ) / n := by positivity
  rw [e, abs_le, r6]
  constructor
  · nlinarith
  · nlinarith

lemma ww_far {n s : ℕ} (hn : 1 ≤ n) (hs : n ≤ 2 * (s + 1)) : ww s ≤ 3 / (n * √(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast hs
  have h3 : √(n : ℝ) ≤ 3 / 2 * √((s : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  unfold ww
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (n : ℝ) * √(n : ℝ) ≤ (2 * ((s : ℝ) + 1)) * (3 / 2 * √((s : ℝ) + 1)) := by gcongr
    _ = _ := by ring

lemma conv_one_a {n m : ℕ} (hn : 1 ≤ n) (hm : m = n / 2 + 1) :
    |∑ s ∈ Finset.range m, ee s * (√(Real.pi * n) * uu (n - s) - 1)| ≤ 6 / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := by positivity
  have hsq := Real.mul_self_sqrt hn0.le
  calc |∑ s ∈ Finset.range m, ee s * (√(Real.pi * n) * uu (n - s) - 1)|
      ≤ ∑ s ∈ Finset.range m, |ee s * (√(Real.pi * n) * uu (n - s) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range m, 2 / (n : ℝ) * (1 / √((s : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs2 : 2 * s ≤ n := by have := Finset.mem_range.1 hs; omega
        rw [abs_mul]
        calc |ee s| * |√(Real.pi * n) * uu (n - s) - 1| ≤ ww s * (2 * ((s : ℝ) + 1) / n) :=
              mul_le_mul (abs_ee_le s) (uu_far hn hs2) (abs_nonneg _) (ww_pos s).le
          _ = _ := by unfold ww; field_simp
    _ ≤ 2 / (n : ℝ) * (2 * √(m : ℝ)) := by
        rw [← Finset.mul_sum]; gcongr; exact sum_inv_sqrt_le m
    _ ≤ 2 / (n : ℝ) * (2 * (3 / 2 * √(n : ℝ))) := by
        gcongr
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hn0.le]
        have : (m : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : m ≤ 2 * n)
        nlinarith
    _ = 6 / √(n : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hn0.ne' hsn.ne']; linear_combination 6 * hsq

lemma conv_one_b {n m : ℕ} (hn : 1 ≤ n) (hm : m = n / 2 + 1) :
    |∑ s ∈ Finset.Ico m (n + 1), ee s * (√(Real.pi * n) * uu (n - s))| ≤
      18 / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := by positivity
  have hsq := Real.mul_self_sqrt hn0.le
  have hpi : √(Real.pi * n) ≤ 2 * √(n : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt; have := Real.pi_le_four; gcongr
  calc |∑ s ∈ Finset.Ico m (n + 1), ee s * (√(Real.pi * n) * uu (n - s))|
      ≤ ∑ s ∈ Finset.Ico m (n + 1), |ee s * (√(Real.pi * n) * uu (n - s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.Ico m (n + 1), 3 / (n * √(n : ℝ)) * (2 * √(n : ℝ)) * uu (n - s) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs1 := (Finset.mem_Ico.1 hs).1
        have hu := uu_pos (n - s)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(Real.pi * n) * uu (n - s)), ← mul_assoc]
        gcongr
        exact (abs_ee_le s).trans (ww_far hn (by omega))
    _ ≤ ∑ s ∈ Finset.range (n + 1), 3 / (n * √(n : ℝ)) * (2 * √(n : ℝ)) * uu (n - s) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs; exact Finset.mem_range.2 (Finset.mem_Ico.1 hs).2
        · intro s _ _; have := uu_pos (n - s); positivity
    _ = 6 / (n : ℝ) * ∑ s ∈ Finset.range (n + 1), uu s := by
        rw [← Finset.mul_sum, ← Finset.sum_range_reflect uu]
        congr 1
        · field_simp; norm_num
    _ ≤ 6 / (n : ℝ) * (2 * √((n + 1 : ℕ) : ℝ)) := by
        gcongr
        exact (Finset.sum_le_sum fun s _ => uu_le s).trans (sum_inv_sqrt_le (n + 1))
    _ ≤ 6 / (n : ℝ) * (2 * (3 / 2 * √(n : ℝ))) := by
        gcongr
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hn0.le]
        push_cast; nlinarith
    _ = 18 / √(n : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hn0.ne' hsn.ne']; linear_combination 18 * hsq

lemma conv_one_c {n m : ℕ} (hn : 1 ≤ n) (hm : m = n / 2 + 1) :
    |∑' i, ee (i + m)| ≤ 3 / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := by positivity
  have hsq := Real.mul_self_sqrt hn0.le
  have hs1 : Summable fun i => |ee (i + m)| := (summable_nat_add_iff m).2 summable_abs_ee
  have hs2 : Summable fun i => ww (i + m) := (summable_nat_add_iff m).2 summable_ww
  calc |∑' i, ee (i + m)| ≤ ∑' i, |ee (i + m)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => ee (i + m)) hs1
    _ ≤ ∑' i, ww (i + m) := hs1.tsum_le_tsum (fun i => abs_ee_le _) hs2
    _ ≤ 2 / √(m : ℝ) := tsum_ww_shift_le (by omega)
    _ ≤ 3 / √(n : ℝ) := by
        have hm2 : (n : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : n ≤ 2 * m)
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have : √(n : ℝ) ≤ 3 / 2 * √(m : ℝ) := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hm0.le]; nlinarith
        rw [div_le_div_iff₀ (by positivity) hsn]; linarith

lemma conv_one {n : ℕ} (hn : 1 ≤ n) :
    |√(Real.pi * n) * ∑ s ∈ Finset.range (n + 1), ee s * uu (n - s) - EE| ≤ 27 / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := by positivity
  have hsq := Real.mul_self_sqrt hn0.le
  set m := n / 2 + 1 with hm
  have hmn : m ≤ n + 1 := by omega
  have hsplit : √(Real.pi * n) * ∑ s ∈ Finset.range (n + 1), ee s * uu (n - s) - EE =
      ∑ s ∈ Finset.range m, ee s * (√(Real.pi * n) * uu (n - s) - 1) +
        ∑ s ∈ Finset.Ico m (n + 1), ee s * (√(Real.pi * n) * uu (n - s)) - ∑' i, ee (i + m) := by
    have h1 := summable_ee.sum_add_tsum_nat_add m
    have h2 := Finset.sum_range_add_sum_Ico (fun s => ee s * uu (n - s)) hmn
    unfold EE
    rw [← h1, ← h2, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have e : ∀ s, √(Real.pi * n) * (ee s * uu (n - s)) = ee s * (√(Real.pi * n) * uu (n - s)) :=
      fun s => by ring
    simp only [e]; ring
  have b1 := conv_one_a hn hm
  have b2 := conv_one_b hn hm
  have b3 := conv_one_c hn hm
  rw [hsplit]
  have e : 27 / √(n : ℝ) = 6 / √(n : ℝ) + 18 / √(n : ℝ) + 3 / √(n : ℝ) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)

lemma conv_two {n : ℕ} (hn : 1 ≤ n) :
    |∑ s ∈ Finset.range (n + 1), ee s * ee (n - s)| ≤ 18 / (n * √(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbd : ∑ s ∈ Finset.range (n + 1), ww s ≤ 3 :=
    (summable_ww.sum_le_tsum _ fun _ _ => (ww_pos _).le).trans tsum_ww_le
  calc |∑ s ∈ Finset.range (n + 1), ee s * ee (n - s)|
      ≤ ∑ s ∈ Finset.range (n + 1), |ee s * ee (n - s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range (n + 1), 3 / (n * √(n : ℝ)) * (ww s + ww (n - s)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs' : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
        rw [abs_mul]
        have a := ww_pos s
        have b := ww_pos (n - s)
        have h1 : |ee s| * |ee (n - s)| ≤ ww s * ww (n - s) :=
          mul_le_mul (abs_ee_le _) (abs_ee_le _) (abs_nonneg _) a.le
        have hc : 0 < 3 / (n * √(n : ℝ)) := by positivity
        rcases le_total s (n - s) with h | h
        · have := ww_far (s := n - s) hn (by omega)
          nlinarith [mul_le_mul_of_nonneg_left this a.le, mul_pos hc b]
        · have := ww_far (s := s) hn (by omega)
          nlinarith [mul_le_mul_of_nonneg_right this b.le, mul_pos hc a]
    _ = 3 / (n * √(n : ℝ)) * (2 * ∑ s ∈ Finset.range (n + 1), ww s) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have h := Finset.sum_range_reflect ww (n + 1)
        have h2 : ∑ s ∈ Finset.range (n + 1), ww (n - s) = ∑ s ∈ Finset.range (n + 1), ww s := by
          rw [← h]; rfl
        rw [h2]; ring
    _ ≤ 3 / (n * √(n : ℝ)) * (2 * 3) := by gcongr
    _ = _ := by ring

/-- **Lemma 2, eq. (13)**: `Z_n = √(nπ/(2e)) + 2 ∑_s (d_s - q_s) + O(n^{-1/2})`. -/
theorem ZZ_expansion : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |ZZ n - √(n * Real.pi / (2 * Real.exp 1)) - 2 * EE| ≤ C / √(n : ℝ) := by
  refine ⟨400, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hsn : 0 < √(n : ℝ) := by positivity
  have hsq := Real.mul_self_sqrt hn0.le
  have hs1 : 1 ≤ √(n : ℝ) := by rwa [Real.one_le_sqrt]
  set S1 := ∑ s ∈ Finset.range (n + 1), ee s * uu (n - s) with hS1
  set S2 := ∑ s ∈ Finset.range (n + 1), ee s * ee (n - s) with hS2
  have hZ : ZZ n = AA n * (bet ^ 2 + 2 * bet * S1 + S2) := by
    unfold ZZ
    have e1 : ∀ s ∈ Finset.range (n + 1), vv n s = AA n * (bet ^ 2 * (uu s * uu (n - s)) +
        bet * (ee s * uu (n - s)) + bet * (ee (n - s) * uu s) + ee s * ee (n - s)) := by
      intro s hs
      have hs' : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
      have a : dd s = bet * uu s + ee s := by unfold ee; rw [qq_eq]; ring
      have b : dd (n - s) = bet * uu (n - s) + ee (n - s) := by unfold ee; rw [qq_eq]; ring
      rw [vv_factor hs', a, b]; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ s ∈ Finset.range (n + 1), ee (n - s) * uu s = S1 := by
      rw [hS1, ← Finset.sum_range_reflect (fun s => ee s * uu (n - s))]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
      rw [show n + 1 - 1 - s = n - s by omega, Nat.sub_sub_self hs']
    rw [h3, uu_conv]; ring
  set X := √(2 * Real.pi * Real.exp 1 * n) with hX
  have hXpos : 0 < X := by positivity
  have hcX : cc n = 1 / X := rfl
  obtain ⟨η0, η1⟩ := AA_asymp hn
  rw [hcX] at η0 η1
  set η := AA n * (1 / X) - 1 with hη
  have hA : AA n = X * (1 + η) := by rw [hη]; field_simp; ring
  set M := √(n * Real.pi / (2 * Real.exp 1)) with hM
  have he := Real.exp_pos 1
  have hXb : X * bet ^ 2 = M := by
    rw [bet_sq, hX, hM, mul_one_div, div_eq_iff (by positivity)]
    have h2 : √((2 * Real.exp 1) ^ 2) = 2 * Real.exp 1 := Real.sqrt_sq (by positivity)
    calc √(2 * Real.pi * Real.exp 1 * n) =
        √(n * Real.pi / (2 * Real.exp 1) * (2 * Real.exp 1) ^ 2) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (by positivity), h2]
  have hXb2 : X * bet = √(Real.pi * n) := by
    rw [hX, bet, show 2 * Real.pi * Real.exp 1 * n = (2 * Real.exp 1) * (Real.pi * n) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)]
    have hA : √(2 * Real.exp 1) ≠ 0 := by positivity
    rw [mul_one_div, mul_div_cancel_left₀ _ hA]
  have hXle : X ≤ 5 * √(n : ℝ) := by
    rw [show (5 : ℝ) = √(25) by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have h1 := Real.pi_lt_d2
    have h2 := Real.exp_one_lt_d9
    have : 2 * Real.pi * Real.exp 1 ≤ 25 := by nlinarith
    gcongr
  have hMle : M ≤ √(n : ℝ) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    have h1 := Real.pi_le_four
    have h2 := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have c1 := conv_one hn
  rw [← hS1] at c1
  have c2 := conv_two hn
  rw [← hS2] at c2
  set δ1 := √(Real.pi * n) * S1 - EE with hδ1
  have hmain : ZZ n - M - 2 * EE = (2 * δ1 + X * S2) + η * (M + 2 * EE + 2 * δ1 + X * S2) := by
    rw [hZ, hA]
    have e : X * (1 + η) * (bet ^ 2 + 2 * bet * S1 + S2) =
        (1 + η) * (X * bet ^ 2 + 2 * (X * bet) * S1 + X * S2) := by ring
    rw [e, hXb, hXb2, hδ1]; ring
  have k1 : |2 * δ1 + X * S2| ≤ 144 / √(n : ℝ) := by
    have a1 : |X * S2| ≤ 90 / √(n : ℝ) := by
      rw [abs_mul, abs_of_pos hXpos]
      calc X * |S2| ≤ 5 * √(n : ℝ) * (18 / (n * √(n : ℝ))) := by gcongr
        _ = 90 / n := by field_simp; norm_num
        _ ≤ 90 / √(n : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) hsn; nlinarith
    have a2 : |2 * δ1| ≤ 54 / √(n : ℝ) := by
      rw [abs_mul, abs_two]
      calc 2 * |δ1| ≤ 2 * (27 / √(n : ℝ)) := by gcongr
        _ = _ := by ring
    calc _ ≤ |2 * δ1| + |X * S2| := abs_add_le _ _
      _ ≤ 54 / √(n : ℝ) + 90 / √(n : ℝ) := add_le_add a2 a1
      _ = _ := by ring
  have k2 : |M + 2 * EE + 2 * δ1 + X * S2| ≤ 151 * √(n : ℝ) := by
    have h1 : |2 * EE| ≤ 6 := by rw [abs_mul, abs_two]; linarith [abs_EE_le]
    have h2 : 144 / √(n : ℝ) ≤ 144 := div_le_self (by norm_num) hs1
    calc |M + 2 * EE + 2 * δ1 + X * S2| = |M + 2 * EE + (2 * δ1 + X * S2)| := by ring_nf
      _ ≤ |M| + |2 * EE| + |2 * δ1 + X * S2| := abs_add_three _ _ _
      _ ≤ √(n : ℝ) + 6 + 144 := by rw [abs_of_nonneg hM0]; linarith
      _ ≤ _ := by linarith
  have k3 : |η * (M + 2 * EE + 2 * δ1 + X * S2)| ≤ 151 / √(n : ℝ) := by
    rw [abs_mul, abs_of_nonneg η0]
    calc η * |M + 2 * EE + 2 * δ1 + X * S2| ≤ 1 / n * (151 * √(n : ℝ)) := by gcongr
      _ = 151 / √(n : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hn0.ne' hsn.ne']; nlinarith
  rw [hmain]
  calc _ ≤ |2 * δ1 + X * S2| + |η * (M + 2 * EE + 2 * δ1 + X * S2)| := abs_add_le _ _
    _ ≤ 144 / √(n : ℝ) + 151 / √(n : ℝ) := add_le_add k1 k3
    _ = 295 / √(n : ℝ) := by ring
    _ ≤ _ := by gcongr; norm_num

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
