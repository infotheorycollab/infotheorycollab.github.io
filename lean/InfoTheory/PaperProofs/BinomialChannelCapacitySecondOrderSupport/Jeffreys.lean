import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Kkt
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Partition
import Mathlib.Probability.Distributions.Beta

/-! # The Jeffreys mixture near an endpoint

The Jeffreys prior `Beta(1/2,1/2)` has the output `u_s u_{n-s}`. Its redundancy at `θ = x/n`, minus
`½ ln(nπ/(2e))`, converges to `J(x) = ∑_s k_s(x) ln(k_s(x)/q_s)`, uniformly on compact sets. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### The output of the Jeffreys prior -/

lemma Gamma_half (s : ℕ) : Real.Gamma ((s : ℝ) + 1 / 2) = (s ! : ℝ) * uu s * √Real.pi := by
  induction s with
  | zero => simp [uu_zero, Real.Gamma_one_half_eq, -one_div]
  | succ s ih =>
    have h1 : ((s + 1 : ℕ) : ℝ) + 1 / 2 = ((s : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have h2 := uu_succ s
    rw [h1, Real.Gamma_add_one (by positivity), ih, Nat.factorial_succ]
    push_cast
    linear_combination (-(s ! : ℝ) * √Real.pi) * h2

lemma integral_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : ∫ x, betaPDFReal α β x = 1 := by
  have h0 : ∀ x, 0 ≤ betaPDFReal α β x := fun x => by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 hα hβ).le
    · unfold betaPDFReal; rw [ite_eq_right h]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    (measurable_betaPDFReal α β).aestronglyMeasurable]
  have := lintegral_betaPDF_eq_one hα hβ
  unfold betaPDF at this
  rw [this]; simp

/-- The Jeffreys prior. -/
noncomputable def jeff : Measure ℝ := betaMeasure (1 / 2) (1 / 2)

/-- `W_n jeff (s) = u_s u_{n-s}`. -/
theorem out_jeff {n s : ℕ} (hs : s ≤ n) : out n jeff s = uu s * uu (n - s) := by
  set j := n - s with hj
  have ha : (0 : ℝ) < (s : ℝ) + 1 / 2 := by positivity
  have hb : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
  have hB := beta_pos ha hb
  have hB0 := beta_pos (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
  have e : ∀ p : ℝ, (betaPDF (1 / 2) (1 / 2) p).toReal • binW n p s =
      ((n.choose s : ℝ) * (beta (s + 1 / 2) (j + 1 / 2) / beta (1 / 2) (1 / 2))) *
        betaPDFReal (s + 1 / 2) (j + 1 / 2) p := by
    intro p
    unfold betaPDF
    by_cases h : 0 < p ∧ p < 1
    · have h1 : (0 : ℝ) < 1 - p := by linarith [h.2]
      rw [ENNReal.toReal_ofReal (betaPDFReal_pos h.1 h.2 (by norm_num) (by norm_num)).le]
      unfold betaPDFReal binW
      rw [ite_eq_left h, ite_eq_left h, ← hj, smul_eq_mul,
        show (s : ℝ) + 1 / 2 - 1 = (1 / 2 - 1) + (s : ℝ) by ring,
        show (j : ℝ) + 1 / 2 - 1 = (1 / 2 - 1) + (j : ℝ) by ring,
        Real.rpow_add_natCast h.1.ne', Real.rpow_add_natCast h1.ne']
      generalize beta ((s : ℝ) + 1 / 2) ((j : ℝ) + 1 / 2) = A at hB ⊢
      have hA := hB.ne'
      field_simp
    · have h0 : ∀ α β : ℝ, betaPDFReal α β p = 0 := fun α β => by unfold betaPDFReal; rw [ite_eq_right h]
      rw [h0, h0]; simp
  have hm : Measurable (betaPDF (1 / 2) (1 / 2)) := (measurable_betaPDFReal _ _).ennreal_ofReal
  unfold out jeff betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
  simp_rw [e]
  rw [integral_const_mul, integral_betaPDFReal ha hb, mul_one]
  unfold beta
  have h1 : (s : ℝ) + 1 / 2 + ((j : ℝ) + 1 / 2) = (n : ℝ) + 1 := by
    have : (s : ℝ) + j = n := by rw [hj]; exact_mod_cast Nat.add_sub_cancel' hs
    linarith
  rw [h1, Real.Gamma_nat_eq_factorial, Gamma_half, Gamma_half, Real.Gamma_one_half_eq,
    add_halves, Real.Gamma_one, div_one, Nat.cast_choose ℝ hs, ← hj]
  have hpi : √Real.pi ≠ 0 := by positivity
  field_simp

lemma jeff_isPrior : IsPrior jeff := by
  refine ⟨isProbabilityMeasureBeta (by norm_num) (by norm_num), ?_⟩
  unfold jeff betaMeasure
  rw [withDensity_apply _ measurableSet_Icc.compl]
  refine (setLIntegral_congr_fun measurableSet_Icc.compl fun x hx => ?_).trans lintegral_zero
  rcases le_or_gt x 0 with h | h
  · exact betaPDF_eq_zero_of_nonpos h
  · refine betaPDF_eq_zero_of_one_le (le_of_not_gt fun h1 => hx ⟨h.le, h1.le⟩)

/-! ### Coefficients -/

/-- The limit `J(x) = ∑_s k_s(x) ln(k_s(x)/q_s)`. -/
noncomputable def Jlim (x : ℝ) : ℝ := ∑' s, kk s x * Real.log (kk s x / qq s)

/-- `-ln s! - ln q_s`. -/
noncomputable def jL (s : ℕ) : ℝ := -Real.log (s ! : ℝ) - Real.log (qq s)

noncomputable def jn (n s : ℕ) : ℝ :=
  if 1 ≤ n then Real.log ((n.choose s : ℝ) / (n : ℝ) ^ s) - Real.log (uu s) -
    Real.log (√(Real.pi * n) * uu (n - s)) + 1 / 2 * Real.log (2 * Real.exp 1) else 0

lemma log_bet : Real.log bet = -(1 / 2 * Real.log (2 * Real.exp 1)) := by
  unfold bet; rw [one_div, Real.log_inv, Real.log_sqrt (by positivity)]; ring

lemma log_qq_uu (s : ℕ) : Real.log (qq s) = Real.log (uu s) - 1 / 2 * Real.log (2 * Real.exp 1) := by
  rw [qq_eq, Real.log_mul bet_pos.ne' (uu_pos s).ne', log_bet]; ring

lemma abs_log_uu_le (s : ℕ) : |Real.log (uu s)| ≤ 2 * ((s : ℝ) + 1) := by
  have h1 : uu s ≤ 1 := (uu_le s).trans (by
    rw [div_le_one (by positivity), Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) s])
  have h2 : ((4 : ℝ) ^ s)⁻¹ ≤ uu s := by
    unfold uu; rw [inv_eq_one_div]
    gcongr
    exact_mod_cast Nat.choose_pos (by omega : s ≤ 2 * s)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_inv, Real.log_pow] at h3
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have h5 := Real.log_nonpos (uu_pos s).le h1
  rw [abs_of_nonpos h5]
  have h6 : (s : ℝ) * Real.log 4 ≤ s * 2 := by gcongr
  linarith

lemma abs_log_far_le {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    |Real.log (√(Real.pi * n) * uu (n - s))| ≤ 2 * ((s : ℝ) + 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set j := n - s with hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hnj : (n : ℝ) = s + j := by rw [hj]; exact_mod_cast (Nat.add_sub_cancel' hs).symm
  have hpos : 0 < √(Real.pi * n) * uu j := mul_pos (by positivity) (uu_pos j)
  have hup : √(Real.pi * n) * uu j ≤ 2 * ((s : ℝ) + 1) := by
    calc √(Real.pi * n) * uu j ≤ √(Real.pi * n) * (1 / √((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (uu_le j) (by positivity)
      _ = √(Real.pi * n / (j + 1)) := by
          rw [mul_one_div, ← Real.sqrt_div (by positivity)]
      _ ≤ _ := by
          rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity), hnj]
          have h1 : (s : ℝ) + j ≤ (s + 1) * (j + 1) := by nlinarith
          calc Real.pi * ((s : ℝ) + j) ≤ 4 * ((s + 1) * (j + 1)) := by gcongr
            _ ≤ 4 * ((s + 1) ^ 2 * (j + 1)) := by
                have : (s : ℝ) + 1 ≤ (s + 1) ^ 2 := by nlinarith
                gcongr
            _ = _ := by ring
  have hlo : 1 / 2 ≤ √(Real.pi * n) * uu j := by
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · have h3 : 1 ≤ √(Real.pi * n) := by rw [Real.one_le_sqrt]; nlinarith
      have h4 : 1 / 2 ≤ uu j := by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num [uu]
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (uu_pos j).le]
    · have h3 : (2 : ℝ) ≤ j := by exact_mod_cast h2
      have h4 := uu_lower (j := j) (by omega)
      have h5 : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h3
      have h6 : √(Real.pi * j) ≤ √(Real.pi * n) := Real.sqrt_le_sqrt (by nlinarith)
      have h7 := mul_le_mul_of_nonneg_right h6 (uu_pos j).le
      linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.log_le_log (by norm_num) hlo
  rw [one_div, Real.log_inv] at h2
  rw [abs_le]
  constructor <;> linarith [Real.log_two_lt_d9]

lemma half_log_le : |1 / 2 * Real.log (2 * Real.exp 1)| ≤ 1 := by
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, abs_of_nonneg] <;>
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

lemma abs_jn_le (n s : ℕ) (hs : s ≤ n) : |jn n s| ≤ 8 * ((s : ℝ) + 1) ^ 2 := by
  unfold jn
  split_ifs with hn
  · have h1 := abs_log_choose_le hn hs
    have h2 := abs_log_uu_le s
    have h3 := abs_log_far_le hn hs
    have h4 := half_log_le
    have h5 : (s : ℝ) + 1 ≤ (s + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have h6 := one_le_sq s
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _).trans ?_
    linarith
  · rw [abs_zero]; positivity

lemma tendsto_jn (s : ℕ) : Tendsto (fun n => jn n s) atTop (𝓝 (jL s)) := by
  have hf : (0 : ℝ) < (s ! : ℝ) := by positivity
  have h1 : Tendsto (fun n : ℕ => (n.choose s : ℝ) / (n : ℝ) ^ s) atTop (𝓝 (1 / (s ! : ℝ))) := by
    have := tendsto_coN s 0
    simpa [coN, coL] using this
  have h2 : Tendsto (fun n : ℕ => √(Real.pi * n) * uu (n - s)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ((s : ℝ) + 1)))
    filter_upwards [eventually_ge_atTop (2 * s), eventually_ge_atTop 1] with n h3 h4
    exact uu_far h4 h3
  have h3 := (((h1.log (by positivity)).sub_const (Real.log (uu s))).sub
    (h2.log one_ne_zero)).add_const (1 / 2 * Real.log (2 * Real.exp 1))
  rw [Real.log_div one_ne_zero hf.ne', Real.log_one, sub_zero, zero_sub] at h3
  have e : jL s = -Real.log (s ! : ℝ) - Real.log (uu s) + 1 / 2 * Real.log (2 * Real.exp 1) := by
    unfold jL; rw [log_qq_uu]; ring
  rw [e]
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [jn, ite_eq_left hn]

lemma abs_jL_le (s : ℕ) : |jL s| ≤ 8 * ((s : ℝ) + 1) ^ 2 := by
  refine le_of_tendsto (tendsto_jn s).abs ?_
  filter_upwards [eventually_ge_atTop s] with n hn using abs_jn_le n s hn

/-! ### Closed forms -/

/-- `J(x) = x ln x - x - ∑_s k_s(x) (ln s! + ln q_s)`. -/
theorem Jlim_eq {x : ℝ} (hx : 0 ≤ x) :
    Jlim x = x * Real.log x - x + ∑' s, kk s x * jL s := by
  have s1 := summable_kk_mul abs_jL_le x
  have s3 := summable_kk_mul abs_natCast_le x
  have s4 := summable_kk_mul (b := fun _ => 1) (B := 1) (fun s => by simpa using one_le_sq s) x
  have e : ∀ s, kk s x * Real.log (kk s x / qq s) =
      Real.log x * (kk s x * (s : ℝ)) - x * (kk s x * 1) + kk s x * jL s := by
    intro s
    by_cases hk : kk s x = 0
    · simp [hk]
    have hp : x ^ s ≠ 0 := fun h => hk (by unfold kk; rw [h]; simp)
    rw [Real.log_div hk (qq_pos s).ne']
    have : Real.log (kk s x) = -x + s * Real.log x - Real.log (s ! : ℝ) := by
      unfold kk
      rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hp) (by positivity),
        Real.log_mul (Real.exp_ne_zero _) hp, Real.log_exp, Real.log_pow]
    rw [this]; unfold jL; ring
  unfold Jlim
  simp_rw [e]
  rw [((s3.mul_left _).sub (s4.mul_left _)).tsum_add s1, (s3.mul_left _).tsum_sub (s4.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_kk_mul_nat hx]
  simp only [mul_one, tsum_kk hx]; ring

/-- `J(0) = ½ ln(2e)`. -/
theorem Jlim_zero : Jlim 0 = 1 / 2 * Real.log (2 * Real.exp 1) := by
  unfold Jlim
  rw [tsum_eq_single 0 fun s hs => by simp [kk, hs]]
  rw [show kk 0 0 = 1 by simp [kk], Real.log_div one_ne_zero (qq_pos 0).ne', log_qq_uu, uu_zero]
  simp

lemma kl_jeff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h1 : x < n) :
    kl n (x / n) (out n jeff) - 1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1)) =
      x * Real.log x + ((n : ℝ) - x) * Real.log (1 - x / n) +
        ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * jn n s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < 1 - x / n := by rw [sub_pos, div_lt_one hn0]; exact h1
  have hlog : 1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1)) =
      Real.log √(Real.pi * n) - 1 / 2 * Real.log (2 * Real.exp 1) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity),
      mul_comm (n : ℝ)]; ring
  have hterm : ∀ s ∈ Finset.range (n + 1),
      binW n (x / n) s * Real.log (binW n (x / n) s / out n jeff s) =
        Real.log x * (binW n (x / n) s * s) +
          Real.log (1 - x / n) * (n * binW n (x / n) s - binW n (x / n) s * s) +
          (binW n (x / n) s * jn n s +
            1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1)) * binW n (x / n) s) := by
    intro s hs
    have hs' := mem_range_succ'.1 hs
    rw [out_jeff hs']
    by_cases hk : binW n (x / n) s = 0
    · simp [hk]
    have hxs : x ^ s ≠ 0 := fun h => hk (by unfold binW; rw [div_pow, h]; simp)
    have hc : (0 : ℝ) < (n.choose s : ℝ) / (n : ℝ) ^ s := by
      have : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs'
      positivity
    have e : binW n (x / n) s = (n.choose s : ℝ) / (n : ℝ) ^ s * x ^ s * (1 - x / n) ^ (n - s) := by
      unfold binW; rw [div_pow]; ring
    have hl : Real.log (binW n (x / n) s) = Real.log ((n.choose s : ℝ) / (n : ℝ) ^ s) +
        s * Real.log x + ((n : ℝ) - s) * Real.log (1 - x / n) := by
      rw [e, Real.log_mul (mul_ne_zero hc.ne' hxs) (by positivity), Real.log_mul hc.ne' hxs,
        Real.log_pow, Real.log_pow, Nat.cast_sub hs']
    rw [Real.log_div hk (mul_pos (uu_pos _) (uu_pos _)).ne', hl,
      Real.log_mul (uu_pos _).ne' (uu_pos _).ne', hlog]
    simp only [jn, ite_eq_left hn]
    rw [Real.log_mul (by positivity) (uu_pos _).ne']; ring
  have hm := binW_mean n (x / n)
  rw [mul_div_cancel₀ _ hn0.ne'] at hm
  unfold kl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hm, binW_sum]
  ring

/-- **The Jeffreys redundancy on the scale `1/n`.** -/
theorem jeffreys_boundary {X : ℝ} (hX : 0 ≤ X) :
    TendstoUniformlyOn
      (fun (n : ℕ) x => kl n (x / n) (out n jeff) -
        1 / 2 * Real.log (n * Real.pi / (2 * Real.exp 1))) Jlim atTop (Icc 0 X) := by
  obtain ⟨δ, hδ, hu⟩ := unif_series_real abs_jn_le abs_jL_le tendsto_jn hX
  have hlim : Tendsto (fun n : ℕ => 3 * X ^ 2 / (n : ℝ) + δ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (3 * X ^ 2)).add hδ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1,
    eventually_gt_atTop ⌈2 * X⌉₊] with n h1 h2 h3 x hx
  have h4 : 2 * X < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast h3)
  have hxn : x < n := by linarith [hx.1, hx.2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
  have hlogr : |-((n : ℝ) - x) * Real.log (1 - x / n) - x| ≤ 3 * X ^ 2 / n := by
    have h5 := log_part_le hX h2 h4.le (z := (x : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)
    have h6 : (0 : ℝ) ≤ 1 - x / n := by rw [sub_nonneg, div_le_one hn0]; exact hxn.le
    have e : -((n : ℂ) - (x : ℂ)) * Complex.log (1 - (x : ℂ) / n) - (x : ℂ) =
        ((-((n : ℝ) - x) * Real.log (1 - x / n) - x : ℝ) : ℂ) := by
      have : (1 : ℂ) - (x : ℂ) / n = ((1 - x / n : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_log h6]; push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at h5
  rw [kl_jeff h2 hxn, Jlim_eq hx.1, dist_comm, Real.dist_eq]
  refine lt_of_le_of_lt ?_ h1
  have h7 := hu n h2 x hx.1 hx.2
  calc _ = |(∑ s ∈ Finset.range (n + 1), binW n (x / n) s * jn n s - ∑' s, kk s x * jL s) -
        (-((n : ℝ) - x) * Real.log (1 - x / n) - x)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
