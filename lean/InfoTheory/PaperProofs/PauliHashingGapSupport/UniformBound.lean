import InfoTheory.PaperProofs.PauliHashingGapSupport.ChainAndEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1: Uniform All-Orders Converse on the Pauli Hashing Gap

Formalizes Section III (`thm:bound`) of *"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Properties of `g(z) = z / (1 - e^{-z})` and `f(z) = 2 / (1 + e^{-z})`: monotonicity,
  1-Lipschitz continuity, `g(z) ≤ 1 + max z 0`, `f(z) ≤ g(z)`, `f(z) ≤ 2 min(1, e^z)`.
- Shift and multiplier estimates (eq. (6)) for both BB84 (`w = |k|`) and general Pauli noise
  (`w = 1`, arbitrary `u` including vanishing components) on `0 < q ≤ 10^{-3}`, with both
  `d = 4q + q^2` and `d = 4q(1 - min_k u_k) + q^2`.
- Three-regime pointwise comparison `2 C ≤ w d (y - Y_*)_+`.
- Dimension-independent column-norm summability and full Theorem 1 (`theorem1_local_bound`,
  `theorem1_block_bound`, `theorem1_capacity_bound`).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Properties of `gFn` and `fFn` -/

theorem gFn_zero : gFn 0 = 1 := by simp [gFn]

theorem gFn_pos (z : ℝ) : 0 < gFn z := by
  unfold gFn
  by_cases h : z = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hexp : 1 < Real.exp (-z) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have hexp : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hgt (by linarith)

theorem gFn_sub_neg (z : ℝ) : gFn z - gFn (-z) = z := by
  unfold gFn
  by_cases h : z = 0
  · subst h; simp
  · have h' : -z ≠ 0 := neg_ne_zero.mpr h
    simp only [h, h', ↓reduceIte, neg_neg]
    have h1 : 1 - Real.exp (-z) ≠ 0 := by
      intro heq
      have : Real.exp (-z) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact h (by linarith [Real.exp_injective this])
    have h2 : 1 - Real.exp z ≠ 0 := by
      intro heq
      have : Real.exp z = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact h (Real.exp_injective this)
    have hexp : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    have hpos : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have hsub : Real.exp z - 1 ≠ 0 := fun heq => h2 (by linarith)
    rw [hexp]
    have hrew : 1 - (Real.exp z)⁻¹ = (Real.exp z - 1) / Real.exp z := by field_simp [hpos]
    rw [hrew]
    field_simp [h2, hpos, hsub]
    ring

theorem gFn_ge_self (z : ℝ) : z ≤ gFn z := by
  have h1 := gFn_sub_neg z
  have h2 := gFn_pos (-z)
  linarith

theorem gFn_ge_one {z : ℝ} (hz : 0 ≤ z) : 1 ≤ gFn z := by
  by_cases h0 : z = 0
  · subst h0; simp [gFn]
  · have hpos : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
    unfold gFn
    simp only [h0, ↓reduceIte]
    have hden : 0 < 1 - Real.exp (-z) := by
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
      linarith
    rw [one_le_div hden]
    have h := Real.add_one_le_exp (-z)
    linarith

theorem gFn_neg_eq {z : ℝ} (hz : z < 0) :
    gFn z = (-z) / (Real.exp (-z) - 1) := by
  unfold gFn
  simp only [hz.ne, ↓reduceIte]
  rw [← neg_div_neg_eq]
  ring_nf

/-- Derivative-free monotonicity of `gFn`: `x ≤ y → gFn x ≤ gFn y`. -/
theorem gFn_mono : Monotone gFn := by
  -- Show gFn(x) ≤ gFn(y) for x < y via the mean value theorem on ℝ \ {0} and continuity at 0
  have hdiff_pos : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt gFn ((1 - Real.exp (-z) - z * Real.exp (-z)) / (1 - Real.exp (-z)) ^ 2) z := by
    intro z hz
    have hden : 1 - Real.exp (-z) ≠ 0 := by
      intro heq
      have : Real.exp (-z) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact hz (by linarith [Real.exp_injective this])
    have h1 : HasDerivAt (fun t => t / (1 - Real.exp (-t)))
        ((1 * (1 - Real.exp (-z)) - z * (-(Real.exp (-z) * (-1)))) / (1 - Real.exp (-z)) ^ 2) z := by
      have hd1 : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
      have hd2 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (-(Real.exp (-z) * (-1))) z :=
        ((hasDerivAt_id z).neg.exp).const_sub 1
      exact hd1.div hd2 hden
    have heq_nhds : gFn =ᶠ[nhds z] (fun t => t / (1 - Real.exp (-t))) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with t ht
      simp [gFn, ht]
    have h2 := h1.congr_of_eventuallyEq heq_nhds
    convert h2 using 1
    ring
  have hderiv_nonneg : ∀ z : ℝ, z ≠ 0 →
      0 ≤ (1 - Real.exp (-z) - z * Real.exp (-z)) / (1 - Real.exp (-z)) ^ 2 := by
    intro z _
    apply div_nonneg _ (sq_nonneg _)
    have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have h2 : (1 + z) * Real.exp (-z) ≤ Real.exp z * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  have hmono_pos : StrictMonoOn gFn (Set.Ioi 0) ∨ MonotoneOn gFn (Set.Ioi 0) := by
    right
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro z hz
      exact (hdiff_pos z (ne_of_gt hz)).continuousAt.continuousWithinAt
    · intro z hz
      exact (hdiff_pos z (ne_of_gt (by simpa [interior_Ioi] using hz))).differentiableAt.differentiableWithinAt
    · intro z hz
      have hzp : z ≠ 0 := ne_of_gt (by simpa [interior_Ioi] using hz)
      rw [(hdiff_pos z hzp).deriv]
      exact hderiv_nonneg z hzp
  have hmono_neg : MonotoneOn gFn (Set.Iio 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio 0)
    · intro z hz
      exact (hdiff_pos z (ne_of_lt hz)).continuousAt.continuousWithinAt
    · intro z hz
      exact (hdiff_pos z (ne_of_lt (by simpa [interior_Iio] using hz))).differentiableAt.differentiableWithinAt
    · intro z hz
      have hzn : z ≠ 0 := ne_of_lt (by simpa [interior_Iio] using hz)
      rw [(hdiff_pos z hzn).deriv]
      exact hderiv_nonneg z hzn
  have hmono_Ioi : MonotoneOn gFn (Set.Ioi 0) := by
    rcases hmono_pos with hs | hm
    · exact hs.monotoneOn
    · exact hm
  intro x y hxy
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · exact hmono_neg hxneg hyneg hxy
    · -- x < 0, y = 0: gFn x ≤ 1
      rw [gFn_zero, gFn_neg_eq hxneg]
      have hden : 0 < Real.exp (-x) - 1 := by
        have := Real.one_lt_exp_iff.mpr (neg_pos.mpr hxneg); linarith
      rw [div_le_one hden]
      linarith [Real.add_one_le_exp (-x)]
    · -- x < 0 < y: gFn x ≤ 1 ≤ gFn y
      have h1 : gFn x ≤ 1 := by
        rw [gFn_neg_eq hxneg]
        have hden : 0 < Real.exp (-x) - 1 := by
          have := Real.one_lt_exp_iff.mpr (neg_pos.mpr hxneg); linarith
        rw [div_le_one hden]; linarith [Real.add_one_le_exp (-x)]
      exact h1.trans (gFn_ge_one hypos.le)
  · rw [gFn_zero]; exact gFn_ge_one hxy
  · exact hmono_Ioi hxpos (lt_of_lt_of_le hxpos hxy) hxy

theorem gFn_lipschitz_one {x y : ℝ} (h : x ≤ y) : gFn y - gFn x ≤ y - x := by
  have h1 : gFn (-y) ≤ gFn (-x) := gFn_mono (neg_le_neg h)
  have h2 := gFn_sub_neg x
  have h3 := gFn_sub_neg y
  linarith

theorem gFn_le_one_add_pos (z : ℝ) : gFn z ≤ 1 + max z 0 := by
  by_cases hz : 0 ≤ z
  · have h := gFn_lipschitz_one hz
    rw [gFn_zero] at h
    rw [max_eq_left hz]
    linarith
  · have hzl : z ≤ 0 := le_of_not_ge hz
    have h := gFn_mono hzl
    rw [gFn_zero] at h
    rw [max_eq_right hzl]
    linarith

theorem fFn_pos (z : ℝ) : 0 < fFn z := by
  unfold fFn
  exact div_pos (by norm_num) (by linarith [Real.exp_pos (-z)])

theorem fFn_le_two (z : ℝ) : fFn z ≤ 2 := by
  unfold fFn
  have hpos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  rw [div_le_iff₀ hpos]
  linarith [Real.exp_pos (-z)]

theorem fFn_le_two_exp (z : ℝ) : fFn z ≤ 2 * Real.exp z := by
  unfold fFn
  have hpos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  rw [div_le_iff₀ hpos]
  have h1 : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos z, h1]

theorem fFn_le_gFn (z : ℝ) : fFn z ≤ gFn z := by
  -- Use φ(t) = t (1 + e^{-t}) - 2 (1 - e^{-t}), φ(0) = 0, φ'(t) = 1 - (1 + t) e^{-t} ≥ 0
  have hphi_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => s * (1 + Real.exp (-s)) - 2 * (1 - Real.exp (-s)))
        (1 - (1 + t) * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s * (1 + Real.exp (-s)))
        (1 * (1 + Real.exp (-t)) + t * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_id t).mul h1
    have h3 : HasDerivAt (fun s : ℝ => 2 * (1 - Real.exp (-s)))
        (2 * (-(Real.exp (-t) * (-1)))) t :=
      (((hasDerivAt_id t).neg.exp).const_sub 1).const_mul 2
    convert h2.sub h3 using 1
    ring
  have hphi_mono : Monotone (fun s => s * (1 + Real.exp (-s)) - 2 * (1 - Real.exp (-s))) := by
    apply monotone_of_deriv_nonneg
    · intro t; exact (hphi_deriv t).differentiableAt
    · intro t
      rw [(hphi_deriv t).deriv]
      have h1 : (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos (-t)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      linarith
  by_cases h0 : z = 0
  · subst h0; simp [fFn, gFn]; norm_num
  · unfold fFn gFn
    simp only [h0, ↓reduceIte]
    have hden1 : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hden2 : 1 - Real.exp (-z) < 0 := by
        have := Real.one_lt_exp_iff.mpr (neg_pos.mpr hlt); linarith
      have hphi := hphi_mono hlt.le
      simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero] at hphi
      -- Since 1 - e^{-z} < 0, dividing by (1 + e^{-z}) * (1 - e^{-z}) < 0 flips the sign
      rw [div_le_iff₀ hden1]
      have hmul : z / (1 - Real.exp (-z)) * (1 + Real.exp (-z)) * (1 - Real.exp (-z)) =
          z * (1 + Real.exp (-z)) := by field_simp [hden2.ne]
      nlinarith
    · have hden2 : 0 < 1 - Real.exp (-z) := by
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt); linarith
      have hphi := hphi_mono hgt.le
      simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero] at hphi
      rw [div_le_div_iff₀ hden1 hden2]
      linarith

/-! ### Elementary logarithmic & exponential constants on `0 < q ≤ 10^{-3}` -/

theorem log_two_lt_point_seven : Real.log 2 < 70 / 100 := by
  have := Real.log_two_lt_d9
  linarith

theorem log_999_gt_69_tenths : (69 / 10 : ℝ) < Real.log 999 := by
  have hlog2 := Real.log_two_gt_d9
  have h1 : Real.log (1024 / 999 : ℝ) ≤ 1024 / 999 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
    have : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h3 : Real.log (1024 / 999 : ℝ) = Real.log 1024 - Real.log 999 :=
    Real.log_div (by norm_num) (by norm_num)
  linarith

theorem exp_32_tenths_gt_24 : (24 : ℝ) < Real.exp (32 / 10 : ℝ) := by
  have h1 : ∑ i ∈ Finset.range 5, (8 / 10 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (8 / 10) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h2 : (222 / 100 : ℝ) < Real.exp (8 / 10) := by
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have h3 : Real.exp (32 / 10 : ℝ) = (Real.exp (8 / 10 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have hpow : (222 / 100 : ℝ) ^ 4 < (Real.exp (8 / 10 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  have hnum : (24 : ℝ) < (222 / 100 : ℝ) ^ 4 := by norm_num
  linarith

/-- Monotonicity of `x ↦ x * ln(c / x)` on `(0, c / e]`. -/
theorem mul_log_div_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ c / Real.exp 1) :
    x * Real.log (c / x) ≤ y * Real.log (c / y) := by
  have hderiv : ∀ t ∈ Set.Icc x y,
      HasDerivAt (fun s => s * Real.log (c / s)) (Real.log (c / t) - 1) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hx ht.1
    have h1 : HasDerivAt (fun s => Real.log c - Real.log s) (0 - t⁻¹) t :=
      (hasDerivAt_const t (Real.log c)).sub (Real.hasDerivAt_log htpos.ne')
    have h2 : HasDerivAt (fun s => s * (Real.log c - Real.log s))
        (1 * (Real.log c - Real.log t) + t * (0 - t⁻¹)) t :=
      (hasDerivAt_id t).mul h1
    have heq : (fun s => s * Real.log (c / s)) =ᶠ[nhds t] (fun s => s * (Real.log c - Real.log s)) := by
      filter_upwards [Ioi_mem_nhds htpos] with s hs
      rw [Real.log_div hc.ne' (Set.mem_Ioi.mp hs).ne']
    have h3 := h2.congr_of_eventuallyEq heq
    convert h3 using 1
    rw [Real.log_div hc.ne' htpos.ne']
    field_simp [htpos.ne']
    ring
  have hmono : MonotoneOn (fun s => s * Real.log (c / s)) (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc x y := interior_subset ht
      rw [(hderiv t ht').deriv]
      have htpos : 0 < t := lt_of_lt_of_le hx ht'.1
      have hct : Real.exp 1 ≤ c / t := by
        rw [le_div_iff₀ htpos]
        have := ht'.2.trans hy
        rw [le_div_iff₀ (Real.exp_pos 1)] at this
        linarith
      have hlog : 1 ≤ Real.log (c / t) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hct
      linarith
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

theorem four_q_log_inv_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) :
    4 * q * Real.log (1 / q) < 28 / 1000 := by
  have he : (1 / 1000 : ℝ) ≤ 1 / Real.exp 1 := by
    rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hm := mul_log_div_mono (c := 1) (by norm_num) hq0 hq1 he
  have hlog1000 : Real.log (1000 : ℝ) < 10 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlog2 := Real.log_two_lt_d9
  have h1 : (1 : ℝ) / (1 / 1000 : ℝ) = 1000 := by norm_num
  rw [h1] at hm
  nlinarith

theorem general_shift_excess_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) :
    q * (Real.log ((1 - q) / q) + Real.log (3 / q)) < 28 / 1000 := by
  have h1q : (1 - q) / q < 1 / q := div_lt_div_of_pos_right (by linarith) hq0
  have ha : Real.log ((1 - q) / q) < Real.log (1 / q) :=
    Real.log_lt_log (div_pos (by linarith) hq0) h1q
  have he1 : (1 / 1000 : ℝ) ≤ 1 / Real.exp 1 := by
    rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have he3 : (1 / 1000 : ℝ) ≤ 3 / Real.exp 1 := by
    rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hm1 := mul_log_div_mono (c := 1) (by norm_num) hq0 hq1 he1
  have hm3 := mul_log_div_mono (c := 3) (by norm_num) hq0 hq1 he3
  have hlog1000 : Real.log (1000 : ℝ) < 10 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlog3000 : Real.log (3000 : ℝ) < 12 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3000) (by norm_num : (3000 : ℝ) < (2 : ℝ) ^ (12 : ℕ))
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlog2 := Real.log_two_lt_d9
  have h1 : (1 : ℝ) / (1 / 1000 : ℝ) = 1000 := by norm_num
  have h3 : (3 : ℝ) / (1 / 1000 : ℝ) = 3000 := by norm_num
  rw [h1] at hm1
  rw [h3] at hm3
  nlinarith

/-! ### Pair weights and shift bounds (eq. (6)) for BB84 and General Pauli -/

/-- Environment pair weight `g_E(p, k, y) = ∑_{i : p_i p_{i+k} > 0} p_i g(y + ln(p_{i+k}/p_i))`. -/
def gEnv (p : Fin 4 → ℝ) (k : Fin 4) (y : ℝ) : ℝ :=
  ∑ i : Fin 4,
    if 0 < p i * p (pauliXor i k) then p i * gFn (y + Real.log (p (pauliXor i k) / p i)) else 0

/-- Environment pair weight `f_E(p, k, y) = ∑_{i : p_i p_{i+k} > 0} p_i f(y + ln(p_{i+k}/p_i))`. -/
def fEnv (p : Fin 4 → ℝ) (k : Fin 4) (y : ℝ) : ℝ :=
  ∑ i : Fin 4,
    if 0 < p i * p (pauliXor i k) then p i * fFn (y + Real.log (p (pauliXor i k) / p i)) else 0

theorem fEnv_le_gEnv {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin 4) (y : ℝ) :
    fEnv p k y ≤ gEnv p k y := by
  unfold fEnv gEnv
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (fFn_le_gFn _) (hp i)
  · exact le_rfl

theorem fEnv_le_two {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (k : Fin 4) (y : ℝ) :
    fEnv p k y ≤ 2 := by
  unfold fEnv
  calc ∑ i : Fin 4,
        (if 0 < p i * p (pauliXor i k) then p i * fFn (y + Real.log (p (pauliXor i k) / p i)) else 0)
      ≤ ∑ i : Fin 4, p i * 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (fFn_le_two _) (hp i)
        · linarith [hp i]
    _ = 2 * ∑ i : Fin 4, p i := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = 2 := by rw [hsum, mul_one]

/-- Shift bounds (eq. (6)) for BB84 noise (`w = |k| ∈ {1, 2}`). -/
theorem bb84_shift_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    (k : Fin 4) (hk : k ≠ 0) (y : ℝ) :
    let a := Real.log ((1 - q) / q)
    let w : ℝ := (pauliWeight k : ℝ)
    let bk := (1 - q ^ 2) * (pauliMultiplier (bb84Law q) k) ^ 2
    gEnv (bb84Law q) k y ≤ gFn (y - w * a) + 28 / 1000 ∧
    fEnv (bb84Law q) k y ≤ 2 * (Real.exp (y - w * a) + 2 / 1000) ∧
    991 / 1000 ≤ bk ∧
    1 - bk ≤ w * (4 * q + q ^ 2) := by
  intro a w bk
  have h1q : 0 < 1 - q := by linarith
  have ha_pos : 0 < a := Real.log_pos (by rw [one_lt_div hq0]; linarith)
  have h4q : 4 * q * Real.log (1 / q) < 28 / 1000 := four_q_log_inv_lt hq0 hq1
  have ha_lt : a < Real.log (1 / q) :=
    Real.log_lt_log (div_pos h1q hq0) (div_lt_div_of_pos_right (by linarith) hq0)
  have hlog_inv : Real.log (q / (1 - q)) = -a := by
    change Real.log (q / (1 - q)) = -Real.log ((1 - q) / q)
    rw [← Real.log_inv, inv_div]
  have hlog_sq_inv : Real.log (q ^ 2 / (1 - q) ^ 2) = -(2 * a) := by
    rw [← div_pow, Real.log_pow, hlog_inv]; push_cast; ring
  have hlog_sq : Real.log ((1 - q) ^ 2 / q ^ 2) = 2 * a := by
    rw [← div_pow, Real.log_pow]; push_cast; rfl
  have hsum_bb : (1 - q) ^ 2 + q * (1 - q) + q * (1 - q) + q ^ 2 = 1 := by ring
  have hpos_all : ∀ i j : Fin 4, 0 < bb84Law q i * bb84Law q (pauliXor i j) :=
    fun i j => mul_pos (bb84Law_pos hq0 (by linarith) i) (bb84Law_pos hq0 (by linarith) _)
  -- Rewrite gEnv and fEnv unconditionally for BB84 since all probabilities are positive
  have hgEnv_eq : ∀ j : Fin 4,
      gEnv (bb84Law q) j y =
        bb84Law q 0 * gFn (y + Real.log (bb84Law q (pauliXor 0 j) / bb84Law q 0)) +
        bb84Law q 1 * gFn (y + Real.log (bb84Law q (pauliXor 1 j) / bb84Law q 1)) +
        bb84Law q 2 * gFn (y + Real.log (bb84Law q (pauliXor 2 j) / bb84Law q 2)) +
        bb84Law q 3 * gFn (y + Real.log (bb84Law q (pauliXor 3 j) / bb84Law q 3)) := by
    intro j
    unfold gEnv
    rw [Fin.sum_univ_four, ite_eq_left (hpos_all 0 j), ite_eq_left (hpos_all 1 j),
      ite_eq_left (hpos_all 2 j), ite_eq_left (hpos_all 3 j)]
  have hfEnv_eq : ∀ j : Fin 4,
      fEnv (bb84Law q) j y =
        bb84Law q 0 * fFn (y + Real.log (bb84Law q (pauliXor 0 j) / bb84Law q 0)) +
        bb84Law q 1 * fFn (y + Real.log (bb84Law q (pauliXor 1 j) / bb84Law q 1)) +
        bb84Law q 2 * fFn (y + Real.log (bb84Law q (pauliXor 2 j) / bb84Law q 2)) +
        bb84Law q 3 * fFn (y + Real.log (bb84Law q (pauliXor 3 j) / bb84Law q 3)) := by
    intro j
    unfold fEnv
    rw [Fin.sum_univ_four, ite_eq_left (hpos_all 0 j), ite_eq_left (hpos_all 1 j),
      ite_eq_left (hpos_all 2 j), ite_eq_left (hpos_all 3 j)]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact absurd rfl hk
  · -- k = 1 (X), w = 1
    have hw : w = 1 := by simp [w, pauliWeight]
    have hmul : pauliMultiplier (bb84Law q) 1 = 1 - 2 * q := by
      rw [pauliMultiplier_bb84]; simp [pauliWeight]
    have h01 : bb84Law q (pauliXor 0 1) / bb84Law q 0 = q / (1 - q) := by
      change q * (1 - q) / (1 - q) ^ 2 = q / (1 - q); field_simp [h1q.ne']
    have h11 : bb84Law q (pauliXor 1 1) / bb84Law q 1 = (1 - q) / q := by
      change (1 - q) ^ 2 / (q * (1 - q)) = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    have h21 : bb84Law q (pauliXor 2 1) / bb84Law q 2 = q / (1 - q) := by
      change q ^ 2 / (q * (1 - q)) = q / (1 - q); field_simp [hq0.ne', h1q.ne']
    have h31 : bb84Law q (pauliXor 3 1) / bb84Law q 3 = (1 - q) / q := by
      change q * (1 - q) / q ^ 2 = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgEnv_eq 1, h01, h11, h21, h31, hlog_inv, hw, one_mul]
      have hya : y + -a = y - a := by ring
      rw [hya]
      have hlip : gFn (y + a) ≤ gFn (y - a) + 2 * a := by
        have := gFn_lipschitz_one (x := y - a) (y := y + a) (by linarith); linarith
      change (1 - q) ^ 2 * gFn (y - a) + q * (1 - q) * gFn (y + a) +
          q * (1 - q) * gFn (y - a) + q ^ 2 * gFn (y + a) ≤ _
      have hcomb : (1 - q) ^ 2 * gFn (y - a) + q * (1 - q) * gFn (y + a) +
          q * (1 - q) * gFn (y - a) + q ^ 2 * gFn (y + a) =
          (1 - q) * gFn (y - a) + q * gFn (y + a) := by ring
      rw [hcomb]
      have t1 := mul_le_mul_of_nonneg_left hlip hq0.le
      have t2 : 2 * q * a ≤ 2 * q * Real.log (1 / q) :=
        mul_le_mul_of_nonneg_left ha_lt.le (by linarith)
      have t3 : 0 ≤ 2 * q * Real.log (1 / q) :=
        mul_nonneg (by linarith) (Real.log_nonneg (by rw [one_le_div hq0]; linarith))
      linarith
    · rw [hfEnv_eq 1, h01, h11, h21, h31, hlog_inv, hw, one_mul]
      have hya : y + -a = y - a := by ring
      rw [hya]
      change (1 - q) ^ 2 * fFn (y - a) + q * (1 - q) * fFn (y + a) +
          q * (1 - q) * fFn (y - a) + q ^ 2 * fFn (y + a) ≤ _
      have hcomb : (1 - q) ^ 2 * fFn (y - a) + q * (1 - q) * fFn (y + a) +
          q * (1 - q) * fFn (y - a) + q ^ 2 * fFn (y + a) =
          (1 - q) * fFn (y - a) + q * fFn (y + a) := by ring
      rw [hcomb]
      have hf1 := fFn_le_two_exp (y - a)
      have hf2 := fFn_le_two (y + a)
      have hexp_nn : 0 ≤ Real.exp (y - a) := (Real.exp_pos _).le
      have t1 := mul_le_mul_of_nonneg_left hf1 h1q.le
      have t2 := mul_le_mul_of_nonneg_left hf2 hq0.le
      have t3 : (1 - q) * (2 * Real.exp (y - a)) ≤ 2 * Real.exp (y - a) := by
        have := mul_nonneg hq0.le (show 0 ≤ 2 * Real.exp (y - a) by linarith); linarith
      linarith
    · change 991 / 1000 ≤ (1 - q ^ 2) * (pauliMultiplier (bb84Law q) 1) ^ 2
      rw [hmul]
      have hq2 : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2
      have h12q : (998 / 1000 : ℝ) ^ 2 ≤ (1 - 2 * q) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hmul2 := mul_le_mul (show 1 - (1 / 1000 : ℝ) ^ 2 ≤ 1 - q ^ 2 by linarith) h12q
        (by norm_num) (by linarith)
      have hnum : (991 / 1000 : ℝ) ≤ (1 - (1 / 1000 : ℝ) ^ 2) * (998 / 1000 : ℝ) ^ 2 := by norm_num
      linarith
    · change 1 - (1 - q ^ 2) * (pauliMultiplier (bb84Law q) 1) ^ 2 ≤ w * (4 * q + q ^ 2)
      rw [hw, hmul]
      have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
      have hsq : 1 - 4 * q ≤ (1 - 2 * q) ^ 2 := by
        have : (1 - 2 * q) ^ 2 - (1 - 4 * q) = 4 * q ^ 2 := by ring
        linarith
      have h1q2_nn : 0 ≤ 1 - q ^ 2 := by
        have : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hsq h1q2_nn
      have hmul3 : 0 ≤ q ^ 2 * (4 * q) := mul_nonneg hq2_nn (by linarith)
      have hexp : 1 - (1 - q ^ 2) * (1 - 4 * q) = 4 * q + q ^ 2 - q ^ 2 * (4 * q) := by ring
      linarith
  · -- k = 2 (Z), w = 1
    have hw : w = 1 := by simp [w, pauliWeight]
    have hmul : pauliMultiplier (bb84Law q) 2 = 1 - 2 * q := by
      rw [pauliMultiplier_bb84]; simp [pauliWeight]
    have h02 : bb84Law q (pauliXor 0 2) / bb84Law q 0 = q / (1 - q) := by
      change q * (1 - q) / (1 - q) ^ 2 = q / (1 - q); field_simp [h1q.ne']
    have h12 : bb84Law q (pauliXor 1 2) / bb84Law q 1 = q / (1 - q) := by
      change q ^ 2 / (q * (1 - q)) = q / (1 - q); field_simp [hq0.ne', h1q.ne']
    have h22 : bb84Law q (pauliXor 2 2) / bb84Law q 2 = (1 - q) / q := by
      change (1 - q) ^ 2 / (q * (1 - q)) = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    have h32 : bb84Law q (pauliXor 3 2) / bb84Law q 3 = (1 - q) / q := by
      change q * (1 - q) / q ^ 2 = (1 - q) / q; field_simp [hq0.ne', h1q.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgEnv_eq 2, h02, h12, h22, h32, hlog_inv, hw, one_mul]
      have hya : y + -a = y - a := by ring
      rw [hya]
      have hlip : gFn (y + a) ≤ gFn (y - a) + 2 * a := by
        have := gFn_lipschitz_one (x := y - a) (y := y + a) (by linarith); linarith
      change (1 - q) ^ 2 * gFn (y - a) + q * (1 - q) * gFn (y - a) +
          q * (1 - q) * gFn (y + a) + q ^ 2 * gFn (y + a) ≤ _
      have hcomb : (1 - q) ^ 2 * gFn (y - a) + q * (1 - q) * gFn (y - a) +
          q * (1 - q) * gFn (y + a) + q ^ 2 * gFn (y + a) =
          (1 - q) * gFn (y - a) + q * gFn (y + a) := by ring
      rw [hcomb]
      have t1 := mul_le_mul_of_nonneg_left hlip hq0.le
      have t2 : 2 * q * a ≤ 2 * q * Real.log (1 / q) :=
        mul_le_mul_of_nonneg_left ha_lt.le (by linarith)
      have t3 : 0 ≤ 2 * q * Real.log (1 / q) :=
        mul_nonneg (by linarith) (Real.log_nonneg (by rw [one_le_div hq0]; linarith))
      linarith
    · rw [hfEnv_eq 2, h02, h12, h22, h32, hlog_inv, hw, one_mul]
      have hya : y + -a = y - a := by ring
      rw [hya]
      change (1 - q) ^ 2 * fFn (y - a) + q * (1 - q) * fFn (y - a) +
          q * (1 - q) * fFn (y + a) + q ^ 2 * fFn (y + a) ≤ _
      have hcomb : (1 - q) ^ 2 * fFn (y - a) + q * (1 - q) * fFn (y - a) +
          q * (1 - q) * fFn (y + a) + q ^ 2 * fFn (y + a) =
          (1 - q) * fFn (y - a) + q * fFn (y + a) := by ring
      rw [hcomb]
      have hf1 := fFn_le_two_exp (y - a)
      have hf2 := fFn_le_two (y + a)
      have hexp_nn : 0 ≤ Real.exp (y - a) := (Real.exp_pos _).le
      have t1 := mul_le_mul_of_nonneg_left hf1 h1q.le
      have t2 := mul_le_mul_of_nonneg_left hf2 hq0.le
      have t3 : (1 - q) * (2 * Real.exp (y - a)) ≤ 2 * Real.exp (y - a) := by
        have := mul_nonneg hq0.le (show 0 ≤ 2 * Real.exp (y - a) by linarith); linarith
      linarith
    · change 991 / 1000 ≤ (1 - q ^ 2) * (pauliMultiplier (bb84Law q) 2) ^ 2
      rw [hmul]
      have hq2 : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2
      have h12q : (998 / 1000 : ℝ) ^ 2 ≤ (1 - 2 * q) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hmul2 := mul_le_mul (show 1 - (1 / 1000 : ℝ) ^ 2 ≤ 1 - q ^ 2 by linarith) h12q
        (by norm_num) (by linarith)
      have hnum : (991 / 1000 : ℝ) ≤ (1 - (1 / 1000 : ℝ) ^ 2) * (998 / 1000 : ℝ) ^ 2 := by norm_num
      linarith
    · change 1 - (1 - q ^ 2) * (pauliMultiplier (bb84Law q) 2) ^ 2 ≤ w * (4 * q + q ^ 2)
      rw [hw, hmul]
      have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
      have hsq : 1 - 4 * q ≤ (1 - 2 * q) ^ 2 := by
        have : (1 - 2 * q) ^ 2 - (1 - 4 * q) = 4 * q ^ 2 := by ring
        linarith
      have h1q2_nn : 0 ≤ 1 - q ^ 2 := by
        have : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hsq h1q2_nn
      have hmul3 : 0 ≤ q ^ 2 * (4 * q) := mul_nonneg hq2_nn (by linarith)
      have hexp : 1 - (1 - q ^ 2) * (1 - 4 * q) = 4 * q + q ^ 2 - q ^ 2 * (4 * q) := by ring
      linarith
  · -- k = 3 (Y), w = 2
    have hw : w = 2 := by simp [w, pauliWeight]
    have hmul : pauliMultiplier (bb84Law q) 3 = (1 - 2 * q) ^ 2 := by
      rw [pauliMultiplier_bb84]; simp [pauliWeight]
    have h03 : Real.log (bb84Law q (pauliXor 0 3) / bb84Law q 0) = -(2 * a) := hlog_sq_inv
    have h13 : Real.log (bb84Law q (pauliXor 1 3) / bb84Law q 1) = 0 := by
      change Real.log (q * (1 - q) / (q * (1 - q))) = 0
      rw [div_self (mul_pos hq0 h1q).ne', Real.log_one]
    have h23 : Real.log (bb84Law q (pauliXor 2 3) / bb84Law q 2) = 0 := by
      change Real.log (q * (1 - q) / (q * (1 - q))) = 0
      rw [div_self (mul_pos hq0 h1q).ne', Real.log_one]
    have h33 : Real.log (bb84Law q (pauliXor 3 3) / bb84Law q 3) = 2 * a := hlog_sq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgEnv_eq 3, h03, h13, h23, h33, add_zero, hw]
      have hsub : y + -(2 * a) = y - 2 * a := by ring
      rw [hsub]
      have hlip1 : gFn y ≤ gFn (y - 2 * a) + 2 * a := by
        have := gFn_lipschitz_one (x := y - 2 * a) (y := y) (by linarith); linarith
      have hlip2 : gFn (y + 2 * a) ≤ gFn (y - 2 * a) + 4 * a := by
        have := gFn_lipschitz_one (x := y - 2 * a) (y := y + 2 * a) (by linarith); linarith
      change (1 - q) ^ 2 * gFn (y - 2 * a) + q * (1 - q) * gFn y +
          q * (1 - q) * gFn y + q ^ 2 * gFn (y + 2 * a) ≤ _
      have h1 : (1 - q) ^ 2 * gFn (y - 2 * a) + q * (1 - q) * gFn y +
          q * (1 - q) * gFn y + q ^ 2 * gFn (y + 2 * a) ≤
          ((1 - q) ^ 2 + q * (1 - q) + q * (1 - q) + q ^ 2) * gFn (y - 2 * a) +
          (4 * q * (1 - q) + 4 * q ^ 2) * a := by
        have hq1q : 0 ≤ q * (1 - q) := mul_nonneg hq0.le h1q.le
        have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
        have t1 := mul_le_mul_of_nonneg_left hlip1 hq1q
        have t2 := mul_le_mul_of_nonneg_left hlip2 hq2
        linarith
      have h2 : 4 * q * (1 - q) + 4 * q ^ 2 = 4 * q := by ring
      have h4qa : 4 * q * a ≤ 4 * q * Real.log (1 / q) :=
        mul_le_mul_of_nonneg_left ha_lt.le (by linarith)
      rw [hsum_bb, one_mul, h2] at h1
      linarith
    · rw [hfEnv_eq 3, h03, h13, h23, h33, add_zero, hw]
      have hsub : y + -(2 * a) = y - 2 * a := by ring
      rw [hsub]
      change (1 - q) ^ 2 * fFn (y - 2 * a) + q * (1 - q) * fFn y +
          q * (1 - q) * fFn y + q ^ 2 * fFn (y + 2 * a) ≤ _
      have hf0 := fFn_le_two_exp (y - 2 * a)
      have hf1 := fFn_le_two y
      have hf2 := fFn_le_two (y + 2 * a)
      have hexp_nn : 0 ≤ Real.exp (y - 2 * a) := (Real.exp_pos _).le
      have h1q_le1 : (1 - q) ^ 2 ≤ 1 := by
        have : 1 - (1 - q) ^ 2 = q * (2 - q) := by ring
        linarith [mul_nonneg hq0.le (show 0 ≤ 2 - q by linarith)]
      have hq1q_nn : 0 ≤ q * (1 - q) := mul_nonneg hq0.le h1q.le
      have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
      have t0 : (1 - q) ^ 2 * fFn (y - 2 * a) ≤ 2 * Real.exp (y - 2 * a) := by
        have s1 := mul_le_mul_of_nonneg_left hf0 (sq_nonneg (1 - q))
        have s2 := mul_le_mul_of_nonneg_right h1q_le1 (show 0 ≤ 2 * Real.exp (y - 2 * a) by linarith)
        linarith
      have t1 := mul_le_mul_of_nonneg_left hf1 hq1q_nn
      have t2 := mul_le_mul_of_nonneg_left hf2 hq2_nn
      have hprob : 2 * q * (1 - q) + q ^ 2 ≤ 2 / 1000 := by
        have : 2 * q * (1 - q) + q ^ 2 = 2 * q - q ^ 2 := by ring
        linarith [sq_nonneg q]
      linarith
    · change 991 / 1000 ≤ (1 - q ^ 2) * (pauliMultiplier (bb84Law q) 3) ^ 2
      rw [hmul]
      have h1 : (998 / 1000 : ℝ) ≤ 1 - 2 * q := by linarith
      have h2 : (998 / 1000 : ℝ) ^ 4 ≤ (1 - 2 * q) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) h1 4
      have h3 : 1 - (1 / 1000 : ℝ) ^ 2 ≤ 1 - q ^ 2 := by
        have : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2
        linarith
      have h4 : (991 / 1000 : ℝ) ≤ (1 - (1 / 1000 : ℝ) ^ 2) * (998 / 1000 : ℝ) ^ 4 := by norm_num
      have hpow : ((1 - 2 * q) ^ 2) ^ 2 = (1 - 2 * q) ^ 4 := by ring
      rw [hpow]
      have hmul2 : (1 - (1 / 1000 : ℝ) ^ 2) * (998 / 1000 : ℝ) ^ 4 ≤ (1 - q ^ 2) * (1 - 2 * q) ^ 4 :=
        mul_le_mul h3 h2 (by norm_num) (by linarith)
      linarith
    · change 1 - (1 - q ^ 2) * (pauliMultiplier (bb84Law q) 3) ^ 2 ≤ w * (4 * q + q ^ 2)
      rw [hw, hmul]
      have hsq : 1 - 4 * q ≤ (1 - 2 * q) ^ 2 := by
        have : (1 - 2 * q) ^ 2 - (1 - 4 * q) = 4 * q ^ 2 := by ring
        linarith [sq_nonneg q]
      have h4 : 1 - 8 * q ≤ (1 - 2 * q) ^ 4 := by
        have h1 : (1 - 4 * q) ^ 2 ≤ ((1 - 2 * q) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hsq 2
        have h2 : ((1 - 2 * q) ^ 2) ^ 2 = (1 - 2 * q) ^ 4 := by ring
        have h3 : (1 - 4 * q) ^ 2 - (1 - 8 * q) = 16 * q ^ 2 := by ring
        linarith [sq_nonneg q, h1, h2, h3]
      have hpow : ((1 - 2 * q) ^ 2) ^ 2 = (1 - 2 * q) ^ 4 := by ring
      rw [hpow]
      have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
      have h1q2_nn : 0 ≤ 1 - q ^ 2 := by
        have : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2
        linarith
      have hmul2 : (1 - q ^ 2) * (1 - 8 * q) ≤ (1 - q ^ 2) * (1 - 2 * q) ^ 4 :=
        mul_le_mul_of_nonneg_left h4 h1q2_nn
      have hmul3 : 0 ≤ q ^ 2 * (8 * q) := mul_nonneg hq2_nn (by linarith)
      have hexp : 1 - (1 - q ^ 2) * (1 - 8 * q) = 8 * q + q ^ 2 - q ^ 2 * (8 * q) := by ring
      linarith

/-- Shift bounds (eq. (6)) for general Pauli noise (`w = 1`, arbitrary `u` including zeros,
with `d_gen = 4 * q * (1 - u_min) + q ^ 2 ≤ 4 * q + q ^ 2`). -/
theorem genPauli_shift_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    (u : Fin 3 → ℝ) (hu_nn : ∀ j, 0 ≤ u j) (hu_sum : ∑ j : Fin 3, u j = 1)
    (k : Fin 3) (y : ℝ) :
    let p := genPauliLaw q u
    let a := Real.log ((1 - q) / q)
    let umin := min (u 0) (min (u 1) (u 2))
    let bk := (1 - q ^ 2) * (pauliMultiplier p k.succ) ^ 2
    gEnv p k.succ y ≤ gFn (y - a) + 28 / 1000 ∧
    fEnv p k.succ y ≤ 2 * (Real.exp (y - a) + 2 / 1000) ∧
    991 / 1000 ≤ bk ∧
    1 - bk ≤ 4 * q * (1 - umin) + q ^ 2 := by
  intro p a umin bk
  have h1q : 0 < 1 - q := by linarith
  have hp_nn : ∀ i : Fin 4, 0 ≤ p i := genPauliLaw_nonneg hq0.le (by linarith) hu_nn
  have hp_sum : ∑ i : Fin 4, p i = 1 := genPauliLaw_sum hu_sum
  have humin_le : umin ≤ u k := by
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hu_le1 : ∀ j : Fin 3, u j ≤ 1 := by
    intro j
    rw [Fin.sum_univ_three] at hu_sum
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      linarith [hu_nn 0, hu_nn 1, hu_nn 2]
  have hp_le1 : ∀ i : Fin 4, p i ≤ 1 := by
    intro i
    fin_cases i <;> simp only [p, genPauliLaw]
    · linarith
    · nlinarith [hu_le1 0]
    · nlinarith [hu_le1 1]
    · nlinarith [hu_le1 2]
  -- Bound ∑_{i ≠ 0} p_i * ln(1 / p_i) ≤ q * ln(3 / q) by Jensen on concave log
  have hnonid_ent :
      ∑ j : Fin 3, (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) ≤
        q * Real.log (3 / q) := by
    -- Equivalent to ∑_{j} u_j * (-ln u_j) ≤ ln 3 (since ∑ u_j = 1)
    have hlog_u : ∑ j : Fin 3, (if 0 < u j then u j * Real.log (3 * u j) else 0) ≥ 0 := by
      have hterm : ∀ j : Fin 3,
          (if 0 < u j then u j * Real.log (3 * u j) else 0) ≥ u j - 1 / 3 := by
        intro j
        by_cases hj : 0 < u j
        · simp only [hj, ↓reduceIte]
          have h1 : Real.log (1 / (3 * u j)) ≤ 1 / (3 * u j) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have h2 : Real.log (1 / (3 * u j)) = -Real.log (3 * u j) := by
            rw [one_div, Real.log_inv]
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_left h1 hj.le
          have h4 : u j * (1 / (3 * u j) - 1) = 1 / 3 - u j := by field_simp [hj.ne']
          linarith
        · simp only [hj, ↓reduceIte]
          have : u j = 0 := le_antisymm (not_lt.mp hj) (hu_nn j)
          linarith
      calc ∑ j : Fin 3, (if 0 < u j then u j * Real.log (3 * u j) else 0)
          ≥ ∑ j : Fin 3, (u j - 1 / 3) := Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j : Fin 3, u j) - 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]; norm_num
        _ = 0 := by rw [hu_sum, sub_self]
    have hrewrite :
        ∑ j : Fin 3, (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) =
        q * Real.log (3 / q) - q * ∑ j : Fin 3, (if 0 < u j then u j * Real.log (3 * u j) else 0) := by
      have hterm : ∀ j : Fin 3,
          (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) =
          q * u j * Real.log (3 / q) - q * (if 0 < u j then u j * Real.log (3 * u j) else 0) := by
        intro j
        have hpj : p j.succ = q * u j := by fin_cases j <;> rfl
        rw [hpj]
        by_cases hj : 0 < u j
        · have hqj : 0 < q * u j := mul_pos hq0 hj
          simp only [hqj, hj, ↓reduceIte]
          have hlog : Real.log (1 / (q * u j)) = Real.log (3 / q) - Real.log (3 * u j) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp [hq0.ne', hj.ne']
          rw [hlog]; ring
        · have hu0 : u j = 0 := le_antisymm (not_lt.mp hj) (hu_nn j)
          simp [hu0]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ j : Fin 3, q * u j * Real.log (3 / q) = q * Real.log (3 / q) := by
        have : ∑ j : Fin 3, q * u j * Real.log (3 / q) = (q * Real.log (3 / q)) * ∑ j : Fin 3, u j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hu_sum, mul_one]
      rw [h1]
    rw [hrewrite]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- gEnv ≤ gFn (y - a) + 0.028
    unfold gEnv
    rw [Fin.sum_univ_succ]
    -- i = 0 term: shift is ln(p_{k.succ} / (1-q)) = ln(q u_k / (1-q)) ≤ ln(q / (1-q)) = -a
    have h0_term :
        (if 0 < p 0 * p (pauliXor 0 k.succ) then
          p 0 * gFn (y + Real.log (p (pauliXor 0 k.succ) / p 0)) else 0) ≤
        p 0 * gFn (y - a) := by
      split_ifs with h0p
      · refine mul_le_mul_of_nonneg_left (gFn_mono ?_) (hp_nn 0)
        rw [pauliXor_zero_left]
        have hpk : p k.succ = q * u k := by fin_cases k <;> rfl
        have hpk_pos : 0 < p k.succ := by
          rw [pauliXor_zero_left] at h0p
          exact pos_of_mul_pos_right h0p (by change (0 : ℝ) ≤ 1 - q; linarith)
        have hle : p k.succ / p 0 ≤ q / (1 - q) := by
          rw [hpk]; change q * u k / (1 - q) ≤ q / (1 - q)
          exact div_le_div_of_nonneg_right (by nlinarith [hu_le1 k]) h1q.le
        have hlog : Real.log (p k.succ / p 0) ≤ -a := by
          have : -a = Real.log (q / (1 - q)) := by
            change -Real.log ((1 - q) / q) = _; rw [← Real.log_inv, inv_div]
          rw [this]
          exact Real.log_le_log (div_pos hpk_pos h1q) hle
        linarith
      · exact mul_nonneg (hp_nn 0) (gFn_pos _).le
    -- Non-identity terms j : Fin 3:
    have hrest :
        ∑ j : Fin 3,
          (if 0 < p j.succ * p (pauliXor j.succ k.succ) then
            p j.succ * gFn (y + Real.log (p (pauliXor j.succ k.succ) / p j.succ)) else 0) ≤
        (∑ j : Fin 3, p j.succ) * gFn (y - a) + q * a +
          ∑ j : Fin 3, (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) := by
      have hterm : ∀ j : Fin 3,
          (if 0 < p j.succ * p (pauliXor j.succ k.succ) then
            p j.succ * gFn (y + Real.log (p (pauliXor j.succ k.succ) / p j.succ)) else 0) ≤
          p j.succ * gFn (y - a) + p j.succ * a +
            (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) := by
        intro j
        split_ifs with hpj hposj
        · have hqpos : 0 < p (pauliXor j.succ k.succ) := pos_of_mul_pos_right hpj hposj.le
          have hlog_le : Real.log (p (pauliXor j.succ k.succ) / p j.succ) ≤ Real.log (1 / p j.succ) :=
            Real.log_le_log (div_pos hqpos hposj)
              (div_le_div_of_nonneg_right (hp_le1 _) hposj.le)
          have hlip : gFn (y + Real.log (p (pauliXor j.succ k.succ) / p j.succ)) ≤
              gFn (y - a) + a + Real.log (1 / p j.succ) := by
            by_cases hcmp : y - a ≤ y + Real.log (p (pauliXor j.succ k.succ) / p j.succ)
            · have := gFn_lipschitz_one hcmp
              linarith
            · have hcmp' : y + Real.log (p (pauliXor j.succ k.succ) / p j.succ) < y - a :=
                lt_of_not_ge hcmp
              have := gFn_mono hcmp'.le
              have ha_nn : 0 ≤ a := Real.log_nonneg (by rw [one_le_div hq0]; linarith)
              have hlog_nn : 0 ≤ Real.log (1 / p j.succ) :=
                Real.log_nonneg (by rw [one_le_div hposj]; exact hp_le1 _)
              linarith
          have := mul_le_mul_of_nonneg_left hlip hposj.le
          linarith
        · exact absurd (pos_of_mul_pos_left hpj (hp_nn _)) hposj
        · -- hpj false, hposj true (split_ifs introduces ¬0 < p j.succ * ... and 0 < p j.succ)
          rename_i hposj'
          have ha_nn : 0 ≤ a := Real.log_nonneg (by rw [one_le_div hq0]; linarith)
          have hlog_nn : 0 ≤ Real.log (1 / p j.succ) :=
            Real.log_nonneg (by rw [one_le_div hposj']; exact hp_le1 _)
          have h1 := mul_nonneg (hp_nn j.succ) (gFn_pos (y - a)).le
          have h2 := mul_nonneg (hp_nn j.succ) ha_nn
          have h3 := mul_nonneg (hp_nn j.succ) hlog_nn
          linarith
        · have ha_nn : 0 ≤ a := Real.log_nonneg (by rw [one_le_div hq0]; linarith)
          have h1 := mul_nonneg (hp_nn j.succ) (gFn_pos (y - a)).le
          have h2 := mul_nonneg (hp_nn j.succ) ha_nn
          linarith
      calc ∑ j : Fin 3, _
          ≤ ∑ j : Fin 3, (p j.succ * gFn (y - a) + p j.succ * a +
              (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j : Fin 3, p j.succ) * gFn (y - a) + (∑ j : Fin 3, p j.succ) * a +
              ∑ j : Fin 3, (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (∑ j : Fin 3, p j.succ) * gFn (y - a) + q * a +
              ∑ j : Fin 3, (if 0 < p j.succ then p j.succ * Real.log (1 / p j.succ) else 0) := by
            have hsum_nonid : ∑ j : Fin 3, p j.succ = q := by
              rw [Fin.sum_univ_three] at hu_sum ⊢
              change q * u 0 + q * u 1 + q * u 2 = q
              linear_combination q * hu_sum
            rw [hsum_nonid]
    have hsum_split : p 0 + ∑ j : Fin 3, p j.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact hp_sum
    have hcomb_g : p 0 * gFn (y - a) + (∑ j : Fin 3, p j.succ) * gFn (y - a) = gFn (y - a) := by
      rw [← add_mul, hsum_split, one_mul]
    have hgen := general_shift_excess_lt hq0 hq1
    have hqa : q * a + q * Real.log (3 / q) < 28 / 1000 := by
      change q * Real.log ((1 - q) / q) + q * Real.log (3 / q) < 28 / 1000; linarith
    linarith
  · -- fEnv ≤ 2 * (exp(y - a) + 0.002)
    unfold fEnv
    rw [Fin.sum_univ_succ]
    have h0_term :
        (if 0 < p 0 * p (pauliXor 0 k.succ) then
          p 0 * fFn (y + Real.log (p (pauliXor 0 k.succ) / p 0)) else 0) ≤
        2 * Real.exp (y - a) := by
      split_ifs with h0p
      · rw [pauliXor_zero_left] at h0p ⊢
        have hpk : p k.succ = q * u k := by fin_cases k <;> rfl
        have hpk_pos : 0 < p k.succ := pos_of_mul_pos_right h0p (by change (0 : ℝ) ≤ 1 - q; linarith)
        have hle : p k.succ / p 0 ≤ q / (1 - q) := by
          rw [hpk]; change q * u k / (1 - q) ≤ q / (1 - q)
          exact div_le_div_of_nonneg_right (by nlinarith [hu_le1 k]) h1q.le
        have hlog : Real.log (p k.succ / p 0) ≤ -a := by
          have : -a = Real.log (q / (1 - q)) := by
            change -Real.log ((1 - q) / q) = _; rw [← Real.log_inv, inv_div]
          rw [this]
          exact Real.log_le_log (div_pos hpk_pos h1q) hle
        have hf : fFn (y + Real.log (p k.succ / p 0)) ≤ 2 * Real.exp (y - a) :=
          (fFn_le_two_exp (y + Real.log (p k.succ / p 0))).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
        have hp0_le1 : p 0 ≤ 1 := by change 1 - q ≤ 1; linarith
        nlinarith [fFn_pos (y + Real.log (p k.succ / p 0)), Real.exp_pos (y - a)]
      · positivity
    have hrest :
        ∑ j : Fin 3,
          (if 0 < p j.succ * p (pauliXor j.succ k.succ) then
            p j.succ * fFn (y + Real.log (p (pauliXor j.succ k.succ) / p j.succ)) else 0) ≤
        2 * q := by
      calc ∑ j : Fin 3, _
          ≤ ∑ j : Fin 3, p j.succ * 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact mul_le_mul_of_nonneg_left (fFn_le_two _) (hp_nn j.succ)
            · linarith [hp_nn j.succ]
        _ = 2 * ∑ j : Fin 3, p j.succ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 2 * q := by
            have hsum_nonid : ∑ j : Fin 3, p j.succ = q := by
              rw [Fin.sum_univ_three] at hu_sum ⊢
              change q * u 0 + q * u 1 + q * u 2 = q
              linear_combination q * hu_sum
            rw [hsum_nonid]
    linarith
  · -- bk ≥ 0.991
    change 991 / 1000 ≤ (1 - q ^ 2) * (pauliMultiplier (genPauliLaw q u) k.succ) ^ 2
    rw [pauliMultiplier_gen]
    have h1 : 1 - 2 * q ≤ 1 - 2 * q * (1 - u k) := by nlinarith [hu_nn k]
    have hsq : (998 / 1000 : ℝ) ^ 2 ≤ (1 - 2 * q * (1 - u k)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hq2 : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  · -- 1 - bk ≤ 4 * q * (1 - umin) + q^2
    change 1 - (1 - q ^ 2) * (pauliMultiplier (genPauliLaw q u) k.succ) ^ 2 ≤
      4 * q * (1 - umin) + q ^ 2
    rw [pauliMultiplier_gen]
    have humin_nn : 0 ≤ umin := le_min (hu_nn 0) (le_min (hu_nn 1) (hu_nn 2))
    have humin_le1 : umin ≤ 1 := humin_le.trans (hu_le1 k)
    have h1 : 1 - 2 * q * (1 - umin) ≤ 1 - 2 * q * (1 - u k) := by nlinarith
    have h2 : 0 ≤ 1 - 2 * q * (1 - umin) := by nlinarith
    have hsq : (1 - 2 * q * (1 - umin)) ^ 2 ≤ (1 - 2 * q * (1 - u k)) ^ 2 :=
      pow_le_pow_left₀ h2 h1 2
    have hsq2 : 1 - 4 * q * (1 - umin) ≤ (1 - 2 * q * (1 - umin)) ^ 2 := by
      nlinarith [sq_nonneg (2 * q * (1 - umin))]
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    have h1q2_nn : 0 ≤ 1 - q ^ 2 := by nlinarith
    have hmul : (1 - q ^ 2) * (1 - 4 * q * (1 - umin)) ≤
        (1 - q ^ 2) * (1 - 2 * q * (1 - u k)) ^ 2 :=
      mul_le_mul_of_nonneg_left (hsq2.trans hsq) h1q2_nn
    nlinarith [mul_nonneg hq2_nn (show 0 ≤ 4 * q * (1 - umin) by nlinarith)]

/-! ### Three-regime pointwise comparison `2 C ≤ w d (y - Y_*)_+` -/

/-- The three-regime pointwise inequality from Section III:
for any `q ∈ (0, 10^{-3}]`, `w ≥ 1`, `d > 0`, `y ≥ 0`, and weights satisfying eq. (6),
`2 * (gE / 2 + 0.55 * fE - bk * (g(y) / 2 - 0.35 * f(y))) ≤ w * d * max (y - (a - 5) / d) 0`. -/
theorem three_regime_pointwise {q w d y gE fE bk : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    (hw : 1 ≤ w) (hd : 0 < d) (hy : 0 ≤ y)
    (hgE : gE ≤ gFn (y - w * Real.log ((1 - q) / q)) + 28 / 1000)
    (hfE_exp : fE ≤ 2 * (Real.exp (y - w * Real.log ((1 - q) / q)) + 2 / 1000))
    (hfE_le_gE : fE ≤ gE)
    (hfE_le_two : fE ≤ 2)
    (hbk_lo : 991 / 1000 ≤ bk)
    (hbk_le1 : bk ≤ 1)
    (hbk_hi : 1 - bk ≤ w * d) :
    let a := Real.log ((1 - q) / q)
    let Ystar := (a - 5) / d
    2 * (gE / 2 + 55 / 100 * fE - bk * (gFn y / 2 - 35 / 100 * fFn y)) ≤
      w * d * max (y - Ystar) 0 := by
  intro a Ystar
  have ha_gt : (69 / 10 : ℝ) < a := by
    have h999 : (999 : ℝ) ≤ (1 - q) / q := by
      rw [le_div_iff₀ hq0]; linarith
    exact lt_of_lt_of_le log_999_gt_69_tenths (Real.log_le_log (by norm_num) h999)
  have hwa_gt : (69 / 10 : ℝ) < w * a := by nlinarith
  have hrhs_nn : 0 ≤ w * d * max (y - Ystar) 0 :=
    mul_nonneg (mul_nonneg (by linarith) hd.le) (le_max_right _ _)
  by_cases h1 : y ≤ 37 / 10
  · -- Regime 1: 0 ≤ y ≤ 3.7
    have hdiff : (32 / 10 : ℝ) < w * a - y := by linarith
    have hexp : (24 : ℝ) < Real.exp (w * a - y) :=
      lt_trans exp_32_tenths_gt_24 (Real.exp_lt_exp.mpr hdiff)
    have hinv_exp : Real.exp (y - w * a) < 1 / 24 := by
      have : y - w * a = -(w * a - y) := by ring
      rw [this, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hg_neg : gFn (y - w * a) ≤ (32 / 10) / 23 := by
      have hmono : gFn (y - w * a) ≤ gFn (-(32 / 10)) := gFn_mono (by linarith)
      have hval : gFn (-(32 / 10)) = (32 / 10) / (Real.exp (32 / 10) - 1) := by
        rw [gFn_neg_eq (by norm_num)]; norm_num
      have hdiv : (32 / 10 : ℝ) / (Real.exp (32 / 10) - 1) ≤ (32 / 10) / 23 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [exp_32_tenths_gt_24])
      linarith
    have hsub_ge : (991 / 1000 : ℝ) * (15 / 100) ≤ bk * (gFn y / 2 - 35 / 100 * fFn y) := by
      have hfg := fFn_le_gFn y
      have hgy := gFn_ge_one hy
      have hpos_br : (15 / 100 : ℝ) ≤ gFn y / 2 - 35 / 100 * fFn y := by linarith
      nlinarith
    have hpos_le : gE / 2 + 55 / 100 * fE < (991 / 1000 : ℝ) * (15 / 100) := by
      have h1' : gE ≤ (32 / 10 : ℝ) / 23 + 28 / 1000 := by linarith
      have h2' : fE ≤ 2 * (1 / 24 + 2 / 1000) := by linarith
      linarith
    linarith
  · have h1gt : 37 / 10 < y := lt_of_not_ge h1
    by_cases h2 : y ≤ w * a
    · -- Regime 2: 3.7 < y ≤ w * a
      have hg_le : gFn (y - w * a) ≤ 1 := by
        have := gFn_mono (show y - w * a ≤ 0 by linarith)
        rwa [gFn_zero] at this
      have hge_le : gE ≤ 1028 / 1000 := by linarith
      have hgy : y ≤ gFn y := gFn_ge_self y
      have hfy : fFn y ≤ 2 := fFn_le_two y
      have hC_neg : gE / 2 + 55 / 100 * fE - bk * (gFn y / 2 - 35 / 100 * fFn y) ≤ 0 := by
        have hpos_t : gE / 2 + 55 / 100 * fE ≤ 105 / 100 * (1028 / 1000) := by linarith
        have hneg_t : (991 / 1000 : ℝ) * (37 / 20 - 70 / 100) ≤
            bk * (gFn y / 2 - 35 / 100 * fFn y) := by nlinarith
        linarith
      linarith
    · -- Regime 3: y > w * a
      have h2gt : w * a < y := lt_of_not_ge h2
      have hg_le : gFn (y - w * a) ≤ 1 + (y - w * a) := by
        have := gFn_le_one_add_pos (y - w * a)
        rwa [max_eq_left (by linarith)] at this
      have hgy : y ≤ gFn y := gFn_ge_self y
      have hfy : fFn y ≤ 2 := fFn_le_two y
      have hfy_pos : 0 ≤ fFn y := (fFn_pos y).le
      have h2C : 2 * (gE / 2 + 55 / 100 * fE - bk * (gFn y / 2 - 35 / 100 * fFn y)) ≤
          (1 - bk) * y - w * a + 1 + 28 / 1000 + 22 / 10 + 14 / 10 := by
        nlinarith
      have hY : w * d * (y - Ystar) = w * d * y - w * (a - 5) := by
        unfold Ystar; field_simp [hd.ne']
      have hle_max : y - Ystar ≤ max (y - Ystar) 0 := le_max_left _ _
      have hfinal : (1 - bk) * y - w * a + 1 + 28 / 1000 + 22 / 10 + 14 / 10 ≤ w * d * (y - Ystar) := by
        rw [hY]
        have h5 : (1 + 28 / 1000 + 22 / 10 + 14 / 10 : ℝ) ≤ 5 * w := by linarith
        nlinarith
      calc 2 * (gE / 2 + 55 / 100 * fE - bk * (gFn y / 2 - 35 / 100 * fFn y))
          ≤ w * d * (y - Ystar) := by linarith
        _ ≤ w * d * max (y - Ystar) 0 :=
            mul_le_mul_of_nonneg_left hle_max (mul_nonneg (by linarith) hd.le)

/-! ### Dimension-independent summability and Theorem 1 -/

/-- Key exponential-linear maximum: `e^{-y} max(y - Y_*, 0) ≤ e^{-1 - Y_*}`. -/
theorem exp_neg_mul_pos_sub_le (y Ystar : ℝ) :
    Real.exp (-y) * max (y - Ystar) 0 ≤ Real.exp (-1 - Ystar) := by
  by_cases h : y ≤ Ystar
  · rw [max_eq_right (by linarith), mul_zero]
    exact (Real.exp_pos _).le
  · have hgt : Ystar < y := lt_of_not_ge h
    rw [max_eq_left (by linarith)]
    have h1 : y - Ystar ≤ Real.exp (y - Ystar - 1) := by
      have := Real.add_one_le_exp (y - Ystar - 1)
      linarith
    have h2 : Real.exp (-y) * (y - Ystar) ≤ Real.exp (-y) * Real.exp (y - Ystar - 1) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have h3 : -y + (y - Ystar - 1) = -1 - Ystar := by ring
    rwa [h3] at h2

/-- Dimension-independent column-norm summation bound for a single Pauli mode `k`. -/
theorem mode_oriented_sum_le {m : ℕ} (s : Fin m → ℝ)
    (hs_pos : ∀ l, 0 < s l) (hs_sum : ∑ l : Fin m, s l = 1)
    (K : Matrix (Fin m) (Fin m) ℂ) (hK_col : ∀ l : Fin m, ∑ j : Fin m, Complex.normSq (K j l) ≤ 1)
    {w d Ystar : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (C : Fin m → Fin m → ℝ)
    (hC : ∀ j l, s j ≤ s l → C j l ≤ (w * d / 2) * max (Real.log (s l / s j) - Ystar) 0) :
    ∑ l : Fin m, ∑ j : Fin m,
      (if s j ≤ s l then s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K j l) * C j l
       else 0) ≤
      (w * d / 2) * Real.exp (-1 - Ystar) := by
  have hwd : 0 ≤ w * d / 2 := by positivity
  calc ∑ l : Fin m, ∑ j : Fin m,
        (if s j ≤ s l then s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K j l) * C j l
         else 0)
      ≤ ∑ l : Fin m, ∑ j : Fin m,
          s l * Complex.normSq (K j l) * ((w * d / 2) * Real.exp (-1 - Ystar)) := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
        have hsnn : 0 ≤ s l * Complex.normSq (K j l) :=
          mul_nonneg (hs_pos l).le (Complex.normSq_nonneg _)
        split_ifs with hjl
        · have h1 := hC j l hjl
          have h2 := exp_neg_mul_pos_sub_le (Real.log (s l / s j)) Ystar
          have hfac : 0 ≤ s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K j l) :=
            mul_nonneg (mul_nonneg (hs_pos l).le (Real.exp_pos _).le) (Complex.normSq_nonneg _)
          calc s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K j l) * C j l
              ≤ s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K j l) *
                  ((w * d / 2) * max (Real.log (s l / s j) - Ystar) 0) :=
                mul_le_mul_of_nonneg_left h1 hfac
            _ = s l * Complex.normSq (K j l) *
                  ((w * d / 2) * (Real.exp (-Real.log (s l / s j)) *
                    max (Real.log (s l / s j) - Ystar) 0)) := by ring
            _ ≤ s l * Complex.normSq (K j l) * ((w * d / 2) * Real.exp (-1 - Ystar)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hwd) hsnn
        · exact mul_nonneg hsnn (mul_nonneg hwd (Real.exp_pos _).le)
    _ = ((w * d / 2) * Real.exp (-1 - Ystar)) *
          ∑ l : Fin m, s l * (∑ j : Fin m, Complex.normSq (K j l)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ((w * d / 2) * Real.exp (-1 - Ystar)) * ∑ l : Fin m, s l * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hwd (Real.exp_pos _).le)
        refine Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hK_col l) (hs_pos l).le
    _ = (w * d / 2) * Real.exp (-1 - Ystar) := by
        simp [hs_sum]

/-- Theorem 1 upper-bound formula `U(q, d) = 4 d exp(-1 - (a - 5) / d)`. -/
def theorem1U (q d : ℝ) : ℝ :=
  4 * d * Real.exp (-1 - (Real.log ((1 - q) / q) - 5) / d)

theorem theorem1U_pos {q d : ℝ} (hd : 0 < d) : 0 < theorem1U q d := by
  unfold theorem1U; positivity

/-- **Theorem 1** (`thm:bound`, local inequality):
`D_E - (1 - q^2) * D_B ≤ theorem1U q d`. -/
theorem theorem1_local_bound {m : ℕ} {q d D_E D_B : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) (hd : 0 < d)
    (s : Fin m → ℝ) (hs_pos : ∀ l, 0 < s l) (hs_sum : ∑ l : Fin m, s l = 1)
    (K : Fin 3 → Matrix (Fin m) (Fin m) ℂ)
    (hK_col : ∀ k l, ∑ j : Fin m, Complex.normSq (K k j l) ≤ 1)
    (w : Fin 3 → ℝ) (hw_ge1 : ∀ k, 1 ≤ w k) (hw_sum : ∑ k : Fin 3, w k ≤ 4)
    (gE fE : Fin 3 → ℝ → ℝ) (bk : Fin 3 → ℝ)
    (hshift_g : ∀ k y, gE k y ≤ gFn (y - w k * Real.log ((1 - q) / q)) + 28 / 1000)
    (hshift_f : ∀ k y, fE k y ≤ 2 * (Real.exp (y - w k * Real.log ((1 - q) / q)) + 2 / 1000))
    (hf_le_g : ∀ k y, fE k y ≤ gE k y)
    (hf_le_two : ∀ k y, fE k y ≤ 2)
    (hbk_lo : ∀ k, 991 / 1000 ≤ bk k)
    (hbk_le1 : ∀ k, bk k ≤ 1)
    (hbk_hi : ∀ k, 1 - bk k ≤ w k * d)
    (hDE_DB_le : D_E - (1 - q ^ 2) * D_B ≤
      2 * ∑ k : Fin 3, ∑ l : Fin m, ∑ j : Fin m,
        if s j ≤ s l then
          s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K k j l) *
            (gE k (Real.log (s l / s j)) / 2 + 55 / 100 * fE k (Real.log (s l / s j)) -
              bk k * (gFn (Real.log (s l / s j)) / 2 - 35 / 100 * fFn (Real.log (s l / s j))))
        else 0) :
    D_E - (1 - q ^ 2) * D_B ≤ theorem1U q d := by
  let a := Real.log ((1 - q) / q)
  let Ystar := (a - 5) / d
  have hmode : ∀ k : Fin 3,
      ∑ l : Fin m, ∑ j : Fin m,
        (if s j ≤ s l then
          s l * Real.exp (-Real.log (s l / s j)) * Complex.normSq (K k j l) *
            (gE k (Real.log (s l / s j)) / 2 + 55 / 100 * fE k (Real.log (s l / s j)) -
              bk k * (gFn (Real.log (s l / s j)) / 2 - 35 / 100 * fFn (Real.log (s l / s j))))
         else 0) ≤
        (w k * d / 2) * Real.exp (-1 - Ystar) := by
    intro k
    refine mode_oriented_sum_le s hs_pos hs_sum (K k) (hK_col k) (by linarith [hw_ge1 k]) hd.le _ ?_
    intro j l hjl
    have hy : 0 ≤ Real.log (s l / s j) := Real.log_nonneg ((one_le_div (hs_pos j)).mpr hjl)
    have hpt := three_regime_pointwise hq0 hq1 (hw_ge1 k) hd hy
      (hshift_g k _) (hshift_f k _) (hf_le_g k _) (hf_le_two k _) (hbk_lo k) (hbk_le1 k) (hbk_hi k)
    linarith
  calc D_E - (1 - q ^ 2) * D_B
      ≤ 2 * ∑ k : Fin 3, ((w k * d / 2) * Real.exp (-1 - Ystar)) := by
        refine hDE_DB_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hmode k)
          (by norm_num))
    _ = (∑ k : Fin 3, w k) * d * Real.exp (-1 - Ystar) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 4 * d * Real.exp (-1 - Ystar) := by
        have hfac : 0 ≤ d * Real.exp (-1 - Ystar) := by positivity
        nlinarith
    _ = theorem1U q d := rfl

/-- **Theorem 1** (`thm:bound`, block inequality `G + q^2 L_B ≤ n U`):
Combines the local bound with Lemma 1 (`lemma1_telescoping`) at `γ = q^2`. -/
theorem theorem1_block_bound {n : ℕ} {q d G L_B : ℝ}
    (D_E D_B c : Fin n → ℝ)
    (htelescope : ∑ i : Fin n, (D_E i - D_B i) = G)
    (hLB_sum : ∑ i : Fin n, c i = L_B)
    (hdpi : ∀ i : Fin n, c i ≤ D_B i)
    (hlocal : ∀ i : Fin n, D_E i - (1 - q ^ 2) * D_B i ≤ theorem1U q d) :
    G + q ^ 2 * L_B ≤ (n : ℝ) * theorem1U q d := by
  refine lemma1_telescoping (sq_nonneg q) D_E D_B c htelescope hLB_sum hdpi ?_
  intro i
  have := hlocal i
  linarith

/-- **Theorem 1** (`thm:bound`, regularized capacity corollary `0 ≤ Q_n - R_hash ≤ Q - R_hash ≤ U`):
From `G ≤ n U` (using `L_B ≥ 0`) and `G(π^{⊗ n}) = 0`, we obtain `0 ≤ Q_n - R_hash ≤ Q - R_hash ≤ U`. -/
theorem theorem1_capacity_bound {U R_hash : ℝ} (Qn : ℕ → ℝ) (Q : ℝ)
    (hQn_ge : ∀ n, 0 < n → R_hash ≤ Qn n)
    (hQn_le : ∀ n, 0 < n → Qn n - R_hash ≤ U)
    (hQ_def : Q = sSup { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = Qn n })
    (n : ℕ) (hn : 0 < n) :
    0 ≤ Qn n - R_hash ∧ Qn n - R_hash ≤ Q - R_hash ∧ Q - R_hash ≤ U := by
  have hbdd : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Qn m } := by
    refine ⟨R_hash + U, ?_⟩
    rintro r ⟨m, hm, rfl⟩
    linarith [hQn_le m hm]
  have hne : ({ r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Qn m }).Nonempty :=
    ⟨Qn n, n, hn, rfl⟩
  have hQn_le_Q : Qn n ≤ Q := by
    rw [hQ_def]
    exact le_csSup hbdd ⟨n, hn, rfl⟩
  have hQ_le : Q ≤ R_hash + U := by
    rw [hQ_def]
    refine csSup_le hne ?_
    rintro r ⟨m, hm, rfl⟩
    linarith [hQn_le m hm]
  exact ⟨by linarith [hQn_ge n hn], by linarith, by linarith⟩

end

end InfoTheory.PaperProofs.PauliHashingGap
