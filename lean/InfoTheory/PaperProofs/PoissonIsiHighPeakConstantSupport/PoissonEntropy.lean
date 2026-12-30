import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Poisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! An explicit lower bound for the entropy of a Poisson count, valid for every mean. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

private def dfun (z : ℝ) : ℝ := z * Real.log z - z + 1 - (z - 1) ^ 2 / 2 + (z - 1) ^ 3 / 6
private def efun (z : ℝ) : ℝ := Real.log z - (z - 1) + 3 * (z - 1) ^ 2
private def hfun (z : ℝ) : ℝ := Real.log z - (z - 1) + (z - 1) ^ 2 / 2

private lemma hasDerivAt_h {z : ℝ} (hz : 0 < z) :
    HasDerivAt hfun (z⁻¹ - 1 + (z - 1)) z := by
  have h1 := Real.hasDerivAt_log hz.ne'
  have h2 := (hasDerivAt_id z).sub_const 1
  have := (h1.sub h2).add ((h2.pow 2).div_const 2)
  refine this.congr_deriv ?_
  simp

private lemma hasDerivAt_e {z : ℝ} (hz : 0 < z) :
    HasDerivAt efun (z⁻¹ - 1 + 6 * (z - 1)) z := by
  have h1 := Real.hasDerivAt_log hz.ne'
  have h2 := (hasDerivAt_id z).sub_const 1
  have := (h1.sub h2).add ((h2.pow 2).const_mul 3)
  refine this.congr_deriv ?_
  simp; ring

private lemma hasDerivAt_d {z : ℝ} (hz : 0 < z) : HasDerivAt dfun (hfun z) z := by
  have h1 := Real.hasDerivAt_log hz.ne'
  have h2 := (hasDerivAt_id z).sub_const 1
  have := ((((hasDerivAt_id z).mul h1).sub (hasDerivAt_id z)).add_const 1).sub
    ((h2.pow 2).div_const 2)
  have := this.add ((h2.pow 3).div_const 6)
  refine this.congr_deriv ?_
  simp only [hfun, id]
  field_simp; simp; ring

private lemma h_mono : MonotoneOn hfun (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun z hz => (hasDerivAt_h hz).continuousAt.continuousWithinAt)
    (fun z hz => ((hasDerivAt_h (interior_subset hz)).differentiableAt).differentiableWithinAt)
    fun z hz => ?_
  have hz' : 0 < z := interior_subset hz
  rw [(hasDerivAt_h hz').deriv]
  have : z⁻¹ - 1 + (z - 1) = (z - 1) ^ 2 / z := by field_simp; ring
  rw [this]; positivity

private lemma d_anti : AntitoneOn dfun (Ioc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    (fun z hz => (hasDerivAt_d hz.1).continuousAt.continuousWithinAt)
    (fun z hz => ((hasDerivAt_d (interior_subset hz).1).differentiableAt).differentiableWithinAt)
    fun z hz => ?_
  have hz' := interior_subset hz
  rw [(hasDerivAt_d hz'.1).deriv]
  have := h_mono hz'.1 (show (0 : ℝ) < 1 by norm_num) hz'.2
  simpa [hfun] using this

private lemma d_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ dfun z := by
  have h1 : dfun 1 = 0 := by simp [dfun]
  rcases le_total z 1 with h | h
  · rw [← h1]; exact d_anti ⟨hz, h⟩ ⟨one_pos, le_rfl⟩ h
  · rw [← h1]
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hasDerivAt_d (one_pos.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((hasDerivAt_d (one_pos.trans_le
        (interior_subset hx))).differentiableAt).differentiableWithinAt)
      (fun x hx => ?_) self_mem_Ici h h
    have hx' : 1 ≤ x := interior_subset hx
    rw [(hasDerivAt_d (one_pos.trans_le hx')).deriv]
    have := h_mono (show (0 : ℝ) < 1 by norm_num) (one_pos.trans_le hx') hx'
    simpa [hfun] using this

private lemma d_quarter {z : ℝ} (hz : 0 < z) (hz4 : z ≤ 1 / 4) : 1 / 20 ≤ dfun z := by
  have h : dfun (1 / 4) ≤ dfun z := d_anti ⟨hz, by linarith⟩ ⟨by norm_num, by norm_num⟩ hz4
  refine le_trans ?_ h
  have e : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  unfold dfun; rw [e]; linarith

private lemma e_nonneg {z : ℝ} (hz : 1 / 4 ≤ z) : 0 ≤ efun z := by
  have h1 : efun 1 = 0 := by simp [efun]
  have hf : ∀ x : ℝ, 0 < x → x⁻¹ - 1 + 6 * (x - 1) = (x - 1) * (6 * x - 1) / x := by
    intro x hx; field_simp; ring
  rcases le_total z 1 with h | h
  · rw [← h1]
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 4) 1)
      (fun x hx => (hasDerivAt_e (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => ((hasDerivAt_e (by
        linarith [(interior_subset hx).1])).differentiableAt).differentiableWithinAt)
      (fun x hx => ?_) ⟨hz, h⟩ ⟨by norm_num, le_rfl⟩ h
    have hx' := interior_subset hx
    have hx0 : 0 < x := by linarith [hx'.1]
    rw [(hasDerivAt_e hx0).deriv, hf x hx0]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ?_) hx0.le
    · linarith [hx'.2]
    · linarith [hx'.1]
  · rw [← h1]
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hasDerivAt_e (one_pos.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((hasDerivAt_e (one_pos.trans_le
        (interior_subset hx))).differentiableAt).differentiableWithinAt)
      (fun x hx => ?_) self_mem_Ici h h
    have hx' : 1 ≤ x := interior_subset hx
    have hx0 : 0 < x := one_pos.trans_le hx'
    rw [(hasDerivAt_e hx0).deriv, hf x hx0]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hx0.le

private lemma log_le_sixteenth {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 16 + 4 * Real.log 2 - 1 := by
  have := Real.log_le_sub_one_of_pos (show 0 < t / 16 by positivity)
  rw [Real.log_div ht.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
  push_cast at this; linarith

/-- Quartic-free minorant of the information density of a Poisson count. -/
private lemma neg_log_mass_ge {m : ℝ} (hm : 0 < m) (y : ℕ) :
    1 / 2 * Real.log (2 * Real.pi * m) + m * ((((y : ℝ) / m) - 1) ^ 2 / 2 -
        (((y : ℝ) / m) - 1) ^ 3 / 6)
      + 1 / 2 * ((((y : ℝ) / m) - 1) - 3 * (((y : ℝ) / m) - 1) ^ 2) ≤
      -Real.log ((Po m).real {y}) := by
  have hl2 := Real.log_two_lt_d9
  have hpi0 := Real.pi_pos
  rw [po_real_singleton hm.le]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have h1 := log_le_sixteenth (show 0 < 2 * Real.pi * m by positivity)
    have h2 : 2 * Real.pi * m ≤ 6.3 * m := by nlinarith [Real.pi_lt_d2]
    simp only [CharP.cast_eq_zero, zero_div, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one, Real.log_exp]
    norm_num at h1 h2 ⊢
    linarith
  · have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
    have hfac : Real.log (2 * Real.pi * y) / 2 + y * Real.log y - y ≤ Real.log (y ! : ℝ) := by
      have h := Stirling.le_factorial_stirling y
      have h0 : 0 < Real.sqrt (2 * Real.pi * y) * ((y : ℝ) / Real.exp 1) ^ y := by positivity
      have h' := Real.log_le_log h0 h
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_pow, Real.log_div hy0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h'
      linarith
    have hmass : -Real.log (Real.exp (-m) * m ^ y / (y ! : ℝ)) =
        m - y * Real.log m + Real.log (y ! : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp, Real.log_pow]; ring
    set z : ℝ := (y : ℝ) / m with hz
    have hz0 : 0 < z := div_pos hy0 hm
    have hyz : (y : ℝ) = m * z := by rw [hz]; field_simp
    have hlogy : Real.log y = Real.log m + Real.log z := by
      rw [hyz, Real.log_mul hm.ne' hz0.ne']
    have hlog1 : Real.log (2 * Real.pi * y) = Real.log (2 * Real.pi * m) + Real.log z := by
      rw [hyz, ← mul_assoc, Real.log_mul (by positivity) hz0.ne']
    have hmain : 0 ≤ m * dfun z + 1 / 2 * efun z := by
      rcases le_total (1 / 4) z with h | h
      · exact add_nonneg (mul_nonneg hm.le (d_nonneg hz0)) (by linarith [e_nonneg h])
      · have h1 := mul_le_mul_of_nonneg_left (d_quarter hz0 h) hm.le
        have h2 : -Real.log m ≤ Real.log z := by
          have : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
          linarith
        have h3 := log_le_sixteenth hm
        have h4 : (9 / 16 : ℝ) ≤ (z - 1) ^ 2 := by nlinarith
        unfold efun
        linarith
    rw [hmass]
    have e : m - y * Real.log m + (Real.log (2 * Real.pi * y) / 2 + y * Real.log y - y) =
        1 / 2 * Real.log (2 * Real.pi * m) + m * ((z - 1) ^ 2 / 2 - (z - 1) ^ 3 / 6)
          + 1 / 2 * ((z - 1) - 3 * (z - 1) ^ 2) + (m * dfun z + 1 / 2 * efun z) := by
      rw [hlogy, hlog1, hyz]; unfold dfun efun; ring
    linarith

lemma poissonEntropy_integrable {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun y : ℕ => -Real.log ((Po m).real {y})) (Po m) := by
  have hnn : ∀ y : ℕ, 0 ≤ -Real.log ((Po m).real {y}) := fun y =>
    neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  rcases hm.eq_or_lt with rfl | hm0
  · -- the zero-mean law is a point mass
    have : ∀ y : ℕ, -Real.log ((Po 0).real {y}) = 0 := by
      intro y; rw [po_real_singleton le_rfl]; cases y <;> simp
    simp_rw [this]; exact integrable_const _
  · have i1 : Integrable (fun y : ℕ => m + |Real.log m| * (y : ℝ) + (y : ℝ) ^ 2) (Po m) :=
      ((integrable_const _).add ((po_mean hm).1.const_mul _)).add (po_second hm).1
    refine i1.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hnn y), po_real_singleton hm,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log (y ! : ℝ) ≤ (y : ℝ) ^ 2 := by
      have h2 : (y ! : ℝ) ≤ (y : ℝ) ^ y := by exact_mod_cast Nat.factorial_le_pow y
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 : (y : ℝ) * Real.log y ≤ y * y :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg y)) (Nat.cast_nonneg y)
      nlinarith
    have h5 : -(y * Real.log m) ≤ |Real.log m| * y := by
      nlinarith [neg_abs_le (Real.log m), Nat.cast_nonneg (α := ℝ) y]
    linarith

lemma poissonEntropy_nonneg (m : ℝ) : 0 ≤ poissonEntropy m :=
  integral_nonneg fun y => neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)

/-- **Poisson entropy**: `H(m) ≥ (1/2) log (2 π e m) - 2/m` for every `m > 0`. -/
theorem poissonEntropy_ge {m : ℝ} (hm : 0 < m) :
    1 / 2 * Real.log (2 * Real.pi * Real.exp 1 * m) - 2 / m ≤ poissonEntropy m := by
  obtain ⟨h1, h1'⟩ := po_central_one hm.le
  obtain ⟨h2, h2'⟩ := po_central_two hm.le
  obtain ⟨h3, h3'⟩ := po_central_three hm.le
  set a := 1 / 2 * Real.log (2 * Real.pi * m) with ha
  have e : ∀ y : ℕ, a + m * ((((y : ℝ) / m) - 1) ^ 2 / 2 - (((y : ℝ) / m) - 1) ^ 3 / 6)
      + 1 / 2 * ((((y : ℝ) / m) - 1) - 3 * (((y : ℝ) / m) - 1) ^ 2) =
      ((a + (2 * m)⁻¹ * ((y : ℝ) - m)) + ((2 * m)⁻¹ - 3 * (2 * m ^ 2)⁻¹) * ((y : ℝ) - m) ^ 2)
        - (6 * m ^ 2)⁻¹ * ((y : ℝ) - m) ^ 3 := by
    intro y; field_simp; ring
  have i1 : Integrable (fun y : ℕ => a + (2 * m)⁻¹ * ((y : ℝ) - m)) (Po m) :=
    (integrable_const _).add (h1.const_mul _)
  have i2 : Integrable (fun y : ℕ => (a + (2 * m)⁻¹ * ((y : ℝ) - m)) +
      ((2 * m)⁻¹ - 3 * (2 * m ^ 2)⁻¹) * ((y : ℝ) - m) ^ 2) (Po m) := i1.add (h2.const_mul _)
  have i3 := i2.sub (h3.const_mul (6 * m ^ 2)⁻¹)
  have hle : ∫ y : ℕ, (((a + (2 * m)⁻¹ * ((y : ℝ) - m)) +
      ((2 * m)⁻¹ - 3 * (2 * m ^ 2)⁻¹) * ((y : ℝ) - m) ^ 2)
        - (6 * m ^ 2)⁻¹ * ((y : ℝ) - m) ^ 3) ∂Po m ≤ poissonEntropy m :=
    integral_mono i3 (poissonEntropy_integrable hm.le) fun y => by
      have := neg_log_mass_ge hm y
      rw [← ha, e y] at this; exact this
  rw [integral_sub i2 (h3.const_mul _), integral_add i1 (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _),
    integral_const_mul (2 * m)⁻¹, integral_const_mul ((2 * m)⁻¹ - 3 * (2 * m ^ 2)⁻¹),
    h1', h2'] at hle
  rw [show ∫ y : ℕ, (6 * m ^ 2)⁻¹ * ((y : ℝ) - m) ^ 3 ∂Po m = (6 * m ^ 2)⁻¹ * m by
    rw [integral_const_mul, h3']] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have elog : Real.log (2 * Real.pi * Real.exp 1 * m) = Real.log (2 * Real.pi * m) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * m = 2 * Real.pi * m * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [elog]
  have e3 : a + (2 * m)⁻¹ * 0 + ((2 * m)⁻¹ - 3 * (2 * m ^ 2)⁻¹) * m - (6 * m ^ 2)⁻¹ * m =
      a + 1 / 2 - 5 / 3 * (1 / m) := by field_simp; ring
  rw [e3] at hle
  have : 0 < 1 / m := by positivity
  have e4 : 2 / m = 2 * (1 / m) := by ring
  rw [e4]; linarith

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
