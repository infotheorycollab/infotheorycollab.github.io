import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Comb
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Binary

/-! # Capacity at small mean, with and without a peak limit -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory Set Filter
open scoped ENNReal Topology

local notation "c" => peakDensity

/-- `s = √(2 ln (1/m))`. -/
def level (m : ℝ) : ℝ := Real.sqrt (2 * Real.log (1 / m))

lemma level_sq {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) : level m ^ 2 / 2 = -Real.log m := by
  have : 0 ≤ Real.log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  rw [level, Real.sq_sqrt (by linarith), one_div, Real.log_inv]; ring

lemma level_ge {m : ℝ} (h0 : 0 < m) (h1 : m ≤ Real.exp (-(25 / 2))) : 5 ≤ level m := by
  have h2 := Real.log_le_log h0 h1
  rw [Real.log_exp] at h2
  apply Real.le_sqrt_of_sq_le
  rw [one_div, Real.log_inv]; linarith

/-- The main term `s/2 - 1/√(2π) + ln s / (2 s)`. -/
def mainTerm (m : ℝ) : ℝ := level m / 2 - c + Real.log (level m) / (2 * level m)

lemma exp_quarter_bound : Real.exp (1 / Real.pi) ≤ 1.4 := by
  have h1 : 1 / Real.pi ≤ 0.3184 := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d4]
  have h2 := Real.exp_bound' (x := 0.3184) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  refine (Real.exp_le_exp.mpr h1).trans (h2.trans ?_)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Upper half: no peak limit at all. -/
theorem capMean_small_le {m : ℝ} (h0 : 0 < m) (h1 : m ≤ Real.exp (-(25 / 2))) :
    capMean m ≤ ENNReal.ofReal (m * (mainTerm m + 3 / (2 * level m))) := by
  have hm1 : m ≤ 1 := h1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  set s := level m with hs
  have hs5 : 5 ≤ s := level_ge h0 h1
  have hs0 : 0 < s := by linarith
  have hsq : s ^ 2 / 2 = -Real.log m := level_sq h0 hm1
  have hls : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  set a := s + Real.log s / s with ha
  have hls' : 0 ≤ Real.log s / s := div_nonneg hls hs0.le
  have ha5 : 5 ≤ a := by linarith
  have hc := peakDensity_lt
  refine (capMean_le_comb ha5 m).trans (ENNReal.ofReal_le_ofReal ?_)
  have ha2 : s ^ 2 / 2 + Real.log s ≤ a ^ 2 / 2 := by
    have : a ^ 2 = s ^ 2 + 2 * Real.log s + (Real.log s / s) ^ 2 := by
      rw [ha]; field_simp; ring
    nlinarith [sq_nonneg (Real.log s / s)]
  have hnum : Real.exp (1 / Real.pi - a ^ 2 / 2) ≤ 1.4 * (m / s) := by
    have e : m / s = Real.exp (-(s ^ 2 / 2 + Real.log s)) := by
      rw [hsq, neg_add, neg_neg, Real.exp_add, Real.exp_log h0, Real.exp_neg, Real.exp_log hs0]
      rfl
    rw [e, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul exp_quarter_bound (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (by norm_num)
  have hden : 0.99 ≤ 1 - Real.exp (-(a - 2 * c) ^ 2 / 2) := by
    have h3 : 8 ≤ (a - 2 * c) ^ 2 / 2 := by nlinarith
    have h4 : Real.exp (-(a - 2 * c) ^ 2 / 2) ≤ Real.exp (-8) :=
      Real.exp_le_exp.mpr (by linarith)
    have h5 : Real.exp (-8) ≤ 0.01 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.sum_le_exp_of_nonneg (x := 8) (by norm_num) 6
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hms : 0 < m / s := div_pos h0 hs0
  have hW : combWeight a ≤ 3 / 2 * (m / s) := by
    unfold combWeight
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlog : Real.log (1 + combWeight a) ≤ combWeight a := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + combWeight a by linarith [combWeight_pos ha5])
    linarith
  have e : m * (mainTerm m + 3 / (2 * s)) = 3 / 2 * (m / s) + (a / 2 - c) * m := by
    rw [mainTerm, ← hs, ha]; field_simp; ring
  rw [e]; linarith

/-- Lower half: a peak of `s + ln s / s` is enough. -/
theorem capPeak_small_ge {m R : ℝ} (h0 : 0 < m) (h1 : m ≤ Real.exp (-(25 / 2)))
    (hR : level m + Real.log (level m) / level m ≤ R) :
    ENNReal.ofReal (m * (mainTerm m - 1 / level m)) ≤ capPeak R m := by
  have hm1 : m ≤ 1 := h1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  set s := level m with hs
  have hs5 : 5 ≤ s := level_ge h0 h1
  have hs0 : 0 < s := by linarith
  have hsq : s ^ 2 / 2 = -Real.log m := level_sq h0 hm1
  have hls : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hls1 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  set a := s + Real.log s / s with ha
  have hq0 : 0 ≤ Real.log s / s := div_nonneg hls hs0.le
  have hq1 : Real.log s / s ≤ 1 := by rw [div_le_one hs0]; exact hls1
  have has : s ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hp0 : 0 < m / a := div_pos h0 ha0
  have hp1 : m / a < 1 := by rw [div_lt_one ha0]; linarith
  have hf : Feasible (Icc 0 R) m (twoLevel a (m / a)) :=
    twoLevel_feasible hp0.le hp1.le ⟨le_rfl, ha0.le.trans hR⟩ ⟨ha0.le, hR⟩
      (by rw [div_mul_cancel₀ _ ha0.ne'])
  refine le_trans ?_ ((info_two_ge ha0.le hp0 hp1).trans (info_le_capacityOn hf))
  refine ENNReal.ofReal_le_ofReal ?_
  have ha2 : a ^ 2 / 2 = s ^ 2 / 2 + Real.log s + (Real.log s / s) ^ 2 / 2 := by
    rw [ha]; field_simp; ring
  have hpe : m / a ≤ Real.exp (1 / 2) * Real.exp (-a ^ 2 / 2) := by
    have e : m / s = Real.exp (-(s ^ 2 / 2 + Real.log s)) := by
      rw [hsq, neg_add, neg_neg, Real.exp_add, Real.exp_log h0, Real.exp_neg, Real.exp_log hs0]
      rfl
    calc m / a ≤ m / s := div_le_div_of_nonneg_left h0.le hs0 has
      _ ≤ _ := by
        rw [e, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : (Real.log s / s) ^ 2 ≤ 1 := by nlinarith
        linarith
  have hsum : m / a + Real.exp (-a ^ 2 / 2) ≤ Real.exp (1 - a ^ 2 / 2) := by
    have h2 : Real.exp (1 / 2) + 1 ≤ Real.exp 1 := by
      have h3 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have h4 : 1.62 ≤ Real.exp (1 / 2) := by
        have := Real.sum_le_exp_of_nonneg (x := 1 / 2) (by norm_num) 4
        refine le_trans ?_ this
        norm_num [Finset.sum_range_succ, Nat.factorial]
      nlinarith
    have e : Real.exp (1 - a ^ 2 / 2) = Real.exp 1 * Real.exp (-a ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith [Real.exp_pos (-a ^ 2 / 2)]
  have hlog : Real.log (m / a + Real.exp (-a ^ 2 / 2)) ≤ 1 - a ^ 2 / 2 := by
    have := Real.log_le_log (by positivity) hsum
    rwa [Real.log_exp] at this
  have h5 : m / a * (a ^ 2 / 2 - 1 - a * c) ≤
      m / a * (-Real.log (m / a + Real.exp (-a ^ 2 / 2)) - a * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0.le
  refine le_trans ?_ h5
  have e1 : m / a * (a ^ 2 / 2 - 1 - a * c) = m * (a / 2 - c - 1 / a) := by field_simp; ring
  have e2 : mainTerm m - 1 / s = a / 2 - c - 1 / s := by
    rw [mainTerm, ← hs, ha]; field_simp; ring
  rw [e1, e2]
  have h6 : 1 / a ≤ 1 / s := one_div_le_one_div_of_le hs0 has
  exact mul_le_mul_of_nonneg_left (by linarith) h0.le

lemma capMean_ne_top (m : ℝ) : capMean m ≠ ∞ :=
  ((capMean_le_comb (a := 5) le_rfl m).trans_lt ENNReal.ofReal_lt_top).ne

lemma capPeak_ne_top (R m : ℝ) : capPeak R m ≠ ∞ :=
  ((capPeak_le_capMean R m).trans_lt (capMean_ne_top m).lt_top).ne

lemma mainTerm_sub_nonneg {m : ℝ} (hs5 : 5 ≤ level m) : 0 ≤ mainTerm m - 1 / level m := by
  have hc := peakDensity_lt
  have h1 : 0 ≤ Real.log (level m) / (2 * level m) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have h2 : 1 / level m ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hs5
  unfold mainTerm; linarith

/-- **Small-mean theorem.** For `0 < m ≤ e^{-25/2}`, `s = √(2 ln(1/m))` and every peak
`R ≥ s + (ln s)/s`,
`m (s/2 - 1/√(2π) + (ln s)/(2s) - 1/s) ≤ C(R, m) ≤ C(∞, m) ≤ m (s/2 - 1/√(2π) + (ln s)/(2s) + 3/(2s))`. -/
theorem small_mean {m R : ℝ} (h0 : 0 < m) (h1 : m ≤ Real.exp (-(25 / 2)))
    (hR : level m + Real.log (level m) / level m ≤ R) :
    m * (mainTerm m - 1 / level m) ≤ (capPeak R m).toReal ∧
      (capPeak R m).toReal ≤ (capMean m).toReal ∧
      (capMean m).toReal ≤ m * (mainTerm m + 3 / (2 * level m)) := by
  have hs5 := level_ge h0 h1
  have hn := mainTerm_sub_nonneg hs5
  refine ⟨?_, ENNReal.toReal_mono (capMean_ne_top m) (capPeak_le_capMean R m), ?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal (capPeak_ne_top R m)).mp (capPeak_small_ge h0 h1 hR)
  · refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg h0.le ?_) (capMean_small_le h0 h1)
    have h2 : 0 ≤ 1 / level m := by positivity
    have h3 : 0 ≤ 3 / (2 * level m) := by positivity
    linarith

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
