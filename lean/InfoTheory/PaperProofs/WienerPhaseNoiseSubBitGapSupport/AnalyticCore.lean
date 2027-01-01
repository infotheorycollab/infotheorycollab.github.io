import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.Defs

/-!
# Concrete Analytic Core: `E_1`, `ℓ_b(0)`, and `c_3(t)` Monotonicity

Replaces abstract analytic hypotheses in `CitedInputs.lean` with first-principles Lean 4
definitions and proofs:
1. Concrete exponential integral `E1_fun x = ∫_{u > x} e^{-u}/u du`:
   positivity, `E_1(x) ≤ e^{-x}/x`, derivative, `e^b E_1(b) = ∫_{y > 0} e^{-y}/(y+b) dy`,
   and strict concavity identity `(e^b E_1(b))' + (e^b E_1(b))² < 0`.
2. Concrete `ell_b_zero_fun b = ∫_{y > 0} e^{-y} ln(y + b) dy`:
   identity `ell_b_zero_fun b = ln b + e^b E_1(b)` and derivative `e^b E_1(b)`.
3. Monotonicity of `c3_param` on `[1.7, 2.2]` (Theorem 4 Step 4).
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-! ### 1. Concrete Exponential Integral `E_1(x)` and `ℓ_b(0)` -/

/-- Concrete exponential integral `E_1(x) = ∫_{u > x} e^{-u} / u du`. -/
def E1_fun (x : ℝ) : ℝ := ∫ u in Set.Ioi x, Real.exp (-u) / u

/-- Concrete shifted log-magnitude at `s = 0`: `ℓ_b(0) = ∫_{y > 0} e^{-y} ln(y + b) dy`. -/
def ell_b_zero_fun (b : ℝ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log (y + b)

lemma integrableOn_exp_neg_Ioi (x : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi x) volume := by
  have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) x
  exact h.congr_fun (fun u _ => by simp) measurableSet_Ioi

lemma integral_exp_neg_Ioi (x : ℝ) :
    ∫ u in Set.Ioi x, Real.exp (-u) = Real.exp (-x) := by
  have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) x
  simpa using h

lemma integrableOn_exp_neg_mul_id_Ioi :
    IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
  have h := integrableOn_exp_mul_Ioi (a := (-(1 / 2 : ℝ))) (by norm_num) (0 : ℝ)
  refine (h.const_mul (2 : ℝ)).mono' ?_ ?_
  · exact (measurable_id.mul (Real.continuous_exp.measurable.comp measurable_neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu_pos.le (Real.exp_pos _).le)]
    have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have h2 : u * Real.exp (-u) = (2 * (u / 2)) * (Real.exp (-(u / 2)) * Real.exp (-(u / 2))) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (u / 2) * Real.exp (-(u / 2)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact h1
    calc u * Real.exp (-u)
        = 2 * ((u / 2) * Real.exp (-(u / 2))) * Real.exp (-(u / 2)) := by rw [h2]; ring
      _ ≤ 2 * 1 * Real.exp (-(u / 2)) := by gcongr
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by ring_nf

lemma integral_exp_neg_mul_id_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-u) = 1 := by
  have hF : ∀ u : ℝ, HasDerivAt (fun x => -(x + 1) * Real.exp (-x)) (u * Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) u := by
      have := ((hasDerivAt_id' u).fun_add (hasDerivAt_const u (1 : ℝ))).fun_neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      have := (hasDerivAt_id' u).fun_neg.exp
      convert this using 1; ring
    convert h1.fun_mul h2 using 1; ring
  have hlim : Tendsto (fun x : ℝ => -(x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h3 : Tendsto (fun x : ℝ => -(x * Real.exp (-x) + Real.exp (-x))) atTop (𝓝 (-(0 + 0))) :=
      (h1.add h2).neg
    refine (by simpa using h3 : Tendsto (fun x : ℝ => -(x * Real.exp (-x) + Real.exp (-x))) atTop (𝓝 0)).congr ?_
    intro x; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hF u) integrableOn_exp_neg_mul_id_Ioi hlim
  simpa using h

lemma integrableOn_exp_neg_div_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi x) volume := by
  refine ((integrableOn_exp_neg_Ioi x).div_const x).mono' ?_ ?_
  · exact (Real.continuous_exp.measurable.comp measurable_neg).div measurable_id
      |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hx hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hu_pos.le)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx hu.le

/-- `E_1(x) > 0` for all `x > 0`. -/
theorem E1_fun_pos {x : ℝ} (hx : 0 < x) : 0 < E1_fun x := by
  unfold E1_fun
  have hpos : ∀ u ∈ Set.Ioi x, 0 < Real.exp (-u) / u := fun u hu =>
    div_pos (Real.exp_pos _) (lt_trans hx hu)
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact (hpos u hu).le)
    (integrableOn_exp_neg_div_Ioi hx)).mpr (by
      have hsub : Set.Ioi x ⊆ Function.support (fun u => Real.exp (-u) / u) ∩ Set.Ioi x :=
        fun u hu => ⟨ne_of_gt (hpos u hu), hu⟩
      have hlt : (0 : ENNReal) < volume (Set.Ioi x) := by simp
      exact lt_of_lt_of_le hlt (measure_mono hsub))

/-- `E_1(x) ≤ e^{-x} / x` for all `x > 0`. -/
theorem E1_fun_le_exp_div {x : ℝ} (hx : 0 < x) : E1_fun x ≤ Real.exp (-x) / x := by
  unfold E1_fun
  calc ∫ u in Set.Ioi x, Real.exp (-u) / u
      ≤ ∫ u in Set.Ioi x, Real.exp (-u) / x := by
        refine setIntegral_mono_on (integrableOn_exp_neg_div_Ioi hx)
          ((integrableOn_exp_neg_Ioi x).div_const x) measurableSet_Ioi fun u hu => ?_
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx hu.le
    _ = (∫ u in Set.Ioi x, Real.exp (-u)) / x := integral_div x _
    _ = Real.exp (-x) / x := by rw [integral_exp_neg_Ioi]

/-- Derivative of `E_1`: `E_1'(x) = -e^{-x} / x` for `x > 0`. -/
theorem hasDerivAt_E1_fun {x : ℝ} (hx : 0 < x) :
    HasDerivAt E1_fun (-(Real.exp (-x) / x)) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hx3 : 0 < x / 3 := by linarith
  have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi (x / 3)) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun u hu => ne_of_gt (lt_trans hx3 hu))
  have hFTC : HasDerivAt (fun y => ∫ u in (x / 2)..y, Real.exp (-u) / u)
      (Real.exp (-x) / x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hcont.mono (by
        intro u hu
        rw [Set.uIcc_of_le (by linarith : x / 2 ≤ x)] at hu
        exact Set.mem_Ioi.mpr (by linarith [hu.1]))).intervalIntegrable
    · exact ((Real.continuous_exp.measurable.comp measurable_neg).div
        measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hcont.continuousAt (Ioi_mem_nhds (by linarith))
  have hsplit : ∀ᶠ y in 𝓝 x, E1_fun y = E1_fun (x / 2) - ∫ u in (x / 2)..y, Real.exp (-u) / u := by
    filter_upwards [Ioi_mem_nhds (by linarith : x / 2 < x)] with y hy
    have hy' : x / 2 < y := Set.mem_Ioi.mp hy
    have hy_pos : 0 < y := lt_trans hx2 hy'
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioc (x / 2) y) volume :=
      (integrableOn_exp_neg_div_Ioi hx2).mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi y) volume :=
      integrableOn_exp_neg_div_Ioi hy_pos
    have hunion : Set.Ioc (x / 2) y ∪ Set.Ioi y = Set.Ioi (x / 2) := Set.Ioc_union_Ioi_eq_Ioi hy'.le
    have hdisj : Disjoint (Set.Ioc (x / 2) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
    have hadd := setIntegral_union hdisj measurableSet_Ioi h1 h2
    rw [hunion] at hadd
    rw [intervalIntegral.integral_of_le hy'.le]
    unfold E1_fun
    linarith
  have hd := ((hasDerivAt_const x (E1_fun (x / 2))).fun_sub hFTC).congr_of_eventuallyEq hsplit
  simpa using hd

/-- `e^b E_1(b) = ∫_{y > 0} e^{-y} / (y + b) dy` for `b > 0`. -/
theorem exp_mul_E1_fun_eq_integral {b : ℝ} (_hb : 0 < b) :
    Real.exp b * E1_fun b = ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) / (y + b) := by
  unfold E1_fun
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
  rw [← MeasureTheory.integral_add_right_eq_self _ b]
  congr 1
  ext y
  by_cases hy : (0 : ℝ) < y
  · have hyb : b < y + b := by linarith
    simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem (Set.mem_Ioi.mpr hyb)]
    rw [mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  · have hyb : ¬ (b < y + b) := by linarith
    simp only [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy),
               Set.indicator_of_notMem (show y + b ∉ Set.Ioi b from hyb)]

lemma integrableOn_exp_neg_div_add {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => Real.exp (-y) / (y + b)) (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_neg_Ioi 0).div_const b).mono' ?_ ?_
  · exact ((Real.continuous_exp.measurable.comp measurable_neg).div
      (measurable_id.add measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyb : 0 < y + b := by linarith [Set.mem_Ioi.mp hy]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hyb.le)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hb (by linarith [Set.mem_Ioi.mp hy])

lemma integrableOn_exp_neg_div_add_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => Real.exp (-y) / (y + b) ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_neg_Ioi 0).div_const (b ^ 2)).mono' ?_ ?_
  · exact ((Real.continuous_exp.measurable.comp measurable_neg).div
      ((measurable_id.add measurable_const).pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyb : 0 < y + b := by linarith [Set.mem_Ioi.mp hy]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hb)
      (pow_le_pow_left₀ hb.le (by linarith [Set.mem_Ioi.mp hy]) 2)

/-- Integration-by-parts identity:
    `∫_{y > 0} e^{-y} / (y + b)^2 dy = 1 / b - e^b E_1(b)` for `b > 0`. -/
lemma integral_exp_neg_div_add_sq {b : ℝ} (hb : 0 < b) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) / (y + b) ^ 2 =
      1 / b - Real.exp b * E1_fun b := by
  have hF : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-x) / (x + b))
        (Real.exp (-y) / (y + b) + Real.exp (-y) / (y + b) ^ 2) y := by
    intro y hy
    have hyb : y + b ≠ 0 := ne_of_gt (by linarith [Set.mem_Ici.mp hy])
    have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-y)) y := by
      have := (hasDerivAt_id' y).fun_neg.exp.fun_neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => x + b) 1 y := by
      have := (hasDerivAt_id' y).fun_add (hasDerivAt_const y b)
      convert this using 1; ring
    convert h1.fun_div h2 hyb using 1
    field_simp [hyb]; ring
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-x) / (x + b)) atTop (𝓝 0) := by
    have htop : Tendsto (fun x : ℝ => Real.exp (-x) / b) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const b
      simpa using h
    have h0 : Tendsto (fun x : ℝ => Real.exp (-x) / (x + b)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ htop
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact div_nonneg (Real.exp_pos _).le (by linarith)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le hb (by linarith)
    have h0' : Tendsto (fun x : ℝ => -(Real.exp (-x) / (x + b))) atTop (𝓝 0) := by
      simpa using h0.neg
    exact h0'.congr (fun x => by ring)
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-y) / (y + b) + Real.exp (-y) / (y + b) ^ 2)
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_div_add hb).add (integrableOn_exp_neg_div_add_sq hb)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y hy => hF y hy) hint hlim
  rw [integral_add (integrableOn_exp_neg_div_add hb) (integrableOn_exp_neg_div_add_sq hb)] at hFTC
  rw [← exp_mul_E1_fun_eq_integral hb] at hFTC
  simp only [neg_zero, Real.exp_zero, zero_add] at hFTC
  have hneg : 0 - -1 / b = 1 / b := by ring
  linarith

/-- Derivative of `b ↦ e^b E_1(b)` and strict concavity inequality
    `(e^b E_1(b))' + (e^b E_1(b))² < 0` for `b > 0`. -/
theorem hasDerivAt_exp_mul_E1_fun_and_neg {b : ℝ} (hb : 0 < b) :
    ∃ d2 : ℝ, HasDerivAt (fun x => Real.exp x * E1_fun x) d2 b ∧
      d2 + (Real.exp b * E1_fun b) ^ 2 < 0 := by
  have hd : HasDerivAt (fun x => Real.exp x * E1_fun x)
      (Real.exp b * E1_fun b - 1 / b) b := by
    have h1 := (Real.hasDerivAt_exp b).fun_mul (hasDerivAt_E1_fun hb)
    convert h1 using 1
    have hcancel : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [ne_of_gt hb]
    nlinarith [hcancel]
  refine ⟨Real.exp b * E1_fun b - 1 / b, hd, ?_⟩
  set c := Real.exp b * E1_fun b
  have heq : ∀ y : ℝ, Real.exp (-y) * (1 / (y + b) - c) ^ 2 =
      Real.exp (-y) / (y + b) ^ 2 - (2 * c) * (Real.exp (-y) / (y + b)) +
        (c ^ 2) * Real.exp (-y) := by
    intro y
    rw [sub_sq, one_div_pow]; ring
  have i1 := integrableOn_exp_neg_div_add_sq hb
  have i2 : IntegrableOn (fun y : ℝ => (2 * c) * (Real.exp (-y) / (y + b))) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_div_add hb).const_mul (2 * c)
  have i3 : IntegrableOn (fun y : ℝ => (c ^ 2) * Real.exp (-y)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).const_mul (c ^ 2)
  have hdiff : -(c - 1 / b + c ^ 2) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (1 / (y + b) - c) ^ 2 := by
    have hsq := integral_exp_neg_div_add_sq hb
    have h1 := exp_mul_E1_fun_eq_integral hb
    have h0 := integral_exp_neg_Ioi 0
    simp only [neg_zero, Real.exp_zero] at h0
    simp_rw [heq]
    have hadd_int : (∫ y in Set.Ioi (0 : ℝ),
        (Real.exp (-y) / (y + b) ^ 2 - 2 * c * (Real.exp (-y) / (y + b)) + c ^ 2 * Real.exp (-y))) =
        (∫ y in Set.Ioi (0 : ℝ), (Real.exp (-y) / (y + b) ^ 2 - 2 * c * (Real.exp (-y) / (y + b)))) +
        (∫ y in Set.Ioi (0 : ℝ), c ^ 2 * Real.exp (-y)) :=
      integral_add (i1.sub i2) i3
    have hsub_int : (∫ y in Set.Ioi (0 : ℝ),
        (Real.exp (-y) / (y + b) ^ 2 - 2 * c * (Real.exp (-y) / (y + b)))) =
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) / (y + b) ^ 2) -
        (∫ y in Set.Ioi (0 : ℝ), 2 * c * (Real.exp (-y) / (y + b))) :=
      integral_sub i1 i2
    rw [hadd_int, hsub_int, integral_const_mul, integral_const_mul, hsq, ← h1, h0]
    ring
  have hpos : 0 < ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (1 / (y + b) - c) ^ 2 := by
    have hint : IntegrableOn (fun y : ℝ => Real.exp (-y) * (1 / (y + b) - c) ^ 2)
        (Set.Ioi (0 : ℝ)) volume := by
      have hf : (fun y : ℝ => Real.exp (-y) * (1 / (y + b) - c) ^ 2) =
          fun y => Real.exp (-y) / (y + b) ^ 2 - (2 * c) * (Real.exp (-y) / (y + b)) +
            (c ^ 2) * Real.exp (-y) := funext heq
      rw [hf]
      exact (i1.sub i2).add i3
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
          exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint]
    have hsub : Set.Ioi (max (0 : ℝ) (1 / c - b)) ⊆
        Function.support (fun y : ℝ => Real.exp (-y) * (1 / (y + b) - c) ^ 2) ∩ Set.Ioi (0 : ℝ) := by
      intro y hy
      have hy0 : 0 < y := lt_of_le_of_lt (le_max_left _ _) hy
      have hyc : 1 / c - b < y := lt_of_le_of_lt (le_max_right _ _) hy
      have hc_pos : 0 < c := mul_pos (Real.exp_pos b) (E1_fun_pos hb)
      have hne : 1 / (y + b) - c ≠ 0 := by
        intro hzero
        have h1 : 1 / (y + b) = c := sub_eq_zero.mp hzero
        have h2 : y + b = 1 / c := by
          rw [eq_div_iff (ne_of_gt hc_pos), ← h1]
          field_simp [ne_of_gt (by linarith : 0 < y + b)]
        linarith
      exact ⟨mul_ne_zero (ne_of_gt (Real.exp_pos _)) (pow_ne_zero 2 hne), hy0⟩
    have hlt : (0 : ENNReal) < volume (Set.Ioi (max (0 : ℝ) (1 / c - b))) := by simp
    exact lt_of_lt_of_le hlt (measure_mono hsub)
  linarith

/-- Identity `ℓ_b(0) = ln b + e^b E_1(b)` for `b > 0`. -/
theorem ell_b_zero_fun_eq {b : ℝ} (hb : 0 < b) :
    ell_b_zero_fun b = Real.log b + Real.exp b * E1_fun b := by
  have hint_log : IntegrableOn (fun y : ℝ => Real.exp (-y) * (Real.log (y + b) - Real.log b))
      (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_neg_mul_id_Ioi.div_const b).mono' ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp measurable_neg).mul
        ((Real.measurable_log.comp (measurable_id.add measurable_const)).sub
          measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hnn : 0 ≤ Real.log (y + b) - Real.log b :=
        sub_nonneg.mpr (Real.log_le_log hb (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
      have hle : Real.log (y + b) - Real.log b ≤ y / b := by
        rw [← Real.log_div (by linarith) (ne_of_gt hb)]
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y + b) hb)
        have heq : (y + b) / b - 1 = y / b := by field_simp [ne_of_gt hb]; ring
        linarith
      calc Real.exp (-y) * (Real.log (y + b) - Real.log b)
          ≤ Real.exp (-y) * (y / b) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = y * Real.exp (-y) / b := by ring
  have hsub : ell_b_zero_fun b - Real.log b =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.log (y + b) - Real.log b) := by
    have hconst : IntegrableOn (fun y : ℝ => Real.exp (-y) * Real.log b) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_neg_Ioi 0).mul_const _
    have hsum : IntegrableOn (fun y : ℝ => Real.exp (-y) * Real.log (y + b)) (Set.Ioi (0 : ℝ)) volume :=
      (hint_log.add hconst).congr_fun (fun y _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    unfold ell_b_zero_fun
    have h0 := integral_exp_neg_Ioi 0
    simp only [neg_zero, Real.exp_zero] at h0
    have heq : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.log (y + b) - Real.log b)) =
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log (y + b)) -
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log b) := by
      have := integral_sub hsum hconst
      simpa [mul_sub] using this
    rw [heq, integral_mul_const, h0, one_mul]
  have hF : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-x) * (Real.log (x + b) - Real.log b))
        (Real.exp (-y) * (Real.log (y + b) - Real.log b) - Real.exp (-y) / (y + b)) y := by
    intro y hy
    have hyb : 0 < y + b := by linarith [Set.mem_Ioi.mp hy]
    have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-y)) y := by
      have := (hasDerivAt_id' y).fun_neg.exp.fun_neg
      convert this using 1; ring
    have ha : HasDerivAt (fun x : ℝ => x + b) 1 y := by
      have := (hasDerivAt_id' y).fun_add (hasDerivAt_const y b)
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x + b) - Real.log b) (1 / (y + b)) y := by
      have := (ha.log (ne_of_gt hyb)).fun_sub (hasDerivAt_const y (Real.log b))
      convert this using 1; ring
    convert h1.fun_mul h2 using 1; ring
  have hlim_top : Tendsto (fun x : ℝ => -Real.exp (-x) * (Real.log (x + b) - Real.log b)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-x) * (Real.log (x + b) - Real.log b)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ => (x * Real.exp (-x)) / b) atTop (𝓝 0) by
        have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div_const b
        simpa using this)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.log_le_log hb (by linarith)))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hle : Real.log (x + b) - Real.log b ≤ x / b := by
          rw [← Real.log_div (by linarith) (ne_of_gt hb)]
          have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + b) hb)
          have heq : (x + b) / b - 1 = x / b := by field_simp [ne_of_gt hb]; ring
          linarith
        calc Real.exp (-x) * (Real.log (x + b) - Real.log b)
            ≤ Real.exp (-x) * (x / b) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ = x * Real.exp (-x) / b := by ring
    have h0' : Tendsto (fun x : ℝ => -(Real.exp (-x) * (Real.log (x + b) - Real.log b))) atTop (𝓝 0) := by
      simpa using h0.neg
    exact h0'.congr (fun x => by ring)
  have hc_zero : ContinuousWithinAt (fun x : ℝ => -Real.exp (-x) * (Real.log (x + b) - Real.log b))
      (Set.Ici (0 : ℝ)) 0 := by
    have hc1 : ContinuousAt (fun x : ℝ => -Real.exp (-x)) 0 :=
      (Real.continuous_exp.comp continuous_neg).neg.continuousAt
    have hc2 : ContinuousAt (fun x : ℝ => Real.log (x + b) - Real.log b) 0 :=
      (((continuous_id.add continuous_const).continuousAt (x := (0 : ℝ))).log
        (ne_of_gt (by linarith : (0 : ℝ) + b > 0))).sub continuousAt_const
    exact (hc1.mul hc2).continuousWithinAt
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hc_zero
    (fun y hy => hF y hy) (hint_log.sub (integrableOn_exp_neg_div_add hb)) hlim_top
  rw [integral_sub hint_log (integrableOn_exp_neg_div_add hb)] at hFTC
  rw [← exp_mul_E1_fun_eq_integral hb] at hFTC
  simp only [zero_add, sub_self, mul_zero] at hFTC
  linarith

/-- Derivative of `ℓ_b(0)`: `d/db ℓ_b(0) = e^b E_1(b)` for `b > 0`. -/
theorem hasDerivAt_ell_b_zero_fun {b : ℝ} (hb : 0 < b) :
    HasDerivAt ell_b_zero_fun (Real.exp b * E1_fun b) b := by
  have h1 : HasDerivAt (fun x : ℝ => Real.log x + Real.exp x * E1_fun x)
      (Real.exp b * E1_fun b) b := by
    have hlog := Real.hasDerivAt_log (ne_of_gt hb)
    have hE := (Real.hasDerivAt_exp b).fun_mul (hasDerivAt_E1_fun hb)
    convert hlog.fun_add hE using 1
    have hcancel : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [ne_of_gt hb]
    nlinarith [hcancel]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hb] with x hx
  exact ell_b_zero_fun_eq (Set.mem_Ioi.mp hx)

/-! ### 2. Monotonicity of `c_3(t)` on `[1.7, 2.2]` (Theorem 4 Step 4) -/

/-- Helper: `wt_den t z` is positive and `w_t t z ≤ 1/2` for `t > 0` and `0 ≤ z ≤ t / (1 + t)`. -/
lemma wt_pos_and_le_half_core {t z : ℝ} (ht : 0 < t) (hz0 : 0 ≤ z) (hz1 : z ≤ t / (1 + t)) :
    0 < wt_den t z ∧ 0 < w_t t z ∧ w_t t z ≤ 1 / 2 := by
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz1 (by rw [div_lt_one (by linarith)]; linarith)
  have h1z : 0 < 1 - z := by linarith
  have hnum_pos : 0 < wt_num z := sq_pos_of_pos h1z
  have hsub : z ^ 2 / t ≤ z * (1 - z ^ 2) := by
    have h1 : z / t ≤ 1 - z := by
      rw [div_le_iff₀ ht]
      have h2 := (le_div_iff₀ (by linarith : 0 < 1 + t)).mp hz1
      nlinarith
    have h2 : z / t ≤ 1 - z ^ 2 := by nlinarith
    calc z ^ 2 / t = z * (z / t) := by ring
      _ ≤ z * (1 - z ^ 2) := mul_le_mul_of_nonneg_left h2 hz0
  have hden_ge : 2 * (1 - z) ^ 2 ≤ wt_den t z := by
    unfold wt_den; linarith
  have hden_pos : 0 < wt_den t z := lt_of_lt_of_le (by positivity) hden_ge
  refine ⟨hden_pos, div_pos hnum_pos hden_pos, ?_⟩
  unfold w_t wt_num
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Helper: `w_t t z` is integrable on `(0, z₀]` for `t > 0`, `z₀ ≤ t / (1 + t)`. -/
lemma integrableOn_wt_Ioc {t z0 : ℝ} (ht : 0 < t) (_hz0 : 0 ≤ z0) (hz0_le : z0 ≤ t / (1 + t)) :
    IntegrableOn (w_t t) (Set.Ioc (0 : ℝ) z0) volume := by
  have hcont : ContinuousOn (w_t t) (Set.Icc 0 z0) := by
    unfold w_t wt_num wt_den
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_id).pow 2).continuousOn
    · exact ((((continuous_const.sub continuous_id).pow 2).const_mul 2).add
        (continuous_id.mul (continuous_const.sub (continuous_pow 2))) |>.sub
        ((continuous_pow 2).div_const t)).continuousOn
    · intro z hz
      exact ne_of_gt (wt_pos_and_le_half_core ht hz.1 (le_trans hz.2 hz0_le)).1
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- **Theorem 4 Step 4 (Round 5/6 repair)**:
    The explicit third-branch surrogate `c_3(t)` is nonincreasing (`AntitoneOn`) on `[1.7, 2.2]`. -/
theorem c3_param_antitoneOn : AntitoneOn c3_param (Set.Icc (17 / 10 : ℝ) (11 / 5 : ℝ)) := by
  intro t1 ht1 t2 ht2 ht12
  have ht1_pos : 0 < t1 := by linarith [ht1.1]
  have ht2_pos : 0 < t2 := by linarith [ht2.1]
  set q1 := z0_param t1
  set q2 := z0_param t2
  have hq1_pos : 0 < q1 := div_pos ht1_pos (by linarith)
  have hq2_pos : 0 < q2 := div_pos ht2_pos (by linarith)
  have hq1_lt1 : q1 < 1 := by simp only [q1, z0_param]; rw [div_lt_one (by linarith)]; linarith
  have hq1_le_q2 : q1 ≤ q2 := by
    simp only [q1, q2, z0_param]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hH_le :
      -(1 / 2 : ℝ) * Real.log (d_param t1) + (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) q1, w_t t1 z ≤
      -(1 / 2 : ℝ) * Real.log (d_param t2) + (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) q2, w_t t2 z := by
    have hd1 : -Real.log (d_param t1) = Real.log (2 * q1) := by
      unfold d_param; simp only [q1, z0_param]
      rw [← Real.log_inv]; congr 1
      field_simp [ne_of_gt ht1_pos, ne_of_gt (by linarith : 0 < 1 + t1)]; ring
    have hd2 : -Real.log (d_param t2) = Real.log (2 * q2) := by
      unfold d_param; simp only [q2, z0_param]
      rw [← Real.log_inv]; congr 1
      field_simp [ne_of_gt ht2_pos, ne_of_gt (by linarith : 0 < 1 + t2)]; ring
    have hint1 : IntegrableOn (w_t t1) (Set.Ioc (0 : ℝ) q1) volume :=
      integrableOn_wt_Ioc ht1_pos hq1_pos.le le_rfl
    have hint2_q1 : IntegrableOn (w_t t2) (Set.Ioc (0 : ℝ) q1) volume :=
      integrableOn_wt_Ioc ht2_pos hq1_pos.le hq1_le_q2
    have hint2_q2 : IntegrableOn (w_t t2) (Set.Ioc (0 : ℝ) q2) volume :=
      integrableOn_wt_Ioc ht2_pos hq2_pos.le le_rfl
    have hsplit : (∫ z in Set.Ioc (0 : ℝ) q2, w_t t2 z) =
        (∫ z in Set.Ioc (0 : ℝ) q1, w_t t2 z) + (∫ z in Set.Ioc q1 q2, w_t t2 z) := by
      have hunion : Set.Ioc (0 : ℝ) q1 ∪ Set.Ioc q1 q2 = Set.Ioc (0 : ℝ) q2 :=
        Set.Ioc_union_Ioc_eq_Ioc hq1_pos.le hq1_le_q2
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) q1) (Set.Ioc q1 q2) :=
        Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ => not_lt_of_ge h1.2 h2.1
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint2_q1
        (hint2_q2.mono_set (Set.Ioc_subset_Ioc_left hq1_pos.le))]
    have htail_nn : 0 ≤ ∫ z in Set.Ioc q1 q2, w_t t2 z := by
      refine setIntegral_nonneg measurableSet_Ioc fun z hz => ?_
      exact (wt_pos_and_le_half_core ht2_pos (le_trans hq1_pos.le hz.1.le) hz.2).2.1.le
    have hdiff_le : (∫ z in Set.Ioc (0 : ℝ) q1, w_t t1 z) - (∫ z in Set.Ioc (0 : ℝ) q1, w_t t2 z) ≤
        (t1 ^ 2 / 12) * ((q2 - q1) / q2) := by
      rw [← integral_sub hint1 hint2_q1]
      have h1t : 1 / t1 - 1 / t2 = (q2 - q1) / (q1 * q2) := by
        simp only [q1, q2, z0_param]
        field_simp [ne_of_gt ht1_pos, ne_of_gt ht2_pos,
                    ne_of_gt (by linarith : 0 < 1 + t1), ne_of_gt (by linarith : 0 < 1 + t2)]
        ring
      have hpt : ∀ z ∈ Set.Ioc (0 : ℝ) q1,
          w_t t1 z - w_t t2 z ≤ ((1 / 4 : ℝ) * ((q2 - q1) / (q1 * q2)) / (1 - q1) ^ 2) * z ^ 2 := by
        intro z hz
        have h1 := wt_pos_and_le_half_core ht1_pos hz.1.le hz.2
        have h2 := wt_pos_and_le_half_core ht2_pos hz.1.le (le_trans hz.2 hq1_le_q2)
        have h1z_pos : 0 < 1 - z := by linarith [hz.2, hq1_lt1]
        have h1q1_pos : 0 < 1 - q1 := by linarith
        have h1z_ge : (1 - q1) ^ 2 ≤ (1 - z) ^ 2 :=
          pow_le_pow_left₀ h1q1_pos.le (by linarith [hz.2]) 2
        have hD_diff : wt_den t2 z - wt_den t1 z = z ^ 2 * (1 / t1 - 1 / t2) := by
          unfold wt_den; ring
        have halg : w_t t1 z - w_t t2 z =
            w_t t1 z * w_t t2 z * (z ^ 2 / (1 - z) ^ 2) * (1 / t1 - 1 / t2) := by
          set D1 := wt_den t1 z
          set D2 := wt_den t2 z
          have hD1_ne : D1 ≠ 0 := ne_of_gt h1.1
          have hD2_ne : D2 ≠ 0 := ne_of_gt h2.1
          unfold w_t wt_num
          change (1 - z) ^ 2 / D1 - (1 - z) ^ 2 / D2 =
            (1 - z) ^ 2 / D1 * ((1 - z) ^ 2 / D2) * (z ^ 2 / (1 - z) ^ 2) * (1 / t1 - 1 / t2)
          have hstep : (1 - z) ^ 2 / D1 - (1 - z) ^ 2 / D2 = (1 - z) ^ 2 * (D2 - D1) / (D1 * D2) := by
            field_simp [hD1_ne, hD2_ne]
          rw [hstep, hD_diff]
          field_simp [hD1_ne, hD2_ne, ne_of_gt h1z_pos]
        rw [halg, h1t]
        have hprod_le : w_t t1 z * w_t t2 z ≤ 1 / 4 := by nlinarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
        have hdiv_le : z ^ 2 / (1 - z) ^ 2 ≤ z ^ 2 / (1 - q1) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg z) (sq_pos_of_pos h1q1_pos) h1z_ge
        have hqdiff_nn : 0 ≤ (q2 - q1) / (q1 * q2) := div_nonneg (sub_nonneg.mpr hq1_le_q2) (by positivity)
        calc w_t t1 z * w_t t2 z * (z ^ 2 / (1 - z) ^ 2) * ((q2 - q1) / (q1 * q2))
            ≤ (1 / 4 : ℝ) * (z ^ 2 / (1 - q1) ^ 2) * ((q2 - q1) / (q1 * q2)) := by gcongr
          _ = ((1 / 4 : ℝ) * ((q2 - q1) / (q1 * q2)) / (1 - q1) ^ 2) * z ^ 2 := by ring
      have hint_z2 : IntegrableOn (fun z : ℝ => ((1 / 4 : ℝ) * ((q2 - q1) / (q1 * q2)) / (1 - q1) ^ 2) * z ^ 2)
          (Set.Ioc (0 : ℝ) q1) volume :=
        ((continuous_pow 2).const_mul _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on (hint1.sub hint2_q1) hint_z2 measurableSet_Ioc hpt
      have hz2_eval : ∫ z in Set.Ioc (0 : ℝ) q1, z ^ 2 = q1 ^ 3 / 3 := by
        rw [← intervalIntegral.integral_of_le hq1_pos.le, integral_pow]; norm_num
      rw [integral_const_mul, hz2_eval] at hmono
      have ht1_eq : q1 / (1 - q1) = t1 := by
        simp only [q1, z0_param]
        field_simp [ne_of_gt (by linarith : 0 < 1 + t1)]; ring
      have hrhs_eq : (1 / 4 : ℝ) * ((q2 - q1) / (q1 * q2)) / (1 - q1) ^ 2 * (q1 ^ 3 / 3) =
          (t1 ^ 2 / 12) * ((q2 - q1) / q2) := by
        rw [← ht1_eq]
        field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos, ne_of_gt (by linarith : 0 < 1 - q1)]
        ring
      change (∫ z in Set.Ioc (0 : ℝ) q1, (w_t t1 z - w_t t2 z)) ≤ _ at hmono
      linarith
    have hlog_ge : (q2 - q1) / q2 ≤ Real.log (2 * q2) - Real.log (2 * q1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 : 2 * q2 / (2 * q1) = (q1 / q2)⁻¹ := by
        field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
      rw [h1, Real.log_inv]
      have h2 := Real.log_le_sub_one_of_pos (div_pos hq1_pos hq2_pos)
      have h3 : 1 - q1 / q2 = (q2 - q1) / q2 := by field_simp [ne_of_gt hq2_pos]
      linarith
    have ht1_sq : t1 ^ 2 / 12 ≤ 1 := by nlinarith [ht1.1, ht1.2]
    have hqdiff_nn : 0 ≤ (q2 - q1) / q2 := div_nonneg (sub_nonneg.mpr hq1_le_q2) hq2_pos.le
    have hcomb : (t1 ^ 2 / 12) * ((q2 - q1) / q2) ≤ (q2 - q1) / q2 := by nlinarith
    have hneg1 : -(1 / 2 : ℝ) * Real.log (d_param t1) = (1 / 2 : ℝ) * Real.log (2 * q1) := by
      linarith [hd1]
    have hneg2 : -(1 / 2 : ℝ) * Real.log (d_param t2) = (1 / 2 : ℝ) * Real.log (2 * q2) := by
      linarith [hd2]
    linarith
  unfold c3_param
  have hu1 : min t1 (11 / 5 : ℝ) = t1 := min_eq_left ht1.2
  have hu2 : min t2 (11 / 5 : ℝ) = t2 := min_eq_left ht2.2
  by_cases h2 : (11 / 5 : ℝ) ≤ t2
  · by_cases h1 : (11 / 5 : ℝ) ≤ t1
    · simp only [h1, h2, ite_true, le_refl]
    · simp only [h1, h2, ite_true, ite_false, hu1]
      linarith [min_le_left (gammaEM / 2)
        (-(1 / 2 : ℝ) * Real.log (d_param t1) + (1 / 2 : ℝ) * ∫ z in Set.Ioc (0 : ℝ) q1, w_t t1 z)]
  · have h1 : ¬ ((11 / 5 : ℝ) ≤ t1) := by linarith
    simp only [h1, h2, ite_false, hu1, hu2]
    have hmin := min_le_min_left (gammaEM / 2) hH_le
    linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
