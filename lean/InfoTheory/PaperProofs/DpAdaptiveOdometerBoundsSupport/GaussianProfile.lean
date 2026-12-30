import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.HsMixture
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian DP Profile and Non-Asymptotic Bounds (Theorem 4, Step 1)

Defines the standard normal density/CDF `stdNormalPDF`, `stdNormalCDF`, the cancellation-free
positive-integral Gaussian DP profile `deltaGauss` (eq. (11)), the Gaussian non-adaptive
optimum `OPT_Gauss`, and the variance-only discrete hockey-stick upper bound `UbarHS`.

Proves all non-asymptotic bounds of Theorem 4 Step 1:
* `hsDiscOdomReal_le_UbarHS`: `U^{HS, μ}_{δ_g}(s) ≤ Ū^{HS, μ}_{δ_g}(v(s))`.
* `cHS_upper_bound`: `c(λ) ≤ min (1 / (λ + 1)) (1 / (e λ))` for all `λ > 0`.
* `delta_gauss_upper_bound` (eq. (12)) and `delta_gauss_lower_bound` (eq. (13)).
* `stdNormalCDF_tail_upper` and `stdNormalCDF_tail_lower` (Mills ratio bounds for `Φ(-z)`).
* `deltaGauss_antitone`, `deltaGauss_le_stdNormalCDF`, and `zOPT_bounds`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open MeasureTheory Set Filter
open scoped BigOperators Classical

/-! ## Variance-Only Odometer `UbarHS` and `c(λ)` Upper Bound -/

/-- Variance-only discrete hockey-stick upper bound `Ū^{HS, μ}_{δ_g}(v)`. -/
noncomputable def UbarHS (μ : DiscreteMixture) (δ_g v : ℝ) : ℝ :=
  ⨅ k : ℤ, max 0 ((μ.lam k + 1) / 2 * v +
    (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g)))

lemma UbarHS_nonneg (μ : DiscreteMixture) (δ_g v : ℝ) : 0 ≤ UbarHS μ δ_g v := by
  unfold UbarHS
  exact le_ciInf (fun _ => le_max_left _ _)

lemma UbarHS_le_term (μ : DiscreteMixture) (δ_g v : ℝ) (k : ℤ) :
    UbarHS μ δ_g v ≤
      max 0 ((μ.lam k + 1) / 2 * v +
        (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) := by
  unfold UbarHS
  exact ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact le_max_left _ _⟩ k

lemma hsDiscOdomReal_le_UbarHS (μ : DiscreteMixture) (δ_g : ℝ) (s : Schedule)
    (hpos : ∀ k, 0 < μ.w k) :
    hsDiscOdomReal μ δ_g s ≤ UbarHS μ δ_g (schedV s) := by
  unfold UbarHS
  apply le_ciInf
  intro k
  unfold hsDiscOdomReal
  apply max_le (le_max_left _ _)
  -- If the set in `sInf` is bounded below, `csInf_le` applies; otherwise `sInf = 0 ≤ max 0 _`.
  by_cases hbdd : BddBelow {u : ℝ | ∃ j : ℤ, 0 < μ.w j ∧
      u = (schedPsi s (μ.lam j) + Real.log (cHS (μ.lam j) / (μ.w j * δ_g))) / μ.lam j}
  · refine le_trans ?_ (le_max_right 0 _)
    have hmem : (schedPsi s (μ.lam k) + Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) / μ.lam k ∈
        {u : ℝ | ∃ j : ℤ, 0 < μ.w j ∧
          u = (schedPsi s (μ.lam j) + Real.log (cHS (μ.lam j) / (μ.w j * δ_g))) / μ.lam j} :=
      ⟨k, hpos k, rfl⟩
    refine le_trans (csInf_le hbdd hmem) ?_
    have hlam := μ.lam_pos k
    have hquad := schedPsi_le_quad s (le_of_lt hlam)
    rw [add_div, one_div_mul_eq_div]
    have h1 : schedPsi s (μ.lam k) / μ.lam k ≤ (μ.lam k + 1) / 2 * schedV s := by
      rw [div_le_iff₀ hlam]
      calc schedPsi s (μ.lam k)
          ≤ μ.lam k * (μ.lam k + 1) / 2 * schedV s := hquad
        _ = (μ.lam k + 1) / 2 * schedV s * μ.lam k := by ring
    linarith
  · rw [Real.sInf_of_not_bddBelow hbdd]
    exact le_max_left _ _

/-- **Step 1 (`c(λ)` upper bound):** For all `λ > 0`, `c(λ) ≤ min (1 / (λ + 1)) (1 / (e * λ))`. -/
theorem cHS_upper_bound {lam : ℝ} (hlam : 0 < lam) :
    cHS lam ≤ min (1 / (lam + 1)) (1 / (Real.exp 1 * lam)) := by
  have hlp1 : 0 < lam + 1 := by linarith
  have hc_pos : 0 < cHS lam := cHS_pos hlam
  -- Rewrite `log (cHS lam) = lam * log lam - (lam + 1) * log (lam + 1)`
  have hlog_c : Real.log (cHS lam) = lam * Real.log lam - (lam + 1) * Real.log (lam + 1) := by
    unfold cHS
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hlam _))
          (ne_of_gt (Real.rpow_pos_of_pos hlp1 _)),
        Real.log_rpow hlam, Real.log_rpow hlp1]
  apply le_min
  · -- First bound: `cHS lam ≤ 1 / (lam + 1)`, i.e. `log (cHS lam) ≤ -log (lam + 1)`
    rw [← Real.exp_log hc_pos, ← Real.exp_log (div_pos one_pos hlp1)]
    apply Real.exp_le_exp.mpr
    rw [hlog_c, Real.log_div one_ne_zero (ne_of_gt hlp1), Real.log_one, zero_sub]
    have hlog_lt : Real.log lam ≤ Real.log (lam + 1) :=
      Real.log_le_log hlam (by linarith)
    nlinarith
  · -- Second bound: `cHS lam ≤ 1 / (e * lam)`, i.e. `log (cHS lam) ≤ -1 - log lam`,
    -- which is `(lam + 1) * log ((lam + 1) / lam) ≥ 1`, i.e., `log (1 + 1/lam) ≥ 1 / (lam + 1)`!
    -- From `log x ≤ x - 1` at `x = lam / (lam + 1)`:
    -- `log (lam / (lam + 1)) ≤ lam / (lam + 1) - 1 = -1 / (lam + 1)`, so
    -- `(lam + 1) * log (lam / (lam + 1)) ≤ -1`, i.e.,
    -- `(lam + 1) * log lam - (lam + 1) * log (lam + 1) ≤ -1`!
    rw [← Real.exp_log hc_pos, ← Real.exp_log (div_pos one_pos (mul_pos (Real.exp_pos 1) hlam))]
    apply Real.exp_le_exp.mpr
    rw [hlog_c, Real.log_div one_ne_zero (ne_of_gt (mul_pos (Real.exp_pos 1) hlam)),
      Real.log_one, zero_sub, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hlam),
      Real.log_exp]
    have hlog_ineq : Real.log (lam / (lam + 1)) ≤ lam / (lam + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlam hlp1)
    rw [Real.log_div (ne_of_gt hlam) (ne_of_gt hlp1)] at hlog_ineq
    have hmul : (lam + 1) * (Real.log lam - Real.log (lam + 1)) ≤ (lam + 1) * (lam / (lam + 1) - 1) :=
      mul_le_mul_of_nonneg_left hlog_ineq (le_of_lt hlp1)
    have hrhs : (lam + 1) * (lam / (lam + 1) - 1) = -1 := by
      field_simp [ne_of_gt hlp1]; ring
    linarith

/-! ## Standard Normal Tail `Φ` and Positive-Integral Gaussian DP Profile `δ_Gauss` -/

/-- Standard normal probability density `φ(t) = e^{-t²/2} / √(2π)`. -/
noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Iic x, stdNormalPDF t

/-- Cancellation-free positive-integral representation of `δ_Gauss(v/2 + z√v; v)` (eq. (11)). -/
noncomputable def deltaGaussPosInt (z v : ℝ) : ℝ :=
  (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)

/-- Gaussian DP trade-off profile `δ_Gauss(ε; v)` (eq. (11) for `v > 0`). -/
noncomputable def deltaGauss (ε v : ℝ) : ℝ :=
  deltaGaussPosInt ((ε - v / 2) / Real.sqrt v) v

/-- Non-adaptive Gaussian DP optimum `OPT_{δ_g}^{Gauss}(v)`. -/
noncomputable def OPT_Gauss (δ_g v : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ deltaGauss ε v ≤ δ_g}

lemma deltaGauss_param {v : ℝ} (hv : 0 < v) (z : ℝ) :
    deltaGauss (v / 2 + z * Real.sqrt v) v = deltaGaussPosInt z v := by
  unfold deltaGauss
  have hsq : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
  congr 1
  field_simp [hsq]; ring

/-! ## Integrability Helpers for Exponential Tails -/

lemma integrableOn_exp_neg_mul {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-z * t)) (Ioi 0) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -z) (by linarith) 0
  simpa using h

lemma integral_exp_neg_mul {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) = 1 / z := by
  have h := integral_exp_mul_Ioi (a := -z) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

lemma integrableOn_mul_exp_neg_mul {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-z * t)) (Ioi 0) volume := by
  have hz2 : 0 < z / 2 := by linarith
  have hdom : IntegrableOn (fun t : ℝ => (2 / z) * Real.exp (-(z / 2) * t)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul hz2).const_mul (2 / z)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Set.mem_Ioi] at ht
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_nonneg _))]
  have h1 : (z / 2) * t ≤ Real.exp ((z / 2) * t) := by
    linarith [Real.add_one_le_exp ((z / 2) * t)]
  have h2 : t ≤ (2 / z) * Real.exp ((z / 2) * t) := by
    calc t = (2 / z) * ((z / 2) * t) := by field_simp [ne_of_gt hz]
      _ ≤ (2 / z) * Real.exp ((z / 2) * t) := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc t * Real.exp (-z * t)
      ≤ ((2 / z) * Real.exp ((z / 2) * t)) * Real.exp (-z * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (2 / z) * Real.exp (-(z / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_mul_exp_neg_mul {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) = 1 / z ^ 2 := by
  let F : ℝ → ℝ := fun t => -((z * t + 1) / z ^ 2) * Real.exp (-z * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-z * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -((z * x + 1) / z ^ 2)) (-1 / z) t := by
      have ha : HasDerivAt (fun x => z * x + 1) z t := by
        simpa using (hasDerivAt_id t).const_mul z |>.add_const 1
      have hc := (ha.div_const (z ^ 2)).neg
      convert hc using 1
      field_simp [ne_of_gt hz]
    have h2 : HasDerivAt (fun x => Real.exp (-z * x)) (-z * Real.exp (-z * t)) t := by
      have ha : HasDerivAt (fun x => -z * x) (-z) t := by
        simpa using (hasDerivAt_id t).const_mul (-z)
      simpa [mul_comm] using ha.exp
    convert h1.mul h2 using 1
    field_simp [ne_of_gt hz]; ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-z * t)) atTop (nhds 0) := by
      have : Tendsto (fun t : ℝ => -z * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact Real.tendsto_exp_atBot.comp this
    have h2 : Tendsto (fun t : ℝ => t * Real.exp (-z * t)) atTop (nhds 0) := by
      have hmul : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (nhds 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have hcomp := hmul.comp (Tendsto.const_mul_atTop hz tendsto_id)
      have hdiv := hcomp.div_const z
      simp only [zero_div] at hdiv
      refine hdiv.congr (fun t => ?_)
      simp only [Function.comp_apply, id_eq]
      have hneg : -(z * t) = -z * t := by ring
      rw [hneg]; field_simp [ne_of_gt hz]
    have heq : F = fun t => -(1 / z) * (t * Real.exp (-z * t)) - (1 / z ^ 2) * Real.exp (-z * t) := by
      ext t; simp only [F]; field_simp [ne_of_gt hz]; ring
    rw [heq]
    have h0 : -(1 / z) * 0 - (1 / z ^ 2) * 0 = 0 := by ring
    rw [← h0]
    exact (h2.const_mul (-(1 / z))).sub (h1.const_mul (1 / z ^ 2))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_mul hz) htend
  have hF0 : F 0 = -(1 / z ^ 2) := by simp [F]
  rw [hint, hF0]; ring

lemma integrableOn_deltaGauss_integrand {z v : ℝ} (hz : 0 < z) (hv : 0 ≤ v) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2))
      (Ioi 0) volume := by
  refine (integrableOn_exp_neg_mul hz).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Set.mem_Ioi] at ht
  have h1 : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
    have : Real.exp (-Real.sqrt v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg v])
    linarith
  have h2 : 1 - Real.exp (-Real.sqrt v * t) ≤ 1 := by linarith [Real.exp_pos (-Real.sqrt v * t)]
  have h3 : Real.exp (-z * t - t ^ 2 / 2) ≤ Real.exp (-z * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_nonneg _))]
  calc (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)
      ≤ 1 * Real.exp (-z * t) := mul_le_mul h2 h3 (Real.exp_nonneg _) zero_le_one
    _ = Real.exp (-z * t) := one_mul _

/-! ## Step 1: Non-Asymptotic Bounds on `δ_Gauss` (eqs. (12) and (13)) -/

/-- **Theorem 4, Step 1 (eq. (12)):** For all `v > 0` and `z > 0`,
`δ_Gauss(v/2 + z√v; v) ≤ (e^{-z²/2} / √(2π)) * min (1 / z) (√v / z²)`. -/
theorem delta_gauss_upper_bound {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    deltaGauss (v / 2 + z * Real.sqrt v) v ≤
      (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * min (1 / z) (Real.sqrt v / z ^ 2) := by
  rw [deltaGauss_param hv z]
  unfold deltaGaussPosInt
  have hpref : 0 ≤ Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by positivity
  rw [mul_min_of_nonneg _ _ hpref]
  apply le_min
  · apply mul_le_mul_of_nonneg_left _ hpref
    rw [← integral_exp_neg_mul hz]
    apply setIntegral_mono_on (integrableOn_deltaGauss_integrand hz (le_of_lt hv))
      (integrableOn_exp_neg_mul hz) measurableSet_Ioi
    intro t ht
    rw [Set.mem_Ioi] at ht
    have h1 : 1 - Real.exp (-Real.sqrt v * t) ≤ 1 := by linarith [Real.exp_pos (-Real.sqrt v * t)]
    have h2 : Real.exp (-z * t - t ^ 2 / 2) ≤ Real.exp (-z * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)
        ≤ 1 * Real.exp (-z * t) := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
      _ = Real.exp (-z * t) := one_mul _
  · apply mul_le_mul_of_nonneg_left _ hpref
    have hmul_int : ∫ t in Ioi (0 : ℝ), Real.sqrt v * (t * Real.exp (-z * t)) =
        Real.sqrt v / z ^ 2 := by
      rw [integral_const_mul, integral_mul_exp_neg_mul hz]; ring
    rw [← hmul_int]
    apply setIntegral_mono_on (integrableOn_deltaGauss_integrand hz (le_of_lt hv))
      ((integrableOn_mul_exp_neg_mul hz).const_mul (Real.sqrt v)) measurableSet_Ioi
    intro t ht
    rw [Set.mem_Ioi] at ht
    have h1 : 1 - Real.exp (-Real.sqrt v * t) ≤ Real.sqrt v * t := by
      linarith [Real.add_one_le_exp (-Real.sqrt v * t)]
    have h2 : Real.exp (-z * t - t ^ 2 / 2) ≤ Real.exp (-z * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)
        ≤ (Real.sqrt v * t) * Real.exp (-z * t) :=
          mul_le_mul h1 h2 (Real.exp_nonneg _) (mul_nonneg (Real.sqrt_nonneg v) (le_of_lt ht))
      _ = Real.sqrt v * (t * Real.exp (-z * t)) := by ring

/-- **Theorem 4, Step 1 (eq. (13)):** For all `v > 0` and `z ≥ 1`,
`δ_Gauss(v/2 + z√v; v) ≥ (e^{-3/2} / (2√(2π))) * (√v / (z (2z + √v))) * e^{-z²/2}`. -/
theorem delta_gauss_lower_bound {v z : ℝ} (hv : 0 < v) (hz : 1 ≤ z) :
    (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
      (Real.sqrt v / (z * (2 * z + Real.sqrt v))) * Real.exp (-z ^ 2 / 2) ≤
      deltaGauss (v / 2 + z * Real.sqrt v) v := by
  have hzpos : 0 < z := by linarith
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [deltaGauss_param hv z]
  unfold deltaGaussPosInt
  have hpref : 0 ≤ Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by positivity
  -- Restrict integral from `Ioi 0` to `Icc (1 / (2 * z)) (1 / z)`.
  let a := 1 / (2 * z)
  let b := 1 / z
  have hab : a ≤ b := by
    simp only [a, b]
    exact div_le_div_of_nonneg_left zero_le_one hzpos (by linarith)
  have ha_pos : 0 < a := by positivity
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le ha_pos ht.1
  let c := (Real.sqrt v / (2 * z + Real.sqrt v)) * Real.exp (-3 / 2)
  have hc_le : ∀ t ∈ Icc a b,
      c ≤ (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) := by
    intro t ht
    have ht1 : 1 / (2 * z) ≤ t := ht.1
    have ht2 : t ≤ 1 / z := ht.2
    -- `1 - e^{-u} ≥ u / (1 + u)` for `u = √v * t ≥ √v / (2z)`!
    -- From `e^u ≥ 1 + u`, `e^{-u} ≤ 1 / (1 + u)`, so `1 - e^{-u} ≥ u / (1 + u)`.
    let u := Real.sqrt v * t
    have hu_ge : Real.sqrt v / (2 * z) ≤ u := by
      calc Real.sqrt v / (2 * z) = Real.sqrt v * (1 / (2 * z)) := by ring
        _ ≤ Real.sqrt v * t := mul_le_mul_of_nonneg_left ht1 (le_of_lt hsqv)
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
    have h1me : u / (1 + u) ≤ 1 - Real.exp (-u) := by
      have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) hexp
      have hdiff : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [ne_of_gt (by linarith : 0 < 1 + u)]; ring
      linarith
    have hmono_u : Real.sqrt v / (2 * z + Real.sqrt v) ≤ u / (1 + u) := by
      have h1 : Real.sqrt v / (2 * z + Real.sqrt v) =
          (Real.sqrt v / (2 * z)) / (1 + Real.sqrt v / (2 * z)) := by
        field_simp [ne_of_gt hzpos, ne_of_gt (by positivity : 0 < 2 * z + Real.sqrt v)]
      rw [h1, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have h1m_ge : Real.sqrt v / (2 * z + Real.sqrt v) ≤ 1 - Real.exp (-Real.sqrt v * t) := by
      have : -Real.sqrt v * t = -u := by ring
      rw [this]; exact le_trans hmono_u h1me
    have hexp_ge : Real.exp (-3 / 2) ≤ Real.exp (-z * t - t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have hzt : z * t ≤ 1 := by
        calc z * t ≤ z * (1 / z) := mul_le_mul_of_nonneg_left ht2 (le_of_lt hzpos)
          _ = 1 := mul_one_div_cancel (ne_of_gt hzpos)
      have ht_le1 : t ≤ 1 := le_trans ht2 (div_le_one_of_le₀ hz (le_of_lt hzpos))
      have ht_nn : 0 ≤ t := le_of_lt (lt_of_lt_of_le ha_pos ht1)
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith
      linarith
    exact mul_le_mul h1m_ge hexp_ge (Real.exp_nonneg _) (le_trans (by positivity) h1m_ge)
  have hint_ge : c * (b - a) ≤
      ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) := by
    have hconst : ∫ _t in Icc a b, c = c * (b - a) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul, mul_comm]
    rw [← hconst]
    calc ∫ _t in Icc a b, c
        ≤ ∫ t in Icc a b, (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            ((integrableOn_deltaGauss_integrand hzpos (le_of_lt hv)).mono_set hsub)
            measurableSet_Icc hc_le
      _ ≤ ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) :=
          setIntegral_mono_set (integrableOn_deltaGauss_integrand hzpos (le_of_lt hv))
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [Set.mem_Ioi] at ht
              have h1 : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
                have : Real.exp (-Real.sqrt v * t) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith)
                linarith
              exact mul_nonneg h1 (Real.exp_nonneg _))
            (Eventually.of_forall hsub)
  have hba : b - a = 1 / (2 * z) := by
    simp only [a, b]; field_simp [ne_of_gt hzpos]; ring
  calc (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
        (Real.sqrt v / (z * (2 * z + Real.sqrt v))) * Real.exp (-z ^ 2 / 2)
      = (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (c * (b - a)) := by
        rw [hba]; simp only [c]
        have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        have h2 : 2 * z + Real.sqrt v ≠ 0 := ne_of_gt (by positivity)
        field_simp [ne_of_gt hzpos, h1, h2]
    _ ≤ (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hint_ge hpref

/-! ## Monotonicity of `δ_Gauss` and Mills Ratio Bounds for `Φ(-z)` -/

lemma deltaGauss_antitone {v : ℝ} (hv : 0 < v) :
    AntitoneOn (fun ε => deltaGauss ε v) (Ioi (v / 2)) := by
  intro ε₁ hε1 ε₂ hε2 hle
  rw [Set.mem_Ioi] at hε1 hε2
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  let z₁ := (ε₁ - v / 2) / Real.sqrt v
  let z₂ := (ε₂ - v / 2) / Real.sqrt v
  have hz1 : 0 < z₁ := div_pos (by linarith) hsqv
  have hz2 : 0 < z₂ := div_pos (by linarith) hsqv
  have hzle : z₁ ≤ z₂ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hsqv)
  change deltaGaussPosInt z₂ v ≤ deltaGaussPosInt z₁ v
  unfold deltaGaussPosInt
  have hpref_le : Real.exp (-z₂ ^ 2 / 2) / Real.sqrt (2 * Real.pi) ≤
      Real.exp (-z₁ ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_le : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z₂ * t - t ^ 2 / 2) ≤
      ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z₁ * t - t ^ 2 / 2) := by
    apply setIntegral_mono_on (integrableOn_deltaGauss_integrand hz2 (le_of_lt hv))
      (integrableOn_deltaGauss_integrand hz1 (le_of_lt hv)) measurableSet_Ioi
    intro t ht
    rw [Set.mem_Ioi] at ht
    have h1 : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
      have : Real.exp (-Real.sqrt v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h1
  have hint_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z₂ * t - t ^ 2 / 2) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    rw [Set.mem_Ioi] at ht
    have h1 : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
      have : Real.exp (-Real.sqrt v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    exact mul_nonneg h1 (Real.exp_nonneg _)
  exact mul_le_mul hpref_le hint_le hint_nn (by positivity)

lemma integrable_stdNormalPDF : Integrable stdNormalPDF volume := by
  unfold stdNormalPDF
  have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) / Real.sqrt (2 * Real.pi) := by
    ext t; congr 2; ring
  rw [heq]
  exact h.div_const _

/-- Rewrite `Φ(-z) = (e^{-z²/2} / √(2π)) * ∫_0^∞ e^{-zt - t²/2} dt`. -/
lemma stdNormalCDF_neg_eq (z : ℝ) :
    stdNormalCDF (-z) = (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-z * t - t ^ 2 / 2) := by
  unfold stdNormalCDF stdNormalPDF
  -- Change of variables `s = -z - t`, i.e. `t = -z - s`: `Iic (-z)` maps to `Ici 0`, same integral as `Ioi 0`.
  have h1 : ∫ s in Iic (-z), Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * Real.pi) =
      ∫ t in Ici (0 : ℝ), Real.exp (-(-z - t) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    have hmp := Measure.measurePreserving_sub_left volume (-z)
    have hpre : (fun t => -z - t) ⁻¹' Iic (-z) = Ici (0 : ℝ) := by
      ext t; simp [sub_le_self_iff]
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft (-z)) _ _).symm
  rw [h1, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [← mul_div_right_comm, ← Real.exp_add]
  congr 2; ring

/-- Standard normal upper tail bound: for `z > 0`, `Φ(-z) ≤ (1 / (√(2π) * z)) * e^{-z²/2}`. -/
theorem stdNormalCDF_tail_upper {z : ℝ} (hz : 0 < z) :
    stdNormalCDF (-z) ≤ (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 / z) := by
  rw [stdNormalCDF_neg_eq z]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_exp_neg_mul hz]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-z * t - t ^ 2 / 2)) (Ioi 0) volume := by
    refine (integrableOn_exp_neg_mul hz).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  apply setIntegral_mono_on hint (integrableOn_exp_neg_mul hz) measurableSet_Ioi
  intro t _
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Standard normal lower tail bound: for `z ≥ 1`, `Φ(-z) ≥ (e^{-3/2} / (2√(2π) * z)) * e^{-z²/2}`. -/
theorem stdNormalCDF_tail_lower {z : ℝ} (hz : 1 ≤ z) :
    (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) * (1 / z) * Real.exp (-z ^ 2 / 2) ≤
      stdNormalCDF (-z) := by
  have hzpos : 0 < z := by linarith
  rw [stdNormalCDF_neg_eq z]
  let a := 1 / (2 * z)
  let b := 1 / z
  have hab : a ≤ b := div_le_div_of_nonneg_left zero_le_one hzpos (by linarith)
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le (by positivity) ht.1
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-z * t - t ^ 2 / 2)) (Ioi 0) volume := by
    refine (integrableOn_exp_neg_mul hzpos).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_ge : Real.exp (-3 / 2) * (b - a) ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-z * t - t ^ 2 / 2) := by
    have hconst : ∫ _t in Icc a b, Real.exp (-3 / 2) = Real.exp (-3 / 2) * (b - a) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul, mul_comm]
    rw [← hconst]
    calc ∫ _t in Icc a b, Real.exp (-3 / 2)
        ≤ ∫ t in Icc a b, Real.exp (-z * t - t ^ 2 / 2) := by
          apply setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc
          intro t ht
          apply Real.exp_le_exp.mpr
          have hzt : z * t ≤ 1 := by
            calc z * t ≤ z * (1 / z) := mul_le_mul_of_nonneg_left ht.2 (le_of_lt hzpos)
              _ = 1 := mul_one_div_cancel (ne_of_gt hzpos)
          have ht_le1 : t ≤ 1 := le_trans ht.2 (div_le_one_of_le₀ hz (le_of_lt hzpos))
          have ht_nn : 0 ≤ t := le_of_lt (lt_of_lt_of_le (by positivity) ht.1)
          have ht2_le : t ^ 2 ≤ 1 := by nlinarith
          linarith
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-z * t - t ^ 2 / 2) :=
          setIntegral_mono_set hint (Eventually.of_forall (fun _ => Real.exp_nonneg _))
            (Eventually.of_forall hsub)
  have hba : b - a = 1 / (2 * z) := by
    simp only [a, b]; field_simp [ne_of_gt hzpos]; ring
  calc (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) * (1 / z) * Real.exp (-z ^ 2 / 2)
      = (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (Real.exp (-3 / 2) * (b - a)) := by
        rw [hba]; ring
    _ ≤ (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-z * t - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hint_ge (by positivity)

lemma deltaGauss_le_stdNormalCDF {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    deltaGauss (v / 2 + z * Real.sqrt v) v ≤ stdNormalCDF (-z) := by
  rw [deltaGauss_param hv z, stdNormalCDF_neg_eq z]
  unfold deltaGaussPosInt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-z * t - t ^ 2 / 2)) (Ioi 0) volume := by
    refine (integrableOn_exp_neg_mul hz).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  apply setIntegral_mono_on (integrableOn_deltaGauss_integrand hz (le_of_lt hv)) hint measurableSet_Ioi
  intro t _
  have h1 : 1 - Real.exp (-Real.sqrt v * t) ≤ 1 := by linarith [Real.exp_pos (-Real.sqrt v * t)]
  nlinarith [Real.exp_nonneg (-z * t - t ^ 2 / 2)]

/-- Helper: at `z = 1`, the lower bound of eq. (13) strictly exceeds `δ_g` whenever
`η * log(1/δ_g) > 5` and `v ≥ δ_g^{2(1-η)}`. -/
lemma delta_gauss_lb_gt_at_one {δ_g v η : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hL : 5 < η * Real.log (1 / δ_g))
    (hv : δ_g ^ (2 * (1 - η)) ≤ v) :
    δ_g < (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
      (Real.sqrt v / (1 * (2 * 1 + Real.sqrt v))) * Real.exp (-1 ^ 2 / 2) := by
  let L := Real.log (1 / δ_g)
  have hLpos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) hv
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
  have hlog_δ : Real.log δ_g = -L := by simp [L, one_div, Real.log_inv]
  have hsqrt_v_ge : Real.exp (-(1 - η) * L) ≤ Real.sqrt v := by
    have hpow : Real.exp (-2 * (1 - η) * L) = δ_g ^ (2 * (1 - η)) := by
      rw [Real.rpow_def_of_pos hδ0, hlog_δ]; congr 1; ring
    rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos (-(1 - η) * L)))]
    apply Real.sqrt_le_sqrt
    rw [← Real.exp_nat_mul]
    calc Real.exp ((2 : ℕ) * (-(1 - η) * L))
        = Real.exp (-2 * (1 - η) * L) := by congr 1; push_cast; ring
      _ = δ_g ^ (2 * (1 - η)) := hpow
      _ ≤ v := hv
  have hfrac_ge : Real.exp (-(1 - η) * L) / 3 ≤ Real.sqrt v / (1 * (2 * 1 + Real.sqrt v)) := by
    by_cases h1 : Real.sqrt v ≤ 1
    · calc Real.exp (-(1 - η) * L) / 3
          ≤ Real.sqrt v / 3 := div_le_div_of_nonneg_right hsqrt_v_ge (by norm_num)
        _ ≤ Real.sqrt v / (1 * (2 * 1 + Real.sqrt v)) :=
            div_le_div_of_nonneg_left (le_of_lt hsqv) (by positivity) (by linarith)
    · push Not at h1
      have h3 : (1 : ℝ) / 3 ≤ Real.sqrt v / (1 * (2 * 1 + Real.sqrt v)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hexp_le1 : Real.exp (-(1 - η) * L) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
  have hconst : Real.exp (-5) <
      Real.exp (-3 / 2) / (6 * Real.sqrt (2 * Real.pi)) * Real.exp (-1 ^ 2 / 2) := by
    have hsq2pi : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (18 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3]; nlinarith
    have hcomb : Real.exp (-3 / 2) * Real.exp (-1 ^ 2 / 2) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-5) = Real.exp (-2) / Real.exp 3 := by rw [← Real.exp_sub]; congr 1; ring
      _ < Real.exp (-2) / (6 * Real.sqrt (2 * Real.pi)) :=
          div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
      _ = Real.exp (-3 / 2) / (6 * Real.sqrt (2 * Real.pi)) * Real.exp (-1 ^ 2 / 2) := by
          rw [← hcomb]; ring
  have hδ_eq : δ_g = Real.exp (-L) := by rw [← hlog_δ, Real.exp_log hδ0]
  calc δ_g = Real.exp (-L) := hδ_eq
    _ = Real.exp (-(η * L)) * Real.exp (-(1 - η) * L) := by
        rw [← Real.exp_add]; congr 1; ring
    _ < Real.exp (-5) * Real.exp (-(1 - η) * L) :=
        mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos _)
    _ < (Real.exp (-3 / 2) / (6 * Real.sqrt (2 * Real.pi)) * Real.exp (-1 ^ 2 / 2)) *
          Real.exp (-(1 - η) * L) :=
        mul_lt_mul_of_pos_right hconst (Real.exp_pos _)
    _ = (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
          (Real.exp (-(1 - η) * L) / 3) * Real.exp (-1 ^ 2 / 2) := by ring
    _ ≤ (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
          (Real.sqrt v / (1 * (2 * 1 + Real.sqrt v))) * Real.exp (-1 ^ 2 / 2) := by
        have h1 : 0 ≤ Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi)) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge h1) (Real.exp_nonneg _)

/-- Helper: `δ_Gauss(ε; v) ≥ δ_Gauss(v/2 + √v; v)` for all `ε ≤ v/2 + √v`. -/
lemma deltaGauss_ge_at_one {v ε : ℝ} (hv : 0 < v) (hε : ε ≤ v / 2 + 1 * Real.sqrt v) :
    deltaGauss (v / 2 + 1 * Real.sqrt v) v ≤ deltaGauss ε v := by
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  by_cases hmid : v / 2 < ε
  · exact deltaGauss_antitone hv hmid (show v / 2 < v / 2 + 1 * Real.sqrt v by linarith) hε
  · push Not at hmid
    let zε := (ε - v / 2) / Real.sqrt v
    have hzε : zε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hsqv)
    rw [deltaGauss_param hv 1]
    change deltaGaussPosInt 1 v ≤ deltaGaussPosInt zε v
    unfold deltaGaussPosInt
    rw [← integral_const_mul, ← integral_const_mul]
    have hint_any : ∀ w : ℝ, IntegrableOn (fun t : ℝ =>
        (Real.exp (-w ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-w * t - t ^ 2 / 2))) (Ioi 0) volume := by
      intro w
      have hgauss : Integrable (fun t : ℝ => stdNormalPDF (t + w)) volume :=
        integrable_stdNormalPDF.comp_add_right w
      refine (hgauss.integrableOn).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Set.mem_Ioi] at ht
      have h1 : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
        have : Real.exp (-Real.sqrt v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      have h2 : 1 - Real.exp (-Real.sqrt v * t) ≤ 1 := by linarith [Real.exp_pos (-Real.sqrt v * t)]
      have hcomb : (Real.exp (-w ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * Real.exp (-w * t - t ^ 2 / 2) =
          stdNormalPDF (t + w) := by
        unfold stdNormalPDF
        rw [← mul_div_right_comm, ← Real.exp_add]
        congr 2; ring
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg h1 (Real.exp_nonneg _)))]
      calc (Real.exp (-w ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
            ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-w * t - t ^ 2 / 2))
          = (1 - Real.exp (-Real.sqrt v * t)) * stdNormalPDF (t + w) := by rw [← hcomb]; ring
        _ ≤ 1 * stdNormalPDF (t + w) :=
            mul_le_mul_of_nonneg_right h2 (by unfold stdNormalPDF; positivity)
        _ = stdNormalPDF (t + w) := one_mul _
    have hmp := measurePreserving_add_right volume (1 - zε)
    have hpre : (fun t => t + (1 - zε)) ⁻¹' Ioi (1 - zε) = Ioi (0 : ℝ) := by ext t; simp
    have hshift_eq : ∫ t in Ioi (1 - zε),
        (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-zε * t - t ^ 2 / 2)) =
        ∫ t in Ioi (0 : ℝ),
        (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ((1 - Real.exp (-Real.sqrt v * (t + (1 - zε)))) *
          Real.exp (-zε * (t + (1 - zε)) - (t + (1 - zε)) ^ 2 / 2)) := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (1 - zε)) _ _).symm
    have hshift_int : IntegrableOn (fun t : ℝ =>
        (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ((1 - Real.exp (-Real.sqrt v * (t + (1 - zε)))) *
          Real.exp (-zε * (t + (1 - zε)) - (t + (1 - zε)) ^ 2 / 2))) (Ioi 0) volume := by
      have h1 := (hint_any zε).mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ 1 - zε))
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight (1 - zε))).mpr h1
    calc ∫ t in Ioi (0 : ℝ), (Real.exp (-1 ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-1 * t - t ^ 2 / 2))
        ≤ ∫ t in Ioi (0 : ℝ), (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          ((1 - Real.exp (-Real.sqrt v * (t + (1 - zε)))) *
            Real.exp (-zε * (t + (1 - zε)) - (t + (1 - zε)) ^ 2 / 2)) := by
          apply setIntegral_mono_on (hint_any 1) hshift_int measurableSet_Ioi
          intro t ht
          rw [Set.mem_Ioi] at ht
          have hexp_eq : Real.exp (-zε ^ 2 / 2) * Real.exp (-zε * (t + (1 - zε)) - (t + (1 - zε)) ^ 2 / 2) =
              Real.exp (-1 ^ 2 / 2) * Real.exp (-1 * t - t ^ 2 / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have h1m_le : 1 - Real.exp (-Real.sqrt v * t) ≤ 1 - Real.exp (-Real.sqrt v * (t + (1 - zε))) := by
            have : Real.exp (-Real.sqrt v * (t + (1 - zε))) ≤ Real.exp (-Real.sqrt v * t) :=
              Real.exp_le_exp.mpr (by nlinarith)
            linarith
          have hL : (Real.exp (-1 ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
              ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-1 * t - t ^ 2 / 2)) =
              (1 - Real.exp (-Real.sqrt v * t)) *
              (Real.exp (-1 ^ 2 / 2) * Real.exp (-1 * t - t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by ring
          have hR : (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
              ((1 - Real.exp (-Real.sqrt v * (t + (1 - zε)))) *
                Real.exp (-zε * (t + (1 - zε)) - (t + (1 - zε)) ^ 2 / 2)) =
              (1 - Real.exp (-Real.sqrt v * (t + (1 - zε)))) *
              (Real.exp (-zε ^ 2 / 2) * Real.exp (-zε * (t + (1 - zε)) - (t + (1 - zε)) ^ 2 / 2) /
                Real.sqrt (2 * Real.pi)) := by ring
          rw [hL, hR, hexp_eq]
          exact mul_le_mul_of_nonneg_right h1m_le (by positivity)
      _ = ∫ t in Ioi (1 - zε), (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-zε * t - t ^ 2 / 2)) := hshift_eq.symm
      _ ≤ ∫ t in Ioi (0 : ℝ), (Real.exp (-zε ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          ((1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-zε * t - t ^ 2 / 2)) :=
          setIntegral_mono_set (hint_any zε)
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [Set.mem_Ioi] at ht
              have h1 : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
                have : Real.exp (-Real.sqrt v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
                linarith
              exact mul_nonneg (by positivity) (mul_nonneg h1 (Real.exp_nonneg _)))
            (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))

/-- `OPT_Gauss δ_g v` lower and upper bounds in terms of `L = log(1/δ_g)` and
`L_v = L - (1/2) max(0, log(1/v))` (eq. (14) of `main.tex`). -/
theorem opt_gauss_z_bounds {δ_g v η : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hL : 5 < η * Real.log (1 / δ_g))
    (hv : δ_g ^ (2 * (1 - η)) ≤ v) :
    let L := Real.log (1 / δ_g)
    let Lv := L - (1 / 2) * max 0 (Real.log (1 / v))
    let z := (OPT_Gauss δ_g v - v / 2) / Real.sqrt v
    1 < z ∧ z ≤ Real.sqrt (2 * L) ∧
    Lv - Real.log (8 * L) - 3 / 2 - Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ z ^ 2 / 2 := by
  intro L Lv z
  have hLpos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) hv
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
  have hlog_δ : Real.log δ_g = -L := by simp [L, one_div, Real.log_inv]
  have hlb1 := delta_gauss_lb_gt_at_one hδ0 hδ1 hη0 hη1 hL hv
  have hdg1_gt : δ_g < deltaGauss (v / 2 + 1 * Real.sqrt v) v :=
    lt_of_lt_of_le hlb1 (delta_gauss_lower_bound hvpos le_rfl)
  have hgt_all : ∀ ε, ε ≤ v / 2 + 1 * Real.sqrt v → δ_g < deltaGauss ε v :=
    fun ε hε => lt_of_lt_of_le hdg1_gt (deltaGauss_ge_at_one hvpos hε)
  have hz_hi_ge1 : 1 ≤ Real.sqrt (2 * L) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    have : 5 < L := by nlinarith
    linarith
  have hdg_hi_le : deltaGauss (v / 2 + Real.sqrt (2 * L) * Real.sqrt v) v ≤ δ_g := by
    have hub := delta_gauss_upper_bound hvpos (lt_of_lt_of_le zero_lt_one hz_hi_ge1)
    have h1 : Real.exp (-(Real.sqrt (2 * L)) ^ 2 / 2) = δ_g := by
      rw [Real.sq_sqrt (by linarith), show -(2 * L) / 2 = Real.log δ_g by linarith, Real.exp_log hδ0]
    have h2 : min (1 / Real.sqrt (2 * L)) (Real.sqrt v / (Real.sqrt (2 * L)) ^ 2) ≤ 1 :=
      le_trans (min_le_left _ _) ((div_le_one (by linarith)).mpr hz_hi_ge1)
    have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    calc deltaGauss (v / 2 + Real.sqrt (2 * L) * Real.sqrt v) v
        ≤ (Real.exp (-(Real.sqrt (2 * L)) ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
            min (1 / Real.sqrt (2 * L)) (Real.sqrt v / (Real.sqrt (2 * L)) ^ 2) := hub
      _ ≤ (δ_g / 1) * 1 := by
          rw [h1]
          exact mul_le_mul (div_le_div_of_nonneg_left (le_of_lt hδ0) zero_lt_one hsq2pi) h2
            (le_min (by positivity) (by positivity)) (by positivity)
      _ = δ_g := by ring
  let S := {ε : ℝ | 0 ≤ ε ∧ deltaGauss ε v ≤ δ_g}
  have hS_ne : S.Nonempty := ⟨v / 2 + Real.sqrt (2 * L) * Real.sqrt v, by positivity, hdg_hi_le⟩
  have hOPT_le : OPT_Gauss δ_g v ≤ v / 2 + Real.sqrt (2 * L) * Real.sqrt v :=
    csInf_le ⟨0, fun ε hε => hε.1⟩ ⟨by positivity, hdg_hi_le⟩
  have hOPT_ge1 : v / 2 + 1 * Real.sqrt v ≤ OPT_Gauss δ_g v := by
    apply le_csInf hS_ne
    intro ε hε
    by_contra hlt; push Not at hlt
    linarith [hgt_all ε (le_of_lt hlt), hε.2]
  have hz_ge1 : 1 ≤ z := by simp only [z, le_div_iff₀ hsqv]; linarith
  have hz_le : z ≤ Real.sqrt (2 * L) := by simp only [z, div_le_iff₀ hsqv]; linarith
  have hOPT_eq : OPT_Gauss δ_g v = v / 2 + z * Real.sqrt v := by
    simp only [z]; field_simp [ne_of_gt hsqv]; ring
  have hdg_of_gt : ∀ z' : ℝ, z < z' → deltaGauss (v / 2 + z' * Real.sqrt v) v ≤ δ_g := by
    intro z' hz'
    have hlt : OPT_Gauss δ_g v < v / 2 + z' * Real.sqrt v := by rw [hOPT_eq]; nlinarith
    obtain ⟨ε, hεS, hεlt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    have hε_gt : v / 2 < ε := by
      by_contra hle'; push Not at hle'
      linarith [hgt_all ε (by linarith), hεS.2]
    exact le_trans (deltaGauss_antitone hvpos hε_gt (show v / 2 < v / 2 + z' * Real.sqrt v by nlinarith) (le_of_lt hεlt)) hεS.2
  have hz_gt1 : 1 < z := by
    by_contra hle; push Not at hle
    have hz1 : z = 1 := le_antisymm hle hz_ge1
    let f : ℝ → ℝ := fun γ =>
      (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
        (Real.sqrt v / ((1 + γ) * (2 * (1 + γ) + Real.sqrt v))) * Real.exp (-(1 + γ) ^ 2 / 2)
    have hf0 : δ_g < f 0 := by simpa [f] using hlb1
    have hcont : ContinuousAt f 0 := by unfold f; fun_prop (disch := positivity)
    have hev := hcont.tendsto.eventually (lt_mem_nhds hf0)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨r, hr, hfr⟩
    have hγ_pos : 0 < r / 2 := by linarith
    have hdist : dist (r / 2) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; linarith
    have h1 : δ_g < f (r / 2) := hfr hdist
    have h2 : f (r / 2) ≤ deltaGauss (v / 2 + (1 + r / 2) * Real.sqrt v) v :=
      delta_gauss_lower_bound hvpos (by linarith)
    have h3 : deltaGauss (v / 2 + (1 + r / 2) * Real.sqrt v) v ≤ δ_g :=
      hdg_of_gt (1 + r / 2) (by linarith)
    linarith
  have hz2_lb : Lv - Real.log (8 * L) - 3 / 2 - Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ z ^ 2 / 2 := by
    have hfor : ∀ γ : ℝ, 0 < γ → γ ≤ Real.sqrt (2 * L) / 10 →
        Lv - Real.log (8 * L) - 3 / 2 - Real.log (2 * Real.sqrt (2 * Real.pi)) ≤ (z + γ) ^ 2 / 2 := by
      intro γ hγ hγle
      let z' := z + γ
      have hz'_ge1 : 1 ≤ z' := by linarith
      have hz'_le : z' ≤ (11 / 10 : ℝ) * Real.sqrt (2 * L) := by linarith
      have h3z'2 : 3 * z' ^ 2 ≤ 8 * L := by
        have hsq : z' ^ 2 ≤ ((11 / 10 : ℝ) * Real.sqrt (2 * L)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hz'_le 2
        rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
        linarith
      have hlb := le_trans (delta_gauss_lower_bound hvpos hz'_ge1) (hdg_of_gt z' (by linarith))
      have hdenom_le : z' * (2 * z' + Real.sqrt v) / Real.sqrt v ≤
          8 * L * Real.exp ((1 / 2) * max 0 (Real.log (1 / v))) := by
        have hsplit : z' * (2 * z' + Real.sqrt v) / Real.sqrt v = 2 * z' ^ 2 / Real.sqrt v + z' := by
          field_simp [ne_of_gt hsqv]
        rw [hsplit]
        by_cases hv1 : 1 ≤ v
        · have hsq1 : 1 ≤ Real.sqrt v := by rw [Real.le_sqrt zero_le_one (le_of_lt hvpos)]; linarith
          have hlog0 : Real.log (1 / v) ≤ 0 :=
            Real.log_nonpos (by positivity) ((div_le_one hvpos).mpr hv1)
          rw [max_eq_left hlog0, mul_zero, Real.exp_zero, mul_one]
          have h1 : 2 * z' ^ 2 / Real.sqrt v ≤ 2 * z' ^ 2 := div_le_self (by positivity) hsq1
          have h2 : z' ≤ z' ^ 2 := by nlinarith
          linarith
        · push Not at hv1
          have hsq1 : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_one]; exact le_of_lt hv1
          have hlog0 : 0 ≤ Real.log (1 / v) :=
            Real.log_nonneg ((one_le_div hvpos).mpr (le_of_lt hv1))
          rw [max_eq_right hlog0]
          have hexp_inv : Real.exp ((1 / 2) * Real.log (1 / v)) = 1 / Real.sqrt v := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hvpos, one_div (Real.exp _), ← Real.exp_neg,
              one_div v, Real.log_inv]
            congr 1; ring
          rw [hexp_inv]
          have h1 : z' ≤ z' ^ 2 / Real.sqrt v := by rw [le_div_iff₀ hsqv]; nlinarith
          have h2 : 2 * z' ^ 2 / Real.sqrt v + z' ^ 2 / Real.sqrt v = 3 * z' ^ 2 / Real.sqrt v := by ring
          have h3 : 3 * z' ^ 2 / Real.sqrt v ≤ 8 * L * (1 / Real.sqrt v) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right h3z'2 (le_of_lt hsqv)
          linarith
      have hlb_pos : 0 < (Real.exp (-3 / 2) / (2 * Real.sqrt (2 * Real.pi))) *
          (Real.sqrt v / (z' * (2 * z' + Real.sqrt v))) * Real.exp (-z' ^ 2 / 2) := by positivity
      have hlog_le := Real.log_le_log hlb_pos hlb
      rw [hlog_δ, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_exp, Real.log_exp] at hlog_le
      have hlog_denom : Real.log (z' * (2 * z' + Real.sqrt v)) - Real.log (Real.sqrt v) ≤
          Real.log (8 * L) + (1 / 2) * max 0 (Real.log (1 / v)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        calc Real.log (z' * (2 * z' + Real.sqrt v) / Real.sqrt v)
            ≤ Real.log (8 * L * Real.exp ((1 / 2) * max 0 (Real.log (1 / v)))) :=
              Real.log_le_log (by positivity) hdenom_le
          _ = Real.log (8 * L) + (1 / 2) * max 0 (Real.log (1 / v)) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
      simp only [Lv]
      linarith
    by_contra hlt; push Not at hlt
    set gap := Lv - Real.log (8 * L) - 3 / 2 - Real.log (2 * Real.sqrt (2 * Real.pi)) - z ^ 2 / 2
    have hgap : 0 < gap := sub_pos.mpr hlt
    let γ := min (Real.sqrt (2 * L) / 10) (min 1 (gap / (2 * z + 2)))
    have hγ_pos : 0 < γ := lt_min (by positivity) (lt_min one_pos (by positivity))
    have hγ_le1 : γ ≤ Real.sqrt (2 * L) / 10 := min_le_left _ _
    have hγ_le2 : γ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hγ_le3 : γ ≤ gap / (2 * z + 2) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hbound := hfor γ hγ_pos hγ_le1
    have hquad : (z + γ) ^ 2 / 2 - z ^ 2 / 2 ≤ γ * (2 * z + 2) / 2 := by
      have hsq : γ ^ 2 ≤ γ := by nlinarith only [hγ_pos, hγ_le2]
      have h1 : (z + γ) ^ 2 / 2 - z ^ 2 / 2 = γ * z + γ ^ 2 / 2 := by ring
      have h2 : γ * (2 * z + 2) / 2 = γ * z + γ := by ring
      linarith only [hsq, hγ_pos, h1, h2]
    have hmul : γ * (2 * z + 2) ≤ gap := (le_div_iff₀ (by linarith only [hz_gt1])).mp hγ_le3
    have hgap_def : Lv - Real.log (8 * L) - 3 / 2 - Real.log (2 * Real.sqrt (2 * Real.pi)) =
        z ^ 2 / 2 + gap := by simp only [gap]; ring
    linarith only [hbound, hquad, hmul, hgap_def, hgap]
  exact ⟨hz_gt1, hz_le, hz2_lb⟩

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
