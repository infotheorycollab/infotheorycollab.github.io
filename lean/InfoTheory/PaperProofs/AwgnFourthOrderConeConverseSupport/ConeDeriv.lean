import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiability and Quantile Properties of `F_W`, `F_S`, and `F_n`

Proves from scratch in Mathlib:
- `hasDerivAt_F_W`, `f_W_pos`, `F_W_strictMono`, `F_W_tendsto_zero_atBot`, `F_W_tendsto_one_atTop`
- `hasDerivAt_F_S`, `F_S_strictMonoOn`, `F_S_sub_eq_integral`, `one_sub_F_S_eq_integral`
- `hasDerivAt_F_n`, `F_n_strictMonoOn`, `F_n_j_n`, `j_n_pos`, `q_n_mem_Ioo`
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. Properties of `varsigma` and `varsigma_inv` -/

lemma hasDerivAt_varsigma (w : ℝ) :
    HasDerivAt varsigma ((1 + w ^ 2) ^ (-(3 / 2 : ℝ))) w := by
  have h1 : 0 < 1 + w ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (w / Real.sqrt (1 + w ^ 2)) w := by
    have h := (((hasDerivAt_id' w).pow 2).const_add 1).sqrt h1.ne'
    convert h using 1
    simp only [Pi.pow_apply]
    field_simp [(Real.sqrt_pos.mpr h1).ne']
    ring
  have hdiv := (hasDerivAt_id' w).div hsq (Real.sqrt_pos.mpr h1).ne'
  convert hdiv using 1
  · ext x; rfl
  · have hsqrt_sq : (Real.sqrt (1 + w ^ 2)) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (le_of_lt h1)
    have h_rpow : (1 + w ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / ((1 + w ^ 2) * Real.sqrt (1 + w ^ 2)) := by
      rw [Real.rpow_neg (le_of_lt h1), one_div]
      congr 1
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add h1, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h_rpow]
    field_simp [(Real.sqrt_pos.mpr h1).ne', h1.ne']
    rw [hsqrt_sq]
    ring

lemma hasDerivAt_varsigma_inv {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt varsigma_inv ((1 - s ^ 2) ^ (-(3 / 2 : ℝ))) s := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
    have h := (((hasDerivAt_id' s).pow 2).const_sub 1).sqrt h1.ne'
    convert h using 1
    simp only [Pi.pow_apply]
    field_simp [(Real.sqrt_pos.mpr h1).ne']
    ring
  have hdiv := (hasDerivAt_id' s).div hsq (Real.sqrt_pos.mpr h1).ne'
  convert hdiv using 1
  · ext x; rfl
  · have hsqrt_sq : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (le_of_lt h1)
    have h_rpow : (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) := by
      rw [Real.rpow_neg (le_of_lt h1), one_div]
      congr 1
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add h1, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h_rpow]
    field_simp [(Real.sqrt_pos.mpr h1).ne', h1.ne']
    rw [hsqrt_sq]
    ring

lemma varsigma_inv_varsigma (w : ℝ) : varsigma_inv (varsigma w) = w := by
  unfold varsigma_inv varsigma
  have h1 : 0 < 1 + w ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + w ^ 2)) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (le_of_lt h1)
  have hsub : 1 - (w / Real.sqrt (1 + w ^ 2)) ^ 2 = 1 / (1 + w ^ 2) := by
    rw [div_pow, hsq]; field_simp [h1.ne']; ring
  rw [hsub, Real.sqrt_div (by norm_num), Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr h1).ne']

lemma varsigma_varsigma_inv {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : varsigma (varsigma_inv s) = s := by
  unfold varsigma varsigma_inv
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (le_of_lt h1)
  have hadd : 1 + (s / Real.sqrt (1 - s ^ 2)) ^ 2 = 1 / (1 - s ^ 2) := by
    rw [div_pow, hsq]; field_simp [h1.ne']; ring
  rw [hadd, Real.sqrt_div (by norm_num), Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr h1).ne']

lemma varsigma_sqrt_P {P : ℝ} (hP : 0 < P) : varsigma (Real.sqrt P) = c_star P := by
  unfold varsigma c_star
  rw [Real.sq_sqrt (le_of_lt hP), ← Real.sqrt_div (le_of_lt hP)]

lemma varsigma_inv_tendsto_atBot : Tendsto varsigma_inv (𝓝[>] (-1 : ℝ)) atBot := by
  have hden : Tendsto (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (𝓝[>] (-1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - s ^ 2)) := by fun_prop
      have h := hcont.tendsto (-1 : ℝ)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with s hs
      exact Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
  have hinv : Tendsto (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹) (𝓝[>] (-1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hnum : Tendsto (fun s : ℝ => -s) (𝓝[>] (-1 : ℝ)) (𝓝 1) := by
    have h := (continuous_neg.tendsto (-1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
    simpa using h
  have hpos := Filter.Tendsto.pos_mul_atTop one_pos hnum hinv
  exact (tendsto_neg_atTop_atBot.comp hpos).congr fun s => by
    simp only [Function.comp_apply, varsigma_inv, neg_mul, neg_neg, div_eq_mul_inv]

lemma varsigma_inv_tendsto_atTop : Tendsto varsigma_inv (𝓝[<] (1 : ℝ)) atTop := by
  have hden : Tendsto (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - s ^ 2)) := by fun_prop
      have h := hcont.tendsto (1 : ℝ)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with s hs
      exact Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
  have hinv : Tendsto (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hnum : Tendsto (fun s : ℝ => s) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact (Filter.Tendsto.pos_mul_atTop one_pos hnum hinv).congr
    fun s => by unfold varsigma_inv; rw [div_eq_mul_inv]

/-! ### 2. `chiSqPDF` Integrability and `F_W` / `f_W` Regularity -/

lemma integrableOn_chiSqPDF {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (chiSqPDF k) (Ioi 0) volume := by
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have hgam := Real.GammaIntegral_convergent hk_pos
  have h_eq : EqOn (chiSqPDF k)
      (fun h => (2 * Real.Gamma ((k : ℝ) / 2))⁻¹ * (Real.exp (-((1 / 2 : ℝ) * h)) * ((1 / 2 : ℝ) * h) ^ ((k : ℝ) / 2 - 1)))
      (Ioi 0) := by
    intro h hh
    unfold chiSqPDF
    simp only [hh.out, ↓reduceIte]
    rw [Real.mul_rpow (by norm_num) (le_of_lt hh.out), one_div, Real.inv_rpow (by norm_num)]
    have h2 : (2 : ℝ) ^ ((k : ℝ) / 2 - 1) = (2 : ℝ) ^ ((k : ℝ) / 2) * 2⁻¹ := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv]
    rw [h2]
    have hdiv : -(2⁻¹ * h) = -h / 2 := by ring
    rw [hdiv]
    have h2ne : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hgne : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    field_simp [h2ne, hgne]
  have h_int : IntegrableOn
      (fun h : ℝ => Real.exp (-((1 / 2 : ℝ) * h)) * ((1 / 2 : ℝ) * h) ^ ((k : ℝ) / 2 - 1))
      (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hgam ⊢
    have hcomp := hgam.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    refine hcomp.congr (Filter.Eventually.of_forall fun h => ?_)
    by_cases hh : 0 < h
    · simp [Set.indicator, hh]
    · simp [Set.indicator, hh]
  have h_c : IntegrableOn
      (fun h => (2 * Real.Gamma ((k : ℝ) / 2))⁻¹ *
        (Real.exp (-((1 / 2 : ℝ) * h)) * ((1 / 2 : ℝ) * h) ^ ((k : ℝ) / 2 - 1)))
      (Ioi 0) volume := h_int.const_mul _
  exact h_c.congr_fun (fun h hh => (h_eq hh).symm) measurableSet_Ioi

lemma integrableOn_sqrt_mul_chiSqPDF {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun h : ℝ => Real.sqrt h * chiSqPDF k h) (Ioi 0) volume := by
  have h_h : IntegrableOn (fun h : ℝ => h * chiSqPDF k h) (Ioi 0) volume := by
    have h_eq : EqOn (fun h : ℝ => h * chiSqPDF k h) (fun h => (k : ℝ) * chiSqPDF (k + 2) h) (Ioi 0) := by
      intro h hh
      unfold chiSqPDF
      simp only [hh.out, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
      have hcast : ((k + 2 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 := by push_cast; ring
      rw [hcast, Real.Gamma_add_one hk_pos.ne', Real.rpow_add two_pos, Real.rpow_one]
      have hpow : h * h ^ ((k : ℝ) / 2 - 1) = h ^ ((k : ℝ) / 2 + 1 - 1) := by
        have h1 : h * h ^ ((k : ℝ) / 2 - 1) = h ^ (1 : ℝ) * h ^ ((k : ℝ) / 2 - 1) := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hh.out]; ring_nf
      have h2 : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hg : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      calc
        h * ((2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * h ^ ((k : ℝ) / 2 - 1) * Real.exp (-h / 2))
          = (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * (h * h ^ ((k : ℝ) / 2 - 1)) * Real.exp (-h / 2) := by ring
        _ = (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))⁻¹ * h ^ ((k : ℝ) / 2 + 1 - 1) * Real.exp (-h / 2) := by rw [hpow]
        _ = (k : ℝ) * ((2 ^ ((k : ℝ) / 2) * 2 * ((k : ℝ) / 2 * Real.Gamma ((k : ℝ) / 2)))⁻¹ *
              h ^ ((k : ℝ) / 2 + 1 - 1) * Real.exp (-h / 2)) := by
            field_simp [h2, hg, hk_ne]
    have h_k2 : IntegrableOn (fun h : ℝ => (k : ℝ) * chiSqPDF (k + 2) h) (Ioi 0) volume :=
      (integrableOn_chiSqPDF (k := k + 2) (by omega)).const_mul (k : ℝ)
    exact h_k2.congr_fun (fun h hh => (h_eq hh).symm) measurableSet_Ioi
  refine Integrable.mono' ((integrableOn_chiSqPDF hk).add h_h) ?_ ?_
  · exact (Real.continuous_sqrt.measurable.aestronglyMeasurable.mul
      (integrableOn_chiSqPDF hk).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hnn : 0 ≤ chiSqPDF k h := chiSqPDF_nonneg hk h
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg h) hnn)]
    have hsq : Real.sqrt h ≤ 1 + h := by
      by_cases h1 : h ≤ 1
      · have : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr h1
        linarith [hh.out]
      · push Not at h1
        have : Real.sqrt h ≤ h := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        linarith
    simp only [Pi.add_apply]
    nlinarith

lemma hasDerivAt_F_W {P : ℝ} {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    HasDerivAt (F_W P n) (f_W P n w) w := by
  unfold F_W f_W
  have hbound_int : IntegrableOn (fun h : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt h * chiSqPDF (n - 1) h))
      (Ioi 0) volume :=
    (integrableOn_sqrt_mul_chiSqPDF (k := n - 1) (by omega)).const_mul _
  have hF_meas : ∀ w' : ℝ, AEStronglyMeasurable
      (fun h : ℝ => Phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
      (volume.restrict (Ioi 0)) := by
    intro w'
    exact ((Phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const)).aestronglyMeasurable.restrict).mul
      (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable
  have hF_int : IntegrableOn
      (fun h : ℝ => Phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
      (Ioi 0) volume := by
    refine Integrable.mono' (integrableOn_chiSqPDF (k := n - 1) (by omega)) (hF_meas w) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
    rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) hnn)]
    exact mul_le_of_le_one_left hnn (Phi_le_one _)
  have hf_meas : AEStronglyMeasurable
      (fun h : ℝ => Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
      (volume.restrict (Ioi 0)) := by
    exact (((Real.continuous_sqrt.mul
      (phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const))).aestronglyMeasurable.restrict).mul
      (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w' h => Phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
    (F' := fun w' h => Real.sqrt h * phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
    (Metric.ball_mem_nhds w one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hf_meas ?_ hbound_int ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    intro w' _
    have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg h) (le_of_lt (phi_pos _))) hnn)]
    have hphi_le : phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      unfold phi
      have hexp : Real.exp (-((w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_right (by positivity) hexp
    calc
      Real.sqrt h * phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h
        ≤ Real.sqrt h * (Real.sqrt (2 * Real.pi))⁻¹ * chiSqPDF (n - 1) h := by gcongr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt h * chiSqPDF (n - 1) h) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    intro w' _
    have hlin : HasDerivAt (fun x : ℝ => x * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) (Real.sqrt h) w' := by
      simpa using ((hasDerivAt_id' w').mul_const (Real.sqrt h)).sub_const (Real.sqrt ((n : ℝ) * P))
    have hcomp := (hasDerivAt_Phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P))).comp w' hlin
    have hmul := hcomp.mul_const (chiSqPDF (n - 1) h)
    have hval : phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * Real.sqrt h * chiSqPDF (n - 1) h =
        Real.sqrt h * phi (w' * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h := by ring
    rw [hval] at hmul
    exact hmul

lemma f_W_pos {P : ℝ} {n : ℕ} (hn : 2 ≤ n) (w : ℝ) : 0 < f_W P n w := by
  unfold f_W
  have hint : IntegrableOn
      (fun h : ℝ => Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
      (Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_sqrt_mul_chiSqPDF (k := n - 1) (by omega)).const_mul (Real.sqrt (2 * Real.pi))⁻¹) ?_ ?_
    · exact (((Real.continuous_sqrt.mul
        (phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const))).aestronglyMeasurable.restrict).mul
        (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
      have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg h) (le_of_lt (phi_pos _))) hnn)]
      have hphi_le : phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        unfold phi
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
      calc
        Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h
          ≤ Real.sqrt h * (Real.sqrt (2 * Real.pi))⁻¹ * chiSqPDF (n - 1) h := by gcongr
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt h * chiSqPDF (n - 1) h) := by ring
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg h) (le_of_lt (phi_pos _)))
          (chiSqPDF_nonneg (k := n - 1) (by omega) h))
    hint).mpr ?_
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun h : ℝ =>
      Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h) ∩ Ioi 0 := by
    intro h hh
    refine ⟨?_, hh⟩
    have h1 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh.out
    have h2 : 0 < phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) := phi_pos _
    have h3 : 0 < chiSqPDF (n - 1) h := by
      unfold chiSqPDF; simp only [hh.out, ↓reduceIte]
      have hg : 0 < Real.Gamma (((n - 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by
        have : (1 : ℕ) ≤ n - 1 := by omega
        positivity)
      have hhh : 0 < h := hh.out
      positivity
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

lemma F_W_strictMono {P : ℝ} {n : ℕ} (hn : 2 ≤ n) : StrictMono (F_W P n) :=
  strictMono_of_deriv_pos fun w => by rw [(hasDerivAt_F_W hn w).deriv]; exact f_W_pos hn w

lemma F_W_tendsto_zero_atBot {P : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (F_W P n) atBot (𝓝 0) := by
  unfold F_W
  suffices h : Tendsto (fun w => ∫ h in Ioi (0 : ℝ),
      Phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
      atBot (𝓝 (∫ _h in Ioi (0 : ℝ), (0 : ℝ))) by
    simpa using h
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (chiSqPDF (n - 1)) ?_ ?_ (integrableOn_chiSqPDF (k := n - 1) (by omega)) ?_
  · filter_upwards with w
    exact ((Phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const)).aestronglyMeasurable.restrict).mul
      (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable
  · filter_upwards with w
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
    rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) hnn)]
    exact mul_le_of_le_one_left hnn (Phi_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hsq : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh.out
    have hlin : Tendsto (fun w : ℝ => w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) atBot atBot :=
      (Filter.Tendsto.atBot_mul_const hsq tendsto_id).atBot_add tendsto_const_nhds
    simpa using (Phi_tendsto_zero_atBot.comp hlin).mul_const (chiSqPDF (n - 1) h)

lemma F_W_tendsto_one_atTop {P : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (F_W P n) atTop (𝓝 1) := by
  unfold F_W
  rw [← integral_chiSqPDF_eq_one (k := n - 1) (by omega)]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (chiSqPDF (n - 1)) ?_ ?_
    (integrableOn_chiSqPDF (k := n - 1) (by omega)) ?_
  · filter_upwards with w
    exact ((Phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const)).aestronglyMeasurable.restrict).mul
      (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable
  · filter_upwards with w
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
    rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) hnn)]
    exact mul_le_of_le_one_left hnn (Phi_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hsq : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh.out
    have hlin : Tendsto (fun w : ℝ => w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) atTop atTop :=
      (Filter.Tendsto.atTop_mul_const hsq tendsto_id).atTop_add tendsto_const_nhds
    simpa using (Phi_tendsto_one_atTop.comp hlin).mul_const (chiSqPDF (n - 1) h)

/-! ### 3. `F_S`, `F_n`, and `j_n` Regularity -/

lemma hasDerivAt_F_S {P : ℝ} {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (F_S P n) (f_S P n s) s := by
  have hcomp := (hasDerivAt_F_W (P := P) hn (varsigma_inv s)).comp s (hasDerivAt_varsigma_inv hs)
  have heq : (F_S P n) =ᶠ[𝓝 s] (fun t => F_W P n (varsigma_inv t)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    unfold F_S
    have h1 : ¬ t ≤ -1 := not_le.mpr ht.1
    have h2 : ¬ 1 ≤ t := not_le.mpr ht.2
    simp [h1, h2]
  have hf_eq : f_S P n s = f_W P n (varsigma_inv s) * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) := by
    unfold f_S; simp [abs_lt.mpr hs]
  rw [hf_eq]
  exact hcomp.congr_of_eventuallyEq heq

lemma hasDerivAt_F_n (sph : SphericalDisintegrationInput) {P : ℝ} {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F_n P n)
      (f_S P n (r_n n x) * (v_n n (r_n n x) / f_n n (r_n n x))) x := by
  have hr_mem := r_n_mem_Ioo sph hn hx
  have hcomp := (hasDerivAt_F_S (P := P) (n := n) (by omega) hr_mem).comp x (hasDerivAt_r_n sph hn hx)
  have heq : (F_n P n) =ᶠ[𝓝 x] (fun t => F_S P n (r_n n t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    unfold F_n
    have h1 : ¬ t ≤ 0 := not_le.mpr ht.out
    simp [h1]
  exact hcomp.congr_of_eventuallyEq heq

lemma F_n_strictMonoOn (sph : SphericalDisintegrationInput) {P : ℝ} {n : ℕ} (hn : 4 ≤ n) :
    StrictMonoOn (F_n P n) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_F_n sph hn hx.out).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_F_n sph hn hx.out).deriv]
    have hr := r_n_mem_Ioo sph hn hx.out
    have hfs : 0 < f_S P n (r_n n x) := by
      unfold f_S; simp only [abs_lt.mpr hr, ↓reduceIte]
      have h1 : 0 < 1 - (r_n n x) ^ 2 := by nlinarith [hr.1, hr.2]
      exact mul_pos (f_W_pos (by omega) _) (Real.rpow_pos_of_pos h1 _)
    have hvn : 0 < v_n n (r_n n x) := by rw [v_n_r_n sph hn hx.out]; exact Real.exp_pos _
    have hfn : 0 < f_n n (r_n n x) := f_n_pos (n := n) (by omega) (abs_lt.mpr hr)
    exact mul_pos hfs (div_pos hvn hfn)

lemma F_n_tendsto_zero (sph : SphericalDisintegrationInput) {P : ℝ} {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (F_n P n) (𝓝[>] 0) (𝓝 0) := by
  have hr_gt : Tendsto (r_n n) (𝓝[>] 0) (𝓝[>] (-1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (r_n_tendsto_neg_one sph hn)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (r_n_mem_Ioo sph hn hx.out).1)
  have hlim := (F_W_tendsto_zero_atBot (P := P) (n := n) (by omega)).comp (varsigma_inv_tendsto_atBot.comp hr_gt)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hr := r_n_mem_Ioo sph hn hx.out
  simp only [Function.comp_apply, F_n, F_S, not_le.mpr hx.out, not_le.mpr hr.1, not_le.mpr hr.2,
    ↓reduceIte]

lemma r_n_tendsto_one (sph : SphericalDisintegrationInput) {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (r_n n) atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ⟨le_of_lt (Real.exp_pos _), le_of_lt (Real.exp_lt_one_iff.mpr (by linarith))⟩
  have h1 := ((v_n_inv_continuousOn sph hn 0 (left_mem_Icc.mpr (by norm_num))).tendsto).comp hexp
  have hv0 : v_n_inv n 0 = 1 := by unfold v_n_inv; simp
  rw [hv0] at h1
  exact h1

lemma F_n_tendsto_one (sph : SphericalDisintegrationInput) {P : ℝ} {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (F_n P n) atTop (𝓝 1) := by
  have hr_lt : Tendsto (r_n n) atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (r_n_tendsto_one sph hn)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (r_n_mem_Ioo sph hn hx).2)
  have hlim := (F_W_tendsto_one_atTop (P := P) (n := n) (by omega)).comp (varsigma_inv_tendsto_atTop.comp hr_lt)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hr := r_n_mem_Ioo sph hn hx
  simp only [Function.comp_apply, F_n, F_S, not_le.mpr hx, not_le.mpr hr.1, not_le.mpr hr.2,
    ↓reduceIte]

lemma F_n_j_n (sph : SphericalDisintegrationInput) {P ε : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < j_n P ε n ∧ F_n P n (j_n P ε n) = ε := by
  set S := {x : ℝ | 0 < x ∧ ε ≤ F_n P n x}
  have hne : S.Nonempty := by
    have h := (F_n_tendsto_one sph (P := P) hn).eventually (Ioi_mem_nhds hε1)
    rcases (h.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨x, hx1, hx0⟩
    exact ⟨x, hx0, le_of_lt hx1⟩
  have h_pos_lb : ∃ δ > 0, ∀ x ∈ S, δ ≤ x := by
    have h := (F_n_tendsto_zero sph (P := P) hn).eventually (Iio_mem_nhds hε0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    rcases h with ⟨δ, hδ, hball⟩
    refine ⟨δ / 2, by linarith, fun x hx => ?_⟩
    by_contra hlt; push Not at hlt
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith
    have := hball hdist hx.1
    linarith [hx.2]
  rcases h_pos_lb with ⟨δ, hδ, hlb⟩
  have hbdd : BddBelow S := ⟨δ, hlb⟩
  have hj_ge : δ ≤ j_n P ε n := le_csInf hne hlb
  have hj_pos : 0 < j_n P ε n := lt_of_lt_of_le hδ hj_ge
  have hF_cont : ContinuousAt (F_n P n) (j_n P ε n) :=
    (hasDerivAt_F_n sph hn hj_pos).continuousAt
  have hj_def : j_n P ε n = sInf S := rfl
  have hj_ge_eps : ε ≤ F_n P n (j_n P ε n) := by
    by_contra hlt; push Not at hlt
    have hnhds := hF_cont.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨r, hr, hball⟩
    have hex : ∃ x ∈ S, x < j_n P ε n + r := exists_lt_of_csInf_lt hne (by rw [← hj_def]; linarith)
    rcases hex with ⟨x, hxS, hxr⟩
    have hx_ge : j_n P ε n ≤ x := by rw [hj_def]; exact csInf_le hbdd hxS
    have hdist : dist x (j_n P ε n) < r := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    linarith [hball hdist, hxS.2]
  have hj_eq : F_n P n (j_n P ε n) = ε := by
    by_contra hne_eq
    have hgt : ε < F_n P n (j_n P ε n) := lt_of_le_of_ne hj_ge_eps (Ne.symm hne_eq)
    have hnhds := hF_cont.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨r, hr, hball⟩
    set x' := max (j_n P ε n / 2) (j_n P ε n - r / 2)
    have hx'_lt : x' < j_n P ε n := max_lt (by linarith) (by linarith)
    have hx'_pos : 0 < x' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hx'_dist : dist x' (j_n P ε n) < r := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : j_n P ε n - r / 2 ≤ x' := le_max_right _ _
      linarith
    have hx'_mem : x' ∈ S := ⟨hx'_pos, le_of_lt (hball hx'_dist)⟩
    have hle : j_n P ε n ≤ x' := by rw [hj_def]; exact csInf_le hbdd hx'_mem
    linarith
  exact ⟨hj_pos, hj_eq⟩

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
