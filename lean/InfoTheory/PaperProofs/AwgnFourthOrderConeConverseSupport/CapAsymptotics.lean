import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lemma 1: Cap Asymptotics (Appendix A)

This module proves **Lemma 1** of `paper/awgn-fourth-order-cone-converse/main.tex`
completely from scratch in Mathlib (zero external axioms or cited inputs):

- `lemma1_part_a_bound`: For `n ≥ 4`, `s ∈ (-1, 1)`, and `u ∈ ℝ`,
  `f_n(s + u/n) / f_n(s) ≤ exp(-((1 - 3/n) λ(s)) u)`.
- `lemma1_part_a_tendsto`: For `c_n → c ∈ (0, 1)` and `u ∈ ℝ`,
  `f_n(c_n + u/n) / f_n(c_n) → exp(-λ(c) u)`.
- `lemma1_part_b`: For `c_n → c ∈ (0, 1)` and `d ∈ ℝ`,
  `n v_n(c_n + d/n) / f_n(c_n) → exp(-λ(c) d) / λ(c)`.
- `lemma1_part_c`: For `n ≥ 4` and `s ∈ (0, 1)`,
  `v_n(s) ≤ f_n(s) (1 - s²) / ((n - 3) s)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### Tangent-line exponential bound (part (a) inequality) -/

/-- Exact tangent bound for `f_n`: for `n ≥ 4`, `|s| < 1`, and any `ρ : ℝ`,
`f_n n (s + ρ) ≤ f_n n s * exp(-((n - 3) * lam s) * ρ)`. -/
lemma f_n_tangent_bound {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : |s| < 1) (ρ : ℝ) :
    f_n n (s + ρ) ≤ f_n n s * Real.exp (-(((n : ℝ) - 3) * lam s) * ρ) := by
  by_cases hρ : |s + ρ| < 1
  · have h1s : 0 < 1 - s ^ 2 := by
      have := abs_lt.mp hs; nlinarith
    have h1t : 0 < 1 - (s + ρ) ^ 2 := by
      have := abs_lt.mp hρ; nlinarith
    have hkn : 0 < k_n n := k_n_pos (by omega)
    have hn3 : (0 : ℝ) ≤ ((n : ℝ) - 3) / 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    unfold f_n
    simp only [hρ, hs, ↓reduceIte]
    rw [mul_assoc]
    gcongr
    have hratio_pos : 0 < (1 - (s + ρ) ^ 2) / (1 - s ^ 2) := div_pos h1t h1s
    have hlog : Real.log ((1 - (s + ρ) ^ 2) / (1 - s ^ 2)) ≤ -2 * lam s * ρ := by
      calc
        Real.log ((1 - (s + ρ) ^ 2) / (1 - s ^ 2))
          ≤ (1 - (s + ρ) ^ 2) / (1 - s ^ 2) - 1 := Real.log_le_sub_one_of_pos hratio_pos
        _ = (-2 * s * ρ - ρ ^ 2) / (1 - s ^ 2) := by field_simp [h1s.ne']; ring
        _ ≤ (-2 * s * ρ) / (1 - s ^ 2) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt h1s)
              nlinarith
        _ = -2 * lam s * ρ := by unfold lam; ring
    have hexp : ((1 - (s + ρ) ^ 2) / (1 - s ^ 2)) ^ (((n : ℝ) - 3) / 2) ≤
        Real.exp (-(((n : ℝ) - 3) * lam s) * ρ) := by
      rw [Real.rpow_def_of_pos hratio_pos]
      apply Real.exp_le_exp.mpr
      calc
        Real.log ((1 - (s + ρ) ^ 2) / (1 - s ^ 2)) * (((n : ℝ) - 3) / 2)
          ≤ (-2 * lam s * ρ) * (((n : ℝ) - 3) / 2) :=
              mul_le_mul_of_nonneg_right hlog hn3
        _ = -(((n : ℝ) - 3) * lam s) * ρ := by ring
    calc
      (1 - (s + ρ) ^ 2) ^ (((n : ℝ) - 3) / 2)
        = (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) *
            ((1 - (s + ρ) ^ 2) / (1 - s ^ 2)) ^ (((n : ℝ) - 3) / 2) := by
              rw [Real.div_rpow (le_of_lt h1t) (le_of_lt h1s)]
              field_simp [(Real.rpow_pos_of_pos h1s _).ne']
      _ ≤ (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp (-(((n : ℝ) - 3) * lam s) * ρ) := by
              exact mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.rpow_pos_of_pos h1s _))
  · unfold f_n
    simp only [hρ, ↓reduceIte]
    have hf : 0 ≤ f_n n s := f_n_nonneg (by omega) s
    unfold f_n at hf
    exact mul_nonneg (by simpa [hs] using hf) (le_of_lt (Real.exp_pos _))

/-- **Lemma 1(a) upper bound**: for `n ≥ 4`, `|s| < 1`, and all `u ∈ ℝ`,
`f_n(s + u/n) / f_n(s) ≤ exp(-((1 - 3/n) λ(s)) u)`. -/
theorem lemma1_part_a_bound {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : |s| < 1) (u : ℝ) :
    f_n n (s + u / (n : ℝ)) / f_n n s ≤
      Real.exp (-((1 - 3 / (n : ℝ)) * lam s) * u) := by
  have hfs : 0 < f_n n s := f_n_pos (by omega) hs
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [div_le_iff₀ hfs, mul_comm]
  have h := f_n_tangent_bound hn hs (u / (n : ℝ))
  have hexp : -(((n : ℝ) - 3) * lam s) * (u / (n : ℝ)) =
      -((1 - 3 / (n : ℝ)) * lam s) * u := by
    field_simp [hn_ne]
  rwa [hexp] at h

/-! ### Pointwise limit (part (a) limit) -/

/-- **Lemma 1(a) limit**: if `c_n → c ∈ (0, 1)`, then for every `u ∈ ℝ`,
`f_n(c_n + u/n) / f_n(c_n) → exp(-λ(c) u)`. -/
theorem lemma1_part_a_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {cn : ℕ → ℝ} (hcn : Tendsto cn atTop (𝓝 c)) (u : ℝ) :
    Tendsto (fun n : ℕ => f_n n (cn n + u / (n : ℝ)) / f_n n (cn n))
      atTop (𝓝 (Real.exp (-lam c * u))) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hu_zero : Tendsto (fun n : ℕ => u / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcn_u : Tendsto (fun n : ℕ => cn n + u / (n : ℝ)) atTop (𝓝 c) := by
    simpa using hcn.add hu_zero
  -- Define δ_n = -(2 c_n u / n + u^2 / n^2) / (1 - c_n^2)
  let δ : ℕ → ℝ := fun n =>
    -(2 * cn n * (u / (n : ℝ)) + (u / (n : ℝ)) ^ 2) / (1 - (cn n) ^ 2)
  have h_nδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n) atTop (𝓝 (-2 * lam c * u)) := by
    have h1 : Tendsto (fun n : ℕ => -(2 * cn n * u + u ^ 2 / (n : ℝ)) / (1 - (cn n) ^ 2))
        atTop (𝓝 (-(2 * c * u + 0) / (1 - c ^ 2))) := by
      apply Tendsto.div
      · apply Tendsto.neg
        apply Tendsto.add
        · exact (tendsto_const_nhds.mul hcn).mul tendsto_const_nhds
        · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      · exact tendsto_const_nhds.sub (hcn.pow 2)
      · exact h1c.ne'
    have heq_lim : -(2 * c * u + 0) / (1 - c ^ 2) = -2 * lam c * u := by
      unfold lam; ring
    rw [heq_lim] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    dsimp only [δ]
    field_simp [hn']
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul h_nδ
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp [hn']
  -- log(1 + x) / x → 1 as x → 0
  have hlog_slope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul, Real.log_one] using hd
  -- Show ((n - 3) / 2) * log(1 + δ_n) → -lam c * u
  have h_log_lim : Tendsto (fun n : ℕ => (((n : ℝ) - 3) / 2) * Real.log (1 + δ n))
      atTop (𝓝 (-lam c * u)) := by
    have h_ratio : Tendsto (fun n : ℕ => (((n : ℝ) - 3) / (2 * (n : ℝ))))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have hsub : Tendsto (fun n : ℕ => (1 : ℝ) / 2 - 3 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']
    -- Define q(x) = if x = 0 then 1 else log(1 + x) / x, which is continuous at 0
    let q : ℝ → ℝ := fun x => if x = 0 then 1 else Real.log (1 + x) / x
    have hq_tendsto : Tendsto q (𝓝 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), dist (Real.log (1 + x) / x) 1 < ε :=
        Metric.tendsto_nhds.mp hlog_slope ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      rcases h1 with ⟨r, hr, hball⟩
      refine ⟨r, hr, fun x hx => ?_⟩
      by_cases hx0 : x = 0
      · simp [q, hx0, hε]
      · simpa [q, hx0] using hball hx hx0
    have hq_comp : Tendsto (fun n : ℕ => q (δ n)) atTop (𝓝 1) := hq_tendsto.comp hδ_zero
    have hprod := (h_ratio.mul h_nδ).mul hq_comp
    have hlim_eq : (1 / 2 : ℝ) * (-2 * lam c * u) * 1 = -lam c * u := by ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    by_cases hδ0 : δ n = 0
    · simp [q, hδ0]
    · simp only [q, hδ0, ↓reduceIte]
      field_simp [hn', hδ0]
  -- Exponentiate and match f_n(c_n + u/n) / f_n(c_n) eventually
  have hexp_lim := (Real.continuous_exp.tendsto _).comp h_log_lim
  refine hexp_lim.congr' ?_
  have hcn_in : ∀ᶠ n : ℕ in atTop, |cn n| < 1 := by
    have : Ioo (-1 : ℝ) 1 ∈ 𝓝 c := Ioo_mem_nhds (by linarith) hc1
    filter_upwards [hcn.eventually this] with n hn
    exact abs_lt.mpr hn
  have hcnu_in : ∀ᶠ n : ℕ in atTop, |cn n + u / (n : ℝ)| < 1 := by
    have : Ioo (-1 : ℝ) 1 ∈ 𝓝 c := Ioo_mem_nhds (by linarith) hc1
    filter_upwards [hcn_u.eventually this] with n hn
    exact abs_lt.mpr hn
  filter_upwards [eventually_ge_atTop 4, hcn_in, hcnu_in] with n hn h1 h2
  have h1c_n : 0 < 1 - (cn n) ^ 2 := by have := abs_lt.mp h1; nlinarith
  have h1cu_n : 0 < 1 - (cn n + u / (n : ℝ)) ^ 2 := by have := abs_lt.mp h2; nlinarith
  have hkn : k_n n ≠ 0 := (k_n_pos (by omega)).ne'
  simp only [Function.comp_apply, f_n, h1, h2, ↓reduceIte]
  rw [mul_div_mul_left _ _ hkn, ← Real.div_rpow (le_of_lt h1cu_n) (le_of_lt h1c_n)]
  have hratio : (1 - (cn n + u / (n : ℝ)) ^ 2) / (1 - (cn n) ^ 2) = 1 + δ n := by
    dsimp only [δ]
    field_simp [h1c_n.ne']
    ring
  rw [hratio, Real.rpow_def_of_pos (by rw [← hratio]; exact div_pos h1cu_n h1c_n), mul_comm]

/-! ### Integral cap tail bound (part (c)) -/

/-- Translation of an `Ioi` integral: `∫ u in Ioi a, f (s + u) = ∫ u in Ioi (s + a), f u`. -/
lemma integral_Ioi_shift (f : ℝ → ℝ) (s a : ℝ) :
    ∫ u in Ioi a, f (s + u) = ∫ u in Ioi (s + a), f u := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_left_eq_self (fun u => (Ioi (s + a)).indicator f u) s]
  congr 1; ext u
  by_cases hu : a < u
  · have hsu : s + a < s + u := by linarith
    simp [Set.indicator, hu, hsu]
  · have hsu : ¬ s + a < s + u := by linarith
    simp [Set.indicator, hu, hsu]

/-- **Lemma 1(c)**: for `n ≥ 4` and `s ∈ (0, 1)`,
`v_n(s) ≤ f_n(s) (1 - s²) / ((n - 3) s)`. -/
theorem lemma1_part_c {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    v_n n s ≤ f_n n s * (1 - s ^ 2) / (((n : ℝ) - 3) * s) := by
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith, hs1⟩
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let α : ℝ := ((n : ℝ) - 3) * lam s
  have hα : 0 < α := mul_pos hn3 (div_pos hs0 h1s)
  have h_shift : v_n n s = ∫ ρ in Ioi (0 : ℝ), f_n n (s + ρ) := by
    unfold v_n
    rw [integral_Ioi_shift, add_zero]
  rw [h_shift]
  have hint_exp : IntegrableOn (fun ρ : ℝ => f_n n s * Real.exp (-α * ρ)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).const_mul (f_n n s)
  have hmeas_fn : AEStronglyMeasurable (fun ρ : ℝ => f_n n (s + ρ)) (volume.restrict (Ioi 0)) := by
    have hcont : Measurable (f_n n) := by
      unfold f_n
      refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ measurable_const
      exact measurable_const.mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (((n : ℝ) - 3) / 2))
    exact (hcont.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have hint_fn : IntegrableOn (fun ρ : ℝ => f_n n (s + ρ)) (Ioi 0) volume := by
    refine Integrable.mono' hint_exp hmeas_fn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ _
    rw [Real.norm_of_nonneg (f_n_nonneg (by omega) _)]
    exact f_n_tangent_bound hn hs_abs ρ
  have hle : ∫ ρ in Ioi (0 : ℝ), f_n n (s + ρ) ≤
      ∫ ρ in Ioi (0 : ℝ), f_n n s * Real.exp (-α * ρ) := by
    refine setIntegral_mono_on hint_fn hint_exp measurableSet_Ioi (fun ρ _ => ?_)
    exact f_n_tangent_bound hn hs_abs ρ
  have hval : ∫ ρ in Ioi (0 : ℝ), f_n n s * Real.exp (-α * ρ) =
      f_n n s * (1 - s ^ 2) / (((n : ℝ) - 3) * s) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -α < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    dsimp only [α, lam]
    field_simp [h1s.ne', hn3.ne', hs0.ne']
  exact hle.trans_eq hval

/-! ### Cap area asymptotics (part (b)) -/

/-- **Lemma 1(b)**: if `c_n → c ∈ (0, 1)`, then for every fixed `d ∈ ℝ`,
`n v_n(c_n + d/n) / f_n(c_n) → exp(-λ(c) d) / λ(c)`. -/
theorem lemma1_part_b {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {cn : ℕ → ℝ} (hcn : Tendsto cn atTop (𝓝 c)) (d : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * v_n n (cn n + d / (n : ℝ)) / f_n n (cn n))
      atTop (𝓝 (Real.exp (-lam c * d) / lam c)) := by
  have hlam : 0 < lam c := div_pos hc0 (by nlinarith)
  have hlam_cont : ContinuousAt lam c := by
    unfold lam
    exact continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2))
      (by nlinarith : 1 - c ^ 2 ≠ 0)
  have hlam_n : Tendsto (fun n : ℕ => (1 - 3 / (n : ℝ)) * lam (cn n)) atTop (𝓝 (lam c)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 3 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using h1.mul (hlam_cont.tendsto.comp hcn)
  -- Dominating function on Ioi d
  let bound : ℝ → ℝ := fun u =>
    if u < 0 then Real.exp (2 * lam c * |d|) else Real.exp (-(lam c / 2) * u)
  have hbound_int : IntegrableOn bound (Ioi d) volume := by
    have hmeas_b : AEStronglyMeasurable bound (volume.restrict (Ioi d)) := by
      refine (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const (measurable_const.mul measurable_id).exp).aestronglyMeasurable
    have h2' : IntegrableOn (fun u : ℝ => Real.exp (-(lam c / 2) * u)) (Ioi d) volume :=
      integrableOn_exp_mul_Ioi (by linarith) d
    have h_ind : IntegrableOn
        (Set.indicator (Ioo d 0) (fun _ => Real.exp (2 * lam c * |d|)) +
          fun u => Real.exp (-(lam c / 2) * u)) (Ioi d) volume := by
      refine Integrable.add ?_ h2'
      rw [integrable_indicator_iff measurableSet_Ioo]
      refine integrableOn_const ?_
      have hlt : volume (Ioo d (0 : ℝ) ∩ Ioi d) < ⊤ :=
        (measure_mono Set.inter_subset_left).trans_lt measure_Ioo_lt_top
      exact (Measure.restrict_apply (measurableSet_Ioo (a := d) (b := (0 : ℝ))) ▸ hlt).ne
    refine Integrable.mono' h_ind hmeas_b ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (by dsimp only [bound]; split_ifs <;> positivity)]
    dsimp only [bound, Pi.add_apply]
    split_ifs with hu0
    · have hu_mem : u ∈ Ioo d 0 := ⟨hu, hu0⟩
      rw [Set.indicator_of_mem hu_mem]
      linarith [Real.exp_pos (-(lam c / 2) * u)]
    · rw [Set.indicator_of_notMem (fun (h : u ∈ Ioo d 0) => hu0 h.2), zero_add]
  -- Rewrite n * v_n(cn + d/n) / f_n(cn) as ∫ u in Ioi d, f_n(cn + u/n) / f_n(cn)
  have h_eq_int : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * v_n n (cn n + d / (n : ℝ)) / f_n n (cn n) =
        ∫ u in Ioi d, f_n n (cn n + u / (n : ℝ)) / f_n n (cn n) := by
    have hcn_in : ∀ᶠ n : ℕ in atTop, |cn n| < 1 := by
      filter_upwards [hcn.eventually (Ioo_mem_nhds (by linarith : (-1 : ℝ) < c) hc1)] with n hn
      exact abs_lt.mpr hn
    filter_upwards [eventually_ge_atTop 4, hcn_in] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hinv_pos : (0 : ℝ) < ((n : ℝ)⁻¹) := inv_pos.mpr hn_pos
    have hsub : ∫ u in Ioi d, f_n n (cn n + u / (n : ℝ)) =
        (n : ℝ) * v_n n (cn n + d / (n : ℝ)) := by
      unfold v_n
      have hchange := MeasureTheory.integral_comp_mul_left_Ioi
        (fun s => f_n n (cn n + s)) d hinv_pos
      have h1' : (fun u : ℝ => f_n n (cn n + u / (n : ℝ))) =
          (fun u : ℝ => f_n n (cn n + (n : ℝ)⁻¹ * u)) := by
        ext u; ring_nf
      rw [h1', hchange, inv_inv, smul_eq_mul]
      congr 1
      rw [integral_Ioi_shift]
      congr 2; rw [inv_mul_eq_div]
    rw [integral_div, hsub]
  -- Apply dominated convergence on Ioi d
  have h_dom : Tendsto (fun n : ℕ => ∫ u in Ioi d, f_n n (cn n + u / (n : ℝ)) / f_n n (cn n))
      atTop (𝓝 (∫ u in Ioi d, Real.exp (-lam c * u))) := by
    have hcn_in : ∀ᶠ n : ℕ in atTop, |cn n| < 1 := by
      filter_upwards [hcn.eventually (Ioo_mem_nhds (by linarith : (-1 : ℝ) < c) hc1)] with n hn
      exact abs_lt.mpr hn
    have hlam_bounds : ∀ᶠ n : ℕ in atTop,
        lam c / 2 ≤ (1 - 3 / (n : ℝ)) * lam (cn n) ∧
        (1 - 3 / (n : ℝ)) * lam (cn n) ≤ 2 * lam c := by
      have h_mem : Icc (lam c / 2) (2 * lam c) ∈ 𝓝 (lam c) :=
        Icc_mem_nhds (by linarith) (by linarith)
      exact hlam_n.eventually h_mem
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards with n
      have hmeas_fn : Measurable (f_n n) := by
        unfold f_n
        refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ measurable_const
        exact measurable_const.mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (((n : ℝ) - 3) / 2))
      exact ((hmeas_fn.comp (measurable_const.add (measurable_id.div_const _))).div_const _).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 4, hcn_in, hlam_bounds] with n hn h1 ⟨hlo, hhi⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnonneg : 0 ≤ f_n n (cn n + u / (n : ℝ)) / f_n n (cn n) :=
        div_nonneg (f_n_nonneg (by omega) _) (le_of_lt (f_n_pos (by omega) h1))
      rw [Real.norm_of_nonneg hnonneg]
      refine (lemma1_part_a_bound hn h1 u).trans ?_
      dsimp only [bound]
      split_ifs with hu0
      · apply Real.exp_le_exp.mpr
        have h_abs : -u ≤ |d| := by
          have hd_lt : d < u := hu
          have : -u < -d := neg_lt_neg hd_lt
          linarith [neg_le_abs d]
        have hpos_u : 0 < -u := by linarith
        nlinarith
      · apply Real.exp_le_exp.mpr
        have hu_ge : 0 ≤ u := not_lt.mp hu0
        nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact lemma1_part_a_tendsto hc0 hc1 hcn u
  have h_val : ∫ u in Ioi d, Real.exp (-lam c * u) = Real.exp (-lam c * d) / lam c := by
    rw [integral_exp_mul_Ioi (by linarith : -lam c < 0) d]
    ring
  rw [h_val] at h_dom
  exact h_dom.congr' (h_eq_int.mono fun n hn => hn.symm)

/-! ### Additional properties of `v_n`, `r_n`, and `k_n` used downstream -/

/-- `v_n n c → 0` as `n → ∞` for every fixed `c ∈ (0, 1)`. -/
lemma tendsto_v_n_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => v_n n c) atTop (𝓝 0) := by
  -- Use v_n n c ≤ f_n n c * (1 - c^2) / ((n - 3) * c) and k_n n ≤ n, (1 - c^2)^{(n-3)/2} → 0
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have h1c_lt : 1 - c ^ 2 < 1 := by nlinarith
  have h_rpow : Tendsto (fun n : ℕ => (1 - c ^ 2) ^ (((n : ℝ) - 3) / 2)) atTop (𝓝 0) := by
    have hlog : Real.log (1 - c ^ 2) < 0 := Real.log_neg h1c h1c_lt
    have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (1 - c ^ 2) * (((n : ℝ) - 3) / 2)))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 3) / 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const two_pos
      exact Filter.Tendsto.const_mul_atTop_of_neg hlog h1
    refine hexp.congr' ?_
    filter_upwards with n
    rw [Real.rpow_def_of_pos h1c]
  -- Bound k_n n ≤ n using Gamma((n)/2) / Gamma((n-1)/2) ≤ n (since Gamma is increasing on [2, ∞)
  -- and Gamma(x+1) = x * Gamma(x), so Gamma(n/2) ≤ Gamma((n+1)/2) = ((n-1)/2) * Gamma((n-1)/2))
  -- Actually simpler: f_n n c / ((n - 3) * c) = k_n n / ((n-3) c) * (1 - c^2)^{(n-3)/2},
  -- and by Gamma(x+1) = x Gamma(x) and Gamma(x) ≤ Gamma(x+1) for x ≥ 1, k_n n ≤ n!
  have hkn_le : ∀ n ≥ 4, k_n n ≤ (n : ℝ) := by
    intro n hn
    unfold k_n
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn2 : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith
    have hgamma_pos : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hn2
    -- Use Bohr-Mollerup / log-convexity or simpler:
    -- Wait: Γ(n/2) ≤ Γ((n-1)/2 + 1) = ((n-1)/2) Γ((n-1)/2)?
    -- Wait: is Γ increasing on [3/2, ∞)? For x ≥ 2, Γ is strictly increasing;
    -- here (n-1)/2 ≥ 3/2, and n/2 ≥ 2, and (n+1)/2 ≥ 5/2.
    -- Even simpler: Γ(n/2) = ((n/2 - 1)) * Γ(n/2 - 1), and by induction Γ(n/2) / Γ((n-1)/2) ≤ n!
    -- Let's prove Γ((m:ℝ)/2) ≤ (m:ℝ) * Γ(((m:ℝ) - 1)/2) by strong induction on m ≥ 2!
    have hstep : ∀ m : ℕ, 2 ≤ m → Real.Gamma ((m : ℝ) / 2) ≤ (m : ℝ) * Real.Gamma (((m : ℝ) - 1) / 2) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        by_cases hm4 : m < 4
        · interval_cases m
          · -- m = 2: Γ(1) = 1 ≤ 2 * Γ(1/2) = 2 * √π
            norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
            have : (1 : ℝ) ≤ Real.sqrt Real.pi := by
              rw [Real.le_sqrt (by norm_num) (le_of_lt Real.pi_pos)]
              linarith [Real.two_le_pi]
            linarith
          · -- m = 3: Γ(3/2) = (1/2) Γ(1/2) = √π/2 ≤ 3 * Γ(1) = 3
            have h32 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
            have h22 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
            rw [h32, h22, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one]
            have hsqrt : Real.sqrt Real.pi ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]
              linarith [Real.pi_lt_four]
            norm_num; linarith
        · push Not at hm4
          have hm2 : 2 ≤ m - 2 := by omega
          have hlt : m - 2 < m := by omega
          have hprev := ih (m - 2) hlt hm2
          have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hcast] at hprev
          have h_lhs : (m : ℝ) / 2 = ((m : ℝ) - 2) / 2 + 1 := by ring
          have h_rhs : ((m : ℝ) - 1) / 2 = ((m : ℝ) - 2 - 1) / 2 + 1 := by ring
          have hne1 : ((m : ℝ) - 2) / 2 ≠ 0 := by
            have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
            linarith
          have hne2 : ((m : ℝ) - 2 - 1) / 2 ≠ 0 := by
            have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
            linarith
          rw [h_lhs, h_rhs, Real.Gamma_add_one hne1, Real.Gamma_add_one hne2]
          have hpos_g : 0 < Real.Gamma (((m : ℝ) - 2 - 1) / 2) :=
            Real.Gamma_pos_of_pos (by
              have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
              linarith)
          have h_ineq : ((m : ℝ) - 2) / 2 * ((m : ℝ) - 2) ≤ (m : ℝ) * (((m : ℝ) - 2 - 1) / 2) := by
            have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
            nlinarith
          calc
            ((m : ℝ) - 2) / 2 * Real.Gamma (((m : ℝ) - 2) / 2)
              ≤ ((m : ℝ) - 2) / 2 * (((m : ℝ) - 2) * Real.Gamma (((m : ℝ) - 2 - 1) / 2)) :=
                  mul_le_mul_of_nonneg_left hprev (by
                    have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
                    linarith)
            _ = (((m : ℝ) - 2) / 2 * ((m : ℝ) - 2)) * Real.Gamma (((m : ℝ) - 2 - 1) / 2) := by ring
            _ ≤ ((m : ℝ) * (((m : ℝ) - 2 - 1) / 2)) * Real.Gamma (((m : ℝ) - 2 - 1) / 2) :=
                  mul_le_mul_of_nonneg_right h_ineq (le_of_lt hpos_g)
            _ = (m : ℝ) * ((((m : ℝ) - 2 - 1) / 2) * Real.Gamma (((m : ℝ) - 2 - 1) / 2)) := by ring
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt Real.pi_pos)]
      linarith [Real.two_le_pi]
    rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hgamma_pos)]
    calc
      Real.Gamma ((n : ℝ) / 2)
        ≤ (n : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2) := hstep n (by omega)
      _ ≤ (n : ℝ) * (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (le_of_lt hgamma_pos) hpi) hn0
  -- Squeeze 0 ≤ v_n n c ≤ (n / ((n - 3) c)) * (1 - c^2) * (1 - c^2)^{(n-3)/2} → 0
  refine squeeze_zero' ?_ ?_ (by
    have hcoeff : Tendsto (fun n : ℕ => (n : ℝ) * (1 - c ^ 2) / (((n : ℝ) - 3) * c))
        atTop (𝓝 ((1 - c ^ 2) / c)) := by
      have h1 : Tendsto (fun n : ℕ => (1 - c ^ 2) / ((1 - 3 / (n : ℝ)) * c))
          atTop (𝓝 ((1 - c ^ 2) / ((1 - 0) * c))) := by
        apply Tendsto.div tendsto_const_nhds
        · exact (tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul tendsto_const_nhds
        · linarith
      rw [sub_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have hn3 : (n : ℝ) - 3 ≠ 0 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn', hn3, hc0.ne']
    simpa using hcoeff.mul h_rpow)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    unfold v_n
    exact setIntegral_nonneg measurableSet_Ioi (fun u _ => f_n_nonneg (by omega) u)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have h1 := lemma1_part_c hn hc0 hc1
    have hc_abs : |c| < 1 := abs_lt.mpr ⟨by linarith, hc1⟩
    unfold f_n at h1
    simp only [hc_abs, ↓reduceIte] at h1
    have hkn := hkn_le n hn
    have hn3 : (0 : ℝ) < ((n : ℝ) - 3) * c := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_pos (by linarith) hc0
    calc
      v_n n c ≤ k_n n * (1 - c ^ 2) ^ (((n : ℝ) - 3) / 2) * (1 - c ^ 2) / (((n : ℝ) - 3) * c) := h1
      _ ≤ (n : ℝ) * (1 - c ^ 2) ^ (((n : ℝ) - 3) / 2) * (1 - c ^ 2) / (((n : ℝ) - 3) * c) := by
          gcongr
      _ = (n : ℝ) * (1 - c ^ 2) / (((n : ℝ) - 3) * c) * (1 - c ^ 2) ^ (((n : ℝ) - 3) / 2) := by
          ring

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
