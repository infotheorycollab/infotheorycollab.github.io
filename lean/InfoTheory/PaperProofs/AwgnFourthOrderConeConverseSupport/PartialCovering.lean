import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProjection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.TangentPerturbation
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Theorem 1: Partial Coverings at Fixed Angle (Section IV)

This module proves **Theorem 1** of `paper/awgn-fourth-order-cone-converse/main.tex`:

- `theorem1_partial_covering`: For `c ∈ (0, 1)` and `t > 0`, every sequence of
  `m_n ≥ 1` unit vectors `x_{n,1}, …, x_{n,m_n} ∈ S^{n-1}` and thresholds
  `c_n ∈ (0, 1)` with `c_n → c` and `m_n v_n(c_n) → t` satisfies
  `liminf_{n→∞} h(x_{n,1}, …, x_{n,m_n}; c_n) ≥ e^{-2t}`.
- `theorem1_exp_neg_two_profile`: `t ↦ e^{-2t}` is an uncovered-fraction profile
  at every angle `c ∈ (0, 1)` (Definition 1).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### Elementary analytic helpers for Theorem 1 -/

/-- Asymptotic of the perturbed threshold `b_n = c_n √(1 + a² (n - n^{3/4}) / n²)`:
`n (b_n - c_n) → c a² / 2` and `c_n ≤ b_n` for all `n ≥ 1`. -/
lemma bn_asymptotic {c a : ℝ} (hc0 : 0 < c) {cn : ℕ → ℝ} (hcn : Tendsto cn atTop (𝓝 c)) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2) - cn n))
      atTop (𝓝 (c * a ^ 2 / 2)) := by
  let δ : ℕ → ℝ := fun n => a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2
  have h_nδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n) atTop (𝓝 (a ^ 2)) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => a ^ 2 * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 (a ^ 2 * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)
    rw [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [δ]
    have hsub : ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) = 1 - (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [sub_div, div_self hn_pos.ne']
      congr 1
      have h1 : (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hn_pos]
      norm_num
    calc
      a ^ 2 * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ)))
        = a ^ 2 * (((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ)) := by rw [hsub]
      _ = (n : ℝ) * (a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul h_nδ
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp [hn']
  have hdenom : Tendsto (fun n : ℕ => Real.sqrt (1 + δ n) + 1) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 + δ n)) atTop (𝓝 (Real.sqrt (1 + 0))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hδ_zero)
    rw [add_zero, Real.sqrt_one] at h1
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (1 + δ n) + 1) atTop (𝓝 (1 + 1)) :=
      h1.add tendsto_const_nhds
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h2
  have hlim : Tendsto (fun n : ℕ => cn n * ((n : ℝ) * δ n) / (Real.sqrt (1 + δ n) + 1))
      atTop (𝓝 (c * a ^ 2 / 2)) :=
    (hcn.mul h_nδ).div hdenom two_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ_nn : 0 ≤ δ n := by
    dsimp only [δ]
    have hle : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    exact div_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (sq_nonneg _)
  have hsq : (Real.sqrt (1 + δ n) - 1) * (Real.sqrt (1 + δ n) + 1) = δ n := by
    have h1 : (Real.sqrt (1 + δ n)) ^ 2 = 1 + δ n := Real.sq_sqrt (by linarith)
    nlinarith
  have hne : Real.sqrt (1 + δ n) + 1 ≠ 0 := by
    have : 0 ≤ Real.sqrt (1 + δ n) := Real.sqrt_nonneg _
    linarith
  have hrat : Real.sqrt (1 + δ n) - 1 = δ n / (Real.sqrt (1 + δ n) + 1) := by
    rw [eq_div_iff hne]; exact hsq
  calc
    cn n * ((n : ℝ) * δ n) / (Real.sqrt (1 + δ n) + 1)
      = (n : ℝ) * (cn n * (δ n / (Real.sqrt (1 + δ n) + 1))) := by ring
    _ = (n : ℝ) * (cn n * (Real.sqrt (1 + δ n) - 1)) := by rw [← hrat]
    _ = (n : ℝ) * (cn n * Real.sqrt (1 + δ n) - cn n) := by ring

/-- Convexity bound: on `[0, q]` with `0 < q < 1/2`,
`1 - 2 p ≥ exp(-k p)` where `k = -log(1 - 2 q) / q`. -/
lemma one_sub_two_mul_ge_exp {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    Real.exp (-((-Real.log (1 - 2 * q) / q) * p)) ≤ 1 - 2 * p := by
  have h1q : 0 < 1 - 2 * q := by linarith
  have h1p : 0 < 1 - 2 * p := by linarith
  -- By concavity of log on (0, ∞), log(1 - 2p) ≥ (p/q) log(1 - 2q) + (1 - p/q) log 1
  -- Proof without general concavity: 1 - 2p = (1 - p/q) * 1 + (p/q) * (1 - 2q),
  -- and by Young's/weighted AM-GM (Real.geom_mean_le_arith_mean2_weighted):
  -- 1^{1 - p/q} * (1 - 2q)^{p/q} ≤ (1 - p/q) * 1 + (p/q) * (1 - 2q) = 1 - 2p!
  set θ : ℝ := p / q
  have hθ0 : 0 ≤ θ := div_nonneg hp0 (le_of_lt hq0)
  have hθ1 : θ ≤ 1 := (div_le_one hq0).mpr hpq
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θ) hθ0
    (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt h1q) (by ring : (1 - θ) + θ = 1)
  rw [Real.one_rpow, one_mul] at hamgm
  have hrhs : (1 - θ) * 1 + θ * (1 - 2 * q) = 1 - 2 * p := by
    dsimp only [θ]; field_simp [hq0.ne']; ring
  rw [hrhs] at hamgm
  have hlhs : Real.exp (-((-Real.log (1 - 2 * q) / q) * p)) = (1 - 2 * q) ^ θ := by
    rw [Real.rpow_def_of_pos h1q]
    congr 1
    dsimp only [θ]
    field_simp [hq0.ne']
  rw [hlhs]
  exact hamgm

/-- Monotonicity of `π ↦ π * exp(-k * μ / π)` on `(0, ∞)` for `k ≥ 0`, `μ ≥ 0`. -/
lemma pi_mul_exp_mono {k μ π₁ π₂ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ)
    (hπ₁ : 0 < π₁) (hle : π₁ ≤ π₂) :
    π₁ * Real.exp (-k * μ / π₁) ≤ π₂ * Real.exp (-k * μ / π₂) := by
  have hπ₂ : 0 < π₂ := lt_of_lt_of_le hπ₁ hle
  have hdiv : -k * μ / π₁ ≤ -k * μ / π₂ := by
    have h1 : k * μ / π₂ ≤ k * μ / π₁ :=
      div_le_div_of_nonneg_left (mul_nonneg hk hμ) hπ₁ hle
    linarith [show -k * μ / π₁ = -(k * μ / π₁) by ring,
      show -k * μ / π₂ = -(k * μ / π₂) by ring]
  exact mul_le_mul hle (Real.exp_le_exp.mpr hdiv) (le_of_lt (Real.exp_pos _)) (le_of_lt hπ₂)

/-- Conditional Jensen for `exp(-k S)` on a measurable set `E` (proved directly from
`Real.add_one_le_exp`, with zero extra imports). -/
lemma exp_neg_integral_ge {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} (hE : MeasurableSet E) (hE_pos : 0 < μ.real E)
    {S : α → ℝ} (hS_int : IntegrableOn S E μ) (hS_nn : ∀ u ∈ E, 0 ≤ S u)
    {k : ℝ} (hk : 0 ≤ k) :
    μ.real E * Real.exp (-k * (∫ u in E, S u ∂μ) / μ.real E) ≤
      ∫ u in E, Real.exp (-k * S u) ∂μ := by
  set y₀ : ℝ := -k * (∫ u in E, S u ∂μ) / μ.real E
  have h_pt : ∀ u ∈ E, Real.exp y₀ * (1 + (-k * S u - y₀)) ≤ Real.exp (-k * S u) := by
    intro u _
    have h1 := Real.add_one_le_exp (-k * S u - y₀)
    calc
      Real.exp y₀ * (1 + (-k * S u - y₀))
        ≤ Real.exp y₀ * Real.exp (-k * S u - y₀) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (y₀ + (-k * S u - y₀)) := (Real.exp_add _ _).symm
      _ = Real.exp (-k * S u) := by ring_nf
  have h_lhs_int : IntegrableOn (fun u => Real.exp y₀ * (1 + (-k * S u - y₀))) E μ := by
    have hconst : IntegrableOn (fun _ : α => (1 : ℝ)) E μ :=
      integrableOn_const (by exact (measure_lt_top μ E).ne)
    have hconst2 : IntegrableOn (fun _ : α => y₀) E μ :=
      integrableOn_const (by exact (measure_lt_top μ E).ne)
    exact (hconst.add ((hS_int.const_mul (-k)).sub hconst2)).const_mul (Real.exp y₀)
  have h_rhs_int : IntegrableOn (fun u => Real.exp (-k * S u)) E μ := by
    refine Integrable.mono' (integrableOn_const (by exact (measure_lt_top μ E).ne) :
        IntegrableOn (fun _ : α => (1 : ℝ)) E μ) ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hS_int.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem hE] with u hu
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hS_nn u hu])
  have hmono := setIntegral_mono_on h_lhs_int h_rhs_int hE h_pt
  have h_eval : ∫ u in E, Real.exp y₀ * (1 + (-k * S u - y₀)) ∂μ = μ.real E * Real.exp y₀ := by
    rw [integral_const_mul]
    have h1 : IntegrableOn (fun _ : α => (1 : ℝ)) E μ :=
      integrableOn_const (by exact (measure_lt_top μ E).ne)
    have h2 : IntegrableOn (fun _ : α => y₀) E μ :=
      integrableOn_const (by exact (measure_lt_top μ E).ne)
    have h3 : IntegrableOn (fun u : α => -k * S u) E μ := hS_int.const_mul (-k)
    have h4 : IntegrableOn (fun u : α => -k * S u - y₀) E μ := h3.sub h2
    rw [integral_add h1 h4, integral_sub h3 h2,
      integral_const_mul, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    dsimp only [y₀]
    field_simp [hE_pos.ne']
    ring
  linarith

/-! ### Mean of one-sided exceedance probabilities (Sec. IV, eq. (9)) -/

/-- For `c_n → c ∈ (0, 1)` and `a > 0`, the ratio `E[p_i(U)] / v_n(c_n) → 1`,
uniformly in the unit vector `x_i` (in fact independent of `x_i`). -/
lemma mean_one_sided_prob_tendsto {c a : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 0 < a)
    {cn : ℕ → ℝ} (hcn : Tendsto cn atTop (𝓝 c)) :
    Tendsto (fun n : ℕ =>
      let bn := cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
      (∫ s in Ioo (-1 : ℝ) 1,
        Q_tail ((n : ℝ) * (bn - s) / (a * Real.sqrt (1 - s ^ 2))) * f_n n s) / v_n n (cn n))
      atTop (𝓝 1) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hlam : 0 < lam c := div_pos hc0 h1c
  have hbn_lim := bn_asymptotic hc0 (a := a) hcn
  have hpref : Tendsto (fun n : ℕ => f_n n (cn n) / ((n : ℝ) * v_n n (cn n)))
      atTop (𝓝 (lam c)) := by
    have hb := lemma1_part_b hc0 hc1 hcn 0
    simp only [zero_div, add_zero, mul_zero, Real.exp_zero] at hb
    have hinv := hb.inv₀ (one_div_ne_zero hlam.ne')
    simp only [one_div, inv_inv] at hinv
    refine hinv.congr' ?_
    filter_upwards with n
    rw [inv_div]
  -- Change of variable s = cn n + u / n in the integral
  let g_n : ℕ → ℝ → ℝ := fun n u =>
    let bn := cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
    if |cn n + u / (n : ℝ)| < 1 then
      (f_n n (cn n + u / (n : ℝ)) / f_n n (cn n)) *
        Q_tail (((n : ℝ) * (bn - cn n) - u) / (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2)))
    else 0
  have h_eq_ratio : ∀ᶠ n : ℕ in atTop,
      let bn := cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
      (∫ s in Ioo (-1 : ℝ) 1,
        Q_tail ((n : ℝ) * (bn - s) / (a * Real.sqrt (1 - s ^ 2))) * f_n n s) / v_n n (cn n) =
      (f_n n (cn n) / ((n : ℝ) * v_n n (cn n))) * ∫ u : ℝ, g_n n u := by
    have hcn_in : ∀ᶠ n : ℕ in atTop, |cn n| < 1 := by
      filter_upwards [hcn.eventually (Ioo_mem_nhds (by linarith : (-1 : ℝ) < c) hc1)] with n hn
      exact abs_lt.mpr hn
    filter_upwards [eventually_ge_atTop 4, hcn_in] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfn_pos : 0 < f_n n (cn n) := f_n_pos (by omega) h1
    set bn := cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
    have hsub : ∫ u : ℝ, g_n n u =
        ((n : ℝ) / f_n n (cn n)) *
          ∫ s in Ioo (-1 : ℝ) 1,
            Q_tail ((n : ℝ) * (bn - s) / (a * Real.sqrt (1 - s ^ 2))) * f_n n s := by
      -- Define H(s) = if |s| < 1 then (f_n n s / f_n n (cn n)) * Q_tail (...) else 0
      let H : ℝ → ℝ := fun s =>
        if |s| < 1 then
          (f_n n s / f_n n (cn n)) * Q_tail ((n : ℝ) * (bn - s) / (a * Real.sqrt (1 - s ^ 2)))
        else 0
      have hg_eq : (fun u : ℝ => g_n n u) = (fun u : ℝ => H ((n : ℝ)⁻¹ * u + cn n)) := by
        ext u
        dsimp only [g_n, H]
        have harg : (n : ℝ)⁻¹ * u + cn n = cn n + u / (n : ℝ) := by ring
        rw [harg]
        split_ifs with h
        · congr 2
          have hnum : (n : ℝ) * (bn - (cn n + u / (n : ℝ))) = (n : ℝ) * (bn - cn n) - u := by
            field_simp [hn_pos.ne']
            ring
          rw [hnum]
        · rfl
      rw [hg_eq, MeasureTheory.Measure.integral_comp_mul_left (fun y => H (y + cn n)) ((n : ℝ)⁻¹),
        MeasureTheory.integral_add_right_eq_self H (cn n),
        inv_inv, abs_of_pos hn_pos, smul_eq_mul]
      -- ∫ s : ℝ, H s = (1 / f_n n (cn n)) * ∫ s in Ioo (-1) 1, Q_tail (...) * f_n n s
      have hH_ind : H = (Ioo (-1 : ℝ) 1).indicator (fun s =>
          (f_n n (cn n))⁻¹ * (Q_tail ((n : ℝ) * (bn - s) / (a * Real.sqrt (1 - s ^ 2))) * f_n n s)) := by
        ext s
        dsimp only [H]
        by_cases hs : s ∈ Ioo (-1 : ℝ) 1
        · have habs : |s| < 1 := abs_lt.mpr hs
          rw [Set.indicator_of_mem hs]
          simp only [habs, ↓reduceIte]
          ring
        · have habs : ¬ |s| < 1 := fun h => hs (abs_lt.mp h)
          rw [Set.indicator_of_notMem hs]
          simp only [habs, ↓reduceIte]
      rw [hH_ind, MeasureTheory.integral_indicator measurableSet_Ioo, integral_const_mul]
      ring
    rw [hsub]
    field_simp [hn_pos.ne', hfn_pos.ne']
  -- Dominated convergence for ∫ u : ℝ, g_n n u
  let dom : ℝ → ℝ := fun u =>
    if 0 ≤ u then Real.exp (-(lam c / 2) * u) else Real.exp (-2 * lam c * u) * Q_tail (-u / a)
  have hdom_int : Integrable dom volume := by
    have hmeas : AEStronglyMeasurable dom volume := by
      refine (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (measurable_const.mul measurable_id).exp
        ((measurable_const.mul measurable_id).exp.mul
          (Q_tail_continuous.measurable.comp (measurable_id.neg.div_const a)))).aestronglyMeasurable
    have h_right : IntegrableOn dom (Ici 0) volume := by
      have h_eq : EqOn dom (fun u => Real.exp (-(lam c / 2) * u)) (Ici 0) := by
        intro u hu; dsimp only [dom]; simp [hu.out]
      exact ((integrableOn_exp_mul_Ioi (by linarith : -(lam c / 2) < 0) 0).congr_set_ae
        Ioi_ae_eq_Ici.symm).congr_fun (fun u hu => (h_eq hu).symm) measurableSet_Ici
    have h_left : IntegrableOn dom (Iio 0) volume := by
      -- On u < 0, exp(-2 λ u) * Q_tail(-u / a) ≤ exp(-2 λ u - u² / (2 a²))
      have h_gauss : Integrable (fun u : ℝ => Real.exp (-2 * lam c * u - u ^ 2 / (2 * a ^ 2))) volume := by
        have h_eq : (fun u : ℝ => Real.exp (-2 * lam c * u - u ^ 2 / (2 * a ^ 2))) =
            (fun u : ℝ => Real.exp (2 * (lam c) ^ 2 * a ^ 2) *
              Real.exp (-(1 / (2 * a ^ 2)) * (u + 2 * lam c * a ^ 2) ^ 2)) := by
          ext u
          rw [← Real.exp_add]
          congr 1
          field_simp [ha.ne']
          ring
        rw [h_eq]
        exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * a ^ 2))).comp_add_right _).const_mul _
      refine Integrable.mono' h_gauss.integrableOn hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
      have hu_neg : ¬ (0 : ℝ) ≤ u := not_le.mpr hu.out
      dsimp only [dom]
      simp only [hu_neg, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Q_tail_nonneg _))]
      have hq := Q_tail_le_exp_neg_sq_div_two (x := -u / a)
        (div_nonneg (by linarith [hu.out]) (le_of_lt ha))
      calc
        Real.exp (-2 * lam c * u) * Q_tail (-u / a)
          ≤ Real.exp (-2 * lam c * u) * Real.exp (-((-u / a) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hq (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-2 * lam c * u - u ^ 2 / (2 * a ^ 2)) := by
              rw [← Real.exp_add]; congr 1; ring
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact h_left.union h_right
  have hlam_cont : ContinuousAt lam c := by
    unfold lam
    exact continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2)) h1c.ne'
  have hlam_n : Tendsto (fun n : ℕ => (1 - 3 / (n : ℝ)) * lam (cn n)) atTop (𝓝 (lam c)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 3 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using h1.mul (hlam_cont.tendsto.comp hcn)
  have hint_lim : Tendsto (fun n : ℕ => ∫ u : ℝ, g_n n u) atTop
      (𝓝 (∫ u : ℝ, Real.exp (-lam c * u) *
        Q_tail ((c * a ^ 2 / 2 - u) / (a * Real.sqrt (1 - c ^ 2))))) := by
    have hcn_in : ∀ᶠ n : ℕ in atTop, |cn n| < 1 ∧ 0 < cn n := by
      filter_upwards [hcn.eventually (Ioo_mem_nhds hc0 hc1)] with n hn
      exact ⟨abs_lt.mpr ⟨by linarith [hn.1], hn.2⟩, hn.1⟩
    have hlam_bounds : ∀ᶠ n : ℕ in atTop,
        lam c / 2 ≤ (1 - 3 / (n : ℝ)) * lam (cn n) ∧
        (1 - 3 / (n : ℝ)) * lam (cn n) ≤ 2 * lam c :=
      hlam_n.eventually (Icc_mem_nhds (by linarith) (by linarith))
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards with n
      have hmeas_fn : Measurable (f_n n) := by
        unfold f_n
        refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ measurable_const
        exact measurable_const.mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (((n : ℝ) - 3) / 2))
      dsimp only [g_n]
      refine (Measurable.ite
        (measurableSet_lt (continuous_abs.measurable.comp (measurable_const.add (measurable_id.div_const _)))
          measurable_const)
        ?_ measurable_const).aestronglyMeasurable
      refine ((hmeas_fn.comp (measurable_const.add (measurable_id.div_const _))).div_const _).mul ?_
      exact Q_tail_continuous.measurable.comp
        ((measurable_const.sub measurable_id).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub ((measurable_const.add (measurable_id.div_const _)).pow_const 2)))))
    · filter_upwards [eventually_ge_atTop 4, hcn_in, hlam_bounds] with n hn ⟨h1, hcn_pos⟩ ⟨hlo, hhi⟩
      filter_upwards with u
      dsimp only [g_n, dom]
      have hnonneg : 0 ≤ (if |cn n + u / (n : ℝ)| < 1 then
          f_n n (cn n + u / (n : ℝ)) / f_n n (cn n) *
            Q_tail (((n : ℝ) * (cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2) - cn n) - u) /
              (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2)))
        else 0) := by
        split_ifs
        · exact mul_nonneg (div_nonneg (f_n_nonneg (by omega) _) (le_of_lt (f_n_pos (by omega) h1)))
            (Q_tail_nonneg _)
        · exact le_rfl
      rw [Real.norm_of_nonneg hnonneg]
      split_ifs with habs hu0 hu0
      · have hbd := lemma1_part_a_bound hn h1 u
        calc
          _ ≤ Real.exp (-((1 - 3 / (n : ℝ)) * lam (cn n)) * u) * 1 :=
              mul_le_mul hbd (Q_tail_le_one _) (Q_tail_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-((1 - 3 / (n : ℝ)) * lam (cn n)) * u) := mul_one _
          _ ≤ Real.exp (-(lam c / 2) * u) := Real.exp_le_exp.mpr (by nlinarith)
      · have hbd := lemma1_part_a_bound hn h1 u
        set bn_val := cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hδ_nn : 0 ≤ a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2 := by
          have hle : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          exact div_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (sq_nonneg _)
        have hbn_ge : 0 ≤ (n : ℝ) * (bn_val - cn n) := by
          have hsq1 : 1 ≤ Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          exact mul_nonneg (by positivity) (by nlinarith)
        have hsqrt_le : Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; nlinarith
        have hsqrt_pos : 0 < Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2) := by
          apply Real.sqrt_pos.mpr
          have := abs_lt.mp habs; nlinarith
        have harg_ge : -u / a ≤ ((n : ℝ) * (bn_val - cn n) - u) /
            (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2)) := by
          have hu_neg : 0 < -u := by linarith
          calc
            -u / a = (-u) / (a * 1) := by ring
            _ ≤ (-u) / (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2)) :=
                div_le_div_of_nonneg_left (le_of_lt hu_neg) (mul_pos ha hsqrt_pos)
                  (mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt ha))
            _ ≤ ((n : ℝ) * (bn_val - cn n) - u) /
                (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2)) :=
                div_le_div_of_nonneg_right (by linarith only [hbn_ge]) (le_of_lt (mul_pos ha hsqrt_pos))
        have hq_le : Q_tail (((n : ℝ) * (bn_val - cn n) - u) /
            (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2))) ≤ Q_tail (-u / a) :=
          Q_tail_antitone harg_ge
        have hexp_le : Real.exp (-((1 - 3 / (n : ℝ)) * lam (cn n)) * u) ≤ Real.exp (-2 * lam c * u) :=
          Real.exp_le_exp.mpr (by
            have hu_lt : u < 0 := lt_of_not_ge hu0
            nlinarith only [hhi, hu_lt])
        exact mul_le_mul (hbd.trans hexp_le) hq_le (Q_tail_nonneg _) (le_of_lt (Real.exp_pos _))
      · exact le_of_lt (Real.exp_pos _)
      · exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Q_tail_nonneg _)
    · filter_upwards with u
      have hu_zero : Tendsto (fun n : ℕ => u / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcnu : Tendsto (fun n : ℕ => cn n + u / (n : ℝ)) atTop (𝓝 c) := by
        simpa using hcn.add hu_zero
      let arg_n : ℕ → ℝ := fun n =>
        ((n : ℝ) * (cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2) - cn n) - u) /
          (a * Real.sqrt (1 - (cn n + u / (n : ℝ)) ^ 2))
      let arg_lim : ℝ := (c * a ^ 2 / 2 - u) / (a * Real.sqrt (1 - c ^ 2))
      have harg_lim : Tendsto arg_n atTop (𝓝 arg_lim) := by
        apply Tendsto.div
        · exact hbn_lim.sub tendsto_const_nhds
        · exact tendsto_const_nhds.mul
            ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (hcnu.pow 2)))
        · exact (mul_pos ha (Real.sqrt_pos.mpr h1c)).ne'
      have hq_lim : Tendsto (fun n : ℕ => Q_tail (arg_n n)) atTop (𝓝 (Q_tail arg_lim)) :=
        (Q_tail_continuous.tendsto arg_lim).comp harg_lim
      have hprod := (lemma1_part_a_tendsto hc0 hc1 hcn u).mul hq_lim
      refine hprod.congr' ?_
      filter_upwards [hcnu.eventually (Ioo_mem_nhds (by linarith : (-1 : ℝ) < c) hc1)] with n hn
      have habs : |cn n + u / (n : ℝ)| < 1 := abs_lt.mpr hn
      dsimp only [g_n, arg_n]
      simp only [habs, ↓reduceIte]
  have hprod_lim := hpref.mul hint_lim
  rw [twoexp_identity hc0 hc1 ha] at hprod_lim
  exact hprod_lim.congr' (h_eq_ratio.mono fun n hn => hn.symm)

/-! ### Main Proof of Theorem 1 -/

/-- **Theorem 1** (Partial coverings at fixed angle, Sec. IV):
For `c ∈ (0, 1)` and `t > 0`, every sequence of `m_n ≥ 1` unit vectors and thresholds
`c_n ∈ (0, 1)` with `c_n → c` and `m_n v_n(c_n) → t` satisfies
`liminf_{n→∞} h(x_{n,1}, …, x_{n,m_n}; c_n) ≥ e^{-2t}`. -/
theorem theorem1_partial_covering
    (sidak : SidakInput) (sph : SphericalDisintegrationInput)
    {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht : 0 < t)
    {m : ℕ → ℕ} {x : ∀ n, Fin (m n) → Fin n → ℝ} {cn : ℕ → ℝ}
    (hm : ∀ n ≥ 4, 1 ≤ m n)
    (hx : ∀ n ≥ 4, ∀ i : Fin (m n), OnUnitSphere (x n i))
    (hcn_mem : ∀ n ≥ 4, cn n ∈ Ioo (0 : ℝ) 1)
    (hcn : Tendsto cn atTop (𝓝 c))
    (hmv : Tendsto (fun n => (m n : ℝ) * v_n n (cn n)) atTop (𝓝 t)) :
    Real.exp (-2 * t) ≤ liminf (fun n => uncoveredFrac (x n) (cn n)) atTop := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hlam : 0 < lam c := div_pos hc0 h1c
  -- Step 1: For every large `a > 0` with `π_a = 1 - t e^{-λ c a² / 4} > 0`,
  -- prove `liminf h_n ≥ π_a * exp(-k_a * t / π_a)`.
  have h_fixed_a : ∀ a : ℝ, 0 < a →
      let d := c * a ^ 2 / 4
      let πa := 1 - t * Real.exp (-lam c * d)
      let qa := Q_tail (c * a / 8)
      let ka := -Real.log (1 - 2 * qa) / qa
      0 < πa →
      πa * Real.exp (-ka * t / πa) ≤ liminf (fun n => uncoveredFrac (x n) (cn n)) atTop := by
    intro a ha d πa qa ka hπa
    have hqa_pos : 0 < qa := Q_tail_pos _
    have hqa_half : qa < 1 / 2 := Q_tail_lt_half_of_pos (by positivity)
    have hka_pos : 0 < ka := by
      dsimp only [ka]
      have hlog_neg : Real.log (1 - 2 * qa) < 0 := Real.log_neg (by linarith) (by linarith)
      exact div_pos (by linarith) hqa_pos
    -- Define b_n, τ_{n,i}(u), p_{n,i}(u), good event E_n
    let bn : ℕ → ℝ := fun n =>
      cn n * Real.sqrt (1 + a ^ 2 * ((n : ℝ) - (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) ^ 2)
    let τ : ∀ n, (Fin n → ℝ) → Fin (m n) → ℝ := fun n u i =>
      (n : ℝ) * (bn n - innerProd (x n i) u) / a
    let E : ∀ n, Set (Fin n → ℝ) := fun n =>
      {u | ∀ i : Fin (m n), innerProd (x n i) u ≤ cn n + d / (n : ℝ)}
    -- 1. Chebyshev error term → 0
    have h_cheb : Tendsto (fun n : ℕ =>
        2 * ((n : ℝ) - 1) / ((n : ℝ) ^ (3 / 4 : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      have hpow34 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun n : ℕ => 2 * (1 - (n : ℝ)⁻¹) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => 2 * (1 - (n : ℝ)⁻¹)) atTop (𝓝 2) := by
          have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
          rw [sub_zero] at hsub
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsub
        simpa using h1.mul hpow
      have hden : Tendsto (fun n : ℕ => (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hpow34
        rw [sub_zero] at hsub
        simpa using hsub.pow 2
      have hq := hnum.div hden one_ne_zero
      rw [zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (n : ℝ) ^ (3 / 4 : ℝ) * (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) = (n : ℝ) ^ (3 / 4 : ℝ) - 1 := by
        rw [mul_sub, mul_one, ← Real.rpow_add hn_pos]; norm_num
      have h2 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
      have h3 : (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1' : (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1', ← Real.rpow_sub hn_pos]; norm_num
      have hden_eq : ((n : ℝ) ^ (3 / 4 : ℝ) - 1) ^ 2 =
          (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
        rw [← h1, mul_pow, h2]
      have hnum_eq : 2 * ((n : ℝ) - 1) = (n : ℝ) * (2 * (1 - (n : ℝ)⁻¹)) := by
        field_simp [hn_pos.ne']
      simp only [Pi.div_apply]
      rw [hden_eq, hnum_eq, mul_div_mul_comm, h3]
      ring
    -- 2. Mean μ_n = m_n * E[p_i(U)] → t
    let μn : ℕ → ℝ := fun n =>
      (m n : ℝ) * ∫ s in Ioo (-1 : ℝ) 1,
        Q_tail ((n : ℝ) * (bn n - s) / (a * Real.sqrt (1 - s ^ 2))) * f_n n s
    have hμn_lim : Tendsto μn atTop (𝓝 t) := by
      have hmean := mean_one_sided_prob_tendsto hc0 hc1 ha hcn
      have hprod := hmv.mul hmean
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      have hv_pos : ∀ᶠ n in atTop, 0 < v_n n (cn n) := by
        have hpos_mv : ∀ᶠ n in atTop, 0 < (m n : ℝ) * v_n n (cn n) :=
          hmv.eventually (Ioi_mem_nhds ht)
        filter_upwards [eventually_ge_atTop 4, hpos_mv] with n hn hpos
        have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (hm n hn)
        exact pos_of_mul_pos_right hpos (le_of_lt hm_pos)
      filter_upwards [hv_pos] with n hvn
      dsimp only [μn, bn]
      field_simp [hvn.ne']
    -- 3. P(E_n) ≥ 1 - m_n * v_n(c_n + d/n) → π_a
    have h_mv_d : Tendsto (fun n : ℕ => (m n : ℝ) * v_n n (cn n + d / (n : ℝ)))
        atTop (𝓝 (t * Real.exp (-lam c * d))) := by
      have hb_d := lemma1_part_b hc0 hc1 hcn d
      have hb_0 := lemma1_part_b hc0 hc1 hcn 0
      simp only [zero_div, add_zero, mul_zero, Real.exp_zero] at hb_0
      have hratio := hb_d.div hb_0 (one_div_ne_zero hlam.ne')
      have hlim_eq : Real.exp (-lam c * d) / lam c / (1 / lam c) = Real.exp (-lam c * d) := by
        field_simp [hlam.ne']
      rw [hlim_eq] at hratio
      have hprod := hmv.mul hratio
      refine hprod.congr' ?_
      have hcn_in : ∀ᶠ n in atTop, |cn n| < 1 := by
        filter_upwards [hcn.eventually (Ioo_mem_nhds (by linarith : (-1 : ℝ) < c) hc1)] with n hn
        exact abs_lt.mpr hn
      have hv_pos : ∀ᶠ n in atTop, 0 < v_n n (cn n) := by
        have hpos_mv := hmv.eventually (Ioi_mem_nhds ht)
        filter_upwards [eventually_ge_atTop 4, hpos_mv] with n hn hpos
        have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (hm n hn)
        exact pos_of_mul_pos_right hpos (le_of_lt hm_pos)
      filter_upwards [eventually_ge_atTop 4, hcn_in, hv_pos] with n hn h1 hvn
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hf_ne : f_n n (cn n) ≠ 0 := (f_n_pos (by omega) h1).ne'
      simp only [Pi.mul_apply, Pi.div_apply]
      field_simp [hn_ne, hf_ne, hvn.ne']
    -- 4. Fix π' ∈ (0, π_a) and show liminf h_n ≥ π' * exp(-k_a * t / π')
    have h_pi_prime : ∀ π' : ℝ, 0 < π' → π' < πa →
        π' * Real.exp (-ka * t / π') ≤ liminf (fun n => uncoveredFrac (x n) (cn n)) atTop := by
      intro π' hπ'0 hπ'lt
      have h_event : ∀ᶠ n : ℕ in atTop,
          π' * Real.exp (-ka * μn n / π') -
            2 * ((n : ℝ) - 1) / ((n : ℝ) ^ (3 / 4 : ℝ) - 1) ^ 2 ≤
          uncoveredFrac (x n) (cn n) := by
        have hbn_ev : ∀ᶠ n : ℕ in atTop, c * a ^ 2 / 8 ≤ (n : ℝ) * (bn n - cn n) - d := by
          have hsub := (bn_asymptotic hc0 (a := a) hcn).sub (tendsto_const_nhds (x := d))
          have hval : c * a ^ 2 / 2 - d = c * a ^ 2 / 4 := by dsimp only [d]; ring
          rw [hval] at hsub
          have hlt8 : c * a ^ 2 / 8 < c * a ^ 2 / 4 := by
            have : 0 < c * a ^ 2 := mul_pos hc0 (sq_pos_of_pos ha)
            linarith
          exact hsub.eventually (Ici_mem_nhds hlt8)
        have hpe_ev : ∀ᶠ n : ℕ in atTop, π' ≤ 1 - (m n : ℝ) * v_n n (cn n + d / (n : ℝ)) := by
          have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h_mv_d
          exact h1.eventually (Ici_mem_nhds hπ'lt)
        filter_upwards [eventually_ge_atTop 4, hbn_ev, hpe_ev] with n hn hbn_lb hpe_lb
        haveI : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
        -- Measurability of E n
        have hE_meas : MeasurableSet (E n) := by
          have h_eq : E n = ⋂ i : Fin (m n), {u | innerProd (x n i) u ≤ cn n + d / (n : ℝ)} := by
            ext u; simp [E]
          rw [h_eq]
          refine MeasurableSet.iInter fun i => ?_
          have hcont : Continuous (fun u : Fin n → ℝ => innerProd (x n i) u) := by
            unfold innerProd; fun_prop
          exact isClosed_le hcont continuous_const |>.measurableSet
        -- Union bound: P(E n) ≥ 1 - m_n * v_n(c_n + d/n) ≥ π'
        have hPE_ge : π' ≤ (unifSphere n).real (E n) := by
          have hcompl : (E n)ᶜ ⊆ ⋃ i : Fin (m n), {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u} := by
            intro u hu
            simp only [E, mem_compl_iff, mem_setOf_eq, not_forall, not_le] at hu
            rcases hu with ⟨i, hi⟩
            exact mem_iUnion.mpr ⟨i, le_of_lt hi⟩
          have h_union : (unifSphere n) (E n)ᶜ ≤
              ∑ i : Fin (m n), (unifSphere n) {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u} :=
            (measure_mono hcompl).trans (measure_iUnion_fintype_le _ _)
          have h_union_real : (unifSphere n).real (E n)ᶜ ≤ (m n : ℝ) * v_n n (cn n + d / (n : ℝ)) := by
            have h1 : (unifSphere n).real (E n)ᶜ ≤
                ∑ i : Fin (m n), (unifSphere n).real {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u} := by
              rw [measureReal_def]
              have hfin : ∑ i : Fin (m n), (unifSphere n) {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u} ≠ ⊤ :=
                (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _).ne
              calc
                ((unifSphere n) (E n)ᶜ).toReal
                  ≤ (∑ i : Fin (m n), (unifSphere n) {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u}).toReal :=
                      ENNReal.toReal_mono hfin h_union
                _ = ∑ i : Fin (m n), (unifSphere n).real {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u} := by
                      rw [ENNReal.toReal_sum (fun i _ => (measure_lt_top _ _).ne)]; rfl
            calc
              (unifSphere n).real (E n)ᶜ
                ≤ ∑ i : Fin (m n), (unifSphere n).real {u | cn n + d / (n : ℝ) ≤ innerProd (x n i) u} := h1
              _ = ∑ _i : Fin (m n), v_n n (cn n + d / (n : ℝ)) :=
                    Finset.sum_congr rfl fun i _ => sph.cap_measure hn (x n i) (hx n hn i) _
              _ = (m n : ℝ) * v_n n (cn n + d / (n : ℝ)) := by simp
          have hprob_compl : (unifSphere n).real (E n) + (unifSphere n).real (E n)ᶜ = 1 := by
            rw [← measureReal_union disjoint_compl_right hE_meas.compl, union_compl_self,
              probReal_univ]
          linarith
        -- On E n, τ n u i ≥ c * a / 8 > 0 for all i
        have hτ_lb : ∀ u ∈ E n, ∀ i : Fin (m n), c * a / 8 ≤ τ n u i := by
          intro u hu i
          dsimp only [τ]
          have hui : innerProd (x n i) u ≤ cn n + d / (n : ℝ) := hu i
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hnum : (n : ℝ) * (bn n - cn n) - d ≤ (n : ℝ) * (bn n - innerProd (x n i) u) := by
            have h1 : bn n - (cn n + d / (n : ℝ)) ≤ bn n - innerProd (x n i) u := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
            have h3 : (n : ℝ) * (bn n - (cn n + d / (n : ℝ))) = (n : ℝ) * (bn n - cn n) - d := by
              field_simp [hn_pos.ne']
              ring
            linarith
          calc
            c * a / 8 = (c * a ^ 2 / 8) / a := by field_simp [ha.ne']
            _ ≤ ((n : ℝ) * (bn n - cn n) - d) / a := div_le_div_of_nonneg_right hbn_lb (le_of_lt ha)
            _ ≤ (n : ℝ) * (bn n - innerProd (x n i) u) / a :=
                div_le_div_of_nonneg_right hnum (le_of_lt ha)
        have hτ_pos : ∀ u ∈ E n, ∀ i : Fin (m n), 0 < τ n u i :=
          fun u hu i => lt_of_lt_of_le (by positivity) (hτ_lb u hu i)
        -- Define S_n(u) = ∑_i condExceedProb (x n i) u (τ n u i)
        let S : (Fin n → ℝ) → ℝ := fun u => ∑ i : Fin (m n), condExceedProb (x n i) u (τ n u i)
        -- On E n, condExceedProb ≤ qa
        have hp_le_qa : ∀ u ∈ E n, ∀ i : Fin (m n), condExceedProb (x n i) u (τ n u i) ≤ qa := by
          intro u hu i
          unfold condExceedProb
          split_ifs with habs
          · apply Q_tail_antitone
            have hsqrt_pos : 0 < Real.sqrt (1 - (innerProd (x n i) u) ^ 2) := by
              apply Real.sqrt_pos.mpr; have := abs_lt.mp habs; nlinarith
            have hsqrt_le : Real.sqrt (1 - (innerProd (x n i) u) ^ 2) ≤ 1 := by
              rw [Real.sqrt_le_one]; nlinarith
            calc
              c * a / 8 ≤ τ n u i := hτ_lb u hu i
              _ = τ n u i / 1 := (div_one _).symm
              _ ≤ τ n u i / Real.sqrt (1 - (innerProd (x n i) u) ^ 2) :=
                  div_le_div_of_nonneg_left (le_of_lt (hτ_pos u hu i)) hsqrt_pos hsqrt_le
          · exact le_of_lt hqa_pos
        -- Apply tangent perturbation reduction
        have hred := tangent_perturbation_reduction_proved sph hn (x n) (cn n) a
          (hx n hn) (hcn_mem n hn).1 ha (E n) hE_meas
        -- Pointwise on E n ∩ S^{n-1}: Pr_G(∀ i, |⟨Π_u x_i, G⟩| ≤ τ_i) ≥ exp(-ka * S u)
        have h_sidak_pt : ∀ᵐ u ∂((unifSphere n).restrict (E n)),
            Real.exp (-ka * S u) ≤
              (stdGaussN n).real {g | ∀ i : Fin (m n), |innerProd (projPerp u (x n i)) g| ≤ τ n u i} := by
          have hae_unit : ∀ᵐ u ∂((unifSphere n).restrict (E n)), OnUnitSphere u :=
            ae_restrict_of_ae (sph.unifSphere_ae_unit n (by omega))
          filter_upwards [ae_restrict_mem hE_meas, hae_unit] with u hu hunit
          have hsid := sidak.sidak_slab (fun i => projPerp u (x n i)) (τ n u)
            (by omega) (hm n hn) (hτ_pos u hu)
          have hprod_eq : ∏ i : Fin (m n), (stdGaussN n).real {g | |innerProd (projPerp u (x n i)) g| ≤ τ n u i} =
              ∏ i : Fin (m n), (1 - 2 * condExceedProb (x n i) u (τ n u i)) :=
            Finset.prod_congr rfl fun i _ =>
              proj_slab_prob_proved (x n i) u (τ n u i) (hx n hn i) hunit (hτ_pos u hu i)
          have hprod_ge : Real.exp (-ka * S u) ≤
              ∏ i : Fin (m n), (1 - 2 * condExceedProb (x n i) u (τ n u i)) := by
            dsimp only [S]
            rw [Finset.mul_sum, Real.exp_sum]
            gcongr with i _
            have h1 := one_sub_two_mul_ge_exp hqa_pos hqa_half
              (condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg) (hp_le_qa u hu i)
            have hexp_eq : -ka * condExceedProb (x n i) u (τ n u i) =
                -((-Real.log (1 - 2 * qa) / qa) * condExceedProb (x n i) u (τ n u i)) := by
              dsimp only [ka]; ring
            rw [hexp_eq]
            exact h1
          exact hprod_ge.trans (hprod_eq ▸ hsid)
        -- Integrability of S and RHS on E n
        have hS_meas : Measurable S := by
          refine Finset.measurable_sum _ fun i _ => ?_
          unfold condExceedProb
          have hip : Measurable (fun u : Fin n → ℝ => innerProd (x n i) u) := by
            unfold innerProd
            exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
          have hτi : Measurable (fun u : Fin n → ℝ => τ n u i) :=
            (measurable_const.mul (measurable_const.sub hip)).div_const a
          refine Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp hip) measurable_const)
            ?_ measurable_const
          exact Q_tail_continuous.measurable.comp
            (hτi.div (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hip.pow_const 2))))
        have hS_int_univ : Integrable S (unifSphere n) := by
          refine Integrable.mono' (integrable_const (m n : ℝ)) hS_meas.aestronglyMeasurable ?_
          filter_upwards with u
          have hnn : 0 ≤ S u := Finset.sum_nonneg fun i _ =>
            condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg
          rw [Real.norm_of_nonneg hnn]
          calc
            S u ≤ ∑ _i : Fin (m n), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              unfold condExceedProb; split_ifs
              · exact Q_tail_le_one _
              · norm_num
            _ = (m n : ℝ) := by simp
        -- Show ∫ u, S u dσ_n = μn n
        have hS_mean : ∫ u, S u ∂(unifSphere n) = μn n := by
          have h_each : ∀ i : Fin (m n),
              ∫ u, condExceedProb (x n i) u (τ n u i) ∂(unifSphere n) =
                ∫ s in Ioo (-1 : ℝ) 1,
                  Q_tail ((n : ℝ) * (bn n - s) / (a * Real.sqrt (1 - s ^ 2))) * f_n n s := by
            intro i
            let g : ℝ → ℝ := fun s =>
              if |s| < 1 then Q_tail ((n : ℝ) * (bn n - s) / (a * Real.sqrt (1 - s ^ 2))) else 0
            have hg_eq : (fun u => condExceedProb (x n i) u (τ n u i)) =
                (fun u => g (innerProd (x n i) u)) := by
              ext u; dsimp only [condExceedProb, g, τ]
              split_ifs
              · congr 1; ring
              · rfl
            have hg_meas : Measurable g := by
              refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
                ?_ measurable_const
              exact Q_tail_continuous.measurable.comp
                ((measurable_const.mul (measurable_const.sub measurable_id)).div
                  (measurable_const.mul (Real.continuous_sqrt.measurable.comp
                    (measurable_const.sub (measurable_id.pow_const 2)))))
            have hg_nn : ∀ s, 0 ≤ g s := fun s => by
              dsimp only [g]; split_ifs
              · exact Q_tail_nonneg _
              · exact le_rfl
            rw [hg_eq, sph.marginal_integral hn (x n i) (hx n hn i) g hg_meas hg_nn]
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
            have habs : |s| < 1 := abs_lt.mpr hs
            dsimp only [g]; simp [habs]
          dsimp only [S]
          have h_sum_int : ∀ (s : Finset (Fin (m n))),
              Integrable (fun u => ∑ i ∈ s, condExceedProb (x n i) u (τ n u i)) (unifSphere n) ∧
              ∫ u, (∑ i ∈ s, condExceedProb (x n i) u (τ n u i)) ∂(unifSphere n) =
                ∑ i ∈ s, ∫ u, condExceedProb (x n i) u (τ n u i) ∂(unifSphere n) := by
            have hint_i : ∀ i : Fin (m n),
                Integrable (fun u => condExceedProb (x n i) u (τ n u i)) (unifSphere n) := by
              intro i
              refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
              · unfold condExceedProb
                have hip : Measurable (fun u : Fin n → ℝ => innerProd (x n i) u) := by
                  unfold innerProd
                  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
                have hτi : Measurable (fun u : Fin n → ℝ => τ n u i) :=
                  (measurable_const.mul (measurable_const.sub hip)).div_const a
                exact (Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp hip) measurable_const)
                  (Q_tail_continuous.measurable.comp
                    (hτi.div (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hip.pow_const 2)))))
                  measurable_const).aestronglyMeasurable
              · filter_upwards with u
                rw [Real.norm_of_nonneg (condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg)]
                unfold condExceedProb; split_ifs
                · exact Q_tail_le_one _
                · norm_num
            intro s
            classical
            induction s using Finset.induction_on with
            | empty =>
                exact ⟨by simp, by simp⟩
            | @insert a_idx s' ha_not ih =>
                refine ⟨?_, ?_⟩
                · simp_rw [Finset.sum_insert ha_not]
                  exact (hint_i a_idx).add ih.1
                · simp_rw [Finset.sum_insert ha_not]
                  rw [← ih.2]
                  exact integral_add (hint_i a_idx) ih.1
          rw [(h_sum_int Finset.univ).2]
          simp_rw [h_each]
          simp [μn]
        -- ∫_{E n} S ≤ ∫ S = μn n
        have hS_E_le : ∫ u in E n, S u ∂(unifSphere n) ≤ μn n := by
          rw [← hS_mean]
          exact setIntegral_le_integral hS_int_univ
            (Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun i _ =>
              condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg)
        -- Conditional Jensen on E n
        have hPE_pos : 0 < (unifSphere n).real (E n) := lt_of_lt_of_le hπ'0 hPE_ge
        have hjensen := exp_neg_integral_ge (unifSphere n) hE_meas hPE_pos hS_int_univ.integrableOn
          (fun u _ => Finset.sum_nonneg fun i _ => condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg)
          (le_of_lt hka_pos)
        -- Monotonicity in ∫_{E n} S ≤ μn n and P(E n) ≥ π'
        have hμn_nn : 0 ≤ μn n := by
          rw [← hS_mean]
          exact integral_nonneg fun u => Finset.sum_nonneg fun i _ =>
            condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg
        have h_step1 : π' * Real.exp (-ka * μn n / π') ≤
            (unifSphere n).real (E n) * Real.exp (-ka * (∫ u in E n, S u ∂(unifSphere n)) / (unifSphere n).real (E n)) := by
          have h1 := pi_mul_exp_mono (le_of_lt hka_pos) hμn_nn hπ'0 hPE_ge
          have h2 : Real.exp (-ka * μn n / (unifSphere n).real (E n)) ≤
              Real.exp (-ka * (∫ u in E n, S u ∂(unifSphere n)) / (unifSphere n).real (E n)) := by
            apply Real.exp_le_exp.mpr
            apply div_le_div_of_nonneg_right _ (le_of_lt hPE_pos)
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hPE_pos))
        -- Integral of Sidák lower bound ≤ integral of slab probability
        have h_exp_int : IntegrableOn (fun u => Real.exp (-ka * S u)) (E n) (unifSphere n) := by
          refine Integrable.mono' (integrableOn_const (by exact (measure_lt_top _ _).ne) :
              IntegrableOn (fun _ => (1 : ℝ)) (E n) (unifSphere n)) ?_ ?_
          · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
              hS_meas.aestronglyMeasurable).restrict
          · filter_upwards with u
            rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
            have hS_nn : 0 ≤ S u := Finset.sum_nonneg fun i _ =>
              condExceedProb_nonneg_of_Q_nonneg _ _ _ Q_tail_nonneg
            exact Real.exp_le_one_iff.mpr (by nlinarith)
        -- If the slab probability function is integrable on E n, apply integral_mono_ae;
        -- note it is bounded in [0, 1] and we can check whether integral_mono_ae needs IntegrableOn.
        -- Wait: to avoid proving measurability of the slab probability in u, note that if it is not
        -- integrable the Bochner integral is 0 — NO, in Lean if it's not integrable then ∫ = 0
        -- which would break h_sidak_int ≤ hred! So let's prove AEStronglyMeasurable or check!
        -- Wait: `g ↦ ∏_i 1_{|⟨Π_u x_i, g⟩| ≤ τ_i(u)}` is measurable in `(u, g)`, so by Tonelli/Fubini
        -- `u ↦ (stdGaussN n).real {g | ∀ i, |⟨Π_u x_i, g⟩| ≤ τ_i(u)}` IS measurable!
        have h_slab_meas : Measurable (fun u : Fin n → ℝ =>
            (stdGaussN n).real {g | ∀ i : Fin (m n), |innerProd (projPerp u (x n i)) g| ≤ τ n u i}) := by
          have h_set_meas : MeasurableSet
              {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i : Fin (m n), |innerProd (projPerp p.1 (x n i)) p.2| ≤ τ n p.1 i} := by
            have h_eq : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i : Fin (m n), |innerProd (projPerp p.1 (x n i)) p.2| ≤ τ n p.1 i} =
                ⋂ i : Fin (m n), {p : (Fin n → ℝ) × (Fin n → ℝ) | |innerProd (projPerp p.1 (x n i)) p.2| ≤ τ n p.1 i} := by
              ext p; simp
            rw [h_eq]
            refine MeasurableSet.iInter fun i => ?_
            have hcont1 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                |innerProd (projPerp p.1 (x n i)) p.2|) := by
              unfold projPerp innerProd; fun_prop
            have hcont2 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => τ n p.1 i) := by
              unfold τ innerProd; fun_prop
            exact (isClosed_le hcont1 hcont2).measurableSet
          have : IsProbabilityMeasure (stdGaussN n) := by unfold stdGaussN; infer_instance
          have hmeas_enn : Measurable (fun u : Fin n → ℝ =>
              (stdGaussN n) {g | ∀ i : Fin (m n), |innerProd (projPerp u (x n i)) g| ≤ τ n u i}) :=
            _root_.measurable_measure_prodMk_left h_set_meas
          exact ENNReal.measurable_toReal.comp hmeas_enn
        have h_slab_int : IntegrableOn (fun u : Fin n → ℝ =>
            (stdGaussN n).real {g | ∀ i : Fin (m n), |innerProd (projPerp u (x n i)) g| ≤ τ n u i})
            (E n) (unifSphere n) := by
          have : IsProbabilityMeasure (stdGaussN n) := by
            unfold stdGaussN; infer_instance
          refine Integrable.mono' (integrableOn_const (by exact (measure_lt_top _ _).ne) :
              IntegrableOn (fun _ => (1 : ℝ)) (E n) (unifSphere n))
            h_slab_meas.aestronglyMeasurable.restrict ?_
          filter_upwards with u
          rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h_int_mono := integral_mono_ae h_exp_int h_slab_int h_sidak_pt
        linarith [h_step1.trans (hjensen.trans h_int_mono), hred]
      -- Take liminf as n → ∞
      have h_lhs_lim : Tendsto (fun n : ℕ =>
          π' * Real.exp (-ka * μn n / π') -
            2 * ((n : ℝ) - 1) / ((n : ℝ) ^ (3 / 4 : ℝ) - 1) ^ 2)
          atTop (𝓝 (π' * Real.exp (-ka * t / π'))) := by
        have h1 : Tendsto (fun n : ℕ => π' * Real.exp (-ka * μn n / π'))
            atTop (𝓝 (π' * Real.exp (-ka * t / π'))) :=
          tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
            ((tendsto_const_nhds.mul hμn_lim).div_const π'))
        simpa using h1.sub h_cheb
      rw [← h_lhs_lim.liminf_eq]
      refine liminf_le_liminf h_event h_lhs_lim.isBoundedUnder_ge ?_
      refine ⟨1, fun a ha => ?_⟩
      rw [Filter.eventually_map] at ha
      have h_le1 : ∀ᶠ n : ℕ in atTop, uncoveredFrac (x n) (cn n) ≤ 1 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n hn
        unfold uncoveredFrac
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      rcases (ha.and h_le1).exists with ⟨n, h1, h2⟩
      exact h1.trans h2
    -- Let π' ↑ π_a by continuity of π' ↦ π' * exp(-k_a * t / π')
    have hcont_pi : ContinuousOn (fun π' : ℝ => π' * Real.exp (-ka * t / π')) (Ioi 0) :=
      continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx))
    have hlim_pi : Tendsto (fun π' : ℝ => π' * Real.exp (-ka * t / π')) (𝓝[<] πa)
        (𝓝 (πa * Real.exp (-ka * t / πa))) :=
      (hcont_pi.continuousAt (Ioi_mem_nhds hπa)).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim_pi (by
      filter_upwards [Ioo_mem_nhdsLT hπa] with π' hπ'
      exact h_pi_prime π' hπ'.1 hπ'.2)
  -- Step 2: Let a → ∞: π_a → 1, q_a → 0, k_a → 2, so π_a * exp(-k_a * t / π_a) → exp(-2t).
  have hπa_lim : Tendsto (fun a : ℝ => 1 - t * Real.exp (-lam c * (c * a ^ 2 / 4))) atTop (𝓝 1) := by
    have hsq : Tendsto (fun a : ℝ => a ^ 2) atTop atTop :=
      (tendsto_id.atTop_mul_atTop₀ tendsto_id).congr fun a => (sq a).symm
    have hexp : Tendsto (fun a : ℝ => Real.exp (-lam c * (c * a ^ 2 / 4))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hconst : -(lam c * c / 4) < 0 := by
        have : 0 < lam c * c / 4 := by positivity
        linarith
      exact (Filter.Tendsto.const_mul_atTop_of_neg hconst hsq).congr fun a => by ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hexp)
  have hqa_lim : Tendsto (fun a : ℝ => Q_tail (c * a / 8)) atTop (𝓝 0) :=
    Q_tail_tendsto_zero_atTop.comp
      ((Filter.Tendsto.const_mul_atTop hc0 tendsto_id).atTop_div_const (by norm_num : (0 : ℝ) < 8))
  have hka_lim : Tendsto (fun a : ℝ => -Real.log (1 - 2 * Q_tail (c * a / 8)) / Q_tail (c * a / 8))
      atTop (𝓝 2) := by
    have hslope1 : Tendsto (fun y : ℝ => Real.log (1 + y) / y) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero
      simpa [smul_eq_mul, div_eq_inv_mul, Real.log_one] using hd
    have hmap : Tendsto (fun a : ℝ => -2 * Q_tail (c * a / 8)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h := (tendsto_const_nhds (x := (-2 : ℝ))).mul hqa_lim
          simpa using h) ?_
      filter_upwards with a
      exact mul_ne_zero (by norm_num) (Q_tail_pos _).ne'
    have hcomp := (hslope1.comp hmap).const_mul (2 : ℝ)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with a
    simp only [Function.comp_apply]
    have hq_ne : Q_tail (c * a / 8) ≠ 0 := (Q_tail_pos _).ne'
    have hsub : 1 + -2 * Q_tail (c * a / 8) = 1 - 2 * Q_tail (c * a / 8) := by ring
    rw [hsub]
    field_simp [hq_ne]
  have h_final_lim : Tendsto (fun a : ℝ =>
      let d := c * a ^ 2 / 4
      let πa := 1 - t * Real.exp (-lam c * d)
      let qa := Q_tail (c * a / 8)
      let ka := -Real.log (1 - 2 * qa) / qa
      πa * Real.exp (-ka * t / πa)) atTop (𝓝 (Real.exp (-2 * t))) := by
    have h1 := hπa_lim.mul ((Real.continuous_exp.tendsto (-2 * t / 1)).comp
      (((hka_lim.neg.mul (tendsto_const_nhds (x := t))).div hπa_lim one_ne_zero)))
    simpa using h1
  exact le_of_tendsto h_final_lim (by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hπa_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with a ha hπa
    exact h_fixed_a a ha hπa)

/-- **Theorem 1 (profile form)**: `t ↦ e^{-2t}` is an uncovered-fraction profile at every
angle `c ∈ (0, 1)` (Definition 1). -/
theorem theorem1_exp_neg_two_profile
    (sidak : SidakInput) (sph : SphericalDisintegrationInput)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsUncoveredProfile c (fun t => Real.exp (-2 * t)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · intro t ht
    exact ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩
  · intro t ht m x cn hm hx hcn_mem hcn hmv
    exact theorem1_partial_covering sidak sph hc0 hc1 ht hm hx hcn_mem hcn hmv

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
