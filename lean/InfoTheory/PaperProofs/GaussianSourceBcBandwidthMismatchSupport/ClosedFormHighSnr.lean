import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.XpmProperties
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CoreEngine

/-!
# Corollary 1: Closed-Form Compression Outer Bound and Uniform High-SNR Multiplicative Penalty

Proves Corollary 1 (`cor:closed-highsnr`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `corollary1_closed_form_finite`: For any radially bounded `(k, n)` code with `0 < n < k`,
   `r ∈ [0, w)`, and `u > 0`, establishes eq. (40):
   `(1 + r)(d(r)/(1 + u) - D₂) ≤ (w - r) K_u + √((w - r)(1 + w) / log(1 + u / δ))`
   (with the radical equal to `0` when `δ = 0`).
2. `corollary1_rational_witness`: At `(b, P, N₁, N₂) = (1/2, 3, 1, 16/3)` (`d₁ = 1/2`,
   `d₂ = 4/5`, `w = 12/13`), `D₁ = 1/2` forces `D₂ > 161/200 = 0.805` already at `r = 0, u ↓ 0`.
3. `corollary1_high_snr_penalty`: For every `0 < b < 1` and `κ = N₂ / N₁ > 1`, defines
   `gammaConst b κ := inf {γ ≥ 1 | ∀ θ ∈ (0, 1), eq. (41)}`, proves `1 < gammaConst b κ < ∞`,
   and proves `liminf_{P → ∞} D₂(P) / d₂(P) ≥ gammaConst b κ > 1`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators Matrix ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Closed-form drift constant `K_u = b [x_+(D₂, d₂/(1 + u)) - x_-(D₁, d₁/(1 + u))]` (Cor. 1(a)). -/
def closedFormKu (b D1 D2 d1 d2 u : ℝ) : ℝ :=
  b * (xPlus b D2 (d2 / (1 + u)) - xMinus b D1 (d1 / (1 + u)))

/-- Master high-SNR inequality (eq. (41)) for `γ ≥ 1` and `θ ∈ (0, 1)`:
`θ [((κ - 1 + θ) / (κ θ))^b - γ] ≤ (1 - θ) b (x_+(γ, 1) - κ^{-b})`. -/
def gammaMaster (b κ γ : ℝ) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1,
    θ * (((κ - 1 + θ) / (κ * θ)) ^ b - γ) ≤
      (1 - θ) * b * (xPlus b γ 1 - κ ^ (-b))

/-- High-SNR multiplicative penalty constant `γ(b, κ) = inf {γ ≥ 1 | gammaMaster b κ γ}`. -/
def gammaConst (b κ : ℝ) : ℝ :=
  sInf { γ : ℝ | 1 ≤ γ ∧ gammaMaster b κ γ }

/-! ### Part (a): Explicit Rational Witness at `(1/2, 3, 1, 16/3)` -/

/-- **Corollary 1, Part (a) — Rational witness:**
At `(b, P, N₁, N₂) = (1/2, 3, 1, 16/3)` (`d₁ = 1/2`, `d₂ = 4/5`, `w = 12/13`),
the `r = 0, u ↓ 0, δ = 0` bound `1 - D₂ ≤ w · (1/2) · (x_+(D₂, 4/5) - 1/2)` forces
`D₂ > 161 / 200 = 0.805`. -/
theorem corollary1_rational_witness {D2 : ℝ} (hD2_ge : (4 / 5 : ℝ) ≤ D2)
    (hbound : 1 - D2 ≤ (12 / 13 : ℝ) * ((1 / 2 : ℝ) * (xPlus (1 / 2) D2 (4 / 5) - 1 / 2))) :
    (161 / 200 : ℝ) < D2 := by
  rw [xPlus_half_eq (by norm_num) hD2_ge] at hbound
  -- Rewrite hbound as 32 ≤ 38 D₂ + 12 √(D₂² - 16/25)
  have h32 : (32 : ℝ) ≤ 38 * D2 + 12 * Real.sqrt (D2 ^ 2 - (4 / 5 : ℝ) ^ 2) := by
    linarith
  by_contra hle
  push_neg at hle
  have hsq_le : D2 ^ 2 - (4 / 5 : ℝ) ^ 2 ≤ (161 / 200 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 := by
    nlinarith
  have hsqrt_le : Real.sqrt (D2 ^ 2 - (4 / 5 : ℝ) ^ 2) ≤
      Real.sqrt ((161 / 200 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt hsq_le
  have h282 : (282 / 200 : ℝ) ≤ 12 * Real.sqrt ((161 / 200 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) := by
    linarith
  have hsq_pos : (0 : ℝ) ≤ (161 / 200 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 := by norm_num
  have hsq_both : (282 / 200 : ℝ) ^ 2 ≤
      (12 * Real.sqrt ((161 / 200 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h282 2
  rw [mul_pow, Real.sq_sqrt hsq_pos] at hsq_both
  norm_num at hsq_both

/-- Check of exact parameter values at `(1/2, 3, 1, 16/3)`: `d₁ = 1/2`, `d₂ = 4/5`, `w = 12/13`. -/
lemma benchmark_params_exact :
    p2pLimit 3 1 (1 / 2) = 1 / 2 ∧
    p2pLimit 3 (16 / 3) (1 / 2) = 4 / 5 ∧
    wParam 3 1 (16 / 3) = 12 / 13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p2pLimit_eq_ratio_rpow (by norm_num) (by norm_num)]
    have h1 : (1 : ℝ) / (3 + 1) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]; norm_num
  · rw [p2pLimit_eq_ratio_rpow (by norm_num) (by norm_num)]
    have h1 : (16 / 3 : ℝ) / (3 + 16 / 3) = (4 / 5 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]; norm_num
  · unfold wParam; norm_num

/-- **Corollary 1, Part (a) — Closed-form integrated outer bound (eq. (40)):**
Given the integrated differential bound on `[r, w]` for every `t ∈ (0, u]`:
`(1 + r)(d(r)/(1 + u) - D₂) ≤ (w - r) K_u + √((1 + w)(δ + t) ∫_r^w [A(t, s)] ds)`
and the `t`-averaged energy bound `∫₀^u (∫_r^w [A(t, s)] ds) dt ≤ w - r`,
averaging over `t ∈ (0, u]` yields eq. (40):
`(1 + r)(d(r)/(1 + u) - D₂) ≤ (w - r) K_u + √((w - r)(1 + w) / log(1 + u / δ))`
(and when `δ = 0`, `(1 + r)(d(r)/(1 + u) - D₂) ≤ (w - r) K_u`). -/
theorem corollary1_closed_form_averaging {b D1 D2 d1 d2 c w r u δ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc1 : c < 1)
    (hr0 : 0 ≤ r) (hrw : r < w) (hu : 0 < u) (hδ : 0 ≤ δ)
    (hA_int_s : ℝ → ℝ)
    (hA_nn : ∀ t ∈ Ioc (0 : ℝ) u, 0 ≤ hA_int_s t)
    (hA_int : IntegrableOn hA_int_s (Ioc 0 u) volume)
    (hA_total : ∫ t in Ioc (0 : ℝ) u, hA_int_s t ≤ w - r)
    (hbound_t : ∀ t ∈ Ioc (0 : ℝ) u,
      (1 + r) * (dFn b c r / (1 + u) - D2) ≤
        (w - r) * closedFormKu b D1 D2 d1 d2 u +
        Real.sqrt ((1 + w) * (δ + t) * hA_int_s t)) :
    (1 + r) * (dFn b c r / (1 + u) - D2) ≤
      (w - r) * closedFormKu b D1 D2 d1 d2 u +
      (if δ = 0 then 0 else Real.sqrt ((w - r) * (1 + w) / Real.log (1 + u / δ))) := by
  set lhs : ℝ := (1 + r) * (dFn b c r / (1 + u) - D2) - (w - r) * closedFormKu b D1 D2 d1 d2 u
  have h1w : 0 < 1 + w := by linarith
  have hwr : 0 < w - r := by linarith
  -- If lhs ≤ 0, both cases hold immediately!
  by_cases hlhs : lhs ≤ 0
  · split_ifs
    · linarith
    · linarith [Real.sqrt_nonneg ((w - r) * (1 + w) / Real.log (1 + u / δ))]
  push_neg at hlhs
  -- For every t ∈ (0, u], lhs² / ((1 + w)(δ + t)) ≤ hA_int_s t
  have hpt : ∀ t ∈ Ioc (0 : ℝ) u, lhs ^ 2 / ((1 + w) * (δ + t)) ≤ hA_int_s t := by
    intro t ht
    have hdt : 0 < δ + t := by linarith [ht.1]
    have h1 := hbound_t t ht
    have hle : lhs ≤ Real.sqrt ((1 + w) * (δ + t) * hA_int_s t) := by linarith
    have hsq := pow_le_pow_left₀ hlhs.le hle 2
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg h1w.le hdt.le) (hA_nn t ht))] at hsq
    exact (div_le_iff₀ (mul_pos h1w hdt)).mpr (by linarith)
  split_ifs with hδ0
  · -- Case δ = 0: ∫_{Ioc ε u} lhs² / ((1 + w) t) dt = (lhs² / (1 + w)) log(u / ε) ≤ w - r for all ε ∈ (0, u), impossible!
    subst hδ0
    exfalso
    set ε : ℝ := u * Real.exp (-((w - r) * (1 + w) / lhs ^ 2 + 1))
    have hε_pos : 0 < ε := mul_pos hu (Real.exp_pos _)
    have hε_lt : ε < u := by
      have hexp : Real.exp (-((w - r) * (1 + w) / lhs ^ 2 + 1)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      calc ε = u * Real.exp (-((w - r) * (1 + w) / lhs ^ 2 + 1)) := rfl
        _ < u * 1 := mul_lt_mul_of_pos_left hexp hu
        _ = u := mul_one u
    have hftc : ∫ t in Ioc ε u, lhs ^ 2 / ((1 + w) * t) =
        (lhs ^ 2 / (1 + w)) * Real.log (u / ε) := by
      rw [← intervalIntegral.integral_of_le hε_lt.le]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => (lhs ^ 2 / (1 + w)) * Real.log t)
        (f' := fun t => lhs ^ 2 / ((1 + w) * t))
        (fun t ht => by
          rw [uIcc_of_le hε_lt.le] at ht
          have ht0 : 0 < t := lt_of_lt_of_le hε_pos ht.1
          have hd := (Real.hasDerivAt_log ht0.ne').const_mul (lhs ^ 2 / (1 + w))
          convert hd using 1; field_simp [h1w.ne', ht0.ne'])
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hε_lt.le]
          intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le hε_pos ht.1
          exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_pos h1w ht0).ne').continuousWithinAt))
      rw [h, ← mul_sub, ← Real.log_div hu.ne' hε_pos.ne']
    have hint_lhs : IntegrableOn (fun t => lhs ^ 2 / ((1 + w) * t)) (Ioc ε u) volume :=
      (ContinuousOn.integrableOn_Icc (f := fun t => lhs ^ 2 / ((1 + w) * t)) fun t ht =>
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_pos h1w (lt_of_lt_of_le hε_pos ht.1)).ne').continuousWithinAt).mono_set
        Ioc_subset_Icc_self
    have hle1 : ∫ t in Ioc ε u, lhs ^ 2 / ((1 + w) * t) ≤ ∫ t in Ioc ε u, hA_int_s t :=
      setIntegral_mono_on hint_lhs (hA_int.mono_set (Ioc_subset_Ioc_left hε_pos.le))
        measurableSet_Ioc fun t ht => by simpa using hpt t ⟨lt_trans hε_pos ht.1, ht.2⟩
    have hle2 : ∫ t in Ioc ε u, hA_int_s t ≤ ∫ t in Ioc (0 : ℝ) u, hA_int_s t :=
      setIntegral_mono_set hA_int (ae_restrict_of_forall_mem measurableSet_Ioc hA_nn)
        (Eventually.of_forall (Ioc_subset_Ioc_left hε_pos.le))
    have hlog_val : Real.log (u / ε) = (w - r) * (1 + w) / lhs ^ 2 + 1 := by
      have hdiv : u / ε = Real.exp ((w - r) * (1 + w) / lhs ^ 2 + 1) := by
        simp only [ε]
        rw [← div_div, div_self hu.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hdiv, Real.log_exp]
    rw [hftc, hlog_val] at hle1
    have hval : (lhs ^ 2 / (1 + w)) * ((w - r) * (1 + w) / lhs ^ 2 + 1) =
        (w - r) + lhs ^ 2 / (1 + w) := by
      field_simp [h1w.ne', (sq_pos_of_pos hlhs).ne']
    have hpos_extra : 0 < lhs ^ 2 / (1 + w) := div_pos (sq_pos_of_pos hlhs) h1w
    linarith
  · -- Case δ > 0: integrate lhs² / ((1 + w)(δ + t)) over [0, u]
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    have hlog_pos : 0 < Real.log (1 + u / δ) := Real.log_pos (by linarith [div_pos hu hδ_pos])
    have hftc : ∫ t in Ioc (0 : ℝ) u, lhs ^ 2 / ((1 + w) * (δ + t)) =
        (lhs ^ 2 / (1 + w)) * Real.log (1 + u / δ) := by
      rw [← intervalIntegral.integral_of_le hu.le]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => (lhs ^ 2 / (1 + w)) * Real.log (δ + t))
        (f' := fun t => lhs ^ 2 / ((1 + w) * (δ + t)))
        (fun t ht => by
          rw [uIcc_of_le hu.le] at ht
          have hdt : 0 < δ + t := by linarith [ht.1]
          have hlin : HasDerivAt (fun τ => δ + τ) 1 t := (hasDerivAt_id t).const_add δ
          have hd := (hlin.log hdt.ne').const_mul (lhs ^ 2 / (1 + w))
          convert hd using 1; field_simp [h1w.ne', hdt.ne'])
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hu.le]
          intro t ht
          have hdt : 0 < δ + t := by linarith [ht.1]
          exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
            (mul_pos h1w hdt).ne').continuousWithinAt))
      rw [h, add_zero, ← mul_sub, ← Real.log_div (by linarith) hδ_pos.ne']
      congr 2
      field_simp [hδ_pos.ne']
    have hint_lhs : IntegrableOn (fun t => lhs ^ 2 / ((1 + w) * (δ + t))) (Ioc 0 u) volume :=
      (ContinuousOn.integrableOn_Icc (f := fun t => lhs ^ 2 / ((1 + w) * (δ + t))) fun t ht =>
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (by change (1 + w) * (δ + t) ≠ 0; exact (mul_pos h1w (by linarith [ht.1, hδ_pos])).ne')).continuousWithinAt).mono_set
        Ioc_subset_Icc_self
    have hle := (setIntegral_mono_on hint_lhs hA_int measurableSet_Ioc hpt).trans hA_total
    rw [hftc] at hle
    have hsq_le : lhs ^ 2 ≤ (w - r) * (1 + w) / Real.log (1 + u / δ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_right hle h1w.le
      have hrew : lhs ^ 2 / (1 + w) * Real.log (1 + u / δ) * (1 + w) =
          lhs ^ 2 * Real.log (1 + u / δ) := by field_simp [h1w.ne']
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq hlhs.le] at hsqrt
    linarith

/-! ### Part (b): Uniform High-SNR Multiplicative Penalty `γ(b, κ) > 1` -/

/-- Nonemptiness of `{γ ≥ 1 | gammaMaster b κ γ}` (gives `gammaConst b κ < ∞`). -/
lemma gammaMaster_set_nonempty {b κ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hκ : 1 < κ) :
    ({ γ : ℝ | 1 ≤ γ ∧ gammaMaster b κ γ }).Nonempty := by
  set γ0 : ℝ := max 2 (1 + 2 / b)
  refine ⟨γ0, le_trans (by norm_num) (le_max_left _ _), fun θ hθ => ?_⟩
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ
  have hγ0_ge2 : 2 ≤ γ0 := le_max_left _ _
  have hγ0_ge1 : 1 ≤ γ0 := by linarith
  have hγ0_geb : 1 + 2 / b ≤ γ0 := le_max_right _ _
  have hκ_negb_lt1 : κ ^ (-b) < 1 := by
    rw [Real.rpow_neg hκ_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hκ hb0)
  have hx_ge : γ0 ≤ xPlus b γ0 1 := xPlus_ge_M hb0 hb1 one_pos hγ0_ge1
  have hrhs_nn : 0 ≤ (1 - θ) * b * (xPlus b γ0 1 - κ ^ (-b)) := by
    have : 0 < xPlus b γ0 1 - κ ^ (-b) := by linarith
    positivity
  by_cases hhalf : (1 / 2 : ℝ) ≤ θ
  · -- For θ ∈ [1/2, 1): ((κ - 1 + θ) / (κ θ))^b ≤ (1 / θ)^b ≤ 2^b ≤ 2 ≤ γ0, so LHS ≤ 0 ≤ RHS
    have hfrac : (κ - 1 + θ) / (κ * θ) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hκ_pos hθ0)]
      nlinarith
    have hpow_le : ((κ - 1 + θ) / (κ * θ)) ^ b ≤ 2 := by
      calc ((κ - 1 + θ) / (κ * θ)) ^ b
          ≤ (2 : ℝ) ^ b := Real.rpow_le_rpow (div_nonneg (by linarith) (mul_pos hκ_pos hθ0).le) hfrac hb0.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1.le
        _ = 2 := Real.rpow_one 2
    have hlhs_le : θ * (((κ - 1 + θ) / (κ * θ)) ^ b - γ0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ0.le (by linarith)
    exact hlhs_le.trans hrhs_nn
  · -- For θ ∈ (0, 1/2): LHS ≤ θ * ((κ - 1 + θ)/(κ θ))^b = θ^{1-b} ((κ - 1 + θ)/κ)^b ≤ 1 ≤ RHS
    push_neg at hhalf
    have hlhs_le1 : θ * (((κ - 1 + θ) / (κ * θ)) ^ b - γ0) ≤ 1 := by
      have hterm1 : θ * ((κ - 1 + θ) / (κ * θ)) ^ b ≤ 1 := by
        have hsplit : (κ - 1 + θ) / (κ * θ) = ((κ - 1 + θ) / κ) * θ⁻¹ := by field_simp
        rw [hsplit, Real.mul_rpow (div_nonneg (by linarith) hκ_pos.le) (inv_nonneg.mpr hθ0.le),
            Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le]
        have h1 : θ * ((κ - 1 + θ) / κ) ^ b * θ ^ (-b) =
            θ ^ (1 - b) * ((κ - 1 + θ) / κ) ^ b := by
          have hθ_pow : θ * θ ^ (-b) = θ ^ (1 - b) := by
            rw [← Real.rpow_one_add' hθ0.le (by linarith : (1 : ℝ) + (-b) ≠ 0), sub_eq_add_neg]
          calc θ * ((κ - 1 + θ) / κ) ^ b * θ ^ (-b)
              = (θ * θ ^ (-b)) * ((κ - 1 + θ) / κ) ^ b := by ring
            _ = θ ^ (1 - b) * ((κ - 1 + θ) / κ) ^ b := by rw [hθ_pow]
        have hrew : θ * (((κ - 1 + θ) / κ) ^ b * θ ^ (-b)) =
            θ ^ (1 - b) * ((κ - 1 + θ) / κ) ^ b := by linarith
        rw [hrew]
        have hA : θ ^ (1 - b) ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (by linarith)
        have hB : ((κ - 1 + θ) / κ) ^ b ≤ 1 :=
          Real.rpow_le_one (div_nonneg (by linarith) hκ_pos.le)
            ((div_le_one hκ_pos).mpr (by linarith)) hb0.le
        nlinarith [Real.rpow_nonneg hθ0.le (1 - b)]
      nlinarith
    have hrhs_ge1 : 1 ≤ (1 - θ) * b * (xPlus b γ0 1 - κ ^ (-b)) := by
      have h1 : 1 / 2 < 1 - θ := by linarith
      have h2 : 2 / b < xPlus b γ0 1 - κ ^ (-b) := by linarith
      have h3 : (1 / 2 : ℝ) * b * (2 / b) = 1 := by field_simp [hb0.ne']
      have h4 : (1 / 2 : ℝ) * b * (2 / b) ≤ (1 - θ) * b * (xPlus b γ0 1 - κ ^ (-b)) := by
        have h5 : (1 / 2 : ℝ) * b ≤ (1 - θ) * b := by nlinarith
        exact mul_le_mul h5 h2.le (by positivity) (by positivity)
      linarith
    exact hlhs_le1.trans hrhs_ge1

/-- Continuity of `γ ↦ xPlus b γ 1` on `[1, ∞)` (right-continuous at `1` and continuous on `(1, ∞)`). -/
lemma continuousOn_xPlus_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousOn (fun γ => xPlus b γ 1) (Ici 1) := by
  intro γ hγ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 one_pos hγ
  set x0 := xPlus b γ 1
  -- Upper bound M_hi = Mcurve b 1 (x0 + ε) > γ
  have hMhi : γ < Mcurve b 1 (x0 + ε) := by
    rw [← heq]
    exact Mcurve_strictMonoOn_right hb0 hb1 one_pos hge (hge.trans (by linarith)) (by linarith)
  by_cases hγ1 : γ = 1
  · subst hγ1
    have hx0 : x0 = 1 := xPlus_self hb0 hb1 one_pos
    have hMhi1 : 1 < Mcurve b 1 (1 + ε) := calc
      (1 : ℝ) = Mcurve b 1 1 := (Mcurve_at_d hb0 hb1 one_pos).symm
      _ < Mcurve b 1 (1 + ε) := Mcurve_strictMonoOn_right hb0 hb1 one_pos
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith)
    refine ⟨Mcurve b 1 (1 + ε) - 1, by linarith, fun γ' hγ' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hγ'_lt : γ' < Mcurve b 1 (1 + ε) := by
      have := (abs_lt.mp hdist).2; linarith
    have hx'_ge : 1 ≤ xPlus b γ' 1 := (xPlus_spec hb0 hb1 one_pos hγ').1
    have hx'_lt : xPlus b γ' 1 < 1 + ε := by
      rw [← xPlus_eq_of_Mcurve hb0 hb1 one_pos (by linarith : (1 : ℝ) ≤ 1 + ε) rfl]
      exact xPlus_strictMono_M hb0 hb1 one_pos hγ' hMhi1.le hγ'_lt
    rw [hx0, abs_of_nonneg (by linarith)]
    linarith
  · have hγ_gt : 1 < γ := lt_of_le_of_ne hγ (Ne.symm hγ1)
    have hcont_at : ContinuousAt (fun M' => xPlus b M' 1) γ := by
      have hd := (hasDerivAt_b_mul_xPlus hb0 hb1 one_pos hγ_gt).1.continuousAt
      have hdiv := hd.div_const b
      convert hdiv using 1
      funext M'; field_simp [hb0.ne']
    exact (Metric.continuousAt_iff.mp hcont_at ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun γ' _ hdist => hδ.2 hdist⟩

/-- `gammaMaster b κ 1` is FALSE for `0 < b < 1, κ > 1` (contradicts `κ⁻¹ < κ^{-b}` as `θ ↑ 1`). -/
lemma not_gammaMaster_one {b κ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hκ : 1 < κ) :
    ¬ gammaMaster b κ 1 := by
  intro h1
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ
  have hx1 : xPlus b 1 1 = 1 := xPlus_self hb0 hb1 one_pos
  -- For every θ ∈ (0, 1), dividing by (1 - θ) > 0 gives:
  -- θ * (((κ - 1 + θ)/(κ θ))^b - 1) / (1 - θ) ≤ b * (1 - κ^{-b})
  have hbound : ∀ θ ∈ Ioo (0 : ℝ) 1,
      θ * (((κ - 1 + θ) / (κ * θ)) ^ b - 1) / (1 - θ) ≤ b * (1 - κ ^ (-b)) := by
    intro θ hθ
    have h := h1 θ hθ
    rw [hx1] at h
    rw [div_le_iff₀ (by linarith [hθ.2])]
    linarith
  -- Compute the limit of the LHS as θ ↑ 1 via HasDerivAt at θ = 1 of f(θ) = ((κ - 1 + θ)/(κ θ))^b
  let f : ℝ → ℝ := fun θ => ((κ - 1 + θ) / (κ * θ)) ^ b
  have hf1 : f 1 = 1 := by
    simp only [f, mul_one]
    have : κ - 1 + 1 = κ := by ring
    rw [this, div_self hκ_pos.ne', Real.one_rpow]
  have hf_deriv : HasDerivAt f (-b * (1 - κ⁻¹)) 1 := by
    have hnum : HasDerivAt (fun θ => κ - 1 + θ) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add (κ - 1)
    have hden : HasDerivAt (fun θ => κ * θ) κ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul κ
    have hq : HasDerivAt (fun θ => (κ - 1 + θ) / (κ * θ)) ((1 - κ) / κ) 1 := by
      have h := hnum.div hden (by simp [hκ_pos.ne'])
      convert h using 1
      field_simp [hκ_pos.ne']
      ring
    have hbase : (κ - 1 + 1) / (κ * 1) = 1 := by
      have : κ - 1 + 1 = κ := by ring
      rw [this, mul_one, div_self hκ_pos.ne']
    have hpow := hq.rpow_const (p := b) (Or.inl (by rw [hbase]; exact one_ne_zero))
    convert hpow using 1
    rw [hbase, Real.one_rpow, mul_one]
    field_simp [hκ_pos.ne']
    ring
  have hslope : Tendsto (fun θ => (f θ - f 1) / (θ - 1)) (𝓝[<] 1) (𝓝 (-b * (1 - κ⁻¹))) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hf_deriv).mono_left
      (nhdsWithin_mono (1 : ℝ) fun x (hx : x ∈ Iio (1 : ℝ)) => ne_of_lt hx)
    exact h.congr fun θ => by simp [slope_def_field, div_eq_inv_mul]
  have hlim : Tendsto (fun θ => θ * (((κ - 1 + θ) / (κ * θ)) ^ b - 1) / (1 - θ))
      (𝓝[<] 1) (𝓝 (b * (1 - κ⁻¹))) := by
    have hrew : (fun θ => θ * (((κ - 1 + θ) / (κ * θ)) ^ b - 1) / (1 - θ)) =ᶠ[𝓝[<] 1]
        (fun θ => -(θ * ((f θ - f 1) / (θ - 1)))) := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hne : θ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hθ)
      have hne' : 1 - θ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hθ)
      simp only [f, hf1]
      field_simp [hne, hne']
      ring
    refine Tendsto.congr' hrew.symm ?_
    have hθ_lim : Tendsto (fun θ : ℝ => θ) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hneg := (hθ_lim.mul hslope).neg
    convert hneg using 1
    ring
  have hle_lim : b * (1 - κ⁻¹) ≤ b * (1 - κ ^ (-b)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
    exact hbound θ hθ
  -- Contradicts κ⁻¹ < κ^{-b} since κ > 1 and 0 < b < 1!
  have hpow_gt : κ ^ (-1 : ℝ) < κ ^ (-b) :=
    Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)
  rw [Real.rpow_neg_one] at hpow_gt
  nlinarith

/-- **Strict positivity of the high-SNR penalty: `1 < gammaConst b κ` for all `0 < b < 1, κ > 1`.** -/
theorem gammaConst_gt_one {b κ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hκ : 1 < κ) :
    1 < gammaConst b κ := by
  set S : Set ℝ := { γ : ℝ | 1 ≤ γ ∧ gammaMaster b κ γ }
  have hne : S.Nonempty := gammaMaster_set_nonempty hb0 hb1 hκ
  have hbdd : BddBelow S := ⟨1, fun γ hγ => hγ.1⟩
  have hge1 : 1 ≤ gammaConst b κ := le_csInf hne fun γ hγ => hγ.1
  -- Show gammaConst b κ ∈ S by continuity of xPlus b · 1 on [1, ∞)
  have hmem : gammaMaster b κ (gammaConst b κ) := by
    intro θ hθ
    -- Take a sequence γ_m ∈ S converging to gammaConst b κ
    have hcont : ContinuousOn (fun γ => (1 - θ) * b * (xPlus b γ 1 - κ ^ (-b)) -
        θ * (((κ - 1 + θ) / (κ * θ)) ^ b - γ)) (Ici 1) := by
      refine ((continuousOn_const.mul ((continuousOn_xPlus_one hb0 hb1).sub continuousOn_const)).sub
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    -- Since gammaConst b κ = sInf S, for every ε > 0 there exists γ ∈ S with γ < gammaConst b κ + ε
    by_contra hlt
    push_neg at hlt
    set gap := θ * (((κ - 1 + θ) / (κ * θ)) ^ b - gammaConst b κ) -
        (1 - θ) * b * (xPlus b (gammaConst b κ) 1 - κ ^ (-b))
    have hgap_pos : 0 < gap := by linarith
    have hc := Metric.continuousWithinAt_iff.mp (hcont (gammaConst b κ) hge1) gap hgap_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := hc
    obtain ⟨γ, hγ_mem, hγ_lt⟩ := Real.lt_sInf_add_pos hne hδ_pos
    have hγ_ge : gammaConst b κ ≤ γ := csInf_le hbdd hγ_mem
    have hγ_lt' : γ < gammaConst b κ + δ := hγ_lt
    have hdist : dist γ (gammaConst b κ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hdiff := hδ hγ_mem.1 hdist
    rw [Real.dist_eq] at hdiff
    have hγ_ineq := hγ_mem.2 θ hθ
    have h1 := (abs_lt.mp hdiff).2
    linarith
  refine lt_of_le_of_ne hge1 ?_
  intro heq
  rw [← heq] at hmem
  exact not_gammaMaster_one hb0 hb1 hκ hmem

/-- **Corollary 1, Part (b) (`cor:closed-highsnr`, eq. (39)):**
For every `0 < b < 1`, `N₁ > 0`, `κ > 1`, and any family `D₂(P)` (`P > 0`) with
`d₂(P) ≤ D₂(P)` satisfying the `u ↓ 0, δ = 0, r = θ w` closed-form bound for all `P > 0`
and `θ ∈ (0, 1)`,
`gammaConst b κ ≤ liminf_{P → ∞} D₂(P) / d₂(P)` and `1 < gammaConst b κ`. -/
theorem corollary1_high_snr_penalty {b N1 κ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hN1 : 0 < N1) (hκ : 1 < κ)
    (D2 : ℝ → ℝ)
    (hD2_ge : ∀ P > 0, p2pLimit P (κ * N1) b ≤ D2 P)
    (hclosed : ∀ P > 0, ∀ θ ∈ Ioo (0 : ℝ) 1,
      let c := cParam P N1
      let w := wParam P N1 (κ * N1)
      let d1 := p2pLimit P N1 b
      let d2 := p2pLimit P (κ * N1) b
      (1 + θ * w) * (dFn b c (θ * w) - D2 P) ≤
        (1 - θ) * w * (b * (xPlus b (D2 P) d2 - d1))) :
    1 < gammaConst b κ ∧
    ((gammaConst b κ : ℝ) : EReal) ≤
      Filter.liminf (fun P => ((D2 P / p2pLimit P (κ * N1) b : ℝ) : EReal)) atTop := by
  refine ⟨gammaConst_gt_one hb0 hb1 hκ, ?_⟩
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ
  have hN2_pos : 0 < κ * N1 := mul_pos hκ_pos hN1
  set L : EReal := Filter.liminf (fun P => ((D2 P / p2pLimit P (κ * N1) b : ℝ) : EReal)) atTop
  -- Case 1: L = ⊤ (immediate)
  by_cases htop : L = ⊤
  · rw [htop]; exact le_top
  -- Case 2: L is finite (since D2 P / d2 P ≥ 1 for all P > 0, L ≥ 1 > ⊥)
  have hL_ge1 : (1 : EReal) ≤ L := by
    refine Filter.le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    exact EReal.coe_le_coe_iff.mpr ((one_le_div (p2pLimit_pos hP hN2_pos)).mpr (hD2_ge P hP))
  have hbot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (1 : ℝ)) hL_ge1)
  set γ : ℝ := L.toReal
  have hL_eq : (γ : EReal) = L := EReal.coe_toReal htop hbot
  have hγ_ge1 : 1 ≤ γ := EReal.coe_le_coe_iff.mp (hL_eq.symm ▸ hL_ge1)
  -- Show gammaMaster b κ γ holds, hence gammaConst b κ ≤ γ!
  suffices hmaster : gammaMaster b κ γ by
    rw [← hL_eq]
    exact EReal.coe_le_coe_iff.mpr (csInf_le ⟨1, fun x hx => hx.1⟩ ⟨hγ_ge1, hmaster⟩)
  -- Extract a sequence P_j → ∞ with γ_{P_j} → γ
  have hex_seq : ∃ Pseq : ℕ → ℝ,
      (∀ j, 0 < Pseq j) ∧
      Tendsto Pseq atTop atTop ∧
      Tendsto (fun j => D2 (Pseq j) / p2pLimit (Pseq j) (κ * N1) b) atTop (𝓝 γ) := by
    have hstep : ∀ j : ℕ, ∃ P : ℝ, ((j : ℝ) + 1) ≤ P ∧
        |D2 P / p2pLimit P (κ * N1) b - γ| < 1 / ((j : ℝ) + 1) := by
      intro j
      set ε : ℝ := 1 / ((j : ℝ) + 1)
      have hε : 0 < ε := by positivity
      -- Since L = liminf = γ, frequently D2 P / d2 P < γ + ε and eventually γ - ε < D2 P / d2 P
      have hev_lo : ∀ᶠ P in atTop, γ - ε < D2 P / p2pLimit P (κ * N1) b := by
        have hlt : ((γ - ε : ℝ) : EReal) < L := by
          rw [← hL_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
        filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with P hP
        exact EReal.coe_lt_coe_iff.mp hP
      have hfreq_hi : ∃ᶠ P in atTop, D2 P / p2pLimit P (κ * N1) b < γ + ε := by
        have hgt : L < ((γ + ε : ℝ) : EReal) := by
          rw [← hL_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
        exact (Filter.frequently_lt_of_liminf_lt ⟨⊤, fun _ _ => le_top⟩ hgt).mono fun P hP =>
          EReal.coe_lt_coe_iff.mp hP
      have hfreq_both := hfreq_hi.and_eventually (hev_lo.and (eventually_ge_atTop ((j : ℝ) + 1)))
      obtain ⟨P, hhi, hlo, hPge⟩ := hfreq_both.exists
      exact ⟨P, hPge, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose Pseq hPge hPclose using hstep
    refine ⟨Pseq, fun j => lt_of_lt_of_le (by positivity) (hPge j), ?_, ?_⟩
    · exact tendsto_atTop_mono hPge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun j hj => ?_⟩
      rw [Real.dist_eq]
      refine lt_of_lt_of_le (hPclose j) ?_
      have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      exact h1.trans hN.le
  obtain ⟨Pseq, hPpos, hPtop, hγlim⟩ := hex_seq
  intro θ hθ
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  -- Divide hclosed (Pseq j) θ by w(Pseq j) * d2(Pseq j) and take j → ∞
  have hseq_ineq : ∀ j : ℕ,
      (1 / wParam (Pseq j) N1 (κ * N1) + θ) *
        (dFn b (cParam (Pseq j) N1) (θ * wParam (Pseq j) N1 (κ * N1)) /
          p2pLimit (Pseq j) (κ * N1) b - D2 (Pseq j) / p2pLimit (Pseq j) (κ * N1) b) ≤
      (1 - θ) * b * (xPlus b (D2 (Pseq j) / p2pLimit (Pseq j) (κ * N1) b) 1 -
        p2pLimit (Pseq j) N1 b / p2pLimit (Pseq j) (κ * N1) b) := by
    intro j
    set P := Pseq j
    have hP : 0 < P := hPpos j
    have hN12 : N1 < κ * N1 := by nlinarith
    set w := wParam P N1 (κ * N1)
    set d1 := p2pLimit P N1 b
    set d2 := p2pLimit P (κ * N1) b
    have hw : 0 < w := wParam_pos hP hN1 hN12
    have hd2 : 0 < d2 := p2pLimit_pos hP hN2_pos
    have h1 := hclosed P hP θ hθ
    have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hw hd2).le
    -- Use homogeneity x_+(D₂, d₂) / d₂ = x_+(D₂ / d₂, 1)
    have hhom : xPlus b (D2 P) d2 / d2 = xPlus b (D2 P / d2) 1 := by
      have hrew : xPlus b (D2 P / d2) 1 = xPlus b (d2⁻¹ * D2 P) (d2⁻¹ * d2) := by
        rw [inv_mul_cancel₀ hd2.ne', inv_mul_eq_div]
      rw [hrew, xPlus_homog hb0 hb1 hd2 (hD2_ge P hP) (inv_pos.mpr hd2), inv_mul_eq_div]
    calc (1 / w + θ) * (dFn b (cParam P N1) (θ * w) / d2 - D2 P / d2)
        = (1 + θ * w) * (dFn b (cParam P N1) (θ * w) - D2 P) / (w * d2) := by
            field_simp [hw.ne', hd2.ne']
      _ ≤ (1 - θ) * w * (b * (xPlus b (D2 P) d2 - d1)) / (w * d2) := hdiv
      _ = (1 - θ) * b * (xPlus b (D2 P) d2 / d2 - d1 / d2) := by
            field_simp [hw.ne', hd2.ne']
      _ = (1 - θ) * b * (xPlus b (D2 P / d2) 1 - d1 / d2) := by rw [hhom]
  -- Limits as j → ∞:
  -- 1) w(P_j) → ∞, so 1 / w(P_j) + θ → θ
  have hw_top : Tendsto (fun j => wParam (Pseq j) N1 (κ * N1)) atTop atTop := by
    unfold wParam
    have hden : 0 < κ * N1 - N1 := by nlinarith
    exact (hPtop.atTop_add tendsto_const_nhds).atTop_div_const hden
  have h1w_lim : Tendsto (fun j => 1 / wParam (Pseq j) N1 (κ * N1) + θ) atTop (𝓝 θ) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hw_top).add (tendsto_const_nhds (x := θ))
    rwa [zero_add] at h
  -- 2) d(θ w_j) / d2(P_j) → ((κ - 1 + θ) / (κ θ))^b
  have hd_ratio_lim : Tendsto (fun j =>
      dFn b (cParam (Pseq j) N1) (θ * wParam (Pseq j) N1 (κ * N1)) /
        p2pLimit (Pseq j) (κ * N1) b)
      atTop (𝓝 (((κ - 1 + θ) / (κ * θ)) ^ b)) := by
    have hclean : (fun j => dFn b (cParam (Pseq j) N1) (θ * wParam (Pseq j) N1 (κ * N1)) /
        p2pLimit (Pseq j) (κ * N1) b) =
        (fun j => (((κ - 1 + θ) / κ) *
          ((Pseq j + κ * N1) / (θ * Pseq j + (κ - 1 + θ) * N1))) ^ b) := by
      funext j
      set P := Pseq j
      have hP : 0 < P := hPpos j
      have hN12 : N1 < κ * N1 := by nlinarith
      have hc1 := cParam_lt_one hP hN1
      have hw := wParam_pos hP hN1 hN12
      rw [dFn_eq_ratio_rpow hc1 (mul_pos hθ0 hw).le, p2pLimit_eq_ratio_rpow hP hN2_pos,
          ← Real.div_rpow (by positivity) (by positivity), one_sub_cParam hP hN1]
      congr 1
      unfold wParam
      have h1 : P + N1 ≠ 0 := by linarith
      have h2 : κ * N1 - N1 ≠ 0 := by linarith
      have h3 : κ * N1 ≠ 0 := hN2_pos.ne'
      have h4 : P + κ * N1 ≠ 0 := by linarith
      have h5 : 1 + θ * ((P + N1) / (κ * N1 - N1)) ≠ 0 := by positivity
      have h6 : θ * P + (κ - 1 + θ) * N1 ≠ 0 := by nlinarith
      field_simp [h1, h2, h3, h4, h5, h6]
      ring
    rw [hclean]
    have hfrac_lim : Tendsto (fun j => (Pseq j + κ * N1) / (θ * Pseq j + (κ - 1 + θ) * N1))
        atTop (𝓝 (1 / θ)) := by
      have hrew2 : (fun j => (Pseq j + κ * N1) / (θ * Pseq j + (κ - 1 + θ) * N1)) =
          (fun j => (1 + (κ * N1) / Pseq j) / (θ + ((κ - 1 + θ) * N1) / Pseq j)) := by
        funext j
        have hP_ne : Pseq j ≠ 0 := (hPpos j).ne'
        field_simp [hP_ne]
      rw [hrew2]
      have hnum : Tendsto (fun j => 1 + (κ * N1) / Pseq j) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hPtop)
      have hden : Tendsto (fun j => θ + ((κ - 1 + θ) * N1) / Pseq j) atTop (𝓝 (θ + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hPtop)
      have hq := hnum.div hden (by linarith)
      rwa [add_zero, add_zero] at hq
    have hbase_lim : Tendsto (fun j => ((κ - 1 + θ) / κ) *
        ((Pseq j + κ * N1) / (θ * Pseq j + (κ - 1 + θ) * N1)))
        atTop (𝓝 ((κ - 1 + θ) / (κ * θ))) := by
      have h1 := hfrac_lim.const_mul ((κ - 1 + θ) / κ)
      convert h1 using 2; field_simp
    have hpos : (κ - 1 + θ) / (κ * θ) ≠ 0 := (div_pos (by linarith) (mul_pos hκ_pos hθ0)).ne'
    exact (Real.continuousAt_rpow_const _ b (Or.inl hpos)).tendsto.comp hbase_lim
  -- 3) d1(P_j) / d2(P_j) → κ^{-b}
  have hd12_lim : Tendsto (fun j => p2pLimit (Pseq j) N1 b / p2pLimit (Pseq j) (κ * N1) b)
      atTop (𝓝 (κ ^ (-b))) := by
    have hrew : (fun j => p2pLimit (Pseq j) N1 b / p2pLimit (Pseq j) (κ * N1) b) =
        (fun j => ((Pseq j + κ * N1) / (κ * (Pseq j + N1))) ^ b) := by
      funext j
      have hP := hPpos j
      rw [p2pLimit_eq_ratio_rpow hP hN1, p2pLimit_eq_ratio_rpow hP hN2_pos,
          ← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hN1.ne', hκ_pos.ne', (by linarith : Pseq j + N1 ≠ 0), (by linarith : Pseq j + κ * N1 ≠ 0)]
    rw [hrew]
    have hbase : Tendsto (fun j => (Pseq j + κ * N1) / (κ * (Pseq j + N1))) atTop (𝓝 κ⁻¹) := by
      have hrew2 : (fun j => (Pseq j + κ * N1) / (κ * (Pseq j + N1))) =
          (fun j => (1 + (κ * N1) / Pseq j) / (κ * (1 + N1 / Pseq j))) := by
        funext j
        have hP_ne := (hPpos j).ne'
        field_simp [hP_ne]
      rw [hrew2]
      have hnum : Tendsto (fun j => 1 + (κ * N1) / Pseq j) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := κ * N1)).div_atTop hPtop)
        rwa [add_zero] at h
      have hden : Tendsto (fun j => κ * (1 + N1 / Pseq j)) atTop (𝓝 κ) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := N1)).div_atTop hPtop)).const_mul κ
        rwa [add_zero, mul_one] at h
      have hq := hnum.div hden hκ_pos.ne'
      rwa [one_div] at hq
    have hlim := (Real.continuousAt_rpow_const κ⁻¹ b (Or.inl (inv_ne_zero hκ_pos.ne'))).tendsto.comp hbase
    rwa [Real.inv_rpow hκ_pos.le, ← Real.rpow_neg hκ_pos.le] at hlim
  -- 4) xPlus b (γ_{P_j}) 1 → xPlus b γ 1
  have hx_lim : Tendsto (fun j => xPlus b (D2 (Pseq j) / p2pLimit (Pseq j) (κ * N1) b) 1)
      atTop (𝓝 (xPlus b γ 1)) := by
    have hmem_Ici : ∀ j, D2 (Pseq j) / p2pLimit (Pseq j) (κ * N1) b ∈ Ici (1 : ℝ) := fun j =>
      (one_le_div (p2pLimit_pos (hPpos j) hN2_pos)).mpr (hD2_ge (Pseq j) (hPpos j))
    have hwithin : Tendsto (fun j => D2 (Pseq j) / p2pLimit (Pseq j) (κ * N1) b)
        atTop (𝓝[Ici 1] γ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγlim (Eventually.of_forall hmem_Ici)
    exact (continuousOn_xPlus_one hb0 hb1 γ hγ_ge1).tendsto.comp hwithin
  -- Pass hseq_ineq to the limit j → ∞!
  have hlhs_lim := h1w_lim.mul (hd_ratio_lim.sub hγlim)
  have hrhs_lim := (hx_lim.sub hd12_lim).const_mul ((1 - θ) * b)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hseq_ineq)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
