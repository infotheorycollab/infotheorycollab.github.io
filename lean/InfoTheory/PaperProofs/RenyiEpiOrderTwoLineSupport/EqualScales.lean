import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.SpectralAndQuad
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 12 and Proposition 2: Dilation Test and Equality of Scales

Formalizes Section VI of the paper:
- **Lemma 12 (`lem:dilation`)**: For `s ∈ [0.975, 1.025]`:
  (a) `m_u'(s) ≥ 0.588 + 0.3(1/s - 1)`;
  (b) `‖D_s * u - λ_s u - μ_s‖_{L²(I)} ≤ 0.027`;
  (c) for any even density `q` supported in `I` with `‖q‖ = 1` and `a = ‖q - u‖ ≤ 0.095`,
      `|m_q(s) - m_u(s)| ≤ 0.054 a + 1.6 a²`.
- **Proposition 2 (`prop:scales`)**: Every symmetric decreasing minimizing pair normalized
  as `U = 1 + e, V = 1 - e` (`0 ≤ e < 1/40`) with localized profiles satisfies `e = 0` and
  `‖F - u‖ = ‖G - u‖ = 0`, hence `c* = 1 / (2 j²)`.
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

noncomputable section

/-! ### Helper properties of `D_poly` and `D_s` -/

lemma D_poly_even : IsEvenFn D_poly := by
  intro x
  unfold D_poly D_poly_raw
  rw [abs_neg]
  by_cases hx : |x| ≤ 155 / 100
  · simp only [hx, ↓reduceIte]; ring
  · simp [hx]

lemma D_s_even (s : ℝ) : IsEvenFn (D_s s) := fun x => by
  unfold D_s; rw [neg_div]; exact D_poly_even (x / s)

lemma D_poly_l2 : HasFiniteL2 D_poly := by
  have hcont : Continuous D_poly_raw := by unfold D_poly_raw; fun_prop
  have hmeas_set : MeasurableSet (Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ)) := measurableSet_Icc
  have heq : D_poly = (Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ)).indicator D_poly_raw := by
    ext x; unfold D_poly
    by_cases hx : |x| ≤ 155 / 100
    · simp [hx, abs_le.mp hx]
    · simp [hx, show ¬(-(155 / 100 : ℝ) ≤ x ∧ x ≤ 155 / 100) from fun h => hx (abs_le.mpr h)]
  rw [heq, HasFiniteL2, memLp_two_iff_integrable_sq (hcont.aestronglyMeasurable.indicator hmeas_set)]
  have hsq : (fun x => (Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ)).indicator D_poly_raw x ^ 2) =
      (Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ)).indicator (fun x => D_poly_raw x ^ 2) := by
    ext x; by_cases hx : x ∈ Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ) <;> simp [hx]
  rw [hsq]
  exact ((hcont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator hmeas_set

lemma D_poly_integrable : Integrable D_poly volume := by
  have hcont : Continuous D_poly_raw := by unfold D_poly_raw; fun_prop
  have hmeas_set : MeasurableSet (Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ)) := measurableSet_Icc
  have heq : D_poly = (Icc (-(155 / 100 : ℝ)) (155 / 100 : ℝ)).indicator D_poly_raw := by
    ext x; unfold D_poly
    by_cases hx : |x| ≤ 155 / 100
    · simp [hx, abs_le.mp hx]
    · simp [hx, show ¬(-(155 / 100 : ℝ) ≤ x ∧ x ≤ 155 / 100) from fun h => hx (abs_le.mpr h)]
  rw [heq]
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator hmeas_set

lemma D_s_l2 {s : ℝ} (hs : 0 < s) : HasFiniteL2 (D_s s) := by
  have hqmp : QuasiMeasurePreserving (fun x : ℝ => s⁻¹ * x) volume volume :=
    Measure.quasiMeasurePreserving_smul (μ := volume) (inv_ne_zero hs.ne')
  have hmeas : AEStronglyMeasurable (D_s s) volume := by
    have h := D_poly_l2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_def, D_s, div_eq_inv_mul]
  rw [HasFiniteL2, memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun x => D_s s x ^ 2) = fun x => D_poly (s⁻¹ * x) ^ 2 := by
    ext x; simp only [D_s, div_eq_inv_mul]
  rw [hsq]
  exact D_poly_l2.integrable_sq.comp_mul_left' (inv_ne_zero hs.ne')

lemma D_s_integrable {s : ℝ} (hs : 0 < s) : Integrable (D_s s) volume := by
  have h : D_s s = fun x => D_poly (s⁻¹ * x) := by ext x; simp only [D_s, div_eq_inv_mul]
  rw [h]
  exact D_poly_integrable.comp_mul_left' (inv_ne_zero hs.ne')

lemma l2Sq_D_s {s : ℝ} (hs : 0 < s) : l2Sq (D_s s) = s * l2Sq D_poly := by
  unfold l2Sq
  have h : (fun x => D_s s x ^ 2) = fun x => D_poly (s⁻¹ * x) ^ 2 := by
    ext x; simp only [D_s, div_eq_inv_mul]
  rw [h, Measure.integral_comp_mul_left (fun x => D_poly x ^ 2) s⁻¹, inv_inv, abs_of_pos hs, smul_eq_mul]

/-- Scaling identity: `⟨D, S_s (q * q)⟩ = m_q(s)` for `s > 0`. -/
lemma l2Inner_D_dilate {s : ℝ} (hs : 0 < s) (q : ℝ → ℝ) :
    l2Inner D_poly (dilate s (conv q q)) = m_q q s := by
  unfold l2Inner m_q dilate D_s
  have h1 : (fun x => D_poly x * (s * conv q q (s * x))) =
      fun x => s * (D_poly (s⁻¹ * (s * x)) * conv q q (s * x)) := by
    ext x; rw [inv_mul_cancel_left₀ hs.ne']; ring
  rw [h1, integral_const_mul,
      Measure.integral_comp_mul_left (fun u => D_poly (s⁻¹ * u) * conv q q u) s,
      abs_of_pos (inv_pos.mpr hs), smul_eq_mul]
  have hcancel : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  rw [← mul_assoc, hcancel, one_mul]
  congr 1; ext u; simp only [div_eq_inv_mul]

/-- If `q` is supported in `I = [-3/4, 3/4]`, then `q * q` is supported in `[-3/2, 3/2]`. -/
lemma conv_self_supp_32 {q : ℝ → ℝ} (hq_supp : ∀ x, x ∉ I → q x = 0) :
    ∀ y, 3 / 2 < |y| → conv q q y = 0 := by
  intro y hy
  unfold conv
  apply integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.zero_apply]
  by_cases hz : z ∈ I
  · have hzy : y - z ∉ I := by
      intro hmem
      have h1 : |z| ≤ 3 / 4 := abs_le.mpr hz
      have h2 : |y - z| ≤ 3 / 4 := abs_le.mpr hmem
      have h3 : |y| ≤ |y - z| + |z| := by
        have := abs_add_le (y - z) z
        simpa using this
      linarith
    rw [hq_supp (y - z) hzy, mul_zero]
  · rw [hq_supp z hz, zero_mul]

/-- Helper: `hasDerivAt` of `s ↦ D_s s y` for `|y| ≤ 3/2` and `s ∈ [0.975, 1.025]`. -/
lemma hasDerivAt_D_s {s y : ℝ} (hs : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ)) (hy : |y| ≤ 3 / 2) :
    HasDerivAt (fun t => D_s t y) (-(y * D_poly_deriv (y / s) / s ^ 2)) s := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hstrict : |y / s| < 155 / 100 := by
    rw [abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
    nlinarith [hs.1]
  have hev : (fun t => D_s t y) =ᶠ[nhds s] (fun t => D_poly_raw (y / t)) := by
    have hcont : ContinuousAt (fun t => |y / t|) s :=
      (continuousAt_const.div continuousAt_id hs_pos.ne').abs
    have hopen : ∀ᶠ t in nhds s, |y / t| < 155 / 100 :=
      hcont.eventually (gt_mem_nhds hstrict)
    filter_upwards [hopen] with t ht
    unfold D_s D_poly
    rw [if_pos ht.le]
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  have hraw : HasDerivAt D_poly_raw (D_poly_deriv (y / s)) (y / s) := by
    unfold D_poly_raw D_poly_deriv
    have h1 := (((((((hasDerivAt_const (y / s) (975883 : ℝ)).sub
      ((hasDerivAt_pow 2 (y / s)).const_mul 7732474)).add
      ((hasDerivAt_pow 4 (y / s)).const_mul 13615983)).sub
      ((hasDerivAt_pow 6 (y / s)).const_mul 10062217)).add
      ((hasDerivAt_pow 8 (y / s)).const_mul 3407775)).sub
      ((hasDerivAt_pow 10 (y / s)).const_mul 437435)).const_mul (1 / (10 : ℝ) ^ 6))
    convert h1 using 1; ring
  have hdiv : HasDerivAt (fun t => y / t) (-y / s ^ 2) s := by
    have h1 : HasDerivAt (fun t => y * t⁻¹) (y * -(s ^ 2)⁻¹) s :=
      (hasDerivAt_inv hs_pos.ne').const_mul y
    have h2 : (fun t => y / t) = fun t => y * t⁻¹ := by ext t; exact div_eq_mul_inv y t
    rw [h2]
    convert h1 using 1; ring
  have hcomp : HasDerivAt (fun t => D_poly_raw (y / t)) (D_poly_deriv (y / s) * (-y / s ^ 2)) s :=
    hraw.comp s hdiv
  convert hcomp using 1
  ring

/-- Polynomial differentiation of `m_q q` on `[0.975, 1.025]`: since `q * q` is supported in
`[-3/2, 3/2]` and `|y / t| < 1.55` for `|y| ≤ 3/2` and `t ∈ (0.97, 1.03)`, `m_q q t` is a
6-term polynomial in `t⁻¹`, so its derivative equals `-∫ (y D'(y/s) / s²) (q * q)(y) dy`. -/
lemma hasDerivAt_m_q {q : ℝ → ℝ} (hq : IsDensity q) (hq_supp : ∀ x, x ∉ I → q x = 0)
    {s : ℝ} (hs : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ)) :
    HasDerivAt (m_q q) (-∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv q q y) s := by
  have hqq_int : Integrable (conv q q) volume :=
    integrable_conv_of_integrable hq.2.2.1 hq.2.2.1
  have hint_pow : ∀ k : ℕ, Integrable (fun y => y ^ k * conv q q y) volume := fun k => by
    have hmeas : AEStronglyMeasurable (fun y => y ^ k * conv q q y) volume :=
      (continuous_pow k).aestronglyMeasurable.mul hqq_int.aestronglyMeasurable
    refine (hqq_int.norm.const_mul ((3 / 2 : ℝ) ^ k)).mono' hmeas (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_pow]
    by_cases hy : |y| ≤ 3 / 2
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy k) (abs_nonneg _)
    · push Not at hy
      rw [conv_self_supp_32 hq_supp y hy, abs_zero, mul_zero, mul_zero]
  set M : ℕ → ℝ := fun k => ∫ y, y ^ k * conv q q y
  let P : ℝ → ℝ := fun t =>
    (1 / (10 : ℝ) ^ 6) *
      (975883 * M 0 - 7732474 * M 2 * t⁻¹ ^ 2 + 13615983 * M 4 * t⁻¹ ^ 4 -
        10062217 * M 6 * t⁻¹ ^ 6 + 3407775 * M 8 * t⁻¹ ^ 8 - 437435 * M 10 * t⁻¹ ^ 10)
  have hm_eq_P : ∀ t ∈ Ioo (97 / 100 : ℝ) (103 / 100 : ℝ), m_q q t = P t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    unfold m_q l2Inner
    have hfun : (fun y => D_s t y * conv q q y) =
        fun y => (1 / (10 : ℝ) ^ 6) *
          ((975883 * (y ^ 0 * conv q q y) - (7732474 * t⁻¹ ^ 2) * (y ^ 2 * conv q q y)) +
           ((13615983 * t⁻¹ ^ 4) * (y ^ 4 * conv q q y) - (10062217 * t⁻¹ ^ 6) * (y ^ 6 * conv q q y)) +
           ((3407775 * t⁻¹ ^ 8) * (y ^ 8 * conv q q y) - (437435 * t⁻¹ ^ 10) * (y ^ 10 * conv q q y))) := by
      ext y
      by_cases hy : |y| ≤ 3 / 2
      · have hyt : |y / t| ≤ 155 / 100 := by
          rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
          nlinarith [ht.1]
        unfold D_s D_poly D_poly_raw
        rw [if_pos hyt, div_eq_mul_inv]
        ring
      · push Not at hy
        rw [conv_self_supp_32 hq_supp y hy]
        ring
    rw [hfun, integral_const_mul]
    have h0 := (hint_pow 0).const_mul (975883 : ℝ)
    have h2 := (hint_pow 2).const_mul (7732474 * t⁻¹ ^ 2)
    have h4 := (hint_pow 4).const_mul (13615983 * t⁻¹ ^ 4)
    have h6 := (hint_pow 6).const_mul (10062217 * t⁻¹ ^ 6)
    have h8 := (hint_pow 8).const_mul (3407775 * t⁻¹ ^ 8)
    have h10 := (hint_pow 10).const_mul (437435 * t⁻¹ ^ 10)
    rw [integral_add (integrable_fun_add (integrable_fun_sub h0 h2) (integrable_fun_sub h4 h6))
          (integrable_fun_sub h8 h10),
        integral_add (integrable_fun_sub h0 h2) (integrable_fun_sub h4 h6),
        integral_sub h0 h2, integral_sub h4 h6, integral_sub h8 h10,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [P, M]; ring
  have hev : m_q q =ᶠ[nhds s] P := by
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (97 / 100 : ℝ) (103 / 100 : ℝ) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)] with t ht
    exact hm_eq_P t ht
  have hs_pos : 0 < s := by linarith [hs.1]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hd_inv_pow : ∀ n : ℕ, HasDerivAt (fun t : ℝ => t⁻¹ ^ n) (-(n : ℝ) * s⁻¹ ^ (n + 1)) s := by
    intro n
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹ ^ n) ((n : ℝ) * s⁻¹ ^ (n - 1) * -(s ^ 2)⁻¹) s :=
      (hasDerivAt_pow n s⁻¹).comp s (hasDerivAt_inv hs_ne)
    convert h1 using 1
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [pow_add, pow_two, mul_inv, mul_neg]
      ring
  have hdP : HasDerivAt P
      ((1 / (10 : ℝ) ^ 6) *
        (0 - 7732474 * M 2 * (-(2 : ℝ) * s⁻¹ ^ 3) + 13615983 * M 4 * (-(4 : ℝ) * s⁻¹ ^ 5) -
          10062217 * M 6 * (-(6 : ℝ) * s⁻¹ ^ 7) + 3407775 * M 8 * (-(8 : ℝ) * s⁻¹ ^ 9) -
          437435 * M 10 * (-(10 : ℝ) * s⁻¹ ^ 11))) s := by
    unfold P
    exact ((((((hasDerivAt_const s (975883 * M 0)).sub
      ((hd_inv_pow 2).const_mul (7732474 * M 2))).add
      ((hd_inv_pow 4).const_mul (13615983 * M 4))).sub
      ((hd_inv_pow 6).const_mul (10062217 * M 6))).add
      ((hd_inv_pow 8).const_mul (3407775 * M 8))).sub
      ((hd_inv_pow 10).const_mul (437435 * M 10))).const_mul (1 / (10 : ℝ) ^ 6)
  have hval : (1 / (10 : ℝ) ^ 6) *
      (0 - 7732474 * M 2 * (-(2 : ℝ) * s⁻¹ ^ 3) + 13615983 * M 4 * (-(4 : ℝ) * s⁻¹ ^ 5) -
        10062217 * M 6 * (-(6 : ℝ) * s⁻¹ ^ 7) + 3407775 * M 8 * (-(8 : ℝ) * s⁻¹ ^ 9) -
        437435 * M 10 * (-(10 : ℝ) * s⁻¹ ^ 11)) =
      -∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv q q y := by
    have hfun : (fun y => (y * D_poly_deriv (y / s) / s ^ 2) * conv q q y) =
        fun y => (1 / (10 : ℝ) ^ 6) *
          (((-2 * 7732474 * s⁻¹ ^ 3) * (y ^ 2 * conv q q y) +
            (4 * 13615983 * s⁻¹ ^ 5) * (y ^ 4 * conv q q y)) +
           ((-6 * 10062217 * s⁻¹ ^ 7) * (y ^ 6 * conv q q y) +
            (8 * 3407775 * s⁻¹ ^ 9) * (y ^ 8 * conv q q y)) +
           (-10 * 437435 * s⁻¹ ^ 11) * (y ^ 10 * conv q q y)) := by
      ext y; unfold D_poly_deriv; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [hfun, integral_const_mul]
    have h2 := (hint_pow 2).const_mul (-2 * 7732474 * s⁻¹ ^ 3)
    have h4 := (hint_pow 4).const_mul (4 * 13615983 * s⁻¹ ^ 5)
    have h6 := (hint_pow 6).const_mul (-6 * 10062217 * s⁻¹ ^ 7)
    have h8 := (hint_pow 8).const_mul (8 * 3407775 * s⁻¹ ^ 9)
    have h10 := (hint_pow 10).const_mul (-10 * 437435 * s⁻¹ ^ 11)
    rw [integral_add (integrable_fun_add (integrable_fun_add h2 h4) (integrable_fun_add h6 h8)) h10,
        integral_add (integrable_fun_add h2 h4) (integrable_fun_add h6 h8),
        integral_add h2 h4, integral_add h6 h8,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
    dsimp only [M]; ring
  rw [← hval]
  exact hdP.congr_of_eventuallyEq hev

/-! ### Lemma 12: Dilation test -/

/-- **Lemma 12(a) (`lem:dilation`)**:
For any density `u` supported in `I` with `‖u - v‖ < 1.4 × 10⁻⁴⁶` and any `s ∈ [0.975, 1.025]`,
we have `m_u'(s) ≥ 0.588 + 0.3 (1/s - 1)`. -/
theorem lemma12_a (cert : TrialCertificate) {u : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    {s : ℝ} (hs : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ)) :
    (588 / 1000 : ℝ) + (3 / 10) * (1 / s - 1) ≤ deriv (m_q u) s := by
  have hv_supp : ∀ x, x ∉ I → cert.v x = 0 := by
    intro x hx; apply cert.v_supp x
    have h34 : (3 / 4 : ℝ) < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
    linarith [cert.r_lt]
  have hdu : deriv (m_q u) s = -∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv u u y :=
    (hasDerivAt_m_q hu_dens hu_supp hs).deriv
  have hdv : deriv (m_q cert.v) s = -∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv cert.v cert.v y :=
    (hasDerivAt_m_q cert.v_density hv_supp hs).deriv
  have huu_int := integrable_conv_of_integrable hu_dens.2.2.1 hu_dens.2.2.1
  have hvv_int := integrable_conv_of_integrable cert.v_density.2.2.1 cert.v_density.2.2.1
  have hdiff_l1 : ∫ y, |conv u u y - conv cert.v cert.v y| ≤ 2 * Real.sqrt L * l2Norm (fun x => u x - cert.v x) := by
    -- `u*u - v*v = (u - v) * (u + v)`
    have huv_l2 : HasFiniteL2 (fun x => u x - cert.v x) := hasFiniteL2_fun_sub hu_l2 cert.v_l2
    have huv_supp : ∀ x, x ∉ I → u x - cert.v x = 0 := fun x hx => by simp [hu_supp x hx, hv_supp x hx]
    have ⟨huv_l1, huv_l1_bd⟩ := l1_le_sqrt_L_mul_l2Norm huv_l2 huv_supp
    have hfact : ∀ y, conv u u y - conv cert.v cert.v y = conv (fun x => u x - cert.v x) (fun x => u x + cert.v x) y := by
      intro y; unfold conv
      have h1 := integrable_fun_mul hu_l2 (hasFiniteL2_comp_sub_left hu_l2 y)
      have h2 := integrable_fun_mul cert.v_l2 (hasFiniteL2_comp_sub_left cert.v_l2 y)
      have hcomm : ∫ z, u z * cert.v (y - z) = ∫ z, cert.v z * u (y - z) := congrFun (conv_comm u cert.v) y
      have h3 := integrable_fun_mul hu_l2 (hasFiniteL2_comp_sub_left cert.v_l2 y)
      have h4 := integrable_fun_mul cert.v_l2 (hasFiniteL2_comp_sub_left hu_l2 y)
      rw [← integral_sub h1 h2]
      have heq : (fun z => (u z - cert.v z) * (u (y - z) + cert.v (y - z))) =
          fun z => (u z * u (y - z) - cert.v z * cert.v (y - z)) + (u z * cert.v (y - z) - cert.v z * u (y - z)) := by
        ext z; ring
      rw [heq, integral_add (integrable_fun_sub h1 h2) (integrable_fun_sub h3 h4),
          integral_sub h3 h4, hcomm, sub_self, add_zero]
    simp_rw [hfact]
    have hsum_int : Integrable (fun x => u x + cert.v x) volume :=
      integrable_fun_add hu_dens.2.2.1 cert.v_density.2.2.1
    have hsum_l1 : ∫ x, |u x + cert.v x| = 2 := by
      have hnn : (fun x => |u x + cert.v x|) = fun x => u x + cert.v x := by
        ext x; exact abs_of_nonneg (add_nonneg (hu_dens.2.1 x) (cert.v_density.2.1 x))
      rw [hnn, integral_add hu_dens.2.2.1 cert.v_density.2.2.1, hu_dens.2.2.2, cert.v_density.2.2.2]; norm_num
    -- `∫ |f * g| ≤ (∫ |f|) * (∫ |g|)`
    have hp : Integrable (fun p : ℝ × ℝ => |u p.2 - cert.v p.2| * |u p.1 + cert.v p.1|) (volume.prod volume) := by
      simpa only [mul_comm, Real.norm_eq_abs] using hsum_int.norm.mul_prod huv_l1.norm
    have hprod : Integrable (fun p : ℝ × ℝ => |u p.2 - cert.v p.2| * |u (p.1 - p.2) + cert.v (p.1 - p.2)|)
        (volume.prod volume) :=
      (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hp
    have hle : ∫ y, |conv (fun x => u x - cert.v x) (fun x => u x + cert.v x) y| ≤
        ∫ y, ∫ z, |u z - cert.v z| * |u (y - z) + cert.v (y - z)| := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using (integrable_conv_of_integrable huv_l1 hsum_int).norm)
        hprod.integral_prod_left
      intro y
      calc |conv (fun x => u x - cert.v x) (fun x => u x + cert.v x) y|
          ≤ ∫ z, |(u z - cert.v z) * (u (y - z) + cert.v (y - z))| := abs_integral_le_integral_abs
        _ = ∫ z, |u z - cert.v z| * |u (y - z) + cert.v (y - z)| := by congr 1; ext z; exact abs_mul _ _
    have hfub : ∫ y, ∫ z, |u z - cert.v z| * |u (y - z) + cert.v (y - z)| =
        (∫ z, |u z - cert.v z|) * (∫ x, |u x + cert.v x|) := by
      rw [integral_integral_swap hprod]
      have hin : ∀ z, ∫ y, |u z - cert.v z| * |u (y - z) + cert.v (y - z)| =
          |u z - cert.v z| * ∫ x, |u x + cert.v x| := fun z => by
        rw [integral_const_mul]
        congr 1; exact integral_sub_right_eq_self (fun x => |u x + cert.v x|) z
      simp_rw [hin, integral_mul_const]
    rw [hfub, hsum_l1] at hle
    linarith
  have hdiff_deriv : |deriv (m_q u) s - deriv (m_q cert.v) s| ≤
      2400 * ∫ y, |conv u u y - conv cert.v cert.v y| := by
    rw [hdu, hdv]
    have hK_int_u : Integrable (fun y => (y * D_poly_deriv (y / s) / s ^ 2) * conv u u y) volume := by
      have hmeas : AEStronglyMeasurable (fun y => (y * D_poly_deriv (y / s) / s ^ 2) * conv u u y) volume := by
        have hc : Continuous (fun y => y * D_poly_deriv (y / s) / s ^ 2) := by unfold D_poly_deriv; fun_prop
        exact hc.aestronglyMeasurable.mul huu_int.aestronglyMeasurable
      refine (integrable_fun_const_mul 2400 huu_int.norm).mono' hmeas (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      by_cases hy : |y| ≤ 3 / 2
      · have hbd := (cert.D_deriv_bound s hs y hy).le
        have habs : |y * D_poly_deriv (y / s) / s ^ 2| = |y * D_poly_deriv (y / s)| / s ^ 2 := by
          rw [abs_div, abs_of_pos (by nlinarith [hs.1] : 0 < s ^ 2)]
        rw [habs]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      · push Not at hy
        rw [conv_self_supp_32 hu_supp y hy, abs_zero, mul_zero, mul_zero]
    have hK_int_v : Integrable (fun y => (y * D_poly_deriv (y / s) / s ^ 2) * conv cert.v cert.v y) volume := by
      have hmeas : AEStronglyMeasurable (fun y => (y * D_poly_deriv (y / s) / s ^ 2) * conv cert.v cert.v y) volume := by
        have hc : Continuous (fun y => y * D_poly_deriv (y / s) / s ^ 2) := by unfold D_poly_deriv; fun_prop
        exact hc.aestronglyMeasurable.mul hvv_int.aestronglyMeasurable
      refine (integrable_fun_const_mul 2400 hvv_int.norm).mono' hmeas (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      by_cases hy : |y| ≤ 3 / 2
      · have hbd := (cert.D_deriv_bound s hs y hy).le
        have habs : |y * D_poly_deriv (y / s) / s ^ 2| = |y * D_poly_deriv (y / s)| / s ^ 2 := by
          rw [abs_div, abs_of_pos (by nlinarith [hs.1] : 0 < s ^ 2)]
        rw [habs]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      · push Not at hy
        rw [conv_self_supp_32 hv_supp y hy, abs_zero, mul_zero, mul_zero]
    have hsub : (-∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv u u y) -
        (-∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv cert.v cert.v y) =
        -(∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * (conv u u y - conv cert.v cert.v y)) := by
      have hdiff : (∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv u u y) -
          (∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * conv cert.v cert.v y) =
          ∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * (conv u u y - conv cert.v cert.v y) := by
        rw [← integral_sub hK_int_u hK_int_v]
        congr 1; ext y; ring
      linarith
    rw [hsub, abs_neg]
    calc |∫ y, (y * D_poly_deriv (y / s) / s ^ 2) * (conv u u y - conv cert.v cert.v y)|
        ≤ ∫ y, |(y * D_poly_deriv (y / s) / s ^ 2) * (conv u u y - conv cert.v cert.v y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, 2400 * |conv u u y - conv cert.v cert.v y| := by
          apply integral_mono
          · have hsub_int := integrable_fun_sub hK_int_u hK_int_v
            have heq : (fun y => |(y * D_poly_deriv (y / s) / s ^ 2) * (conv u u y - conv cert.v cert.v y)|) =
                fun y => |(y * D_poly_deriv (y / s) / s ^ 2) * conv u u y -
                  (y * D_poly_deriv (y / s) / s ^ 2) * conv cert.v cert.v y| := by ext y; congr 1; ring
            rw [heq]; simpa only [Real.norm_eq_abs] using hsub_int.norm
          · exact integrable_fun_const_mul 2400 (by simpa only [Real.norm_eq_abs] using (integrable_fun_sub huu_int hvv_int).norm)
          · intro y; dsimp only; rw [abs_mul]
            by_cases hy : |y| ≤ 3 / 2
            · have hbd := (cert.D_deriv_bound s hs y hy).le
              have habs : |y * D_poly_deriv (y / s) / s ^ 2| = |y * D_poly_deriv (y / s)| / s ^ 2 := by
                rw [abs_div, abs_of_pos (by nlinarith [hs.1] : 0 < s ^ 2)]
              rw [habs]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
            · push Not at hy
              rw [conv_self_supp_32 hu_supp y hy, conv_self_supp_32 hv_supp y hy, sub_self, abs_zero, mul_zero, mul_zero]
      _ = 2400 * ∫ y, |conv u u y - conv cert.v cert.v y| := integral_const_mul _ _
  have hsmall : 2400 * (2 * Real.sqrt L * l2Norm (fun x => u x - cert.v x)) ≤ 1 / 1000 := by
    have hsqrtL : Real.sqrt L < 1225 / 1000 := by
      have hsq : Real.sqrt L ^ 2 < (1225 / 1000 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by unfold L; norm_num)]; unfold L; norm_num
      nlinarith [Real.sqrt_nonneg L]
    have hpow : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
    have h10 : (14 / 10 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) < 1 / 10000000 := by norm_num
    nlinarith [l2Norm_nonneg (fun x => u x - cert.v x)]
  have hmv := cert.mv_deriv_ge s hs
  have habs := abs_sub_le_iff.mp hdiff_deriv
  linarith [habs.2]

/-- **Lemma 12(b) (`lem:dilation`)**:
`‖D_s * u - λ_s u - μ_s‖_{L²(I)} ≤ 0.027` for all `s ∈ [0.975, 1.025]`. -/
theorem lemma12_b (cert : TrialCertificate) {u : ℝ → ℝ}
    (hu_l2 : HasFiniteL2 u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    {s : ℝ} (hs : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ)) :
    Real.sqrt (∫ x in I, (conv (D_s s) u x - lambda_s s * u x - mu_s s) ^ 2) ≤ 27 / 1000 := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hv_supp : ∀ x, x ∉ I → cert.v x = 0 := by
    intro x hx; apply cert.v_supp x
    have h34 : (3 / 4 : ℝ) < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
    linarith [cert.r_lt]
  set δ := fun x => u x - cert.v x
  have hδ_l2 : HasFiniteL2 δ := hasFiniteL2_fun_sub hu_l2 cert.v_l2
  have hδ_supp : ∀ x, x ∉ I → δ x = 0 := fun x hx => by simp [δ, hu_supp x hx, hv_supp x hx]
  have ⟨hδ_l1, hδ_l1_bd⟩ := l1_le_sqrt_L_mul_l2Norm hδ_l2 hδ_supp
  -- Write `I.indicator (D_s * u - λ_s u - μ_s) = I.indicator (D_s * v - λ_s v - μ_s) + I.indicator (D_s * δ - λ_s δ)`.
  set f1 : ℝ → ℝ := I.indicator (fun x => conv (D_s s) cert.v x - lambda_s s * cert.v x - mu_s s)
  set f2 : ℝ → ℝ := I.indicator (fun x => conv (D_s s) δ x - lambda_s s * δ x)
  have hf1_l2 : HasFiniteL2 f1 := by
    have h1 := hasFiniteL2_conv (D_s_integrable hs_pos) cert.v_l2
    have h2 := hasFiniteL2_fun_const_mul (lambda_s s) cert.v_l2
    have h3 := hasFiniteL2_fun_const_mul (mu_s s) hasFiniteL2_ind_I
    have heq : f1 = fun x => I.indicator (fun y => conv (D_s s) cert.v y - lambda_s s * cert.v y) x -
        mu_s s * I.indicator (fun _ => (1 : ℝ)) x := by
      ext x; by_cases hx : x ∈ I <;> simp [f1, hx]
    rw [heq]
    exact hasFiniteL2_fun_sub ((hasFiniteL2_fun_sub h1 h2).indicator measurableSet_I.nullMeasurableSet) h3
  have hf2_l2 : HasFiniteL2 f2 :=
    (hasFiniteL2_fun_sub (hasFiniteL2_conv (D_s_integrable hs_pos) hδ_l2)
      (hasFiniteL2_fun_const_mul (lambda_s s) hδ_l2)).indicator measurableSet_I.nullMeasurableSet
  have hconv_split : ∀ x, conv (D_s s) u x = conv (D_s s) cert.v x + conv (D_s s) δ x := by
    intro x; unfold conv
    have h1 := integrable_fun_mul (D_s_l2 hs_pos) (hasFiniteL2_comp_sub_left cert.v_l2 x)
    have h2 := integrable_fun_mul (D_s_l2 hs_pos) (hasFiniteL2_comp_sub_left hδ_l2 x)
    rw [← integral_add h1 h2]; congr 1; ext y; simp only [δ]; ring
  have hsum_eq : I.indicator (fun x => conv (D_s s) u x - lambda_s s * u x - mu_s s) =
      fun x => f1 x + f2 x := by
    ext x; by_cases hx : x ∈ I
    · simp only [indicator_of_mem hx, f1, f2, hconv_split x, δ]; ring
    · simp [hx, f1, f2]
  have hlhs_eq : Real.sqrt (∫ x in I, (conv (D_s s) u x - lambda_s s * u x - mu_s s) ^ 2) =
      l2Norm (I.indicator (fun x => conv (D_s s) u x - lambda_s s * u x - mu_s s)) := by
    unfold l2Norm l2Sq; congr 1
    rw [← integral_indicator measurableSet_I]
    congr 1; ext x; by_cases hx : x ∈ I <;> simp [hx]
  rw [hlhs_eq, hsum_eq]
  have htri := l2Norm_add_le hf1_l2 hf2_l2
  have hf1_bd : l2Norm f1 ≤ 26 / 1000 := by
    have heq : l2Norm f1 = Real.sqrt (∫ x in I, (conv (D_s s) cert.v x - lambda_s s * cert.v x - mu_s s) ^ 2) := by
      unfold l2Norm l2Sq; congr 1
      rw [← integral_indicator measurableSet_I]
      congr 1; ext x; by_cases hx : x ∈ I <;> simp [f1, hx]
    rw [heq]; exact cert.D_conv_v_proj s hs
  have hf2_le_full : l2Norm f2 ≤ l2Norm (fun x => conv (D_s s) δ x - lambda_s s * δ x) := by
    apply Real.sqrt_le_sqrt
    unfold l2Sq
    apply integral_mono hf2_l2.integrable_sq
      (hasFiniteL2_fun_sub (hasFiniteL2_conv (D_s_integrable hs_pos) hδ_l2)
        (hasFiniteL2_fun_const_mul (lambda_s s) hδ_l2)).integrable_sq
    intro x; by_cases hx : x ∈ I
    · simp [f2, hx]
    · simp [f2, hx]; exact sq_nonneg _
  have htri2 := l2Norm_sub_le (hasFiniteL2_conv (D_s_integrable hs_pos) hδ_l2)
    (hasFiniteL2_fun_const_mul (lambda_s s) hδ_l2)
  -- `‖D_s * δ‖ ≤ ‖δ‖₁ ‖D_s‖ ≤ √L ‖δ‖ √(1.025 * 0.591)`
  have hDs_norm : l2Norm (D_s s) ≤ 1 := by
    rw [l2Norm, l2Sq_D_s hs_pos]
    have hle : s * l2Sq D_poly ≤ 1 := by
      have h1 : l2Sq D_poly < 591 / 1000 := cert.D_l2Sq_lt
      nlinarith [hs.1, hs.2, l2Sq_nonneg D_poly]
    calc Real.sqrt (s * l2Sq D_poly) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have hDs_δ : l2Norm (conv (D_s s) δ) ≤ Real.sqrt L * l2Norm δ := by
    rw [conv_comm]
    have h1 := l2Sq_conv_le hδ_l1 (D_s_l2 hs_pos)
    have h2 : l2Norm (conv δ (D_s s)) ≤ (∫ x, |δ x|) * l2Norm (D_s s) := by
      rw [l2Norm]
      calc Real.sqrt (l2Sq (conv δ (D_s s)))
          ≤ Real.sqrt ((∫ x, |δ x|) ^ 2 * l2Sq (D_s s)) := Real.sqrt_le_sqrt h1
        _ = (∫ x, |δ x|) * l2Norm (D_s s) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]; rfl
    calc l2Norm (conv δ (D_s s)) ≤ (∫ x, |δ x|) * l2Norm (D_s s) := h2
      _ ≤ (Real.sqrt L * l2Norm δ) * 1 :=
          mul_le_mul hδ_l1_bd hDs_norm (l2Norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _))
      _ = Real.sqrt L * l2Norm δ := mul_one _
  have hlam : |lambda_s s| ≤ 6 / 10 := by
    unfold lambda_s
    have h1 : (4 / 10 : ℝ) / (1025 / 1000) ≤ (4 / 10) / s :=
      div_le_div_of_nonneg_left (by norm_num) hs_pos hs.2
    have h2 : (4 / 10 : ℝ) / s ≤ (4 / 10) / (975 / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs.1
    rw [abs_le]; constructor <;> linarith
  have hsqrtL : Real.sqrt L < 1225 / 1000 := by
    have hsq : Real.sqrt L ^ 2 < (1225 / 1000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by unfold L; norm_num)]; unfold L; norm_num
    nlinarith [Real.sqrt_nonneg L]
  have hpow : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-6 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
  have hsmall : (14 / 10 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) < 1 / 10000 := by norm_num
  rw [l2Norm_smul] at htri2
  nlinarith [l2Norm_nonneg δ]

/-- **Lemma 12(c) (`lem:dilation`)**:
Every even density `q` supported in `I` with `‖q‖ = 1` and `a = ‖q - u‖ ≤ 0.095` satisfies
`|m_q(s) - m_u(s)| ≤ 0.054 a + 1.6 a²` for `s ∈ [0.975, 1.025]`. -/
theorem lemma12_c (cert : TrialCertificate) {u q : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_supp : ∀ x, x ∉ I → q x = 0)
    {s : ℝ} (hs : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ)) :
    let a := l2Norm (fun x => q x - u x)
    |m_q q s - m_q u s| ≤ (54 / 1000) * a + (16 / 10) * a ^ 2 := by
  intro a
  have hs_pos : 0 < s := by linarith [hs.1]
  set h : ℝ → ℝ := fun x => q x - u x
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq_l2 hu_l2
  have hh_supp : ∀ x, x ∉ I → h x = 0 := fun x hx => by simp [h, hq_supp x hx, hu_supp x hx]
  have ⟨hh_l1, hh_l1_bd⟩ := l1_le_sqrt_L_mul_l2Norm hh_l2 hh_supp
  have hh_mean : ∫ x, h x = 0 := by
    rw [integral_sub hq_dens.2.2.1 hu_dens.2.2.1, hq_dens.2.2.2, hu_dens.2.2.2, sub_self]
  have hinner_uh : l2Inner u h = -(a ^ 2) / 2 := by
    have hsq := l2Sq_sub hq_l2 hu_l2
    have ha2 : l2Sq h = a ^ 2 := (l2Norm_sq h).symm
    rw [ha2, hq_sq, hu_sq] at hsq
    have huh : l2Inner u h = l2Inner q u - l2Sq u := by
      unfold l2Inner l2Sq
      have : (fun x => u x * (q x - u x)) = fun x => q x * u x - u x ^ 2 := by ext x; ring
      rw [this, integral_sub (integrable_fun_mul hq_l2 hu_l2) hu_l2.integrable_sq]
    rw [huh, hu_sq]; linarith
  -- `q * q - u * u = 2 u * h + h * h`
  have hconv_diff : (fun x => conv q q x - conv u u x) = fun x => 2 * conv u h x + conv h h x := by
    ext x
    have hu_sub := hasFiniteL2_comp_sub_left hu_l2 x
    have hh_sub := hasFiniteL2_comp_sub_left hh_l2 x
    have huu := integrable_fun_mul hu_l2 hu_sub
    have huh := integrable_fun_mul hu_l2 hh_sub
    have hhu := integrable_fun_mul hh_l2 hu_sub
    have hhh := integrable_fun_mul hh_l2 hh_sub
    have hcomm : ∫ y, h y * u (x - y) = ∫ y, u y * h (x - y) := congrFun (conv_comm h u) x
    unfold conv
    have heq : (fun y => q y * q (x - y)) =
        fun y => u y * u (x - y) + u y * h (x - y) + h y * u (x - y) + h y * h (x - y) := by
      ext y; simp only [h]; ring
    rw [heq, integral_add (integrable_fun_add (integrable_fun_add huu huh) hhu) hhh,
        integral_add (integrable_fun_add huu huh) hhu, integral_add huu huh, hcomm]
    ring
  have hDs_l2 := D_s_l2 hs_pos
  have hDs_int := D_s_integrable hs_pos
  have hmq_diff : m_q q s - m_q u s = 2 * l2Inner (conv (D_s s) u) h + l2Inner (D_s s) (conv h h) := by
    unfold m_q l2Inner
    rw [← integral_sub (integrable_fun_mul hDs_l2 (hasFiniteL2_conv hq_dens.2.2.1 hq_l2))
          (integrable_fun_mul hDs_l2 (hasFiniteL2_conv hu_dens.2.2.1 hu_l2))]
    have heq : (fun x => D_s s x * conv q q x - D_s s x * conv u u x) =
        fun x => 2 * (D_s s x * conv u h x) + D_s s x * conv h h x := by
      ext x
      have := congrFun hconv_diff x
      linear_combination D_s s x * this
    rw [heq, integral_add (integrable_fun_const_mul 2 (integrable_fun_mul hDs_l2 (hasFiniteL2_conv hu_dens.2.2.1 hh_l2)))
          (integrable_fun_mul hDs_l2 (hasFiniteL2_conv hh_l1 hh_l2)), integral_const_mul]
    congr 1; congr 1
    exact (l2Inner_conv_right_even hDs_int hu_dens.2.2.1 hh_l1 hDs_l2 hu_l2 hh_l2 hu_even).symm
  -- Rewrite `2 ⟨D_s * u, h⟩ = 2 ⟨I.indicator (D_s * u - λ_s u - μ_s), h⟩ - λ_s a²`
  have hterm1 : 2 * l2Inner (conv (D_s s) u) h =
      2 * l2Inner (I.indicator (fun x => conv (D_s s) u x - lambda_s s * u x - mu_s s)) h -
      lambda_s s * a ^ 2 := by
    have hDu_l2 := hasFiniteL2_conv hDs_int hu_l2
    have hsplit : (fun x => conv (D_s s) u x * h x) =
        fun x => I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s) x * h x +
          lambda_s s * (u x * h x) + mu_s s * h x := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx]; ring
      · simp [hx, hh_supp x hx]
    have hf_l2 : HasFiniteL2 (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) := by
      have heq : I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s) =
          fun y => I.indicator (fun z => conv (D_s s) u z - lambda_s s * u z) y -
            mu_s s * I.indicator (fun _ => (1 : ℝ)) y := by
        ext y; by_cases hy : y ∈ I <;> simp [hy]
      rw [heq]
      exact hasFiniteL2_fun_sub
        ((hasFiniteL2_fun_sub hDu_l2 (hasFiniteL2_fun_const_mul _ hu_l2)).indicator measurableSet_I.nullMeasurableSet)
        (hasFiniteL2_fun_const_mul _ hasFiniteL2_ind_I)
    have hint1 : Integrable (fun x => I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s) x * h x) volume :=
      integrable_fun_mul hf_l2 hh_l2
    have hint2 : Integrable (fun x => lambda_s s * (u x * h x)) volume :=
      integrable_fun_const_mul _ (integrable_fun_mul hu_l2 hh_l2)
    have hint3 : Integrable (fun x => mu_s s * h x) volume :=
      integrable_fun_const_mul _ hh_l1
    have hval : l2Inner (conv (D_s s) u) h =
        l2Inner (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) h +
        lambda_s s * l2Inner u h + mu_s s * ∫ x, h x := by
      unfold l2Inner
      rw [hsplit, integral_add (integrable_fun_add hint1 hint2) hint3, integral_add hint1 hint2,
          integral_const_mul, integral_const_mul]
    rw [hval, hinner_uh, hh_mean]; ring
  -- Bound both terms!
  have h12b := lemma12_b cert hu_l2 hu_supp hu_dist hs
  have hproj_norm : l2Norm (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) ≤ 27 / 1000 := by
    have heq : l2Norm (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) =
        Real.sqrt (∫ x in I, (conv (D_s s) u x - lambda_s s * u x - mu_s s) ^ 2) := by
      unfold l2Norm l2Sq; congr 1
      rw [← integral_indicator measurableSet_I]
      congr 1; ext x; by_cases hx : x ∈ I <;> simp [hx]
    rw [heq]; exact h12b
  have hf_l2 : HasFiniteL2 (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) := by
    have hDu_l2 := hasFiniteL2_conv hDs_int hu_l2
    have heq : I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s) =
        fun y => I.indicator (fun z => conv (D_s s) u z - lambda_s s * u z) y -
          mu_s s * I.indicator (fun _ => (1 : ℝ)) y := by
      ext y; by_cases hy : y ∈ I <;> simp [hy]
    rw [heq]
    exact hasFiniteL2_fun_sub
      ((hasFiniteL2_fun_sub hDu_l2 (hasFiniteL2_fun_const_mul _ hu_l2)).indicator measurableSet_I.nullMeasurableSet)
      (hasFiniteL2_fun_const_mul _ hasFiniteL2_ind_I)
  have hcs1 : |l2Inner (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) h| ≤ (27 / 1000) * a := by
    exact (l2Inner_le_mul_l2Norm hf_l2 hh_l2).trans (mul_le_mul_of_nonneg_right hproj_norm (l2Norm_nonneg h))
  have hlam : |lambda_s s| ≤ 6 / 10 := by
    unfold lambda_s
    have h1 : (4 / 10 : ℝ) / (1025 / 1000) ≤ (4 / 10) / s :=
      div_le_div_of_nonneg_left (by norm_num) hs_pos hs.2
    have h2 : (4 / 10 : ℝ) / s ≤ (4 / 10) / (975 / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs.1
    rw [abs_le]; constructor <;> linarith
  -- Bound `|⟨D_s, h * h⟩| ≤ √(1.025 * 0.591 * L) a² ≤ a²`
  have hcs2 : |l2Inner (D_s s) (conv h h)| ≤ a ^ 2 := by
    have h1 := l2Inner_le_mul_l2Norm hDs_l2 (hasFiniteL2_conv hh_l1 hh_l2)
    have hhh_bd : l2Norm (conv h h) ≤ Real.sqrt L * a ^ 2 := by
      have hsq := l2Sq_conv_le hh_l1 hh_l2
      have h2 : l2Norm (conv h h) ≤ (∫ x, |h x|) * a := by
        rw [l2Norm]
        calc Real.sqrt (l2Sq (conv h h))
            ≤ Real.sqrt ((∫ x, |h x|) ^ 2 * l2Sq h) := Real.sqrt_le_sqrt hsq
          _ = (∫ x, |h x|) * a := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]; rfl
      calc l2Norm (conv h h) ≤ (∫ x, |h x|) * a := h2
        _ ≤ (Real.sqrt L * a) * a := mul_le_mul_of_nonneg_right hh_l1_bd (l2Norm_nonneg h)
        _ = Real.sqrt L * a ^ 2 := by ring
    have hDs_sqrtL : l2Norm (D_s s) * Real.sqrt L ≤ 1 := by
      rw [l2Norm, l2Sq_D_s hs_pos, ← Real.sqrt_mul (mul_nonneg hs_pos.le (l2Sq_nonneg D_poly))]
      have hprod_le : s * l2Sq D_poly * L ≤ 1 := by
        have hD := cert.D_l2Sq_lt
        unfold L; nlinarith [hs.1, hs.2, l2Sq_nonneg D_poly]
      calc Real.sqrt (s * l2Sq D_poly * L) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod_le
        _ = 1 := Real.sqrt_one
    calc |l2Inner (D_s s) (conv h h)|
        ≤ l2Norm (D_s s) * l2Norm (conv h h) := h1
      _ ≤ l2Norm (D_s s) * (Real.sqrt L * a ^ 2) := mul_le_mul_of_nonneg_left hhh_bd (l2Norm_nonneg _)
      _ = (l2Norm (D_s s) * Real.sqrt L) * a ^ 2 := by ring
      _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hDs_sqrtL (sq_nonneg a)
      _ = a ^ 2 := one_mul _
  rw [hmq_diff, hterm1]
  have htri1 := abs_add_le (2 * l2Inner (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) h -
      lambda_s s * a ^ 2) (l2Inner (D_s s) (conv h h))
  have htri2 := abs_sub (2 * l2Inner (I.indicator (fun y => conv (D_s s) u y - lambda_s s * u y - mu_s s)) h)
      (lambda_s s * a ^ 2)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (sq_nonneg a)] at htri2
  nlinarith [sq_nonneg a]

/-! ### Proposition 2: Equal scales -/

/-- Auxiliary elementary log inequality: `log ((1 + e) / (1 - e)) ≥ 2 e` for `0 ≤ e < 1`. -/
lemma two_mul_le_log_one_add_div_one_sub {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    2 * e ≤ Real.log ((1 + e) / (1 - e)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) e, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2, he1]
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h0 : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have h0' : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by simpa using h0
      exact h0'.log ht1.ne'
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have h0 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h0' : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by simpa using h0
      exact h0'.log ht2.ne'
    have h3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hev : g =ᶠ[nhds t] fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x := by
      have hopen : ∀ᶠ x in nhds t, 0 < 1 + x ∧ 0 < 1 - x :=
        ((continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds ht1)).and
          ((continuousAt_const.sub continuousAt_id).eventually (lt_mem_nhds ht2))
      filter_upwards [hopen] with x hx
      simp only [g, Real.log_div hx.1.ne' hx.2.ne']
    apply HasDerivAt.congr_of_eventuallyEq _ hev
    have hcomb : HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x)
        (1 / (1 + t) - -1 / (1 - t) - 2) t := (h1.sub h2).sub h3
    convert hcomb using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht1, ht2]
    field_simp [ht1.ne', ht2.ne', h1t2]; ring
  have hmono : MonotoneOn g (Icc 0 e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 e)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have ht2 : 0 < 1 - t ^ 2 := by
        have hmem := interior_subset ht
        nlinarith [hmem.1, hmem.2, he1]
      positivity
  have hge : g 0 ≤ g e := hmono ⟨le_rfl, he0⟩ ⟨he0, le_rfl⟩ he0
  rw [hg0] at hge
  linarith [hge]

/-- **Proposition 2 (`prop:scales`, Equal scales)**:
For a symmetric decreasing minimizing pair `(f, g)` normalized so `U = 1 + e, V = 1 - e`
with `0 ≤ e < 1/40`, whose rescaled profiles `F = S_{1/U} f` and `G = S_{1/V} g` are supported
in `I` with `‖F - u‖, ‖G - u‖ ≤ 0.095`, we have `e = 0`, `‖F - u‖ = 0`, `‖G - u‖ = 0`,
and `c* = 1 / (2 j²)`. -/
theorem prop2_equal_scales (cert : TrialCertificate) {u f g : ℝ → ℝ} {e : ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_J : J u = jConst) (hj_ge : J cert.v ≤ jConst)
    (hj_lt : jConst < 724 / 1000)
    (hu_dist : l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ))
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x))
    (he0 : 0 ≤ e) (he_lt : e < 1 / 40)
    (hf_dens : IsDensity f) (hf_l2 : HasFiniteL2 f) (hf_even : IsEvenFn f) (hf_sq : l2Sq f = 1 + e)
    (hg_dens : IsDensity g) (hg_l2 : HasFiniteL2 g) (hg_even : IsEvenFn g) (hg_sq : l2Sq g = 1 - e)
    (hF_supp : ∀ x, x ∉ I → dilate (1 + e)⁻¹ f x = 0)
    (hG_supp : ∀ x, x ∉ I → dilate (1 - e)⁻¹ g x = 0)
    (ha_le : l2Norm (fun x => dilate (1 + e)⁻¹ f x - u x) ≤ 95 / 1000)
    (hb_le : l2Norm (fun x => dilate (1 - e)⁻¹ g x - u x) ≤ 95 / 1000)
    (hM_ge : jConst * (1 - (3 / 2) * e ^ 2) ≤ l2Sq (conv f g)) :
    e = 0 ∧
    l2Norm (fun x => dilate (1 + e)⁻¹ f x - u x) = 0 ∧
    l2Norm (fun x => dilate (1 - e)⁻¹ g x - u x) = 0 := by
  set U := 1 + e
  set V := 1 - e
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hU_mem : U ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ) := ⟨by linarith, by linarith⟩
  have hV_mem : V ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ) := ⟨by linarith, by linarith⟩
  set F := dilate U⁻¹ f
  set G := dilate V⁻¹ g
  set a := l2Norm (fun x => F x - u x)
  set b := l2Norm (fun x => G x - u x)
  have hF_dens : IsDensity F := isDensity_dilate (inv_pos.mpr hU_pos) hf_dens
  have hG_dens : IsDensity G := isDensity_dilate (inv_pos.mpr hV_pos) hg_dens
  have hF_l2 : HasFiniteL2 F := hasFiniteL2_dilate (inv_pos.mpr hU_pos) hf_l2
  have hG_l2 : HasFiniteL2 G := hasFiniteL2_dilate (inv_pos.mpr hV_pos) hg_l2
  have hF_sq : l2Sq F = 1 := by
    rw [l2Sq_dilate (inv_pos.mpr hU_pos), hf_sq, inv_mul_cancel₀ hU_pos.ne']
  have hG_sq : l2Sq G = 1 := by
    rw [l2Sq_dilate (inv_pos.mpr hV_pos), hg_sq, inv_mul_cancel₀ hV_pos.ne']
  have hF_even : IsEvenFn F := fun x => by
    unfold F dilate; rw [mul_neg, hf_even]
  have hG_even : IsEvenFn G := fun x => by
    unfold G dilate; rw [mul_neg, hg_even]
  have hmu_diff : ∀ s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ),
      HasDerivAt (m_q u) (deriv (m_q u) s) s ∧ (588 / 1000 : ℝ) + (3 / 10) * (1 / s - 1) ≤ deriv (m_q u) s := by
    intro s hs
    have hd := hasDerivAt_m_q hu_dens hu_supp hs
    exact ⟨hd.deriv ▸ hd, lemma12_a cert hu_dens hu_l2 hu_supp hu_dist hs⟩
  -- `J(f) = U J(F)` and `J(g) = V J(G)`
  have hJf : J f = U * J F := by
    have h1 := J_dilate (inv_pos.mpr hU_pos) f
    change J F = U⁻¹ * J f at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul]
  have hJg : J g = V * J G := by
    have h1 := J_dilate (inv_pos.mpr hV_pos) g
    change J G = V⁻¹ * J g at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
  -- Quadratic bounds on `J(F)` and `J(G)`
  have hpow46 : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-41 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
  have hδ : l2Norm (fun x => u x - cert.v x) ≤ (10 : ℝ) ^ (-40 : ℤ) := by
    have h1 : (10 : ℝ) ^ (-41 : ℤ) = (1 / 10 : ℝ) * (10 : ℝ) ^ (-40 : ℤ) := by
      rw [show (-41 : ℤ) = -1 + -40 by norm_num, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]; norm_num
    have hpos : (0 : ℝ) < (10 : ℝ) ^ (-40 : ℤ) := zpow_pos (by norm_num) (-40)
    have h2 : (14 / 10 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) ≤ (14 / 10 : ℝ) * (10 : ℝ) ^ (-41 : ℤ) :=
      mul_le_mul_of_nonneg_left hpow46 (by norm_num)
    calc l2Norm (fun x => u x - cert.v x)
        ≤ (14 / 10 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) := hu_dist.le
      _ ≤ (14 / 10 : ℝ) * (10 : ℝ) ^ (-41 : ℤ) := h2
      _ = (14 / 100 : ℝ) * (10 : ℝ) ^ (-40 : ℤ) := by rw [h1]; ring
      _ ≤ 1 * (10 : ℝ) ^ (-40 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
      _ = (10 : ℝ) ^ (-40 : ℤ) := one_mul _
  have hJF_ub := lemma11_quad_u cert hu_dens hu_l2 hu_sq hu_even hu_supp hu_J hj_ge hδ
    hu_EL_le hu_EL_eq hF_dens hF_l2 hF_sq hF_even hF_supp ha_le
  have hJG_ub := lemma11_quad_u cert hu_dens hu_l2 hu_sq hu_even hu_supp hu_J hj_ge hδ
    hu_EL_le hu_EL_eq hG_dens hG_l2 hG_sq hG_even hG_supp hb_le
  have hJsum : J f + J g ≤ 2 * jConst - (4095 / 10000) * (a ^ 2 + b ^ 2) := by
    rw [hJf, hJg]
    have h1 : U * J F ≤ U * (jConst - (42 / 100) * a ^ 2) := mul_le_mul_of_nonneg_left hJF_ub hU_pos.le
    have h2 : V * J G ≤ V * (jConst - (42 / 100) * b ^ 2) := mul_le_mul_of_nonneg_left hJG_ub hV_pos.le
    nlinarith [sq_nonneg a, sq_nonneg b]
  -- Polarization: `M = (J(f) + J(g) - ‖Z‖²) / 2` where `Z = f * f - g * g`
  set Z : ℝ → ℝ := fun x => conv f f x - conv g g x
  have hZ_l2 : HasFiniteL2 Z :=
    hasFiniteL2_fun_sub (hasFiniteL2_conv hf_dens.2.2.1 hf_l2) (hasFiniteL2_conv hg_dens.2.2.1 hg_l2)
  have hpolar := l2Sq_conv_eq_polar hf_dens.2.2.1 hf_l2 hf_even hg_dens.2.2.1 hg_l2 hg_even
  -- `‖Z‖² ≥ 2 t ⟨D, Z⟩ - t² ‖D‖²` with `t = 2 e`
  have hZ_lb : 4 * e * l2Inner D_poly Z - 4 * e ^ 2 * l2Sq D_poly ≤ l2Sq Z := by
    have hnn : 0 ≤ l2Sq (fun x => Z x - (2 * e) * D_poly x) := l2Sq_nonneg _
    rw [l2Sq_sub hZ_l2 (hasFiniteL2_fun_const_mul (2 * e) D_poly_l2)] at hnn
    have h1 : l2Inner Z (fun x => (2 * e) * D_poly x) = 2 * e * l2Inner D_poly Z := by
      unfold l2Inner
      have : (fun x => Z x * ((2 * e) * D_poly x)) = fun x => (2 * e) * (D_poly x * Z x) := by ext x; ring
      rw [this, integral_const_mul]
    have h2 : l2Sq (fun x => (2 * e) * D_poly x) = 4 * e ^ 2 * l2Sq D_poly := by
      unfold l2Sq
      have : (fun x => ((2 * e) * D_poly x) ^ 2) = fun x => (4 * e ^ 2) * (D_poly x) ^ 2 := by ext x; ring
      rw [this, integral_const_mul]
    rw [h1, h2] at hnn; linarith
  -- `⟨D, Z⟩ = m_F(U) - m_G(V)`
  have hDZ : l2Inner D_poly Z = m_q F U - m_q G V := by
    have hff : conv f f = dilate U (conv F F) := by
      have h1 : dilate U F = f := by
        ext x; unfold F dilate
        rw [← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul, inv_mul_cancel_left₀ hU_pos.ne']
      rw [← h1, conv_dilate hU_pos]
    have hgg : conv g g = dilate V (conv G G) := by
      have h1 : dilate V G = g := by
        ext x; unfold G dilate
        rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul, inv_mul_cancel_left₀ hV_pos.ne']
      rw [← h1, conv_dilate hV_pos]
    unfold l2Inner Z
    have h1 := integrable_fun_mul D_poly_l2 (hasFiniteL2_conv hf_dens.2.2.1 hf_l2)
    have h2 := integrable_fun_mul D_poly_l2 (hasFiniteL2_conv hg_dens.2.2.1 hg_l2)
    have heq : (fun x => D_poly x * (conv f f x - conv g g x)) =
        fun x => D_poly x * conv f f x - D_poly x * conv g g x := by ext x; ring
    rw [heq, integral_sub h1 h2]
    change l2Inner D_poly (conv f f) - l2Inner D_poly (conv g g) = m_q F U - m_q G V
    rw [hff, hgg, l2Inner_D_dilate hU_pos, l2Inner_D_dilate hV_pos]
  -- `m_u(U) - m_u(V) ≥ 1.176 e` by Mean Value Theorem / FTC
  have hmu_diff_lb : (1176 / 1000) * e ≤ m_q u U - m_q u V := by
    let φ : ℝ → ℝ := fun s => m_q u s - ((588 / 1000) * s + (3 / 10) * (Real.log s - s))
    have hφ_deriv : ∀ s ∈ Icc V U, HasDerivAt φ (deriv (m_q u) s - ((588 / 1000) + (3 / 10) * (1 / s - 1))) s := by
      intro s hs
      have hs' : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ) :=
        ⟨le_trans hV_mem.1 hs.1, le_trans hs.2 hU_mem.2⟩
      have hs_pos : 0 < s := by linarith [hs'.1]
      have h1 := (hmu_diff s hs').1
      have h2 : HasDerivAt (fun t => (588 / 1000 : ℝ) * t + (3 / 10) * (Real.log t - t))
          ((588 / 1000) + (3 / 10) * (1 / s - 1)) s := by
        have ha : HasDerivAt (fun t : ℝ => (588 / 1000 : ℝ) * t) ((588 / 1000) * 1) s :=
          (hasDerivAt_id s).const_mul (588 / 1000 : ℝ)
        have hb : HasDerivAt (fun t : ℝ => (3 / 10 : ℝ) * (Real.log t - t)) ((3 / 10) * (s⁻¹ - 1)) s :=
          ((Real.hasDerivAt_log hs_pos.ne').sub (hasDerivAt_id s)).const_mul (3 / 10 : ℝ)
        convert ha.add hb using 1
        rw [one_div]; ring
      exact h1.sub h2
    have hφ_mono : MonotoneOn φ (Icc V U) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc V U)
      · exact fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ) :=
          ⟨le_trans hV_mem.1 (interior_subset hs).1, le_trans (interior_subset hs).2 hU_mem.2⟩
        rw [(hφ_deriv s (interior_subset hs)).deriv]
        linarith [(hmu_diff s hs').2]
    have hVU : V ≤ U := by linarith
    have hge : φ V ≤ φ U := hφ_mono ⟨le_rfl, hVU⟩ ⟨hVU, le_rfl⟩ hVU
    have hlog := two_mul_le_log_one_add_div_one_sub he0 (by linarith)
    rw [Real.log_div hU_pos.ne' hV_pos.ne'] at hlog
    dsimp only [φ] at hge
    linarith
  -- Apply Lemma 12(c) to `F` at `U` and `G` at `V`
  have h12c_F := lemma12_c cert hu_dens hu_l2 hu_sq hu_even hu_supp hu_dist hF_dens hF_l2 hF_sq hF_supp hU_mem
  have h12c_G := lemma12_c cert hu_dens hu_l2 hu_sq hu_even hu_supp hu_dist hG_dens hG_l2 hG_sq hG_supp hV_mem
  dsimp only at h12c_F h12c_G
  have hDZ_lb : (1176 / 1000) * e - (54 / 1000) * (a + b) - (16 / 10) * (a ^ 2 + b ^ 2) ≤ l2Inner D_poly Z := by
    rw [hDZ]
    have hF' := (abs_sub_le_iff.mp h12c_F).2
    have hG' := (abs_sub_le_iff.mp h12c_G).1
    linarith
  -- Combine into the positive-definite quadratic form!
  have hD_lt := cert.D_l2Sq_lt
  have hquad : (8 / 100) * e ^ 2 - (108 / 1000) * e * (a + b) + (12 / 100) * (a ^ 2 + b ^ 2) ≤ 0 := by
    have hZ_lb2 : (234 / 100) * e ^ 2 - (216 / 1000) * e * (a + b) - (64 / 10) * e * (a ^ 2 + b ^ 2) ≤ l2Sq Z := by
      have h1 : 4 * e * ((1176 / 1000) * e - (54 / 1000) * (a + b) - (16 / 10) * (a ^ 2 + b ^ 2)) ≤
          4 * e * l2Inner D_poly Z := mul_le_mul_of_nonneg_left hDZ_lb (by linarith)
      have h2 : 4 * e ^ 2 * l2Sq D_poly ≤ 4 * e ^ 2 * (591 / 1000) :=
        mul_le_mul_of_nonneg_left hD_lt.le (by positivity)
      linarith
    have hM_ub : l2Sq (conv f g) ≤
        jConst - (117 / 100) * e ^ 2 + (108 / 1000) * e * (a + b) -
        ((20475 / 100000) - (32 / 10) * e) * (a ^ 2 + b ^ 2) := by
      linarith
    have hcoef_e : ((3 / 2) * jConst + 8 / 100) * e ^ 2 ≤ (117 / 100) * e ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
    have hcoef_ab : (12 / 100) * (a ^ 2 + b ^ 2) ≤ ((20475 / 100000) - (32 / 10) * e) * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Complete the square: `0.08 e² - 0.108 e (a + b) + 0.12 (a² + b²)
  --   = 0.06 (a - b)² + 0.06 (a + b - 0.9 e)² + 0.0314 e² ≥ 0`!
  have hposdef : (8 / 100 : ℝ) * e ^ 2 - (108 / 1000) * e * (a + b) + (12 / 100) * (a ^ 2 + b ^ 2) =
      (6 / 100) * (a - b) ^ 2 + (6 / 100) * ((a + b) - (9 / 10) * e) ^ 2 + (314 / 10000) * e ^ 2 := by
    ring
  rw [hposdef] at hquad
  have hsq1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ((a + b) - (9 / 10) * e) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ e ^ 2 := sq_nonneg _
  have he_sq : e ^ 2 = 0 := by linarith
  have he_eq : e = 0 := sq_eq_zero_iff.mp he_sq
  have hab_sq : (a - b) ^ 2 = 0 := by linarith
  have hab_eq : a - b = 0 := sq_eq_zero_iff.mp hab_sq
  have hsum_sq : ((a + b) - (9 / 10) * e) ^ 2 = 0 := by linarith
  have hsum_eq : a + b - (9 / 10) * e = 0 := sq_eq_zero_iff.mp hsum_sq
  exact ⟨he_eq, by linarith, by linarith⟩

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
