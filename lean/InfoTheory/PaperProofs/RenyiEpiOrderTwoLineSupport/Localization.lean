import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Imbalance
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.StrictMonotonicity

/-!
# Lemma 9: Localization of Minimizers and I.I.D. Maximizers

Formalizes Lemma 9 (`lem:local`, Section IV-C) of the paper:
For either:
- (i) a symmetric decreasing minimizing pair `(f, g)` normalized so `U = 1 + e`, `V = 1 - e` (`e ≥ 0`), or
- (ii) an i.i.d. symmetric decreasing maximizer `f = g` with `‖f‖₂ = 1`, `J(f) = j` (`e = 0`),

we prove:
1. `e < 1/40`,
2. `f` and `g` vanish outside `[-0.73, 0.73]`,
3. `F = dilate (1 / U) f` and `G = dilate (1 / V) g` are supported in `I = [-3/4, 3/4]`, and
4. `l2Norm (F - v) < 0.09` and `l2Norm (G - v) < 0.09`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set

noncomputable section

/-- `psi_cert` is in `L²(ℝ)` and `l2Sq psi_cert = Λ_cert * Q_cert`. -/
lemma psi_cert_l2Sq : HasFiniteL2 psi_cert ∧ l2Sq psi_cert = Λ_cert * Q_cert := by
  have hΛ : (0 : ℝ) < Λ_cert := by unfold Λ_cert; norm_num
  have hz_pos : (0 : ℝ) < z_cert := by unfold z_cert; norm_num
  have hz_lt_pi : z_cert < Real.pi := by
    have := Real.two_le_pi; unfold z_cert; linarith
  set a := Λ_cert * z_cert / (2 * Real.pi)
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < Λ_cert / 2 := by
    dsimp [a]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Pointwise characterization of `psi_cert`: equals `cos(2πx/Λ) - cos z` on `[-a, a]`, `0` outside
  have hpsi_eq : ∀ x : ℝ, psi_cert x =
      if |x| ≤ a then Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert else 0 := by
    intro x
    unfold psi_cert
    have hcos_abs : Real.cos (2 * Real.pi * x / Λ_cert) = Real.cos (2 * Real.pi * |x| / Λ_cert) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have : 2 * Real.pi * -x / Λ_cert = -(2 * Real.pi * x / Λ_cert) := by ring
        rw [this, Real.cos_neg]
    by_cases h1 : |x| ≤ a
    · have h2 : |x| ≤ Λ_cert / 2 := h1.trans ha_lt.le
      rw [if_pos h2, if_pos h1, max_eq_left]
      rw [hcos_abs, sub_nonneg]
      have harg_le : 2 * Real.pi * |x| / Λ_cert ≤ z_cert := by
        rw [div_le_iff₀ hΛ]
        have h1' : |x| * (2 * Real.pi) ≤ Λ_cert * z_cert := (le_div_iff₀ (by positivity)).mp h1
        linarith
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, harg_le.trans hz_lt_pi.le⟩
        ⟨hz_pos.le, hz_lt_pi.le⟩ harg_le
    · rw [if_neg h1]
      by_cases h2 : |x| ≤ Λ_cert / 2
      · rw [if_pos h2, max_eq_right]
        push Not at h1
        rw [hcos_abs, sub_nonpos]
        have harg_gt : z_cert < 2 * Real.pi * |x| / Λ_cert := by
          rw [lt_div_iff₀ hΛ]
          have h1' : Λ_cert * z_cert < |x| * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp h1
          linarith
        have harg_le : 2 * Real.pi * |x| / Λ_cert ≤ Real.pi := by
          rw [div_le_iff₀ hΛ]; nlinarith
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hz_pos.le, hz_lt_pi.le⟩
          ⟨by positivity, harg_le⟩ harg_gt.le
      · rw [if_neg h2]
  have hpsi_cont : Continuous psi_cert := by
    have hcont_on : Continuous (fun x => max (Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert) 0) :=
      ((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).max continuous_const
    -- Equal to `if |x| ≤ a then cos(...) - cos z else 0`, which agrees at `|x| = a`
    have hcont_eq : Continuous (fun x =>
        if |x| ≤ a then Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert else 0) := by
      -- Since `psi_cert x = (Icc (-a) a).indicator (fun x => cos(...) - cos z) x` and vanishes at `±a`
      have hsub : Continuous (fun x => max (Real.cos (2 * Real.pi * (min (max x (-a)) a) / Λ_cert) - Real.cos z_cert) 0) :=
        ((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).max continuous_const
      refine hsub.congr (fun x => ?_)
      rw [← hpsi_eq x]
      by_cases hx : |x| ≤ a
      · have hclamp : min (max x (-a)) a = x := by
          rw [abs_le] at hx; rw [max_eq_left hx.1, min_eq_left hx.2]
        rw [hclamp, hpsi_eq x, if_pos hx, max_eq_left]
        have hcos_abs : Real.cos (2 * Real.pi * x / Λ_cert) = Real.cos (2 * Real.pi * |x| / Λ_cert) := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]
          · rw [abs_of_neg hx0]; rw [show 2 * Real.pi * -x / Λ_cert = -(2 * Real.pi * x / Λ_cert) by ring, Real.cos_neg]
        rw [hcos_abs, sub_nonneg]
        have harg_le : 2 * Real.pi * |x| / Λ_cert ≤ z_cert := by
          rw [div_le_iff₀ hΛ]
          have h1' : |x| * (2 * Real.pi) ≤ Λ_cert * z_cert := (le_div_iff₀ (by positivity)).mp hx
          linarith
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, harg_le.trans hz_lt_pi.le⟩ ⟨hz_pos.le, hz_lt_pi.le⟩ harg_le
      · rw [hpsi_eq x, if_neg hx]
        push Not at hx
        have hclamp_abs : |min (max x (-a)) a| = a := by
          rcases lt_or_ge x (-a) with hlt | hge
          · rw [max_eq_right hlt.le, min_eq_left (by linarith), abs_neg, abs_of_pos ha_pos]
          · have hgt : a < x := by
              rcases le_or_gt 0 x with hx0 | hx0
              · rwa [abs_of_nonneg hx0] at hx
              · rw [abs_of_neg hx0] at hx; linarith
            rw [max_eq_left (by linarith), min_eq_right hgt.le, abs_of_pos ha_pos]
        have hcos_a : Real.cos (2 * Real.pi * (min (max x (-a)) a) / Λ_cert) = Real.cos z_cert := by
          have hcos_abs : Real.cos (2 * Real.pi * (min (max x (-a)) a) / Λ_cert) =
              Real.cos (2 * Real.pi * |min (max x (-a)) a| / Λ_cert) := by
            rcases le_or_gt 0 (min (max x (-a)) a) with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_neg h0]; rw [show 2 * Real.pi * -(min (max x (-a)) a) / Λ_cert =
                -(2 * Real.pi * (min (max x (-a)) a) / Λ_cert) by ring, Real.cos_neg]
          rw [hcos_abs, hclamp_abs]
          congr 1; dsimp [a]; field_simp [hΛ.ne', Real.pi_pos.ne']
        rw [hcos_a, sub_self, max_self]
    exact hcont_eq.congr (fun x => (hpsi_eq x).symm)
  have hpsi_supp : HasCompactSupport psi_cert := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) ?_
    intro x hx
    by_contra hnot
    have hgt : ¬ |x| ≤ a := by rw [abs_le]; exact hnot
    exact hx (by rw [hpsi_eq x, if_neg hgt])
  refine ⟨hpsi_cont.memLp_of_hasCompactSupport hpsi_supp, ?_⟩
  -- Compute `l2Sq psi_cert = ∫ x in (-a)..a, (cos(2πx/Λ) - cos z)² = Λ_cert * Q_cert` via FTC
  have hsq_eq : l2Sq psi_cert = ∫ x in (-a)..a, (Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert) ^ 2 := by
    unfold l2Sq
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hnull : volume ({-a} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    have hcompl : ∀ᵐ x ∂volume, x ≠ -a := by
      rw [ae_iff]; convert hnull using 2; ext x; simp
    filter_upwards [hcompl] with x hx
    by_cases hmem : x ∈ Ioc (-a) a
    · have hle : |x| ≤ a := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
      rw [Set.indicator_of_mem hmem, hpsi_eq x, if_pos hle]
    · rw [Set.indicator_of_notMem hmem, hpsi_eq x]
      have hgt : ¬ |x| ≤ a := by
        rw [abs_le]; intro hcc
        exact hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm hx), hcc.2⟩
      rw [if_neg hgt, sq, zero_mul]
  rw [hsq_eq]
  let G : ℝ → ℝ := fun x =>
    (1 / 2 + Real.cos z_cert ^ 2) * x +
    (Λ_cert / (8 * Real.pi)) * Real.sin (4 * Real.pi * x / Λ_cert) -
    (Λ_cert / Real.pi) * Real.cos z_cert * Real.sin (2 * Real.pi * x / Λ_cert)
  have hG_deriv : ∀ x ∈ uIcc (-a) a,
      HasDerivAt G ((Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 + Real.cos z_cert ^ 2) * t)
        (1 / 2 + Real.cos z_cert ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 + Real.cos z_cert ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => (Λ_cert / (8 * Real.pi)) * Real.sin (4 * Real.pi * t / Λ_cert))
        ((1 / 2) * Real.cos (4 * Real.pi * x / Λ_cert)) x := by
      have ha1 : HasDerivAt (fun t : ℝ => 4 * Real.pi * t / Λ_cert) (4 * Real.pi / Λ_cert) x := by
        simpa using ((hasDerivAt_id x).const_mul (4 * Real.pi)).div_const Λ_cert
      have hs := ha1.sin.const_mul (Λ_cert / (8 * Real.pi))
      convert hs using 1
      field_simp [hΛ.ne', Real.pi_pos.ne']; ring
    have h3 : HasDerivAt (fun t : ℝ => (Λ_cert / Real.pi) * Real.cos z_cert * Real.sin (2 * Real.pi * t / Λ_cert))
        (2 * Real.cos z_cert * Real.cos (2 * Real.pi * x / Λ_cert)) x := by
      have ha1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t / Λ_cert) (2 * Real.pi / Λ_cert) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const Λ_cert
      have hs := ha1.sin.const_mul ((Λ_cert / Real.pi) * Real.cos z_cert)
      convert hs using 1
      field_simp [hΛ.ne', Real.pi_pos.ne']
    convert (h1.add h2).sub h3 using 1
    have hdouble : Real.cos (4 * Real.pi * x / Λ_cert) =
        2 * Real.cos (2 * Real.pi * x / Λ_cert) ^ 2 - 1 := by
      have : 4 * Real.pi * x / Λ_cert = 2 * (2 * Real.pi * x / Λ_cert) := by ring
      rw [this, Real.cos_two_mul]
    rw [hdouble]; ring
  have hcont_sq : Continuous (fun x => (Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert) ^ 2) :=
    ((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_sq.intervalIntegrable (-a) a)]
  have harg1 : 2 * Real.pi * a / Λ_cert = z_cert := by
    dsimp [a]; field_simp [hΛ.ne', Real.pi_pos.ne']
  have harg2 : 4 * Real.pi * a / Λ_cert = 2 * z_cert := by
    dsimp [a]; field_simp [hΛ.ne', Real.pi_pos.ne']; ring
  have harg1n : 2 * Real.pi * (-a) / Λ_cert = -z_cert := by
    rw [show 2 * Real.pi * (-a) / Λ_cert = -(2 * Real.pi * a / Λ_cert) by ring, harg1]
  have harg2n : 4 * Real.pi * (-a) / Λ_cert = -(2 * z_cert) := by
    rw [show 4 * Real.pi * (-a) / Λ_cert = -(4 * Real.pi * a / Λ_cert) by ring, harg2]
  dsimp [G]
  rw [harg1, harg2, harg1n, harg2n, Real.sin_neg, Real.sin_neg, Real.sin_two_mul]
  unfold Q_cert
  dsimp [a]
  field_simp [hΛ.ne', Real.pi_pos.ne']
  ring

/-- Cosine cap inequality (eq. (10)) for period `Λ_cert`:
`cosCoeff Λ_cert f 1 ≤ Real.cos z_cert + (Λ_cert * B_cert * l2Sq f + Q_cert / B_cert) / 2 - (Λ_cert * B_cert / 2) * l2Sq (f - W_cert)`. -/
lemma cosine_cap_Λ {f : ℝ → ℝ} (cert : TrialCertificate)
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hfsupp : ∀ x, Λ_cert / 2 ≤ |x| → f x = 0) :
    cosCoeff Λ_cert f 1 ≤
      Real.cos z_cert + (Λ_cert * B_cert * l2Sq f + Q_cert / B_cert) / 2 -
      (Λ_cert * B_cert / 2) * l2Sq (fun x => f x - W_cert x) := by
  have hΛ : (0 : ℝ) < Λ_cert := by unfold Λ_cert; norm_num
  have hB : 0 < B_cert := cert.B_pos
  have hLB : 0 < Λ_cert * B_cert := mul_pos hΛ hB
  obtain ⟨hpsi2, hpsi_sq⟩ := psi_cert_l2Sq
  have hW2 : HasFiniteL2 W_cert := by
    have : W_cert = fun x => (Λ_cert * B_cert)⁻¹ * psi_cert x := by
      ext x; unfold W_cert; ring
    rw [this]; exact hasFiniteL2_fun_const_mul _ hpsi2
  have hW_sq : l2Sq W_cert = Q_cert / (Λ_cert * B_cert ^ 2) := by
    unfold l2Sq W_cert
    have : (fun x => (psi_cert x / (Λ_cert * B_cert)) ^ 2) =
        fun x => ((Λ_cert * B_cert) ^ 2)⁻¹ * psi_cert x ^ 2 := by ext x; ring
    rw [this, integral_const_mul]
    change ((Λ_cert * B_cert) ^ 2)⁻¹ * l2Sq psi_cert = _
    rw [hpsi_sq]
    field_simp [hΛ.ne', hB.ne']
  have hi1 : Integrable (fun x => f x * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x / Λ_cert)) volume := by
    refine hf.2.2.1.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact hf.1.mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hi2 : Integrable (fun x => Real.cos z_cert * f x) volume := hf.2.2.1.const_mul _
  have hcap_int : cosCoeff Λ_cert f 1 - Real.cos z_cert ≤ ∫ x, f x * psi_cert x := by
    have h1 : ∫ x, (f x * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x / Λ_cert) - Real.cos z_cert * f x) =
        cosCoeff Λ_cert f 1 - Real.cos z_cert := by
      rw [integral_sub hi1 hi2, integral_const_mul, hf.2.2.2, mul_one]; rfl
    rw [← h1]
    refine integral_mono (integrable_fun_sub hi1 hi2) (integrable_fun_mul hf2 hpsi2) (fun x => ?_)
    by_cases hx : |x| < Λ_cert / 2
    · have hle : Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert ≤ psi_cert x := by
        unfold psi_cert; rw [if_pos hx.le]; exact le_max_left _ _
      have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) * x / Λ_cert = 2 * Real.pi * x / Λ_cert := by
        push_cast; ring
      rw [harg]
      have hfnn := hf.2.1 x
      nlinarith
    · push Not at hx
      rw [hfsupp x hx]; simp
  have hinner : ∫ x, f x * psi_cert x = (Λ_cert * B_cert) * l2Inner f W_cert := by
    unfold l2Inner W_cert
    rw [← integral_const_mul]
    congr 1; ext x; field_simp [hLB.ne']
  have hsub := l2Sq_sub hf2 hW2
  have hinner_eq : 2 * l2Inner f W_cert = l2Sq f + l2Sq W_cert - l2Sq (fun x => f x - W_cert x) := by
    linarith
  have hLB_inner : (Λ_cert * B_cert) * l2Inner f W_cert =
      (Λ_cert * B_cert * l2Sq f + Q_cert / B_cert) / 2 -
      (Λ_cert * B_cert / 2) * l2Sq (fun x => f x - W_cert x) := by
    have : (Λ_cert * B_cert) * l2Inner f W_cert = (Λ_cert * B_cert / 2) * (2 * l2Inner f W_cert) := by ring
    rw [this, hinner_eq, hW_sq]
    field_simp [hΛ.ne', hB.ne']
  linarith

/-- Helper for Lemma 9: pointwise bound `(p * q * q)(0.73) < 0.33` from Lemma 5(d) and `cos(2π·0.73/Λ) < -0.60`. -/
private lemma conv3_at_073_lt (cert : TrialCertificate) {p q : ℝ → ℝ}
    (hp : IsDensity p) (hp2 : HasFiniteL2 p) (hp_sd : IsSymmDecr p)
    (hpsupp : ∀ z, Λ_cert / 2 ≤ |z| → p z = 0)
    (hq : IsDensity q) (hq2 : HasFiniteL2 q) (hq_sd : IsSymmDecr q)
    (hqsupp : ∀ z, Λ_cert / 2 ≤ |z| → q z = 0)
    (hp1 : 688 / 1000 ≤ cosCoeff Λ_cert p 1)
    (hq1 : 688 / 1000 ≤ cosCoeff Λ_cert q 1)
    (hptail : ∑' k : ℕ, cosCoeff Λ_cert p (k + 2) ^ 2 < 84 / 1000)
    (hqtail : ∑' k : ℕ, cosCoeff Λ_cert q (k + 2) ^ 2 < 84 / 1000) :
    conv (conv p q) q (73 / 100) < 33 / 100 := by
  have hΛ : (0 : ℝ) < Λ_cert := by unfold Λ_cert; norm_num
  have h5d := lemma5_d_pointwise hΛ hp hp2 hp_sd.offZero hpsupp hq hq2 hq_sd.offZero hqsupp (73 / 100)
  have hsum_abs := lemma5_d_summable hΛ hp hp_sd.offZero hpsupp hq hq2 hq_sd.offZero hqsupp
  have hsum_term : Summable (fun k : ℕ =>
      cosCoeff Λ_cert p (k + 1) * cosCoeff Λ_cert q (k + 1) ^ 2 *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (73 / 100) / Λ_cert)) := by
    refine Summable.of_norm_bounded hsum_abs (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [hsum_term.tsum_eq_zero_add] at h5d
  have h0_term : cosCoeff Λ_cert p 1 * cosCoeff Λ_cert q 1 ^ 2 *
      Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (73 / 100) / Λ_cert) ≤
      -(60 / 100) * (688 / 1000) ^ 3 := by
    have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) * (73 / 100) / Λ_cert =
        2 * Real.pi * (73 / 100) / Λ_cert := by push_cast; ring
    rw [harg]
    have hcos := cert.cos_073_lt
    have hq2_ge : (688 / 1000 : ℝ) ^ 2 ≤ cosCoeff Λ_cert q 1 ^ 2 := by nlinarith only [hq1]
    have hprod : (688 / 1000 : ℝ) ^ 3 ≤ cosCoeff Λ_cert p 1 * cosCoeff Λ_cert q 1 ^ 2 := by
      nlinarith only [hp1, hq2_ge]
    nlinarith only [hcos, hprod]
  have htail_bound : ∑' k : ℕ,
      cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
        Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert) ≤
      Real.sqrt (84 / 1000) * (84 / 1000) := by
    have hp_sum2 : Summable (fun k : ℕ => cosCoeff Λ_cert p (k + 2) ^ 2) :=
      ((lemma5_a_parseval hΛ hp hp2 hp_sd.1 hpsupp).1).comp_injective (fun _ _ h => by omega)
    have hq_sum2 : Summable (fun k : ℕ => cosCoeff Λ_cert q (k + 2) ^ 2) :=
      ((lemma5_a_parseval hΛ hq hq2 hq_sd.1 hqsupp).1).comp_injective (fun _ _ h => by omega)
    have hterm_le : ∀ k : ℕ,
        cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
          Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert) ≤
        Real.sqrt (84 / 1000) * cosCoeff Λ_cert q (k + 2) ^ 2 := by
      intro k
      have hpk_sq : cosCoeff Λ_cert p (k + 2) ^ 2 ≤ 84 / 1000 :=
        (hp_sum2.le_tsum k (fun _ _ => sq_nonneg _)).trans hptail.le
      have hpk_abs : |cosCoeff Λ_cert p (k + 2)| ≤ Real.sqrt (84 / 1000) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hpk_sq
      have h1 : cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
            Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert) ≤
          |cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
            Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert)| := le_abs_self _
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (cosCoeff Λ_cert q (k + 2)))] at h1
      have h2 : |cosCoeff Λ_cert p (k + 2)| * cosCoeff Λ_cert q (k + 2) ^ 2 *
            |Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert)| ≤
          |cosCoeff Λ_cert p (k + 2)| * cosCoeff Λ_cert q (k + 2) ^ 2 :=
        mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hpk_abs (sq_nonneg _))
    have hsum_shift : Summable (fun k : ℕ =>
        cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
          Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert)) :=
      hsum_term.comp_injective (fun _ _ h => by omega)
    calc ∑' k : ℕ, cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
            Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert)
        ≤ ∑' k : ℕ, Real.sqrt (84 / 1000) * cosCoeff Λ_cert q (k + 2) ^ 2 :=
          hsum_shift.tsum_le_tsum hterm_le (hq_sum2.mul_left _)
      _ = Real.sqrt (84 / 1000) * ∑' k : ℕ, cosCoeff Λ_cert q (k + 2) ^ 2 := tsum_mul_left
      _ ≤ Real.sqrt (84 / 1000) * (84 / 1000) :=
          mul_le_mul_of_nonneg_left hqtail.le (Real.sqrt_nonneg _)
  have hsqrt_lt : Real.sqrt (84 / 1000) < 29 / 100 := by
    calc Real.sqrt (84 / 1000) < Real.sqrt ((29 / 100 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 29 / 100 := Real.sqrt_sq (by norm_num)
  have hnum : 1 + 2 * (-(60 / 100) * (688 / 1000) ^ 3 + Real.sqrt (84 / 1000) * (84 / 1000)) <
      33 / 100 * Λ_cert := by
    unfold Λ_cert; linarith only [hsqrt_lt]
  have h5d' : conv (conv p q) q (73 / 100) ≤
      Λ_cert⁻¹ * (1 + 2 * (-(60 / 100) * (688 / 1000) ^ 3 + Real.sqrt (84 / 1000) * (84 / 1000))) := by
    calc conv (conv p q) q (73 / 100)
        ≤ Λ_cert⁻¹ * (1 + 2 * (cosCoeff Λ_cert p 1 * cosCoeff Λ_cert q 1 ^ 2 *
            Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (73 / 100) / Λ_cert) +
            ∑' k : ℕ, cosCoeff Λ_cert p (k + 2) * cosCoeff Λ_cert q (k + 2) ^ 2 *
              Real.cos (2 * Real.pi * ((k + 2 : ℕ) : ℝ) * (73 / 100) / Λ_cert))) := h5d
      _ ≤ Λ_cert⁻¹ * (1 + 2 * (-(60 / 100) * (688 / 1000) ^ 3 + Real.sqrt (84 / 1000) * (84 / 1000))) := by
          gcongr
  have hfinal : Λ_cert⁻¹ * (1 + 2 * (-(60 / 100) * (688 / 1000) ^ 3 + Real.sqrt (84 / 1000) * (84 / 1000))) <
      33 / 100 := by
    rw [inv_mul_lt_iff₀ hΛ]; linarith only [hnum]
  exact h5d'.trans_lt hfinal

/-- Helper for Lemma 9 Step 4: triangle-inequality distance bound `‖S_{1/s} p - v‖ < 0.09`. -/
private lemma dist_dilate_lt_009 (cert : TrialCertificate) {p : ℝ → ℝ} {s : ℝ}
    (hp2 : HasFiniteL2 p) (hs : s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ))
    (hpW : l2Norm (fun z => p z - W_cert z) < 565 / 10000) :
    l2Norm (fun z => dilate (1 / s) p z - cert.v z) < 9 / 100 := by
  have hW2 : HasFiniteL2 W_cert := by
    obtain ⟨hpsi2, _⟩ := psi_cert_l2Sq
    have : W_cert = fun z => (Λ_cert * B_cert)⁻¹ * psi_cert z := by ext z; unfold W_cert; ring
    rw [this]; exact hasFiniteL2_fun_const_mul _ hpsi2
  have hs_pos : 0 < s := by linarith [hs.1]
  have hdil_v : HasFiniteL2 (dilate s cert.v) := hasFiniteL2_dilate hs_pos cert.v_l2
  have hscale_eq : l2Norm (fun z => dilate (1 / s) p z - cert.v z) =
      l2Norm (fun z => p z - dilate s cert.v z) / Real.sqrt s := by
    have hfn : (fun z => dilate (1 / s) p z - cert.v z) =
        dilate (1 / s) (fun z => p z - dilate s cert.v z) := by
      ext z; unfold dilate; field_simp [hs_pos.ne']
    rw [hfn]
    unfold l2Norm
    rw [l2Sq_dilate (by positivity : 0 < 1 / s), one_div, Real.sqrt_mul (inv_nonneg.mpr hs_pos.le),
        Real.sqrt_inv, inv_mul_eq_div]
  rw [hscale_eq]
  have htri1 : l2Norm (fun z => p z - dilate s cert.v z) ≤
      l2Norm (fun z => p z - cert.v z) + l2Norm (fun z => dilate s cert.v z - cert.v z) := by
    have heq : (fun z => p z - dilate s cert.v z) =
        fun z => (p z - cert.v z) - (dilate s cert.v z - cert.v z) := by ext z; ring
    rw [heq]
    exact l2Norm_sub_le (hasFiniteL2_fun_sub hp2 cert.v_l2) (hasFiniteL2_fun_sub hdil_v cert.v_l2)
  have htri2 : l2Norm (fun z => p z - cert.v z) ≤
      l2Norm (fun z => p z - W_cert z) + l2Norm (fun z => W_cert z - cert.v z) := by
    have heq : (fun z => p z - cert.v z) =
        fun z => (p z - W_cert z) + (W_cert z - cert.v z) := by ext z; ring
    rw [heq]
    exact l2Norm_add_le (hasFiniteL2_fun_sub hp2 hW2) (hasFiniteL2_fun_sub hW2 cert.v_l2)
  have hlip := cert.v_dilate_lip s hs
  have habs_s : |s - 1| ≤ 25 / 1000 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hsqrt_lo : 987 / 1000 < Real.sqrt (975 / 1000) := by
    calc (987 / 1000 : ℝ) = Real.sqrt ((987 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (975 / 1000) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlip_num : (111 / 100 : ℝ) * |s - 1| / Real.sqrt (975 / 1000) < 282 / 10000 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith only [habs_s, hsqrt_lo]
  have hnum_lt : l2Norm (fun z => p z - dilate s cert.v z) < 887 / 10000 := by
    linarith only [htri1, htri2, hpW, cert.W_v_dist, hlip, hlip_num]
  have hsqrt_s : 987 / 1000 < Real.sqrt s :=
    hsqrt_lo.trans_le (Real.sqrt_le_sqrt hs.1)
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hs_pos)]
  nlinarith only [hnum_lt, hsqrt_s]

set_option maxHeartbeats 800000 in
/-- Core localization theorem (handles both Lemma 9(i) and Lemma 9(ii) uniformly):
Given symmetric decreasing densities `f, g ∈ L²(ℝ)` satisfying the Euler–Lagrange equations
with `U = 1 + e`, `V = 1 - e` (`0 ≤ e < 1/40`), `M ≥ M_e e`, and `f, g` equal to their
continuous compactly supported EL right-hand sides everywhere, we conclude:
1. `f` and `g` vanish outside `[-0.73, 0.73]`,
2. `F = dilate (1 / U) f` and `G = dilate (1 / V) g` vanish outside `I = [-3/4, 3/4]`, and
3. `l2Norm (F - v) < 0.09` and `l2Norm (G - v) < 0.09`. -/
theorem lemma9_core (cert : TrialCertificate)
    {f g : ℝ → ℝ} {e : ℝ} (he0 : 0 ≤ e) (he_lt : e < 1 / 40)
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecr g)
    (hU : l2Sq f = 1 + e) (hV : l2Sq g = 1 - e)
    (hM_ge : M_e e ≤ l2Sq (conv f g))
    (hEL_f : ∀ x, f x = ((1 + e) / omega_e e) * max 0 (conv (conv f g) g x / l2Sq (conv f g) - (1 - omega_e e)))
    (hEL_g : ∀ x, g x = ((1 - e) / (1 - omega_e e)) * max 0 (conv (conv g f) f x / l2Sq (conv f g) - omega_e e)) :
    (∀ x, 73 / 100 < |x| → f x = 0) ∧
    (∀ x, 73 / 100 < |x| → g x = 0) ∧
    (∀ x, x ∉ I → dilate (1 / (1 + e)) f x = 0) ∧
    (∀ x, x ∉ I → dilate (1 / (1 - e)) g x = 0) ∧
    l2Norm (fun x => dilate (1 / (1 + e)) f x - cert.v x) < 9 / 100 ∧
    l2Norm (fun x => dilate (1 / (1 - e)) g x - cert.v x) < 9 / 100 := by
  have he_mem : e ∈ Icc (0 : ℝ) (1 / 40) := ⟨he0, he_lt.le⟩
  have hΛ : (0 : ℝ) < Λ_cert := by unfold Λ_cert; norm_num
  have hU_pos : (0 : ℝ) < 1 + e := by linarith
  have hV_pos : (0 : ℝ) < 1 - e := by linarith
  set M := l2Sq (conv f g)
  set ω := omega_e e
  have hMe_pos : 0 < M_e e := by unfold M_e; nlinarith
  have hM_pos : 0 < M := hMe_pos.trans_le hM_ge
  have hω_pos : 0 < ω := by unfold ω omega_e; positivity
  have h1mω_pos : 0 < 1 - ω := by
    unfold ω omega_e; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hω_lo : 475 / 1000 ≤ ω := by
    unfold ω omega_e
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hω_hi : ω ≤ 1 / 2 := by
    unfold ω omega_e
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- Step 1: Compact support and support length `< Λ_cert`
  have hfg2 : HasFiniteL2 (conv f g) := hasFiniteL2_conv hf.2.2.1 hg2
  have hgf2 : HasFiniteL2 (conv g f) := hasFiniteL2_conv hg.2.2.1 hf2
  have hf_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < f x} := by
    obtain ⟨R, hR0, hR⟩ := conv_vanishes_at_infty hfg2 hg2 (show 0 < (1 - ω) * M by positivity)
    refine ⟨R, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have hsmall := hR x (by rwa [abs_of_nonneg hx.1])
    have hle0 : conv (conv f g) g x / M - (1 - ω) ≤ 0 := by
      have h1 : conv (conv f g) g x ≤ (1 - ω) * M := (le_abs_self _).trans hsmall.le
      have h2 : conv (conv f g) g x / M ≤ 1 - ω := (div_le_iff₀ hM_pos).mpr h1
      linarith
    have hf0 : f x = 0 := by rw [hEL_f x, max_eq_left hle0, mul_zero]
    linarith [hx.2]
  have hg_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < g x} := by
    obtain ⟨R, hR0, hR⟩ := conv_vanishes_at_infty hgf2 hf2 (show 0 < ω * M by positivity)
    refine ⟨R, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have hsmall := hR x (by rwa [abs_of_nonneg hx.1])
    have hle0 : conv (conv g f) f x / M - ω ≤ 0 := by
      have h1 : conv (conv g f) f x ≤ ω * M := (le_abs_self _).trans hsmall.le
      have h2 : conv (conv g f) f x / M ≤ ω := (div_le_iff₀ hM_pos).mpr h1
      linarith
    have hg0 : g x = 0 := by rw [hEL_g x, max_eq_left hle0, mul_zero]
    linarith [hx.2]
  have hrf_lt : 2 * radius f < Λ_cert := by
    have h1 := support_length_le_of_EL hf hf2 hf_sd hg hg2 hU_pos hM_pos hω_pos h1mω_pos
      (Filter.Eventually.of_forall hEL_f) hf_bdd
    have h2 : (1 / M - ω / (1 + e)) / (1 - ω) ≤ (1 / M_e e - ω / (1 + e)) / (1 - ω) := by
      apply div_le_div_of_nonneg_right _ h1mω_pos.le
      have : 1 / M ≤ 1 / M_e e := one_div_le_one_div_of_le hMe_pos hM_ge
      linarith
    exact (h1.trans h2).trans_lt (cert.supp_f_lt e he_mem)
  have hrg_lt : 2 * radius g < Λ_cert := by
    have hEL_g' : ∀ᵐ x ∂volume, g x = ((1 - e) / (1 - ω)) * max 0 (conv (conv g f) f x / M - (1 - (1 - ω))) := by
      refine Filter.Eventually.of_forall fun x => ?_
      rw [sub_sub_cancel]; exact hEL_g x
    have h1 := support_length_le_of_EL hg hg2 hg_sd hf hf2 hV_pos hM_pos h1mω_pos
      (by linarith) hEL_g' hg_bdd
    rw [sub_sub_cancel] at h1
    have h2 : (1 / M - (1 - ω) / (1 - e)) / ω ≤ (1 / M_e e - (1 - ω) / (1 - e)) / ω := by
      apply div_le_div_of_nonneg_right _ hω_pos.le
      have : 1 / M ≤ 1 / M_e e := one_div_le_one_div_of_le hMe_pos hM_ge
      linarith
    exact (h1.trans h2).trans_lt (cert.supp_g_lt e he_mem)
  have hfsupp : ∀ x, Λ_cert / 2 ≤ |x| → f x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hf.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < f |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rwa [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hf_sd.1 x]; exact hpos
    have hle : |x| ≤ radius f := le_csSup hf_bdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  have hgsupp : ∀ x, Λ_cert / 2 ≤ |x| → g x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (hg.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < g |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rwa [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hg_sd.1 x]; exact hpos
    have hle : |x| ≤ radius g := le_csSup hg_bdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  -- Step 2: First-coefficient cap and `‖f - W‖, ‖g - W‖ < 0.0565`
  have hcap_f : cosCoeff Λ_cert f 1 ≤ X_e e - (Λ_cert * B_cert / 2) * l2Sq (fun x => f x - W_cert x) := by
    have h1 := cosine_cap_Λ cert hf hf2 hfsupp
    rw [hU] at h1
    have h2 : Real.cos z_cert + (Λ_cert * B_cert * (1 + e) + Q_cert / B_cert) / 2 =
        (Real.cos z_cert + (1 / 2) * (Λ_cert * B_cert + Q_cert / B_cert)) + (Λ_cert * B_cert / 2) * e := by ring
    rw [h2] at h1
    unfold X_e
    nlinarith [cert.cap_const, cert.half_LB_lt]
  have hcap_g : cosCoeff Λ_cert g 1 ≤ Y_e e - (Λ_cert * B_cert / 2) * l2Sq (fun x => g x - W_cert x) := by
    have h1 := cosine_cap_Λ cert hg hg2 hgsupp
    rw [hV] at h1
    have h2 : Real.cos z_cert + (Λ_cert * B_cert * (1 - e) + Q_cert / B_cert) / 2 =
        (Real.cos z_cert + (1 / 2) * (Λ_cert * B_cert + Q_cert / B_cert)) - (Λ_cert * B_cert / 2) * e := by ring
    rw [h2] at h1
    unfold Y_e
    nlinarith [cert.cap_const, cert.half_LB_gt]
  obtain ⟨hf_sum, hf_pars⟩ := lemma5_a_parseval hΛ hf hf2 hf_sd.1 hfsupp
  obtain ⟨hg_sum, hg_pars⟩ := lemma5_a_parseval hΛ hg hg2 hg_sd.1 hgsupp
  rw [hU] at hf_pars
  rw [hV] at hg_pars
  -- Note `S_e e = (Λ_cert * (1 + e) - 1) / 2` and `R_e e = (Λ_cert * (1 - e) - 1) / 2`
  have hS_lt : S_e e < 556 / 1000 := by unfold S_e Λ_cert; linarith
  have hR_le_S : R_e e ≤ S_e e := by unfold R_e S_e Λ_cert; linarith
  have hR_lt : R_e e < 556 / 1000 := hR_le_S.trans_lt hS_lt
  set f1 := cosCoeff Λ_cert f 1
  set g1 := cosCoeff Λ_cert g 1
  have hf1_le : f1 ≤ X_e e := by
    have hLB : 0 < Λ_cert * B_cert / 2 := by linarith [cert.half_LB_gt]
    nlinarith [l2Sq_nonneg (fun x => f x - W_cert x)]
  have hg1_le : g1 ≤ Y_e e := by
    have hLB : 0 < Λ_cert * B_cert / 2 := by linarith [cert.half_LB_gt]
    nlinarith [l2Sq_nonneg (fun x => g x - W_cert x)]
  set x := max f1 (X_e e - 2 / 1000)
  set y := max g1 (Y_e e - 2 / 1000)
  have hx_lo : 688 / 1000 ≤ x := by
    have : 688 / 1000 ≤ X_e e - 2 / 1000 := by unfold X_e; linarith
    exact this.trans (le_max_right _ _)
  have hy_lo : 688 / 1000 ≤ y := by
    have : 688 / 1000 ≤ Y_e e - 2 / 1000 := by unfold Y_e; linarith
    exact this.trans (le_max_right _ _)
  have hx_hi : x ≤ X_e e := max_le hf1_le (by linarith)
  have hy_hi : y ≤ Y_e e := max_le hg1_le (by linarith)
  have hx2_lt_S : x ^ 2 < S_e e := by
    have hX2 := cert.Se_gt_Xe_sq e he_mem
    have : x ^ 2 ≤ X_e e ^ 2 := by nlinarith
    linarith
  have hy2_lt_R : y ^ 2 < R_e e := by
    have hY2 := cert.Re_gt_Ye_sq e he_mem
    have : y ^ 2 ≤ Y_e e ^ 2 := by nlinarith
    linarith
  have hx2_gt_halfS : S_e e / 2 < x ^ 2 := by nlinarith
  have hy2_gt_halfR : R_e e / 2 < y ^ 2 := by nlinarith
  -- Apply Lemma 6 (Majorization) + Lemma 5(c)
  have hmaj_bound : (Λ_cert * M - 1) / 2 ≤ x ^ 2 * y ^ 2 + (S_e e - x ^ 2) * (R_e e - y ^ 2) := by
    have h5c := lemma5_c_conv_parseval hΛ hf hf2 hf_sd.offZero hfsupp hg hg2 hg_sd.offZero hgsupp
    let A_seq : ℕ → ℝ := fun k => if k = 0 then x ^ 2 else if k = 1 then S_e e - x ^ 2 else 0
    let B_seq : ℕ → ℝ := fun k => if k = 0 then y ^ 2 else if k = 1 then R_e e - y ^ 2 else 0
    have hA_val := twoTerm_majorant_valid (a := fun k => cosCoeff Λ_cert f (k + 1) ^ 2)
      (X := x ^ 2) (S := S_e e)
      (fun _ => sq_nonneg _) hf_sum
      (fun k => by
        have hfb := lemma5_b_bound hΛ hf hf_sd.offZero hfsupp (Nat.succ_pos k)
        have hfx : |cosCoeff Λ_cert f (k + 1)| ≤ x := hfb.trans (le_max_left _ _)
        have hsq : cosCoeff Λ_cert f (k + 1) ^ 2 = |cosCoeff Λ_cert f (k + 1)| ^ 2 := (sq_abs _).symm
        rw [hsq]
        exact pow_le_pow_left₀ (abs_nonneg _) hfx 2)
      (by rw [hf_pars]; rfl)
    have hB_val := twoTerm_majorant_valid (a := fun k => cosCoeff Λ_cert g (k + 1) ^ 2)
      (X := y ^ 2) (S := R_e e)
      (fun _ => sq_nonneg _) hg_sum
      (fun k => by
        have hgb := lemma5_b_bound hΛ hg hg_sd.offZero hgsupp (Nat.succ_pos k)
        have hgy : |cosCoeff Λ_cert g (k + 1)| ≤ y := hgb.trans (le_max_left _ _)
        have hsq : cosCoeff Λ_cert g (k + 1) ^ 2 = |cosCoeff Λ_cert g (k + 1)| ^ 2 := (sq_abs _).symm
        rw [hsq]
        exact pow_le_pow_left₀ (abs_nonneg _) hgy 2)
      (by rw [hg_pars]; rfl)
    have hmaj := lemma6_majorization
      (a := fun k => cosCoeff Λ_cert f (k + 1) ^ 2)
      (b := fun k => cosCoeff Λ_cert g (k + 1) ^ 2)
      (A := A_seq) (B := B_seq)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hf_sum hg_sum
      (fun k => by
        dsimp [A_seq]
        split_ifs
        · exact sq_nonneg x
        · linarith [hx2_lt_S]
        · exact le_rfl)
      (fun k => by
        dsimp [B_seq]
        split_ifs
        · exact sq_nonneg y
        · linarith [hy2_lt_R]
        · exact le_rfl)
      (fun i j hij => by
        dsimp [A_seq]
        rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all <;> linarith [hx2_lt_S, hx2_gt_halfS])
      (fun i j hij => by
        dsimp [B_seq]
        rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all <;> linarith [hy2_lt_R, hy2_gt_halfR])
      ⟨2, fun k hk => by dsimp [A_seq]; split_ifs <;> [omega; omega; rfl]⟩
      ⟨2, fun k hk => by dsimp [B_seq]; split_ifs <;> [omega; omega; rfl]⟩
      (fun fin => by simpa [A_seq] using hA_val fin)
      (fun fin => by simpa [B_seq] using hB_val fin)
    have htsum2 : ∑' k : ℕ, A_seq k * B_seq k =
        x ^ 2 * y ^ 2 + (S_e e - x ^ 2) * (R_e e - y ^ 2) := by
      rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
        have hge2 : 2 ≤ k := by rw [Finset.mem_range] at hk; omega
        dsimp [A_seq]; split_ifs <;> [omega; omega; exact zero_mul _])]
      simp [Finset.sum_range_succ, A_seq, B_seq]
    rw [htsum2] at hmaj
    exact h5c.trans hmaj
  -- Pure algebraic lower bound on `H_e e - H(x, y)`
  have hH_gap : (53 / 100 : ℝ) * ((X_e e - x) + (Y_e e - y)) ≤
      H_e e - (x ^ 2 * y ^ 2 + (S_e e - x ^ 2) * (R_e e - y ^ 2)) := by
    have hident : H_e e - (x ^ 2 * y ^ 2 + (S_e e - x ^ 2) * (R_e e - y ^ 2)) =
        (X_e e - x) * ((X_e e + x) * (2 * Y_e e ^ 2 - R_e e)) +
        (Y_e e - y) * ((Y_e e + y) * (2 * x ^ 2 - S_e e)) := by
      unfold H_e; ring
    rw [hident]
    have h1 : (53 / 100 : ℝ) ≤ (X_e e + x) * (2 * Y_e e ^ 2 - R_e e) := by
      have hA : 2 * (688 / 1000 : ℝ) ≤ X_e e + x := by linarith only [hx_lo, hx_hi]
      have hB : 2 * (688 / 1000 : ℝ) ^ 2 - 556 / 1000 ≤ 2 * Y_e e ^ 2 - R_e e := by
        nlinarith only [hy_lo, hy_hi, hR_lt]
      nlinarith only [hA, hB]
    have h2 : (53 / 100 : ℝ) ≤ (Y_e e + y) * (2 * x ^ 2 - S_e e) := by
      have hA : 2 * (688 / 1000 : ℝ) ≤ Y_e e + y := by linarith only [hy_lo, hy_hi]
      have hB : 2 * (688 / 1000 : ℝ) ^ 2 - 556 / 1000 ≤ 2 * x ^ 2 - S_e e := by
        nlinarith only [hx_lo, hx_hi, hS_lt]
      nlinarith only [hA, hB]
    nlinarith only [h1, h2, hx_hi, hy_hi]
  have hHe_lt := cert.He_lt e he_mem
  have hsum_gap : (X_e e - x) + (Y_e e - y) < 163 / 100000 := by
    have hM_step : (Λ_cert * M_e e - 1) / 2 ≤ (Λ_cert * M - 1) / 2 := by
      nlinarith only [hΛ, hM_ge]
    linarith only [hM_step, hmaj_bound, hH_gap, hHe_lt]
  have hx_eq : x = f1 := by
    rcases le_total (X_e e - 2 / 1000) f1 with h | h
    · exact max_eq_left h
    · exfalso; have hx' : x = X_e e - 2 / 1000 := max_eq_right h
      linarith only [hsum_gap, hy_hi, hx']
  have hy_eq : y = g1 := by
    rcases le_total (Y_e e - 2 / 1000) g1 with h | h
    · exact max_eq_left h
    · exfalso; have hy' : y = Y_e e - 2 / 1000 := max_eq_right h
      linarith only [hsum_gap, hx_hi, hy']
  have hf1_gap : X_e e - f1 < 163 / 100000 := by linarith only [hsum_gap, hx_eq, hy_hi]
  have hg1_gap : Y_e e - g1 < 163 / 100000 := by linarith only [hsum_gap, hy_eq, hx_hi]
  have hf_W_norm : l2Norm (fun z => f z - W_cert z) < 565 / 10000 := by
    have hsq : l2Sq (fun z => f z - W_cert z) < (565 / 10000 : ℝ) ^ 2 := by
      nlinarith only [cert.half_LB_gt, hcap_f, hf1_gap, l2Sq_nonneg (fun z => f z - W_cert z)]
    unfold l2Norm
    calc Real.sqrt (l2Sq (fun z => f z - W_cert z))
        < Real.sqrt ((565 / 10000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (l2Sq_nonneg _) hsq
      _ = 565 / 10000 := Real.sqrt_sq (by norm_num)
  have hg_W_norm : l2Norm (fun z => g z - W_cert z) < 565 / 10000 := by
    have hsq : l2Sq (fun z => g z - W_cert z) < (565 / 10000 : ℝ) ^ 2 := by
      nlinarith only [cert.half_LB_gt, hcap_g, hg1_gap, l2Sq_nonneg (fun z => g z - W_cert z)]
    unfold l2Norm
    calc Real.sqrt (l2Sq (fun z => g z - W_cert z))
        < Real.sqrt ((565 / 10000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (l2Sq_nonneg _) hsq
      _ = 565 / 10000 := Real.sqrt_sq (by norm_num)
  -- Step 3: Radius bound `f, g` vanish outside `[-0.73, 0.73]`
  have hf1_ge : 688 / 1000 ≤ f1 := by linarith only [hx_lo, hx_eq]
  have hg1_ge : 688 / 1000 ≤ g1 := by linarith only [hy_lo, hy_eq]
  have htail_f : ∑' k : ℕ, cosCoeff Λ_cert f (k + 2) ^ 2 < 84 / 1000 := by
    have hsplit := hf_sum.tsum_eq_zero_add
    rw [hf_pars] at hsplit
    have hS : S_e e < 556 / 1000 := hS_lt
    change (Λ_cert * (1 + e) - 1) / 2 = f1 ^ 2 + ∑' k : ℕ, cosCoeff Λ_cert f (k + 2) ^ 2 at hsplit
    unfold S_e at hS
    nlinarith only [hsplit, hS, hf1_ge]
  have htail_g : ∑' k : ℕ, cosCoeff Λ_cert g (k + 2) ^ 2 < 84 / 1000 := by
    have hsplit := hg_sum.tsum_eq_zero_add
    rw [hg_pars] at hsplit
    have hR : R_e e < 556 / 1000 := hR_lt
    change (Λ_cert * (1 - e) - 1) / 2 = g1 ^ 2 + ∑' k : ℕ, cosCoeff Λ_cert g (k + 2) ^ 2 at hsplit
    unfold R_e at hR
    nlinarith only [hsplit, hR, hg1_ge]
  have hfgg_073 := conv3_at_073_lt cert hf hf2 hf_sd hfsupp hg hg2 hg_sd hgsupp hf1_ge hg1_ge htail_f htail_g
  have hgff_073 := conv3_at_073_lt cert hg hg2 hg_sd hgsupp hf hf2 hf_sd hfsupp hg1_ge hf1_ge htail_g htail_f
  have hM_min_gt : 34 / 100 < M * min ω (1 - ω) := by
    have hmin_ge : 475 / 1000 ≤ min ω (1 - ω) := le_min hω_lo (by linarith only [hω_hi])
    have hMe_lo : 723 / 1000 < M_e e := by unfold M_e; nlinarith only [he0, he_lt]
    nlinarith only [hmin_ge, hMe_lo, hM_ge]
  have hfg_bdd : BddAbove {z : ℝ | 0 ≤ z ∧ 0 < conv f g z} := by
    refine ⟨Λ_cert, fun z hz => ?_⟩
    by_contra hgt; push Not at hgt
    have h0 : conv f g z = 0 := by
      unfold conv; apply integral_eq_zero_of_ae
      refine Filter.Eventually.of_forall fun u => ?_
      change f u * g (z - u) = 0
      by_cases hu : Λ_cert / 2 ≤ |u|
      · rw [hfsupp u hu, zero_mul]
      · push Not at hu
        have htri : |z| ≤ |u| + |z - u| := by
          have := abs_add_le u (z - u); simpa [add_sub_cancel] using this
        rw [abs_of_nonneg hz.1] at htri
        rw [hgsupp (z - u) (by linarith only [hgt, hu, htri]), mul_zero]
    linarith only [h0, hz.2]
  have hgf_bdd : BddAbove {z : ℝ | 0 ≤ z ∧ 0 < conv g f z} := by
    rw [conv_comm g f]; exact hfg_bdd
  have hfgg_sd : IsSymmDecr (conv (conv f g) g) :=
    conv_isSymmDecr (fun z => integral_nonneg fun u => mul_nonneg (hf.2.1 u) (hg.2.1 (z - u)))
      (conv_isSymmDecr hf.2.1 hf_sd hf2 hf_bdd hg.2.1 hg_sd hg2 hg_bdd) hfg2 hfg_bdd
      hg.2.1 hg_sd hg2 hg_bdd
  have hgff_sd : IsSymmDecr (conv (conv g f) f) :=
    conv_isSymmDecr (fun z => integral_nonneg fun u => mul_nonneg (hg.2.1 u) (hf.2.1 (z - u)))
      (conv_isSymmDecr hg.2.1 hg_sd hg2 hg_bdd hf.2.1 hf_sd hf2 hf_bdd) hgf2 hgf_bdd
      hf.2.1 hf_sd hf2 hf_bdd
  have hf_073 : ∀ z, 73 / 100 < |z| → f z = 0 := by
    intro z hz
    have hle : conv (conv f g) g z ≤ conv (conv f g) g (73 / 100) := by
      have heq : conv (conv f g) g z = conv (conv f g) g |z| := by
        rcases le_or_gt 0 z with hz0 | hz0
        · rw [abs_of_nonneg hz0]
        · rw [abs_of_neg hz0, hfgg_sd.1 z]
      rw [heq]
      exact hfgg_sd.2 (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (abs_nonneg z)) hz.le
    have hlt_thresh : conv (conv f g) g z < M * (1 - ω) :=
      (hle.trans_lt hfgg_073).trans (by nlinarith only [hM_min_gt, hM_pos, min_le_right ω (1 - ω)])
    have hle0 : conv (conv f g) g z / M - (1 - ω) ≤ 0 := by
      have : conv (conv f g) g z / M ≤ 1 - ω := (div_le_iff₀ hM_pos).mpr (by linarith only [hlt_thresh])
      linarith only [this]
    rw [hEL_f z, max_eq_left hle0, mul_zero]
  have hg_073 : ∀ z, 73 / 100 < |z| → g z = 0 := by
    intro z hz
    have hle : conv (conv g f) f z ≤ conv (conv g f) f (73 / 100) := by
      have heq : conv (conv g f) f z = conv (conv g f) f |z| := by
        rcases le_or_gt 0 z with hz0 | hz0
        · rw [abs_of_nonneg hz0]
        · rw [abs_of_neg hz0, hgff_sd.1 z]
      rw [heq]
      exact hgff_sd.2 (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (abs_nonneg z)) hz.le
    have hlt_thresh : conv (conv g f) f z < M * ω :=
      (hle.trans_lt hgff_073).trans (by nlinarith only [hM_min_gt, hM_pos, min_le_left ω (1 - ω)])
    have hle0 : conv (conv g f) f z / M - ω ≤ 0 := by
      have : conv (conv g f) f z / M ≤ ω := (div_le_iff₀ hM_pos).mpr (by linarith only [hlt_thresh])
      linarith only [this]
    rw [hEL_g z, max_eq_left hle0, mul_zero]
  -- Support of `F = dilate (1/(1+e)) f` and `G = dilate (1/(1-e)) g` in `I = [-3/4, 3/4]`
  have hF_supp : ∀ z, z ∉ I → dilate (1 / (1 + e)) f z = 0 := by
    intro z hz
    unfold dilate
    have hgt : 3 / 4 < |z| := by
      unfold I at hz; rw [Set.mem_Icc, not_and_or] at hz
      rcases hz with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · push Not at h2; rw [abs_of_nonneg (by linarith only [h2])]; linarith only [h2]
    have harg : 73 / 100 < |1 / (1 + e) * z| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + e)), one_div, inv_mul_eq_div,
          lt_div_iff₀ hU_pos]
      nlinarith only [hgt, he_lt]
    rw [hf_073 _ harg, mul_zero]
  have hG_supp : ∀ z, z ∉ I → dilate (1 / (1 - e)) g z = 0 := by
    intro z hz
    unfold dilate
    have hgt : 3 / 4 < |z| := by
      unfold I at hz; rw [Set.mem_Icc, not_and_or] at hz
      rcases hz with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · push Not at h2; rw [abs_of_nonneg (by linarith only [h2])]; linarith only [h2]
    have harg : 73 / 100 < |1 / (1 - e) * z| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 - e)), one_div, inv_mul_eq_div,
          lt_div_iff₀ hV_pos]
      nlinarith only [hgt, he0]
    rw [hg_073 _ harg, mul_zero]
  -- Step 4: Distance `‖F - v‖ < 0.09` and `‖G - v‖ < 0.09`
  have hF_dist := dist_dilate_lt_009 cert hf2
    (show 1 + e ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ) from ⟨by linarith only [he0], by linarith only [he_lt]⟩)
    hf_W_norm
  have hG_dist := dist_dilate_lt_009 cert hg2
    (show 1 - e ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ) from ⟨by linarith only [he_lt], by linarith only [he0]⟩)
    hg_W_norm
  exact ⟨hf_073, hg_073, hF_supp, hG_supp, hF_dist, hG_dist⟩

/-- **Lemma 9 (`lem:local`, Case (i): minimizing pair)**:
For a symmetric decreasing minimizing pair `(f, g)` normalized with `U = 1 + e`, `V = 1 - e`
(`e ≥ 0`) equal to its continuous EL version, `e < 1/40`, `f, g` vanish outside `[-0.73, 0.73]`,
`F = S_{1/U} f` and `G = S_{1/V} g` are supported in `I`, and `‖F - v‖, ‖G - v‖ < 0.09`. -/
theorem lemma9_local_pair (cert : TrialCertificate) (cover : ImbalanceBoxCover)
    {f g : ℝ → ℝ} {e : ℝ} (he0 : 0 ≤ e)
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecr g)
    (hU : l2Sq f = 1 + e) (hV : l2Sq g = 1 - e)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g')
    (hEL_f : ∀ x, f x = ((1 + e) / omega_e e) * max 0 (conv (conv f g) g x / l2Sq (conv f g) - (1 - omega_e e)))
    (hEL_g : ∀ x, g x = ((1 - e) / (1 - omega_e e)) * max 0 (conv (conv g f) f x / l2Sq (conv f g) - omega_e e)) :
    e < 1 / 40 ∧
    (∀ x, 73 / 100 < |x| → f x = 0) ∧
    (∀ x, 73 / 100 < |x| → g x = 0) ∧
    (∀ x, x ∉ I → dilate (1 / (1 + e)) f x = 0) ∧
    (∀ x, x ∉ I → dilate (1 / (1 - e)) g x = 0) ∧
    l2Norm (fun x => dilate (1 / (1 + e)) f x - cert.v x) < 9 / 100 ∧
    l2Norm (fun x => dilate (1 / (1 - e)) g x - cert.v x) < 9 / 100 := by
  have himb := lemma8_imbalance cert cover hf hf2 hf_sd hg hg2 hg_sd hmin
  rw [hU, hV, max_eq_left (by linarith : 1 - e ≤ 1 + e), min_eq_right (by linarith : 1 - e ≤ 1 + e)] at himb
  have h1me_pos : 0 < 1 - e := by
    have := l2Sq_pos_of_isDensity hg hg2; linarith
  have he_lt : e < 1 / 40 := by
    have := (div_lt_iff₀ h1me_pos).mp himb; linarith
  -- Show `M ≥ M_e e` by comparing `Phi f g ≤ Phi v v = 1 / (2 J(v)²)`
  have hM_ge : M_e e ≤ l2Sq (conv f g) := by
    have hphi_le := hmin cert.v cert.v cert.v_density cert.v_l2 cert.v_density cert.v_l2
    rw [Phi_self, cert.v_l2Sq, div_one] at hphi_le
    unfold Phi at hphi_le
    rw [hU, hV] at hphi_le
    set M := l2Sq (conv f g)
    have hM_pos : 0 < M := l2Sq_conv_pos_of_isDensity hf hg hg2
    have hJv_pos : 0 < J cert.v := by linarith [cert.Jv_gt]
    have h1pe_pos : 0 < 1 + e := by linarith
    have hinv_sum : ((1 + e)⁻¹ ^ 2 + (1 - e)⁻¹ ^ 2) = 2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2 := by
      field_simp [h1pe_pos.ne', h1me_pos.ne', (show 1 - e ^ 2 ≠ 0 by nlinarith)]
      ring
    rw [hinv_sum] at hphi_le
    have hden1 : 0 < M ^ 2 * (2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2) := by
      have : 0 < 1 - e ^ 2 := by nlinarith
      positivity
    have hden2 : 0 < 2 * J cert.v ^ 2 := by positivity
    rw [one_div_le_one_div hden1 hden2] at hphi_le
    have hM2 : J cert.v ^ 2 * (1 - e ^ 2) ^ 2 / (1 + e ^ 2) ≤ M ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1me2_pos : 0 < (1 - e ^ 2) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hphi_le h1me2_pos.le
      have hsimp : M ^ 2 * (2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2) * (1 - e ^ 2) ^ 2 =
          2 * M ^ 2 * (1 + e ^ 2) := by
        have hne : 1 - e ^ 2 ≠ 0 := by nlinarith
        field_simp [hne]
      linarith
    have hMe_sq : M_e e ^ 2 ≤ J cert.v ^ 2 * (1 - e ^ 2) ^ 2 / (1 + e ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      unfold M_e
      have hJ : (72388 / 100000 : ℝ) < J cert.v := cert.Jv_gt
      have hJ2 : (72388 / 100000 : ℝ) ^ 2 ≤ J cert.v ^ 2 := by nlinarith
      have hpoly : (1 - 3 / 2 * e ^ 2) ^ 2 * (1 + e ^ 2) ≤ (1 - e ^ 2) ^ 2 := by
        have hdiff : (1 - e ^ 2) ^ 2 - (1 - 3 / 2 * e ^ 2) ^ 2 * (1 + e ^ 2) =
            e ^ 4 * (7 / 4 - 9 / 4 * e ^ 2) := by ring
        have hpos : 0 ≤ e ^ 4 * (7 / 4 - 9 / 4 * e ^ 2) := by
          have : e ^ 2 ≤ 1 / 1600 := by nlinarith
          have : 0 ≤ e ^ 4 := by positivity
          nlinarith
        linarith
      nlinarith
    have hMe_pos : 0 ≤ M_e e := by unfold M_e; nlinarith
    nlinarith
  exact ⟨he_lt, lemma9_core cert he0 he_lt hf hf2 hf_sd hg hg2 hg_sd hU hV hM_ge hEL_f hEL_g⟩

/-- **Lemma 9 (`lem:local`, Case (ii): i.i.d. maximizer)**:
For a symmetric decreasing unit-norm i.i.d. maximizer `u` of `J` equal to its continuous EL
version, `u` vanishes outside `[-0.73, 0.73]` (hence supported in `I`) and `‖u - v‖ < 0.09`. -/
theorem lemma9_local_iid (cert : TrialCertificate)
    {u : ℝ → ℝ}
    (hu : IsDensity u) (hu2 : HasFiniteL2 u) (hu_sd : IsSymmDecr u) (hu_norm : l2Sq u = 1)
    (hmax : ∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u)
    (hEL : ∀ x, u x = max 0 (2 * tripleConv u x / J u - 1)) :
    (∀ x, 73 / 100 < |x| → u x = 0) ∧
    (∀ x, x ∉ I → u x = 0) ∧
    l2Norm (fun x => u x - cert.v x) < 9 / 100 := by
  have hM_ge : M_e 0 ≤ l2Sq (conv u u) := by
    have h1 := hmax cert.v cert.v_density cert.v_l2 (by rw [cert.v_l2Sq]; norm_num)
    rw [cert.v_l2Sq, div_one] at h1
    unfold M_e
    have hJ : (72388 / 100000 : ℝ) < J cert.v := cert.Jv_gt
    change (72388 / 100000) * (1 - 3 / 2 * 0 ^ 2) ≤ J u
    linarith
  have hEL_0 : ∀ x, u x = ((1 + 0) / omega_e 0) * max 0 (conv (conv u u) u x / l2Sq (conv u u) - (1 - omega_e 0)) := by
    intro x
    have hω0 : omega_e 0 = 1 / 2 := by unfold omega_e; norm_num
    rw [hω0]
    have h1 : (1 + (0 : ℝ)) / (1 / 2) = 2 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2, hEL x]
    change max 0 (2 * conv (conv u u) u x / l2Sq (conv u u) - 1) =
      2 * max 0 (conv (conv u u) u x / l2Sq (conv u u) - 1 / 2)
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
    congr 1; ring
  have hEL_0' : ∀ x, u x = ((1 - 0) / (1 - omega_e 0)) * max 0 (conv (conv u u) u x / l2Sq (conv u u) - omega_e 0) := by
    intro x
    have hω0 : omega_e 0 = 1 / 2 := by unfold omega_e; norm_num
    rw [hω0]
    have h1 : (1 - (0 : ℝ)) / (1 - 1 / 2) = 2 := by norm_num
    rw [h1, hEL x]
    change max 0 (2 * conv (conv u u) u x / l2Sq (conv u u) - 1) =
      2 * max 0 (conv (conv u u) u x / l2Sq (conv u u) - 1 / 2)
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
    congr 1; ring
  have hcore := lemma9_core cert le_rfl (by norm_num : (0 : ℝ) < 1 / 40)
    hu hu2 hu_sd hu hu2 hu_sd (by linarith) (by linarith) hM_ge hEL_0 hEL_0'
  have hdil1 : dilate (1 / (1 + 0)) u = u := by
    ext x; unfold dilate; simp
  rw [hdil1] at hcore
  exact ⟨hcore.1, hcore.2.2.1, hcore.2.2.2.2.1⟩

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
