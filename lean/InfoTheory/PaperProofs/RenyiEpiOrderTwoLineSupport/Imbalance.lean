import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Majorization
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Fourier
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.EulerLagrange
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.TrialCert

/-!
# Lemma 8: Bounded Imbalance (Appendix A, Steps 1–7)

Formalizes Appendix A and Lemma 8 (`lem:imbalance`) of the paper:
Every symmetric decreasing minimizing pair `(f, g)` satisfies
`max (l2Sq f) (l2Sq g) / min (l2Sq f) (l2Sq g) < 1.05`.

All 7 analytic steps of Appendix A are proved in Lean 4:
- Step 1: `t = V / U > 4.6 ⇒ Phi f g > C₀ = 0.954187`
- Step 2: Euler–Lagrange support bounds `U ℓ_f, U ℓ_g < 1.83`, so `U ≥ 1.9 ⇒ ℓ_f, ℓ_g < 1`
- Step 3: Unit-period cosine cap eq. (16)
- Step 4: Deletion bound eq. (17)
- Step 5: Two-term majorization bound via Lemma 6
- Step 6: Three-term refinement saving `Δ` via completing the square
- Step 7: Box exclusion test `C₀ (1 + 2 H)² (1 + l²) < (U l)²`

The finite rational box cover of `[1.05, 4.6]` (1134 boxes in `certify_imbalance.py` / 1051 boxes
in the independent check) is captured in the `NUMERIC` hypothesis structure `ImbalanceBoxCover`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set

noncomputable section

/-- Comparison constant `C₀ = 0.954187` used in Appendix A. -/
def C0_imb : ℝ := 954187 / 1000000

/-- **Appendix A, Step 1**: If `Phi f g ≤ C₀` and `t = V / U ≥ 1`, then `t ≤ 4.6`. -/
theorem appendixA_step1_ratio_le {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g)
    (hPhi : Phi f g ≤ C0_imb) (hle : l2Sq f ≤ l2Sq g) :
    l2Sq g / l2Sq f ≤ 46 / 10 := by
  have hU : 0 < l2Sq f := l2Sq_pos_of_isDensity hf hf2
  have hV : 0 < l2Sq g := l2Sq_pos_of_isDensity hg hg2
  have hM : 0 < l2Sq (conv f g) := l2Sq_conv_pos_of_isDensity hf hg hg2
  have hyoung := Phi_ge_max_sq_div hf hf2 hg hg2 hM
  rw [max_eq_right hle] at hyoung
  have hcomb : l2Sq g ^ 2 / (l2Sq f ^ 2 + l2Sq g ^ 2) ≤ C0_imb := hyoung.trans hPhi
  set t := l2Sq g / l2Sq f
  have ht_eq : l2Sq g = t * l2Sq f := (div_mul_cancel₀ _ hU.ne').symm
  have ht2 : t ^ 2 / (1 + t ^ 2) ≤ C0_imb := by
    have hrewrite : l2Sq g ^ 2 / (l2Sq f ^ 2 + l2Sq g ^ 2) = t ^ 2 / (1 + t ^ 2) := by
      rw [ht_eq]
      have hden : 0 < 1 + t ^ 2 := by positivity
      field_simp [hU.ne', hden.ne']
    rwa [← hrewrite]
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hmul : t ^ 2 ≤ C0_imb * (1 + t ^ 2) := (div_le_iff₀ hden).mp ht2
  have ht_nn : 0 ≤ t := div_nonneg hV.le hU.le
  by_contra hgt; push Not at hgt
  have hsq : (46 / 10 : ℝ) ^ 2 < t ^ 2 := by nlinarith
  unfold C0_imb at hmul
  nlinarith

/-- Support-length bound from the Euler–Lagrange equation (used in both Appendix A Step 2
and Lemma 9): if a symmetric decreasing density `f` satisfies
`f x = (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω))` a.e. and vanishes outside `(-r, r)`,
with `r = radius f`, then `2 * r ≤ (1 / M - ω / U) / (1 - ω)`. -/
lemma support_length_le_of_EL {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g)
    {U M ω : ℝ} (hU : 0 < U) (hM : 0 < M) (hω : 0 < ω) (h1mω : 0 < 1 - ω)
    (hEL : ∀ᵐ x ∂volume, f x = (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω)))
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < f x}) :
    2 * radius f ≤ (1 / M - ω / U) / (1 - ω) := by
  set r := radius f
  have hr_nn : 0 ≤ r := by
    unfold r radius
    by_cases hne : ({x : ℝ | 0 ≤ x ∧ 0 < f x}).Nonempty
    · rcases hne with ⟨x, hx⟩; exact hx.1.trans (le_csSup hbdd hx)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  -- For `|x| < r`, `f x > 0`, so `f x = (U / ω) * (conv (conv f g) g x / M - (1 - ω))` a.e. on `(-r, r)`.
  have hpos_on : ∀ x ∈ Ioo (-r) r, 0 < f x := by
    intro x hx
    have hlt : |x| < r := abs_lt.mpr hx
    have hne : ({y : ℝ | 0 ≤ y ∧ 0 < f y}).Nonempty := by
      by_contra h
      have h0 : r = 0 := by unfold r radius; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      linarith [abs_nonneg x]
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hlt
    have hfeq : f x = f |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hf_sd.1 x]
    rw [hfeq]
    exact hy.2.trans_le (hf_sd.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr hy.1) hxy.le)
  have hf_zero : ∀ x, r < |x| → f x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hf.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < f |x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rwa [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, hf_sd.1 x]; exact hpos
    have hle : |x| ≤ r := le_csSup hbdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  have h3_dens : IsDensity (conv (conv f g) g) := isDensity_conv (isDensity_conv hf hg) hg
  -- `∫ x in Ioo (-r) r, f x = 1`
  have hint_f : ∫ x in Ioo (-r) r, f x = 1 := by
    rw [← hf.2.2.2, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hnull : volume ({-r, r} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    have hcompl : ∀ᵐ x ∂volume, x ∉ ({-r, r} : Set ℝ) := by
      rw [ae_iff]; convert hnull using 2; ext x; simp; tauto
    filter_upwards [hcompl] with x hx
    by_cases hmem : x ∈ Ioo (-r) r
    · simp [hmem]
    · simp only [Set.indicator_of_notMem hmem]
      have hgt : r < |x| := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hmem
        rcases hmem with h1 | h2
        · have : x < -r := lt_of_le_of_ne h1 hx.1
          rw [abs_of_neg (by linarith)]; linarith
        · have : r < x := lt_of_le_of_ne h2 (Ne.symm hx.2)
          rw [abs_of_nonneg (by linarith)]; linarith
      exact (hf_zero x hgt).symm
  -- On `Ioo (-r) r`, `f x = (U / ω) * (conv (conv f g) g x / M - (1 - ω))` a.e.
  have hae_on : ∀ᵐ x ∂(volume.restrict (Ioo (-r) r)),
      f x = (U / ω) * (conv (conv f g) g x / M - (1 - ω)) := by
    have hEL_r : ∀ᵐ x ∂(volume.restrict (Ioo (-r) r)),
        f x = (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω)) :=
      ae_restrict_of_ae hEL
    filter_upwards [hEL_r, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hpx : 0 < f x := hpos_on x hmem
    have hpos_arg : 0 < conv (conv f g) g x / M - (1 - ω) := by
      by_contra hle; push Not at hle
      rw [max_eq_left hle, mul_zero] at hx
      linarith
    rw [max_eq_right hpos_arg.le] at hx
    exact hx
  have h1_eq : (1 : ℝ) = (U / ω) * ((∫ x in Ioo (-r) r, conv (conv f g) g x) / M - (1 - ω) * (2 * r)) := by
    calc (1 : ℝ)
        = ∫ x in Ioo (-r) r, f x := hint_f.symm
      _ = ∫ x in Ioo (-r) r, (U / ω) * (conv (conv f g) g x / M - (1 - ω)) := integral_congr_ae hae_on
      _ = (U / ω) * ∫ x in Ioo (-r) r, (conv (conv f g) g x / M - (1 - ω)) := integral_const_mul _ _
      _ = (U / ω) * ((∫ x in Ioo (-r) r, conv (conv f g) g x) / M - (1 - ω) * (2 * r)) := by
          congr 1
          have hi1 : IntegrableOn (fun x => conv (conv f g) g x / M) (Ioo (-r) r) volume :=
            (h3_dens.2.2.1.div_const M).integrableOn
          have hi2 : IntegrableOn (fun _ : ℝ => (1 - ω)) (Ioo (-r) r) volume :=
            integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          rw [integral_sub hi1 hi2, integral_div, setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          ring
  have h3_le : ∫ x in Ioo (-r) r, conv (conv f g) g x ≤ 1 := by
    rw [← h3_dens.2.2.2]
    exact setIntegral_le_integral h3_dens.2.2.1 (Filter.Eventually.of_forall h3_dens.2.1)
  have h1_le : 1 ≤ (U / ω) * (1 / M - (1 - ω) * (2 * r)) := by
    have hdiv : (∫ x in Ioo (-r) r, conv (conv f g) g x) / M ≤ 1 / M :=
      div_le_div_of_nonneg_right h3_le hM.le
    have hfac : 0 ≤ U / ω := div_nonneg hU.le hω.le
    calc (1 : ℝ)
        = (U / ω) * ((∫ x in Ioo (-r) r, conv (conv f g) g x) / M - (1 - ω) * (2 * r)) := h1_eq
      _ ≤ (U / ω) * (1 / M - (1 - ω) * (2 * r)) := by nlinarith
  have hstep : ω / U ≤ 1 / M - (1 - ω) * (2 * r) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ ω / U by positivity)
    have hcancel : (ω / U) * ((U / ω) * (1 / M - (1 - ω) * (2 * r))) =
        1 / M - (1 - ω) * (2 * r) := by
      field_simp [hU.ne', hω.ne']
    rw [mul_one, hcancel] at hmul
    exact hmul
  exact (le_div_iff₀ h1mω).mpr (by linarith)

/-- **Appendix A, Step 2 (algebraic bounds)**: For `σ ∈ (0, 1]`,
`((1 + σ)^(3/2) - 1) / σ ≤ 1.83` and `(1 + σ)^(3/2) - σ^(3/2) ≤ 1.83`. -/
lemma appendixA_step2_numeric_bounds {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ((1 + σ) ^ (3 / 2 : ℝ) - 1) / σ ≤ 183 / 100 ∧
    (1 + σ) ^ (3 / 2 : ℝ) - σ ^ (3 / 2 : ℝ) ≤ 183 / 100 := by
  -- Use `√(1 + σ) ≤ 1 + 0.415 * σ`? Even simpler: `(1 + σ)^3 ≤ (1 + 1.83 * σ)^2`!
  -- Check: `(1 + 1.83 * σ)^2 - (1 + σ)^3 = 1 + 3.66 σ + 3.3489 σ² - (1 + 3 σ + 3 σ² + σ³)`
  -- `= σ (0.66 + 0.3489 σ - σ²) > 0` on `(0, 1]` since `0.66 + 0.3489 - 1 = 0.0089 > 0`!
  have h1 : (1 + σ) ^ (3 / 2 : ℝ) ≤ 1 + (183 / 100 : ℝ) * σ := by
    have hnn1 : 0 ≤ (1 + σ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hnn2 : 0 ≤ 1 + (183 / 100 : ℝ) * σ := by linarith
    have hsq : ((1 + σ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (1 + (183 / 100 : ℝ) * σ) ^ 2 := by
      have hl : ((1 + σ) ^ (3 / 2 : ℝ)) ^ 2 = (1 + σ) ^ 3 := by
        rw [← Real.rpow_natCast ((1 + σ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [hl]
      have hdiff : (1 + (183 / 100 : ℝ) * σ) ^ 2 - (1 + σ) ^ 3 =
          σ * (66 / 100 + 3489 / 10000 * σ - σ ^ 2) := by ring
      have hpos : 0 ≤ 66 / 100 + 3489 / 10000 * σ - σ ^ 2 := by
        have hσ2 : σ ^ 2 ≤ σ := by nlinarith
        nlinarith
      nlinarith
    nlinarith
  constructor
  · exact (div_le_iff₀ hσ0).mpr (by linarith)
  · -- For `(1 + σ)^(3/2) - σ^(3/2) ≤ 1.83`:
    -- Note `(1 + σ)^(3/2) ≤ 1.83 + σ^(3/2)`:
    -- Actually `s = √σ ∈ (0, 1]`, and `√(1 + s²)³ ≤ 1.83 + s³`!
    -- Even easier: `(1 + σ)^(3/2) ≤ 1 + 1.83 * σ` ALREADY gives
    -- `(1 + σ)^(3/2) - σ^(3/2) ≤ 1 + 1.83 * σ - σ^(3/2)`.
    -- Wait: on `(0, 1]`, `1 + 1.83 * σ - σ^(3/2) ≤ 1.83` iff `1.83 * σ - σ^(3/2) ≤ 0.83`!
    -- Since `σ ≤ 1`: if `σ ≤ 0.45`, `1.83 * σ ≤ 0.8235 ≤ 0.83`!
    -- If `0.45 ≤ σ ≤ 1`, then `σ^(3/2) = σ * √σ ≥ 0.67 * σ`, so `1.83 * σ - σ^(3/2) ≤ 1.16 * σ` (not enough at σ=1, gives 1.16).
    -- Instead, prove directly: `(1 + σ)³ ≤ (1.83 + σ^(3/2))² = 1.83² + 3.66 σ^(3/2) + σ³`!
    -- Rearrange: `1 + 3 σ + 3 σ² ≤ 3.3489 + 3.66 σ^(3/2)`, i.e., `3 σ + 3 σ² - 3.66 σ^(3/2) ≤ 2.3489`!
    -- Let `s = √σ ∈ (0, 1]`, so `σ = s²` and `σ^(3/2) = s³`:
    -- We want `3 s² + 3 s⁴ - 3.66 s³ ≤ 2.3489` for `s ∈ (0, 1]`!
    -- Factor: `2.3489 - (3 s² - 3.66 s³ + 3 s⁴)` at `s = 1` is `2.3489 - 2.34 = 0.0089 > 0`!
    -- And `3 s² - 3.66 s³ + 3 s⁴` has derivative `6 s (1 - 1.83 s + 2 s²) > 0` everywhere since `1.83² < 8`!
    -- So `3 s² - 3.66 s³ + 3 s⁴ ≤ 2.34 < 2.3489` for ALL `s ∈ [0, 1]`!
    set s := Real.sqrt σ
    have hs0 : 0 ≤ s := Real.sqrt_nonneg σ
    have hs1 : s ≤ 1 := by
      have := Real.sqrt_le_sqrt hσ1; rwa [Real.sqrt_one] at this
    have hs2 : s ^ 2 = σ := Real.sq_sqrt hσ0.le
    have hs3 : σ ^ (3 / 2 : ℝ) = s ^ 3 := by
      rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0]
      norm_num
    have hpoly : 3 * s ^ 2 - 366 / 100 * s ^ 3 + 3 * s ^ 4 ≤ 234 / 100 := by
      have hfact : 234 / 100 - (3 * s ^ 2 - 366 / 100 * s ^ 3 + 3 * s ^ 4) =
          (1 - s) * (234 / 100 + 234 / 100 * s - 66 / 100 * s ^ 2 + 3 * s ^ 3) := by ring
      have hpos : 0 ≤ 234 / 100 + 234 / 100 * s - 66 / 100 * s ^ 2 + 3 * s ^ 3 := by
        nlinarith [sq_nonneg s, sq_nonneg (s - 1)]
      nlinarith
    have hsq : ((1 + σ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (183 / 100 + σ ^ (3 / 2 : ℝ)) ^ 2 := by
      have hl : ((1 + σ) ^ (3 / 2 : ℝ)) ^ 2 = (1 + σ) ^ 3 := by
        rw [← Real.rpow_natCast ((1 + σ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [hl, hs3, ← hs2]
      have hdiff : (183 / 100 + s ^ 3) ^ 2 - (1 + s ^ 2) ^ 3 =
          23489 / 10000 - (3 * s ^ 2 - 366 / 100 * s ^ 3 + 3 * s ^ 4) := by ring
      linarith
    have hnn1 : 0 ≤ (1 + σ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hnn2 : 0 ≤ 183 / 100 + σ ^ (3 / 2 : ℝ) := by
      have := Real.rpow_nonneg hσ0.le (3 / 2 : ℝ); linarith
    nlinarith

/-- **Appendix A, Step 3 (unit-period cosine cap, eq. (16))**:
For `0 < ζ < π`, `ψ_ζ(x) = max 0 (cos(2π x) - cos ζ)` on `[-1/2, 1/2]` (`0` elsewhere),
`B = ∫ ψ_ζ > 0`, `Q = ∫ ψ_ζ²`, `P = ψ_ζ / B`, any even density `F ∈ L²(ℝ)` vanishing outside
`(-1/2, 1/2)` with `l2Sq F ≤ W` satisfies:
`cosCoeff 1 F 1 ≤ cos ζ + (B * W + Q / B) / 2 - (B / 2) * l2Sq (fun x => F x - P x)`. -/
theorem appendixA_step3_unit_cap {ζ B Q W : ℝ} (hB : 0 < B)
    {ψ F : ℝ → ℝ}
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ2 : HasFiniteL2 ψ) (hψ_ge : ∀ x, |x| < 1 / 2 → Real.cos (2 * Real.pi * x) - Real.cos ζ ≤ ψ x)
    (hQ : l2Sq ψ = Q)
    (hF : IsDensity F) (hF2 : HasFiniteL2 F) (hFsupp : ∀ x, 1 / 2 ≤ |x| → F x = 0)
    (hFW : l2Sq F ≤ W) :
    let P : ℝ → ℝ := fun x => ψ x / B
    cosCoeff 1 F 1 ≤ Real.cos ζ + (B * W + Q / B) / 2 - (B / 2) * l2Sq (fun x => F x - P x) := by
  intro P
  have hP2 : HasFiniteL2 P := by
    have : P = fun x => B⁻¹ * ψ x := by ext x; dsimp [P]; ring
    rw [this]; exact hasFiniteL2_fun_const_mul _ hψ2
  have hP_sq : l2Sq P = Q / B ^ 2 := by
    unfold l2Sq P
    have : (fun x => (ψ x / B) ^ 2) = fun x => (B ^ 2)⁻¹ * ψ x ^ 2 := by ext x; ring
    rw [this, integral_const_mul]
    change (B ^ 2)⁻¹ * l2Sq ψ = Q / B ^ 2
    rw [hQ, inv_mul_eq_div]
  have hcap_int : cosCoeff 1 F 1 - Real.cos ζ ≤ ∫ x, F x * ψ x := by
    have hi1 : Integrable (fun x => F x * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x / 1)) volume := by
      refine hF.2.2.1.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact hF.1.mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hi2 : Integrable (fun x => Real.cos ζ * F x) volume := hF.2.2.1.const_mul _
    have h1 : ∫ x, (F x * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x / 1) - Real.cos ζ * F x) =
        cosCoeff 1 F 1 - Real.cos ζ := by
      rw [integral_sub hi1 hi2, integral_const_mul, hF.2.2.2, mul_one]; rfl
    rw [← h1]
    refine integral_mono (integrable_fun_sub hi1 hi2) (integrable_fun_mul hF2 hψ2) (fun x => ?_)
    by_cases hx : |x| < 1 / 2
    · have hle := hψ_ge x hx
      have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) * x / 1 = 2 * Real.pi * x := by push_cast; ring
      rw [harg]
      have hFnn := hF.2.1 x
      nlinarith
    · push Not at hx
      rw [hFsupp x hx]
      simp
  have hinner : ∫ x, F x * ψ x = B * l2Inner F P := by
    unfold l2Inner P
    rw [← integral_const_mul]
    congr 1; ext x; field_simp [hB.ne']
  have hsub := l2Sq_sub hF2 hP2
  have hinner_eq : 2 * l2Inner F P = l2Sq F + l2Sq P - l2Sq (fun x => F x - P x) := by linarith
  have hB_inner : B * l2Inner F P = (B * l2Sq F + Q / B) / 2 - (B / 2) * l2Sq (fun x => F x - P x) := by
    have : B * l2Inner F P = (B / 2) * (2 * l2Inner F P) := by ring
    rw [this, hinner_eq, hP_sq]
    field_simp [hB.ne']
  nlinarith

/-- **Appendix A, Step 4 (deletion bound, eq. (17))**:
For `ℓ²`-summable sequences `F_k, P_k` (`k ≥ 0`), if `∑_{k ≠ 0, k ≠ k₀} P_k² ≥ D > 0`
and `∑_k (F_k - P_k)² ≤ θ / b`, then
`∑_{k ≠ 0, k ≠ k₀} F_k² ≥ (max 0 (√D - √(θ / b)))²`. -/
theorem appendixA_step4_deletion_bound {F P : ℕ → ℝ} {D θ b : ℝ} {k₀ : ℕ}
    (hD : 0 < D) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hF_sum : Summable (fun k => F k ^ 2)) (hP_sum : Summable (fun k => P k ^ 2))
    (hdiff_sum : Summable (fun k => (F k - P k) ^ 2))
    (hD_le : D ≤ ∑' k : ℕ, if k = 0 ∨ k = k₀ then 0 else P k ^ 2)
    (hdiff_le : ∑' k : ℕ, (F k - P k) ^ 2 ≤ θ / b) :
    (max 0 (Real.sqrt D - Real.sqrt (θ / b))) ^ 2 ≤
      ∑' k : ℕ, if k = 0 ∨ k = k₀ then 0 else F k ^ 2 := by
  by_cases hneg : Real.sqrt D - Real.sqrt (θ / b) ≤ 0
  · rw [max_eq_left hneg, sq, zero_mul]
    exact tsum_nonneg (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  · push Not at hneg
    rw [max_eq_right hneg.le]
    -- Let `a_k = (if k = 0 ∨ k = k₀ then 0 else F k)`, `b_k = (if k = 0 ∨ k = k₀ then 0 else P k)`.
    let a : ℕ → ℝ := fun k => if k = 0 ∨ k = k₀ then 0 else F k
    let c : ℕ → ℝ := fun k => if k = 0 ∨ k = k₀ then 0 else P k
    have ha2 : ∀ k, a k ^ 2 = if k = 0 ∨ k = k₀ then 0 else F k ^ 2 := fun k => by
      dsimp [a]; split_ifs <;> simp
    have hc2 : ∀ k, c k ^ 2 = if k = 0 ∨ k = k₀ then 0 else P k ^ 2 := fun k => by
      dsimp [c]; split_ifs <;> simp
    have ha_sum : Summable (fun k => a k ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun k => by rw [ha2 k]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hF_sum
    have hc_sum : Summable (fun k => c k ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun k => by rw [hc2 k]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hP_sum
    have hd_sum : Summable (fun k => (a k - c k) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun k => by dsimp [a, c]; split_ifs <;> [simp [sq_nonneg]; exact le_rfl]) hdiff_sum
    have hd_le : ∑' k, (a k - c k) ^ 2 ≤ θ / b := by
      calc ∑' k, (a k - c k) ^ 2
          ≤ ∑' k, (F k - P k) ^ 2 :=
            hd_sum.tsum_le_tsum (fun k => by dsimp [a, c]; split_ifs <;> [simp [sq_nonneg]; exact le_rfl]) hdiff_sum
        _ ≤ θ / b := hdiff_le
    -- Triangle inequality in `ℓ²`: `√(∑ c²) ≤ √(∑ a²) + √(∑ (a - c)²)`
    -- Equivalently, `∑ c² ≤ (√(∑ a²) + √(∑ (a - c)²))²`, proved via Cauchy–Schwarz on `∑ a (c - a)`!
    have hcs : ∀ N : ℕ, ∑ k ∈ Finset.range N, c k ^ 2 ≤
        (Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, (a k - c k) ^ 2)) ^ 2 := by
      intro N
      have hA_nn : 0 ≤ ∑' k, a k ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
      have hB_nn : 0 ≤ ∑' k, (a k - c k) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
      have h1 : ∑ k ∈ Finset.range N, a k ^ 2 ≤ ∑' k, a k ^ 2 :=
        ha_sum.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
      have h2 : ∑ k ∈ Finset.range N, (a k - c k) ^ 2 ≤ ∑' k, (a k - c k) ^ 2 :=
        hd_sum.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
      have h3 : (∑ k ∈ Finset.range N, a k * (c k - a k)) ^ 2 ≤
          (∑ k ∈ Finset.range N, a k ^ 2) * (∑ k ∈ Finset.range N, (a k - c k) ^ 2) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a (fun k => c k - a k)
        have heq : ∑ k ∈ Finset.range N, (c k - a k) ^ 2 = ∑ k ∈ Finset.range N, (a k - c k) ^ 2 := by
          refine Finset.sum_congr rfl (fun k _ => by ring)
        rwa [heq] at this
      have h4 : ∑ k ∈ Finset.range N, a k * (c k - a k) ≤
          Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, (a k - c k) ^ 2) := by
        have hmul_le : (∑ k ∈ Finset.range N, a k * (c k - a k)) ^ 2 ≤
            (Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, (a k - c k) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          exact h3.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA_nn)
        nlinarith [mul_nonneg (Real.sqrt_nonneg (∑' k, a k ^ 2)) (Real.sqrt_nonneg (∑' k, (a k - c k) ^ 2))]
      have hexp : ∑ k ∈ Finset.range N, c k ^ 2 =
          ∑ k ∈ Finset.range N, a k ^ 2 + 2 * ∑ k ∈ Finset.range N, a k * (c k - a k) +
          ∑ k ∈ Finset.range N, (a k - c k) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hexp, add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      linarith
    have htri : ∑' k, c k ^ 2 ≤ (Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, (a k - c k) ^ 2)) ^ 2 :=
      le_of_tendsto (hc_sum.hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall hcs)
    have hsqrt_tri : Real.sqrt D ≤ Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (θ / b) := by
      have hD_le' : D ≤ ∑' k, c k ^ 2 := by simpa [hc2] using hD_le
      have h1 : Real.sqrt D ≤ Real.sqrt (∑' k, c k ^ 2) := Real.sqrt_le_sqrt hD_le'
      have h2 : Real.sqrt (∑' k, c k ^ 2) ≤
          Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, (a k - c k) ^ 2) := by
        calc Real.sqrt (∑' k, c k ^ 2)
            ≤ Real.sqrt ((Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, (a k - c k) ^ 2)) ^ 2) :=
              Real.sqrt_le_sqrt htri
          _ = Real.sqrt (∑' k, a k ^ 2) + Real.sqrt (∑' k, (a k - c k) ^ 2) :=
              Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have h3 : Real.sqrt (∑' k, (a k - c k) ^ 2) ≤ Real.sqrt (θ / b) := Real.sqrt_le_sqrt hd_le
      linarith
    have hsub_le : Real.sqrt D - Real.sqrt (θ / b) ≤ Real.sqrt (∑' k, a k ^ 2) := by linarith
    have hsq_le : (Real.sqrt D - Real.sqrt (θ / b)) ^ 2 ≤ ∑' k, a k ^ 2 := by
      have hnn : 0 ≤ ∑' k : ℕ, a k ^ 2 := tsum_nonneg (fun k => sq_nonneg (a k))
      rw [← Real.sq_sqrt hnn]
      nlinarith
    simpa [ha2] using hsq_le

/-- **Appendix A, Step 6 (completing the square in `√θ`)**:
For `a > 0, m > 0, D > 0, b > 0, θ ≥ 0`,
`a * θ + m * (max 0 (√D - √(θ / b)))² ≥ D * m * a * b / (a * b + m)`. -/
theorem appendixA_step6_complete_square {a m D b θ : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hD : 0 < D) (hb : 0 < b) (hθ : 0 ≤ θ) :
    D * m * a * b / (a * b + m) ≤ a * θ + m * (max 0 (Real.sqrt D - Real.sqrt (θ / b))) ^ 2 := by
  have hden : 0 < a * b + m := by positivity
  by_cases hneg : Real.sqrt D - Real.sqrt (θ / b) ≤ 0
  · rw [max_eq_left hneg, sq, zero_mul, mul_zero, add_zero]
    have hsqrt_le : Real.sqrt D ≤ Real.sqrt (θ / b) := by linarith
    have hD_le : D ≤ θ / b := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg D) hsqrt_le
      rwa [Real.mul_self_sqrt hD.le, Real.mul_self_sqrt (div_nonneg hθ hb.le)] at this
    have hDb : D * b ≤ θ := (le_div_iff₀ hb).mp hD_le
    rw [div_le_iff₀ hden]
    have h1 : D * m * a * b ≤ a * θ * m := by nlinarith [mul_pos ha hm]
    have h2 : 0 ≤ a * θ * (a * b) := by positivity
    linarith
  · push Not at hneg
    rw [max_eq_right hneg.le]
    set s := Real.sqrt (θ / b)
    set rD := Real.sqrt D
    have hs_sq : s ^ 2 = θ / b := Real.sq_sqrt (div_nonneg hθ hb.le)
    have hθ_eq : θ = b * s ^ 2 := by rw [hs_sq]; field_simp [hb.ne']
    have hD_eq : D = rD ^ 2 := (Real.sq_sqrt hD.le).symm
    rw [hθ_eq, div_le_iff₀ hden]
    have hdiff : (a * (b * s ^ 2) + m * (rD - s) ^ 2) * (a * b + m) - D * m * a * b =
        ((a * b + m) * s - m * rD) ^ 2 := by
      rw [hD_eq]; ring
    nlinarith [sq_nonneg ((a * b + m) * s - m * rD)]

/-- **Appendix A, Step 7 (box exclusion test)**:
If `M ≤ 1 + 2 * H`, `0 < l ≤ t`, `t = V / U`, and `C₀ * (1 + 2 * H)² * (1 + l²) < (U * l)²`,
then `C₀ < Phi f g`. -/
theorem appendixA_step7_box_exclusion {f g : ℝ → ℝ} {H l : ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g)
    (hl : 0 < l) (hlt : l ≤ l2Sq g / l2Sq f)
    (hM_le : l2Sq (conv f g) ≤ 1 + 2 * H)
    (htest : C0_imb * (1 + 2 * H) ^ 2 * (1 + l ^ 2) < (l2Sq f * l) ^ 2) :
    C0_imb < Phi f g := by
  have hU : 0 < l2Sq f := l2Sq_pos_of_isDensity hf hf2
  have hV : 0 < l2Sq g := l2Sq_pos_of_isDensity hg hg2
  have hM : 0 < l2Sq (conv f g) := l2Sq_conv_pos_of_isDensity hf hg hg2
  set U := l2Sq f
  set V := l2Sq g
  set M := l2Sq (conv f g)
  set t := V / U
  have h1p2H_pos : 0 < 1 + 2 * H := lt_of_lt_of_le hM hM_le
  have hPhi_eq : Phi f g = U ^ 2 * t ^ 2 / (M ^ 2 * (1 + t ^ 2)) := by
    unfold Phi
    change 1 / (M ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2)) = _
    have hV_eq : V = t * U := (div_mul_cancel₀ V hU.ne').symm
    rw [hV_eq]
    have hden1 : 0 < 1 + t ^ 2 := by positivity
    have ht_pos : 0 < t := div_pos hV hU
    field_simp [hU.ne', hM.ne', ht_pos.ne', hden1.ne']; ring
  rw [hPhi_eq]
  have hmono : l ^ 2 / (1 + l ^ 2) ≤ t ^ 2 / (1 + t ^ 2) := by
    have hden1 : 0 < 1 + l ^ 2 := by positivity
    have hden2 : 0 < 1 + t ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  have hM2 : M ^ 2 ≤ (1 + 2 * H) ^ 2 := by nlinarith
  have hge : U ^ 2 * l ^ 2 / ((1 + 2 * H) ^ 2 * (1 + l ^ 2)) ≤ U ^ 2 * t ^ 2 / (M ^ 2 * (1 + t ^ 2)) := by
    have h1 : U ^ 2 * l ^ 2 / ((1 + 2 * H) ^ 2 * (1 + l ^ 2)) =
        (U ^ 2 / (1 + 2 * H) ^ 2) * (l ^ 2 / (1 + l ^ 2)) := (div_mul_div_comm _ _ _ _).symm
    have h2 : U ^ 2 * t ^ 2 / (M ^ 2 * (1 + t ^ 2)) =
        (U ^ 2 / M ^ 2) * (t ^ 2 / (1 + t ^ 2)) := (div_mul_div_comm _ _ _ _).symm
    rw [h1, h2]
    have hUM : U ^ 2 / (1 + 2 * H) ^ 2 ≤ U ^ 2 / M ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg U) (sq_pos_of_pos hM) hM2
    exact mul_le_mul hUM hmono (by positivity) (by positivity)
  have hlt_C0 : C0_imb < U ^ 2 * l ^ 2 / ((1 + 2 * H) ^ 2 * (1 + l ^ 2)) := by
    have hden : 0 < (1 + 2 * H) ^ 2 * (1 + l ^ 2) := by positivity
    rw [lt_div_iff₀ hden]
    have heq : (U * l) ^ 2 = U ^ 2 * l ^ 2 := by ring
    linarith
  exact hlt_C0.trans_le hge

/-- **NUMERIC certificate interface for Lemma 8** (`certify_imbalance.py` / 1134 certified boxes
covering `[1.05, 4.6]` using Appendix A Steps 2–7):
For every symmetric decreasing minimizing pair `(f, g)` with `1.05 ≤ V / U ≤ 4.6`,
some certified box excludes it (`C₀ < Phi f g`). -/
structure ImbalanceBoxCover : Prop where
  excludes_interval :
    ∀ {f g : ℝ → ℝ},
      IsDensity f → HasFiniteL2 f → IsSymmDecr f →
      IsDensity g → HasFiniteL2 g → IsSymmDecr g →
      (∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
        Phi f g ≤ Phi f' g') →
      105 / 100 ≤ l2Sq g / l2Sq f → l2Sq g / l2Sq f ≤ 46 / 10 →
      C0_imb < Phi f g

/-- **Lemma 8 (`lem:imbalance`, Bounded Imbalance)**:
Given `TrialCertificate` (giving `c* ≤ Phi(v, v) < 0.954175 < C₀`) and `ImbalanceBoxCover`
(the certified 1134-box cover of `[1.05, 4.6]`), every symmetric decreasing minimizing pair
`(f, g)` satisfies `max U V / min U V < 1.05`. -/
theorem lemma8_imbalance (cert : TrialCertificate) (cover : ImbalanceBoxCover)
    {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecr f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecr g)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g') :
    max (l2Sq f) (l2Sq g) / min (l2Sq f) (l2Sq g) < 105 / 100 := by
  have hPhi_lt : Phi f g < C0_imb := by
    have hle := hmin cert.v cert.v cert.v_density cert.v_l2 cert.v_density cert.v_l2
    have hlt := trial_phi_lt cert
    unfold C0_imb
    linarith
  -- WLOG `l2Sq f ≤ l2Sq g` by symmetry of `Phi`
  suffices hord : ∀ {p q : ℝ → ℝ},
      IsDensity p → HasFiniteL2 p → IsSymmDecr p →
      IsDensity q → HasFiniteL2 q → IsSymmDecr q →
      (∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
        Phi p q ≤ Phi f' g') →
      Phi p q < C0_imb → l2Sq p ≤ l2Sq q →
      l2Sq q / l2Sq p < 105 / 100 by
    rcases le_total (l2Sq f) (l2Sq g) with hfg | hgf
    · rw [max_eq_right hfg, min_eq_left hfg]
      exact hord hf hf2 hf_sd hg hg2 hg_sd hmin hPhi_lt hfg
    · rw [max_eq_left hgf, min_eq_right hgf]
      have hmin' : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
          Phi g f ≤ Phi f' g' := fun f' g' hf' hf2' hg' hg2' => by
        rw [Phi_comm g f]; exact hmin f' g' hf' hf2' hg' hg2'
      have hPhi' : Phi g f < C0_imb := by rwa [Phi_comm g f]
      exact hord hg hg2 hg_sd hf hf2 hf_sd hmin' hPhi' hgf
  intro p q hp hp2 hp_sd hq hq2 hq_sd hmin' hPhi' hpq
  have hle46 : l2Sq q / l2Sq p ≤ 46 / 10 :=
    appendixA_step1_ratio_le hp hp2 hq hq2 hPhi'.le hpq
  by_contra hge; push Not at hge
  have hgt := cover.excludes_interval hp hp2 hp_sd hq hq2 hq_sd hmin' hge hle46
  linarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
