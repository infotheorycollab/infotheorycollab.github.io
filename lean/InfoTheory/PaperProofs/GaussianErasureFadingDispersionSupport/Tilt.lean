import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Statistics

/-!
# Quartic and sextic exponential tilts

With `t ^ 2 = y ^ 2 / s h`, the quartic statistic has mean `x ^ 4` at input `x` and mean `3 P ^ 2`
under the Gaussian reference output.  Both statistics are truncated at `t ^ 2 = u ^ 6`, where
`u ^ 32` is the blocklength.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Squared normalized output. -/
noncomputable def tsq (P : ℝ) (o : ℝ × ℝ) : ℝ := o.2 ^ 2 / sfun P o.1
/-- Untruncated quartic statistic, normalized by `ρ`. -/
noncomputable def quartFull (P ρ : ℝ) (o : ℝ × ℝ) : ℝ :=
  (tsq P o ^ 2 - 6 * tsq P o / sfun P o.1 + 3 / sfun P o.1 ^ 2) / ρ
/-- Truncated quartic statistic. -/
noncomputable def quart (P ρ u : ℝ) (o : ℝ × ℝ) : ℝ :=
  if tsq P o ≤ u ^ 6 then quartFull P ρ o else 0
/-- Truncated sextic statistic. -/
noncomputable def sext (P u : ℝ) (o : ℝ × ℝ) : ℝ := min (tsq P o) (u ^ 6) ^ 3
/-- Exponent of the tilt. -/
noncomputable def tilt (P ρ u θ η : ℝ) (o : ℝ × ℝ) : ℝ := θ * quart P ρ u o + η * sext P u o
/-- The Gaussian reference output as a function of gain and noise. -/
noncomputable def scale (P : ℝ) (o : ℝ × ℝ) : ℝ × ℝ := (o.1, √(sfun P o.1) * o.2)

/-- `E[(h ^ 2 / s) ^ k]`. -/
noncomputable def rho (μH : Measure ℝ) (P : ℝ) (k : ℕ) : ℝ := ∫ h, (h ^ 2 / sfun P h) ^ k ∂μH

lemma measurable_tsq (P : ℝ) : Measurable (tsq P) := by
  have := measurable_sfun P; unfold tsq; fun_prop
lemma measurable_quartFull (P ρ : ℝ) : Measurable (quartFull P ρ) := by
  have := measurable_sfun P; have := measurable_tsq P; unfold quartFull; fun_prop
lemma measurable_quart (P ρ u : ℝ) : Measurable (quart P ρ u) :=
  Measurable.ite (measurableSet_le (measurable_tsq P) measurable_const) (measurable_quartFull P ρ)
    measurable_const
lemma measurable_sext (P u : ℝ) : Measurable (sext P u) := by
  have := measurable_tsq P; unfold sext; fun_prop
lemma measurable_tilt (P ρ u θ η : ℝ) : Measurable (tilt P ρ u θ η) := by
  have := measurable_quart P ρ u; have := measurable_sext P u; unfold tilt; fun_prop
lemma measurable_scale (P : ℝ) : Measurable (scale P) := by
  have := measurable_sfun P; unfold scale; fun_prop

section
variable {P : ℝ} (hP : 0 < P)
include hP

lemma tsq_nonneg (o : ℝ × ℝ) : 0 ≤ tsq P o := div_nonneg (sq_nonneg _) (sfun_pos hP _).le

lemma tsq_scale (o : ℝ × ℝ) : tsq P (scale P o) = o.2 ^ 2 := by
  have := sfun_pos hP o.1
  simp only [tsq, scale]
  rw [mul_pow, Real.sq_sqrt this.le]; field_simp

lemma tsq_receive_le (x : ℝ) (o : ℝ × ℝ) :
    1 + tsq P (receive x o) ≤ 3 * (1 / P + 1) * (1 + x ^ 2) * (1 + o.2 ^ 2) := by
  obtain ⟨h, z⟩ := o
  have hs := sfun_pos hP h
  have h1 : tsq P (receive x (h, z)) ≤ 2 * (h ^ 2 / sfun P h) * x ^ 2 + 2 * z ^ 2 := by
    simp only [tsq, receive]
    rw [div_le_iff₀ hs]
    have e : (2 * (h ^ 2 / sfun P h) * x ^ 2 + 2 * z ^ 2) * sfun P h =
        2 * h ^ 2 * x ^ 2 + 2 * z ^ 2 * sfun P h := by field_simp
    rw [e]
    have := one_le_sfun hP h
    nlinarith [sq_nonneg (h * x - z), mul_nonneg (sq_nonneg z) (sub_nonneg.2 this)]
  have h2 := gainRatio_le hP h
  have hPi : 0 < 1 / P := by positivity
  have h3 : h ^ 2 / sfun P h * x ^ 2 ≤ 1 / P * x ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  have h4 : 0 ≤ 1 / P * z ^ 2 := by positivity
  have h5 : 0 ≤ 1 / P * (x ^ 2 * z ^ 2) := by positivity
  have h6 : 0 ≤ x ^ 2 * z ^ 2 := by positivity
  have h7 : 0 ≤ 1 / P * x ^ 2 := by positivity
  simp only
  nlinarith [sq_nonneg x, sq_nonneg z]

lemma abs_quartFull_le {ρ : ℝ} (hρ : 0 < ρ) (o : ℝ × ℝ) :
    |quartFull P ρ o| ≤ 6 / ρ * (1 + tsq P o) ^ 2 := by
  have h0 := tsq_nonneg hP o
  have hs := one_le_sfun hP o.1
  have hs0 := sfun_pos hP o.1
  have h1 : 6 * tsq P o / sfun P o.1 ≤ 6 * tsq P o := div_le_self (by positivity) hs
  have h2 : 3 / sfun P o.1 ^ 2 ≤ 3 := div_le_self (by norm_num) (one_le_pow₀ hs)
  have h3 : 0 ≤ 6 * tsq P o / sfun P o.1 := by positivity
  have h4 : 0 ≤ 3 / sfun P o.1 ^ 2 := by positivity
  rw [quartFull, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
  have : 6 / ρ * (1 + tsq P o) ^ 2 * ρ = 6 * (1 + tsq P o) ^ 2 := by field_simp
  rw [this, abs_le]
  constructor <;> nlinarith

lemma abs_quart_le {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) (o : ℝ × ℝ) :
    |quart P ρ u o| ≤ 6 / ρ * (1 + tsq P o) ^ 2 := by
  unfold quart; split_ifs
  · exact abs_quartFull_le hP hρ o
  · rw [abs_zero]; positivity

lemma sext_nonneg {u : ℝ} (hu : 0 ≤ u) (o : ℝ × ℝ) : 0 ≤ sext P u o :=
  pow_nonneg (le_min (tsq_nonneg hP o) (by positivity)) 3

lemma sext_le {u : ℝ} (hu : 0 ≤ u) (o : ℝ × ℝ) : sext P u o ≤ (1 + tsq P o) ^ 3 :=
  pow_le_pow_left₀ (le_min (tsq_nonneg hP o) (by positivity))
    ((min_le_left _ _).trans (by linarith)) 3

/-- The exponent is uniformly small. -/
lemma abs_tilt_le {ρ u θ η : ℝ} (hρ : 0 < ρ) (hu : 1 ≤ u) (hη : 0 ≤ η) (o : ℝ × ℝ) :
    |tilt P ρ u θ η o| ≤ |θ| * (24 / ρ * u ^ 12) + η * u ^ 18 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : |quart P ρ u o| ≤ 24 / ρ * u ^ 12 := by
    unfold quart; split_ifs with h
    · refine (abs_quartFull_le hP hρ o).trans ?_
      have h1 : 1 + tsq P o ≤ 2 * u ^ 6 := by linarith [one_le_pow₀ (n := 6) hu]
      calc _ ≤ 6 / ρ * (2 * u ^ 6) ^ 2 := by
            have := tsq_nonneg hP o
            gcongr
        _ = _ := by ring
    · rw [abs_zero]; positivity
  have h2 : sext P u o ≤ u ^ 18 := by
    calc sext P u o ≤ (u ^ 6) ^ 3 :=
          pow_le_pow_left₀ (le_min (tsq_nonneg hP o) (by positivity)) (min_le_right _ _) 3
      _ = _ := by ring
  have h0 := sext_nonneg hP hu0 o
  unfold tilt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_nonneg h0]
  gcongr

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma integrable_gainRatio_pow (k : ℕ) :
    Integrable (fun h => (h ^ 2 / sfun P h) ^ k) μH := by
  have hm := measurable_sfun P
  have hm2 : Measurable (fun h => (h ^ 2 / sfun P h) ^ k) := by fun_prop
  refine .of_bound hm2.aestronglyMeasurable ((1 / P) ^ k) (.of_forall fun h => ?_)
  have h0 : 0 ≤ h ^ 2 / sfun P h := div_nonneg (sq_nonneg _) (sfun_pos hP h).le
  rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
  exact pow_le_pow_left₀ h0 (gainRatio_le hP h) k

lemma rho_pos (hH : μH {0} < 1) {k : ℕ} (hk : k ≠ 0) : 0 < rho μH P k := by
  have hnn : ∀ h, 0 ≤ (h ^ 2 / sfun P h) ^ k := fun h =>
    pow_nonneg (div_nonneg (sq_nonneg _) (sfun_pos hP h).le) k
  rw [rho, integral_pos_iff_support_of_nonneg hnn (integrable_gainRatio_pow hP k)]
  have hs : Function.support (fun h => (h ^ 2 / sfun P h) ^ k) = {0}ᶜ := by
    ext h
    have := (sfun_pos hP h).ne'
    simp [this, hk]
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton 0)]
  exact tsub_pos_of_lt hH

/-- Generic moment bounds for the truncated statistics under an image law `φ`. -/
lemma tilt_moments {ρ u : ℝ} (hρ : 0 < ρ) (hu : 1 ≤ u) {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Measurable φ)
    {Y : ℝ} (hY : 0 ≤ Y) (hb : ∀ o, 1 + tsq P (φ o) ≤ Y * (1 + o.2 ^ 2)) :
    Integrable (fun o => quartFull P ρ (φ o)) (useLaw μH) ∧
    Integrable (fun o => quart P ρ u (φ o)) (useLaw μH) ∧
    Integrable (fun o => sext P u (φ o)) (useLaw μH) ∧
    |(∫ o, quart P ρ u (φ o) ∂useLaw μH) - ∫ o, quartFull P ρ (φ o) ∂useLaw μH| ≤
      6 / ρ * Y ^ 8 * gm 8 / u ^ 36 ∧
    (∫ o, sext P u (φ o) ∂useLaw μH) ≤ Y ^ 3 * gm 3 ∧
    ∀ θ η, Integrable (fun o => tilt P ρ u θ η (φ o) ^ 2) (useLaw μH) ∧
      ∫ o, tilt P ρ u θ η (φ o) ^ 2 ∂useLaw μH ≤
        2 * θ ^ 2 * (6 / ρ) ^ 2 * Y ^ 4 * gm 4 + 2 * η ^ 2 * Y ^ 6 * gm 6 := by
  have hu0 : 0 < u := by linarith
  have hq (k : ℕ) (o : ℝ × ℝ) : (1 + tsq P (φ o)) ^ k ≤ Y ^ k * (1 + o.2 ^ 2) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [tsq_nonneg hP (φ o)]) (hb o) k
  have hI (a : ℝ) (k : ℕ) : Integrable (fun o : ℝ × ℝ => a * (1 + o.2 ^ 2) ^ k) (useLaw μH) :=
    integrable_mul_gm (integrable_const a) k
  have hIv (a : ℝ) (k : ℕ) : ∫ o : ℝ × ℝ, a * (1 + o.2 ^ 2) ^ k ∂useLaw μH = a * gm k := by
    have := integral_mul_gm (μH := μH) (fun _ => a) k
    simpa using this
  have hR : 0 < 6 / ρ := by positivity
  have i1 : Integrable (fun o => quartFull P ρ (φ o)) (useLaw μH) :=
    (hI (6 / ρ * Y ^ 2) 2).mono' ((measurable_quartFull P ρ).comp hφ).aestronglyMeasurable
      (.of_forall fun o => by
        rw [Real.norm_eq_abs, mul_assoc]
        exact (abs_quartFull_le hP hρ _).trans (mul_le_mul_of_nonneg_left (hq 2 o) hR.le))
  have i2 : Integrable (fun o => quart P ρ u (φ o)) (useLaw μH) :=
    (hI (6 / ρ * Y ^ 2) 2).mono' ((measurable_quart P ρ u).comp hφ).aestronglyMeasurable
      (.of_forall fun o => by
        rw [Real.norm_eq_abs, mul_assoc]
        exact (abs_quart_le hP hρ u _).trans (mul_le_mul_of_nonneg_left (hq 2 o) hR.le))
  have i3 : Integrable (fun o => sext P u (φ o)) (useLaw μH) :=
    (hI (Y ^ 3) 3).mono' ((measurable_sext P u).comp hφ).aestronglyMeasurable
      (.of_forall fun o => by
        rw [Real.norm_of_nonneg (sext_nonneg hP hu0.le _)]
        exact (sext_le hP hu0.le _).trans (hq 3 o))
  refine ⟨i1, i2, i3, ?_, ?_, fun θ η => ?_⟩
  · rw [← integral_sub i2 i1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hI (6 / ρ * Y ^ 8 / u ^ 36) 8)
      (.of_forall fun o => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      unfold quart
      split_ifs with h
      · rw [sub_self, abs_zero]; positivity
      · rw [zero_sub, abs_neg]
        push Not at h
        have h1 : u ^ 36 ≤ (1 + tsq P (φ o)) ^ 6 := by
          calc u ^ 36 = (u ^ 6) ^ 6 := by ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 6
        have h2 : (1 + tsq P (φ o)) ^ 2 ≤ (1 + tsq P (φ o)) ^ 8 / u ^ 36 := by
          rw [le_div_iff₀ (by positivity)]
          calc _ ≤ (1 + tsq P (φ o)) ^ 2 * (1 + tsq P (φ o)) ^ 6 := by gcongr
            _ = _ := by ring
        calc _ ≤ 6 / ρ * (1 + tsq P (φ o)) ^ 2 := abs_quartFull_le hP hρ _
          _ ≤ 6 / ρ * ((Y ^ 8 * (1 + o.2 ^ 2) ^ 8) / u ^ 36) := by
              gcongr
              exact h2.trans (by gcongr; exact hq 8 o)
          _ = _ := by ring
    · rw [hIv]; ring
  · refine (integral_mono i3 (hI (Y ^ 3) 3) fun o =>
      (sext_le hP hu0.le _).trans (hq 3 o)).trans_eq (hIv _ _)
  · have hpt (o) : tilt P ρ u θ η (φ o) ^ 2 ≤
        2 * θ ^ 2 * (6 / ρ) ^ 2 * Y ^ 4 * (1 + o.2 ^ 2) ^ 4 +
          2 * η ^ 2 * Y ^ 6 * (1 + o.2 ^ 2) ^ 6 := by
      have h1 : quart P ρ u (φ o) ^ 2 ≤ (6 / ρ) ^ 2 * (Y ^ 4 * (1 + o.2 ^ 2) ^ 4) := by
        rw [← sq_abs]
        calc _ ≤ (6 / ρ * (1 + tsq P (φ o)) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_quart_le hP hρ u _) 2
          _ = (6 / ρ) ^ 2 * (1 + tsq P (φ o)) ^ 4 := by ring
          _ ≤ _ := by gcongr; exact hq 4 o
      have h2 : sext P u (φ o) ^ 2 ≤ Y ^ 6 * (1 + o.2 ^ 2) ^ 6 := by
        calc _ ≤ ((1 + tsq P (φ o)) ^ 3) ^ 2 :=
              pow_le_pow_left₀ (sext_nonneg hP hu0.le _) (sext_le hP hu0.le _) 2
          _ = (1 + tsq P (φ o)) ^ 6 := by ring
          _ ≤ _ := hq 6 o
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg θ)
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg η)
      unfold tilt
      nlinarith [sq_nonneg (θ * quart P ρ u (φ o) - η * sext P u (φ o))]
    have i4 := (hI (2 * θ ^ 2 * (6 / ρ) ^ 2 * Y ^ 4) 4).add (hI (2 * η ^ 2 * Y ^ 6) 6)
    have i5 : Integrable (fun o => tilt P ρ u θ η (φ o) ^ 2) (useLaw μH) :=
      i4.mono' (((measurable_tilt P ρ u θ η).comp hφ).pow_const 2).aestronglyMeasurable
        (.of_forall fun o => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt o)
    refine ⟨i5, (integral_mono i5 i4 hpt).trans_eq ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (hI _ 4) (hI _ 6), hIv, hIv]

/-- The quartic statistic reads off the fourth power of the input. -/
lemma mean_quartFull {ρ : ℝ} (x : ℝ)
    (hi : Integrable (fun o => quartFull P ρ (receive x o)) (useLaw μH)) :
    ∫ o, quartFull P ρ (receive x o) ∂useLaw μH = rho μH P 2 / ρ * x ^ 4 := by
  rw [useLaw, integral_prod _ hi]
  have : ∀ h, ∫ z, quartFull P ρ (receive x (h, z)) ∂gaussianReal 0 1 =
      (h ^ 2 / sfun P h) ^ 2 * (x ^ 4 / ρ) := fun h => by
    have hs := (sfun_pos hP h).ne'
    set g := 1 / (sfun P h ^ 2 * ρ) with hg
    have := integral_quartic (g * ((h * x) ^ 4 - 6 * (h * x) ^ 2 + 3))
      (g * (4 * (h * x) ^ 3 - 12 * (h * x))) (g * (6 * (h * x) ^ 2 - 6)) (g * (4 * (h * x))) g
    calc _ = _ := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          show quartFull P ρ (receive x (h, z)) = g * ((h * x) ^ 4 - 6 * (h * x) ^ 2 + 3) +
            g * (4 * (h * x) ^ 3 - 12 * (h * x)) * z + g * (6 * (h * x) ^ 2 - 6) * z ^ 2 +
            g * (4 * (h * x)) * z ^ 3 + g * z ^ 4
          have e : quartFull P ρ (receive x (h, z)) =
              g * ((h * x + z) ^ 4 - 6 * (h * x + z) ^ 2 + 3) := by
            simp only [quartFull, tsq, receive, hg]
            rcases eq_or_ne ρ 0 with rfl | hρ
            · simp
            · field_simp
          rw [e]; ring
      _ = _ := this
      _ = g * (h * x) ^ 4 := by ring
      _ = _ := by
          rw [hg]
          rcases eq_or_ne ρ 0 with rfl | hρ
          · simp
          · field_simp
  simp_rw [this]
  rw [integral_mul_const, rho]; ring

lemma mean_quartFull_scale {ρ : ℝ}
    (hi : Integrable (fun o => quartFull P ρ (scale P o)) (useLaw μH)) :
    ∫ o, quartFull P ρ (scale P o) ∂useLaw μH = rho μH P 2 / ρ * (3 * P ^ 2) := by
  rw [useLaw, integral_prod _ hi]
  have : ∀ h, ∫ z, quartFull P ρ (scale P (h, z)) ∂gaussianReal 0 1 =
      (h ^ 2 / sfun P h) ^ 2 * (3 * P ^ 2 / ρ) := fun h => by
    have hs := (sfun_pos hP h).ne'
    have := integral_quartic (3 / sfun P h ^ 2 / ρ) 0 (-6 / sfun P h / ρ) 0 (1 / ρ)
    calc _ = _ := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          show quartFull P ρ (scale P (h, z)) = 3 / sfun P h ^ 2 / ρ + 0 * z +
            -6 / sfun P h / ρ * z ^ 2 + 0 * z ^ 3 + 1 / ρ * z ^ 4
          rw [quartFull, tsq_scale hP]
          simp only [scale]
          ring
      _ = _ := this
      _ = _ := by
          have e : P * (h ^ 2 / sfun P h) = 1 - 1 / sfun P h := by
            unfold sfun at *; field_simp; ring
          have e2 : (h ^ 2 / sfun P h) ^ 2 * (3 * P ^ 2 / ρ) =
              3 * (P * (h ^ 2 / sfun P h)) ^ 2 / ρ := by ring
          rw [e2, e]; ring
  simp_rw [this]
  rw [integral_mul_const, rho]; ring

/-- The sextic statistic detects large inputs. -/
lemma mean_sext_lower {u x : ℝ} (hu : 1 ≤ u) (huP : 1 / P ≤ u ^ 2) (hx : x ^ 2 ≤ u ^ 4)
    (hi : Integrable (fun o => sext P u (receive x o)) (useLaw μH)) :
    rho μH P 3 / 2 * x ^ 6 ≤ ∫ o, sext P u (receive x o) ∂useLaw μH := by
  have hu0 : 0 < u := by linarith
  have hsym : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg]; simp
  have hi2 := hi
  rw [useLaw] at hi2
  rw [useLaw, integral_prod _ hi]
  have e1 : rho μH P 3 / 2 * x ^ 6 = ∫ h, (h ^ 2 / sfun P h) ^ 3 * (x ^ 6 / 2) ∂μH := by
    rw [integral_mul_const, rho]; ring
  rw [e1]
  refine integral_mono_ae ((integrable_gainRatio_pow hP 3).mul_const _) hi2.integral_prod_left ?_
  filter_upwards [hi2.prod_right_ae] with h hih
  have hs := sfun_pos hP h
  let g : ℝ → ℝ := fun z => sext P u (receive x (h, z))
  have hgm : Measurable g := (measurable_sext P u).comp ((measurable_receive x).comp
    measurable_prodMk_left)
  have hneg : ∫ z, g (-z) ∂gaussianReal 0 1 = ∫ z, g z ∂gaussianReal 0 1 := by
    have := integral_map (μ := gaussianReal 0 1) (φ := fun x => -x) (f := g) (by fun_prop)
      hgm.aestronglyMeasurable
    rw [hsym] at this; exact this.symm
  have hgneg : Integrable (fun z => g (-z)) (gaussianReal 0 1) := by
    have h1 : Integrable g ((gaussianReal 0 1).map (fun x => -x)) := by rw [hsym]; exact hih
    exact h1.comp_measurable measurable_neg
  have hq0 : 0 ≤ h ^ 2 / sfun P h := div_nonneg (sq_nonneg _) hs.le
  have hqT : h ^ 2 / sfun P h * x ^ 2 ≤ u ^ 6 := by
    calc _ ≤ 1 / P * x ^ 2 := mul_le_mul_of_nonneg_right (gainRatio_le hP h) (sq_nonneg x)
      _ ≤ u ^ 2 * u ^ 4 := by gcongr
      _ = _ := by ring
  have hpt : ∀ z, (h ^ 2 / sfun P h) ^ 3 * x ^ 6 ≤ g z + g (-z) := fun z => by
    have hz0 : 0 ≤ g z := sext_nonneg hP hu0.le _
    have hz1 : 0 ≤ g (-z) := sext_nonneg hP hu0.le _
    have key : ∀ w, 0 ≤ h * x * w → (h ^ 2 / sfun P h) ^ 3 * x ^ 6 ≤ g w := fun w hw => by
      have h1 : h ^ 2 / sfun P h * x ^ 2 ≤ tsq P (receive x (h, w)) := by
        simp only [tsq, receive]
        rw [div_mul_eq_mul_div]
        gcongr
        nlinarith [sq_nonneg w]
      calc _ = (h ^ 2 / sfun P h * x ^ 2) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_min h1 hqT) 3
    rcases le_total 0 (h * x * z) with h1 | h1
    · linarith [key z h1]
    · linarith [key (-z) (by linarith)]
  have h2 := integral_mono (integrable_const _) (hih.add hgneg) hpt
  have h3 : ∫ z, (g + fun z => g (-z)) z ∂gaussianReal 0 1 =
      (∫ z, g z ∂gaussianReal 0 1) + ∫ z, g (-z) ∂gaussianReal 0 1 := integral_add hih hgneg
  have h4 : ∫ z, (g z + g (-z)) ∂gaussianReal 0 1 =
      (∫ z, g z ∂gaussianReal 0 1) + ∫ z, g (-z) ∂gaussianReal 0 1 := integral_add hih hgneg
  simp only [integral_const, probReal_univ, one_smul] at h2
  change _ ≤ ∫ z, g z ∂gaussianReal 0 1
  have h5 : (h ^ 2 / sfun P h) ^ 3 * x ^ 6 ≤ ∫ z, (g z + g (-z)) ∂gaussianReal 0 1 := h2
  rw [h4, hneg] at h5
  linarith

end

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
