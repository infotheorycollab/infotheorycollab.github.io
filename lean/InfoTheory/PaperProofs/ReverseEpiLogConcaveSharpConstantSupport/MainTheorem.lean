import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.EntropyAndSurvival
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Scalar
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Sharpness

/-!
# Sharp Reverse Entropy Power Inequality (Theorem 1, Corollary 1, Proposition 1)

This module proves the main results of the manuscript:
* **Theorem 1 (`reverse_epi_log_concave`)**: For independent real log-concave random variables
  `X, Y`, `N(X + Y) ≤ 2 (N(X) + N(Y))`, with equality iff `(X, Y)` are one-sided exponentials
  of equal scale and opposite orientations.
* **Corollary 1 (`max_entropy_log_concave`)**: `h(X + Y) ≤ max {h(X), h(Y)} + log 2`, with the
  exact same equality condition.
* **Proposition 1 (`quantitative_near_equality`)**: Quantitative near-equality bounds for
  `0 ≤ ε ≤ 10⁻⁴` when `ρ(X, Y) = 2(1 - ε)` and `G_X ≥ G_Y`.
-/

open InfoTheory MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Helper lemmas: a.e. affine changes, symmetry, scaling, translation, and ratio identity -/

private lemma ae_comp_sub_left {P : ℝ → Prop} (z : ℝ) (h : ∀ᵐ x : ℝ, P x) :
    ∀ᵐ y : ℝ, P (z - y) := by
  have hmp : MeasurePreserving (fun y : ℝ => z - y) volume volume := by
    have h1 := (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
    convert h1 using 1; funext y; simp [sub_eq_add_neg]
  exact hmp.quasiMeasurePreserving.ae h

private lemma ae_comp_mul_left {P : ℝ → Prop} {c : ℝ} (hc : c ≠ 0) (h : ∀ᵐ x : ℝ, P x) :
    ∀ᵐ y : ℝ, P (c * y) := by
  rw [ae_iff] at h ⊢
  have hpre : {y : ℝ | ¬P (c * y)} = (fun y : ℝ => c • y) ⁻¹' {x : ℝ | ¬P x} := rfl
  rw [hpre, Measure.addHaar_preimage_smul volume hc, h, mul_zero]

private lemma ae_ne_const (t : ℝ) : ∀ᵐ x : ℝ, x ≠ t := by
  rw [ae_iff]
  have : {x : ℝ | ¬x ≠ t} = {t} := by ext x; simp
  rw [this]; exact Real.volume_singleton

/-- `entropyPower f = Real.exp 1 / (2 * Real.pi) * (entropyScale f) ^ 2`. -/
lemma entropyPower_eq_scale_sq (f : Density 1) :
    entropyPower f = Real.exp 1 / (2 * Real.pi) * (entropyScale f) ^ 2 := by
  unfold entropyPower entropyScale
  simp only [Nat.cast_one, div_one]
  rw [← Real.exp_nat_mul]
  have h : Real.exp (2 * diffEntropy f) = Real.exp 1 * Real.exp (2 * (diffEntropy f - 1)) * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]; field_simp [hexp, hpi]; ring

/-- `entropyPower f > 0` for any 1D density. -/
lemma entropyPower_pos (f : Density 1) : 0 < entropyPower f := by
  rw [entropyPower_eq_scale_sq]
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : 0 < Real.pi := Real.pi_pos
  have h3 : 0 < entropyScale f := entropyScale_pos f
  positivity

/-- The entropy-power ratio equals `entropyRatio (diffEntropy S) (entropyScale f) (entropyScale g)`. -/
lemma entropyPower_ratio_eq (f g : Density 1) :
    entropyPower (Bridge.convDensity f g) / (entropyPower f + entropyPower g) =
      entropyRatio (diffEntropy (Bridge.convDensity f g)) (entropyScale f) (entropyScale g) := by
  rw [entropyPower_eq_scale_sq (Bridge.convDensity f g), entropyPower_eq_scale_sq f,
    entropyPower_eq_scale_sq g]
  have hc : 0 < Real.exp 1 / (2 * Real.pi) := by positivity
  rw [← mul_add, mul_div_mul_left _ _ hc.ne']
  unfold entropyRatio entropyScale
  rw [← Real.exp_nat_mul]
  congr 1; congr 1; ring

/-- Convolution is commutative on `pdf1`. -/
lemma pdf1_convDensity_comm (f g : Density 1) (z : ℝ) :
    pdf1 (Bridge.convDensity f g) z = pdf1 (Bridge.convDensity g f) z := by
  rw [pdf1_convDensity, pdf1_convDensity]
  have h := integral_sub_left_eq_self (fun y : ℝ => pdf1 f y * pdf1 g (z - y)) volume z
  rw [← h]; congr 1; funext u; rw [sub_sub_cancel, mul_comm]

/-- `diffEntropy` is determined by `pdf1` almost everywhere. -/
lemma diffEntropy_congr_ae {f g : Density 1} (h : ∀ᵐ x : ℝ, pdf1 f x = pdf1 g x) :
    diffEntropy f = diffEntropy g := by
  rw [diffEntropy_eq_integral_pdf1, diffEntropy_eq_integral_pdf1]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-- `Bridge.convDensity` depends only on the a.e. values of `pdf1`. -/
lemma pdf1_convDensity_congr_ae {f₁ f₂ g₁ g₂ : Density 1}
    (hf : ∀ᵐ x : ℝ, pdf1 f₁ x = pdf1 f₂ x) (hg : ∀ᵐ x : ℝ, pdf1 g₁ x = pdf1 g₂ x) (z : ℝ) :
    pdf1 (Bridge.convDensity f₁ g₁) z = pdf1 (Bridge.convDensity f₂ g₂) z := by
  rw [pdf1_convDensity, pdf1_convDensity]
  refine integral_congr_ae ?_
  filter_upwards [hf, ae_comp_sub_left z hg] with y hfy hgy
  rw [hfy, hgy]

/-- Scaling commutes with convolution on `pdf1`. -/
lemma pdf1_convDensity_scaleDensity (a : ℝ) (ha : 0 < a) (f g : Density 1) (z : ℝ) :
    pdf1 (Bridge.convDensity (scaleDensity a ha f) (scaleDensity a ha g)) z =
      pdf1 (scaleDensity a ha (Bridge.convDensity f g)) z := by
  rw [pdf1_convDensity, pdf1_scaleDensity, pdf1_convDensity]
  simp_rw [pdf1_scaleDensity]
  have h1 : (∫ y : ℝ, a⁻¹ * pdf1 f (y / a) * (a⁻¹ * pdf1 g ((z - y) / a))) =
      a⁻¹ * ∫ y : ℝ, a⁻¹ * (pdf1 f (a⁻¹ * y) * pdf1 g (z / a - a⁻¹ * y)) := by
    rw [← integral_const_mul]; congr 1; funext y
    have hya : y / a = a⁻¹ * y := by rw [div_eq_inv_mul]
    have hzya : (z - y) / a = z / a - a⁻¹ * y := by rw [sub_div, hya]
    rw [hya, hzya]; ring
  rw [h1]; congr 1
  have hch := Measure.integral_comp_mul_left (g := fun u : ℝ => pdf1 f u * pdf1 g (z / a - u)) a⁻¹
  rw [inv_inv, abs_of_pos ha, smul_eq_mul] at hch
  have hmul : a⁻¹ * (a * ∫ u : ℝ, pdf1 f u * pdf1 g (z / a - u)) =
      ∫ u : ℝ, pdf1 f u * pdf1 g (z / a - u) := by
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [← hch] at hmul
  rw [← integral_const_mul] at hmul
  exact hmul

/-- Translation of a 1D density: `shiftDensity b f` has density `x ↦ f(x - b)`. -/
noncomputable def shiftDensity (b : ℝ) (f : Density 1) : Density 1 where
  pdf := fun x => pdf1 f (x 0 - b)
  nonneg := fun x => pdf1_nonneg f (x 0 - b)
  integrable := by
    rw [Bridge.integrable_fin1_iff (g := fun z => pdf1 f (z - b))]
    exact (pdf1_integrable f).comp_sub_right b
  integral_one := by
    rw [Bridge.integral_fin1_eq (fun z => pdf1 f (z - b))]
    rw [integral_sub_right_eq_self (pdf1 f) b, pdf1_integral_one]

lemma pdf1_shiftDensity (b : ℝ) (f : Density 1) (x : ℝ) :
    pdf1 (shiftDensity b f) x = pdf1 f (x - b) := rfl

lemma diffEntropy_shiftDensity (b : ℝ) (f : Density 1) :
    diffEntropy (shiftDensity b f) = diffEntropy f := by
  rw [diffEntropy_eq_integral_pdf1, diffEntropy_eq_integral_pdf1]
  simp_rw [pdf1_shiftDensity]
  exact integral_sub_right_eq_self
    (fun z => if pdf1 f z ≤ 0 then 0 else -pdf1 f z * Real.log (pdf1 f z)) b

lemma pdf1_convDensity_shiftDensity (b c : ℝ) (f g : Density 1) (z : ℝ) :
    pdf1 (Bridge.convDensity (shiftDensity b f) (shiftDensity c g)) z =
      pdf1 (shiftDensity (b + c) (Bridge.convDensity f g)) z := by
  rw [pdf1_convDensity, pdf1_shiftDensity, pdf1_convDensity]
  simp_rw [pdf1_shiftDensity]
  have h := integral_sub_right_eq_self (μ := volume) (fun u : ℝ => pdf1 f u * pdf1 g (z - (b + c) - u)) b
  rw [← h]; congr 1; funext y; congr 2; ring

/-! ### Exact properties of one-sided exponentials -/

private lemma shift_scale_stdExp_ae (s : ℝ) (hs : 0 < s) (t : ℝ) :
    ∀ᵐ x : ℝ, pdf1 (shiftDensity t (scaleDensity s hs standardExponential)) x = oneSidedExpPdf s t x := by
  filter_upwards [ae_ne_const t] with x hx
  rw [pdf1_shiftDensity, pdf1_scaleDensity]
  have hstd : pdf1 standardExponential ((x - t) / s) =
      (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) ((x - t) / s) := rfl
  rw [hstd]; unfold oneSidedExpPdf
  rw [abs_of_pos hs]
  by_cases hxt : t < x
  · have hpos : 0 < (x - t) / s := div_pos (sub_pos.mpr hxt) hs
    rw [Set.indicator_of_mem hpos, if_pos hpos.le]
  · have hneg : (x - t) / s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hxt) hx)) hs
    rw [Set.indicator_of_notMem (not_lt.mpr hneg.le), mul_zero, if_neg (not_le.mpr hneg)]

private lemma shift_scale_refExp_ae (s : ℝ) (hs : 0 < s) (t : ℝ) :
    ∀ᵐ x : ℝ, pdf1 (shiftDensity t (scaleDensity s hs reflectedExponential)) x = oneSidedExpPdf (-s) t x := by
  filter_upwards [ae_ne_const t] with x hx
  rw [pdf1_shiftDensity, pdf1_scaleDensity]
  have href : pdf1 reflectedExponential ((x - t) / s) =
      (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (-((x - t) / s)) := by
    unfold pdf1 reflectedExponential Bridge.scaleDensity1D standardExponential
    norm_num; rfl
  rw [href]; unfold oneSidedExpPdf
  rw [abs_neg, abs_of_pos hs, div_neg]
  by_cases hxt : x < t
  · have hpos : 0 < -((x - t) / s) := neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hxt) hs)
    rw [Set.indicator_of_mem hpos, if_pos hpos.le]
  · have hneg : -((x - t) / s) < 0 := neg_neg_of_pos (div_pos (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hxt) (Ne.symm hx))) hs)
    rw [Set.indicator_of_notMem (not_lt.mpr hneg.le), mul_zero, if_neg (not_le.mpr hneg)]

/-- `entropyScale` of a one-sided exponential of scale `a ≠ 0` equals `|a|`. -/
lemma entropyScale_oneSidedExp {d : Density 1} {a b : ℝ} (ha : a ≠ 0)
    (hd : ∀ᵐ x : ℝ, pdf1 d x = oneSidedExpPdf a b x) :
    entropyScale d = |a| := by
  have habs : 0 < |a| := abs_pos.mpr ha
  have hh : diffEntropy d = 1 + Real.log |a| := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hcongr : ∀ᵐ x, pdf1 d x = pdf1 (shiftDensity b (scaleDensity |a| habs reflectedExponential)) x := by
        filter_upwards [hd, shift_scale_refExp_ae |a| habs b] with x h1 h2
        rw [h1, h2, abs_of_neg hneg, neg_neg]
      rw [diffEntropy_congr_ae hcongr, diffEntropy_shiftDensity,
        diffEntropy_scaleDensity logConcaveLineDensity_reflectedExponential habs,
        diffEntropy_reflectedExponential]
    · have hcongr : ∀ᵐ x, pdf1 d x = pdf1 (shiftDensity b (scaleDensity |a| habs standardExponential)) x := by
        filter_upwards [hd, shift_scale_stdExp_ae |a| habs b] with x h1 h2
        rw [h1, h2, abs_of_pos hpos]
      rw [diffEntropy_congr_ae hcongr, diffEntropy_shiftDensity,
        diffEntropy_scaleDensity logConcaveLineDensity_standardExponential habs,
        diffEntropy_standardExponential]
  unfold entropyScale; rw [hh, add_sub_cancel_left, Real.exp_log habs]

/-- The opposite-orientation exponential pair achieves `entropyPower (f * g) = 2 (N(f) + N(g))`. -/
lemma opposite_exp_pair_equality {f g : Density 1} {a b c : ℝ} (ha : a ≠ 0)
    (hf : ∀ᵐ x : ℝ, pdf1 f x = oneSidedExpPdf a b x)
    (hg : ∀ᵐ x : ℝ, pdf1 g x = oneSidedExpPdf (-a) c x) :
    entropyPower (Bridge.convDensity f g) = 2 * (entropyPower f + entropyPower g) := by
  have habs : 0 < |a| := abs_pos.mpr ha
  have hS_lc : LogConcaveLineDensity (Bridge.convDensity standardExponential reflectedExponential) :=
    logConcave_conv logConcaveLineDensity_standardExponential logConcaveLineDensity_reflectedExponential
  have hN_scale : ∀ (d : Density 1) (h0 : ℝ), diffEntropy d = h0 + Real.log |a| →
      entropyPower d = |a| ^ 2 * (1 / (2 * Real.pi * Real.exp 1) * Real.exp (2 * h0)) := by
    intro d h0 hd
    unfold entropyPower; simp only [Nat.cast_one, div_one, hd]
    rw [show 2 * (h0 + Real.log |a|) = 2 * h0 + (Real.log |a| + Real.log |a|) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log habs]; ring
  have hsharp := reverse_epi_sharpness_pair
  unfold entropyPower at hsharp; simp only [Nat.cast_one, div_one] at hsharp
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · set E₁ := shiftDensity b (scaleDensity |a| habs reflectedExponential)
    set E₂ := shiftDensity c (scaleDensity |a| habs standardExponential)
    have hf' : ∀ᵐ x, pdf1 f x = pdf1 E₁ x := by
      filter_upwards [hf, shift_scale_refExp_ae |a| habs b] with x h1 h2
      rw [h1, h2, abs_of_neg ha_neg, neg_neg]
    have hg' : ∀ᵐ x, pdf1 g x = pdf1 E₂ x := by
      filter_upwards [hg, shift_scale_stdExp_ae |a| habs c] with x h1 h2
      rw [h1, h2, abs_of_neg ha_neg]
    have hE_f : diffEntropy f = diffEntropy reflectedExponential + Real.log |a| := by
      rw [diffEntropy_congr_ae hf', diffEntropy_shiftDensity,
        diffEntropy_scaleDensity logConcaveLineDensity_reflectedExponential habs]
    have hE_g : diffEntropy g = diffEntropy standardExponential + Real.log |a| := by
      rw [diffEntropy_congr_ae hg', diffEntropy_shiftDensity,
        diffEntropy_scaleDensity logConcaveLineDensity_standardExponential habs]
    have hE_S : diffEntropy (Bridge.convDensity f g) =
        diffEntropy (Bridge.convDensity standardExponential reflectedExponential) + Real.log |a| := by
      have hconv : ∀ z, pdf1 (Bridge.convDensity f g) z =
          pdf1 (shiftDensity (c + b) (scaleDensity |a| habs
            (Bridge.convDensity standardExponential reflectedExponential))) z := fun z => by
        rw [pdf1_convDensity_congr_ae hf' hg' z, pdf1_convDensity_comm,
          pdf1_convDensity_shiftDensity, pdf1_shiftDensity, pdf1_convDensity_scaleDensity]; rfl
      rw [diffEntropy_congr_ae (Eventually.of_forall hconv), diffEntropy_shiftDensity,
        diffEntropy_scaleDensity hS_lc habs]
    rw [hN_scale _ _ hE_S, hN_scale _ _ hE_f, hN_scale _ _ hE_g, hsharp]; ring
  · set E₁ := shiftDensity b (scaleDensity |a| habs standardExponential)
    set E₂ := shiftDensity c (scaleDensity |a| habs reflectedExponential)
    have hf' : ∀ᵐ x, pdf1 f x = pdf1 E₁ x := by
      filter_upwards [hf, shift_scale_stdExp_ae |a| habs b] with x h1 h2
      rw [h1, h2, abs_of_pos ha_pos]
    have hg' : ∀ᵐ x, pdf1 g x = pdf1 E₂ x := by
      filter_upwards [hg, shift_scale_refExp_ae |a| habs c] with x h1 h2
      rw [h1, h2, abs_of_pos ha_pos]
    have hE_f : diffEntropy f = diffEntropy standardExponential + Real.log |a| := by
      rw [diffEntropy_congr_ae hf', diffEntropy_shiftDensity,
        diffEntropy_scaleDensity logConcaveLineDensity_standardExponential habs]
    have hE_g : diffEntropy g = diffEntropy reflectedExponential + Real.log |a| := by
      rw [diffEntropy_congr_ae hg', diffEntropy_shiftDensity,
        diffEntropy_scaleDensity logConcaveLineDensity_reflectedExponential habs]
    have hE_S : diffEntropy (Bridge.convDensity f g) =
        diffEntropy (Bridge.convDensity standardExponential reflectedExponential) + Real.log |a| := by
      have hconv : ∀ z, pdf1 (Bridge.convDensity f g) z =
          pdf1 (shiftDensity (b + c) (scaleDensity |a| habs
            (Bridge.convDensity standardExponential reflectedExponential))) z := fun z => by
        rw [pdf1_convDensity_congr_ae hf' hg' z, pdf1_convDensity_shiftDensity,
          pdf1_shiftDensity, pdf1_convDensity_scaleDensity]; rfl
      rw [diffEntropy_congr_ae (Eventually.of_forall hconv), diffEntropy_shiftDensity,
        diffEntropy_scaleDensity hS_lc habs]
    rw [hN_scale _ _ hE_S, hN_scale _ _ hE_f, hN_scale _ _ hE_g, hsharp]; ring

/-- Two same-orientation unit-scale exponentials have `supPdf (f * g) ≤ (Real.exp 1)⁻¹ < 1 / 2`,
so they cannot attain equality in the Laplace-tangent bound at `L = 1`. -/
lemma supPdf_same_orientation_exp_lt_half {f g : Density 1} {a b c : ℝ}
    (ha : a = 1 ∨ a = -1)
    (hf : ∀ᵐ x : ℝ, pdf1 f x = oneSidedExpPdf a b x)
    (hg : ∀ᵐ x : ℝ, pdf1 g x = oneSidedExpPdf a c x) :
    supPdf (Bridge.convDensity f g) < 1 / 2 := by
  have hbound : ∀ z : ℝ, pdf1 (Bridge.convDensity f g) z ≤ (Real.exp 1)⁻¹ := fun z => by
    rw [pdf1_convDensity]
    have hcongr : ∫ y : ℝ, pdf1 f y * pdf1 g (z - y) =
        ∫ y : ℝ, oneSidedExpPdf a b y * oneSidedExpPdf a c (z - y) := by
      refine integral_congr_ae ?_
      filter_upwards [hf, ae_comp_sub_left z hg] with y hfy hgy; rw [hfy, hgy]
    rw [hcongr]
    have hte : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-t) ≤ (Real.exp 1)⁻¹ := fun t ht => by
      have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
      calc t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rcases ha with rfl | rfl
    · by_cases hz : b ≤ z - c
      · have heq : (fun y : ℝ => oneSidedExpPdf 1 b y * oneSidedExpPdf 1 c (z - y)) =
            (Icc b (z - c)).indicator (fun _ => Real.exp (-(z - b - c))) := by
          funext y; unfold oneSidedExpPdf
          simp only [div_one, abs_one, inv_one, one_mul]
          by_cases hy : y ∈ Icc b (z - c)
          · rw [Set.indicator_of_mem hy, if_pos (by linarith [hy.1]), if_pos (by linarith [hy.2]), ← Real.exp_add]
            congr 1; ring
          · rw [Set.indicator_of_notMem hy]
            by_cases h1 : 0 ≤ y - b
            · rw [if_pos h1, if_neg (fun h => hy ⟨by linarith, by linarith⟩), mul_zero]
            · rw [if_neg h1, zero_mul]
        rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        rw [show z - c - b = z - b - c by ring]; exact hte (z - b - c) (by linarith)
      · have heq : (fun y : ℝ => oneSidedExpPdf 1 b y * oneSidedExpPdf 1 c (z - y)) = fun _ => 0 := by
          funext y; unfold oneSidedExpPdf; simp only [div_one]
          by_cases h1 : 0 ≤ y - b
          · rw [if_pos h1, if_neg (by linarith), mul_zero]
          · rw [if_neg h1, zero_mul]
        rw [heq, integral_zero]; exact (inv_pos.mpr (Real.exp_pos 1)).le
    · by_cases hz : z - c ≤ b
      · have heq : (fun y : ℝ => oneSidedExpPdf (-1) b y * oneSidedExpPdf (-1) c (z - y)) =
            (Icc (z - c) b).indicator (fun _ => Real.exp (-(b + c - z))) := by
          funext y; unfold oneSidedExpPdf
          simp only [div_neg, div_one, abs_neg, abs_one, inv_one, one_mul]
          by_cases hy : y ∈ Icc (z - c) b
          · rw [Set.indicator_of_mem hy, if_pos (by linarith [hy.2]), if_pos (by linarith [hy.1]), ← Real.exp_add]
            congr 1; ring
          · rw [Set.indicator_of_notMem hy]
            by_cases h1 : 0 ≤ -(y - b)
            · rw [if_pos h1, if_neg (fun h => hy ⟨by linarith, by linarith⟩), mul_zero]
            · rw [if_neg h1, zero_mul]
        rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        rw [show b - (z - c) = b + c - z by ring]; exact hte (b + c - z) (by linarith)
      · have heq : (fun y : ℝ => oneSidedExpPdf (-1) b y * oneSidedExpPdf (-1) c (z - y)) = fun _ => 0 := by
          funext y; unfold oneSidedExpPdf; simp only [div_neg, div_one]
          by_cases h1 : 0 ≤ -(y - b)
          · rw [if_pos h1, if_neg (by linarith), mul_zero]
          · rw [if_neg h1, zero_mul]
        rw [heq, integral_zero]; exact (inv_pos.mpr (Real.exp_pos 1)).le
  have hsup : supPdf (Bridge.convDensity f g) ≤ (Real.exp 1)⁻¹ := by
    unfold supPdf
    refine Real.sSup_le (fun _ ⟨z, _, hz⟩ => hz ▸ hbound z) (inv_pos.mpr (Real.exp_pos 1)).le
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  linarith

/-! ### Normalized analytic bounds feeding into `Scalar.normalized_ratio_le_two` -/

set_option maxHeartbeats 800000 in
/-- Under the normalization `G_Y = 1` and `G_X = r ≥ 1`, all analytic hypotheses of
`Scalar.normalized_ratio_le_two` and `Scalar.normalized_deficit_lower_bound` hold. -/
private lemma normalized_analytic_bounds {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g)
    (hGy : giniMean g = 1) (hGx_ge : 1 ≤ giniMean f) :
    let r := giniMean f
    let s := entropyScale f
    let b := entropyScale g
    let x := max (1 - s * collisionFunc f) 0
    let h := diffEntropy (Bridge.convDensity f g)
    (0 ≤ x ∧ x ≤ certificateCutoff) ∧
    r / collisionFactor x ≤ s ∧
    1 ≤ b ∧
    h ≤ 2 + Real.log (giniSumCeiling r / 2) ∧
    (laplaceScale r * supPdf (Bridge.convDensity f g) > 1 / 2 → h < 1 + Real.log (2 * laplaceScale r)) ∧
    (laplaceScale r * supPdf (Bridge.convDensity f g) ≤ 1 / 2 → h ≤ tangentEntropyBound r x s) := by
  intro r s b x h
  have hS := logConcave_conv hf hg
  obtain ⟨⟨hx0, hx_e⟩, hG_f, _⟩ := gini_entropy_inequality hf
  obtain ⟨⟨hy0, hy_e⟩, hG_g, _⟩ := gini_entropy_inequality hg
  have hx_cut : x ≤ certificateCutoff := by
    unfold certificateCutoff
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he2 : (73 / 100 : ℝ) < 2 / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]
      have he_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith
    linarith
  have hd_pos : 0 < collisionFactor x := by
    unfold collisionFactor
    have : x ≤ 27 / 100 := hx_cut
    nlinarith [sq_nonneg x]
  have hs_ge : r / collisionFactor x ≤ s := (div_le_iff₀ hd_pos).mpr (by simpa [collisionFactor] using hG_f)
  have hb_ge : 1 ≤ b := by
    have : 1 - max (1 - b * collisionFunc g) 0 ^ 2 / 9 ≤ 1 := by nlinarith [sq_nonneg (max (1 - b * collisionFunc g) 0)]
    have hb_pos : 0 < b := entropyScale_pos g
    nlinarith [hG_g, hGy]
  -- 1. `h ≤ 2 + log (giniSumCeiling r / 2)` from Lemma 6(a), Lemma 7, Lemma 8:
  have hG_bound : h ≤ 2 + Real.log (giniSumCeiling r / 2) := by
    have h6a := entropy_le_two_add_log_gini hS
    have h7 := (sum_survival_identities hf hg).1
    have h8 := survivalOverlap_ge_harmonic hf hg
    have hGS_pos : 0 < giniMean (Bridge.convDensity f g) := by
      obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hS
      have hSS := survivalOverlap_pos hS hS
      have hle : survivalOverlap (Bridge.convDensity f g) (Bridge.convDensity f g) ≤ giniMean (Bridge.convDensity f g) := by
        rw [← hU_val]
        exact setIntegral_mono_on (survivalOverlap_integrable hS) hU_int
          measurableSet_Ioi fun t ht => by
            nlinarith [symSurv_nonneg (Bridge.convDensity f g) t, symSurv_le_one (Bridge.convDensity f g) (show 0 < t from ht).le]
      linarith
    have hGS_le : giniMean (Bridge.convDensity f g) ≤ giniSumCeiling r := by
      rw [h7, hGy]
      have h8' : r / (r + 1) ≤ survivalOverlap f g := by simpa [hGy] using h8
      unfold giniSumCeiling
      have hr1 : 0 < r + 1 := by linarith
      have : r + 1 - r / (r + 1) = (r ^ 2 + r + 1) / (r + 1) := by field_simp [hr1.ne']; ring
      linarith
    calc h ≤ 2 + Real.log (giniMean (Bridge.convDensity f g) / 2) := h6a
      _ ≤ 2 + Real.log (giniSumCeiling r / 2) := by
          have hpos2 : 0 < giniMean (Bridge.convDensity f g) / 2 := half_pos hGS_pos
          linarith [Real.log_le_log hpos2 (div_le_div_of_nonneg_right hGS_le (by norm_num))]
  -- 2. Mode bound: if `L * M_S > 1 / 2`, then `h < 1 + log (2 * L)`:
  have hmode : laplaceScale r * supPdf (Bridge.convDensity f g) > 1 / 2 → h < 1 + Real.log (2 * laplaceScale r) := by
    intro hLM
    have hL_pos : 0 < laplaceScale r := by unfold laplaceScale; linarith
    have hM_pos : 0 < supPdf (Bridge.convDensity f g) := supPdf_pos hS
    have h4 := (logConcave_entropy_sup_bounds hS).2
    have hlog : -Real.log (supPdf (Bridge.convDensity f g)) < Real.log (2 * laplaceScale r) := by
      rw [neg_lt, ← Real.log_inv]
      apply Real.log_lt_log (inv_pos.mpr (by positivity))
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith
    linarith
  -- 3. Tangent bound: if `L * M_S ≤ 1 / 2`, then `h ≤ tangentEntropyBound r x s`:
  have htan : laplaceScale r * supPdf (Bridge.convDensity f g) ≤ 1 / 2 → h ≤ tangentEntropyBound r x s := by
    intro hLM
    set L := laplaceScale r
    have hL_pos : 0 < L := by unfold L laplaceScale; linarith
    have hL_ge1 : 1 ≤ L := by unfold L laplaceScale; linarith
    have hL_le_r : L ≤ r := by unfold L laplaceScale; linarith
    have h6b := (entropy_le_laplace_tangent hS hL_pos hLM).1
    have h7 := (sum_survival_identities hf hg).1
    obtain ⟨hsum, ha1_lo, ha1_hi, ha2_lo, ha2_hi, hTS_ge⟩ := hazard_bounds hf hg
    set H := survivalOverlap f g
    set a₁ := (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * symSurv g t) / H
    set a₂ := (∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t)) / H
    have hH_pos : 0 < H := survivalOverlap_pos hf hg
    have ha1_pos : 0 < a₁ := by
      have h5 := logConcave_scale_collision_ge hf
      have hs_pos : 0 < entropyScale f := entropyScale_pos f
      have : 0 < 2 / Real.exp 1 := by positivity
      have hT_pos : 0 < collisionFunc f := by nlinarith
      linarith
    have ha2_pos : 0 < a₂ := by
      have h5 := logConcave_scale_collision_ge hg
      have hb_pos : 0 < entropyScale g := entropyScale_pos g
      have : 0 < 2 / Real.exp 1 := by positivity
      have hT_pos : 0 < collisionFunc g := by nlinarith
      linarith
    have ha2_le1 : a₂ ≤ 1 := by simpa [hGy] using ha2_hi
    have hLa1 : L * a₁ ≤ 1 := by
      have hr_pos : 0 < r := by linarith
      calc L * a₁ ≤ L * (1 / r) := mul_le_mul_of_nonneg_left ha1_hi hL_pos.le
        _ = L / r := by ring
        _ ≤ 1 := (div_le_one hr_pos).mpr hL_le_r
    have hF1 : (1 + L ^ 2 * a₁ * a₂) / (a₁ + a₂) ≤ H + L ^ 2 * collisionFunc (Bridge.convDensity f g) := by
      have hH_eq : H = 1 / (a₁ + a₂) := by rw [hsum, one_div_one_div]
      have hstep : (1 + L ^ 2 * a₁ * a₂) / (a₁ + a₂) = H + L ^ 2 * (H * a₁ * a₂) := by
        rw [hH_eq]; field_simp [(add_pos ha1_pos ha2_pos).ne']
      rw [hstep]
      nlinarith [sq_nonneg L]
    have hF2 : (1 + L ^ 2 * a₁) / (a₁ + 1) ≤ (1 + L ^ 2 * a₁ * a₂) / (a₁ + a₂) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ (1 - L ^ 2 * a₁ ^ 2) * (1 - a₂) :=
        mul_nonneg (by nlinarith [sq_nonneg (L * a₁), mul_nonneg hL_pos.le ha1_pos.le]) (by linarith)
      nlinarith
    set t := (1 - x) / s
    have hs_pos : 0 < s := entropyScale_pos f
    have ht_nn : 0 ≤ t := div_nonneg (by unfold certificateCutoff at hx_cut; linarith) hs_pos.le
    have ht_le_T : t ≤ collisionFunc f := by
      rw [div_le_iff₀ hs_pos]
      have hmax : 1 - s * collisionFunc f ≤ x := le_max_left _ _
      linarith
    have ht_le_a1 : t ≤ a₁ := ht_le_T.trans ha1_lo
    have hF3 : (1 + L ^ 2 * t) / (1 + t) ≤ (1 + L ^ 2 * a₁) / (a₁ + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ (L ^ 2 - 1) * (a₁ - t) := mul_nonneg (by nlinarith) (by linarith)
      nlinarith
    have hcomb : (1 + L ^ 2 * t) / (1 + t) ≤ H + L ^ 2 * collisionFunc (Bridge.convDensity f g) :=
      hF3.trans (hF2.trans hF1)
    have halg : r + 1 - (1 + L ^ 2 * t) / (1 + t) =
        r + (1 - L ^ 2) * ((1 - x) / (s + (1 - x))) := by
      have ht1 : 0 < 1 + t := by positivity
      have hsx : 0 < s + (1 - x) := by unfold certificateCutoff at hx_cut; linarith
      have ht_eq : t / (1 + t) = (1 - x) / (s + (1 - x)) := by
        dsimp only [t]; field_simp [hs_pos.ne', ht1.ne', hsx.ne']
      calc r + 1 - (1 + L ^ 2 * t) / (1 + t)
          = r + (1 - L ^ 2) * (t / (1 + t)) := by field_simp [ht1.ne']; ring
        _ = r + (1 - L ^ 2) * ((1 - x) / (s + (1 - x))) := by rw [ht_eq]
    unfold tangentEntropyBound
    have hGS_sub : giniMean (Bridge.convDensity f g) - L ^ 2 * collisionFunc (Bridge.convDensity f g) ≤
        r + (1 - L ^ 2) * ((1 - x) / (s + (1 - x))) := by
      rw [h7, hGy, ← halg]; linarith
    have hdiv := div_le_div_of_nonneg_right hGS_sub (by positivity : (0 : ℝ) ≤ 2 * L)
    linarith
  exact ⟨⟨hx0, hx_cut⟩, hs_ge, hb_ge, hG_bound, hmode, htan⟩

/-! ### Theorem 1 (`thm:main`): Sharp Reverse Entropy Power Inequality -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (`thm:main`, Sharp Reverse Entropy Power Inequality):**
For independent real log-concave random variables `X` and `Y` with densities `f` and `g`,
`N(X + Y) ≤ 2 (N(X) + N(Y))`, with equality if and only if there exist `a ≠ 0` and `b, c ∈ ℝ`
such that `f =ᵐ oneSidedExpPdf a b` and `g =ᵐ oneSidedExpPdf (-a) c`. -/
theorem reverse_epi_log_concave {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    entropyPower (Bridge.convDensity f g) ≤ 2 * (entropyPower f + entropyPower g) ∧
    (entropyPower (Bridge.convDensity f g) = 2 * (entropyPower f + entropyPower g) ↔
      ∃ (a b c : ℝ), a ≠ 0 ∧
        (∀ᵐ x : ℝ, pdf1 f x = oneSidedExpPdf a b x) ∧
        (∀ᵐ x : ℝ, pdf1 g x = oneSidedExpPdf (-a) c x)) := by
  have hordered : ∀ (p q : Density 1), LogConcaveLineDensity p → LogConcaveLineDensity q →
      giniMean q ≤ giniMean p →
      entropyPower (Bridge.convDensity p q) ≤ 2 * (entropyPower p + entropyPower q) ∧
      (entropyPower (Bridge.convDensity p q) = 2 * (entropyPower p + entropyPower q) →
        ∃ (a b c : ℝ), a ≠ 0 ∧
          (∀ᵐ x : ℝ, pdf1 p x = oneSidedExpPdf a b x) ∧
          (∀ᵐ x : ℝ, pdf1 q x = oneSidedExpPdf (-a) c x)) := by
    intro p q hp hq hG_le
    have hGq_pos : 0 < giniMean q := by
      have h1 := survivalOverlap_pos hq hq
      obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hq
      have hle : survivalOverlap q q ≤ giniMean q := by
        rw [← hU_val]
        exact setIntegral_mono_on (survivalOverlap_integrable hq) hU_int measurableSet_Ioi fun t ht => by
          nlinarith [symSurv_nonneg q t, symSurv_le_one q (show 0 < t from ht).le]
      linarith
    set c := (giniMean q)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hGq_pos
    set p' := scaleDensity c hc_pos p
    set q' := scaleDensity c hc_pos q
    have hp' : LogConcaveLineDensity p' := logConcave_scaleDensity hp hc_pos
    have hq' : LogConcaveLineDensity q' := logConcave_scaleDensity hq hc_pos
    have hGq' : giniMean q' = 1 := by
      rw [giniMean_scaleDensity q hc_pos]; exact inv_mul_cancel₀ hGq_pos.ne'
    have hGp' : 1 ≤ giniMean p' := by
      rw [giniMean_scaleDensity p hc_pos, ← hGq', giniMean_scaleDensity q hc_pos]
      exact mul_le_mul_of_nonneg_left hG_le hc_pos.le
    have hratio_eq : entropyPower (Bridge.convDensity p q) / (entropyPower p + entropyPower q) =
        entropyRatio (diffEntropy (Bridge.convDensity p' q')) (entropyScale p') (entropyScale q') := by
      rw [entropyPower_ratio_eq p q]
      have hS_eq : diffEntropy (Bridge.convDensity p' q') =
          diffEntropy (Bridge.convDensity p q) + Real.log c := by
        rw [diffEntropy_congr_ae (Eventually.of_forall (pdf1_convDensity_scaleDensity c hc_pos p q)),
          diffEntropy_scaleDensity (logConcave_conv hp hq) hc_pos]
      unfold entropyRatio
      rw [entropyScale_scaleDensity hp hc_pos, entropyScale_scaleDensity hq hc_pos, hS_eq]
      have hexp : Real.exp (2 * (diffEntropy (Bridge.convDensity p q) + Real.log c) - 2) =
          c ^ 2 * Real.exp (2 * diffEntropy (Bridge.convDensity p q) - 2) := by
        rw [show 2 * (diffEntropy (Bridge.convDensity p q) + Real.log c) - 2 =
          (2 * diffEntropy (Bridge.convDensity p q) - 2) + (Real.log c + Real.log c) by ring,
          Real.exp_add, Real.exp_add, Real.exp_log hc_pos]; ring
      rw [hexp]
      have hden : (c * entropyScale p) ^ 2 + (c * entropyScale q) ^ 2 =
          c ^ 2 * (entropyScale p ^ 2 + entropyScale q ^ 2) := by ring
      rw [hden, mul_div_mul_left _ _ (sq_pos_of_pos hc_pos).ne']
    obtain ⟨⟨hx0, hx_cut⟩, hs_ge, hb_ge, hG_bound, hmode, htan⟩ :=
      normalized_analytic_bounds hp' hq' hGq' hGp'
    have hupper : diffEntropy (Bridge.convDensity p' q') < 1 + Real.log (2 * laplaceScale (giniMean p')) ∨
        diffEntropy (Bridge.convDensity p' q') ≤ tangentEntropyBound (giniMean p')
          (max (1 - entropyScale p' * collisionFunc p') 0) (entropyScale p') := by
      by_cases hLM : laplaceScale (giniMean p') * supPdf (Bridge.convDensity p' q') ≤ 1 / 2
      · exact Or.inr (htan hLM)
      · exact Or.inl (hmode (lt_of_not_ge hLM))
    obtain ⟨hle2, heq2⟩ := normalized_ratio_le_two hGp' hx0 hx_cut hs_ge hb_ge hG_bound hupper
    have hden_pos : 0 < entropyPower p + entropyPower q := add_pos (entropyPower_pos p) (entropyPower_pos q)
    refine ⟨(div_le_iff₀ hden_pos).mp (hratio_eq.trans_le hle2), ?_⟩
    intro heq
    have hrat2 : entropyRatio (diffEntropy (Bridge.convDensity p' q')) (entropyScale p') (entropyScale q') = 2 := by
      rw [← hratio_eq, heq, mul_div_cancel_right₀ _ hden_pos.ne']
    obtain ⟨hr1, hx0_eq, hs1, hb1⟩ := heq2 hrat2
    obtain ⟨_, _, hGp'_iff⟩ := gini_entropy_inequality hp'
    obtain ⟨_, _, hGq'_iff⟩ := gini_entropy_inequality hq'
    obtain ⟨a₁, b₁, ha₁, hp'_exp⟩ := hGp'_iff.mp (hr1.trans hs1.symm)
    obtain ⟨a₂, b₂, ha₂, hq'_exp⟩ := hGq'_iff.mp (hGq'.trans hb1.symm)
    have ha1_abs : |a₁| = 1 := (entropyScale_oneSidedExp ha₁ hp'_exp).symm.trans hs1
    have ha2_abs : |a₂| = 1 := (entropyScale_oneSidedExp ha₂ hq'_exp).symm.trans hb1
    have ha1_pm : a₁ = 1 ∨ a₁ = -1 := abs_eq (by norm_num) |>.mp ha1_abs
    have ha2_pm : a₂ = 1 ∨ a₂ = -1 := abs_eq (by norm_num) |>.mp ha2_abs
    have hopp : a₂ = -a₁ := by
      by_contra hne
      have hsame : a₂ = a₁ := by
        rcases ha1_pm with h1 | h1 <;> rcases ha2_pm with h2 | h2 <;> subst h1 <;> subst h2
        · rfl
        · exfalso; exact hne (by norm_num)
        · exfalso; exact hne (by norm_num)
        · rfl
      subst hsame
      have hsup_lt := supPdf_same_orientation_exp_lt_half ha1_pm hp'_exp hq'_exp
      have hLM : (1 : ℝ) * supPdf (Bridge.convDensity p' q') ≤ 1 / 2 := by linarith
      have hhS : diffEntropy (Bridge.convDensity p' q') = 1 + Real.log 2 := by
        unfold entropyRatio at hrat2
        rw [hs1, hb1] at hrat2
        have h1 : Real.exp (2 * diffEntropy (Bridge.convDensity p' q') - 2) = 4 := by linarith
        have h2 : Real.exp (2 * (1 + Real.log 2) - 2) = 4 := by
          rw [show 2 * (1 + Real.log 2) - 2 = Real.log 2 + Real.log 2 by ring,
            Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        linarith [Real.exp_injective (h1.trans h2.symm)]
      have hS' := logConcave_conv hp' hq'
      obtain ⟨htan_le, htan_iff⟩ := entropy_le_laplace_tangent hS' (by norm_num : (0 : ℝ) < 1) hLM
      have hG_T_le : (giniMean (Bridge.convDensity p' q') - 1 ^ 2 * collisionFunc (Bridge.convDensity p' q')) / (2 * 1) ≤ 1 / 2 := by
        have h7 := (sum_survival_identities hp' hq').1
        obtain ⟨hsum, ha1_lo, ha1_hi, ha2_lo, ha2_hi, hTS_ge⟩ := hazard_bounds hp' hq'
        set H := survivalOverlap p' q'
        have hH_pos : 0 < H := survivalOverlap_pos hp' hq'
        set α1 := (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity p') t) * symSurv q' t) / H
        set α2 := (∫ t in Ioi (0 : ℝ), symSurv p' t * (2 * pdf1 (diffDensity q') t)) / H
        have hα1_le1 : α1 ≤ 1 := by simpa [hr1] using ha1_hi
        have hα2_le1 : α2 ≤ 1 := by simpa [hGq'] using ha2_hi
        have hα1_pos : 0 < α1 := by
          have := logConcave_scale_collision_ge hp'
          have : 0 < 2 / Real.exp 1 := by positivity
          have : 0 < entropyScale p' := entropyScale_pos p'
          nlinarith
        have hα2_pos : 0 < α2 := by
          have := logConcave_scale_collision_ge hq'
          have : 0 < 2 / Real.exp 1 := by positivity
          have : 0 < entropyScale q' := entropyScale_pos q'
          nlinarith
        have hHT : 1 ≤ H + collisionFunc (Bridge.convDensity p' q') := by
          have hH_eq : H = 1 / (α1 + α2) := by rw [hsum, one_div_one_div]
          have h1 : (1 + α1 * α2) / (α1 + α2) ≤ H + collisionFunc (Bridge.convDensity p' q') := by
            have hstep : (1 + α1 * α2) / (α1 + α2) = H + H * α1 * α2 := by
              rw [hH_eq]; field_simp [(add_pos hα1_pos hα2_pos).ne']
            linarith
          have h2 : 1 ≤ (1 + α1 * α2) / (α1 + α2) := by
            rw [le_div_iff₀ (add_pos hα1_pos hα2_pos)]
            nlinarith [mul_nonneg (show 0 ≤ 1 - α1 by linarith) (show 0 ≤ 1 - α2 by linarith)]
          linarith
        rw [h7, hr1, hGq']; linarith
      have htan_eq : diffEntropy (Bridge.convDensity p' q') =
          Real.log (2 * 1) + 1 / 2 + (giniMean (Bridge.convDensity p' q') - 1 ^ 2 * collisionFunc (Bridge.convDensity p' q')) / (2 * 1) := by
        rw [mul_one] at htan_le ⊢
        linarith
      have hq_half := htan_iff.mp htan_eq (1 / 2) (by constructor <;> norm_num)
      rw [one_mul, min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2)] at hq_half
      have hle_sup : densityQuantile (Bridge.convDensity p' q') (1 / 2) ≤ supPdf (Bridge.convDensity p' q') :=
        pdf1_le_supPdf hS' _
      linarith
    -- Undo scaling `c`: `pdf1 p x = c * pdf1 p' (c * x)` and `c * oneSidedExpPdf a b (c * x) = oneSidedExpPdf (a / c) (b / c) x`:
    have hunscale : ∀ (d : Density 1) (a b : ℝ), a ≠ 0 →
        (∀ᵐ x, pdf1 (scaleDensity c hc_pos d) x = oneSidedExpPdf a b x) →
        ∀ᵐ x, pdf1 d x = oneSidedExpPdf (a / c) (b / c) x := by
      intro d a b ha hd
      filter_upwards [ae_comp_mul_left hc_pos.ne' hd] with x hx
      rw [pdf1_scaleDensity, mul_div_cancel_left₀ _ hc_pos.ne'] at hx
      have h1 : pdf1 d x = c * oneSidedExpPdf a b (c * x) := by
        have := congrArg (fun t => c * t) hx
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
        exact this
      rw [h1]; unfold oneSidedExpPdf
      have harg : (c * x - b) / a = (x - b / c) / (a / c) := by field_simp [hc_pos.ne', ha]
      rw [harg]
      by_cases hcond : 0 ≤ (x - b / c) / (a / c)
      · rw [if_pos hcond, if_pos hcond, abs_div, abs_of_pos hc_pos, inv_div]
        field_simp [hc_pos.ne', (abs_pos.mpr ha).ne']
      · rw [if_neg hcond, if_neg hcond, mul_zero]
    refine ⟨a₁ / c, b₁ / c, b₂ / c, div_ne_zero ha₁ hc_pos.ne', hunscale p a₁ b₁ ha₁ hp'_exp, ?_⟩
    rw [show -(a₁ / c) = (-a₁) / c by ring]
    exact hunscale q (-a₁) b₂ (neg_ne_zero.mpr ha₁) (by simpa [hopp] using hq'_exp)
  rcases le_total (giniMean g) (giniMean f) with hle | hle
  · obtain ⟨hineq, hfwd⟩ := hordered f g hf hg hle
    exact ⟨hineq, ⟨hfwd, fun ⟨a, b, c, ha, hfa, hga⟩ => opposite_exp_pair_equality ha hfa hga⟩⟩
  · obtain ⟨hineq, hfwd⟩ := hordered g f hg hf hle
    have hcomm : entropyPower (Bridge.convDensity f g) = entropyPower (Bridge.convDensity g f) := by
      unfold entropyPower
      rw [diffEntropy_congr_ae (Eventually.of_forall (pdf1_convDensity_comm f g))]
    rw [hcomm, add_comm (entropyPower f) (entropyPower g)]
    refine ⟨hineq, ⟨fun heq => ?_, fun ⟨a, b, c, ha, hfa, hga⟩ => ?_⟩⟩
    · obtain ⟨a, b, c, ha, hga, hfa⟩ := hfwd heq
      exact ⟨-a, c, b, neg_ne_zero.mpr ha, hfa, by simpa using hga⟩
    · rw [← hcomm, add_comm (entropyPower g) (entropyPower f)]
      exact opposite_exp_pair_equality ha hfa hga

/-! ### Corollary 1 (`cor:max`): Two-Law Entropic Rogers–Shephard Inequality -/

/-- **Corollary 1 (`cor:max`):** For independent real log-concave random variables `X` and `Y`,
`h(X + Y) ≤ max {h(X), h(Y)} + log 2`, with equality exactly in the cases of equality of
Theorem 1. -/
theorem max_entropy_log_concave {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    diffEntropy (Bridge.convDensity f g) ≤ max (diffEntropy f) (diffEntropy g) + Real.log 2 ∧
    (diffEntropy (Bridge.convDensity f g) = max (diffEntropy f) (diffEntropy g) + Real.log 2 ↔
      ∃ (a b c : ℝ), a ≠ 0 ∧
        (∀ᵐ x : ℝ, pdf1 f x = oneSidedExpPdf a b x) ∧
        (∀ᵐ x : ℝ, pdf1 g x = oneSidedExpPdf (-a) c x)) := by
  obtain ⟨hN, hN_iff⟩ := reverse_epi_log_concave hf hg
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hE : Real.exp (2 * diffEntropy (Bridge.convDensity f g)) ≤
      2 * (Real.exp (2 * diffEntropy f) + Real.exp (2 * diffEntropy g)) := by
    unfold entropyPower at hN; simp only [Nat.cast_one, div_one] at hN
    have hmul := mul_le_mul_of_nonneg_right hN hc.le
    field_simp [hc.ne'] at hmul; linarith
  obtain ⟨hle, hiff⟩ := max_entropy_of_reverse_power hE
  refine ⟨hle, ⟨fun heq => ?_, fun ⟨a, b, c, ha, hfa, hga⟩ => ?_⟩⟩
  · obtain ⟨_, hE_eq⟩ := hiff.mp heq
    have hN_eq : entropyPower (Bridge.convDensity f g) = 2 * (entropyPower f + entropyPower g) := by
      unfold entropyPower; simp only [Nat.cast_one, div_one, hE_eq]; ring
    exact hN_iff.mp hN_eq
  · have hN_eq : entropyPower (Bridge.convDensity f g) = 2 * (entropyPower f + entropyPower g) :=
      hN_iff.mpr ⟨a, b, c, ha, hfa, hga⟩
    have hE_eq : Real.exp (2 * diffEntropy (Bridge.convDensity f g)) =
        2 * (Real.exp (2 * diffEntropy f) + Real.exp (2 * diffEntropy g)) := by
      unfold entropyPower at hN_eq; simp only [Nat.cast_one, div_one] at hN_eq
      have hmul := congrArg (fun t => t * (2 * Real.pi * Real.exp 1)) hN_eq
      field_simp [hc.ne'] at hmul; linarith
    have hEnt_eq : diffEntropy f = diffEntropy g := by
      have hs1 := entropyScale_oneSidedExp ha hfa
      have hs2 := entropyScale_oneSidedExp (neg_ne_zero.mpr ha) hga
      rw [abs_neg] at hs2
      unfold entropyScale at hs1 hs2
      linarith [Real.exp_injective (hs1.trans hs2.symm)]
    exact hiff.mpr ⟨hEnt_eq, hE_eq⟩

/-! ### Proposition 1 (`prop:quant`): Quantitative Near-Equality -/

set_option maxHeartbeats 800000 in
/-- **Proposition 1 (`prop:quant`):** Let `X, Y` be independent with log-concave densities,
labeled so that `G_X ≥ G_Y`, and suppose `ρ(X, Y) = 2(1 - ε)` with `0 ≤ ε ≤ 10⁻⁴`. Then
`G_X / G_Y - 1 ≤ 14 √ε`, `1 - G_X / s_X ≤ 25 ε`, and `1 - G_Y / s_Y ≤ 3 ε`. -/
theorem quantitative_near_equality {f g : Density 1} {ε : ℝ}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g)
    (hG_ge : giniMean g ≤ giniMean f)
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 10000)
    (hρ : entropyPower (Bridge.convDensity f g) / (entropyPower f + entropyPower g) = 2 * (1 - ε)) :
    giniMean f / giniMean g - 1 ≤ 14 * Real.sqrt ε ∧
    1 - giniMean f / entropyScale f ≤ 25 * ε ∧
    1 - giniMean g / entropyScale g ≤ 3 * ε := by
  have hGy_pos : 0 < giniMean g := by
    have h1 := survivalOverlap_pos hg hg
    obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hg
    have hle : survivalOverlap g g ≤ giniMean g := by
      rw [← hU_val]
      exact setIntegral_mono_on (survivalOverlap_integrable hg) hU_int measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg g t, symSurv_le_one g (show 0 < t from ht).le]
    linarith
  set c := (giniMean g)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hGy_pos
  set f' := scaleDensity c hc_pos f
  set g' := scaleDensity c hc_pos g
  have hf' : LogConcaveLineDensity f' := logConcave_scaleDensity hf hc_pos
  have hg' : LogConcaveLineDensity g' := logConcave_scaleDensity hg hc_pos
  have hGy' : giniMean g' = 1 := by
    rw [giniMean_scaleDensity g hc_pos]; exact inv_mul_cancel₀ hGy_pos.ne'
  set r := giniMean f'
  set s := entropyScale f'
  set b := entropyScale g'
  set x := max (1 - s * collisionFunc f') 0
  set h := diffEntropy (Bridge.convDensity f' g')
  have hr_eq : r = giniMean f / giniMean g := by
    dsimp only [r, f', c]; rw [giniMean_scaleDensity f hc_pos, inv_mul_eq_div]
  have hr_s : r / s = giniMean f / entropyScale f := by
    dsimp only [r, s, f', c]
    rw [giniMean_scaleDensity f hc_pos, entropyScale_scaleDensity hf hc_pos, mul_div_mul_left _ _ hc_pos.ne']
  have hb_inv : 1 / b = giniMean g / entropyScale g := by
    dsimp only [b, g', c]
    rw [entropyScale_scaleDensity hg hc_pos, ← hGy', giniMean_scaleDensity g hc_pos,
      mul_div_mul_left _ _ hc_pos.ne']
  have hr_ge1 : 1 ≤ r := by
    rw [hr_eq]; exact (one_le_div hGy_pos).mpr hG_ge
  have hrat : entropyRatio h s b = 2 * (1 - ε) := by
    rw [← hρ, entropyPower_ratio_eq f g]
    have hS_eq : h = diffEntropy (Bridge.convDensity f g) + Real.log c := by
      dsimp only [h]
      rw [diffEntropy_congr_ae (Eventually.of_forall (pdf1_convDensity_scaleDensity c hc_pos f g)),
        diffEntropy_scaleDensity (logConcave_conv hf hg) hc_pos]
    unfold entropyRatio
    rw [show s = c * entropyScale f from entropyScale_scaleDensity hf hc_pos,
      show b = c * entropyScale g from entropyScale_scaleDensity hg hc_pos, hS_eq]
    have hexp : Real.exp (2 * (diffEntropy (Bridge.convDensity f g) + Real.log c) - 2) =
        c ^ 2 * Real.exp (2 * diffEntropy (Bridge.convDensity f g) - 2) := by
      rw [show 2 * (diffEntropy (Bridge.convDensity f g) + Real.log c) - 2 =
        (2 * diffEntropy (Bridge.convDensity f g) - 2) + (Real.log c + Real.log c) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hc_pos]; ring
    rw [hexp]
    have hden : (c * entropyScale f) ^ 2 + (c * entropyScale g) ^ 2 =
        c ^ 2 * (entropyScale f ^ 2 + entropyScale g ^ 2) := by ring
    rw [hden, mul_div_mul_left _ _ (sq_pos_of_pos hc_pos).ne']
  rw [← hr_eq, ← hr_s, ← hb_inv]
  obtain ⟨⟨hx0, hx_cut⟩, hs_ge, hb_ge, hG_bound, hmode, htan⟩ :=
    normalized_analytic_bounds hf' hg' hGy' hr_ge1
  have hd_pos : 0 < collisionFactor x := by
    unfold collisionFactor; have : x ≤ 27 / 100 := hx_cut; nlinarith [sq_nonneg x]
  have hd_le1 : collisionFactor x ≤ 1 := by unfold collisionFactor; nlinarith [sq_nonneg x]
  have hs_ge_r : r ≤ s := by
    have := (div_le_iff₀ hd_pos).mp hs_ge
    nlinarith
  have hs_pos : 0 < s := by linarith
  have hb_pos : 0 < b := by linarith
  have hr_lt : r < 9 / 4 := by
    by_contra hge; push Not at hge
    have hG_pos : 0 < giniSumCeiling r := by unfold giniSumCeiling; positivity
    have hsc : r ^ 2 + 1 ≤ s ^ 2 + b ^ 2 := by nlinarith
    have hexp : Real.exp (2 * h - 2) ≤ (Real.exp 1) ^ 2 * (giniSumCeiling r / 2) ^ 2 := by
      calc Real.exp (2 * h - 2) ≤ Real.exp (2 * (2 + Real.log (giniSumCeiling r / 2)) - 2) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ 2 * (giniSumCeiling r / 2) ^ 2 := by
            rw [show 2 * (2 + Real.log (giniSumCeiling r / 2)) - 2 =
              (1 + Real.log (giniSumCeiling r / 2)) + (1 + Real.log (giniSumCeiling r / 2)) by ring,
              Real.exp_add, Real.exp_add, Real.exp_log (by positivity : 0 < giniSumCeiling r / 2)]; ring
    have he : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : giniSumCeiling r ^ 2 / (r ^ 2 + 1) ≤ 17689 / 16393 := by
      let u := r - 9 / 4
      have hu : 0 ≤ u := sub_nonneg.mpr hge
      have hp : 0 ≤ 1296 * u ^ 4 + 14256 * u ^ 3 + 43061 * u ^ 2 + (77805 / 2) * u := by positivity
      have he1 : 1296 * (r + 1) ^ 2 * (r ^ 2 + 1) - 16393 * r ^ 2 =
          1296 * u ^ 4 + 14256 * u ^ 3 + 43061 * u ^ 2 + (77805 / 2) * u := by dsimp [u]; ring
      have he' : 16393 * (r ^ 2 + r + 1) ^ 2 ≤ 17689 * ((r + 1) ^ 2 * (r ^ 2 + 1)) := by nlinarith only [he1, hp]
      unfold giniSumCeiling; rw [div_pow, div_div]
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16393)).mpr
      simpa [mul_comm] using he'
    have hlt : entropyRatio h s b < 499 / 250 := by
      unfold entropyRatio
      calc Real.exp (2 * h - 2) / (s ^ 2 + b ^ 2)
          ≤ ((Real.exp 1) ^ 2 * (giniSumCeiling r / 2) ^ 2) / (s ^ 2 + b ^ 2) :=
            div_le_div_of_nonneg_right hexp (by positivity)
        _ ≤ ((Real.exp 1) ^ 2 * (giniSumCeiling r / 2) ^ 2) / (r ^ 2 + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsc
        _ = ((Real.exp 1) ^ 2 / 4) * (giniSumCeiling r ^ 2 / (r ^ 2 + 1)) := by ring
        _ ≤ ((Real.exp 1) ^ 2 / 4) * (17689 / 16393) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ < ((68 / 25 : ℝ) ^ 2 / 4) * (17689 / 16393) := by
            have he' : Real.exp 1 ^ 2 < (68 / 25 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
            linarith
        _ < 499 / 250 := by norm_num
    linarith
  by_cases hLM : laplaceScale r * supPdf (Bridge.convDensity f' g') > 1 / 2
  · have hh_lt := hmode hLM
    set L := laplaceScale r
    have hL_pos : 0 < L := by unfold L laplaceScale; linarith
    have hL_le : L ≤ 17 / 12 := by unfold L laplaceScale; linarith
    have hexp_lt : Real.exp (2 * h - 2) < 4 * L ^ 2 := by
      calc Real.exp (2 * h - 2) < Real.exp (Real.log (2 * L) + Real.log (2 * L)) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = 4 * L ^ 2 := by rw [Real.exp_add, Real.exp_log (by positivity)]; ring
    have h2 : 2 * (1 - ε) * (s ^ 2 + b ^ 2) < 4 * L ^ 2 := by
      unfold entropyRatio at hrat
      have := (div_eq_iff (by positivity : s ^ 2 + b ^ 2 ≠ 0)).mp hrat
      linarith
    have hsum_lt : (s ^ 2 - r ^ 2) + (b ^ 2 - 1) + (r ^ 2 + 1 - 2 * L ^ 2) < 41 / 10 * ε := by
      have h1 : (s ^ 2 + b ^ 2) - 2 * L ^ 2 < 2 * L ^ 2 * ε / (1 - ε) := by
        have h1m : 0 < 1 - ε := by linarith
        rw [lt_div_iff₀ h1m]; nlinarith
      have h2' : 2 * L ^ 2 * ε / (1 - ε) ≤ 41 / 10 * ε := by
        have h1m : 0 < 1 - ε := by linarith
        rw [div_le_iff₀ h1m]
        have : 2 * L ^ 2 ≤ 2 * (17 / 12) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hsr : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith
    have hb1 : 0 ≤ b ^ 2 - 1 := by nlinarith
    have hrL : 2 / 3 * (r - 1) ≤ r ^ 2 + 1 - 2 * L ^ 2 := by
      have hid : r ^ 2 + 1 - 2 * L ^ 2 = (7 * r - 1) * (r - 1) / 9 := by unfold L laplaceScale; ring
      rw [hid]; nlinarith
    have hr_sub : r - 1 < 615 / 100 * ε := by linarith
    have hs_sub : s - r < 205 / 100 * ε := by nlinarith
    have hb_sub : b - 1 < 205 / 100 * ε := by nlinarith
    have hsqrt_le : ε ≤ Real.sqrt ε := by
      have h1 : ε ≤ 1 := by linarith
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0).symm
        _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg ε)
        _ = Real.sqrt ε := one_mul _
    refine ⟨by linarith, ?_, ?_⟩
    · have h1 : 1 - r / s = (s - r) / s := by field_simp [hs_pos.ne']
      have h2 : (s - r) / s ≤ s - r := div_le_self (by linarith) (by linarith)
      linarith
    · have h1 : 1 - 1 / b = (b - 1) / b := by field_simp [hb_pos.ne']
      have h2 : (b - 1) / b ≤ b - 1 := div_le_self (by linarith) hb_ge
      linarith
  · push Not at hLM
    have hdef := normalized_deficit_lower_bound hr_ge1 hr_lt.le hx0 hx_cut hs_ge hb_ge (htan hLM)
    rw [hrat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hdef
    have hlog_le : -Real.log (1 - ε) ≤ 2 * ε := by
      have h1m : 0 < 1 - ε := by linarith
      rw [neg_le, ← Real.log_exp (-(2 * ε))]
      apply Real.log_le_log (Real.exp_pos _)
      rw [Real.exp_neg]
      have h3 : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by nlinarith)
    set L := laplaceScale r
    set A₀ := numeratorA r x
    set B₀ := numeratorB r x
    set c₀ := correctedCollision x
    set denom := (A₀ + B₀) * L * (r + c₀)
    have hL_pos : 0 < L := by unfold L laplaceScale; linarith
    have hc₀_pos : 0 < c₀ := mul_pos (by unfold certificateCutoff at hx_cut; linarith) hd_pos
    have hc₀_le1 : c₀ ≤ 1 := by dsimp only [c₀, correctedCollision]; nlinarith
    have hden_pos : 0 < denom := by dsimp only [denom, A₀, B₀, numeratorA, numeratorB]; positivity
    have hP_nn : 0 ≤ scalarPolynomial (r - 1) x := by
      by_cases h0 : r - 1 = 0 ∧ x = 0
      · rw [h0.1, h0.2, scalarPolynomial_zero]
      · exact (scalarPolynomial_pos (by linarith) (by linarith) hx0 hx_cut (not_and_or.mp h0)).le
    have ht1_nn : 0 ≤ Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
    have ht2_nn : 0 ≤ Real.log (s * collisionFactor x / r) :=
      Real.log_nonneg ((le_div_iff₀ (by linarith : 0 < r)).mpr (by simpa using (div_le_iff₀ hd_pos).mp hs_ge))
    have ht3_nn : 0 ≤ scalarPolynomial (r - 1) x / denom := div_nonneg hP_nn hden_pos.le
    have ht1_le : Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) ≤ 2 * ε := by linarith
    have ht2_le : (671 / 816 : ℝ) * Real.log (s * collisionFactor x / r) ≤ 2 * ε := by linarith
    have ht3_le : scalarPolynomial (r - 1) x / denom ≤ 2 * ε := by linarith
    have hden_47 : denom < 47 := by
      have hd2 : collisionFactor x ^ 2 ≤ 1 := by nlinarith
      have hA_le : A₀ ≤ r ^ 2 + 1 := by dsimp only [A₀, numeratorA]; linarith
      have hB_le : B₀ ≤ 2 * L ^ 2 := by
        dsimp only [B₀, numeratorB, L]
        nlinarith [sq_nonneg (laplaceScale r)]
      have hL_le : L ≤ 17 / 12 := by unfold L laplaceScale; linarith
      have h1 : A₀ + B₀ ≤ (9 / 4 : ℝ) ^ 2 + 1 + 2 * (17 / 12) ^ 2 := by nlinarith
      have h2 : r + c₀ ≤ 9 / 4 + 1 := by linarith
      have h1L : (A₀ + B₀) * L ≤ ((9 / 4 : ℝ) ^ 2 + 1 + 2 * (17 / 12) ^ 2) * (17 / 12) :=
        mul_le_mul h1 hL_le hL_pos.le (by norm_num)
      have h3 : (A₀ + B₀) * L * (r + c₀) ≤ (((9 / 4 : ℝ) ^ 2 + 1 + 2 * (17 / 12) ^ 2) * (17 / 12)) * (9 / 4 + 1) :=
        mul_le_mul h1L h2 (by positivity) (by norm_num)
      have h4 : (((9 / 4 : ℝ) ^ 2 + 1 + 2 * (17 / 12) ^ 2) * (17 / 12)) * (9 / 4 + 1) < 47 := by norm_num
      dsimp only [denom]; linarith
    have hP_lt : scalarPolynomial (r - 1) x < 1 / 100 := by
      have h1 := (div_le_iff₀ hden_pos).mp ht3_le
      have h2 : 2 * ε * denom ≤ 2 * (1 / 10000) * 47 := by nlinarith only [hε0, hε_le, hden_pos, hden_47]
      linarith
    obtain ⟨hP_hi, hP_lo⟩ := scalarPolynomial_bounds (by linarith : 0 ≤ r - 1) (by linarith : r - 1 ≤ 5 / 4) hx0 hx_cut
    have hr_k : r - 1 ≤ certificateCutoff := by
      by_contra hgt; push Not at hgt
      linarith [hP_hi hgt.le]
    have hden_13 : denom < 13 := by
      have hd2 : collisionFactor x ^ 2 ≤ 1 := by nlinarith only [hd_pos, hd_le1]
      have hA_le : A₀ ≤ r ^ 2 + 1 := by dsimp only [A₀, numeratorA]; linarith
      have hB_le : B₀ ≤ 2 * L ^ 2 := by
        dsimp only [B₀, numeratorB, L]
        nlinarith only [hd2, sq_nonneg (laplaceScale r)]
      have hr_127 : r ≤ 127 / 100 := by unfold certificateCutoff at hr_k; linarith
      have hL_le : L ≤ 109 / 100 := by unfold L laplaceScale; linarith
      have h1 : A₀ + B₀ ≤ (127 / 100 : ℝ) ^ 2 + 1 + 2 * (109 / 100) ^ 2 := by
        nlinarith only [hA_le, hB_le, hr_ge1, hr_127, hL_pos, hL_le]
      have h2 : r + c₀ ≤ 127 / 100 + 1 := by linarith
      have h1L : (A₀ + B₀) * L ≤ ((127 / 100 : ℝ) ^ 2 + 1 + 2 * (109 / 100) ^ 2) * (109 / 100) :=
        mul_le_mul h1 hL_le hL_pos.le (by norm_num)
      have h3 : (A₀ + B₀) * L * (r + c₀) ≤ (((127 / 100 : ℝ) ^ 2 + 1 + 2 * (109 / 100) ^ 2) * (109 / 100)) * (127 / 100 + 1) :=
        mul_le_mul h1L h2 (by positivity) (by norm_num)
      have h4 : (((127 / 100 : ℝ) ^ 2 + 1 + 2 * (109 / 100) ^ 2) * (109 / 100)) * (127 / 100 + 1) < 13 := by norm_num
      dsimp only [denom]; linarith
    have hP_26 : scalarPolynomial (r - 1) x ≤ 26 * ε := by
      have h1 := (div_le_iff₀ hden_pos).mp ht3_le
      nlinarith only [h1, hε0, hden_13]
    have hmax_sq : (max (r - 1) x) ^ 2 ≤ 190 * ε := by
      have hlo := hP_lo hr_k
      unfold certificateCutoff at hlo
      have h1 : (max (r - 1) x) ^ 2 / (729 / 100 : ℝ) = (1 / 100) * (max (r - 1) x / (27 / 100)) ^ 2 := by ring
      rw [← h1] at hlo
      linarith
    have hr_bound : r - 1 ≤ 14 * Real.sqrt ε := by
      have h1 : (r - 1) ^ 2 ≤ (14 * Real.sqrt ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε0]
        calc (r - 1) ^ 2 ≤ (max (r - 1) x) ^ 2 := pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2
          _ ≤ 190 * ε := hmax_sq
          _ ≤ 14 ^ 2 * ε := by linarith only [hε0]
      nlinarith only [h1, Real.sqrt_nonneg ε, hr_ge1]
    have hx_sq : x ^ 2 ≤ 190 * ε :=
      (pow_le_pow_left₀ hx0 (le_max_right (r - 1) x) 2).trans hmax_sq
    have hlog_sd : Real.log (s * collisionFactor x / r) ≤ 244 / 100 * ε := by linarith
    have hrs_bound : 1 - r / s ≤ 25 * ε := by
      set u := Real.log (s * collisionFactor x / r)
      have hu_nn : 0 ≤ u := ht2_nn
      have hrexp : r / s = collisionFactor x * Real.exp (-u) := by
        dsimp only [u]; rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hs_pos.ne', (by linarith : (0 : ℝ) < r).ne', hd_pos.ne']
      have hexp_ge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hrs_ge : collisionFactor x * (1 - u) ≤ r / s := by
        rw [hrexp]; exact mul_le_mul_of_nonneg_left hexp_ge hd_pos.le
      unfold collisionFactor at hrs_ge
      nlinarith only [hrs_ge, hx_sq, hlog_sd, hu_nn, sq_nonneg x]
    have hb_bound : 1 - 1 / b ≤ 3 * ε := by
      have hsqrt_le : Real.sqrt ε ≤ 1 / 100 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      have hr_le : r ≤ 114 / 100 := by linarith
      have hrs_ge' : 9975 / 10000 ≤ r / s := by linarith
      have hs_le : s ≤ 115 / 100 := by
        rw [le_div_iff₀ hs_pos] at hrs_ge'; linarith
      have hs2_lt : s ^ 2 + 1 ≤ 233 / 100 := by nlinarith only [hs_pos, hs_le]
      have hsb_le : (s ^ 2 + b ^ 2) / (s ^ 2 + 1) ≤ Real.exp (2 * ε) := by
        rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp]; exact ht1_le
      have hexp_2ε : Real.exp (2 * ε) ≤ 1 + 2 * ε + 5 * ε ^ 2 := by
        have h1 : 1 - 2 * ε ≤ Real.exp (-(2 * ε)) := by linarith [Real.add_one_le_exp (-(2 * ε))]
        have h2 : 0 < 1 - 2 * ε := by linarith
        have h3 : Real.exp (2 * ε) ≤ (1 - 2 * ε)⁻¹ := by
          rw [le_inv_comm₀ (Real.exp_pos _) h2, ← Real.exp_neg]; exact h1
        have h4 : (1 - 2 * ε)⁻¹ ≤ 1 + 2 * ε + 5 * ε ^ 2 := by
          rw [inv_le_iff_one_le_mul₀ h2]; nlinarith only [hε0, hε_le]
        exact h3.trans h4
      have hsb_mul : b ^ 2 - 1 ≤ (s ^ 2 + 1) * (Real.exp (2 * ε) - 1) := by
        have h1 := (div_le_iff₀ (by positivity : 0 < s ^ 2 + 1)).mp hsb_le
        linarith
      have hb2_le : b ^ 2 - 1 ≤ 5 * ε := by
        have hm := mul_le_mul_of_nonneg_left (show Real.exp (2 * ε) - 1 ≤ 2 * ε + 5 * ε ^ 2 by linarith)
          (by positivity : (0 : ℝ) ≤ s ^ 2 + 1)
        nlinarith only [hsb_mul, hm, hs2_lt, hε0, hε_le]
      have hb1_le : b - 1 ≤ 5 / 2 * ε := by nlinarith only [hb2_le, hb_ge]
      have h1b : 1 - 1 / b = (b - 1) / b := by field_simp [hb_pos.ne']
      have h2b : (b - 1) / b ≤ b - 1 := div_le_self (by linarith only [hb_ge]) hb_ge
      linarith only [h1b, h2b, hb1_le, hε0]
    exact ⟨hr_bound, hrs_bound, hb_bound⟩

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
