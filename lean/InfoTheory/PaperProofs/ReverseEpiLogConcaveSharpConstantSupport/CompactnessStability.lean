import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.MainTheorem

/-!
# Lemma 11 (Compactness) and Theorem 3 (Qualitative `L¹` Stability)

This module proves:
- **Lemma 11 (`lem:compact`, `logConcave_compactness`):** a sequence of pairs `(f_n, g_n)` of
  log-concave densities with median `0`, Gini mean differences in `[1, 9/4]`,
  `min(G_{f_n}, G_{g_n}) = 1`, and `sup f_n, sup g_n ≤ 1` has a subsequence converging in `L¹`
  to log-concave densities `(f, g)` with median `0`, `min(G_f, G_g) = 1`, and convergence of
  `h(f_n) → h(f)`, `h(g_n) → h(g)`, `h(f_n * g_n) → h(f * g)`.
- **Theorem 3 (`thm:stability`, `reverse_epi_stability`):** if `ρ(X_n, Y_n) → 2`, then after
  centering at medians and scaling by `min(G_{X_n}, G_{Y_n})`, the densities converge in `L¹`
  to the two-point set `{((E - log 2), -(E' - log 2)), (-(E - log 2), (E' - log 2))}`.
-/

open InfoTheory MeasureTheory Set Real Filter Topology
open scoped Classical

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

private lemma giniMean_pos_of_lc {f : Density 1} (hf : LogConcaveLineDensity f) :
    0 < giniMean f := by
  obtain ⟨hU_int, hU_val⟩ := integral_symSurv_eq_giniMean hf
  have hSS := survivalOverlap_pos hf hf
  have hle : survivalOverlap f f ≤ giniMean f := by
    rw [← hU_val]
    exact setIntegral_mono_on (survivalOverlap_integrable hf) hU_int
      measurableSet_Ioi fun t ht => by
        nlinarith [symSurv_nonneg f t, symSurv_le_one f (show 0 < t from ht).le]
  linarith

private lemma logConcave_shiftDensity (b : ℝ) {f : Density 1} (hf : LogConcaveLineDensity f) :
    LogConcaveLineDensity (shiftDensity b f) := by
  have hsupp : {x : ℝ | 0 < (shiftDensity b f).pdf (fun _ => x)} = (fun x => x - b) ⁻¹' {y : ℝ | 0 < f.pdf (fun _ => y)} := by
    ext x
    change 0 < pdf1 (shiftDensity b f) x ↔ 0 < pdf1 f (x - b)
    rw [pdf1_shiftDensity]
  unfold LogConcaveLineDensity; rw [hsupp]
  refine ⟨?_, ?_⟩
  · intro x hx y hy c d hc hd hcd
    simp only [mem_preimage, smul_eq_mul] at hx hy ⊢
    have h1 := hf.1 hx hy hc hd hcd
    simp only [smul_eq_mul] at h1
    have heq : c * x + d * y - b = c * (x - b) + d * (y - b) := by
      have : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
      linarith
    rwa [heq]
  · intro x hx y hy c d hc hd hcd
    simp only [mem_preimage, smul_eq_mul] at hx hy ⊢
    have h1 := hf.2 hx hy hc hd hcd
    simp only [smul_eq_mul] at h1
    have heq : c * x + d * y - b = c * (x - b) + d * (y - b) := by
      have : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
      linarith
    change c * Real.log (pdf1 (shiftDensity b f) x) + d * Real.log (pdf1 (shiftDensity b f) y) ≤
      Real.log (pdf1 (shiftDensity b f) (c * x + d * y))
    simp only [pdf1_shiftDensity, heq]
    exact h1

private lemma giniMean_shiftDensity (b : ℝ) (f : Density 1) :
    giniMean (shiftDensity b f) = giniMean f := by
  unfold giniMean
  simp_rw [pdf1_shiftDensity]
  have h1 : ∀ x : ℝ, (∫ y : ℝ, |x - y| * pdf1 f (x - b) * pdf1 f (y - b)) =
      ∫ y : ℝ, |(x - b) - y| * pdf1 f (x - b) * pdf1 f y := fun x => by
    have h := integral_add_right_eq_self (μ := volume) (fun y : ℝ => |x - y| * pdf1 f (x - b) * pdf1 f (y - b)) b
    rw [← h]; congr 1; funext y; simp only [add_sub_cancel_right]; congr 2; ring
  simp_rw [h1]
  have h2 := integral_add_right_eq_self (μ := volume) (fun x : ℝ => ∫ y : ℝ, |(x - b) - y| * pdf1 f (x - b) * pdf1 f y) b
  rw [← h2]; congr 1; funext x; simp only [add_sub_cancel_right]

private lemma giniMean_reflectDensity (f : Density 1) :
    giniMean (reflectDensity f) = giniMean f := by
  unfold giniMean
  simp_rw [pdf1_reflectDensity]
  have h1 : ∀ x : ℝ, (∫ y : ℝ, |x - y| * pdf1 f (-x) * pdf1 f (-y)) =
      ∫ y : ℝ, |(-x) - y| * pdf1 f (-x) * pdf1 f y := fun x => by
    have h := (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg ℝ)
      (g := fun y : ℝ => |x - y| * pdf1 f (-x) * pdf1 f (-y))
    rw [← h]; congr 1; funext y
    simp only [MeasurableEquiv.neg_apply, neg_neg]
    rw [show x - -y = -((-x) - y) by ring, abs_neg]
  simp_rw [h1]
  have h2 := (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg ℝ)
    (g := fun x : ℝ => ∫ y : ℝ, |(-x) - y| * pdf1 f (-x) * pdf1 f y)
  rw [← h2]; congr 1; funext x; simp only [MeasurableEquiv.neg_apply, neg_neg]

/-- Common exponential envelope `Λ(y) = min(1, 2^{-(|y| - 56) / 61})`. -/
noncomputable def compactEnvelope (y : ℝ) : ℝ :=
  min 1 (Real.exp (-(Real.log 2 / 61) * (|y| - 56)))

lemma compactEnvelope_nonneg (y : ℝ) : 0 ≤ compactEnvelope y :=
  le_min zero_le_one (Real.exp_pos _).le

lemma compactEnvelope_le_one (y : ℝ) : compactEnvelope y ≤ 1 :=
  min_le_left _ _

lemma compactEnvelope_le_exp (y : ℝ) :
    compactEnvelope y ≤ Real.exp (-(Real.log 2 / 61) * (|y| - 56)) :=
  min_le_right _ _

lemma compactEnvelope_measurable : Measurable compactEnvelope :=
  measurable_const.min (Real.continuous_exp.measurable.comp
    (measurable_const.mul (continuous_abs.measurable.sub measurable_const)))

lemma integrable_exp_neg_abs_const {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun y : ℝ => Real.exp (-κ * |y|)) volume := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-κ * |y|)) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -κ) (by linarith) 0
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-κ * |y|)) (Iic 0) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h := (integrableOn_exp_mul_Ioi (a := -κ) (by linarith) 0).comp_neg
    refine (h.congr_fun (fun y hy => ?_) (by simp)).mono_set (fun y hy => by simp [Set.mem_Iio.mp hy])
    have hy0 : y < 0 := by simpa using hy
    rw [abs_of_neg hy0]
  have hu : (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) = univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hu]
  exact hneg.union hpos

lemma compactEnvelope_integrable : Integrable compactEnvelope volume := by
  have hκ : 0 < Real.log 2 / 61 := div_pos (Real.log_pos one_lt_two) (by norm_num)
  have hdom : Integrable (fun y : ℝ => Real.exp (56 * (Real.log 2 / 61)) * Real.exp (-(Real.log 2 / 61) * |y|)) volume :=
    (integrable_exp_neg_abs_const hκ).const_mul _
  refine hdom.mono' compactEnvelope_measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (compactEnvelope_nonneg y)]
  calc compactEnvelope y
      ≤ Real.exp (-(Real.log 2 / 61) * (|y| - 56)) := compactEnvelope_le_exp y
    _ = Real.exp (56 * (Real.log 2 / 61)) * Real.exp (-(Real.log 2 / 61) * |y|) := by
        rw [← Real.exp_add]; congr 1; ring

lemma compactEnvelope_sqrt_integrable : Integrable (fun y : ℝ => Real.sqrt (compactEnvelope y)) volume := by
  have hκ : 0 < Real.log 2 / 122 := div_pos (Real.log_pos one_lt_two) (by norm_num)
  have hdom : Integrable (fun y : ℝ => Real.exp (28 * (Real.log 2 / 61)) * Real.exp (-(Real.log 2 / 122) * |y|)) volume :=
    (integrable_exp_neg_abs_const hκ).const_mul _
  refine hdom.mono' (compactEnvelope_measurable.sqrt.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (compactEnvelope y)
      ≤ Real.sqrt (Real.exp (-(Real.log 2 / 61) * (|y| - 56))) := Real.sqrt_le_sqrt (compactEnvelope_le_exp y)
    _ = Real.exp (28 * (Real.log 2 / 61)) * Real.exp (-(Real.log 2 / 122) * |y|) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring

/-! ### Step 1: Common envelope and unimodal mode in `[-56, 56]` -/

/-- If `0` is a median of `f` (`cdf f 0 = 1/2`), then `∫ |x| f(x) dx ≤ G_f`. -/
lemma abs_first_moment_le_giniMean {f : Density 1} (hf : LogConcaveLineDensity f)
    (hmed : cdf f 0 = 1 / 2) :
    ∫ x : ℝ, |x| * pdf1 f x ≤ giniMean f := by
  obtain ⟨_, _, _, h1_int, _⟩ := logConcave_basic_integrability hf
  have hshift_ge : ∀ y : ℝ, ∫ x : ℝ, |x| * pdf1 f x ≤ ∫ x : ℝ, |x - y| * pdf1 f x := fun y => by
    have hxy_int : Integrable (fun x : ℝ => |x - y| * pdf1 f x) volume := by
      have hdom : Integrable (fun x : ℝ => |x| * pdf1 f x + |y| * pdf1 f x) volume :=
        h1_int.add ((pdf1_integrable f).const_mul |y|)
      refine hdom.mono' (((continuous_id.sub continuous_const).abs.measurable.mul
        (logConcave_measurable hf)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg f x))]
      have htri : |x - y| ≤ |x| + |y| := abs_sub x y
      have := mul_le_mul_of_nonneg_right htri (pdf1_nonneg f x)
      linarith
    have hdiff_int : Integrable (fun x : ℝ => (|x - y| - |x|) * pdf1 f x) volume := by
      have heq : (fun x : ℝ => (|x - y| - |x|) * pdf1 f x) = fun x => |x - y| * pdf1 f x - |x| * pdf1 f x := by
        funext x; ring
      rw [heq]; exact hxy_int.sub h1_int
    have hIic : ∫ x in Iic (0 : ℝ), pdf1 f x = 1 / 2 := hmed
    have hIoi : ∫ x in Ioi (0 : ℝ), pdf1 f x = 1 / 2 := by
      have hs : (∫ x in Iic (0 : ℝ), pdf1 f x) + ∫ x in Ioi (0 : ℝ), pdf1 f x = ∫ x : ℝ, pdf1 f x := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (pdf1_integrable f).integrableOn (pdf1_integrable f).integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
      rw [pdf1_integral_one, hIic] at hs; linarith
    have hsplit : (∫ x in Iic (0 : ℝ), (|x - y| - |x|) * pdf1 f x) +
        (∫ x in Ioi (0 : ℝ), (|x - y| - |x|) * pdf1 f x) = ∫ x : ℝ, (|x - y| - |x|) * pdf1 f x := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hdiff_int.integrableOn hdiff_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hnn : 0 ≤ ∫ x : ℝ, (|x - y| - |x|) * pdf1 f x := by
      rw [← hsplit]
      by_cases hy : 0 ≤ y
      · have h1 : y * (1 / 2 : ℝ) ≤ ∫ x in Iic (0 : ℝ), (|x - y| - |x|) * pdf1 f x := by
          rw [← hIic, ← integral_const_mul]
          refine setIntegral_mono_on ((pdf1_integrable f).integrableOn.const_mul y) hdiff_int.integrableOn
            measurableSet_Iic fun x hx => ?_
          have hx0 : x ≤ 0 := hx
          rw [abs_of_nonpos hx0, abs_of_nonpos (by linarith : x - y ≤ 0)]
          nlinarith [pdf1_nonneg f x]
        have h2 : (-y) * (1 / 2 : ℝ) ≤ ∫ x in Ioi (0 : ℝ), (|x - y| - |x|) * pdf1 f x := by
          rw [← hIoi, ← integral_const_mul]
          refine setIntegral_mono_on ((pdf1_integrable f).integrableOn.const_mul (-y)) hdiff_int.integrableOn
            measurableSet_Ioi fun x hx => ?_
          have htri : -y ≤ |x - y| - |x| := by
            have := abs_sub_abs_le_abs_sub x y
            linarith [abs_of_nonneg hy]
          exact mul_le_mul_of_nonneg_right htri (pdf1_nonneg f x)
        linarith
      · push Not at hy
        have h1 : y * (1 / 2 : ℝ) ≤ ∫ x in Iic (0 : ℝ), (|x - y| - |x|) * pdf1 f x := by
          rw [← hIic, ← integral_const_mul]
          refine setIntegral_mono_on ((pdf1_integrable f).integrableOn.const_mul y) hdiff_int.integrableOn
            measurableSet_Iic fun x hx => ?_
          have htri : y ≤ |x - y| - |x| := by
            have := abs_sub_abs_le_abs_sub x y
            linarith [abs_of_neg hy]
          exact mul_le_mul_of_nonneg_right htri (pdf1_nonneg f x)
        have h2 : (-y) * (1 / 2 : ℝ) ≤ ∫ x in Ioi (0 : ℝ), (|x - y| - |x|) * pdf1 f x := by
          rw [← hIoi, ← integral_const_mul]
          refine setIntegral_mono_on ((pdf1_integrable f).integrableOn.const_mul (-y)) hdiff_int.integrableOn
            measurableSet_Ioi fun x hx => ?_
          have hx0 : 0 < x := hx
          rw [abs_of_pos hx0, abs_of_pos (by linarith : 0 < x - y)]
          nlinarith [pdf1_nonneg f x]
        linarith
    have heq : (∫ x : ℝ, (|x - y| - |x|) * pdf1 f x) =
        (∫ x : ℝ, |x - y| * pdf1 f x) - ∫ x : ℝ, |x| * pdf1 f x := by
      have : (fun x : ℝ => (|x - y| - |x|) * pdf1 f x) = fun x => |x - y| * pdf1 f x - |x| * pdf1 f x := by
        funext x; ring
      rw [this, integral_sub hxy_int h1_int]
    linarith
  -- Integrate over `y` against `pdf1 f y`:
  unfold giniMean
  have hprod_int : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| * pdf1 f p.1 * pdf1 f p.2) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (|p.1| * pdf1 f p.1) * pdf1 f p.2 + pdf1 f p.1 * (|p.2| * pdf1 f p.2))
        (volume.prod volume) :=
      (h1_int.mul_prod (pdf1_integrable f)).add ((pdf1_integrable f).mul_prod h1_int)
    refine hdom.mono' (((((continuous_fst.sub continuous_snd).abs.measurable).mul
      ((logConcave_measurable hf).comp measurable_fst)).mul
      ((logConcave_measurable hf).comp measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg f p.1)) (pdf1_nonneg f p.2))]
    have htri : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub p.1 p.2
    have h1 := mul_le_mul_of_nonneg_right htri (mul_nonneg (pdf1_nonneg f p.1) (pdf1_nonneg f p.2))
    linarith
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner_int : Integrable (fun y : ℝ => ∫ x : ℝ, |x - y| * pdf1 f x * pdf1 f y) volume :=
    hprod_int.integral_prod_right
  have hlhs_int : Integrable (fun y : ℝ => (∫ x : ℝ, |x| * pdf1 f x) * pdf1 f y) volume :=
    (pdf1_integrable f).const_mul _
  have hmono := integral_mono hlhs_int hinner_int fun y => by
    have h1 : (∫ x : ℝ, |x - y| * pdf1 f x * pdf1 f y) = (∫ x : ℝ, |x - y| * pdf1 f x) * pdf1 f y :=
      integral_mul_const (pdf1 f y) (fun x => |x - y| * pdf1 f x)
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hshift_ge y) (pdf1_nonneg f y)
  have h2 : ∫ y : ℝ, (∫ x : ℝ, |x| * pdf1 f x) * pdf1 f y = ∫ x : ℝ, |x| * pdf1 f x := by
    rw [integral_const_mul, pdf1_integral_one, mul_one]
  linarith [hmono, h2]

/-- Common envelope `pdf1 f y ≤ compactEnvelope y` and unimodality with mode `μ ∈ [-56, 56]`. -/
lemma logConcave_envelope_and_mode {f : Density 1} (hf : LogConcaveLineDensity f)
    (hmed : cdf f 0 = 1 / 2) (hG : giniMean f ≤ 9 / 4) (hsup : ∀ x : ℝ, pdf1 f x ≤ 1) :
    (∀ y : ℝ, pdf1 f y ≤ compactEnvelope y) ∧
    ∃ μ ∈ Icc (-56 : ℝ) 56,
      (∀ a b : ℝ, a < b → b < μ → pdf1 f a ≤ pdf1 f b) ∧
      (∀ a b : ℝ, μ < a → a < b → pdf1 f b ≤ pdf1 f a) := by
  obtain ⟨_, _, _, h1_int, _⟩ := logConcave_basic_integrability hf
  have hEabs : ∫ x : ℝ, |x| * pdf1 f x ≤ 9 / 4 := (abs_first_moment_le_giniMean hf hmed).trans hG
  -- Helper: right-side witness `y_- ∈ [-5, 5]` with `f(y_-) ≥ 1/20` and `y_+ ∈ [6, 56]` with `f(y_+) < 1/40`:
  have hex_ym : ∃ ym ∈ Icc (-5 : ℝ) 5, (1 / 20 : ℝ) ≤ pdf1 f ym := by
    by_contra h; push Not at h
    have hint_small : ∫ x in Icc (-5 : ℝ) 5, pdf1 f x ≤ 1 / 2 := by
      have h1 : ∫ x in Icc (-5 : ℝ) 5, pdf1 f x ≤ ∫ _x in Icc (-5 : ℝ) 5, (1 / 20 : ℝ) :=
        setIntegral_mono_on (pdf1_integrable f).integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top (μ := volume).ne)) measurableSet_Icc fun x hx => le_of_lt (h x hx)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at h1
      linarith
    have hint_tail : ∫ x in (Icc (-5 : ℝ) 5)ᶜ, pdf1 f x ≤ 9 / 20 := by
      have h1 : ∫ x in (Icc (-5 : ℝ) 5)ᶜ, (5 : ℝ) * pdf1 f x ≤ ∫ x in (Icc (-5 : ℝ) 5)ᶜ, |x| * pdf1 f x := by
        refine setIntegral_mono_on ((pdf1_integrable f).integrableOn.const_mul 5) h1_int.integrableOn
          measurableSet_Icc.compl fun x hx => ?_
        have hge : 5 ≤ |x| := by
          simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_right hge (pdf1_nonneg f x)
      have h2 : ∫ x in (Icc (-5 : ℝ) 5)ᶜ, |x| * pdf1 f x ≤ ∫ x : ℝ, |x| * pdf1 f x :=
        setIntegral_le_integral h1_int (Eventually.of_forall fun x => mul_nonneg (abs_nonneg x) (pdf1_nonneg f x))
      rw [integral_const_mul] at h1; linarith
    have hsum := integral_add_compl (s := Icc (-5 : ℝ) 5) measurableSet_Icc (pdf1_integrable f)
    rw [pdf1_integral_one] at hsum; linarith
  have hex_yp : ∀ (f' : Density 1), LogConcaveLineDensity f' →
      ∫ x : ℝ, |x| * pdf1 f' x ≤ 9 / 4 →
      ∃ yp ∈ Icc (6 : ℝ) 56, pdf1 f' yp < 1 / 40 := fun f' hf' hE' => by
    by_contra h; push Not at h
    have hint_big : (5 / 4 : ℝ) ≤ ∫ x in Icc (6 : ℝ) 56, pdf1 f' x := by
      have h1 : ∫ _x in Icc (6 : ℝ) 56, (1 / 40 : ℝ) ≤ ∫ x in Icc (6 : ℝ) 56, pdf1 f' x :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top (μ := volume).ne))
          (pdf1_integrable f').integrableOn measurableSet_Icc fun x hx => h x hx
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at h1
      linarith
    have hint_ub : ∫ x in Icc (6 : ℝ) 56, pdf1 f' x ≤ 3 / 8 := by
      obtain ⟨_, _, _, h1', _⟩ := logConcave_basic_integrability hf'
      have h1 : ∫ x in Icc (6 : ℝ) 56, (6 : ℝ) * pdf1 f' x ≤ ∫ x in Icc (6 : ℝ) 56, |x| * pdf1 f' x := by
        refine setIntegral_mono_on ((pdf1_integrable f').integrableOn.const_mul 6) h1'.integrableOn
          measurableSet_Icc fun x hx => ?_
        have hge : 6 ≤ |x| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
        exact mul_le_mul_of_nonneg_right hge (pdf1_nonneg f' x)
      have h2 : ∫ x in Icc (6 : ℝ) 56, |x| * pdf1 f' x ≤ ∫ x : ℝ, |x| * pdf1 f' x :=
        setIntegral_le_integral h1' (Eventually.of_forall fun x => mul_nonneg (abs_nonneg x) (pdf1_nonneg f' x))
      rw [integral_const_mul] at h1; linarith
    linarith
  -- Right tail bound `y ≥ 56 → pdf1 f y ≤ exp(-(log 2 / 61) * (y - 56))`:
  have hright_tail : ∀ (f' : Density 1), LogConcaveLineDensity f' →
      (∃ ym ∈ Icc (-5 : ℝ) 5, (1 / 20 : ℝ) ≤ pdf1 f' ym) →
      (∃ yp ∈ Icc (6 : ℝ) 56, pdf1 f' yp < 1 / 40) →
      (∀ x, pdf1 f' x ≤ 1) →
      ∀ y : ℝ, 56 ≤ y → pdf1 f' y ≤ Real.exp (-(Real.log 2 / 61) * (y - 56)) := fun f' hf' ⟨ym, hym, hfm⟩ ⟨yp, hyp, hfp⟩ hsup' y hy => by
    by_cases hfy : pdf1 f' y = 0
    · rw [hfy]; exact (Real.exp_pos _).le
    · have hfy_pos : 0 < pdf1 f' y := lt_of_le_of_ne (pdf1_nonneg f' y) (Ne.symm hfy)
      have hfm_pos : 0 < pdf1 f' ym := by linarith
      have hym_lt_yp : ym < yp := by linarith [hym.2, hyp.1]
      have hyp_le_y : yp ≤ y := le_trans hyp.2 hy
      set θ := (yp - ym) / (y - ym)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : (1 - θ) * ym + θ * y = yp := by
        dsimp only [θ]; field_simp [(by linarith : y - ym ≠ 0)]; ring
      have hconc := hf'.2 hfm_pos hfy_pos (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
      simp only [smul_eq_mul] at hconc
      change (1 - θ) * Real.log (pdf1 f' ym) + θ * Real.log (pdf1 f' y) ≤
        Real.log (pdf1 f' ((1 - θ) * ym + θ * y)) at hconc
      rw [hcomb] at hconc
      have hfp_pos : 0 < pdf1 f' yp := by
        have hmem := hf'.1 hfm_pos hfy_pos (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
        simp only [smul_eq_mul] at hmem; rwa [hcomb] at hmem
      have hlog_fp : Real.log (pdf1 f' yp) ≤ 0 := Real.log_nonpos hfp_pos.le (hsup' yp)
      have hlog_ratio : Real.log 2 ≤ Real.log (pdf1 f' ym) - Real.log (pdf1 f' yp) := by
        rw [← Real.log_div hfm_pos.ne' hfp_pos.ne']
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hfp_pos).mpr (by linarith))
      have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
      have hlog_y : Real.log (pdf1 f' y) ≤ -(Real.log 2 / 61) * (y - 56) := by
        have h1 : θ * Real.log (pdf1 f' y) ≤ Real.log (pdf1 f' yp) - (1 - θ) * Real.log (pdf1 f' ym) := by linarith
        have h2 : θ * Real.log (pdf1 f' y) ≤ θ * Real.log (pdf1 f' yp) - (1 - θ) * Real.log 2 := by
          have : (1 - θ) * Real.log 2 ≤ (1 - θ) * (Real.log (pdf1 f' ym) - Real.log (pdf1 f' yp)) :=
            mul_le_mul_of_nonneg_left hlog_ratio (by linarith)
          linarith
        have h3 : (1 - θ) / θ = (y - yp) / (yp - ym) := by
          dsimp only [θ]; field_simp [(by linarith : y - ym ≠ 0), (by linarith : yp - ym ≠ 0)]; ring
        have h4 : (y - 56) / 61 ≤ (y - yp) / (yp - ym) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          nlinarith [hym.1, hyp.2]
        have h5 : Real.log (pdf1 f' y) ≤ Real.log (pdf1 f' yp) - ((1 - θ) / θ) * Real.log 2 := by
          have hdiv := div_le_div_of_nonneg_right h2 hθ_pos.le
          rw [mul_div_cancel_left₀ _ hθ_pos.ne', sub_div, mul_div_cancel_left₀ _ hθ_pos.ne', mul_div_right_comm] at hdiv
          exact hdiv
        have h6 : (y - 56) / 61 * Real.log 2 ≤ ((1 - θ) / θ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by linarith [h3, h4]) (Real.log_pos one_lt_two).le
        have h7 : -(Real.log 2 / 61) * (y - 56) = -((y - 56) / 61 * Real.log 2) := by ring
        linarith
      calc pdf1 f' y = Real.exp (Real.log (pdf1 f' y)) := (Real.exp_log hfy_pos).symm
        _ ≤ Real.exp (-(Real.log 2 / 61) * (y - 56)) := Real.exp_le_exp.mpr hlog_y
  obtain ⟨ym, hym, hfm⟩ := hex_ym
  obtain ⟨yp, hyp, hfp⟩ := hex_yp f hf hEabs
  -- Symmetric left-side witness via `reflectDensity f`:
  have href_lc : LogConcaveLineDensity (reflectDensity f) := logConcave_reflectDensity hf
  have href_E : ∫ x : ℝ, |x| * pdf1 (reflectDensity f) x ≤ 9 / 4 := by
    have h := (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg ℝ)
      (g := fun x : ℝ => |x| * pdf1 f x)
    have heq : (fun x : ℝ => |x| * pdf1 (reflectDensity f) x) = fun x => |-x| * pdf1 f (-x) := by
      funext x; rw [pdf1_reflectDensity, abs_neg]
    rw [heq]; simpa using h.le.trans hEabs
  obtain ⟨ypL, hypL, hfpL⟩ := hex_yp (reflectDensity f) href_lc href_E
  have hfmL : ∃ ym' ∈ Icc (-5 : ℝ) 5, (1 / 20 : ℝ) ≤ pdf1 (reflectDensity f) ym' :=
    ⟨-ym, ⟨by linarith [hym.2], by linarith [hym.1]⟩, by rwa [pdf1_reflectDensity, neg_neg]⟩
  have hsupL : ∀ x : ℝ, pdf1 (reflectDensity f) x ≤ 1 := fun x => by rw [pdf1_reflectDensity]; exact hsup (-x)
  have henv : ∀ y : ℝ, pdf1 f y ≤ compactEnvelope y := fun y => by
    unfold compactEnvelope
    refine le_min (hsup y) ?_
    by_cases hy : 56 ≤ |y|
    · rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy ⊢
        exact hright_tail f hf ⟨ym, hym, hfm⟩ ⟨yp, hyp, hfp⟩ hsup y hy
      · rw [abs_of_neg hy0] at hy ⊢
        have h := hright_tail (reflectDensity f) href_lc hfmL ⟨ypL, hypL, hfpL⟩ hsupL (-y) hy
        rwa [pdf1_reflectDensity, neg_neg] at h
    · push Not at hy
      have h1 : 1 ≤ Real.exp (-(Real.log 2 / 61) * (|y| - 56)) :=
        Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith [Real.log_pos one_lt_two]) (by linarith))
      exact (hsup y).trans h1
  -- Unimodality with mode `μ ∈ [-56, 56]`:
  have hquasiconc : ∀ a b c : ℝ, a < b → b < c → min (pdf1 f a) (pdf1 f c) ≤ pdf1 f b := fun a b c hab hbc => by
    by_cases ha0 : pdf1 f a = 0
    · rw [ha0]; exact (min_le_left _ _).trans (pdf1_nonneg f b)
    · by_cases hc0 : pdf1 f c = 0
      · rw [hc0]; exact (min_le_right _ _).trans (pdf1_nonneg f b)
      · have hap : 0 < pdf1 f a := lt_of_le_of_ne (pdf1_nonneg f a) (Ne.symm ha0)
        have hcp : 0 < pdf1 f c := lt_of_le_of_ne (pdf1_nonneg f c) (Ne.symm hc0)
        set θ := (b - a) / (c - a)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hcomb : (1 - θ) * a + θ * c = b := by dsimp only [θ]; field_simp [(by linarith : c - a ≠ 0)]; ring
        have hconc := hf.2 hap hcp (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
        simp only [smul_eq_mul] at hconc
        change (1 - θ) * Real.log (pdf1 f a) + θ * Real.log (pdf1 f c) ≤
          Real.log (pdf1 f ((1 - θ) * a + θ * c)) at hconc
        rw [hcomb] at hconc
        have hbp : 0 < pdf1 f b := by
          have hm := hf.1 hap hcp (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
          simp only [smul_eq_mul] at hm; rwa [hcomb] at hm
        have hmin_pos : 0 < min (pdf1 f a) (pdf1 f c) := lt_min hap hcp
        have hlog_le : Real.log (min (pdf1 f a) (pdf1 f c)) ≤ Real.log (pdf1 f b) := by
          have h1 : Real.log (min (pdf1 f a) (pdf1 f c)) ≤ Real.log (pdf1 f a) :=
            Real.log_le_log hmin_pos (min_le_left _ _)
          have h2 : Real.log (min (pdf1 f a) (pdf1 f c)) ≤ Real.log (pdf1 f c) :=
            Real.log_le_log hmin_pos (min_le_right _ _)
          have h3 : (1 - θ) * Real.log (min (pdf1 f a) (pdf1 f c)) ≤ (1 - θ) * Real.log (pdf1 f a) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          have h4 : θ * Real.log (min (pdf1 f a) (pdf1 f c)) ≤ θ * Real.log (pdf1 f c) :=
            mul_le_mul_of_nonneg_left h2 hθ0
          linarith
        exact (Real.log_le_log_iff hmin_pos hbp).mp hlog_le
  set S : Set ℝ := {x : ℝ | ∀ a b : ℝ, a < b → b ≤ x → pdf1 f a ≤ pdf1 f b}
  have hS_ne : S.Nonempty := by
    refine ⟨-ypL, fun a b hab hbx => ?_⟩
    by_contra hlt; push Not at hlt
    have hmin := hquasiconc a b ym hab (by linarith [hym.1, hypL.1])
    have hfb : pdf1 f b < pdf1 f ym := by
      have h1 : pdf1 f (-ypL) < 1 / 40 := by simpa [pdf1_reflectDensity] using hfpL
      have h2 := hquasiconc b (-ypL) ym
      by_cases hbeq : b = -ypL
      · rw [hbeq]; linarith
      · have hblt : b < -ypL := lt_of_le_of_ne hbx hbeq
        have := hquasiconc b (-ypL) ym hblt (by linarith [hym.1, hypL.1])
        have hmin2 : min (pdf1 f b) (pdf1 f ym) ≤ pdf1 f (-ypL) := this
        rcases le_total (pdf1 f b) (pdf1 f ym) with hle | hle
        · rw [min_eq_left hle] at hmin2; linarith
        · rw [min_eq_right hle] at hmin2; linarith
    have : min (pdf1 f a) (pdf1 f ym) ≤ pdf1 f b := hmin
    rcases le_total (pdf1 f a) (pdf1 f ym) with hle | hle
    · rw [min_eq_left hle] at this; linarith
    · rw [min_eq_right hle] at this; linarith
  have hS_bdd : BddAbove S := by
    refine ⟨yp, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have hle := hx ym yp (by linarith [hym.2, hyp.1]) hgt.le
    linarith
  set μ := sSup S
  have hμ_mem : μ ∈ Icc (-56 : ℝ) 56 := by
    refine ⟨?_, csSup_le hS_ne fun x hx => ?_⟩
    · have h1 : -ypL ∈ S := by
        obtain ⟨x0, hx0⟩ := hS_ne
        -- `-ypL` is in `S` from `hS_ne` witness!
        exact fun a b hab hbx => by
          by_contra hlt; push Not at hlt
          have h1 : pdf1 f (-ypL) < 1 / 40 := by simpa [pdf1_reflectDensity] using hfpL
          have hfb : pdf1 f b < pdf1 f ym := by
            by_cases hbeq : b = -ypL
            · rw [hbeq]; linarith
            · have h2 := hquasiconc b (-ypL) ym (lt_of_le_of_ne hbx hbeq) (by linarith [hym.1, hypL.1])
              rcases le_total (pdf1 f b) (pdf1 f ym) with hle | hle
              · rw [min_eq_left hle] at h2; linarith
              · rw [min_eq_right hle] at h2; linarith
          have hmin := hquasiconc a b ym hab (by linarith [hym.1, hypL.1])
          rcases le_total (pdf1 f a) (pdf1 f ym) with hle | hle
          · rw [min_eq_left hle] at hmin; linarith
          · rw [min_eq_right hle] at hmin; linarith
      exact le_trans (by linarith [hypL.2]) (le_csSup hS_bdd h1)
    · have : x ≤ yp := by
        by_contra hgt; push Not at hgt
        have hle := hx ym yp (by linarith [hym.2, hyp.1]) hgt.le
        linarith
      exact this.trans hyp.2
  have hmono_left : ∀ a b : ℝ, a < b → b < μ → pdf1 f a ≤ pdf1 f b := fun a b hab hbμ => by
    obtain ⟨x, hxS, hbx⟩ := exists_lt_of_lt_csSup hS_ne hbμ
    exact hxS a b hab hbx.le
  have hanti_right : ∀ a b : ℝ, μ < a → a < b → pdf1 f b ≤ pdf1 f a := fun a b hμa hab => by
    by_contra hlt; push Not at hlt
    have ha_notS : a ∉ S := fun haS => not_le.mpr hμa (le_csSup hS_bdd haS)
    simp only [S, mem_setOf_eq, not_forall, not_le] at ha_notS
    obtain ⟨p, q, hpq, hqa, hfqp⟩ := ha_notS
    have hfq_lt_b : pdf1 f q < pdf1 f b := by
      by_cases hqeq : q = a
      · rwa [hqeq]
      · have hqlt : q < a := lt_of_le_of_ne hqa hqeq
        have hm := hquasiconc q a b hqlt hab
        rcases le_total (pdf1 f q) (pdf1 f b) with hle | hle
        · rw [min_eq_left hle] at hm; linarith
        · rw [min_eq_right hle] at hm; linarith
    have hm2 := hquasiconc p q b hpq (lt_of_le_of_lt hqa hab)
    rcases le_total (pdf1 f p) (pdf1 f b) with hle | hle
    · rw [min_eq_left hle] at hm2; linarith
    · rw [min_eq_right hle] at hm2; linarith
  exact ⟨henv, μ, hμ_mem, hmono_left, hanti_right⟩

/-! ### Step 2: Cantor diagonalization and single-sequence compactness -/

/-- Cantor diagonalization for a countable family of sequences in `[0, 1]`. -/
private lemma cantor_diag_Icc (A : ℕ → ℕ → ℝ) (hA : ∀ j n, A j n ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, ∃ L ∈ Icc (0 : ℝ) 1, Tendsto (fun k => A j (φ k)) atTop (𝓝 L) := by
  have hstep : ∀ (j : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ L ∈ Icc (0 : ℝ) 1, Tendsto (fun k => A j (σ (τ k))) atTop (𝓝 L) := by
    intro j σ _
    obtain ⟨L, hL, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun k => hA j (σ k))
    exact ⟨τ, hτ, L, hL, hlim⟩
  -- Build nested subsequences `build j` by recursion on `j`:
  let build : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j prev =>
      ⟨prev.1 ∘ Classical.choose (hstep j prev.1 prev.2),
       prev.2.comp (Classical.choose_spec (hstep j prev.1 prev.2)).1⟩
  have hsub_step : ∀ j : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build (j + 1)).1 = (build j).1 ∘ τ := fun j =>
    ⟨Classical.choose (hstep j (build j).1 (build j).2),
     (Classical.choose_spec (hstep j (build j).1 (build j).2)).1, rfl⟩
  have hsub_conv : ∀ j : ℕ, ∃ L ∈ Icc (0 : ℝ) 1, Tendsto (fun k => A j ((build (j + 1)).1 k)) atTop (𝓝 L) := fun j =>
    (Classical.choose_spec (hstep j (build j).1 (build j).2)).2
  have hsub_le : ∀ j m : ℕ, j ≤ m → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build m).1 = (build j).1 ∘ τ := by
    intro j m hjm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ1, hτ1, h1⟩ := ih (by omega)
      obtain ⟨τ2, hτ2, h2⟩ := hsub_step (j + d)
      exact ⟨τ1 ∘ τ2, hτ1.comp hτ2, by rw [Nat.add_succ, h2, h1]; rfl⟩
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨τ, hτ, heq⟩ := hsub_step k
    change (build k).1 k < (build (k + 1)).1 (k + 1)
    rw [heq, Function.comp_apply]
    have hτ_ge : k + 1 ≤ τ (k + 1) := hτ.id_le (k + 1)
    exact (build k).2 (by omega)
  refine ⟨φ, hφ_mono, fun j => ?_⟩
  obtain ⟨L, hL, hlim⟩ := hsub_conv j
  refine ⟨L, hL, ?_⟩
  -- For `k ≥ j + 1`, `φ k = (build (j + 1)).1 (ψ k)` with `ψ k ≥ k`:
  have hex : ∀ k : ℕ, j + 1 ≤ k → ∃ n : ℕ, k ≤ n ∧ φ k = (build (j + 1)).1 n := fun k hk => by
    obtain ⟨τ, hτ, heq⟩ := hsub_le (j + 1) k hk
    exact ⟨τ k, hτ.id_le k, by change (build k).1 k = _; rw [heq]; rfl⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N (j + 1), fun k hk => ?_⟩
  obtain ⟨n, hkn, hφk⟩ := hex k (le_trans (le_max_right _ _) hk)
  rw [hφk]
  exact hN n (le_trans (le_trans (le_max_left _ _) hk) hkn)

set_option maxHeartbeats 800000 in
/-- Single-sequence compactness: extract a subsequence converging in `L¹` and a.e. to a
log-concave density `f` with `pdf1 f ≤ compactEnvelope`, `cdf f 0 = 1/2`, and convergence
of `diffEntropy` and `giniMean`. -/
private lemma compact_subseq_single (fn : ℕ → Density 1)
    (hlc : ∀ n, LogConcaveLineDensity (fn n))
    (hmed : ∀ n, cdf (fn n) 0 = 1 / 2)
    (hG : ∀ n, giniMean (fn n) ≤ 9 / 4)
    (hsup : ∀ n x, pdf1 (fn n) x ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f : Density 1), StrictMono φ ∧ LogConcaveLineDensity f ∧
      (∀ x, pdf1 f x ≤ compactEnvelope x) ∧
      cdf f 0 = 1 / 2 ∧
      (∀ᵐ x ∂volume, Tendsto (fun k => pdf1 (fn (φ k)) x) atTop (𝓝 (pdf1 f x))) ∧
      Tendsto (fun k => ∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) atTop (𝓝 0) ∧
      Tendsto (fun k => diffEntropy (fn (φ k))) atTop (𝓝 (diffEntropy f)) ∧
      Tendsto (fun k => giniMean (fn (φ k))) atTop (𝓝 (giniMean f)) := by
  have henv_mode : ∀ n, (∀ y, pdf1 (fn n) y ≤ compactEnvelope y) ∧
      ∃ μ ∈ Icc (-56 : ℝ) 56,
        (∀ a b, a < b → b < μ → pdf1 (fn n) a ≤ pdf1 (fn n) b) ∧
        (∀ a b, μ < a → a < b → pdf1 (fn n) b ≤ pdf1 (fn n) a) :=
    fun n => logConcave_envelope_and_mode (hlc n) (hmed n) (hG n) (hsup n)
  let μn : ℕ → ℝ := fun n => Classical.choose (henv_mode n).2
  have hμn_mem : ∀ n, μn n ∈ Icc (-56 : ℝ) 56 := fun n => (Classical.choose_spec (henv_mode n).2).1
  have hμn_left : ∀ n a b, a < b → b < μn n → pdf1 (fn n) a ≤ pdf1 (fn n) b :=
    fun n => (Classical.choose_spec (henv_mode n).2).2.1
  have hμn_right : ∀ n a b, μn n < a → a < b → pdf1 (fn n) b ≤ pdf1 (fn n) a :=
    fun n => (Classical.choose_spec (henv_mode n).2).2.2
  -- First pass to a subsequence where `μn` converges to `μ ∈ [-56, 56]`:
  obtain ⟨μ, hμ_mem, φ0, hφ0_mono, hμ_lim⟩ := isCompact_Icc.tendsto_subseq hμn_mem
  -- Enumerate `ℚ` via `Encodable.decode₂` / `Countable.exists_surjective`:
  obtain ⟨qEnum, hqEnum_surj⟩ := exists_surjective_nat ℚ
  -- Diagonalize over `qEnum j`:
  obtain ⟨φ1, hφ1_mono, hq_conv⟩ := cantor_diag_Icc
    (fun j k => pdf1 (fn (φ0 k)) (qEnum j : ℝ))
    (fun j k => ⟨pdf1_nonneg _ _, hsup _ _⟩)
  let φ : ℕ → ℕ := φ0 ∘ φ1
  have hφ_mono : StrictMono φ := hφ0_mono.comp hφ1_mono
  have hμ_lim' : Tendsto (fun k => μn (φ k)) atTop (𝓝 μ) := hμ_lim.comp hφ1_mono.tendsto_atTop
  -- Limit at every rational `q : ℚ`:
  have hq_lim_all : ∀ q : ℚ, ∃ L ∈ Icc (0 : ℝ) 1, Tendsto (fun k => pdf1 (fn (φ k)) (q : ℝ)) atTop (𝓝 L) := by
    intro q; obtain ⟨j, rfl⟩ := hqEnum_surj q; exact hq_conv j
  let Lq : ℚ → ℝ := fun q => Classical.choose (hq_lim_all q)
  have hLq_mem : ∀ q : ℚ, Lq q ∈ Icc (0 : ℝ) 1 := fun q => (Classical.choose_spec (hq_lim_all q)).1
  have hLq_lim : ∀ q : ℚ, Tendsto (fun k => pdf1 (fn (φ k)) (q : ℝ)) atTop (𝓝 (Lq q)) :=
    fun q => (Classical.choose_spec (hq_lim_all q)).2
  have hLq_mono : ∀ q1 q2 : ℚ, (q1 : ℝ) < (q2 : ℝ) → (q2 : ℝ) < μ → Lq q1 ≤ Lq q2 := fun q1 q2 h12 h2μ => by
    refine le_of_tendsto_of_tendsto (hLq_lim q1) (hLq_lim q2) ?_
    filter_upwards [hμ_lim'.eventually (Ioi_mem_nhds h2μ)] with k hk
    exact hμn_left (φ k) q1 q2 h12 hk
  have hLq_anti : ∀ q1 q2 : ℚ, μ < (q1 : ℝ) → (q1 : ℝ) < (q2 : ℝ) → Lq q2 ≤ Lq q1 := fun q1 q2 hμ1 h12 => by
    refine le_of_tendsto_of_tendsto (hLq_lim q2) (hLq_lim q1) ?_
    filter_upwards [hμ_lim'.eventually (Iio_mem_nhds hμ1)] with k hk
    exact hμn_right (φ k) q1 q2 hk h12
  -- Define monotone extension `L_left` on `ℝ` (valid on `Iio μ`) and antitone `L_right` on `ℝ` (valid on `Ioi μ`):
  let L_left : ℝ → ℝ := fun x => sSup {y : ℝ | ∃ q : ℚ, (q : ℝ) < min x μ ∧ y = Lq q}
  let L_right : ℝ → ℝ := fun x => sSup {y : ℝ | ∃ q : ℚ, max x μ < (q : ℝ) ∧ y = Lq q}
  have hL_left_mono : Monotone L_left := fun x y hxy => by
    refine csSup_le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hLq_mem q).2⟩ ?_ ?_
    · obtain ⟨q, hq⟩ := exists_rat_lt (min x μ); exact ⟨Lq q, q, hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, lt_of_lt_of_le hq (min_le_min_right μ hxy), rfl⟩
  have hL_right_anti : Antitone L_right := fun x y hxy => by
    refine csSup_le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hLq_mem q).2⟩ ?_ ?_
    · obtain ⟨q, hq⟩ := exists_rat_gt (max y μ); exact ⟨Lq q, q, hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, lt_of_le_of_lt (max_le_max_right μ hxy) hq, rfl⟩
  let L : ℝ → ℝ := fun x => if x < μ then L_left x else if μ < x then L_right x else 0
  -- At every continuity point `x < μ` of `L_left`, `pdf1 (fn (φ k)) x → L x`:
  have hconv_left : ∀ x : ℝ, x < μ → ContinuousAt L_left x →
      Tendsto (fun k => pdf1 (fn (φ k)) x) atTop (𝓝 (L x)) := fun x hxμ hcont => by
    have hLx : L x = L_left x := if_pos hxμ
    rw [hLx, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨q2, hq2_gt, hq2_lt⟩ := exists_rat_btwn (show x < min (x + δ) μ by exact lt_min (by linarith) hxμ)
    have hq2μ : (q2 : ℝ) < μ := lt_of_lt_of_le hq2_lt (min_le_right _ _)
    have hq2d : (q2 : ℝ) < x + δ := lt_of_lt_of_le hq2_lt (min_le_left _ _)
    have hLq1_le : Lq q1 ≤ L_left x := by
      refine le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hLq_mem q).2⟩ ⟨q1, ?_, rfl⟩
      rw [min_eq_left hxμ.le]; exact hq1_lt
    have hLq1_ge : L_left q1 ≤ Lq q1 := by
      refine csSup_le (by obtain ⟨q, hq⟩ := exists_rat_lt (min (q1 : ℝ) μ); exact ⟨Lq q, q, hq, rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hLq_mono q q1 (lt_of_lt_of_le hq (min_le_left _ _)) (lt_trans hq1_lt hxμ)
    have hLq2_ge : L_left x ≤ Lq q2 := by
      refine csSup_le (by obtain ⟨q, hq⟩ := exists_rat_lt (min x μ); exact ⟨Lq q, q, hq, rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hLq_mono q q2 (lt_trans (lt_of_lt_of_le hq (min_le_left _ _)) hq2_gt) hq2μ
    obtain ⟨q3, hq3_gt, hq3_lt⟩ := exists_rat_btwn (show (q2 : ℝ) < min (x + δ) μ from lt_min hq2d hq2μ)
    have hLq2_le3 : Lq q2 ≤ L_left q3 :=
      le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hLq_mem q).2⟩ ⟨q2, lt_min hq3_gt hq2μ, rfl⟩
    have hd1 : |L_left q1 - L_left x| < ε / 2 := by
      simpa [Real.dist_eq] using hδ_spec (show dist (q1 : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hd3 : |L_left q3 - L_left x| < ε / 2 := by
      have hq3d : (q3 : ℝ) < x + δ := lt_of_lt_of_le hq3_lt (min_le_left _ _)
      simpa [Real.dist_eq] using hδ_spec (show dist (q3 : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h1_ev := (Metric.tendsto_atTop.mp (hLq_lim q1)) (ε / 2) (by linarith)
    have h2_ev := (Metric.tendsto_atTop.mp (hLq_lim q2)) (ε / 2) (by linarith)
    have hμ_ev := Filter.eventually_atTop.mp (hμ_lim'.eventually (Ioi_mem_nhds hq2μ))
    obtain ⟨N1, hN1⟩ := h1_ev
    obtain ⟨N2, hN2⟩ := h2_ev
    obtain ⟨N3, hN3⟩ := hμ_ev
    refine ⟨max (max N1 N2) N3, fun k hk => ?_⟩
    have hk1 : N1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk2 : N2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk3 : N3 ≤ k := le_trans (le_max_right _ _) hk
    have hfk_lo : pdf1 (fn (φ k)) q1 ≤ pdf1 (fn (φ k)) x :=
      hμn_left (φ k) q1 x hq1_lt (lt_trans hq2_gt (hN3 k hk3))
    have hfk_hi : pdf1 (fn (φ k)) x ≤ pdf1 (fn (φ k)) q2 :=
      hμn_left (φ k) x q2 hq2_gt (hN3 k hk3)
    have he1 : |pdf1 (fn (φ k)) q1 - Lq q1| < ε / 2 := by simpa [Real.dist_eq] using hN1 k hk1
    have he2 : |pdf1 (fn (φ k)) q2 - Lq q2| < ε / 2 := by simpa [Real.dist_eq] using hN2 k hk2
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hd1 hd3 he1 he2
    constructor <;> linarith
  -- Symmetrically at every continuity point `x > μ` of `L_right`, `pdf1 (fn (φ k)) x → L x`:
  have hconv_right : ∀ x : ℝ, μ < x → ContinuousAt L_right x →
      Tendsto (fun k => pdf1 (fn (φ k)) x) atTop (𝓝 (L x)) := fun x hμx hcont => by
    have hLx : L x = L_right x := by simp [L, not_lt.mpr hμx.le, hμx]
    rw [hLx, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
    obtain ⟨q2, hq2_gt, hq2_lt⟩ := exists_rat_btwn (show x < x + δ by linarith)
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (show max (x - δ) μ < x by exact max_lt (by linarith) hμx)
    have hμq1 : μ < (q1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1_gt
    have hq1d : x - δ < (q1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1_gt
    obtain ⟨q0, hq0_gt, hq0_lt⟩ := exists_rat_btwn (show max (x - δ) μ < (q1 : ℝ) from max_lt hq1d hμq1)
    have hLq2_le : Lq q2 ≤ L_right x :=
      le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hLq_mem q).2⟩ ⟨q2, by rw [max_eq_left hμx.le]; exact hq2_gt, rfl⟩
    have hLq2_ge : L_right q2 ≤ Lq q2 := by
      refine csSup_le (by obtain ⟨q, hq⟩ := exists_rat_gt (max (q2 : ℝ) μ); exact ⟨Lq q, q, hq, rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hLq_anti q2 q (lt_trans hμx hq2_gt) (lt_of_le_of_lt (le_max_left _ _) hq)
    have hLq1_ge : L_right x ≤ Lq q1 := by
      refine csSup_le (by obtain ⟨q, hq⟩ := exists_rat_gt (max x μ); exact ⟨Lq q, q, hq, rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hLq_anti q1 q hμq1 (lt_trans hq1_lt (lt_of_le_of_lt (le_max_left _ _) hq))
    have hLq1_le0 : Lq q1 ≤ L_right q0 :=
      le_csSup ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hLq_mem q).2⟩ ⟨q1, max_lt hq0_lt hμq1, rfl⟩
    have hd2 : |L_right q2 - L_right x| < ε / 2 := by
      simpa [Real.dist_eq] using hδ_spec (show dist (q2 : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hd0 : |L_right q0 - L_right x| < ε / 2 := by
      have hq0d : x - δ < (q0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq0_gt
      simpa [Real.dist_eq] using hδ_spec (show dist (q0 : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp (hLq_lim q1)) (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp (hLq_lim q2)) (ε / 2) (by linarith)
    obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (hμ_lim'.eventually (Iio_mem_nhds hμq1))
    refine ⟨max (max N1 N2) N3, fun k hk => ?_⟩
    have hk1 : N1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk2 : N2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk3 : N3 ≤ k := le_trans (le_max_right _ _) hk
    have hfk_hi : pdf1 (fn (φ k)) x ≤ pdf1 (fn (φ k)) q1 :=
      hμn_right (φ k) q1 x (hN3 k hk3) hq1_lt
    have hfk_lo : pdf1 (fn (φ k)) q2 ≤ pdf1 (fn (φ k)) x :=
      hμn_right (φ k) x q2 (lt_trans (hN3 k hk3) hq1_lt) hq2_gt
    have he1 : |pdf1 (fn (φ k)) q1 - Lq q1| < ε / 2 := by simpa [Real.dist_eq] using hN1 k hk1
    have he2 : |pdf1 (fn (φ k)) q2 - Lq q2| < ε / 2 := by simpa [Real.dist_eq] using hN2 k hk2
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hd2 hd0 he1 he2
    constructor <;> linarith
  -- Good convergence set `D`: points `x ≠ μ` where `L_left` and `L_right` are continuous (`Dᶜ` is countable!):
  let D : Set ℝ := {x : ℝ | x ≠ μ ∧ ContinuousAt L_left x ∧ ContinuousAt L_right x}
  have hDc_count : Dᶜ.Countable := by
    have hsub : Dᶜ ⊆ {μ} ∪ {x : ℝ | ¬ContinuousAt L_left x} ∪ {x : ℝ | ¬ContinuousAt L_right x} := by
      intro x hx; simp only [D, mem_compl_iff, mem_setOf_eq, not_and_or, not_ne_iff] at hx
      rcases hx with rfl | h1 | h2
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    exact ((Set.countable_singleton μ).union hL_left_mono.countable_not_continuousAt |>.union
      hL_right_anti.countable_not_continuousAt).mono hsub
  have hD_ae : ∀ᵐ x ∂volume, x ∈ D := by
    rw [ae_iff]; exact hDc_count.measure_zero volume
  have hD_conv : ∀ x ∈ D, Tendsto (fun k => pdf1 (fn (φ k)) x) atTop (𝓝 (L x)) := fun x hx => by
    rcases lt_trichotomy x μ with hlt | heq | hgt
    · exact hconv_left x hlt hx.2.1
    · exact absurd heq hx.1
    · exact hconv_right x hgt hx.2.2
  have hD_bounds : ∀ x ∈ D, 0 ≤ L x ∧ L x ≤ compactEnvelope x := fun x hx =>
    ⟨ge_of_tendsto' (hD_conv x hx) (fun k => pdf1_nonneg _ _),
     le_of_tendsto' (hD_conv x hx) (fun k => (henv_mode (φ k)).1 x)⟩
  -- Construct the clean log-concave limit density `f` from `L` on `D`:
  have hL_logconc_D : ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * x + θ * y ∈ D → 0 < L x → 0 < L y →
      0 < L ((1 - θ) * x + θ * y) ∧
      (1 - θ) * Real.log (L x) + θ * Real.log (L y) ≤ Real.log (L ((1 - θ) * x + θ * y)) := by
    intro x hx y hy θ hθ0 hθ1 hz hLx hLy
    have hx_ev := (hD_conv x hx).eventually (Ioi_mem_nhds hLx)
    have hy_ev := (hD_conv y hy).eventually (Ioi_mem_nhds hLy)
    have hpow : Tendsto (fun k => (pdf1 (fn (φ k)) x) ^ (1 - θ) * (pdf1 (fn (φ k)) y) ^ θ)
        atTop (𝓝 ((L x) ^ (1 - θ) * (L y) ^ θ)) :=
      ((hD_conv x hx).rpow_const (Or.inl hLx.ne')).mul ((hD_conv y hy).rpow_const (Or.inl hLy.ne'))
    have hge : (L x) ^ (1 - θ) * (L y) ^ θ ≤ L ((1 - θ) * x + θ * y) := by
      refine le_of_tendsto_of_tendsto hpow (hD_conv _ hz) ?_
      filter_upwards [hx_ev, hy_ev] with k hkx hky
      have hconc := (hlc (φ k)).2 hkx hky (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
      simp only [smul_eq_mul] at hconc
      change (1 - θ) * Real.log (pdf1 (fn (φ k)) x) + θ * Real.log (pdf1 (fn (φ k)) y) ≤
        Real.log (pdf1 (fn (φ k)) ((1 - θ) * x + θ * y)) at hconc
      have hkz : 0 < pdf1 (fn (φ k)) ((1 - θ) * x + θ * y) := by
        have hm := (hlc (φ k)).1 hkx hky (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
        simpa [pdf1, smul_eq_mul] using hm
      have hlog_eq : (1 - θ) * Real.log (pdf1 (fn (φ k)) x) + θ * Real.log (pdf1 (fn (φ k)) y) =
          Real.log ((pdf1 (fn (φ k)) x) ^ (1 - θ) * (pdf1 (fn (φ k)) y) ^ θ) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hkx _).ne' (Real.rpow_pos_of_pos hky _).ne',
          Real.log_rpow hkx, Real.log_rpow hky]
      rw [hlog_eq] at hconc
      exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hkx _) (Real.rpow_pos_of_pos hky _)) hkz).mp hconc
    have hz_pos : 0 < L ((1 - θ) * x + θ * y) :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hLx _) (Real.rpow_pos_of_pos hLy _)) hge
    refine ⟨hz_pos, ?_⟩
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hLx _) (Real.rpow_pos_of_pos hLy _)) hge
    rwa [Real.log_mul (Real.rpow_pos_of_pos hLx _).ne' (Real.rpow_pos_of_pos hLy _).ne',
      Real.log_rpow hLx, Real.log_rpow hLy] at hlog
  -- Open support `U = {x | ∃ x1 ∈ S0, x1 < x ∧ ∃ x2 ∈ S0, x < x2}` where `S0 = {x ∈ D | 0 < L x}`:
  let S0 : Set ℝ := {x : ℝ | x ∈ D ∧ 0 < L x}
  let U : Set ℝ := {x : ℝ | (∃ x1 ∈ S0, x1 < x) ∧ (∃ x2 ∈ S0, x < x2)}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨⟨x1, hx1, h1x⟩, ⟨x2, hx2, hx2'⟩⟩
    exact ⟨Ioo x1 x2, fun y hy => ⟨⟨x1, hx1, hy.1⟩, ⟨x2, hx2, hy.2⟩⟩, isOpen_Ioo, ⟨h1x, hx2'⟩⟩
  have hU_conv : Convex ℝ U := by
    rintro x ⟨⟨x1, hx1, h1x⟩, ⟨x2, hx2, hx2'⟩⟩ y ⟨⟨y1, hy1, h1y⟩, ⟨y2, hy2, hy2'⟩⟩ a b ha hb hab
    simp only [smul_eq_mul]
    have hcomb_gt : ∀ c : ℝ, c < x → c < y → c < a * x + b * y := fun c hcx hcy => by
      by_cases ha0 : a = 0
      · rw [ha0, zero_mul, zero_add]; rw [ha0, zero_add] at hab; rw [hab, one_mul]; exact hcy
      · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * c < a * x := mul_lt_mul_of_pos_left hcx ha'
        have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hcy.le hb
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    have hcomb_lt : ∀ c : ℝ, x < c → y < c → a * x + b * y < c := fun c hxc hyc => by
      by_cases ha0 : a = 0
      · rw [ha0, zero_mul, zero_add]; rw [ha0, zero_add] at hab; rw [hab, one_mul]; exact hyc
      · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * x < a * c := mul_lt_mul_of_pos_left hxc ha'
        have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hyc.le hb
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    constructor
    · rcases le_total x1 y1 with h | h
      · exact ⟨x1, hx1, hcomb_gt x1 h1x (lt_of_le_of_lt h h1y)⟩
      · exact ⟨y1, hy1, hcomb_gt y1 (lt_of_le_of_lt h h1x) h1y⟩
    · rcases le_total x2 y2 with h | h
      · exact ⟨y2, hy2, hcomb_lt y2 (lt_of_lt_of_le hx2' h) hy2'⟩
      · exact ⟨x2, hx2, hcomb_lt x2 hx2' (lt_of_lt_of_le hy2' h)⟩
  -- `D` is dense in `ℝ` (because `Dᶜ` is countable!):
  have hD_dense : ∀ a b : ℝ, a < b → ∃ x ∈ D, a < x ∧ x < b := fun a b hab => by
    by_contra h; push Not at h
    have hsub : Ioo a b ⊆ Dᶜ := fun x hx => fun hxD => not_le.mpr hx.2 (h x hxD hx.1)
    have hmeas0 : volume (Ioo a b) = 0 := measure_mono_null hsub (hDc_count.measure_zero volume)
    rw [Real.volume_Ioo] at hmeas0
    exact absurd hmeas0 (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  -- Local Lipschitzness of `log ∘ L` on `D ∩ U`:
  have hlogL_lip : ∀ x1 ∈ S0, ∀ x2 ∈ S0, ∀ α β : ℝ, x1 < α → α ≤ β → β < x2 →
      ∃ K ≥ (0 : ℝ), ∀ u ∈ D, ∀ v ∈ D, u ∈ Icc α β → v ∈ Icc α β →
        0 < L u ∧ 0 < L v ∧ |Real.log (L u) - Real.log (L v)| ≤ K * |u - v| := by
    intro x1 hx1 x2 hx2 α β h1α hαβ hβ2
    have hpos_on : ∀ t ∈ D, t ∈ Ioo x1 x2 → 0 < L t ∧ min (Real.log (L x1)) (Real.log (L x2)) ≤ Real.log (L t) := by
      intro t ht htI
      set θ := (t - x1) / (x2 - x1)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith [htI.1]) (by linarith [htI.1, htI.2])
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith [htI.1, htI.2])).mpr (by linarith [htI.2])
      have hcomb : (1 - θ) * x1 + θ * x2 = t := by dsimp only [θ]; field_simp [(by linarith [htI.1, htI.2] : x2 - x1 ≠ 0)]; ring
      obtain ⟨hLt, hlog_ge⟩ := hL_logconc_D x1 hx1.1 x2 hx2.1 θ hθ0 hθ1 (by rwa [hcomb]) hx1.2 hx2.2
      rw [hcomb] at hLt hlog_ge
      refine ⟨hLt, ?_⟩
      have hm1 : min (Real.log (L x1)) (Real.log (L x2)) ≤ Real.log (L x1) := min_le_left _ _
      have hm2 : min (Real.log (L x1)) (Real.log (L x2)) ≤ Real.log (L x2) := min_le_right _ _
      nlinarith
    set m0 := min (Real.log (L x1)) (Real.log (L x2))
    have hm0_le : m0 ≤ 0 := (min_le_left _ _).trans (Real.log_nonpos hx1.2.le ((hD_bounds x1 hx1.1).2.trans (compactEnvelope_le_one _)))
    set d := min (α - x1) (x2 - β)
    have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
    refine ⟨(-m0) / d, div_nonneg (by linarith) hd_pos.le, fun u hu v hv huI hvI => ?_⟩
    obtain ⟨hLu, hlogu_ge⟩ := hpos_on u hu ⟨by linarith [huI.1], by linarith [huI.2]⟩
    obtain ⟨hLv, hlogv_ge⟩ := hpos_on v hv ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
    have hlogu_le : Real.log (L u) ≤ 0 := Real.log_nonpos hLu.le ((hD_bounds u hu).2.trans (compactEnvelope_le_one _))
    have hlogv_le : Real.log (L v) ≤ 0 := Real.log_nonpos hLv.le ((hD_bounds v hv).2.trans (compactEnvelope_le_one _))
    have hone_side : ∀ a ∈ D, ∀ b ∈ D, a ∈ Icc α β → b ∈ Icc α β → a < b →
        0 < L a → 0 < L b → Real.log (L a) ≤ 0 → Real.log (L b) ≤ 0 →
        |Real.log (L a) - Real.log (L b)| ≤ ((-m0) / d) * (b - a) := by
      intro a ha b hb haI hbI hab hLa hLb hloga_le hlogb_le
      -- `a = (1 - θ1) x1 + θ1 b` gives `log(L b) - log(L a) ≤ (-m0 / d) * (b - a)`:
      set θ1 := (a - x1) / (b - x1)
      have h1_comb : (1 - θ1) * x1 + θ1 * b = a := by dsimp only [θ1]; field_simp [(by linarith [haI.1] : b - x1 ≠ 0)]; ring
      have hc1 := (hL_logconc_D x1 hx1.1 b hb θ1 (div_nonneg (by linarith [haI.1]) (by linarith [haI.1]))
        ((div_le_one (by linarith [haI.1])).mpr (by linarith)) (by rwa [h1_comb]) hx1.2 hLb).2
      rw [h1_comb] at hc1
      have h1_ub : Real.log (L b) - Real.log (L a) ≤ (-m0 / d) * (b - a) := by
        have h1 : Real.log (L b) - Real.log (L a) ≤ (1 - θ1) * (Real.log (L b) - Real.log (L x1)) := by linarith
        have h1θ : 1 - θ1 = (b - a) / (b - x1) := by dsimp only [θ1]; field_simp [(by linarith [haI.1] : b - x1 ≠ 0)]; ring
        have hbx1 : d ≤ b - x1 := le_trans (min_le_left _ _) (by linarith [haI.1])
        have h1_le : (b - a) / (b - x1) ≤ (b - a) / d := div_le_div_of_nonneg_left (by linarith) hd_pos hbx1
        have hdiff_le : Real.log (L b) - Real.log (L x1) ≤ -m0 := by linarith [min_le_left (Real.log (L x1)) (Real.log (L x2))]
        have h1_nn : 0 ≤ (b - a) / (b - x1) := div_nonneg (by linarith) (by linarith [haI.1])
        have h2 : (b - a) / (b - x1) * (Real.log (L b) - Real.log (L x1)) ≤ (b - a) / d * (-m0) := by
          by_cases hsign : 0 ≤ Real.log (L b) - Real.log (L x1)
          · exact mul_le_mul h1_le hdiff_le hsign (div_nonneg (by linarith) hd_pos.le)
          · push Not at hsign
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos h1_nn hsign.le) (mul_nonneg (div_nonneg (by linarith) hd_pos.le) (by linarith))
        have heq_rhs : (b - a) / d * (-m0) = (-m0 / d) * (b - a) := by ring
        rw [h1θ] at h1; linarith
      -- `b = (1 - θ2) a + θ2 x2` gives `log(L a) - log(L b) ≤ (-m0 / d) * (b - a)`:
      set θ2 := (b - a) / (x2 - a)
      have h2_comb : (1 - θ2) * a + θ2 * x2 = b := by dsimp only [θ2]; field_simp [(by linarith [hbI.2] : x2 - a ≠ 0)]; ring
      have hc2 := (hL_logconc_D a ha x2 hx2.1 θ2 (div_nonneg (by linarith) (by linarith [hbI.2]))
        ((div_le_one (by linarith [hbI.2])).mpr (by linarith [hbI.2])) (by rwa [h2_comb]) hLa hx2.2).2
      rw [h2_comb] at hc2
      have h2_ub : Real.log (L a) - Real.log (L b) ≤ (-m0 / d) * (b - a) := by
        have h1 : Real.log (L a) - Real.log (L b) ≤ θ2 * (Real.log (L a) - Real.log (L x2)) := by linarith
        have hx2a : d ≤ x2 - a := le_trans (min_le_right _ _) (by linarith [hbI.2])
        have h2_le : θ2 ≤ (b - a) / d := div_le_div_of_nonneg_left (by linarith) hd_pos hx2a
        have hdiff_le : Real.log (L a) - Real.log (L x2) ≤ -m0 := by linarith [min_le_right (Real.log (L x1)) (Real.log (L x2))]
        have h2_nn : 0 ≤ θ2 := div_nonneg (by linarith) (by linarith [hbI.2])
        have h2 : θ2 * (Real.log (L a) - Real.log (L x2)) ≤ (b - a) / d * (-m0) := by
          by_cases hsign : 0 ≤ Real.log (L a) - Real.log (L x2)
          · exact mul_le_mul h2_le hdiff_le hsign (div_nonneg (by linarith) hd_pos.le)
          · push Not at hsign
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos h2_nn hsign.le) (mul_nonneg (div_nonneg (by linarith) hd_pos.le) (by linarith))
        have heq_rhs : (b - a) / d * (-m0) = (-m0 / d) * (b - a) := by ring
        linarith
      rw [abs_le]; constructor <;> linarith
    refine ⟨hLu, hLv, ?_⟩
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hone_side u hu v hv huI hvI hlt hLu hLv hlogu_le hlogv_le
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt), abs_sub_comm]; exact hone_side v hv u hu hvI huI hgt hLv hLu hlogv_le hlogu_le
  -- Unique continuous extension `gExt : ℝ → ℝ` of `log ∘ L` to `U`:
  have hgExt_ex : ∀ x ∈ U, ∃ y : ℝ, Tendsto (fun t => Real.log (L t)) (𝓝[D] x) (𝓝 y) := by
    rintro x ⟨⟨x1, hx1, h1x⟩, ⟨x2, hx2, hx2'⟩⟩
    set α := (x1 + x) / 2
    set β := (x + x2) / 2
    have hα_gt : x1 < α := by dsimp only [α]; linarith
    have hα_lt : α < x := by dsimp only [α]; linarith
    have hβ_gt : x < β := by dsimp only [β]; linarith
    have hβ_lt : β < x2 := by dsimp only [β]; linarith
    obtain ⟨K, hK, hLip⟩ := hlogL_lip x1 hx1 x2 hx2 α β hα_gt (by linarith) hβ_lt
    -- Pick a sequence `t_n ∈ D ∩ (α, β)` with `t_n → x`:
    have hex_seq : ∀ n : ℕ, ∃ t ∈ D, max α (x - 1 / ((n : ℝ) + 1)) < t ∧ t < min β (x + 1 / ((n : ℝ) + 1)) := fun n =>
      hD_dense _ _ (lt_min (max_lt (by linarith) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
        (max_lt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))
    let tn : ℕ → ℝ := fun n => Classical.choose (hex_seq n)
    have htnD : ∀ n, tn n ∈ D := fun n => (Classical.choose_spec (hex_seq n)).1
    have htnI : ∀ n, tn n ∈ Icc α β := fun n =>
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) (Classical.choose_spec (hex_seq n)).2.1),
       le_of_lt (lt_of_lt_of_le (Classical.choose_spec (hex_seq n)).2.2 (min_le_left _ _))⟩
    have htn_dist : ∀ n, |tn n - x| < 1 / ((n : ℝ) + 1) := fun n => by
      have h1 := lt_of_le_of_lt (le_max_right _ _) (Classical.choose_spec (hex_seq n)).2.1
      have h2 := lt_of_lt_of_le (Classical.choose_spec (hex_seq n)).2.2 (min_le_right _ _)
      rw [abs_lt]; constructor <;> linarith
    have hcauchy : CauchySeq (fun n => Real.log (L (tn n))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K + 1) / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 := (hLip (tn m) (htnD m) (tn n) (htnD n) (htnI m) (htnI n)).2.2
      have h2 : |tn m - tn n| < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        have htri : |tn m - tn n| ≤ |tn m - x| + |tn n - x| := by
          have := abs_sub_le (tn m) x (tn n); rw [abs_sub_comm x (tn n)] at this; exact this
        linarith [htn_dist m, htn_dist n]
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hinv : 2 * (K + 1) / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hN_pos]
        have hlt := (div_lt_iff₀ hε).mp hN
        nlinarith
      have h2N : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
      calc |Real.log (L (tn m)) - Real.log (L (tn n))|
          ≤ K * |tn m - tn n| := h1
        _ ≤ (K + 1) * |tn m - tn n| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (K + 1) * (2 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 2 * (K + 1) / ((N : ℝ) + 1) := by ring
        _ < ε := hinv
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (by linarith)
    set δ := min (min (x - α) (β - x)) (ε / (4 * (K + 1)))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have htI : t ∈ Icc α β := by
      have h1 : |t - x| < x - α := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : |t - x| < β - x := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
      rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * (K + 1) / ε)
    set n := max N M
    have hny : |Real.log (L (tn n)) - y| < ε / 2 := by simpa [Real.dist_eq] using hN n (le_max_left _ _)
    have htn_x : |tn n - x| < ε / (4 * (K + 1)) := by
      have h1 := htn_dist n
      have h2 : (4 * (K + 1) / ε) < (n : ℝ) + 1 := lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_right N M) (Nat.le_succ _))
      have h3 : 1 / ((n : ℝ) + 1) < ε / (4 * (K + 1)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have := (div_lt_iff₀ hε).mp h2; linarith
      linarith
    have htd : |t - tn n| < ε / (2 * (K + 1)) := by
      have htri : |t - tn n| ≤ |t - x| + |tn n - x| := by
        have := abs_sub_le t x (tn n); rw [abs_sub_comm x (tn n)] at this; exact this
      have hdist' : |t - x| < ε / (4 * (K + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
      have hhalf : ε / (4 * (K + 1)) + ε / (4 * (K + 1)) = ε / (2 * (K + 1)) := by
        field_simp [(by linarith : K + 1 ≠ 0)]; ring
      linarith
    have hlip_tn := (hLip t ht (tn n) (htnD n) htI (htnI n)).2.2
    have hlt_half : |Real.log (L t) - Real.log (L (tn n))| < ε / 2 := by
      calc |Real.log (L t) - Real.log (L (tn n))|
          ≤ K * |t - tn n| := hlip_tn
        _ ≤ (K + 1) * |t - tn n| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K + 1) * (ε / (2 * (K + 1))) := mul_lt_mul_of_pos_left htd (by linarith)
        _ = ε / 2 := by field_simp [(by linarith : K + 1 ≠ 0)]
    have htri := abs_sub_le (Real.log (L t)) (Real.log (L (tn n))) y
    linarith
  let gExt : ℝ → ℝ := fun x => if hx : x ∈ U then Classical.choose (hgExt_ex x hx) else 0
  have hgExt_tendsto : ∀ x ∈ U, Tendsto (fun t => Real.log (L t)) (𝓝[D] x) (𝓝 (gExt x)) := fun x hx => by
    simp only [gExt, dif_pos hx]; exact Classical.choose_spec (hgExt_ex x hx)
  have hgExt_eq_D : ∀ x ∈ U, x ∈ D → gExt x = Real.log (L x) := fun x hxU hxD => by
    -- Along `𝓝[D] x`, the constant `x ∈ D` gives `gExt x = log (L x)`:
    have hlim := hgExt_tendsto x hxU
    have hpt : ∀ ε > 0, |Real.log (L x) - gExt x| < ε := fun ε hε => by
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      simpa [Real.dist_eq] using hδ_spec hxD (by simpa [Real.dist_eq] using hδ)
    by_contra hne
    have hpos : 0 < |Real.log (L x) - gExt x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    linarith [hpt _ hpos]
  -- `gExt` is concave on `U`:
  have hgExt_conc : ConcaveOn ℝ U gExt := by
    refine ⟨hU_conv, fun x hxU y hyU a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp
    · by_cases hb0 : b = 0
      · subst hb0; have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        set z := a * x + b * y
        have hzU : z ∈ U := hU_conv hxU hyU ha hb hab
        -- Pick sequences `x_n → x`, `y_n → y` in `D` with `z_n := a x_n + b y_n ∈ D`!
        -- Wait: for fixed `x_n ∈ D` near `x`, `y ↦ a x_n + b y` is a bijection on `ℝ`, so the set
        -- `{y' ∈ D | a x_n + b y' ∈ D}` has countable complement, hence is dense!
        have hex_pair : ∀ n : ℕ, ∃ xn ∈ D, ∃ yn ∈ D,
            a * xn + b * yn ∈ D ∧ |xn - x| < 1 / ((n : ℝ) + 1) ∧ |yn - y| < 1 / ((n : ℝ) + 1) := fun n => by
          have h1n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          obtain ⟨xn, hxnD, hx1, hx2⟩ := hD_dense (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) (by linarith)
          let Bad : Set ℝ := Dᶜ ∪ (fun t => (t - a * xn) / b) '' Dᶜ
          have hBad_count : Bad.Countable := hDc_count.union (hDc_count.image _)
          have hex_y : ∃ yn ∈ Ioo (y - 1 / ((n : ℝ) + 1)) (y + 1 / ((n : ℝ) + 1)), yn ∉ Bad := by
            by_contra h; push Not at h
            have hmeas0 : volume (Ioo (y - 1 / ((n : ℝ) + 1)) (y + 1 / ((n : ℝ) + 1))) = 0 :=
              measure_mono_null h (hBad_count.measure_zero volume)
            rw [Real.volume_Ioo] at hmeas0
            exact absurd hmeas0 (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          obtain ⟨yn, hynI, hyn_notBad⟩ := hex_y
          have hynD : yn ∈ D := by
            by_contra hc; exact hyn_notBad (Or.inl hc)
          have hznD : a * xn + b * yn ∈ D := by
            by_contra hc
            refine hyn_notBad (Or.inr ⟨a * xn + b * yn, hc, ?_⟩)
            field_simp [hb_pos.ne']; ring
          exact ⟨xn, hxnD, yn, hynD, hznD, by rw [abs_lt]; constructor <;> linarith,
            by rw [abs_lt]; constructor <;> linarith [hynI.1, hynI.2]⟩
        let xn : ℕ → ℝ := fun n => Classical.choose (hex_pair n)
        let yn : ℕ → ℝ := fun n => Classical.choose (Classical.choose_spec (hex_pair n)).2
        have hxnD : ∀ n, xn n ∈ D := fun n => (Classical.choose_spec (hex_pair n)).1
        have hynD : ∀ n, yn n ∈ D := fun n => (Classical.choose_spec (Classical.choose_spec (hex_pair n)).2).1
        have hznD : ∀ n, a * xn n + b * yn n ∈ D := fun n => (Classical.choose_spec (Classical.choose_spec (hex_pair n)).2).2.1
        have hxn_lim : Tendsto xn atTop (𝓝[D] x) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨Metric.tendsto_atTop.mpr fun ε hε => ?_, Eventually.of_forall hxnD⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq]
          have h1 := (Classical.choose_spec (Classical.choose_spec (hex_pair n)).2).2.2.1
          have h2 : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have hlt := (div_lt_iff₀ hε).mp hN
            have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          exact h1.trans h2
        have hyn_lim : Tendsto yn atTop (𝓝[D] y) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨Metric.tendsto_atTop.mpr fun ε hε => ?_, Eventually.of_forall hynD⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq]
          have h1 := (Classical.choose_spec (Classical.choose_spec (hex_pair n)).2).2.2.2
          have h2 : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have hlt := (div_lt_iff₀ hε).mp hN
            have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          exact h1.trans h2
        have hzn_lim : Tendsto (fun n => a * xn n + b * yn n) atTop (𝓝[D] z) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall hznD⟩
          have hx' := (tendsto_nhdsWithin_iff.mp hxn_lim).1
          have hy' := (tendsto_nhdsWithin_iff.mp hyn_lim).1
          exact (hx'.const_mul a).add (hy'.const_mul b)
        have hlx : Tendsto (fun n => Real.log (L (xn n))) atTop (𝓝 (gExt x)) :=
          (hgExt_tendsto x hxU).comp hxn_lim
        have hly : Tendsto (fun n => Real.log (L (yn n))) atTop (𝓝 (gExt y)) :=
          (hgExt_tendsto y hyU).comp hyn_lim
        have hlz : Tendsto (fun n => Real.log (L (a * xn n + b * yn n))) atTop (𝓝 (gExt z)) :=
          (hgExt_tendsto z hzU).comp hzn_lim
        refine le_of_tendsto_of_tendsto ((hlx.const_mul a).add (hly.const_mul b)) hlz ?_
        have hx_ev := (tendsto_nhdsWithin_iff.mp hxn_lim).1.eventually (hU_open.mem_nhds hxU)
        have hy_ev := (tendsto_nhdsWithin_iff.mp hyn_lim).1.eventually (hU_open.mem_nhds hyU)
        filter_upwards [hx_ev, hy_ev] with n hxnU hynU
        have hLx_pos : 0 < L (xn n) := by
          obtain ⟨⟨x1, hx1, h1x⟩, ⟨x2, hx2, hx2'⟩⟩ := hxnU
          exact (hlogL_lip x1 hx1 x2 hx2 (xn n) (xn n) h1x le_rfl hx2').choose_spec.2 (xn n) (hxnD n) (xn n) (hxnD n) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ |>.1
        have hLy_pos : 0 < L (yn n) := by
          obtain ⟨⟨y1, hy1, h1y⟩, ⟨y2, hy2, hy2'⟩⟩ := hynU
          exact (hlogL_lip y1 hy1 y2 hy2 (yn n) (yn n) h1y le_rfl hy2').choose_spec.2 (yn n) (hynD n) (yn n) (hynD n) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ |>.1
        have ha_eq : a = 1 - b := by linarith
        have hznD' : (1 - b) * xn n + b * yn n ∈ D := by rw [← ha_eq]; exact hznD n
        rw [ha_eq]
        exact (hL_logconc_D (xn n) (hxnD n) (yn n) (hynD n) b hb (by linarith) hznD' hLx_pos hLy_pos).2
  -- Define `fPdf x = if x ∈ U then Real.exp (gExt x) else 0`:
  let fPdf : ℝ → ℝ := fun x => if x ∈ U then Real.exp (gExt x) else 0
  have hfPdf_nn : ∀ x, 0 ≤ fPdf x := fun x => by
    dsimp only [fPdf]; split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  -- `S0 \ U` has at most 2 elements (a minimum and a maximum of `S0`), hence measure 0!
  have hS0_diff_count : (S0 \ U).Countable := by
    let Smin : Set ℝ := {x ∈ S0 | ∀ y ∈ S0, x ≤ y}
    let Smax : Set ℝ := {x ∈ S0 | ∀ y ∈ S0, y ≤ x}
    have hsub : S0 \ U ⊆ Smin ∪ Smax := by
      rintro x ⟨hxS, hxU⟩
      simp only [U, mem_setOf_eq, not_and_or, not_exists, not_and, not_lt] at hxU
      rcases hxU with h1 | h2
      · exact Or.inl ⟨hxS, fun y hy => (h1 y).resolve_left (not_not.mpr hy)⟩
      · exact Or.inr ⟨hxS, fun y hy => (h2 y).resolve_left (not_not.mpr hy)⟩
    have hmin_sub : Smin.Subsingleton := fun a ha b hb => le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
    have hmax_sub : Smax.Subsingleton := fun a ha b hb => le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
    exact (hmin_sub.countable.union hmax_sub.countable).mono hsub
  have hfPdf_eq_L_ae : ∀ᵐ x ∂volume, fPdf x = L x := by
    have hS0_ae : ∀ᵐ x ∂volume, x ∉ S0 \ U := by
      rw [ae_iff]; simp only [not_not]; exact hS0_diff_count.measure_zero volume
    filter_upwards [hD_ae, hS0_ae] with x hxD hxns
    dsimp only [fPdf]
    by_cases hxU : x ∈ U
    · rw [if_pos hxU, hgExt_eq_D x hxU hxD]
      obtain ⟨⟨x1, hx1, h1x⟩, ⟨x2, hx2, hx2'⟩⟩ := hxU
      have hLx_pos : 0 < L x :=
        (hlogL_lip x1 hx1 x2 hx2 x x h1x le_rfl hx2').choose_spec.2 x hxD x hxD ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ |>.1
      exact Real.exp_log hLx_pos
    · rw [if_neg hxU]
      by_contra hne
      have hLx_pos : 0 < L x := lt_of_le_of_ne (hD_bounds x hxD).1 hne
      exact hxns ⟨⟨hxD, hLx_pos⟩, hxU⟩
  have hfPdf_conv_ae : ∀ᵐ x ∂volume, Tendsto (fun k => pdf1 (fn (φ k)) x) atTop (𝓝 (fPdf x)) := by
    filter_upwards [hD_ae, hfPdf_eq_L_ae] with x hxD heq
    rw [heq]; exact hD_conv x hxD
  have hfPdf_le_env : ∀ x : ℝ, fPdf x ≤ compactEnvelope x := fun x => by
    dsimp only [fPdf]
    by_cases hxU : x ∈ U
    · rw [if_pos hxU]
      have hlim : Tendsto (fun t => Real.exp (Real.log (L t))) (𝓝[D] x) (𝓝 (Real.exp (gExt x))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (hgExt_tendsto x hxU)
      have hlim_env : Tendsto (fun t => compactEnvelope t) (𝓝[D] x) (𝓝 (compactEnvelope x)) := by
        have hc : Continuous compactEnvelope :=
          continuous_const.min (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.sub continuous_const)))
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[D] x).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨t, htD, ht1, ht2⟩ := hD_dense (x - ε) (x + ε) (by linarith)
        exact ⟨t, htD, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      refine le_of_tendsto_of_tendsto hlim hlim_env ?_
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hxU), self_mem_nhdsWithin] with t htU htD
      obtain ⟨⟨x1, hx1, h1t⟩, ⟨x2, hx2, ht2⟩⟩ := htU
      have hLt_pos : 0 < L t :=
        (hlogL_lip x1 hx1 x2 hx2 t t h1t le_rfl ht2).choose_spec.2 t htD t htD ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ |>.1
      rw [Real.exp_log hLt_pos]
      exact (hD_bounds t htD).2
    · rw [if_neg hxU]; exact compactEnvelope_nonneg x
  have hfPdf_meas : AEStronglyMeasurable fPdf volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (logConcave_measurable (hlc (φ k))).aestronglyMeasurable) hfPdf_conv_ae
  have hfPdf_int : Integrable fPdf volume :=
    compactEnvelope_integrable.mono' hfPdf_meas (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfPdf_nn x)]; exact hfPdf_le_env x)
  have hfPdf_int_one : ∫ x : ℝ, fPdf x = 1 := by
    have hlim := tendsto_integral_of_dominated_convergence compactEnvelope
      (fun k => (logConcave_measurable (hlc (φ k))).aestronglyMeasurable)
      compactEnvelope_integrable
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pdf1_nonneg _ _)]; exact (henv_mode (φ k)).1 x)
      hfPdf_conv_ae
    have hconst : (fun k : ℕ => ∫ x : ℝ, pdf1 (fn (φ k)) x) = fun _ => 1 := funext fun k => pdf1_integral_one _
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let f : Density 1 := {
    pdf := fun x => fPdf (x 0)
    nonneg := fun x => hfPdf_nn (x 0)
    integrable := (Bridge.integrable_fin1_iff (g := fPdf)).mpr hfPdf_int
    integral_one := by rw [Bridge.integral_fin1_eq fPdf]; exact hfPdf_int_one
  }
  have hf_lc : LogConcaveLineDensity f := by
    have hsupp : {x : ℝ | 0 < f.pdf (fun _ => x)} = U := by
      ext x; change 0 < fPdf x ↔ x ∈ U
      dsimp only [fPdf]; split_ifs with h
      · exact ⟨fun _ => h, fun _ => Real.exp_pos _⟩
      · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun hx => absurd hx h⟩
    unfold LogConcaveLineDensity; rw [hsupp]
    refine hgExt_conc.congr fun x hx => ?_
    change gExt x = Real.log (fPdf x)
    dsimp only [fPdf]; rw [if_pos hx, Real.log_exp]
  have hL1 : Tendsto (fun k => ∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun x => 2 * compactEnvelope x)
      (fun k => continuous_abs.comp_aestronglyMeasurable ((logConcave_measurable (hlc (φ k))).aestronglyMeasurable.sub hfPdf_meas))
      (compactEnvelope_integrable.const_mul 2)
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        change |pdf1 (fn (φ k)) x - fPdf x| ≤ 2 * compactEnvelope x
        have h1 : |pdf1 (fn (φ k)) x - fPdf x| ≤ |pdf1 (fn (φ k)) x| + |fPdf x| := abs_sub _ _
        rw [abs_of_nonneg (pdf1_nonneg _ _), abs_of_nonneg (hfPdf_nn x)] at h1
        linarith [(henv_mode (φ k)).1 x, hfPdf_le_env x])
      (by filter_upwards [hfPdf_conv_ae] with x hx
          simpa using (hx.sub tendsto_const_nhds).abs)
    simpa [pdf1, f] using hlim
  have hf_med : cdf f 0 = 1 / 2 := by
    have hlim : Tendsto (fun k => ∫ x in Iic (0 : ℝ), pdf1 (fn (φ k)) x) atTop (𝓝 (∫ x in Iic (0 : ℝ), pdf1 f x)) :=
      tendsto_integral_of_dominated_convergence compactEnvelope
        (fun k => (logConcave_measurable (hlc (φ k))).aestronglyMeasurable)
        compactEnvelope_integrable.integrableOn
        (fun k => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pdf1_nonneg _ _)]; exact (henv_mode (φ k)).1 x)
        (ae_restrict_of_ae hfPdf_conv_ae)
    have hconst : (fun k => ∫ x in Iic (0 : ℝ), pdf1 (fn (φ k)) x) = fun _ => 1 / 2 := funext fun k => hmed (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hphi_cont : Continuous (fun v : ℝ => if v ≤ 0 then 0 else -v * Real.log v) := by
    have heq : (fun v : ℝ => if v ≤ 0 then 0 else -v * Real.log v) = fun v => -(max v 0 * Real.log (max v 0)) := by
      funext v; by_cases hv : v ≤ 0
      · rw [if_pos hv, max_eq_right hv, zero_mul, neg_zero]
      · rw [if_neg hv, max_eq_left (le_of_not_ge hv)]; ring
    rw [heq]; exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg
  have hphi_bound : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |if v ≤ 0 then 0 else -v * Real.log v| ≤ 2 * Real.sqrt v := fun v hv0 hv1 => by
    by_cases hv : v ≤ 0
    · rw [if_pos hv, abs_zero]; positivity
    · rw [if_neg hv]
      have hv_pos : 0 < v := lt_of_not_ge hv
      have hlog_np : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv1
      rw [abs_of_nonneg (by nlinarith)]
      have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have h1 : Real.log (1 / Real.sqrt v) ≤ 1 / Real.sqrt v - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div one_ne_zero hsq_pos.ne', Real.log_one, zero_sub, Real.log_sqrt hv_pos.le] at h1
      have h2 : -Real.log v ≤ 2 / Real.sqrt v := by
        linarith [show 2 * (1 / Real.sqrt v) = 2 / Real.sqrt v by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 hv_pos.le
      have h4 : v * (2 / Real.sqrt v) = 2 * Real.sqrt v := by
        calc v * (2 / Real.sqrt v) = (Real.sqrt v * Real.sqrt v) * (2 / Real.sqrt v) := by rw [Real.mul_self_sqrt hv_pos.le]
          _ = 2 * Real.sqrt v := by field_simp [hsq_pos.ne']
      linarith
  have hent_lim : Tendsto (fun k => diffEntropy (fn (φ k))) atTop (𝓝 (diffEntropy f)) := by
    simp_rw [diffEntropy_eq_integral_pdf1]
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * Real.sqrt (compactEnvelope x))
      (fun k => (hphi_cont.measurable.comp (logConcave_measurable (hlc (φ k)))).aestronglyMeasurable)
      (compactEnvelope_sqrt_integrable.const_mul 2)
      (fun k => Eventually.of_forall fun x => ?_)
      (by filter_upwards [hfPdf_conv_ae] with x hx; exact hphi_cont.continuousAt.tendsto.comp hx)
    rw [Real.norm_eq_abs]
    calc |if pdf1 (fn (φ k)) x ≤ 0 then 0 else -pdf1 (fn (φ k)) x * Real.log (pdf1 (fn (φ k)) x)|
        ≤ 2 * Real.sqrt (pdf1 (fn (φ k)) x) := hphi_bound _ (pdf1_nonneg _ _) (hsup _ _)
      _ ≤ 2 * Real.sqrt (compactEnvelope x) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((henv_mode (φ k)).1 x)) (by norm_num)
  have hG_lim : Tendsto (fun k => giniMean (fn (φ k))) atTop (𝓝 (giniMean f)) := by
    unfold giniMean
    have hEnv1 : Integrable (fun x : ℝ => |x| * compactEnvelope x) volume := by
      have hκ : 0 < Real.log 2 / 61 := div_pos (Real.log_pos one_lt_two) (by norm_num)
      have hdom : Integrable (fun x : ℝ => (2 / (Real.log 2 / 61) * Real.exp (56 * (Real.log 2 / 61))) *
          Real.exp (-(Real.log 2 / 122) * |x|)) volume :=
        (integrable_exp_neg_abs_const (show 0 < Real.log 2 / 122 by positivity)).const_mul _
      refine hdom.mono' ((continuous_abs.measurable.mul compactEnvelope_measurable).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg x) (compactEnvelope_nonneg x))]
      have h1 : (Real.log 2 / 122) * |x| ≤ Real.exp ((Real.log 2 / 122) * |x|) := by
        linarith [Real.add_one_le_exp ((Real.log 2 / 122) * |x|)]
      have h2 : |x| * Real.exp (-(Real.log 2 / 61) * |x|) ≤ (2 / (Real.log 2 / 61)) * Real.exp (-(Real.log 2 / 122) * |x|) := by
        have hexp : Real.exp (-(Real.log 2 / 61) * |x|) = Real.exp (-(Real.log 2 / 122) * |x|) * Real.exp (-(Real.log 2 / 122) * |x|) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        have h3 : |x| * Real.exp (-(Real.log 2 / 122) * |x|) ≤ 2 / (Real.log 2 / 61) := by
          have h4 : (Real.log 2 / 122) * |x| * Real.exp (-(Real.log 2 / 122) * |x|) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(Real.log 2 / 122) * |x|)).le
            have hzero : Real.log 2 / 122 * |x| + -(Real.log 2 / 122) * |x| = 0 := by ring
            rwa [← Real.exp_add, hzero, Real.exp_zero] at hmul
          have hpos : (0 : ℝ) < Real.log 2 / 122 := by positivity
          have h5 : (Real.log 2 / 122) * (|x| * Real.exp (-(Real.log 2 / 122) * |x|)) ≤ 1 := by linarith
          have h6 := (le_div_iff₀' hpos).mpr h5
          have heq : 1 / (Real.log 2 / 122) = 2 / (Real.log 2 / 61) := by ring
          linarith
        have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(Real.log 2 / 122) * |x|)).le
        linarith
      calc |x| * compactEnvelope x
          ≤ |x| * Real.exp (-(Real.log 2 / 61) * (|x| - 56)) := mul_le_mul_of_nonneg_left (compactEnvelope_le_exp x) (abs_nonneg x)
        _ = Real.exp (56 * (Real.log 2 / 61)) * (|x| * Real.exp (-(Real.log 2 / 61) * |x|)) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (56 * (Real.log 2 / 61)) * ((2 / (Real.log 2 / 61)) * Real.exp (-(Real.log 2 / 122) * |x|)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (2 / (Real.log 2 / 61) * Real.exp (56 * (Real.log 2 / 61))) * Real.exp (-(Real.log 2 / 122) * |x|) := by ring
    have hdom_prod : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| * compactEnvelope p.1 * compactEnvelope p.2) (volume.prod volume) := by
      have hsum : Integrable (fun p : ℝ × ℝ => (|p.1| * compactEnvelope p.1) * compactEnvelope p.2 +
          compactEnvelope p.1 * (|p.2| * compactEnvelope p.2)) (volume.prod volume) :=
        (hEnv1.mul_prod compactEnvelope_integrable).add (compactEnvelope_integrable.mul_prod hEnv1)
      refine hsum.mono' (((((continuous_fst.sub continuous_snd).abs.measurable).mul
        (compactEnvelope_measurable.comp measurable_fst)).mul
        (compactEnvelope_measurable.comp measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (compactEnvelope_nonneg _)) (compactEnvelope_nonneg _))]
      have h1 := mul_le_mul_of_nonneg_right (abs_sub p.1 p.2) (mul_nonneg (compactEnvelope_nonneg p.1) (compactEnvelope_nonneg p.2))
      linarith
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        Tendsto (fun k => |p.1 - p.2| * pdf1 (fn (φ k)) p.1 * pdf1 (fn (φ k)) p.2) atTop
          (𝓝 (|p.1 - p.2| * pdf1 f p.1 * pdf1 f p.2)) := by
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), Tendsto (fun k => pdf1 (fn (φ k)) p.1) atTop (𝓝 (pdf1 f p.1)) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hfPdf_conv_ae
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), Tendsto (fun k => pdf1 (fn (φ k)) p.2) atTop (𝓝 (pdf1 f p.2)) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hfPdf_conv_ae
      filter_upwards [h1, h2] with p hp1 hp2
      exact (tendsto_const_nhds.mul hp1).mul hp2
    have hg_eq_prod : ∀ Z : Density 1, LogConcaveLineDensity Z → (∀ y, pdf1 Z y ≤ compactEnvelope y) →
        (∫ x : ℝ, ∫ y : ℝ, |x - y| * pdf1 Z x * pdf1 Z y) =
          ∫ p : ℝ × ℝ, |p.1 - p.2| * pdf1 Z p.1 * pdf1 Z p.2 ∂(volume.prod volume) := fun Z hZ hZenv => by
      have hint : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| * pdf1 Z p.1 * pdf1 Z p.2) (volume.prod volume) := by
        refine hdom_prod.mono' (((((continuous_fst.sub continuous_snd).abs.measurable).mul
          ((logConcave_measurable hZ).comp measurable_fst)).mul
          ((logConcave_measurable hZ).comp measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))]
        have h1 := mul_le_mul (hZenv p.1) (hZenv p.2) (pdf1_nonneg _ _) (compactEnvelope_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (p.1 - p.2))
        linarith
      exact (MeasureTheory.integral_prod (fun p : ℝ × ℝ => |p.1 - p.2| * pdf1 Z p.1 * pdf1 Z p.2) hint).symm
    have hfn_eq : (fun k => ∫ x : ℝ, ∫ y : ℝ, |x - y| * pdf1 (fn (φ k)) x * pdf1 (fn (φ k)) y) =
        fun k => ∫ p : ℝ × ℝ, |p.1 - p.2| * pdf1 (fn (φ k)) p.1 * pdf1 (fn (φ k)) p.2 ∂(volume.prod volume) :=
      funext fun k => hg_eq_prod (fn (φ k)) (hlc (φ k)) (henv_mode (φ k)).1
    rw [hfn_eq, hg_eq_prod f hf_lc hfPdf_le_env]
    refine tendsto_integral_of_dominated_convergence (fun p : ℝ × ℝ => |p.1 - p.2| * compactEnvelope p.1 * compactEnvelope p.2)
      (fun k => (((((continuous_fst.sub continuous_snd).abs.measurable).mul
        ((logConcave_measurable (hlc (φ k))).comp measurable_fst)).mul
        ((logConcave_measurable (hlc (φ k))).comp measurable_snd))).aestronglyMeasurable)
      hdom_prod
      (fun k => Eventually.of_forall fun p => ?_)
      hae_prod
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg _ _)) (pdf1_nonneg _ _))]
    have h1 := mul_le_mul ((henv_mode (φ k)).1 p.1) ((henv_mode (φ k)).1 p.2) (pdf1_nonneg _ _) (compactEnvelope_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (p.1 - p.2))
    linarith
  exact ⟨φ, f, hφ_mono, hf_lc, hfPdf_le_env, hf_med, hfPdf_conv_ae, hL1, hent_lim, hG_lim⟩

/-! ### Lemma 11 (`lem:compact`): Pair compactness and functional convergence -/

/-- **Lemma 11 (`lem:compact`):** compactness for normalized log-concave pairs `(f_n, g_n)`. -/
theorem logConcave_compactness (fn gn : ℕ → Density 1)
    (hf_lc : ∀ n, LogConcaveLineDensity (fn n))
    (hg_lc : ∀ n, LogConcaveLineDensity (gn n))
    (hf_med : ∀ n, cdf (fn n) 0 = 1 / 2)
    (hg_med : ∀ n, cdf (gn n) 0 = 1 / 2)
    (hf_G : ∀ n, 1 ≤ giniMean (fn n) ∧ giniMean (fn n) ≤ 9 / 4)
    (hg_G : ∀ n, 1 ≤ giniMean (gn n) ∧ giniMean (gn n) ≤ 9 / 4)
    (hmin_G : ∀ n, min (giniMean (fn n)) (giniMean (gn n)) = 1)
    (hf_sup : ∀ n x, pdf1 (fn n) x ≤ 1)
    (hg_sup : ∀ n x, pdf1 (gn n) x ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f g : Density 1), StrictMono φ ∧
      LogConcaveLineDensity f ∧ LogConcaveLineDensity g ∧
      cdf f 0 = 1 / 2 ∧ cdf g 0 = 1 / 2 ∧
      min (giniMean f) (giniMean g) = 1 ∧
      Tendsto (fun k => ∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ x : ℝ, |pdf1 (gn (φ k)) x - pdf1 g x|) atTop (𝓝 0) ∧
      Tendsto (fun k => diffEntropy (fn (φ k))) atTop (𝓝 (diffEntropy f)) ∧
      Tendsto (fun k => diffEntropy (gn (φ k))) atTop (𝓝 (diffEntropy g)) ∧
      Tendsto (fun k => diffEntropy (Bridge.convDensity (fn (φ k)) (gn (φ k)))) atTop
        (𝓝 (diffEntropy (Bridge.convDensity f g))) := by
  obtain ⟨φ1, f, hφ1_mono, hf_lc', hf_env, hf_med', _, hf_L1, hf_ent, hf_Glim⟩ :=
    compact_subseq_single fn hf_lc hf_med (fun n => (hf_G n).2) hf_sup
  obtain ⟨φ2, g, hφ2_mono, hg_lc', hg_env, hg_med', _, hg_L1, hg_ent, hg_Glim⟩ :=
    compact_subseq_single (fun k => gn (φ1 k)) (fun k => hg_lc (φ1 k)) (fun k => hg_med (φ1 k))
      (fun k => (hg_G (φ1 k)).2) (fun k => hg_sup (φ1 k))
  let φ : ℕ → ℕ := φ1 ∘ φ2
  have hφ_mono : StrictMono φ := hφ1_mono.comp hφ2_mono
  have hf_L1' : Tendsto (fun k => ∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) atTop (𝓝 0) :=
    hf_L1.comp hφ2_mono.tendsto_atTop
  have hf_ent' : Tendsto (fun k => diffEntropy (fn (φ k))) atTop (𝓝 (diffEntropy f)) :=
    hf_ent.comp hφ2_mono.tendsto_atTop
  have hf_Glim' : Tendsto (fun k => giniMean (fn (φ k))) atTop (𝓝 (giniMean f)) :=
    hf_Glim.comp hφ2_mono.tendsto_atTop
  have hmin_lim : min (giniMean f) (giniMean g) = 1 := by
    have h1 := hf_Glim'.min hg_Glim
    have hconst : (fun b => min (giniMean (fn (φ b))) (giniMean (gn (φ1 (φ2 b))))) = fun _ => 1 :=
      funext fun k => hmin_G (φ k)
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hconv_pt : ∀ z : ℝ, Tendsto (fun k => pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z) atTop
      (𝓝 (pdf1 (Bridge.convDensity f g) z)) := fun z => by
    have hbound : ∀ k : ℕ, |pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z - pdf1 (Bridge.convDensity f g) z| ≤
        (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) + (∫ y : ℝ, |pdf1 (gn (φ k)) y - pdf1 g y|) := fun k => by
      simp only [pdf1, Bridge.convDensity_pdf_eq]
      have hi1 : Integrable (fun x : ℝ => pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)) volume := by
        refine (pdf1_integrable (fn (φ k))).mono'
          (((logConcave_measurable (hf_lc (φ k))).mul ((logConcave_measurable (hg_lc (φ k))).comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _))]
        exact mul_le_of_le_one_right (pdf1_nonneg _ _) (hg_sup _ _)
      have hi2 : Integrable (fun x : ℝ => pdf1 f x * pdf1 g (z - x)) volume := by
        refine (pdf1_integrable f).mono'
          (((logConcave_measurable hf_lc').mul ((logConcave_measurable hg_lc').comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _))]
        exact mul_le_of_le_one_right (pdf1_nonneg _ _) ((hg_env _).trans (compactEnvelope_le_one _))
      have hdiff : (∫ x : ℝ, pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)) - (∫ x : ℝ, pdf1 f x * pdf1 g (z - x)) =
          ∫ x : ℝ, ((pdf1 (fn (φ k)) x - pdf1 f x) * pdf1 (gn (φ k)) (z - x) +
            pdf1 f x * (pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x))) := by
        rw [← integral_sub hi1 hi2]; congr 1; funext x; ring
      change |(∫ x : ℝ, pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)) - (∫ x : ℝ, pdf1 f x * pdf1 g (z - x))| ≤ _
      rw [hdiff]
      have hterm1 : Integrable (fun x : ℝ => |pdf1 (fn (φ k)) x - pdf1 f x|) volume :=
        ((pdf1_integrable _).sub (pdf1_integrable _)).abs
      have hterm2 : Integrable (fun x : ℝ => |pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)|) volume :=
        (((pdf1_integrable _).sub (pdf1_integrable _)).abs).comp_sub_left z
      calc |∫ x : ℝ, ((pdf1 (fn (φ k)) x - pdf1 f x) * pdf1 (gn (φ k)) (z - x) +
              pdf1 f x * (pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)))|
          ≤ ∫ x : ℝ, |(pdf1 (fn (φ k)) x - pdf1 f x) * pdf1 (gn (φ k)) (z - x) +
              pdf1 f x * (pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x))| := abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (|pdf1 (fn (φ k)) x - pdf1 f x| + |pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)|) := by
            refine integral_mono (((hi1.sub hi2).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)).abs) (hterm1.add hterm2) fun x => ?_
            have htri := abs_add_le ((pdf1 (fn (φ k)) x - pdf1 f x) * pdf1 (gn (φ k)) (z - x))
              (pdf1 f x * (pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)))
            rw [abs_mul, abs_mul, abs_of_nonneg (pdf1_nonneg _ _), abs_of_nonneg (pdf1_nonneg _ _)] at htri
            have ha : |pdf1 (fn (φ k)) x - pdf1 f x| * pdf1 (gn (φ k)) (z - x) ≤ |pdf1 (fn (φ k)) x - pdf1 f x| :=
              mul_le_of_le_one_right (abs_nonneg _) (hg_sup _ _)
            have hb : pdf1 f x * |pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)| ≤ |pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)| :=
              mul_le_of_le_one_left (abs_nonneg _) ((hf_env _).trans (compactEnvelope_le_one _))
            linarith
        _ = (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) + (∫ x : ℝ, |pdf1 (gn (φ k)) (z - x) - pdf1 g (z - x)|) :=
            integral_add hterm1 hterm2
        _ = (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) + (∫ y : ℝ, |pdf1 (gn (φ k)) y - pdf1 g y|) := by
            congr 1; exact integral_sub_left_eq_self (fun y => |pdf1 (gn (φ k)) y - pdf1 g y|) volume z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_zero : Tendsto (fun k => (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x|) +
        (∫ y : ℝ, |pdf1 (gn (φ k)) y - pdf1 g y|)) atTop (𝓝 0) := by
      simpa [φ] using hf_L1'.add hg_L1
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hbound k) hsum_zero
  have hconv_sup : ∀ k z, pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z ≤ 1 := fun k z => by
    rw [pdf1, Bridge.convDensity_pdf_eq]
    calc ∫ x : ℝ, pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)
        ≤ ∫ x : ℝ, pdf1 (fn (φ k)) x := by
          refine integral_mono ?_ (pdf1_integrable _) fun x => mul_le_of_le_one_right (pdf1_nonneg _ _) (hg_sup _ _)
          refine (pdf1_integrable _).mono'
            (((logConcave_measurable (hf_lc (φ k))).mul ((logConcave_measurable (hg_lc (φ k))).comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _))]
              exact mul_le_of_le_one_right (pdf1_nonneg _ _) (hg_sup _ _))
      _ = 1 := pdf1_integral_one _
  have hconv_env : ∃ C > (0 : ℝ), ∀ k z,
      pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z ≤ C * Real.exp (-(Real.log 2 / 122) * |z|) := by
    have hκ : 0 < Real.log 2 / 61 := div_pos (Real.log_pos one_lt_two) (by norm_num)
    set C1 := Real.exp (56 * (Real.log 2 / 61))
    set C2 := ∫ x : ℝ, Real.exp (-(Real.log 2 / 122) * |x|)
    have hI_int : Integrable (fun x : ℝ => Real.exp (-(Real.log 2 / 122) * |x|)) volume :=
      integrable_exp_neg_abs_const (by positivity)
    have hC2_pos : 0 < C2 := integral_pos_of_integrable_nonneg_ne_zero
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)) hI_int
      (fun x => (Real.exp_pos _).le) (x := 0) (Real.exp_ne_zero _)
    refine ⟨C1 ^ 2 * C2, by positivity, fun k z => ?_⟩
    have hf_e : ∀ x, pdf1 (fn (φ k)) x ≤ compactEnvelope x :=
      (logConcave_envelope_and_mode (hf_lc (φ k)) (hf_med (φ k)) (hf_G (φ k)).2 (hf_sup (φ k))).1
    have hg_e : ∀ y, pdf1 (gn (φ k)) y ≤ compactEnvelope y :=
      (logConcave_envelope_and_mode (hg_lc (φ k)) (hg_med (φ k)) (hg_G (φ k)).2 (hg_sup (φ k))).1
    rw [pdf1, Bridge.convDensity_pdf_eq]
    have hdom_x : ∀ x : ℝ, pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x) ≤
        (C1 ^ 2 * Real.exp (-(Real.log 2 / 122) * |z|)) * Real.exp (-(Real.log 2 / 122) * |x|) := fun x => by
      have h1 : pdf1 (fn (φ k)) x ≤ C1 * Real.exp (-(Real.log 2 / 61) * |x|) := by
        calc pdf1 (fn (φ k)) x ≤ compactEnvelope x := hf_e x
          _ ≤ Real.exp (-(Real.log 2 / 61) * (|x| - 56)) := compactEnvelope_le_exp x
          _ = C1 * Real.exp (-(Real.log 2 / 61) * |x|) := by dsimp only [C1]; rw [← Real.exp_add]; congr 1; ring
      have h2 : pdf1 (gn (φ k)) (z - x) ≤ C1 * Real.exp (-(Real.log 2 / 61) * |z - x|) := by
        calc pdf1 (gn (φ k)) (z - x) ≤ compactEnvelope (z - x) := hg_e (z - x)
          _ ≤ Real.exp (-(Real.log 2 / 61) * (|z - x| - 56)) := compactEnvelope_le_exp (z - x)
          _ = C1 * Real.exp (-(Real.log 2 / 61) * |z - x|) := by dsimp only [C1]; rw [← Real.exp_add]; congr 1; ring
      have htri : |z| ≤ |x| + |z - x| := by simpa [add_sub_cancel] using abs_add_le x (z - x)
      have hexp : Real.exp (-(Real.log 2 / 61) * |x|) * Real.exp (-(Real.log 2 / 61) * |z - x|) ≤
          Real.exp (-(Real.log 2 / 122) * |z|) * Real.exp (-(Real.log 2 / 122) * |x|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 < Real.log 2 / 122 := by positivity
        nlinarith [abs_nonneg x, abs_nonneg (z - x)]
      calc pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)
          ≤ (C1 * Real.exp (-(Real.log 2 / 61) * |x|)) * (C1 * Real.exp (-(Real.log 2 / 61) * |z - x|)) :=
            mul_le_mul h1 h2 (pdf1_nonneg _ _) (by positivity)
        _ = C1 ^ 2 * (Real.exp (-(Real.log 2 / 61) * |x|) * Real.exp (-(Real.log 2 / 61) * |z - x|)) := by ring
        _ ≤ C1 ^ 2 * (Real.exp (-(Real.log 2 / 122) * |z|) * Real.exp (-(Real.log 2 / 122) * |x|)) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg C1)
        _ = (C1 ^ 2 * Real.exp (-(Real.log 2 / 122) * |z|)) * Real.exp (-(Real.log 2 / 122) * |x|) := by ring
    have hint_lhs : Integrable (fun x : ℝ => pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)) volume :=
      (hI_int.const_mul _).mono'
        (((logConcave_measurable (hf_lc (φ k))).mul ((logConcave_measurable (hg_lc (φ k))).comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pdf1_nonneg _ _) (pdf1_nonneg _ _))]
          exact hdom_x x)
    calc ∫ x : ℝ, pdf1 (fn (φ k)) x * pdf1 (gn (φ k)) (z - x)
        ≤ ∫ x : ℝ, (C1 ^ 2 * Real.exp (-(Real.log 2 / 122) * |z|)) * Real.exp (-(Real.log 2 / 122) * |x|) :=
          integral_mono hint_lhs (hI_int.const_mul _) hdom_x
      _ = (C1 ^ 2 * Real.exp (-(Real.log 2 / 122) * |z|)) * C2 := integral_const_mul _ _
      _ = C1 ^ 2 * C2 * Real.exp (-(Real.log 2 / 122) * |z|) := by ring
  obtain ⟨C, hC_pos, hconv_env'⟩ := hconv_env
  have hphi_cont : Continuous (fun v : ℝ => if v ≤ 0 then 0 else -v * Real.log v) := by
    have heq : (fun v : ℝ => if v ≤ 0 then 0 else -v * Real.log v) = fun v => -(max v 0 * Real.log (max v 0)) := by
      funext v; by_cases hv : v ≤ 0
      · rw [if_pos hv, max_eq_right hv, zero_mul, neg_zero]
      · rw [if_neg hv, max_eq_left (le_of_not_ge hv)]; ring
    rw [heq]; exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg
  have hphi_bound : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |if v ≤ 0 then 0 else -v * Real.log v| ≤ 2 * Real.sqrt v := fun v hv0 hv1 => by
    by_cases hv : v ≤ 0
    · rw [if_pos hv, abs_zero]; positivity
    · rw [if_neg hv]
      have hv_pos : 0 < v := lt_of_not_ge hv
      have hlog_np : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv1
      rw [abs_of_nonneg (by nlinarith)]
      have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have h1 : Real.log (1 / Real.sqrt v) ≤ 1 / Real.sqrt v - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div one_ne_zero hsq_pos.ne', Real.log_one, zero_sub, Real.log_sqrt hv_pos.le] at h1
      have h2 : -Real.log v ≤ 2 / Real.sqrt v := by
        linarith [show 2 * (1 / Real.sqrt v) = 2 / Real.sqrt v by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 hv_pos.le
      have h4 : v * (2 / Real.sqrt v) = 2 * Real.sqrt v := by
        calc v * (2 / Real.sqrt v) = (Real.sqrt v * Real.sqrt v) * (2 / Real.sqrt v) := by rw [Real.mul_self_sqrt hv_pos.le]
          _ = 2 * Real.sqrt v := by field_simp [hsq_pos.ne']
      linarith
  have hconv_ent : Tendsto (fun k => diffEntropy (Bridge.convDensity (fn (φ k)) (gn (φ k)))) atTop
      (𝓝 (diffEntropy (Bridge.convDensity f g))) := by
    simp_rw [diffEntropy_eq_integral_pdf1]
    have hdom_int : Integrable (fun z : ℝ => (2 * Real.sqrt C) * Real.exp (-(Real.log 2 / 244) * |z|)) volume :=
      (integrable_exp_neg_abs_const (by positivity)).const_mul _
    refine tendsto_integral_of_dominated_convergence (fun z => (2 * Real.sqrt C) * Real.exp (-(Real.log 2 / 244) * |z|))
      (fun k => (hphi_cont.measurable.comp (logConcave_measurable (logConcave_conv (hf_lc (φ k)) (hg_lc (φ k))))).aestronglyMeasurable)
      hdom_int
      (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => hphi_cont.continuousAt.tendsto.comp (hconv_pt z))
    rw [Real.norm_eq_abs]
    calc |if pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z ≤ 0 then 0
            else -pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z *
              Real.log (pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z)|
        ≤ 2 * Real.sqrt (pdf1 (Bridge.convDensity (fn (φ k)) (gn (φ k))) z) :=
          hphi_bound _ (pdf1_nonneg _ _) (hconv_sup k z)
      _ ≤ 2 * Real.sqrt (C * Real.exp (-(Real.log 2 / 122) * |z|)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hconv_env' k z)) (by norm_num)
      _ = (2 * Real.sqrt C) * Real.exp (-(Real.log 2 / 244) * |z|) := by
          rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]; ring_nf
  exact ⟨φ, f, g, hφ_mono, hf_lc', hg_lc', hf_med', hg_med', hmin_lim, hf_L1', hg_L1, hf_ent', hg_ent, hconv_ent⟩

/-! ### Theorem 3 (`thm:stability`): Qualitative `L¹` Stability -/

/-- Median-centered standard exponential density `E - log 2`. -/
noncomputable def centeredExpPos : Density 1 :=
  shiftDensity (-Real.log 2) standardExponential

/-- Reflected median-centered standard exponential density `-(E - log 2)`. -/
noncomputable def centeredExpNeg : Density 1 :=
  shiftDensity (Real.log 2) reflectedExponential

/-- Helper: Step 1 margin — if `max(G_X, G_Y) ≥ (9/4) * min(G_X, G_Y)`, then `ρ(X, Y) < 1996 / 1000`. -/
private lemma ratio_lt_of_gini_ratio_ge {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g)
    (hG : (9 / 4 : ℝ) * min (giniMean f) (giniMean g) ≤ max (giniMean f) (giniMean g)) :
    entropyPower (Bridge.convDensity f g) / (entropyPower f + entropyPower g) < 1996 / 1000 := by
  have hsym : ∀ (X Y : Density 1), LogConcaveLineDensity X → LogConcaveLineDensity Y →
      (9 / 4 : ℝ) * giniMean Y ≤ giniMean X →
      entropyPower (Bridge.convDensity X Y) / (entropyPower X + entropyPower Y) < 1996 / 1000 := by
    intro X Y hX hY hGX
    have hGY_pos : 0 < giniMean Y := giniMean_pos_of_lc hY
    set r := giniMean X / giniMean Y
    have hr : (9 / 4 : ℝ) ≤ r := (le_div_iff₀ hGY_pos).mpr hGX
    have hS_lc := logConcave_conv hX hY
    have hGs_eq := (sum_survival_identities hX hY).1
    have hH_ge := survivalOverlap_ge_harmonic hX hY
    have hGs_le : giniMean (Bridge.convDensity X Y) ≤ giniMean Y * ((r ^ 2 + r + 1) / (r + 1)) := by
      have hGX_eq : giniMean X = r * giniMean Y := (div_mul_cancel₀ _ hGY_pos.ne').symm
      have hH_eq : giniMean X * giniMean Y / (giniMean X + giniMean Y) = giniMean Y * (r / (r + 1)) := by
        rw [hGX_eq]; field_simp [hGY_pos.ne', (by linarith : r + 1 ≠ 0)]
      have h1 : giniMean (Bridge.convDensity X Y) ≤ giniMean Y * (r + 1 - r / (r + 1)) := by
        linarith [hGs_eq, hH_ge, hGX_eq, hH_eq]
      have h2 : r + 1 - r / (r + 1) = (r ^ 2 + r + 1) / (r + 1) := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
      rwa [h2] at h1
    have hhS : diffEntropy (Bridge.convDensity X Y) ≤ 2 + Real.log (giniMean (Bridge.convDensity X Y) / 2) :=
      entropy_le_two_add_log_gini hS_lc
    have hsX : giniMean X ≤ entropyScale X := by
      have h := (gini_entropy_inequality hX).2.1
      nlinarith [sq_nonneg ((1 - entropyScale X * collisionFunc X) ⊔ 0), entropyScale_pos X]
    have hsY : giniMean Y ≤ entropyScale Y := by
      have h := (gini_entropy_inequality hY).2.1
      nlinarith [sq_nonneg ((1 - entropyScale Y * collisionFunc Y) ⊔ 0), entropyScale_pos Y]
    have hsS : entropyScale (Bridge.convDensity X Y) ≤ (Real.exp 1 / 2) * giniMean (Bridge.convDensity X Y) := by
      unfold entropyScale
      have h1 : diffEntropy (Bridge.convDensity X Y) - 1 ≤ 1 + Real.log (giniMean (Bridge.convDensity X Y) / 2) := by linarith
      calc Real.exp (diffEntropy (Bridge.convDensity X Y) - 1)
          ≤ Real.exp (1 + Real.log (giniMean (Bridge.convDensity X Y) / 2)) := Real.exp_le_exp.mpr h1
        _ = Real.exp 1 * (giniMean (Bridge.convDensity X Y) / 2) := by
            rw [Real.exp_add, Real.exp_log (div_pos (giniMean_pos_of_lc hS_lc) two_pos)]
        _ = (Real.exp 1 / 2) * giniMean (Bridge.convDensity X Y) := by ring
    have hrho_eq : entropyPower (Bridge.convDensity X Y) / (entropyPower X + entropyPower Y) =
        (entropyScale (Bridge.convDensity X Y)) ^ 2 / ((entropyScale X) ^ 2 + (entropyScale Y) ^ 2) := by
      rw [entropyPower_eq_scale_sq, entropyPower_eq_scale_sq, entropyPower_eq_scale_sq]
      have hc : Real.exp 1 / (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hc]
    rw [hrho_eq]
    have hden_ge : (giniMean Y) ^ 2 * (r ^ 2 + 1) ≤ (entropyScale X) ^ 2 + (entropyScale Y) ^ 2 := by
      have hGX_eq : giniMean X = r * giniMean Y := (div_mul_cancel₀ _ hGY_pos.ne').symm
      nlinarith [hGX_eq, giniMean_pos_of_lc hX, giniMean_pos_of_lc hY, entropyScale_pos X, entropyScale_pos Y]
    have hnum_le : (entropyScale (Bridge.convDensity X Y)) ^ 2 ≤
        (Real.exp 1 ^ 2 / 4) * ((giniMean Y) ^ 2 * ((r ^ 2 + r + 1) ^ 2 / (r + 1) ^ 2)) := by
      have h1 : entropyScale (Bridge.convDensity X Y) ≤ (Real.exp 1 / 2) * (giniMean Y * ((r ^ 2 + r + 1) / (r + 1))) :=
        hsS.trans (mul_le_mul_of_nonneg_left hGs_le (by positivity))
      have h2 := pow_le_pow_left₀ (entropyScale_pos _).le h1 2
      have h3 : ((Real.exp 1 / 2) * (giniMean Y * ((r ^ 2 + r + 1) / (r + 1)))) ^ 2 =
          (Real.exp 1 ^ 2 / 4) * ((giniMean Y) ^ 2 * ((r ^ 2 + r + 1) ^ 2 / (r + 1) ^ 2)) := by
        field_simp [(by linarith : r + 1 ≠ 0)]; ring
      linarith
    have hbrack : (r ^ 2 + r + 1) ^ 2 / ((r + 1) ^ 2 * (r ^ 2 + 1)) ≤ 17689 / 16393 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r - 9 / 4), sq_nonneg r]
    have he_lt : Real.exp 1 < 68 / 25 := by
      have h := Real.exp_bound (x := (1 : ℝ)) (n := 6) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one, zero_add, abs_one, one_pow] at h
      have := (abs_le.mp h).2; norm_num at this; linarith
    have he2 : Real.exp 1 ^ 2 / 4 < (68 / 25 : ℝ) ^ 2 / 4 := by
      have := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)
      linarith
    calc (entropyScale (Bridge.convDensity X Y)) ^ 2 / ((entropyScale X) ^ 2 + (entropyScale Y) ^ 2)
        ≤ ((Real.exp 1 ^ 2 / 4) * ((giniMean Y) ^ 2 * ((r ^ 2 + r + 1) ^ 2 / (r + 1) ^ 2))) /
            ((giniMean Y) ^ 2 * (r ^ 2 + 1)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (Real.exp 1 ^ 2 / 4) * ((r ^ 2 + r + 1) ^ 2 / ((r + 1) ^ 2 * (r ^ 2 + 1))) := by
          field_simp [hGY_pos.ne', (by linarith : r + 1 ≠ 0), (by positivity : r ^ 2 + 1 ≠ 0)]
      _ ≤ (Real.exp 1 ^ 2 / 4) * (17689 / 16393) := mul_le_mul_of_nonneg_left hbrack (by positivity)
      _ < ((68 / 25 : ℝ) ^ 2 / 4) * (17689 / 16393) := mul_lt_mul_of_pos_right he2 (by norm_num)
      _ < 1996 / 1000 := by norm_num
  rcases le_total (giniMean g) (giniMean f) with hle | hle
  · rw [min_eq_right hle, max_eq_left hle] at hG
    exact hsym f g hf hg hG
  · rw [min_eq_left hle, max_eq_right hle] at hG
    have hcomm : entropyPower (Bridge.convDensity f g) = entropyPower (Bridge.convDensity g f) := by
      unfold entropyPower; congr 4; rw [diffEntropy_eq_integral_pdf1, diffEntropy_eq_integral_pdf1]
      congr 1; funext z
      have hpdf : pdf1 (Bridge.convDensity f g) z = pdf1 (Bridge.convDensity g f) z := by
        rw [pdf1, Bridge.convDensity_pdf_eq, pdf1, Bridge.convDensity_pdf_eq]
        change (∫ x : ℝ, pdf1 f x * pdf1 g (z - x)) = ∫ x : ℝ, pdf1 g x * pdf1 f (z - x)
        have h := integral_sub_left_eq_self (fun y => pdf1 g y * pdf1 f (z - y)) volume z
        rw [← h]; congr 1; funext y; rw [sub_sub_cancel]; ring
      rw [hpdf]
    rw [hcomm, add_comm (entropyPower f)]
    exact hsym g f hg hf hG

/-- Helper: Gini mean of a one-sided exponential density `oneSidedExpPdf a b` is `|a|`. -/
private lemma giniMean_of_ae_oneSidedExp {f : Density 1} {a b : ℝ} (ha : a ≠ 0)
    (hae : ∀ᵐ x ∂volume, pdf1 f x = oneSidedExpPdf a b x) :
    giniMean f = |a| := by
  have hG_exp : giniMean standardExponential = 1 := by
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    have hae_std : ∀ᵐ x ∂volume, pdf1 standardExponential x = oneSidedExpPdf 1 0 x := by
      filter_upwards [hne0] with x hx
      unfold oneSidedExpPdf
      rw [sub_zero, div_one, abs_one, inv_one, one_mul]
      change (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) x = if 0 ≤ x then Real.exp (-x) else 0
      by_cases hp : 0 < x
      · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hp), if_pos hp.le]
      · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hp),
          if_neg (fun hle => hp (lt_of_le_of_ne hle (Ne.symm hx)))]
    have h1 := (gini_entropy_inequality logConcaveLineDensity_standardExponential).2.2.mpr
      ⟨1, 0, one_ne_zero, hae_std⟩
    rw [h1, entropyScale, diffEntropy_standardExponential, sub_self, Real.exp_zero]
  have hne : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simpa using (Set.countable_singleton b).measure_zero volume)
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have ha' : 0 < -a := neg_pos.mpr ha_neg
    have heq : ∀ᵐ x ∂volume, pdf1 f x = pdf1 (shiftDensity b (scaleDensity (-a) ha' (reflectDensity standardExponential))) x := by
      filter_upwards [hae, hne] with x hx hxb
      rw [hx, pdf1_shiftDensity, pdf1_scaleDensity (-a) ha', pdf1_reflectDensity]
      unfold oneSidedExpPdf
      rw [abs_of_neg ha_neg]
      change (if 0 ≤ (x - b) / a then (-a)⁻¹ * Real.exp (-((x - b) / a)) else 0) =
        (-a)⁻¹ * (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (-((x - b) / (-a)))
      have harg : -((x - b) / (-a)) = (x - b) / a := by rw [div_neg, neg_neg]
      rw [harg]
      have hne0 : (x - b) / a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxb) ha
      by_cases hp : 0 < (x - b) / a
      · rw [if_pos hp.le, Set.indicator_of_mem (show (x - b) / a ∈ Ioi (0 : ℝ) from hp)]
      · rw [if_neg (fun hle => hp (lt_of_le_of_ne hle (Ne.symm hne0))),
          Set.indicator_of_notMem (show (x - b) / a ∉ Ioi (0 : ℝ) from hp), mul_zero]
    have hG_eq : giniMean f = giniMean (shiftDensity b (scaleDensity (-a) ha' (reflectDensity standardExponential))) := by
      unfold giniMean
      refine integral_congr_ae (heq.mono fun x hx => integral_congr_ae (heq.mono fun y hy => by dsimp only; rw [hx, hy]))
    rw [hG_eq, giniMean_shiftDensity, giniMean_scaleDensity _ ha', giniMean_reflectDensity, hG_exp, mul_one, abs_of_neg ha_neg]
  · have heq : ∀ᵐ x ∂volume, pdf1 f x = pdf1 (shiftDensity b (scaleDensity a ha_pos standardExponential)) x := by
      filter_upwards [hae, hne] with x hx hxb
      rw [hx, pdf1_shiftDensity, pdf1_scaleDensity a ha_pos]
      unfold oneSidedExpPdf
      rw [abs_of_pos ha_pos]
      change (if 0 ≤ (x - b) / a then a⁻¹ * Real.exp (-((x - b) / a)) else 0) =
        a⁻¹ * (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) ((x - b) / a)
      have hne0 : (x - b) / a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxb) ha
      by_cases hp : 0 < (x - b) / a
      · rw [if_pos hp.le, Set.indicator_of_mem (show (x - b) / a ∈ Ioi (0 : ℝ) from hp)]
      · rw [if_neg (fun hle => hp (lt_of_le_of_ne hle (Ne.symm hne0))),
          Set.indicator_of_notMem (show (x - b) / a ∉ Ioi (0 : ℝ) from hp), mul_zero]
    have hG_eq : giniMean f = giniMean (shiftDensity b (scaleDensity a ha_pos standardExponential)) := by
      unfold giniMean
      refine integral_congr_ae (heq.mono fun x hx => integral_congr_ae (heq.mono fun y hy => by dsimp only; rw [hx, hy]))
    rw [hG_eq, giniMean_shiftDensity, giniMean_scaleDensity _ ha_pos, hG_exp, mul_one, abs_of_pos ha_pos]

/-- **Theorem 3 (`thm:stability`):** qualitative `L¹` stability for near-extremal pairs. -/
theorem reverse_epi_stability (Xn Yn : ℕ → Density 1)
    (hX : ∀ n, LogConcaveLineDensity (Xn n))
    (hY : ∀ n, LogConcaveLineDensity (Yn n))
    (mn mn' : ℕ → ℝ)
    (hmedX : ∀ n, cdf (Xn n) (mn n) = 1 / 2)
    (hmedY : ∀ n, cdf (Yn n) (mn' n) = 1 / 2)
    (hrho : Tendsto (fun n => entropyPower (Bridge.convDensity (Xn n) (Yn n)) /
      (entropyPower (Xn n) + entropyPower (Yn n))) atTop (𝓝 2)) :
    let gn := fun n => min (giniMean (Xn n)) (giniMean (Yn n))
    let hgn := fun n => inv_pos.mpr (lt_min (giniMean_pos_of_lc (hX n)) (giniMean_pos_of_lc (hY n)))
    let Xt := fun n => scaleDensity (gn n)⁻¹ (hgn n) (shiftDensity (-mn n) (Xn n))
    let Yt := fun n => scaleDensity (gn n)⁻¹ (hgn n) (shiftDensity (-mn' n) (Yn n))
    Tendsto (fun n => min
      ((∫ x : ℝ, |pdf1 (Xt n) x - pdf1 centeredExpPos x|) +
       (∫ x : ℝ, |pdf1 (Yt n) x - pdf1 centeredExpNeg x|))
      ((∫ x : ℝ, |pdf1 (Xt n) x - pdf1 centeredExpNeg x|) +
       (∫ x : ℝ, |pdf1 (Yt n) x - pdf1 centeredExpPos x|))) atTop (𝓝 0) := by
  intro gn hgn Xt Yt
  set dist_n : ℕ → ℝ := fun n => min
    ((∫ x : ℝ, |pdf1 (Xt n) x - pdf1 centeredExpPos x|) +
     (∫ x : ℝ, |pdf1 (Yt n) x - pdf1 centeredExpNeg x|))
    ((∫ x : ℝ, |pdf1 (Xt n) x - pdf1 centeredExpNeg x|) +
     (∫ x : ℝ, |pdf1 (Yt n) x - pdf1 centeredExpPos x|))
  have hdist_nn : ∀ n, 0 ≤ dist_n n := fun n =>
    le_min (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
      (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hbad⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ n > N, ε ≤ dist_n n := fun N => by
    obtain ⟨n, hn, hdist⟩ := hbad (N + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdist_nn n)] at hdist
    exact ⟨n, by omega, hdist⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev => Classical.choose (hstep prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hstep (ψ k))).1
  have hψ_bad : ∀ k, ε ≤ dist_n (ψ k) := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (ψ k))).2
  have hrho_sub : Tendsto (fun k => entropyPower (Bridge.convDensity (Xn (ψ k)) (Yn (ψ k))) /
      (entropyPower (Xn (ψ k)) + entropyPower (Yn (ψ k)))) atTop (𝓝 2) :=
    hrho.comp hψ_mono.tendsto_atTop
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (hrho_sub.eventually (Ioi_mem_nhds (by norm_num : (1996 / 1000 : ℝ) < 2)))
  let fn : ℕ → Density 1 := fun k => Xt (ψ (k + K0))
  let gn' : ℕ → Density 1 := fun k => Yt (ψ (k + K0))
  have hgn_pos : ∀ n, 0 < gn n := fun n => lt_min (giniMean_pos_of_lc (hX n)) (giniMean_pos_of_lc (hY n))
  have hXt_lc : ∀ n, LogConcaveLineDensity (Xt n) := fun n =>
    logConcave_scaleDensity (logConcave_shiftDensity (-mn n) (hX n)) (hgn n)
  have hYt_lc : ∀ n, LogConcaveLineDensity (Yt n) := fun n =>
    logConcave_scaleDensity (logConcave_shiftDensity (-mn' n) (hY n)) (hgn n)
  have hcdf_norm : ∀ (Z : Density 1) (m g : ℝ) (hg : 0 < g), cdf Z m = 1 / 2 →
      cdf (scaleDensity g⁻¹ (inv_pos.mpr hg) (shiftDensity (-m) Z)) 0 = 1 / 2 := fun Z m g hg hm => by
    unfold cdf
    have h1 : ∀ x, pdf1 (scaleDensity g⁻¹ (inv_pos.mpr hg) (shiftDensity (-m) Z)) x = g * pdf1 Z (g * x + m) := fun x => by
      rw [pdf1_scaleDensity g⁻¹ (inv_pos.mpr hg), pdf1_shiftDensity, inv_inv, div_inv_eq_mul,
        sub_neg_eq_add, mul_comm x g]
    simp_rw [h1]
    have h2 : ∫ x in Iic (0 : ℝ), g * pdf1 Z (g * x + m) = ∫ u in Iic m, pdf1 Z u := by
      rw [integral_const_mul, ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
      have hmul := Measure.integral_comp_mul_left (a := g) (g := fun t => (Iic (0 : ℝ)).indicator (fun y => pdf1 Z (y + m)) t)
      have h1' : (∫ x : ℝ, (Iic (0 : ℝ)).indicator (fun y => pdf1 Z (g * y + m)) x) =
          ∫ x : ℝ, (Iic (0 : ℝ)).indicator (fun y => pdf1 Z (y + m)) (g * x) := by
        congr 1; funext x
        by_cases hx : x ≤ 0
        · rw [Set.indicator_of_mem (show x ∈ Iic (0 : ℝ) from hx),
            Set.indicator_of_mem (show g * x ∈ Iic (0 : ℝ) by change g * x ≤ 0; nlinarith)]
        · rw [Set.indicator_of_notMem (show x ∉ Iic (0 : ℝ) from hx),
            Set.indicator_of_notMem (show g * x ∉ Iic (0 : ℝ) by change ¬(g * x ≤ 0); push Not at hx ⊢; positivity)]
      rw [h1', hmul, smul_eq_mul, abs_inv, abs_of_pos hg, ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul,
        ← integral_add_right_eq_self (μ := volume) ((Iic m).indicator (pdf1 Z)) m]
      congr 1; funext t
      by_cases ht : t ≤ 0
      · rw [Set.indicator_of_mem (show t ∈ Iic (0 : ℝ) from ht),
          Set.indicator_of_mem (show t + m ∈ Iic m by change t + m ≤ m; linarith)]
      · rw [Set.indicator_of_notMem (show t ∉ Iic (0 : ℝ) from ht),
          Set.indicator_of_notMem (show t + m ∉ Iic m by change ¬(t + m ≤ m); linarith)]
    rw [h2]; exact hm
  have hXt_G : ∀ n, giniMean (Xt n) = giniMean (Xn n) / gn n := fun n => by
    dsimp only [Xt]
    rw [giniMean_scaleDensity _ (hgn n), giniMean_shiftDensity, div_eq_inv_mul]
  have hYt_G : ∀ n, giniMean (Yt n) = giniMean (Yn n) / gn n := fun n => by
    dsimp only [Yt]
    rw [giniMean_scaleDensity _ (hgn n), giniMean_shiftDensity, div_eq_inv_mul]
  have hmin_eq1 : ∀ n, min (giniMean (Xt n)) (giniMean (Yt n)) = 1 := fun n => by
    rw [hXt_G, hYt_G]
    rcases le_total (giniMean (Xn n)) (giniMean (Yn n)) with hle | hle
    · have hgn_eq : gn n = giniMean (Xn n) := min_eq_left hle
      rw [hgn_eq, div_self (giniMean_pos_of_lc (hX n)).ne', min_eq_left ((one_le_div (giniMean_pos_of_lc (hX n))).mpr hle)]
    · have hgn_eq : gn n = giniMean (Yn n) := min_eq_right hle
      rw [hgn_eq, div_self (giniMean_pos_of_lc (hY n)).ne', min_eq_right ((one_le_div (giniMean_pos_of_lc (hY n))).mpr hle)]
  have hG_ge1_X : ∀ n, 1 ≤ giniMean (Xt n) := fun n => by rw [← hmin_eq1 n]; exact min_le_left _ _
  have hG_ge1_Y : ∀ n, 1 ≤ giniMean (Yt n) := fun n => by rw [← hmin_eq1 n]; exact min_le_right _ _
  have hG_le : ∀ k, giniMean (fn k) ≤ 9 / 4 ∧ giniMean (gn' k) ≤ 9 / 4 := fun k => by
    have hlt : max (giniMean (Xn (ψ (k + K0)))) (giniMean (Yn (ψ (k + K0)))) <
        (9 / 4 : ℝ) * gn (ψ (k + K0)) := by
      by_contra h; push Not at h
      have hbad_rho := ratio_lt_of_gini_ratio_ge (hX (ψ (k + K0))) (hY (ψ (k + K0))) h
      have hgood_rho := hK0 (k + K0) (by omega)
      linarith
    have hdiv := (div_lt_iff₀ (hgn_pos (ψ (k + K0)))).mpr hlt
    have h1 : giniMean (fn k) ≤ max (giniMean (Xn (ψ (k + K0)))) (giniMean (Yn (ψ (k + K0)))) / gn (ψ (k + K0)) := by
      dsimp only [fn]; rw [hXt_G]; exact div_le_div_of_nonneg_right (le_max_left _ _) (hgn_pos _).le
    have h2 : giniMean (gn' k) ≤ max (giniMean (Xn (ψ (k + K0)))) (giniMean (Yn (ψ (k + K0)))) / gn (ψ (k + K0)) := by
      dsimp only [gn']; rw [hYt_G]; exact div_le_div_of_nonneg_right (le_max_right _ _) (hgn_pos _).le
    exact ⟨le_of_lt (lt_of_le_of_lt h1 hdiv), le_of_lt (lt_of_le_of_lt h2 hdiv)⟩
  have hsup_le1 : ∀ (Z : Density 1), LogConcaveLineDensity Z → 1 ≤ giniMean Z → ∀ x, pdf1 Z x ≤ 1 := fun Z hZ hGZ x => by
    have h1 := (logConcave_entropy_sup_bounds hZ).2
    have h2 := (gini_entropy_inequality hZ).2.1
    have hs : 1 ≤ entropyScale Z := by
      nlinarith [sq_nonneg ((1 - entropyScale Z * collisionFunc Z) ⊔ 0), entropyScale_pos Z]
    have hM_le : supPdf Z ≤ 1 := by
      have hM_pos : 0 < supPdf Z := supPdf_pos hZ
      have hlog : Real.log (supPdf Z) ≤ 0 := by
        have : 0 ≤ diffEntropy Z - 1 := by
          have := Real.log_le_log one_pos hs; rwa [Real.log_one, entropyScale, Real.log_exp] at this
        linarith
      exact (Real.log_nonpos_iff hM_pos.le).mp hlog
    exact (pdf1_le_supPdf hZ x).trans hM_le
  obtain ⟨φ, f, g, hφ_mono, hf_lc, hg_lc, hf_med, hg_med, hmin_fg, hf_L1, hg_L1, hf_ent, hg_ent, hfg_ent⟩ :=
    logConcave_compactness fn gn'
      (fun k => hXt_lc _) (fun k => hYt_lc _)
      (fun k => hcdf_norm _ _ _ (hgn_pos _) (hmedX _))
      (fun k => hcdf_norm _ _ _ (hgn_pos _) (hmedY _))
      (fun k => ⟨hG_ge1_X _, (hG_le k).1⟩)
      (fun k => ⟨hG_ge1_Y _, (hG_le k).2⟩)
      (fun k => hmin_eq1 _)
      (fun k => hsup_le1 _ (hXt_lc _) (hG_ge1_X _))
      (fun k => hsup_le1 _ (hYt_lc _) (hG_ge1_Y _))
  have hrho_inv : ∀ k, entropyPower (Bridge.convDensity (fn k) (gn' k)) /
      (entropyPower (fn k) + entropyPower (gn' k)) =
      entropyPower (Bridge.convDensity (Xn (ψ (k + K0))) (Yn (ψ (k + K0)))) /
      (entropyPower (Xn (ψ (k + K0))) + entropyPower (Yn (ψ (k + K0)))) := fun k => by
    set n := ψ (k + K0)
    have ha_pos : 0 < (gn n)⁻¹ := hgn n
    have hconv_ent_eq : diffEntropy (Bridge.convDensity (Xt n) (Yt n)) =
        diffEntropy (scaleDensity (gn n)⁻¹ ha_pos (shiftDensity (-(mn n + mn' n)) (Bridge.convDensity (Xn n) (Yn n)))) := by
      rw [diffEntropy_eq_integral_pdf1, diffEntropy_eq_integral_pdf1]
      congr 1; funext z
      have hpdf : pdf1 (Bridge.convDensity (Xt n) (Yt n)) z =
          pdf1 (scaleDensity (gn n)⁻¹ ha_pos (shiftDensity (-(mn n + mn' n)) (Bridge.convDensity (Xn n) (Yn n)))) z := by
        dsimp only [Xt, Yt]
        rw [pdf1_convDensity_scaleDensity (gn n)⁻¹ ha_pos, pdf1_scaleDensity (gn n)⁻¹ ha_pos,
          pdf1_scaleDensity (gn n)⁻¹ ha_pos, pdf1_convDensity_shiftDensity, pdf1_shiftDensity, pdf1_shiftDensity]
        have harg : z / (gn n)⁻¹ - -(mn n + mn' n) = z / (gn n)⁻¹ + mn n + mn' n := by ring
        have harg2 : z / (gn n)⁻¹ - (-mn n + -mn' n) = z / (gn n)⁻¹ + mn n + mn' n := by ring
        rw [harg, harg2]
      rw [hpdf]
    have hNP : ∀ (Z : Density 1) (hZ : LogConcaveLineDensity Z) (b : ℝ),
        entropyPower (scaleDensity (gn n)⁻¹ ha_pos (shiftDensity b Z)) = ((gn n)⁻¹) ^ 2 * entropyPower Z := fun Z hZ b => by
      unfold entropyPower; simp only [Nat.cast_one, div_one]
      rw [diffEntropy_scaleDensity (logConcave_shiftDensity b hZ) ha_pos, diffEntropy_shiftDensity, mul_add, Real.exp_add,
        show 2 * Real.log (gn n)⁻¹ = Real.log (((gn n)⁻¹) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos ha_pos)]
      ring
    have hconv_NP : entropyPower (Bridge.convDensity (Xt n) (Yt n)) =
        ((gn n)⁻¹) ^ 2 * entropyPower (Bridge.convDensity (Xn n) (Yn n)) := by
      have h1 : entropyPower (Bridge.convDensity (Xt n) (Yt n)) =
          entropyPower (scaleDensity (gn n)⁻¹ ha_pos (shiftDensity (-(mn n + mn' n)) (Bridge.convDensity (Xn n) (Yn n)))) := by
        unfold entropyPower; rw [hconv_ent_eq]
      rw [h1, hNP _ (logConcave_conv (hX n) (hY n))]
    dsimp only [fn, gn']
    rw [hconv_NP, hNP _ (hX n), hNP _ (hY n), ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 ha_pos.ne')]
  have hrho_fg : entropyPower (Bridge.convDensity f g) / (entropyPower f + entropyPower g) = 2 := by
    have hlim_num : Tendsto (fun k => entropyPower (Bridge.convDensity (fn (φ k)) (gn' (φ k)))) atTop
        (𝓝 (entropyPower (Bridge.convDensity f g))) := by
      unfold entropyPower; simp only [Nat.cast_one, div_one]
      exact ((Real.continuous_exp.tendsto _).comp (hfg_ent.const_mul 2)).const_mul _
    have hlim_den : Tendsto (fun k => entropyPower (fn (φ k)) + entropyPower (gn' (φ k))) atTop
        (𝓝 (entropyPower f + entropyPower g)) := by
      have h1 : Tendsto (fun k => entropyPower (fn (φ k))) atTop (𝓝 (entropyPower f)) := by
        unfold entropyPower; simp only [Nat.cast_one, div_one]
        exact ((Real.continuous_exp.tendsto _).comp (hf_ent.const_mul 2)).const_mul _
      have h2 : Tendsto (fun k => entropyPower (gn' (φ k))) atTop (𝓝 (entropyPower g)) := by
        unfold entropyPower; simp only [Nat.cast_one, div_one]
        exact ((Real.continuous_exp.tendsto _).comp (hg_ent.const_mul 2)).const_mul _
      exact h1.add h2
    have hlim_q := hlim_num.div hlim_den (by linarith [entropyPower_pos f, entropyPower_pos g])
    have hlim_2 : Tendsto (fun k => entropyPower (Bridge.convDensity (fn (φ k)) (gn' (φ k))) /
        (entropyPower (fn (φ k)) + entropyPower (gn' (φ k)))) atTop (𝓝 2) := by
      simp_rw [hrho_inv]
      exact hrho_sub.comp ((tendsto_add_atTop_nat K0).comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique hlim_q hlim_2
  have heq_main := (reverse_epi_log_concave hf_lc hg_lc).2.mp (by
    have hden : 0 < entropyPower f + entropyPower g := add_pos (entropyPower_pos f) (entropyPower_pos g)
    exact (div_eq_iff hden.ne').mp hrho_fg)
  obtain ⟨a, b, c, ha_ne, hf_ae, hg_ae⟩ := heq_main
  have hGf_eq : giniMean f = |a| := giniMean_of_ae_oneSidedExp ha_ne hf_ae
  have hGg_eq : giniMean g = |a| := by
    have h := giniMean_of_ae_oneSidedExp (neg_ne_zero.mpr ha_ne) hg_ae
    rwa [abs_neg] at h
  have habs_a : |a| = 1 := by rw [hGf_eq, hGg_eq, min_self] at hmin_fg; exact hmin_fg
  -- Identify `b` and `c` from `cdf f 0 = 1/2` and `cdf g 0 = 1/2`:
  have hmed_pos : ∀ (Z : Density 1) (d : ℝ), cdf Z 0 = 1 / 2 →
      (∀ᵐ x ∂volume, pdf1 Z x = oneSidedExpPdf 1 d x) →
      ∀ᵐ x ∂volume, pdf1 Z x = pdf1 centeredExpPos x := fun Z d hZmed hZae => by
    have hcdf_eq : ∫ x in Iic (0 : ℝ), oneSidedExpPdf 1 d x = 1 / 2 := by
      rw [← hZmed]; unfold cdf; exact setIntegral_congr_ae measurableSet_Iic (hZae.mono fun x hx _ => hx.symm)
    have hd_le : d ≤ 0 := by
      by_contra hgt; push Not at hgt
      have h0 : ∫ x in Iic (0 : ℝ), oneSidedExpPdf 1 d x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        unfold oneSidedExpPdf; rw [div_one, if_neg (by linarith [Set.mem_Iic.mp hx])]
      linarith
    have hval : ∫ x in Iic (0 : ℝ), oneSidedExpPdf 1 d x = 1 - Real.exp d := by
      have hpt : ∀ x ∈ Iic (0 : ℝ), oneSidedExpPdf 1 d x = (Icc d 0).indicator (fun t => Real.exp (-(t - d))) x := fun x hx => by
        unfold oneSidedExpPdf; rw [div_one, abs_one, inv_one, one_mul]
        by_cases hdx : d ≤ x
        · rw [if_pos (by linarith), Set.indicator_of_mem (show x ∈ Icc d 0 from ⟨hdx, hx⟩)]
        · rw [if_neg (by linarith), Set.indicator_of_notMem (show x ∉ Icc d 0 from fun h => hdx h.1)]
      rw [setIntegral_congr_fun measurableSet_Iic hpt, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.mpr (fun (x : ℝ) (hx : x ∈ Icc d 0) => hx.2), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd_le]
      have hd_deriv : ∀ t ∈ uIcc d 0, HasDerivAt (fun u => -Real.exp (-(u - d))) (Real.exp (-(t - d))) t := fun t _ => by
        have h1 : HasDerivAt (fun u => -(u - d)) (-1) t := by
          have h' : HasDerivAt (fun u => d - u) (-1) t := by simpa using (hasDerivAt_id t).const_sub d
          exact h'.congr_of_eventuallyEq (Eventually.of_forall fun u => by ring)
        have h2 := h1.exp.neg
        simpa [Pi.neg_def] using h2
      have hci : IntervalIntegrable (fun t => Real.exp (-(t - d))) volume d 0 :=
        (by fun_prop : ContinuousOn (fun t => Real.exp (-(t - d))) (uIcc d 0)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_deriv hci]
      simp; ring
    have hd_eq : d = -Real.log 2 := by
      have hexp : Real.exp d = 1 / 2 := by linarith
      have hlog := congrArg Real.log hexp
      rw [Real.log_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
      exact hlog
    have hne : ∀ᵐ x ∂volume, x ≠ -Real.log 2 := ae_iff.mpr (by simpa using (Set.countable_singleton (-Real.log 2)).measure_zero volume)
    filter_upwards [hZae, hne] with x hx hxd
    rw [hx, hd_eq]; unfold centeredExpPos oneSidedExpPdf
    rw [pdf1_shiftDensity, sub_neg_eq_add, div_one, abs_one, inv_one, one_mul]
    change (if 0 ≤ x + Real.log 2 then Real.exp (-(x + Real.log 2)) else 0) =
      (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (x + Real.log 2)
    have hne0 : x + Real.log 2 ≠ 0 := by intro h; exact hxd (by linarith)
    by_cases hp : 0 < x + Real.log 2
    · rw [if_pos hp.le, Set.indicator_of_mem (show x + Real.log 2 ∈ Ioi (0 : ℝ) from hp)]
    · rw [if_neg (fun hle => hp (lt_of_le_of_ne hle (Ne.symm hne0))),
        Set.indicator_of_notMem (show x + Real.log 2 ∉ Ioi (0 : ℝ) from hp)]
  have hmed_neg : ∀ (Z : Density 1) (d : ℝ), cdf Z 0 = 1 / 2 →
      (∀ᵐ x ∂volume, pdf1 Z x = oneSidedExpPdf (-1) d x) →
      ∀ᵐ x ∂volume, pdf1 Z x = pdf1 centeredExpNeg x := fun Z d hZmed hZae => by
    have hcdf_eq : ∫ x in Iic (0 : ℝ), oneSidedExpPdf (-1) d x = 1 / 2 := by
      rw [← hZmed]; unfold cdf; exact setIntegral_congr_ae measurableSet_Iic (hZae.mono fun x hx _ => hx.symm)
    have hint_sub : ∀ (a c : ℝ), ∫ x in Iic c, Real.exp (x - a) = Real.exp (-(a - c)) := fun a c => by
      have h1 := integral_comp_neg_Ioi (c := -c) (f := fun u : ℝ => Real.exp (u - a))
      rw [neg_neg] at h1
      rw [← h1]
      have h2 : ∫ u in Ioi (-c), Real.exp (-u - a) = ∫ u in Ioi (a - c), Real.exp (-u) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self (μ := volume) ((Ioi (a - c)).indicator (fun u => Real.exp (-u))) a]
        congr 1; funext u
        by_cases hu : -c < u
        · rw [Set.indicator_of_mem (show u ∈ Ioi (-c) from hu),
            Set.indicator_of_mem (show u + a ∈ Ioi (a - c) by change a - c < u + a; linarith)]
          congr 1; ring
        · rw [Set.indicator_of_notMem (show u ∉ Ioi (-c) from hu),
            Set.indicator_of_notMem (show u + a ∉ Ioi (a - c) by change ¬(a - c < u + a); linarith)]
      rw [h2, integral_exp_neg_Ioi (a - c)]
    have hd_ge : 0 ≤ d := by
      by_contra hlt; push Not at hlt
      have h1 : ∫ x in Iic (0 : ℝ), oneSidedExpPdf (-1) d x = 1 := by
        have hpt : ∀ x ∈ Iic (0 : ℝ), oneSidedExpPdf (-1) d x = (Iic d).indicator (fun t => Real.exp (t - d)) x := fun x hx => by
          unfold oneSidedExpPdf; rw [abs_neg, abs_one, inv_one, one_mul, div_neg, div_one]
          by_cases hxd : x ≤ d
          · rw [if_pos (by linarith), Set.indicator_of_mem hxd]; congr 1; ring
          · rw [if_neg (by linarith), Set.indicator_of_notMem hxd]
        rw [setIntegral_congr_fun measurableSet_Iic hpt, setIntegral_indicator measurableSet_Iic,
          inter_eq_right.mpr (Iic_subset_Iic.mpr hlt.le), hint_sub d d, sub_self, neg_zero, Real.exp_zero]
      linarith
    have hval : ∫ x in Iic (0 : ℝ), oneSidedExpPdf (-1) d x = Real.exp (-d) := by
      have hpt : ∀ x ∈ Iic (0 : ℝ), oneSidedExpPdf (-1) d x = Real.exp (x - d) := fun x hx => by
        unfold oneSidedExpPdf; rw [abs_neg, abs_one, inv_one, one_mul, div_neg, div_one,
          if_pos (by linarith [Set.mem_Iic.mp hx])]; congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Iic hpt, hint_sub d 0, sub_zero]
    have hd_eq : d = Real.log 2 := by
      have hexp : Real.exp (-d) = 1 / 2 := by linarith
      have hlog := congrArg Real.log hexp
      rw [Real.log_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
      linarith
    have hne : ∀ᵐ x ∂volume, x ≠ Real.log 2 := ae_iff.mpr (by simpa using (Set.countable_singleton (Real.log 2)).measure_zero volume)
    filter_upwards [hZae, hne] with x hx hxd
    rw [hx, hd_eq]; unfold centeredExpNeg oneSidedExpPdf
    rw [pdf1_shiftDensity, abs_neg, abs_one, inv_one, one_mul, div_neg, div_one]
    change (if 0 ≤ -(x - Real.log 2) then Real.exp (-(-(x - Real.log 2))) else 0) =
      reflectedExponential.pdf (fun _ => x - Real.log 2)
    have href_pdf : reflectedExponential.pdf (fun _ => x - Real.log 2) =
        (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (-(x - Real.log 2)) := by
      unfold reflectedExponential Bridge.scaleDensity1D standardExponential
      simp only [abs_neg, abs_one, inv_one, one_mul]
      have harg : (-1 : ℝ)⁻¹ * (x - Real.log 2) = -(x - Real.log 2) := by ring
      rw [harg]
      rfl
    rw [href_pdf]
    have hne0 : -(x - Real.log 2) ≠ 0 := by intro h; exact hxd (by linarith)
    by_cases hp : 0 < -(x - Real.log 2)
    · rw [if_pos hp.le, Set.indicator_of_mem (show -(x - Real.log 2) ∈ Ioi (0 : ℝ) from hp)]
    · rw [if_neg (fun hle => hp (lt_of_le_of_ne hle (Ne.symm hne0))),
        Set.indicator_of_notMem (show -(x - Real.log 2) ∉ Ioi (0 : ℝ) from hp)]
  -- Deduce `dist_n (ψ (φ k + K0)) → 0`, contradicting `ε ≤ dist_n (ψ (φ k + K0))`:
  have hdist_sub_zero : Tendsto (fun k => dist_n (ψ (φ k + K0))) atTop (𝓝 0) := by
    rcases eq_or_eq_neg_of_abs_eq habs_a with rfl | rfl
    · have hf_pos := hmed_pos f b hf_med hf_ae
      have hg_neg := hmed_neg g c hg_med hg_ae
      have h1 : Tendsto (fun k => (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 centeredExpPos x|) +
          (∫ x : ℝ, |pdf1 (gn' (φ k)) x - pdf1 centeredExpNeg x|)) atTop (𝓝 0) := by
        have ha : ∀ k, (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 centeredExpPos x|) =
            ∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x| :=
          fun k => integral_congr_ae (hf_pos.mono fun x hx => by dsimp only; rw [← hx])
        have hb : ∀ k, (∫ x : ℝ, |pdf1 (gn' (φ k)) x - pdf1 centeredExpNeg x|) =
            ∫ x : ℝ, |pdf1 (gn' (φ k)) x - pdf1 g x| :=
          fun k => integral_congr_ae (hg_neg.mono fun x hx => by dsimp only; rw [← hx])
        simp_rw [ha, hb]; simpa using hf_L1.add hg_L1
      refine squeeze_zero (fun k => hdist_nn _) (fun k => min_le_left _ _) h1
    · have hf_neg := hmed_neg f b hf_med hf_ae
      have hg_pos := hmed_pos g c hg_med (by simpa using hg_ae)
      have h1 : Tendsto (fun k => (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 centeredExpNeg x|) +
          (∫ x : ℝ, |pdf1 (gn' (φ k)) x - pdf1 centeredExpPos x|)) atTop (𝓝 0) := by
        have ha : ∀ k, (∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 centeredExpNeg x|) =
            ∫ x : ℝ, |pdf1 (fn (φ k)) x - pdf1 f x| :=
          fun k => integral_congr_ae (hf_neg.mono fun x hx => by dsimp only; rw [← hx])
        have hb : ∀ k, (∫ x : ℝ, |pdf1 (gn' (φ k)) x - pdf1 centeredExpPos x|) =
            ∫ x : ℝ, |pdf1 (gn' (φ k)) x - pdf1 g x| :=
          fun k => integral_congr_ae (hg_pos.mono fun x hx => by dsimp only; rw [← hx])
        simp_rw [ha, hb]; simpa using hf_L1.add hg_L1
      refine squeeze_zero (fun k => hdist_nn _) (fun k => min_le_right _ _) h1
  have hge_eps : ε ≤ 0 := ge_of_tendsto' hdist_sub_zero fun k => hψ_bad (φ k + K0)
  linarith

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
