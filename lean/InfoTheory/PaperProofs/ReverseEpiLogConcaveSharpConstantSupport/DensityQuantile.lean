/-
# Lemma 1(iii)–(v): Density-Quantile Representation, Sup-Entropy, and Collision Bounds

This module proves parts (iii), (iv), and (v) of Lemma 1 in *The Sharp Constant in the Reverse
Entropy Power Inequality for Log-Concave Random Variables on the Line*:

- **Lemma 1(iii)**: for a log-concave density `f`, the density-quantile function
  `p(u) = f(Q(u))` is concave and continuous on `(0, 1)`, satisfies `sup p = M_Z`, and obeys
  `h(Z) = -∫_0^1 log p(u) du`, `T_Z = 2 ∫_0^1 p(u) du`, and `G_Z = 2 ∫_0^1 u(1-u)/p(u) du`.
- **Lemma 1(iv)**: `-log M_Z ≤ h(Z) ≤ 1 - log M_Z`, equivalently `e⁻¹ ≤ s_Z M_Z ≤ 1`.
- **Lemma 1(v)**: `s_Z T_Z ≥ 2 / e`.
-/

import Mathlib.Analysis.Convex.Integral
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.LogConcaveQuantile

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Section 1: Quantile and Density-Quantile Functions for a Log-Concave Density -/

/-- The open support `I = interior {x | 0 < pdf1 f x}` of a 1D density `f`. -/
def openSupport (f : Density 1) : Set ℝ := interior {x : ℝ | 0 < pdf1 f x}

/-- Quantile function `Q = F⁻¹ : (0, 1) → openSupport f` of a log-concave density `f`. -/
noncomputable def quantileFunc (f : Density 1) (u : ℝ) : ℝ :=
  openQuantile (pdf1 f) 1 (openSupport f) u

/-- Density-quantile function `p(u) = f(Q(u))` on `(0, 1)`. -/
noncomputable def densityQuantile (f : Density 1) (u : ℝ) : ℝ :=
  pdf1 f (quantileFunc f u)

lemma normCdf_one_eq_cdf (f : Density 1) : normCdf (pdf1 f) 1 = cdf f := by
  funext x; unfold normCdf cdf; simp

lemma quantileFunc_spec {f : Density 1} (hf : LogConcaveLineDensity f) :
    (∀ u ∈ Ioo 0 1, quantileFunc f u ∈ openSupport f ∧ cdf f (quantileFunc f u) = u) ∧
    (∀ x ∈ openSupport f, quantileFunc f (cdf f x) = x) ∧
    StrictMonoOn (quantileFunc f) (Ioo 0 1) ∧
    ContinuousOn (quantileFunc f) (Ioo 0 1) ∧
    (∀ u ∈ Ioo 0 1, HasDerivAt (quantileFunc f) (1 / densityQuantile f u) u) := by
  have hzero : ∀ᵐ t : ℝ, t ∉ openSupport f → pdf1 f t = 0 := by
    filter_upwards [convex_diff_interior_measure_zero hf.1] with t ht hnot
    exact le_antisymm (not_lt.mp (ht hnot)) (pdf1_nonneg f t)
  have hspec := openQuantile_spec isOpen_interior hf.1.interior
    (logConcave_support_interior_nonempty hf) (pdf1_integrable f) (pdf1_nonneg f)
    (logConcave_continuousOn_interior hf) (fun t ht => interior_subset ht) hzero
    (pdf1_integral_one f) one_pos
  rw [normCdf_one_eq_cdf] at hspec
  exact hspec

lemma densityQuantile_pos {f : Density 1} (hf : LogConcaveLineDensity f)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < densityQuantile f u :=
  interior_subset ((quantileFunc_spec hf).1 u hu).1

lemma densityQuantile_continuousOn {f : Density 1} (hf : LogConcaveLineDensity f) :
    ContinuousOn (densityQuantile f) (Ioo 0 1) :=
  (logConcave_continuousOn_interior hf).comp (quantileFunc_spec hf).2.2.2.1
    fun u hu => ((quantileFunc_spec hf).1 u hu).1

lemma pdf1_bddAbove_of_logConcave {f : Density 1} (hf : LogConcaveLineDensity f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, pdf1 f x ≤ C := by
  obtain ⟨κ, C, hκ, hC, hbound⟩ := logConcave_exp_bound hf
  refine ⟨C, hC, fun x => (hbound x).trans ?_⟩
  calc C * Real.exp (-κ * |x|) ≤ C * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])) hC.le
    _ = C := mul_one C

lemma supPdf_bddAbove {f : Density 1} (hf : LogConcaveLineDensity f) :
    BddAbove (pdf1 f '' {x : ℝ | 0 < pdf1 f x}) := by
  obtain ⟨C, _, hC⟩ := pdf1_bddAbove_of_logConcave hf
  exact ⟨C, by rintro _ ⟨x, _, rfl⟩; exact hC x⟩

lemma supPdf_openSupport_eq {f : Density 1} (hf : LogConcaveLineDensity f) :
    sSup (pdf1 f '' openSupport f) = supPdf f := by
  unfold supPdf
  obtain ⟨x₁, hx₁⟩ := logConcave_support_interior_nonempty hf
  have hne_open : (pdf1 f '' openSupport f).Nonempty := ⟨pdf1 f x₁, mem_image_of_mem _ hx₁⟩
  have hba_open : BddAbove (pdf1 f '' openSupport f) :=
    (supPdf_bddAbove hf).mono (image_mono interior_subset)
  refine le_antisymm
    (csSup_le_csSup (supPdf_bddAbove hf) hne_open (image_mono interior_subset))
    (csSup_le ⟨pdf1 f x₁, mem_image_of_mem _ (interior_subset hx₁)⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  -- For any `t ∈ (0, 1)`, `(1 - t) * x + t * x₁ ∈ openSupport f` and `f((1-t)x + t x₁) ≥ f(x)^(1-t) f(x₁)^t`.
  have hle_all : ∀ t ∈ Ioo (0 : ℝ) 1,
      pdf1 f x ^ (1 - t) * pdf1 f x₁ ^ t ≤ sSup (pdf1 f '' openSupport f) := fun t ht => by
    have hmem_int : (1 - t) * x + t * x₁ ∈ openSupport f := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₁ hx₁
      refine mem_interior.mpr ⟨Metric.ball ((1 - t) * x + t * x₁) (t * ε), fun y hy => ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (mul_pos ht.1 hε)⟩
      set z := x₁ + (y - ((1 - t) * x + t * x₁)) / t
      have hz_ball : z ∈ Metric.ball x₁ ε := by
        rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
        rw [show z - x₁ = (y - ((1 - t) * x + t * x₁)) / t by dsimp only [z]; ring,
          abs_div, abs_of_pos ht.1, div_lt_iff₀ ht.1]; linarith
      have hy_eq : y = (1 - t) • x + t • z := by
        simp only [smul_eq_mul]; dsimp only [z]; field_simp [ht.1.ne']; ring
      rw [hy_eq]
      exact hf.1 hx (interior_subset (hball hz_ball)) (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    have hx_pos : 0 < pdf1 f x := hx
    have hx1_pos : 0 < pdf1 f x₁ := interior_subset hx₁
    have hlc := hf.2 hx_pos hx1_pos (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    have hpos_c : 0 < pdf1 f ((1 - t) * x + t * x₁) := interior_subset hmem_int
    have hge : pdf1 f x ^ (1 - t) * pdf1 f x₁ ^ t ≤ pdf1 f ((1 - t) * x + t * x₁) := by
      rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hx1_pos, ← Real.exp_add]
      calc Real.exp (Real.log (pdf1 f x) * (1 - t) + Real.log (pdf1 f x₁) * t)
          ≤ Real.exp (Real.log (pdf1 f ((1 - t) * x + t * x₁))) := by
            apply Real.exp_le_exp.mpr
            simp only [smul_eq_mul] at hlc
            change (1 - t) * Real.log (pdf1 f x) + t * Real.log (pdf1 f x₁) ≤
              Real.log (pdf1 f ((1 - t) * x + t * x₁)) at hlc
            linarith
        _ = pdf1 f ((1 - t) * x + t * x₁) := Real.exp_log hpos_c
    exact hge.trans (le_csSup hba_open (mem_image_of_mem _ hmem_int))
  -- Take `t → 0⁺`:
  have hlim : Tendsto (fun t : ℝ => pdf1 f x ^ (1 - t) * pdf1 f x₁ ^ t) (𝓝[>] 0) (𝓝 (pdf1 f x)) := by
    have hx_pos : 0 < pdf1 f x := hx
    have hx1_pos : 0 < pdf1 f x₁ := interior_subset hx₁
    have hcont : ContinuousAt (fun t : ℝ => pdf1 f x ^ (1 - t) * pdf1 f x₁ ^ t) 0 :=
      (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hx_pos.ne')).mul
        (continuousAt_const.rpow continuousAt_id (Or.inl hx1_pos.ne'))
    have htend : Tendsto (fun t : ℝ => pdf1 f x ^ (1 - t) * pdf1 f x₁ ^ t) (𝓝[>] 0)
        (𝓝 (pdf1 f x ^ (1 - (0 : ℝ)) * pdf1 f x₁ ^ (0 : ℝ))) :=
      hcont.continuousWithinAt.tendsto
    convert htend using 2; simp
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hle_all t ht)

lemma densityQuantile_sup {f : Density 1} (hf : LogConcaveLineDensity f) :
    sSup (densityQuantile f '' Ioo 0 1) = supPdf f := by
  rw [← supPdf_openSupport_eq hf]
  unfold densityQuantile
  congr 1
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨quantileFunc f u, ((quantileFunc_spec hf).1 u hu).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hspec := quantileFunc_spec hf
    have hzero : ∀ᵐ t : ℝ, t ∉ openSupport f → pdf1 f t = 0 := by
      filter_upwards [convex_diff_interior_measure_zero hf.1] with t ht hnot
      exact le_antisymm (not_lt.mp (ht hnot)) (pdf1_nonneg f t)
    have himg := (normCdf_strictMonoOn_and_image isOpen_interior hf.1.interior
      (logConcave_support_interior_nonempty hf) (pdf1_integrable f) (pdf1_nonneg f)
      (logConcave_continuousOn_interior hf) (fun t ht => interior_subset ht) hzero
      (pdf1_integral_one f) one_pos).2
    rw [normCdf_one_eq_cdf] at himg
    have hx' : x ∈ interior {x : ℝ | 0 < f.pdf fun _ => x} := hx
    have hu : cdf f x ∈ Ioo 0 1 := himg ▸ mem_image_of_mem _ hx'
    exact ⟨cdf f x, hu, by dsimp only; rw [hspec.2.1 x hx]⟩

lemma supPdf_pos {f : Density 1} (hf : LogConcaveLineDensity f) : 0 < supPdf f := by
  obtain ⟨x₀, hx₀⟩ := logConcave_support_interior_nonempty hf
  exact lt_of_lt_of_le (interior_subset hx₀) (le_csSup (supPdf_bddAbove hf) (mem_image_of_mem _ (interior_subset hx₀)))

lemma densityQuantile_le_supPdf {f : Density 1} (hf : LogConcaveLineDensity f)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : densityQuantile f u ≤ supPdf f :=
  le_csSup (supPdf_bddAbove hf) (mem_image_of_mem _ (interior_subset ((quantileFunc_spec hf).1 u hu).1))

/-! ### Section 2: Concavity of the Density-Quantile Function `p(u)` (Lemma 1(iii)) -/

/-- Supporting-line inequality on `[a, b]` when `t ↦ exp(c * t) * f(t)` is antitone on `[a, b]`:
`f(b) - f(a) ≤ -c * (F(b) - F(a))`. -/
private lemma exp_mul_antitone_cdf_bound {f : Density 1} {a b c : ℝ} (hab : a ≤ b)
    (hant : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.exp (c * t) * pdf1 f t ≤ Real.exp (c * s) * pdf1 f s) :
    pdf1 f b - pdf1 f a ≤ -c * (cdf f b - cdf f a) := by
  have hcdf_eq : cdf f b - cdf f a = ∫ t in a..b, pdf1 f t := by
    have h := normCdf_sub_eq_intervalIntegral (A := 1) (pdf1_integrable f) a b
    simpa [normCdf_one_eq_cdf] using h
  rw [hcdf_eq]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · -- `c < 0`: for `t ∈ [a, b]`, `f(t) ≥ f(b) * exp(c * (b - t))`.
    have hlb : ∀ t ∈ Icc a b, pdf1 f b * Real.exp (c * (b - t)) ≤ pdf1 f t := fun t ht => by
      have h1 := hant t ht b ⟨hab, le_rfl⟩ ht.2
      have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
      calc pdf1 f b * Real.exp (c * (b - t))
          = (Real.exp (c * b) * pdf1 f b) * Real.exp (-(c * t)) := by
              rw [mul_comm (Real.exp (c * b)), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (Real.exp (c * t) * pdf1 f t) * Real.exp (-(c * t)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = pdf1 f t := by rw [mul_comm (Real.exp (c * t)), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hint_le : ∫ t in a..b, pdf1 f b * Real.exp (c * (b - t)) ≤ ∫ t in a..b, pdf1 f t :=
      intervalIntegral.integral_mono_on hab
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
        (pdf1_integrable f).intervalIntegrable hlb
    have hint_eval : ∫ t in a..b, pdf1 f b * Real.exp (c * (b - t)) =
        pdf1 f b * ((Real.exp (c * (b - a)) - 1) / c) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun t => -(Real.exp (c * (b - t)) / c)) (Real.exp (c * (b - t))) t := fun t _ => by
        have h1 : HasDerivAt (fun t => c * (b - t)) (-c) t := by
          simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul c
        have h2 := (h1.exp.div_const c).neg
        refine h2.congr_deriv ?_
        field_simp [hc.ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [hint_eval] at hint_le
    have hmul := mul_le_mul_of_nonpos_left hint_le hc.le
    have h1 : c * (pdf1 f b * ((Real.exp (c * (b - a)) - 1) / c)) =
        pdf1 f b * Real.exp (c * (b - a)) - pdf1 f b := by field_simp [hc.ne]
    have hba_le : pdf1 f b * Real.exp (c * (b - a)) ≤ pdf1 f a := hlb a ⟨le_rfl, hab⟩
    linarith
  · -- `c = 0`: `f(b) ≤ f(a)`.
    have h1 := hant a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    simp only [zero_mul, Real.exp_zero, one_mul, neg_zero] at h1 ⊢
    linarith
  · -- `c > 0`: for `t ∈ [a, b]`, `f(t) ≤ f(a) * exp(-c * (t - a))`.
    have hub : ∀ t ∈ Icc a b, pdf1 f t ≤ pdf1 f a * Real.exp (-c * (t - a)) := fun t ht => by
      have h1 := hant a ⟨le_rfl, hab⟩ t ht ht.1
      calc pdf1 f t = (Real.exp (c * t) * pdf1 f t) * Real.exp (-(c * t)) := by
              rw [mul_comm (Real.exp (c * t)), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (Real.exp (c * a) * pdf1 f a) * Real.exp (-(c * t)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = pdf1 f a * Real.exp (-c * (t - a)) := by
              rw [mul_comm (Real.exp (c * a)), mul_assoc, ← Real.exp_add]; congr 2; ring
    have hint_le : ∫ t in a..b, pdf1 f t ≤ ∫ t in a..b, pdf1 f a * Real.exp (-c * (t - a)) :=
      intervalIntegral.integral_mono_on hab (pdf1_integrable f).intervalIntegrable
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _)
        hub
    have hint_eval : ∫ t in a..b, pdf1 f a * Real.exp (-c * (t - a)) =
        pdf1 f a * ((1 - Real.exp (-c * (b - a))) / c) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun t => -(Real.exp (-c * (t - a)) / c)) (Real.exp (-c * (t - a))) t := fun t _ => by
        have h1 : HasDerivAt (fun t => -c * (t - a)) (-c) t := by
          simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (-c)
        have h2 := (h1.exp.div_const c).neg
        refine h2.congr_deriv ?_
        field_simp [hc.ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [hint_eval] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hc.le
    have h1 : c * (pdf1 f a * ((1 - Real.exp (-c * (b - a))) / c)) =
        pdf1 f a - pdf1 f a * Real.exp (-c * (b - a)) := by field_simp [hc.ne]
    have hba_le : pdf1 f b ≤ pdf1 f a * Real.exp (-c * (b - a)) := hub b ⟨hab, le_rfl⟩
    linarith

/-- Symmetric supporting-line inequality on `[a, b]` when `t ↦ exp(c * t) * f(t)` is monotone on `[a, b]`:
`f(a) - f(b) ≤ c * (F(b) - F(a))` (i.e. `f(a) - f(b) ≤ -c * (F(a) - F(b))`). -/
private lemma exp_mul_monotone_cdf_bound {f : Density 1} {a b c : ℝ} (hab : a ≤ b)
    (hmon : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.exp (c * s) * pdf1 f s ≤ Real.exp (c * t) * pdf1 f t) :
    pdf1 f a - pdf1 f b ≤ c * (cdf f b - cdf f a) := by
  have hcdf_eq : cdf f b - cdf f a = ∫ t in a..b, pdf1 f t := by
    have h := normCdf_sub_eq_intervalIntegral (A := 1) (pdf1_integrable f) a b
    simpa [normCdf_one_eq_cdf] using h
  rw [hcdf_eq]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · -- `c < 0`: for `t ∈ [a, b]`, `f(t) ≤ f(b) * exp(c * (b - t))`.
    have hub : ∀ t ∈ Icc a b, pdf1 f t ≤ pdf1 f b * Real.exp (c * (b - t)) := fun t ht => by
      have h1 := hmon t ht b ⟨hab, le_rfl⟩ ht.2
      calc pdf1 f t = (Real.exp (c * t) * pdf1 f t) * Real.exp (-(c * t)) := by
              rw [mul_comm (Real.exp (c * t)), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (Real.exp (c * b) * pdf1 f b) * Real.exp (-(c * t)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = pdf1 f b * Real.exp (c * (b - t)) := by
              rw [mul_comm (Real.exp (c * b)), mul_assoc, ← Real.exp_add]; congr 2; ring
    have hint_le : ∫ t in a..b, pdf1 f t ≤ ∫ t in a..b, pdf1 f b * Real.exp (c * (b - t)) :=
      intervalIntegral.integral_mono_on hab (pdf1_integrable f).intervalIntegrable
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
        hub
    have hint_eval : ∫ t in a..b, pdf1 f b * Real.exp (c * (b - t)) =
        pdf1 f b * ((Real.exp (c * (b - a)) - 1) / c) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun t => -(Real.exp (c * (b - t)) / c)) (Real.exp (c * (b - t))) t := fun t _ => by
        have h1 : HasDerivAt (fun t => c * (b - t)) (-c) t := by
          simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul c
        have h2 := (h1.exp.div_const c).neg
        refine h2.congr_deriv ?_
        field_simp [hc.ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [hint_eval] at hint_le
    have hmul := mul_le_mul_of_nonpos_left hint_le hc.le
    have h1 : c * (pdf1 f b * ((Real.exp (c * (b - a)) - 1) / c)) =
        pdf1 f b * Real.exp (c * (b - a)) - pdf1 f b := by field_simp [hc.ne]
    have hab_le : pdf1 f a ≤ pdf1 f b * Real.exp (c * (b - a)) := hub a ⟨le_rfl, hab⟩
    linarith
  · -- `c = 0`: `f(a) ≤ f(b)`.
    have h1 := hmon a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    simp only [zero_mul, Real.exp_zero, one_mul] at h1 ⊢
    linarith
  · -- `c > 0`: for `t ∈ [a, b]`, `f(t) ≥ f(a) * exp(-c * (t - a))`.
    have hlb : ∀ t ∈ Icc a b, pdf1 f a * Real.exp (-c * (t - a)) ≤ pdf1 f t := fun t ht => by
      have h1 := hmon a ⟨le_rfl, hab⟩ t ht ht.1
      calc pdf1 f a * Real.exp (-c * (t - a))
          = (Real.exp (c * a) * pdf1 f a) * Real.exp (-(c * t)) := by
              rw [mul_comm (Real.exp (c * a)), mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (Real.exp (c * t) * pdf1 f t) * Real.exp (-(c * t)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = pdf1 f t := by rw [mul_comm (Real.exp (c * t)), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hint_le : ∫ t in a..b, pdf1 f a * Real.exp (-c * (t - a)) ≤ ∫ t in a..b, pdf1 f t :=
      intervalIntegral.integral_mono_on hab
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _)
        (pdf1_integrable f).intervalIntegrable hlb
    have hint_eval : ∫ t in a..b, pdf1 f a * Real.exp (-c * (t - a)) =
        pdf1 f a * ((1 - Real.exp (-c * (b - a))) / c) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun t => -(Real.exp (-c * (t - a)) / c)) (Real.exp (-c * (t - a))) t := fun t _ => by
        have h1 : HasDerivAt (fun t => -c * (t - a)) (-c) t := by
          simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (-c)
        have h2 := (h1.exp.div_const c).neg
        refine h2.congr_deriv ?_
        field_simp [hc.ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [hint_eval] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hc.le
    have h1 : c * (pdf1 f a * ((1 - Real.exp (-c * (b - a))) / c)) =
        pdf1 f a - pdf1 f a * Real.exp (-c * (b - a)) := by field_simp [hc.ne]
    have hab_le : pdf1 f a * Real.exp (-c * (b - a)) ≤ pdf1 f b := hlb b ⟨hab, le_rfl⟩
    linarith

/-- Helper: secant slope inequality for `ConcaveOn`. -/
private lemma concave_secant_le' {S : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ S g)
    {a b c : ℝ} (ha : a ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    (g c - g b) / (c - b) ≤ (g b - g a) / (b - a) := by
  have hac : 0 < c - a := by linarith
  have h1 : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) hac.le
  have h2 : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) hac.le
  have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp [hac.ne']; ring
  have hcomb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]; field_simp [hac.ne']; ring
  have hineq := hg.2 ha hc h1 h2 hsum
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  rw [div_le_div_iff₀ (by linarith : 0 < c - b) (by linarith : 0 < b - a)]
  have hmul := mul_le_mul_of_nonneg_left hineq hac.le
  have hl : (c - a) * ((c - b) / (c - a) * g a + (b - a) / (c - a) * g c) =
      (c - b) * g a + (b - a) * g c := by field_simp [hac.ne']
  linarith

/-- **Lemma 1(iii) — Concavity of the density-quantile function `p(u) = f(Q(u))` on `(0, 1)`.** -/
theorem densityQuantile_concave {f : Density 1} (hf : LogConcaveLineDensity f) :
    ConcaveOn ℝ (Ioo 0 1) (densityQuantile f) := by
  -- Every `u₁ ∈ (0, 1)` admits a supporting line `p(u) ≤ p(u₁) - c * (u - u₁)` for all `u ∈ (0, 1)`.
  have hsupport : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1,
      densityQuantile f u ≤ densityQuantile f u₁ - c * (u - u₁) := by
    intro u₁ hu₁
    set x₁ := quantileFunc f u₁
    have hx₁ : x₁ ∈ openSupport f := ((quantileFunc_spec hf).1 u₁ hu₁).1
    have hlc : ConcaveOn ℝ {x : ℝ | 0 < pdf1 f x} (fun x => Real.log (pdf1 f x)) := hf
    -- Choose `-c` to be the infimum of left secant slopes of `log f` at `x₁`:
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₁ hx₁
    have hxL : x₁ - ε / 2 ∈ openSupport f := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x₁ - ε / 2 - x₁ = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith)
    have hxR : x₁ + ε / 2 ∈ openSupport f := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x₁ + ε / 2 - x₁ = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith)
    set Lset : Set ℝ := (fun y => (Real.log (pdf1 f x₁) - Real.log (pdf1 f y)) / (x₁ - y)) ''
      (openSupport f ∩ Iio x₁)
    have hLne : Lset.Nonempty := ⟨_, ⟨x₁ - ε / 2, ⟨hxL, show x₁ - ε / 2 < x₁ by linarith⟩, rfl⟩⟩
    have hLbb : BddBelow Lset := by
      refine ⟨(Real.log (pdf1 f (x₁ + ε / 2)) - Real.log (pdf1 f x₁)) / (ε / 2), ?_⟩
      rintro _ ⟨y, ⟨hyI, hyx⟩, rfl⟩
      have h : (Real.log (pdf1 f (x₁ + ε / 2)) - Real.log (pdf1 f x₁)) / (x₁ + ε / 2 - x₁) ≤
          (Real.log (pdf1 f x₁) - Real.log (pdf1 f y)) / (x₁ - y) :=
        concave_secant_le' hlc (interior_subset hyI) (interior_subset hxR) hyx (show x₁ < x₁ + ε / 2 by linarith)
      have heq : (Real.log (pdf1 f (x₁ + ε / 2)) - Real.log (pdf1 f x₁)) / (x₁ + ε / 2 - x₁) =
          (Real.log (pdf1 f (x₁ + ε / 2)) - Real.log (pdf1 f x₁)) / (ε / 2) := by ring
      rw [heq] at h; exact h
    set m : ℝ := sInf Lset
    -- Every left secant slope `≥ m` and every right secant slope `≤ m`:
    have hm_left : ∀ y ∈ openSupport f, y < x₁ →
        m ≤ (Real.log (pdf1 f x₁) - Real.log (pdf1 f y)) / (x₁ - y) := fun y hyI hyx =>
      csInf_le hLbb ⟨y, ⟨hyI, hyx⟩, rfl⟩
    have hm_right : ∀ z ∈ openSupport f, x₁ < z →
        (Real.log (pdf1 f z) - Real.log (pdf1 f x₁)) / (z - x₁) ≤ m := fun z hzI hxz => by
      refine le_csInf hLne ?_
      rintro _ ⟨y, ⟨hyI, hyx⟩, rfl⟩
      exact concave_secant_le' hlc (interior_subset hyI) (interior_subset hzI) hyx hxz
    set c : ℝ := -m
    refine ⟨c, fun u hu => ?_⟩
    set x := quantileFunc f u
    have hx : x ∈ openSupport f := ((quantileFunc_spec hf).1 u hu).1
    have hFx₁ : cdf f x₁ = u₁ := ((quantileFunc_spec hf).1 u₁ hu₁).2
    have hFx : cdf f x = u := ((quantileFunc_spec hf).1 u hu).2
    rcases le_total x₁ x with hle | hle
    · -- `x₁ ≤ x`: show `t ↦ exp(c * t) * f(t)` is antitone on `[x₁, x]`:
      have hant : ∀ s ∈ Icc x₁ x, ∀ t ∈ Icc x₁ x, s ≤ t →
          Real.exp (c * t) * pdf1 f t ≤ Real.exp (c * s) * pdf1 f s := by
        intro s hs t ht hst
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact le_rfl
        · have hsI : s ∈ openSupport f := hf.1.interior.ordConnected.out hx₁ hx hs
          have htI : t ∈ openSupport f := hf.1.interior.ordConnected.out hx₁ hx ht
          have hslope : (Real.log (pdf1 f t) - Real.log (pdf1 f s)) / (t - s) ≤ m := by
            rcases eq_or_lt_of_le hs.1 with rfl | hlt1
            · exact hm_right t htI hlt
            · exact (concave_secant_le' hlc (interior_subset hx₁) (interior_subset htI) hlt1 hlt).trans
                (hm_right s hsI hlt1)
          have hmul := (div_le_iff₀ (by linarith : 0 < t - s)).mp hslope
          have hlog : c * t + Real.log (pdf1 f t) ≤ c * s + Real.log (pdf1 f s) := by
            dsimp only [c]; linarith
          have hs_pos : 0 < pdf1 f s := interior_subset hsI
          have ht_pos : 0 < pdf1 f t := interior_subset htI
          calc Real.exp (c * t) * pdf1 f t
              = Real.exp (c * t + Real.log (pdf1 f t)) := by
                  rw [Real.exp_add, Real.exp_log ht_pos]
            _ ≤ Real.exp (c * s + Real.log (pdf1 f s)) := Real.exp_le_exp.mpr hlog
            _ = Real.exp (c * s) * pdf1 f s := by
                  rw [Real.exp_add, Real.exp_log hs_pos]
      have hbd := exp_mul_antitone_cdf_bound hle hant
      rw [hFx, hFx₁] at hbd
      dsimp only [densityQuantile]; linarith
    · -- `x ≤ x₁`: show `t ↦ exp(c * t) * f(t)` is monotone on `[x, x₁]`:
      have hmon : ∀ s ∈ Icc x x₁, ∀ t ∈ Icc x x₁, s ≤ t →
          Real.exp (c * s) * pdf1 f s ≤ Real.exp (c * t) * pdf1 f t := by
        intro s hs t ht hst
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact le_rfl
        · have hsI : s ∈ openSupport f := hf.1.interior.ordConnected.out hx hx₁ hs
          have htI : t ∈ openSupport f := hf.1.interior.ordConnected.out hx hx₁ ht
          have hslope : m ≤ (Real.log (pdf1 f t) - Real.log (pdf1 f s)) / (t - s) := by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt1
            · exact hm_left s hsI hlt
            · exact (hm_left t htI hlt1).trans
                (concave_secant_le' hlc (interior_subset hsI) (interior_subset hx₁) hlt hlt1)
          have hmul := (le_div_iff₀ (by linarith : 0 < t - s)).mp hslope
          have hlog : c * s + Real.log (pdf1 f s) ≤ c * t + Real.log (pdf1 f t) := by
            dsimp only [c]; linarith
          have hs_pos : 0 < pdf1 f s := interior_subset hsI
          have ht_pos : 0 < pdf1 f t := interior_subset htI
          calc Real.exp (c * s) * pdf1 f s
              = Real.exp (c * s + Real.log (pdf1 f s)) := by
                  rw [Real.exp_add, Real.exp_log hs_pos]
            _ ≤ Real.exp (c * t + Real.log (pdf1 f t)) := Real.exp_le_exp.mpr hlog
            _ = Real.exp (c * t) * pdf1 f t := by
                  rw [Real.exp_add, Real.exp_log ht_pos]
      have hbd := exp_mul_monotone_cdf_bound hle hmon
      rw [hFx, hFx₁] at hbd
      dsimp only [densityQuantile]; linarith
  refine ⟨convex_Ioo 0 1, fun u₀ hu₀ u₂ hu₂ a b ha hb hab => ?_⟩
  have hu₁ : a • u₀ + b • u₂ ∈ Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hu₀ hu₂ ha hb hab
  obtain ⟨c, hc⟩ := hsupport (a • u₀ + b • u₂) hu₁
  have h0 := hc u₀ hu₀
  have h2 := hc u₂ hu₂
  simp only [smul_eq_mul] at h0 h2 ⊢
  have hsum_eq : a * (u₀ - (a * u₀ + b * u₂)) + b * (u₂ - (a * u₀ + b * u₂)) = 0 := by
    linear_combination -(a * u₀ + b * u₂) * (hab - 1)
  have hcomb_p : a * densityQuantile f u₀ + b * densityQuantile f u₂ ≤
      a * (densityQuantile f (a * u₀ + b * u₂) - c * (u₀ - (a * u₀ + b * u₂))) +
      b * (densityQuantile f (a * u₀ + b * u₂) - c * (u₂ - (a * u₀ + b * u₂))) :=
    add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (densityQuantile f (a * u₀ + b * u₂) - c * (u₀ - (a * u₀ + b * u₂))) +
      b * (densityQuantile f (a * u₀ + b * u₂) - c * (u₂ - (a * u₀ + b * u₂))) =
      densityQuantile f (a * u₀ + b * u₂) := by
    linear_combination densityQuantile f (a * u₀ + b * u₂) * (hab - 1) - c * hsum_eq
  linarith

/-! ### Section 3: Change-of-Variables Formula and Quantile Integral Identities (Lemma 1(iii)) -/

/-- Interval change-of-variables for a continuous function `H` on `(0, 1)`:
for `0 < a ≤ b < 1`, `∫ u in Ioc a b, H u = ∫ x in Ioc (Q a) (Q b), H (F x) * f x`. -/
lemma integral_Ioc_quantile_eq {f : Density 1} (hf : LogConcaveLineDensity f)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ioo 0 1)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ u in Ioc a b, H u = ∫ x in Ioc (quantileFunc f a) (quantileFunc f b), H (cdf f x) * pdf1 f x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hspec := quantileFunc_spec hf
    have hIcc : Icc a b ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
    have hQ_cont : ContinuousOn (quantileFunc f) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hlt.le]; exact hspec.2.2.2.1.mono hIcc
    have hQ_deriv : ∀ u ∈ Ioo (min a b) (max a b),
        HasDerivWithinAt (quantileFunc f) (1 / densityQuantile f u) (Ioi u) u := fun u hu => by
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
      exact (hspec.2.2.2.2 u ⟨lt_trans ha hu.1, lt_trans hu.2 hb⟩).hasDerivWithinAt
    set g : ℝ → ℝ := fun x => H (cdf f x) * pdf1 f x
    have hQ_img_sub : quantileFunc f '' Icc a b ⊆ openSupport f := by
      rintro _ ⟨u, hu, rfl⟩; exact (hspec.1 u (hIcc hu)).1
    have hcdf_maps : MapsTo (cdf f) (openSupport f) (Ioo 0 1) := fun x hx => by
      have hzero : ∀ᵐ t : ℝ, t ∉ openSupport f → pdf1 f t = 0 := by
        filter_upwards [convex_diff_interior_measure_zero hf.1] with t ht hnot
        exact le_antisymm (not_lt.mp (ht hnot)) (pdf1_nonneg f t)
      have himg := (normCdf_strictMonoOn_and_image isOpen_interior hf.1.interior
        (logConcave_support_interior_nonempty hf) (pdf1_integrable f) (pdf1_nonneg f)
        (logConcave_continuousOn_interior hf) (fun t ht => interior_subset ht) hzero
        (pdf1_integral_one f) one_pos).2
      rw [normCdf_one_eq_cdf] at himg
      exact himg ▸ mem_image_of_mem _ hx
    have hg_cont : ContinuousOn g (openSupport f) :=
      (hH.comp (normCdf_one_eq_cdf f ▸ normCdf_continuous (A := 1) (pdf1_integrable f)).continuousOn hcdf_maps).mul
        (logConcave_continuousOn_interior hf)
    have hQa_Qb : quantileFunc f a ≤ quantileFunc f b :=
      (hspec.2.2.1 ⟨ha, lt_trans hlt hb⟩ ⟨lt_trans ha hlt, hb⟩ hlt).le
    have himg_Icc : quantileFunc f '' Set.uIcc a b ⊆ Icc (quantileFunc f a) (quantileFunc f b) := by
      rw [Set.uIcc_of_le hlt.le]
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(hspec.2.2.1.monotoneOn) ⟨ha, lt_trans hlt hb⟩ (hIcc hu) hu.1,
        (hspec.2.2.1.monotoneOn) (hIcc hu) ⟨lt_trans ha hlt, hb⟩ hu.2⟩
    have hIcc_Q_sub : Icc (quantileFunc f a) (quantileFunc f b) ⊆ openSupport f :=
      hf.1.interior.ordConnected.out (hspec.1 a ⟨ha, lt_trans hlt hb⟩).1 (hspec.1 b ⟨lt_trans ha hlt, hb⟩).1
    have hg1 : IntegrableOn g (quantileFunc f '' Set.uIcc a b) :=
      ((hg_cont.mono hIcc_Q_sub).integrableOn_Icc).mono_set himg_Icc
    have hcomp_eq : ∀ u ∈ Icc a b, (g ∘ quantileFunc f) u * (1 / densityQuantile f u) = H u := fun u hu => by
      have hu01 := hIcc hu
      have hpos : 0 < densityQuantile f u := densityQuantile_pos hf hu01
      dsimp only [g, Function.comp_apply]
      rw [(hspec.1 u hu01).2]
      change H u * densityQuantile f u * (1 / densityQuantile f u) = H u
      field_simp [hpos.ne']
    have hg2 : IntegrableOn (fun u => (g ∘ quantileFunc f) u * (1 / densityQuantile f u)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hlt.le]
      exact ((hH.mono hIcc).integrableOn_Icc).congr_fun (fun u hu => (hcomp_eq u hu).symm) measurableSet_Icc
    have hcov := intervalIntegral.integral_comp_mul_deriv''' hQ_cont hQ_deriv
      (hg_cont.mono (by
        rintro _ ⟨u, hu, rfl⟩
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
        exact (hspec.1 u ⟨lt_trans ha hu.1, lt_trans hu.2 hb⟩).1))
      hg1 hg2
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hQa_Qb] at hcov
    have hlhs : ∫ u in Ioc a b, (g ∘ quantileFunc f) u * (1 / densityQuantile f u) = ∫ u in Ioc a b, H u :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu => hcomp_eq u ⟨hu.1.le, hu.2⟩
    rw [← hlhs, hcov]

/-- Full `(0, 1)` change-of-variables: if `H` is continuous on `(0, 1)` and
`x ↦ H (cdf f x) * pdf1 f x` is integrable on `openSupport f`, then `H` is integrable on `(0, 1)`
and `∫ u in Ioo 0 1, H u = ∫ x in openSupport f, H (cdf f x) * pdf1 f x`. -/
theorem integral_quantile_eq {f : Density 1} (hf : LogConcaveLineDensity f)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ioo 0 1))
    (hint : IntegrableOn (fun x => H (cdf f x) * pdf1 f x) (openSupport f) volume) :
    IntegrableOn H (Ioo 0 1) volume ∧
    ∫ u in Ioo 0 1, H u = ∫ x in openSupport f, H (cdf f x) * pdf1 f x := by
  have hspec := quantileFunc_spec hf
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  set b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 3)
  have ha_pos : ∀ n, 0 < a n := fun n => by dsimp only [a]; positivity
  have hab_lt : ∀ n, a n < b n := fun n => by
    dsimp only [a, b]
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have hb_lt : ∀ n, b n < 1 := fun n => by dsimp only [b]; linarith [ha_pos n]
  -- Step 1: `IntegrableOn H (Ioo 0 1)` via uniform bound on `∫_{Ioc (a n) (b n)} |H|`:
  have hH_int : IntegrableOn H (Ioo 0 1) volume := by
    have hmeas : AEStronglyMeasurable H (volume.restrict (Ioo 0 1)) :=
      hH.aestronglyMeasurable measurableSet_Ioo
    refine ⟨hmeas, ?_⟩
    -- Use `HasFiniteIntegral`: `∫⁻ u in Ioo 0 1, ‖H u‖ₑ = ⨆ n, ∫⁻ u in Ioc (a n) (b n), ‖H u‖ₑ < ⊤`.
    have hmono_seq : Monotone (fun n => Ioc (a n) (b n)) := by
      intro m n hmn
      have hle : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hmn 3
      have hdiv : 1 / ((n : ℝ) + 3) ≤ 1 / ((m : ℝ) + 3) := one_div_le_one_div_of_le (by positivity) hle
      exact Ioc_subset_Ioc hdiv (by dsimp only [b]; linarith)
    have hunion : (⋃ n : ℕ, Ioc (a n) (b n)) = Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (ha_pos n) h1, lt_of_le_of_lt h2 (hb_lt n)⟩
      · rintro ⟨hu0, hu1⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / u) (1 / (1 - u)))
        refine ⟨n, ?_, ?_⟩
        · dsimp only [a]
          have h1 : 1 / u < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hn (by linarith))
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
          have := (div_lt_iff₀ hu0).mp h1; linarith
        · dsimp only [b]
          have h2 : 1 / (1 - u) < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hn (by linarith))
          have h3 : 1 / ((n : ℝ) + 3) < 1 - u := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
            have := (div_lt_iff₀ (by linarith : 0 < 1 - u)).mp h2; linarith
          linarith
    have hbound : ∀ n : ℕ, ∫⁻ u in Ioc (a n) (b n), ‖H u‖ₑ ≤
        ENNReal.ofReal (∫ x in openSupport f, |H (cdf f x) * pdf1 f x|) := fun n => by
      have habs_eq := integral_Ioc_quantile_eq hf (continuous_abs.comp_continuousOn hH)
        (ha_pos n) (hab_lt n).le (hb_lt n)
      have hIoc_int : IntegrableOn (fun u => |H u|) (Ioc (a n) (b n)) volume :=
        ((continuous_abs.comp_continuousOn hH).mono (fun u (hu : u ∈ Icc (a n) (b n)) =>
          ⟨lt_of_lt_of_le (ha_pos n) hu.1, lt_of_le_of_lt hu.2 (hb_lt n)⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnorm_eq : (∫⁻ u in Ioc (a n) (b n), ‖H u‖ₑ) =
          ∫⁻ u in Ioc (a n) (b n), ENNReal.ofReal |H u| := by
        congr 1; funext u; rw [Real.enorm_eq_ofReal_abs]
      rw [hnorm_eq, ← ofReal_integral_eq_lintegral_ofReal hIoc_int (Eventually.of_forall fun _ => abs_nonneg _)]
      have hle_int : ∫ u in Ioc (a n) (b n), |H u| ≤ ∫ x in openSupport f, |H (cdf f x) * pdf1 f x| := by
        have habs_eq' : ∫ u in Ioc (a n) (b n), |H u| =
            ∫ x in Ioc (quantileFunc f (a n)) (quantileFunc f (b n)), |H (cdf f x)| * pdf1 f x := habs_eq
        rw [habs_eq']
        have hsub_open : Ioc (quantileFunc f (a n)) (quantileFunc f (b n)) ⊆ openSupport f :=
          Ioc_subset_Icc_self.trans (hf.1.interior.ordConnected.out
            (hspec.1 (a n) ⟨ha_pos n, lt_trans (hab_lt n) (hb_lt n)⟩).1
            (hspec.1 (b n) ⟨lt_trans (ha_pos n) (hab_lt n), hb_lt n⟩).1)
        have heq_abs : ∀ x, |H (cdf f x)| * pdf1 f x = |H (cdf f x) * pdf1 f x| := fun x => by
          rw [abs_mul, abs_of_nonneg (pdf1_nonneg f x)]
        simp_rw [heq_abs]
        exact setIntegral_mono_set hint.abs (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall hsub_open)
      exact ENNReal.ofReal_le_ofReal hle_int
    have hlint_eq : ∫⁻ u in Ioo 0 1, ‖H u‖ₑ = ⨆ n : ℕ, ∫⁻ u in Ioc (a n) (b n), ‖H u‖ₑ := by
      have h1 : ∀ n, ∫⁻ u in Ioc (a n) (b n), ‖H u‖ₑ =
          ∫⁻ u, (Ioc (a n) (b n)).indicator (fun u => ‖H u‖ₑ) u := fun n =>
        (lintegral_indicator measurableSet_Ioc _).symm
      simp_rw [h1]
      rw [← lintegral_indicator measurableSet_Ioo]
      have hsup_pt : (Ioo (0 : ℝ) 1).indicator (fun u => ‖H u‖ₑ) =
          fun u => ⨆ n : ℕ, (Ioc (a n) (b n)).indicator (fun u => ‖H u‖ₑ) u := by
        funext u
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu]
          have hmem : ∃ n : ℕ, u ∈ Ioc (a n) (b n) := by
            have : u ∈ ⋃ n : ℕ, Ioc (a n) (b n) := hunion.symm ▸ hu
            exact mem_iUnion.mp this
          obtain ⟨N, hN⟩ := hmem
          refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ u)
          exact le_iSup_of_le N (by rw [Set.indicator_of_mem hN])
        · rw [Set.indicator_of_notMem hu]
          symm
          refine le_antisymm (iSup_le fun n => ?_) bot_le
          have hnot : u ∉ Ioc (a n) (b n) := fun hm => hu (hunion ▸ mem_iUnion.mpr ⟨n, hm⟩)
          rw [Set.indicator_of_notMem hnot]
      rw [hsup_pt]
      exact lintegral_iSup'
        (fun n => by
          have hsub_n : Icc (a n) (b n) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
            ⟨lt_of_lt_of_le (ha_pos n) hu.1, lt_of_le_of_lt hu.2 (hb_lt n)⟩
          have hmeas_n : AEStronglyMeasurable ((Ioc (a n) (b n)).indicator H) volume :=
            (((hH.mono hsub_n).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc).aestronglyMeasurable
          refine hmeas_n.enorm.congr (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Ioc (a n) (b n)
          · simp [Set.indicator_of_mem hu]
          · simp [Set.indicator_of_notMem hu])
        (Eventually.of_forall fun u m n hmn => by
          change (Ioc (a m) (b m)).indicator (fun u => ‖H u‖ₑ) u ≤
            (Ioc (a n) (b n)).indicator (fun u => ‖H u‖ₑ) u
          by_cases hm : u ∈ Ioc (a m) (b m)
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmono_seq hmn hm)]
          · rw [Set.indicator_of_notMem hm]; exact bot_le)
    show ∫⁻ u in Ioo 0 1, ‖H u‖ₑ < ⊤
    rw [hlint_eq]
    exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
  refine ⟨hH_int, ?_⟩
  -- Step 2: Pass to the limit `n → ∞` on both sides via dominated convergence.
  have hlhs_lim : Tendsto (fun n => ∫ u in Ioc (a n) (b n), H u) atTop (𝓝 (∫ u in Ioo 0 1, H u)) := by
    have h1 : Tendsto (fun n => ∫ u, (Ioc (a n) (b n)).indicator H u) atTop
        (𝓝 (∫ u, (Ioo 0 1).indicator H u)) :=
      tendsto_integral_of_dominated_convergence (fun u => ‖(Ioo 0 1).indicator H u‖)
        (fun n => (hH_int.mono_set (fun u (hu : u ∈ Ioc (a n) (b n)) =>
          ⟨lt_trans (ha_pos n) hu.1, lt_of_le_of_lt hu.2 (hb_lt n)⟩)).integrable_indicator measurableSet_Ioc |>.aestronglyMeasurable)
        (hH_int.integrable_indicator measurableSet_Ioo).norm
        (fun n => Eventually.of_forall fun u => by
          by_cases hu : u ∈ Ioc (a n) (b n)
          · have hu' : u ∈ Ioo 0 1 := ⟨lt_trans (ha_pos n) hu.1, lt_of_le_of_lt hu.2 (hb_lt n)⟩
            simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
          · simp [Set.indicator_of_notMem hu])
        (Eventually.of_forall fun u => by
          by_cases hu : u ∈ Ioo (0 : ℝ) 1
          · obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / u) (1 / (1 - u)))
            refine tendsto_const_nhds.congr' (by
              filter_upwards [eventually_ge_atTop N] with n hn
              have hmem : u ∈ Ioc (a n) (b n) := by
                have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
                constructor
                · dsimp only [a]
                  have h1 : 1 / u < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by linarith))
                  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
                  have := (div_lt_iff₀ hu.1).mp h1; linarith
                · dsimp only [b]
                  have h2 : 1 / (1 - u) < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by linarith))
                  have h3 : 1 / ((n : ℝ) + 3) < 1 - u := by
                    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
                    have := (div_lt_iff₀ (by linarith [hu.2] : 0 < 1 - u)).mp h2; linarith
                  linarith
              simp [Set.indicator_of_mem hu, Set.indicator_of_mem hmem])
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            have hnot : u ∉ Ioc (a n) (b n) := fun hmem =>
              hu ⟨lt_trans (ha_pos n) hmem.1, lt_of_le_of_lt hmem.2 (hb_lt n)⟩
            simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot])
    simpa only [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo] using h1
  have hrhs_lim : Tendsto (fun n => ∫ x in Ioc (quantileFunc f (a n)) (quantileFunc f (b n)), H (cdf f x) * pdf1 f x)
      atTop (𝓝 (∫ x in openSupport f, H (cdf f x) * pdf1 f x)) := by
    have hsub_open : ∀ n, Ioc (quantileFunc f (a n)) (quantileFunc f (b n)) ⊆ openSupport f := fun n =>
      Ioc_subset_Icc_self.trans (hf.1.interior.ordConnected.out
        (hspec.1 (a n) ⟨ha_pos n, lt_trans (hab_lt n) (hb_lt n)⟩).1
        (hspec.1 (b n) ⟨lt_trans (ha_pos n) (hab_lt n), hb_lt n⟩).1)
    have h1 : Tendsto (fun n => ∫ x, (Ioc (quantileFunc f (a n)) (quantileFunc f (b n))).indicator
          (fun x => H (cdf f x) * pdf1 f x) x) atTop
        (𝓝 (∫ x, (openSupport f).indicator (fun x => H (cdf f x) * pdf1 f x) x)) :=
      tendsto_integral_of_dominated_convergence
        (fun x => ‖(openSupport f).indicator (fun x => H (cdf f x) * pdf1 f x) x‖)
        (fun n => ((hint.mono_set (hsub_open n)).integrable_indicator measurableSet_Ioc).aestronglyMeasurable)
        (hint.integrable_indicator isOpen_interior.measurableSet).norm
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ioc (quantileFunc f (a n)) (quantileFunc f (b n))
          · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub_open n hx)]
          · simp [Set.indicator_of_notMem hx])
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ openSupport f
          · have hu : cdf f x ∈ Ioo (0 : ℝ) 1 := by
              have hzero : ∀ᵐ t : ℝ, t ∉ openSupport f → pdf1 f t = 0 := by
                filter_upwards [convex_diff_interior_measure_zero hf.1] with t ht hnot
                exact le_antisymm (not_lt.mp (ht hnot)) (pdf1_nonneg f t)
              have himg := (normCdf_strictMonoOn_and_image isOpen_interior hf.1.interior
                (logConcave_support_interior_nonempty hf) (pdf1_integrable f) (pdf1_nonneg f)
                (logConcave_continuousOn_interior hf) (fun t ht => interior_subset ht) hzero
                (pdf1_integral_one f) one_pos).2
              rw [normCdf_one_eq_cdf] at himg
              exact himg ▸ mem_image_of_mem _ hx
            obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / cdf f x) (1 / (1 - cdf f x)))
            refine tendsto_const_nhds.congr' (by
              filter_upwards [eventually_ge_atTop N] with n hn
              have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              have ha_lt : a n < cdf f x := by
                dsimp only [a]
                have h1 : 1 / cdf f x < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by linarith))
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
                have := (div_lt_iff₀ hu.1).mp h1; linarith
              have hb_gt : cdf f x < b n := by
                dsimp only [b]
                have h2 : 1 / (1 - cdf f x) < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by linarith))
                have h3 : 1 / ((n : ℝ) + 3) < 1 - cdf f x := by
                  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
                  have := (div_lt_iff₀ (by linarith [hu.2] : 0 < 1 - cdf f x)).mp h2; linarith
                linarith
              have hmem : x ∈ Ioc (quantileFunc f (a n)) (quantileFunc f (b n)) := by
                rw [← hspec.2.1 x hx]
                exact ⟨hspec.2.2.1 ⟨ha_pos n, lt_trans (hab_lt n) (hb_lt n)⟩ hu ha_lt,
                  (hspec.2.2.1 hu ⟨lt_trans (ha_pos n) (hab_lt n), hb_lt n⟩ hb_gt).le⟩
              simp [Set.indicator_of_mem hx, Set.indicator_of_mem hmem])
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            have hnot : x ∉ Ioc (quantileFunc f (a n)) (quantileFunc f (b n)) := fun hmem =>
              hx (hsub_open n hmem)
            simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot])
    have hmeas_open : MeasurableSet (openSupport f) := isOpen_interior.measurableSet
    simpa only [integral_indicator measurableSet_Ioc, integral_indicator hmeas_open] using h1
  have heq_n : (fun n => ∫ u in Ioc (a n) (b n), H u) =
      (fun n => ∫ x in Ioc (quantileFunc f (a n)) (quantileFunc f (b n)), H (cdf f x) * pdf1 f x) :=
    funext fun n => integral_Ioc_quantile_eq hf hH (ha_pos n) (hab_lt n).le (hb_lt n)
  rw [heq_n] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- **Lemma 1(iii) — Differential entropy quantile formula:**
`h(Z) = -∫_0^1 log p(u) du` (and `log p` is integrable on `(0, 1)`). -/
theorem diffEntropy_eq_quantile {f : Density 1} (hf : LogConcaveLineDensity f) :
    IntegrableOn (fun u => Real.log (densityQuantile f u)) (Ioo 0 1) volume ∧
    diffEntropy f = - ∫ u in Ioo 0 1, Real.log (densityQuantile f u) := by
  have hspec := quantileFunc_spec hf
  have hbasic := logConcave_basic_integrability hf
  have hH_cont : ContinuousOn (fun u => -Real.log (densityQuantile f u)) (Ioo 0 1) :=
    (Real.continuousOn_log.comp (densityQuantile_continuousOn hf)
      fun u hu => (densityQuantile_pos hf hu).ne').neg
  -- On `openSupport f`, `(-log (p (F x))) * f x = -f x * log (f x)`:
  have hcongr : ∀ x ∈ openSupport f, (-Real.log (densityQuantile f (cdf f x))) * pdf1 f x =
      if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x) := fun x hx => by
    have hpos : 0 < pdf1 f x := interior_subset hx
    dsimp only [densityQuantile]
    rw [hspec.2.1 x hx, ite_eq_right (not_le.mpr hpos)]
    ring
  have hent_int : Integrable (fun x : ℝ => if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)) volume := by
    have h := hbasic.2.2.2.2
    unfold HasFiniteDiffEntropy at h
    have heq : (fun x : Fin 1 → ℝ => if f.pdf x ≤ 0 then 0 else -f.pdf x * Real.log (f.pdf x)) =
        (fun x : Fin 1 → ℝ => if pdf1 f (x 0) ≤ 0 then 0 else -pdf1 f (x 0) * Real.log (pdf1 f (x 0))) := by
      funext x
      have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.eq_zero i).symm
      simp only [pdf1, hx]
    rw [heq] at h
    exact (Bridge.integrable_fin1_iff _).mp h
  have hint_open : IntegrableOn (fun x => (-Real.log (densityQuantile f (cdf f x))) * pdf1 f x)
      (openSupport f) volume :=
    hent_int.integrableOn.congr_fun (fun x hx => (hcongr x hx).symm) isOpen_interior.measurableSet
  obtain ⟨hneg_int, hq_eq⟩ := integral_quantile_eq hf hH_cont hint_open
  refine ⟨by simpa using hneg_int.neg, ?_⟩
  rw [diffEntropy_eq_integral_pdf1]
  have hzero_compl : ∀ᵐ x : ℝ, x ∈ (openSupport f)ᶜ →
      (if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)) = 0 := by
    filter_upwards [convex_diff_interior_measure_zero hf.1] with x hx hnot
    have hle : pdf1 f x ≤ 0 := not_lt.mp (hx hnot)
    simp [hle]
  have hsplit := integral_add_compl (s := openSupport f) isOpen_interior.measurableSet hent_int
  rw [setIntegral_eq_zero_of_ae_eq_zero hzero_compl, add_zero] at hsplit
  have hmeas_open : MeasurableSet (openSupport f) := isOpen_interior.measurableSet
  rw [← hsplit, ← setIntegral_congr_fun hmeas_open hcongr, ← hq_eq, integral_neg]

/-- **Lemma 1(iii) — Collision functional quantile formula:**
`T_Z = 2 ∫_0^1 p(u) du` (and `p` is integrable on `(0, 1)`). -/
theorem collisionFunc_eq_quantile {f : Density 1} (hf : LogConcaveLineDensity f) :
    IntegrableOn (densityQuantile f) (Ioo 0 1) volume ∧
    collisionFunc f = 2 * ∫ u in Ioo 0 1, densityQuantile f u := by
  have hspec := quantileFunc_spec hf
  have hsq := (logConcave_basic_integrability hf).2.2.1
  have hcongr : ∀ x ∈ openSupport f, densityQuantile f (cdf f x) * pdf1 f x = (pdf1 f x) ^ 2 := fun x hx => by
    dsimp only [densityQuantile]; rw [hspec.2.1 x hx, sq]
  have hint_open : IntegrableOn (fun x => densityQuantile f (cdf f x) * pdf1 f x) (openSupport f) volume :=
    hsq.integrableOn.congr_fun (fun x hx => (hcongr x hx).symm) isOpen_interior.measurableSet
  obtain ⟨hp_int, hq_eq⟩ := integral_quantile_eq hf (densityQuantile_continuousOn hf) hint_open
  refine ⟨hp_int, ?_⟩
  unfold collisionFunc
  congr 1
  have hzero_compl : ∀ᵐ x : ℝ, x ∈ (openSupport f)ᶜ → (pdf1 f x) ^ 2 = 0 := by
    filter_upwards [convex_diff_interior_measure_zero hf.1] with x hx hnot
    have h0 : pdf1 f x = 0 := le_antisymm (not_lt.mp (hx hnot)) (pdf1_nonneg f x)
    simp [h0]
  have hsplit := integral_add_compl (s := openSupport f) isOpen_interior.measurableSet hsq
  rw [setIntegral_eq_zero_of_ae_eq_zero hzero_compl, add_zero] at hsplit
  have hmeas_open : MeasurableSet (openSupport f) := isOpen_interior.measurableSet
  rw [← hsplit, ← setIntegral_congr_fun hmeas_open hcongr, ← hq_eq]

/-- **Gini mean difference CDF identity:** `G_Z = 2 ∫_ℝ F(t) (1 - F(t)) dt` (and `F(1-F)` is integrable). -/
theorem giniMean_eq_cdf_integral {f : Density 1} (hf : LogConcaveLineDensity f) :
    Integrable (fun t : ℝ => cdf f t * (1 - cdf f t)) volume ∧
    giniMean f = 2 * ∫ t : ℝ, cdf f t * (1 - cdf f t) := by
  -- Use Fubini–Tonelli on `(x, y, t)` with `x ≤ t ≤ y`:
  -- `∫_ℝ F(t)(1 - F(t)) dt = ∫∫_{x ≤ y} (y - x) f(x) f(y) dx dy = (1/2) G_Z`.
  have hmom1 := (logConcave_basic_integrability hf).2.2.2.1
  have hprod_int : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| * (pdf1 f p.1 * pdf1 f p.2))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => |p.1| * pdf1 f p.1 * pdf1 f p.2) (volume.prod volume) :=
      hmom1.mul_prod (pdf1_integrable f)
    have h2 : Integrable (fun p : ℝ × ℝ => pdf1 f p.1 * (|p.2| * pdf1 f p.2)) (volume.prod volume) :=
      (pdf1_integrable f).mul_prod hmom1
    refine (h1.add h2).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
        ((pdf1_ae_meas f).comp_fst.mul (pdf1_ae_meas f).comp_snd)
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
      have htri : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub p.1 p.2
      have hmul := mul_le_mul_of_nonneg_right htri (mul_nonneg (pdf1_nonneg f p.1) (pdf1_nonneg f p.2))
      change |p.1 - p.2| * (pdf1 f p.1 * pdf1 f p.2) ≤
        |p.1| * pdf1 f p.1 * pdf1 f p.2 + pdf1 f p.1 * (|p.2| * pdf1 f p.2)
      linarith
  -- Compute the nonnegative Tonelli integral `∫⁻ t, ENNReal.ofReal (F t * (1 - F t))`:
  have hF_le1 : ∀ t : ℝ, cdf f t ≤ 1 := fun t => by
    unfold cdf
    calc ∫ x in Iic t, pdf1 f x ≤ ∫ x : ℝ, pdf1 f x :=
          setIntegral_le_integral (pdf1_integrable f) (Eventually.of_forall (pdf1_nonneg f))
      _ = 1 := pdf1_integral_one f
  have hF_nn : ∀ t : ℝ, 0 ≤ cdf f t := fun t =>
    setIntegral_nonneg measurableSet_Iic fun _ _ => pdf1_nonneg f _
  have h1mF_eq : ∀ t : ℝ, 1 - cdf f t = tailFunc f t := fun t => by
    unfold cdf tailFunc
    have hsplit := integral_add_compl (s := Iic t) measurableSet_Iic (pdf1_integrable f)
    rw [pdf1_integral_one f, compl_Iic] at hsplit
    linarith
  -- Show `∫⁻ t, ENNReal.ofReal (cdf f t * (1 - cdf f t)) = ENNReal.ofReal (giniMean f / 2)`:
  have htonelli : ∫⁻ t : ℝ, ENNReal.ofReal (cdf f t * (1 - cdf f t)) =
      ENNReal.ofReal (giniMean f / 2) := by
    have hlhs : ∀ t : ℝ, ENNReal.ofReal (cdf f t * (1 - cdf f t)) =
        ∫⁻ p : ℝ × ℝ, (if p.1 ≤ t ∧ t < p.2 then ENNReal.ofReal (pdf1 f p.1 * pdf1 f p.2) else 0) := fun t => by
      rw [h1mF_eq t, ENNReal.ofReal_mul (hF_nn t)]
      have h1 : ENNReal.ofReal (cdf f t) = ∫⁻ x : ℝ, (Iic t).indicator (fun x => ENNReal.ofReal (pdf1 f x)) x := by
        unfold cdf
        rw [← integral_indicator measurableSet_Iic,
          ofReal_integral_eq_lintegral_ofReal ((pdf1_integrable f).indicator measurableSet_Iic)
            (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => pdf1_nonneg f _) _)]
        congr 1; funext x; by_cases hx : x ∈ Iic t <;> simp [hx]
      have h2 : ENNReal.ofReal (tailFunc f t) = ∫⁻ y : ℝ, (Ioi t).indicator (fun y => ENNReal.ofReal (pdf1 f y)) y := by
        unfold tailFunc
        rw [← integral_indicator measurableSet_Ioi,
          ofReal_integral_eq_lintegral_ofReal ((pdf1_integrable f).indicator measurableSet_Ioi)
            (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => pdf1_nonneg f _) _)]
        congr 1; funext y; by_cases hy : y ∈ Ioi t <;> simp [hy]
      rw [h1, h2]
      have hprod_mul := MeasureTheory.lintegral_prod_mul
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := (Iic t).indicator (fun x => ENNReal.ofReal (pdf1 f x)))
        (g := (Ioi t).indicator (fun y => ENNReal.ofReal (pdf1 f y)))
        ((ENNReal.measurable_ofReal.comp_aemeasurable (pdf1_ae_meas f).aemeasurable).indicator measurableSet_Iic)
        ((ENNReal.measurable_ofReal.comp_aemeasurable (pdf1_ae_meas f).aemeasurable).indicator measurableSet_Ioi)
      rw [← hprod_mul]
      congr 1; funext p
      by_cases hp : p.1 ≤ t ∧ t < p.2
      · simp [Set.indicator_of_mem (show p.1 ∈ Iic t from hp.1),
          Set.indicator_of_mem (show p.2 ∈ Ioi t from hp.2), hp,
          ENNReal.ofReal_mul (pdf1_nonneg f p.1)]
      · rw [ite_eq_right hp]
        rcases not_and_or.mp hp with h1' | h2'
        · simp [Set.indicator_of_notMem (show p.1 ∉ Iic t from h1')]
        · simp [Set.indicator_of_notMem (show p.2 ∉ Ioi t from h2')]
    simp_rw [hlhs]
    -- Swap `t` and `p` via Tonelli:
    have hmeas_tp : AEMeasurable (fun q : ℝ × (ℝ × ℝ) =>
        if q.2.1 ≤ q.1 ∧ q.1 < q.2.2 then ENNReal.ofReal (pdf1 f q.2.1 * pdf1 f q.2.2) else 0)
        (volume.prod (volume.prod volume)) := by
      have hm1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ≤ q.1} :=
        measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
      have hm2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 < q.2.2} :=
        measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)
      have hpdf1 : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => pdf1 f q.2.1) (volume.prod (volume.prod volume)) :=
        ((pdf1_ae_meas f).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hpdf2 : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => pdf1 f q.2.2) (volume.prod (volume.prod volume)) :=
        ((pdf1_ae_meas f).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hprod_ae : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (pdf1 f q.2.1 * pdf1 f q.2.2))
          (volume.prod (volume.prod volume)) :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hpdf1.mul hpdf2)
      have hind := hprod_ae.indicator (hm1.inter hm2)
      refine hind.congr (Eventually.of_forall fun q => ?_)
      by_cases hq : q.2.1 ≤ q.1 ∧ q.1 < q.2.2 <;> simp [hq]
    rw [MeasureTheory.lintegral_lintegral_swap hmeas_tp]
    have hinner : ∀ p : ℝ × ℝ,
        (∫⁻ t : ℝ, if p.1 ≤ t ∧ t < p.2 then ENNReal.ofReal (pdf1 f p.1 * pdf1 f p.2) else 0) =
        ENNReal.ofReal (max (p.2 - p.1) 0 * (pdf1 f p.1 * pdf1 f p.2)) := fun p => by
      have hset : (fun t : ℝ => if p.1 ≤ t ∧ t < p.2 then ENNReal.ofReal (pdf1 f p.1 * pdf1 f p.2) else 0) =
          (Ico p.1 p.2).indicator (fun _ => ENNReal.ofReal (pdf1 f p.1 * pdf1 f p.2)) := by
        funext t; by_cases ht : p.1 ≤ t ∧ t < p.2 <;> simp [mem_Ico, ht]
      rw [hset, lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, mul_comm]
      rcases le_total p.1 p.2 with hle | hle
      · rw [max_eq_left (sub_nonneg.mpr hle), ENNReal.ofReal_mul (sub_nonneg.mpr hle)]
      · rw [max_eq_right (sub_nonpos.mpr hle), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), zero_mul, zero_mul, ENNReal.ofReal_zero]
    simp_rw [hinner]
    -- Show `∫⁻ p, ENNReal.ofReal (max (p.2 - p.1) 0 * f(p.1) f(p.2)) = ENNReal.ofReal (giniMean f / 2)`:
    have hpos_int : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 * (pdf1 f p.1 * pdf1 f p.2)) (volume.prod volume) := by
      refine hprod_int.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((continuous_snd.sub continuous_fst).max continuous_const).aestronglyMeasurable).mul
          ((pdf1_ae_meas f).comp_fst.mul (pdf1_ae_meas f).comp_snd)
      · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _))
        exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
    have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    rw [hvol_prod, ← ofReal_integral_eq_lintegral_ofReal hpos_int
      (Eventually.of_forall fun p => mul_nonneg (le_max_right _ _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
    congr 1
    -- Symmetry: `∫ max (p.2 - p.1) 0 * f(p.1) f(p.2) = ∫ max (p.1 - p.2) 0 * f(p.1) f(p.2)`, and their sum is `giniMean f`!
    have hswap : ∫ p : ℝ × ℝ, max (p.1 - p.2) 0 * (pdf1 f p.1 * pdf1 f p.2) ∂(volume.prod volume) =
        ∫ p : ℝ × ℝ, max (p.2 - p.1) 0 * (pdf1 f p.1 * pdf1 f p.2) ∂(volume.prod volume) := by
      have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integral_comp
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
        (fun p : ℝ × ℝ => max (p.2 - p.1) 0 * (pdf1 f p.1 * pdf1 f p.2))
      rw [← h]
      congr 1; funext p
      change max (p.1 - p.2) 0 * (pdf1 f p.1 * pdf1 f p.2) = max (p.1 - p.2) 0 * (pdf1 f p.2 * pdf1 f p.1)
      ring
    have hgini_prod : giniMean f = ∫ p : ℝ × ℝ, |p.1 - p.2| * (pdf1 f p.1 * pdf1 f p.2) ∂(volume.prod volume) := by
      rw [MeasureTheory.integral_prod _ hprod_int]
      unfold giniMean
      congr 1; funext x; congr 1; funext y; ring
    have hsum : (∫ p : ℝ × ℝ, max (p.2 - p.1) 0 * (pdf1 f p.1 * pdf1 f p.2) ∂(volume.prod volume)) +
        (∫ p : ℝ × ℝ, max (p.1 - p.2) 0 * (pdf1 f p.1 * pdf1 f p.2) ∂(volume.prod volume)) = giniMean f := by
      have hpos_int2 : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 * (pdf1 f p.1 * pdf1 f p.2)) (volume.prod volume) := by
        refine hprod_int.mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (((continuous_fst.sub continuous_snd).max continuous_const).aestronglyMeasurable).mul
            ((pdf1_ae_meas f).comp_fst.mul (pdf1_ae_meas f).comp_snd)
        · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _)))]
          exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
            (mul_nonneg (pdf1_nonneg f _) (pdf1_nonneg f _))
      rw [← integral_add hpos_int hpos_int2, hgini_prod]
      congr 1; funext p
      have habs : max (p.2 - p.1) 0 + max (p.1 - p.2) 0 = |p.1 - p.2| := by
        rcases le_total p.1 p.2 with hle | hle
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), add_zero,
            abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle), zero_add,
            abs_of_nonneg (sub_nonneg.mpr hle)]
      have hlin : (max (p.2 - p.1) 0 + max (p.1 - p.2) 0) * (pdf1 f p.1 * pdf1 f p.2) =
          |p.1 - p.2| * (pdf1 f p.1 * pdf1 f p.2) := by rw [habs]
      change max (p.2 - p.1) 0 * (pdf1 f p.1 * pdf1 f p.2) +
          max (p.1 - p.2) 0 * (pdf1 f p.1 * pdf1 f p.2) =
          |p.1 - p.2| * (pdf1 f p.1 * pdf1 f p.2)
      linarith
    linarith
  have hcdf_cont1 : Continuous (cdf f) := by
    rw [← normCdf_one_eq_cdf f]; exact normCdf_continuous (A := 1) (pdf1_integrable f)
  have hcdf_cont : Continuous (fun t : ℝ => cdf f t * (1 - cdf f t)) :=
    hcdf_cont1.mul (continuous_const.sub hcdf_cont1)
  have hF_int : Integrable (fun t : ℝ => cdf f t * (1 - cdf f t)) volume := by
    refine ⟨hcdf_cont.aestronglyMeasurable, ?_⟩
    show ∫⁻ t : ℝ, ‖cdf f t * (1 - cdf f t)‖ₑ < ⊤
    have heq : (∫⁻ t : ℝ, ‖cdf f t * (1 - cdf f t)‖ₑ) = ∫⁻ t : ℝ, ENNReal.ofReal (cdf f t * (1 - cdf f t)) := by
      congr 1; funext t
      rw [Real.enorm_eq_ofReal (mul_nonneg (hF_nn t) (sub_nonneg.mpr (hF_le1 t)))]
    rw [heq, htonelli]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  have hgini_nn : 0 ≤ giniMean f :=
    integral_nonneg fun x => integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg f x)) (pdf1_nonneg f y)
  have h_eq_ofReal : ENNReal.ofReal (∫ t : ℝ, cdf f t * (1 - cdf f t)) = ENNReal.ofReal (giniMean f / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int
      (Eventually.of_forall fun t => mul_nonneg (hF_nn t) (sub_nonneg.mpr (hF_le1 t)))]
    exact htonelli
  have hval := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun t => mul_nonneg (hF_nn t) (sub_nonneg.mpr (hF_le1 t)))
    (by linarith)).mp h_eq_ofReal
  linarith

/-- **Lemma 1(iii) — Gini mean difference quantile formula:**
`G_Z = 2 ∫_0^1 u (1 - u) / p(u) du` (and `u (1 - u) / p(u)` is integrable on `(0, 1)`). -/
theorem giniMean_eq_quantile {f : Density 1} (hf : LogConcaveLineDensity f) :
    IntegrableOn (fun u => u * (1 - u) / densityQuantile f u) (Ioo 0 1) volume ∧
    giniMean f = 2 * ∫ u in Ioo 0 1, u * (1 - u) / densityQuantile f u := by
  have hspec := quantileFunc_spec hf
  obtain ⟨hF_int, hG_cdf⟩ := giniMean_eq_cdf_integral hf
  have hH_cont : ContinuousOn (fun u : ℝ => u * (1 - u) / densityQuantile f u) (Ioo 0 1) :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
      (densityQuantile_continuousOn hf) fun u hu => (densityQuantile_pos hf hu).ne'
  have hcongr : ∀ x ∈ openSupport f,
      (cdf f x * (1 - cdf f x) / densityQuantile f (cdf f x)) * pdf1 f x = cdf f x * (1 - cdf f x) := fun x hx => by
    have hpos : 0 < pdf1 f x := interior_subset hx
    dsimp only [densityQuantile]
    rw [hspec.2.1 x hx, div_mul_cancel₀ _ hpos.ne']
  have hint_open : IntegrableOn (fun x => (cdf f x * (1 - cdf f x) / densityQuantile f (cdf f x)) * pdf1 f x)
      (openSupport f) volume :=
    hF_int.integrableOn.congr_fun (fun x hx => (hcongr x hx).symm) isOpen_interior.measurableSet
  obtain ⟨hH_int, hq_eq⟩ := integral_quantile_eq hf hH_cont hint_open
  refine ⟨hH_int, ?_⟩
  -- Outside `openSupport f`, `cdf f x ∈ {0, 1}` so `cdf f x * (1 - cdf f x) = 0`:
  have hzero_compl : ∀ x ∈ (openSupport f)ᶜ, cdf f x * (1 - cdf f x) = 0 := by
    intro x hxnot
    obtain ⟨y₀, hy₀⟩ := logConcave_support_interior_nonempty hf
    have hzero : ∀ᵐ t : ℝ, t ∉ openSupport f → pdf1 f t = 0 := by
      filter_upwards [convex_diff_interior_measure_zero hf.1] with t ht hnot
      exact le_antisymm (not_lt.mp (ht hnot)) (pdf1_nonneg f t)
    rcases lt_or_gt_of_ne (show x ≠ y₀ from fun heq => hxnot (heq ▸ hy₀)) with hxy | hyx
    · have hsub_Ioi : openSupport f ⊆ Ioi x := fun z hz => by
        by_contra hzx
        exact hxnot (hf.1.interior.ordConnected.out hz hy₀ ⟨not_lt.mp hzx, hxy.le⟩)
      have hzero_Iic : ∀ᵐ t, t ∈ Iic x → pdf1 f t = 0 := by
        filter_upwards [hzero] with t ht htx
        exact ht (fun htI => not_lt.mpr (show t ≤ x from htx) (show x < t from hsub_Ioi htI))
      have hcdf0 : cdf f x = 0 := setIntegral_eq_zero_of_ae_eq_zero hzero_Iic
      rw [hcdf0, zero_mul]
    · have hsub_Iio : openSupport f ⊆ Iio x := fun z hz => by
        by_contra hxz
        exact hxnot (hf.1.interior.ordConnected.out hy₀ hz ⟨hyx.le, not_lt.mp hxz⟩)
      have hzero_Ioi : ∀ᵐ t, t ∈ (Iic x)ᶜ → pdf1 f t = 0 := by
        filter_upwards [hzero] with t ht htx
        exact ht (fun htI => htx (show t ≤ x from le_of_lt (show t < x from hsub_Iio htI)))
      have hcdf1 : cdf f x = 1 := by
        unfold cdf
        have hsplit := integral_add_compl (s := Iic x) measurableSet_Iic (pdf1_integrable f)
        rw [setIntegral_eq_zero_of_ae_eq_zero hzero_Ioi, add_zero, pdf1_integral_one f] at hsplit
        exact hsplit
      rw [hcdf1, sub_self, mul_zero]
  have hsplit := integral_add_compl (s := openSupport f) isOpen_interior.measurableSet hF_int
  rw [setIntegral_eq_zero_of_forall_eq_zero hzero_compl, add_zero] at hsplit
  have hmeas_open : MeasurableSet (openSupport f) := isOpen_interior.measurableSet
  rw [hG_cdf, ← hsplit, ← setIntegral_congr_fun hmeas_open hcongr, ← hq_eq]

/-! ### Section 4: Lemma 1(iv) (`e⁻¹ ≤ s_Z M_Z ≤ 1`) and Lemma 1(v) (`s_Z T_Z ≥ 2/e`) -/

/-- Helper: `∫ u in Ioo 0 1, Real.log u = -1` and `log` is integrable on `(0, 1)`. -/
lemma integrableOn_log_Ioo : IntegrableOn Real.log (Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Ioo (0 : ℝ) 1, Real.log u = -1 := by
  have hint_ii : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hint : IntegrableOn Real.log (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_ii
  refine ⟨hint, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_log]
  norm_num

/-- Helper: for any `u₀ ∈ (0, 1)`, the tent function `ϑ(u) = min(u / u₀, (1 - u) / (1 - u₀))`
satisfies `∫ u in Ioo 0 1, Real.log (ϑ u) = -1` (and `log ∘ ϑ` is integrable on `(0, 1)`). -/
lemma integral_log_tent {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    let ϑ : ℝ → ℝ := fun u => if u ≤ u₀ then u / u₀ else (1 - u) / (1 - u₀)
    IntegrableOn (fun u => Real.log (ϑ u)) (Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Ioo (0 : ℝ) 1, Real.log (ϑ u) = -1 := by
  intro ϑ
  have h1 : IntegrableOn (fun u => Real.log (u / u₀)) (Ioo 0 u₀) volume ∧
      ∫ u in Ioo 0 u₀, Real.log (u / u₀) = -u₀ := by
    have hlog_int : IntervalIntegrable Real.log volume 0 u₀ := intervalIntegral.intervalIntegrable_log'
    have hlog_on : IntegrableOn Real.log (Ioo 0 u₀) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀.1.le).mp hlog_int
    have hcongr : ∀ u ∈ Ioo 0 u₀, Real.log (u / u₀) = Real.log u - Real.log u₀ := fun u hu =>
      Real.log_div hu.1.ne' hu₀.1.ne'
    have hint : IntegrableOn (fun u => Real.log (u / u₀)) (Ioo 0 u₀) volume :=
      (hlog_on.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))).congr_fun
        (fun u hu => (hcongr u hu).symm) measurableSet_Ioo
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_sub hlog_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu₀.1.le, integral_log,
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hu₀.1]),
      smul_eq_mul]
    simp
  have h2 : IntegrableOn (fun u => Real.log ((1 - u) / (1 - u₀))) (Ioo u₀ 1) volume ∧
      ∫ u in Ioo u₀ 1, Real.log ((1 - u) / (1 - u₀)) = -(1 - u₀) := by
    -- Substitute `v = 1 - u` (`u ∈ (u₀, 1) ↔ v ∈ (0, 1 - u₀)`):
    have hlog_int : IntervalIntegrable Real.log volume 0 (1 - u₀) := intervalIntegral.intervalIntegrable_log'
    have hlog_on : IntegrableOn Real.log (Ioo 0 (1 - u₀)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hu₀.2])).mp hlog_int
    have h1mu₀ : 0 < 1 - u₀ := by linarith [hu₀.2]
    have hcongr_v : ∀ v ∈ Ioo 0 (1 - u₀), Real.log (v / (1 - u₀)) = Real.log v - Real.log (1 - u₀) := fun v hv =>
      Real.log_div hv.1.ne' h1mu₀.ne'
    have hint_v : IntegrableOn (fun v => Real.log (v / (1 - u₀))) (Ioo 0 (1 - u₀)) volume :=
      (hlog_on.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))).congr_fun
        (fun v hv => (hcongr_v v hv).symm) measurableSet_Ioo
    have hval_v : ∫ v in Ioo 0 (1 - u₀), Real.log (v / (1 - u₀)) = -(1 - u₀) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_v,
        integral_sub hlog_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1mu₀.le, integral_log,
        setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul]
      simp
    -- Transport via `u ↦ 1 - u` (measure-preserving bijection):
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
    have hpre : (fun u : ℝ => 1 - u) ⁻¹' Ioo 0 (1 - u₀) = Ioo u₀ 1 := by
      ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have hint_u : IntegrableOn (fun u => Real.log ((1 - u) / (1 - u₀))) (Ioo u₀ 1) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).mpr hint_v
    refine ⟨hint_u, ?_⟩
    rw [← hval_v]
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
      (fun v => Real.log (v / (1 - u₀))) (Ioo 0 (1 - u₀))
    simpa [hpre] using hcomp
  -- Glue `(0, u₀)` and `(u₀, 1)` (the single point `{u₀}` has measure 0):
  have hae_union : (Ioo (0 : ℝ) u₀ ∪ Ioo u₀ 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 u₀ ∪ Ioo u₀ 1) = {u₀} := by
      ext u; simp only [Set.mem_diff, mem_Ioo, mem_union, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨⟨h0, h1⟩, hL, hR⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hL ⟨h0, hlt⟩
        · exact hR ⟨hgt, h1⟩
      · rintro rfl; exact ⟨hu₀, fun h => lt_irrefl _ h.2, fun h => lt_irrefl _ h.1⟩
    have hsub : Ioo (0 : ℝ) u₀ ∪ Ioo u₀ 1 ⊆ Ioo 0 1 := union_subset
      (Ioo_subset_Ioo_right hu₀.2.le) (Ioo_subset_Ioo_left hu₀.1.le)
    rw [ae_eq_set]
    constructor
    · have : (Ioo (0 : ℝ) u₀ ∪ Ioo u₀ 1) \ Ioo 0 1 = ∅ := diff_eq_empty.mpr hsub
      rw [this, measure_empty]
    · rw [hdiff, Real.volume_singleton]
  have h1' : IntegrableOn (fun u => Real.log (ϑ u)) (Ioo 0 u₀) volume :=
    h1.1.congr_fun (fun u hu => by dsimp only [ϑ]; rw [ite_eq_left hu.2.le]) measurableSet_Ioo
  have h2' : IntegrableOn (fun u => Real.log (ϑ u)) (Ioo u₀ 1) volume :=
    h2.1.congr_fun (fun u hu => by dsimp only [ϑ]; rw [ite_eq_right (not_le.mpr hu.1)]) measurableSet_Ioo
  have hint_union : IntegrableOn (fun u => Real.log (ϑ u)) (Ioo 0 u₀ ∪ Ioo u₀ 1) volume :=
    h1'.union h2'
  have hdisj : Disjoint (Ioo (0 : ℝ) u₀) (Ioo u₀ 1) :=
    Set.disjoint_left.mpr fun u hL hR => not_lt.mpr hL.2.le hR.1
  refine ⟨hint_union.congr_set_ae hae_union.symm, ?_⟩
  have h1_int : ∫ u in Ioo 0 u₀, Real.log (ϑ u) = -u₀ :=
    (setIntegral_congr_fun measurableSet_Ioo (fun u hu => by dsimp only [ϑ]; rw [ite_eq_left hu.2.le])).trans h1.2
  have h2_int : ∫ u in Ioo u₀ 1, Real.log (ϑ u) = -(1 - u₀) :=
    (setIntegral_congr_fun measurableSet_Ioo (fun u hu => by dsimp only [ϑ]; rw [ite_eq_right (not_le.mpr hu.1)])).trans h2.2
  rw [← setIntegral_congr_set hae_union, setIntegral_union hdisj measurableSet_Ioo h1' h2', h1_int, h2_int]
  ring

/-- **Lemma 1(iv):** `-log M_Z ≤ h(Z) ≤ 1 - log M_Z` for any log-concave density `f`. -/
theorem logConcave_entropy_sup_bounds {f : Density 1} (hf : LogConcaveLineDensity f) :
    -Real.log (supPdf f) ≤ diffEntropy f ∧ diffEntropy f ≤ 1 - Real.log (supPdf f) := by
  obtain ⟨hlog_int, hh_eq⟩ := diffEntropy_eq_quantile hf
  have hM_pos : 0 < supPdf f := supPdf_pos hf
  constructor
  · -- Lower bound: `p(u) ≤ M_Z` on `(0, 1)` ⇒ `∫ log p ≤ log M_Z` ⇒ `-log M_Z ≤ h(Z)`.
    have hle : ∫ u in Ioo (0 : ℝ) 1, Real.log (densityQuantile f u) ≤
        ∫ _u in Ioo (0 : ℝ) 1, Real.log (supPdf f) :=
      setIntegral_mono_on hlog_int (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
        fun u hu => Real.log_le_log (densityQuantile_pos hf hu) (densityQuantile_le_supPdf hf hu)
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
      sub_zero, one_smul] at hle
    linarith
  · -- Upper bound: for every `u₀ ∈ (0, 1)`, concavity gives `p(u) ≥ p(u₀) * ϑ_{u₀}(u)`,
    -- hence `h(Z) ≤ 1 - log p(u₀)`. Taking `sup` over `u₀ ∈ (0, 1)` gives `h(Z) ≤ 1 - log M_Z`.
    have hfor_all : ∀ u₀ ∈ Ioo (0 : ℝ) 1, diffEntropy f ≤ 1 - Real.log (densityQuantile f u₀) := by
      intro u₀ hu₀
      set ϑ : ℝ → ℝ := fun u => if u ≤ u₀ then u / u₀ else (1 - u) / (1 - u₀)
      have hp_conc := densityQuantile_concave hf
      have hlb : ∀ u ∈ Ioo (0 : ℝ) 1, densityQuantile f u₀ * ϑ u ≤ densityQuantile f u := by
        intro u hu
        rcases le_or_gt u u₀ with hle | hgt
        · dsimp only [ϑ]; rw [ite_eq_left hle]
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [div_self hu₀.1.ne', mul_one]
          · -- For any `δ ∈ (0, u)`, concavity on `[δ, u₀]` gives `p(u) ≥ ((u - δ)/(u₀ - δ)) p(u₀)`.
            by_contra hbad; push Not at hbad
            -- Choose `δ ∈ (0, u)` small enough that `p(u₀) * ((u - δ)/(u₀ - δ)) > p(u)`:
            have hlim : Tendsto (fun δ : ℝ => densityQuantile f u₀ * ((u - δ) / (u₀ - δ))) (𝓝[>] 0)
                (𝓝 (densityQuantile f u₀ * (u / u₀))) := by
              have hcont : ContinuousAt (fun δ : ℝ => densityQuantile f u₀ * ((u - δ) / (u₀ - δ))) 0 :=
                continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
                  (continuousAt_const.sub continuousAt_id) (by show u₀ - 0 ≠ 0; rw [sub_zero]; exact hu₀.1.ne'))
              simpa [sub_zero] using hcont.continuousWithinAt.tendsto (s := Ioi 0)
            have hev := (hlim.eventually (lt_mem_nhds hbad)).and (Ioo_mem_nhdsGT hu.1)
            obtain ⟨δ, hδ_gt, hδ_mem⟩ := hev.exists
            have hδ01 : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ_mem.1, lt_trans hδ_mem.2 hu.2⟩
            have hden : 0 < u₀ - δ := by linarith [hδ_mem.2]
            have ha : 0 ≤ (u₀ - u) / (u₀ - δ) := div_nonneg (by linarith) hden.le
            have hb : 0 ≤ (u - δ) / (u₀ - δ) := div_nonneg (by linarith [hδ_mem.2]) hden.le
            have hsum : (u₀ - u) / (u₀ - δ) + (u - δ) / (u₀ - δ) = 1 := by field_simp [hden.ne']; ring
            have hcomb : ((u₀ - u) / (u₀ - δ)) • δ + ((u - δ) / (u₀ - δ)) • u₀ = u := by
              simp only [smul_eq_mul]; field_simp [hden.ne']; ring
            have hc := hp_conc.2 hδ01 hu₀ ha hb hsum
            rw [hcomb] at hc; simp only [smul_eq_mul] at hc
            have hpos_t : 0 ≤ (u₀ - u) / (u₀ - δ) * densityQuantile f δ :=
              mul_nonneg ha (densityQuantile_pos hf hδ01).le
            linarith
        · dsimp only [ϑ]; rw [ite_eq_right (not_le.mpr hgt)]
          by_contra hbad; push Not at hbad
          have h1mu₀ : 0 < 1 - u₀ := by linarith [hu₀.2]
          have hlim : Tendsto (fun δ : ℝ => densityQuantile f u₀ * ((1 - δ - u) / (1 - δ - u₀))) (𝓝[>] 0)
              (𝓝 (densityQuantile f u₀ * ((1 - u) / (1 - u₀)))) := by
            have hcont : ContinuousAt (fun δ : ℝ => densityQuantile f u₀ * ((1 - δ - u) / (1 - δ - u₀))) 0 :=
              continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).div
                ((continuousAt_const.sub continuousAt_id).sub continuousAt_const)
                (by show 1 - 0 - u₀ ≠ 0; rw [sub_zero]; exact h1mu₀.ne'))
            simpa [sub_zero] using hcont.continuousWithinAt.tendsto (s := Ioi 0)
          have hev := (hlim.eventually (lt_mem_nhds hbad)).and (Ioo_mem_nhdsGT (show 0 < 1 - u by linarith [hu.2]))
          obtain ⟨δ, hδ_gt, hδ_mem⟩ := hev.exists
          have h1mδ : 1 - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, hδ_mem.2], by linarith [hδ_mem.1]⟩
          have hden : 0 < 1 - δ - u₀ := by linarith [hδ_mem.2]
          have ha : 0 ≤ (1 - δ - u) / (1 - δ - u₀) := div_nonneg (by linarith [hδ_mem.2]) hden.le
          have hb : 0 ≤ (u - u₀) / (1 - δ - u₀) := div_nonneg (by linarith) hden.le
          have hsum : (1 - δ - u) / (1 - δ - u₀) + (u - u₀) / (1 - δ - u₀) = 1 := by
            field_simp [hden.ne']; ring
          have hcomb : ((1 - δ - u) / (1 - δ - u₀)) • u₀ + ((u - u₀) / (1 - δ - u₀)) • (1 - δ) = u := by
            simp only [smul_eq_mul]; field_simp [hden.ne']; ring
          have hc := hp_conc.2 hu₀ h1mδ ha hb hsum
          rw [hcomb] at hc; simp only [smul_eq_mul] at hc
          have hpos_t : 0 ≤ (u - u₀) / (1 - δ - u₀) * densityQuantile f (1 - δ) :=
            mul_nonneg hb (densityQuantile_pos hf h1mδ).le
          linarith
      obtain ⟨hϑ_int, hϑ_val⟩ := integral_log_tent hu₀
      have hlog_ge : ∀ u ∈ Ioo (0 : ℝ) 1,
          Real.log (densityQuantile f u₀) + Real.log (ϑ u) ≤ Real.log (densityQuantile f u) := fun u hu => by
        have hϑ_pos : 0 < ϑ u := by
          dsimp only [ϑ]; split_ifs
          · exact div_pos hu.1 hu₀.1
          · exact div_pos (by linarith [hu.2]) (by linarith [hu₀.2])
        rw [← Real.log_mul (densityQuantile_pos hf hu₀).ne' hϑ_pos.ne']
        exact Real.log_le_log (mul_pos (densityQuantile_pos hf hu₀) hϑ_pos) (hlb u hu)
      have hsum_int : IntegrableOn (fun u => Real.log (densityQuantile f u₀) + Real.log (ϑ u)) (Ioo (0 : ℝ) 1) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hϑ_int
      have hint_le := setIntegral_mono_on hsum_int hlog_int measurableSet_Ioo hlog_ge
      rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hϑ_int,
        setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
        sub_zero, one_smul, hϑ_val] at hint_le
      linarith
    -- Take `sup` over `u₀ ∈ (0, 1)`:
    have hle_exp : Real.log (supPdf f) ≤ 1 - diffEntropy f := by
      have hsup_eq : supPdf f = sSup (densityQuantile f '' Ioo 0 1) := (densityQuantile_sup hf).symm
      rw [← Real.exp_le_exp, Real.exp_log hM_pos, hsup_eq]
      refine csSup_le ⟨densityQuantile f (1 / 2), mem_image_of_mem _ (by norm_num)⟩ ?_
      rintro _ ⟨u₀, hu₀, rfl⟩
      have h := hfor_all u₀ hu₀
      rw [← Real.exp_log (densityQuantile_pos hf hu₀)]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith

/-- **Lemma 1(iv) in scale form:** `e⁻¹ ≤ s_Z M_Z ≤ 1`. -/
theorem logConcave_scale_sup_bounds {f : Density 1} (hf : LogConcaveLineDensity f) :
    Real.exp (-1) ≤ entropyScale f * supPdf f ∧ entropyScale f * supPdf f ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := logConcave_entropy_sup_bounds hf
  have hM := supPdf_pos hf
  unfold entropyScale
  constructor
  · calc Real.exp (-1) = Real.exp (-Real.log (supPdf f) - 1) * supPdf f := by
          rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, Real.exp_log hM]; field_simp [hM.ne']
      _ ≤ Real.exp (diffEntropy f - 1) * supPdf f :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hM.le
  · calc Real.exp (diffEntropy f - 1) * supPdf f
        ≤ Real.exp (1 - Real.log (supPdf f) - 1) * supPdf f :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hM.le
      _ = 1 := by
          rw [show 1 - Real.log (supPdf f) - 1 = -Real.log (supPdf f) by ring,
            Real.exp_neg, Real.exp_log hM, inv_mul_cancel₀ hM.ne']

/-- **Lemma 1(v):** `s_Z * T_Z ≥ 2 / e` for any log-concave density `f`. -/
theorem logConcave_scale_collision_ge {f : Density 1} (hf : LogConcaveLineDensity f) :
    2 / Real.exp 1 ≤ entropyScale f * collisionFunc f := by
  obtain ⟨hlog_int, hh_eq⟩ := diffEntropy_eq_quantile hf
  obtain ⟨hp_int, hT_eq⟩ := collisionFunc_eq_quantile hf
  -- Apply Jensen's inequality to `exp` on the probability measure `μ = volume.restrict (Ioo 0 1)`:
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hjensen := convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hlog_int
    (hp_int.congr_fun (fun u hu => (Real.exp_log (densityQuantile_pos hf hu)).symm) measurableSet_Ioo)
  have hcomp_eq : ∫ u in Ioo (0 : ℝ) 1, Real.exp (Real.log (densityQuantile f u)) =
      ∫ u in Ioo (0 : ℝ) 1, densityQuantile f u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu => Real.exp_log (densityQuantile_pos hf hu)
  rw [hcomp_eq] at hjensen
  have hlog_val : ∫ u in Ioo (0 : ℝ) 1, Real.log (densityQuantile f u) = -diffEntropy f := by linarith
  rw [hlog_val] at hjensen
  -- `exp(-h) ≤ T / 2`, multiply by `2 * exp(h - 1) > 0`:
  unfold entropyScale
  rw [hT_eq]
  have hmul := mul_le_mul_of_nonneg_left hjensen (by positivity : (0 : ℝ) ≤ 2 * Real.exp (diffEntropy f - 1))
  have hlhs : 2 * Real.exp (diffEntropy f - 1) * Real.exp (-diffEntropy f) = 2 / Real.exp 1 := by
    rw [mul_assoc, ← Real.exp_add, show diffEntropy f - 1 + -diffEntropy f = -1 by ring, Real.exp_neg, div_eq_mul_inv]
  linarith

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
