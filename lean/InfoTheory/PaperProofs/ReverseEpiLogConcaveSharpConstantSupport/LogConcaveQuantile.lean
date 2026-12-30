/-
# Lemma 1(ii)–(v): Prékopa's Theorem, Quantile Representation, and Basic Bounds

This module proves parts (ii)–(v) of Lemma 1 in *The Sharp Constant in the Reverse Entropy
Power Inequality for Log-Concave Random Variables on the Line*:

- **1D Prékopa–Leindler inequality** for continuous positive functions on open intervals
  (`prekopa_leindler_1d`), yielding **Lemma 1(ii)**: log-concavity of convolutions `f * g`,
  right tails `t ↦ ∫_t^∞ f`, and CDFs `t ↦ ∫_{-∞}^t f`.
- **Quantile representation** (`quantileFunc`, `densityQuantile`) and **Lemma 1(iii)**:
  concavity of `p(u) = f(Q(u))` on `(0, 1)`, `sup p = M_Z`, and the integral formulas
  `h(Z) = -∫_0^1 log p(u) du`, `G_Z = 2 ∫_0^1 u(1-u)/p(u) du`, `T_Z = 2 ∫_0^1 p(u) du`.
- **Lemma 1(iv)**: `-log M_Z ≤ h(Z) ≤ 1 - log M_Z` (`e⁻¹ ≤ s_Z M_Z ≤ 1`).
- **Lemma 1(v)**: `s_Z T_Z ≥ 2 / e`.
-/

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.LogConcaveBasic

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Section 1: Open-Interval Normalized CDF and Smooth Quantile Inverse -/

/-- For a nonnegative integrable function `φ` with `∫ φ = A > 0`, its normalized CDF
`x ↦ A⁻¹ * ∫_{Iic x} φ`. -/
noncomputable def normCdf (φ : ℝ → ℝ) (A : ℝ) (x : ℝ) : ℝ :=
  A⁻¹ * ∫ t in Iic x, φ t

lemma normCdf_sub_eq_intervalIntegral {φ : ℝ → ℝ} {A : ℝ} (hφ : Integrable φ volume) (a b : ℝ) :
    normCdf φ A b - normCdf φ A a = A⁻¹ * ∫ t in a..b, φ t := by
  unfold normCdf
  rw [← mul_sub]
  congr 1
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
    have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hφ.integrableOn hφ.integrableOn]
    ring
  · rw [intervalIntegral.integral_of_ge hba]
    have hdisj : Disjoint (Iic b) (Ioc b a) := Iic_disjoint_Ioc le_rfl
    have hunion : Iic b ∪ Ioc b a = Iic a := Iic_union_Ioc_eq_Iic hba
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hφ.integrableOn hφ.integrableOn]
    ring

lemma normCdf_hasDerivAt {φ : ℝ → ℝ} {A : ℝ} (hφ : Integrable φ volume)
    {x : ℝ} (hcont : ContinuousAt φ x) :
    HasDerivAt (normCdf φ A) (A⁻¹ * φ x) x := by
  have h0 : HasDerivAt (fun y => ∫ t in x..y, φ t) (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right
      hφ.intervalIntegrable
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  have h1 : HasDerivAt (fun y => normCdf φ A x + A⁻¹ * ∫ t in x..y, φ t) (A⁻¹ * φ x) x := by
    have h := (hasDerivAt_const x (normCdf φ A x)).add (h0.const_mul A⁻¹)
    rwa [zero_add] at h
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  have := normCdf_sub_eq_intervalIntegral (A := A) hφ x y
  linarith

lemma normCdf_mono {φ : ℝ → ℝ} {A : ℝ} (hφ : Integrable φ volume) (hnn : ∀ t, 0 ≤ φ t)
    (hA : 0 < A) : Monotone (normCdf φ A) := by
  intro a b hab
  have hsub := normCdf_sub_eq_intervalIntegral (A := A) hφ a b
  have hint : 0 ≤ ∫ t in a..b, φ t :=
    intervalIntegral.integral_nonneg hab (fun t _ => hnn t)
  have : 0 ≤ A⁻¹ * ∫ t in a..b, φ t := mul_nonneg (inv_nonneg.mpr hA.le) hint
  linarith

lemma normCdf_continuous {φ : ℝ → ℝ} {A : ℝ} (hφ : Integrable φ volume) :
    Continuous (normCdf φ A) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcont_int : Continuous (fun y => ∫ t in x..y, φ t) :=
    intervalIntegral.continuous_primitive (fun _ _ => hφ.intervalIntegrable) x
  have hcont_fn : Continuous (fun y => normCdf φ A x + A⁻¹ * ∫ t in x..y, φ t) :=
    continuous_const.add (continuous_const.mul hcont_int)
  refine hcont_fn.continuousAt.congr (Filter.Eventually.of_forall fun y => ?_)
  have := normCdf_sub_eq_intervalIntegral (A := A) hφ x y
  linarith

lemma normCdf_tendsto_atTop {φ : ℝ → ℝ} {A : ℝ} (hφ : Integrable φ volume)
    (hA : ∫ t, φ t = A) (hApos : 0 < A) :
    Tendsto (normCdf φ A) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => ∫ t, (Iic x).indicator φ t) atTop (𝓝 (∫ t, φ t)) :=
    tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖)
      (Eventually.of_forall fun x => hφ.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun x => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Iic x <;> simp [ht])
      hφ.norm
      (Eventually.of_forall fun t => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop t] with x hx
        simp [Set.indicator_of_mem (show t ∈ Iic x from hx)]))
  have h2 := h1.const_mul A⁻¹
  rw [hA, inv_mul_cancel₀ hApos.ne'] at h2
  exact h2.congr fun x => by
    unfold normCdf
    rw [integral_indicator measurableSet_Iic]

lemma normCdf_tendsto_atBot {φ : ℝ → ℝ} {A : ℝ} (hφ : Integrable φ volume) :
    Tendsto (normCdf φ A) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ∫ t, (Iic x).indicator φ t) atBot (𝓝 (∫ _t : ℝ, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖)
      (Eventually.of_forall fun x => hφ.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun x => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Iic x <;> simp [ht])
      hφ.norm
      (Eventually.of_forall fun t => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_lt_atBot t] with x hx
        simp [Set.indicator_of_notMem (show t ∉ Iic x from not_le.mpr hx)]))
  simp only [integral_zero] at h1
  have h2 := h1.const_mul A⁻¹
  rw [mul_zero] at h2
  exact h2.congr fun x => by
    unfold normCdf
    rw [integral_indicator measurableSet_Iic]

/-- If `I` is an open convex subset of `ℝ` (an open interval) on which `φ` is continuous and
strictly positive, and `φ = 0` a.e. outside `I`, then `normCdf φ A` maps `I` strictly
monotonically and bijectively onto `(0, 1)`. -/
lemma normCdf_strictMonoOn_and_image {φ : ℝ → ℝ} {A : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hφ_int : Integrable φ volume) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hφ_cont : ContinuousOn φ I) (hφ_pos : ∀ t ∈ I, 0 < φ t)
    (hφ_zero : ∀ᵐ t, t ∉ I → φ t = 0)
    (hA : ∫ t, φ t = A) (hApos : 0 < A) :
    StrictMonoOn (normCdf φ A) I ∧ normCdf φ A '' I = Ioo 0 1 := by
  -- Step 1: Strict monotonicity on `I`.
  have hstrict : StrictMonoOn (normCdf φ A) I := by
    intro a ha b hb hab
    have hsub := normCdf_sub_eq_intervalIntegral (A := A) hφ_int a b
    have hIcc_sub : Icc a b ⊆ I := hI_conv.ordConnected.out ha hb
    have hpos_int : 0 < ∫ t in a..b, φ t := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall hφ_nn) hφ_int.integrableOn).mpr (by
          have hsub_supp : Ioc a b ⊆ Function.support φ ∩ Ioc a b := fun t ht =>
            ⟨(hφ_pos t (hIcc_sub ⟨ht.1.le, ht.2⟩)).ne', ht⟩
          exact lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith))
            (measure_mono hsub_supp))
    have : 0 < A⁻¹ * ∫ t in a..b, φ t := mul_pos (inv_pos.mpr hApos) hpos_int
    linarith
  refine ⟨hstrict, ?_⟩
  -- Step 2: `normCdf φ A '' I ⊆ Ioo 0 1`.
  have hsub_Ioo : normCdf φ A '' I ⊆ Ioo 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open x hx
    have hxL : x - ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith)
    have hxR : x + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith)
    have h0_le : 0 ≤ normCdf φ A (x - ε / 2) :=
      mul_nonneg (inv_nonneg.mpr hApos.le) (setIntegral_nonneg measurableSet_Iic fun t _ => hφ_nn t)
    have h1_ge : normCdf φ A (x + ε / 2) ≤ 1 := by
      unfold normCdf
      calc A⁻¹ * ∫ t in Iic (x + ε / 2), φ t
          ≤ A⁻¹ * ∫ t, φ t := mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn)) (inv_nonneg.mpr hApos.le)
        _ = 1 := by rw [hA, inv_mul_cancel₀ hApos.ne']
    exact ⟨lt_of_le_of_lt h0_le (hstrict hxL hx (by linarith)),
      lt_of_lt_of_le (hstrict hx hxR (by linarith)) h1_ge⟩
  -- Step 3: `Ioo 0 1 ⊆ normCdf φ A '' I` via IVT + `φ = 0` a.e. outside `I`.
  refine Subset.antisymm hsub_Ioo fun u hu => ?_
  have hcont := normCdf_continuous (A := A) hφ_int
  have htop := normCdf_tendsto_atTop hφ_int hA hApos
  have hbot := normCdf_tendsto_atBot (A := A) hφ_int
  -- Pick `a` with `normCdf a < u` and `b` with `u < normCdf b`:
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds hu.2)).exists
  have hab : a ≤ b := by
    by_contra hlt
    have := normCdf_mono hφ_int hφ_nn hApos (le_of_lt (not_le.mp hlt))
    linarith
  obtain ⟨x, _, hx_eq⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  -- Show `x ∈ I`: if `x ∉ I`, then since `I` is convex and nonempty, either `I ⊆ Iio x` (forcing
  -- `normCdf x = 1`) or `I ⊆ Ioi x` (forcing `normCdf x = 0`), contradicting `u ∈ (0, 1)`.
  have hxI : x ∈ I := by
    by_contra hxnot
    obtain ⟨y₀, hy₀⟩ := hI_ne
    rcases lt_or_gt_of_ne (show x ≠ y₀ from fun heq => hxnot (heq ▸ hy₀)) with hxy | hyx
    · -- `x < y₀`, so every `z ∈ I` has `x < z` (otherwise `x ∈ [z, y₀] ⊆ I`):
      have hsub_Ioi : I ⊆ Ioi x := fun z hz => by
        by_contra hzx
        have hzx' : z ≤ x := not_lt.mp hzx
        exact hxnot (hI_conv.ordConnected.out hz hy₀ ⟨hzx', hxy.le⟩)
      have hzero_Iic : ∀ᵐ t, t ∈ Iic x → φ t = 0 := by
        filter_upwards [hφ_zero] with t ht htx
        exact ht (fun htI => not_lt.mpr (show t ≤ x from htx) (show x < t from hsub_Ioi htI))
      have hcdf0 : normCdf φ A x = 0 := by
        unfold normCdf
        rw [setIntegral_eq_zero_of_ae_eq_zero hzero_Iic, mul_zero]
      linarith [hu.1]
    · -- `y₀ < x`, so every `z ∈ I` has `z < x`:
      have hsub_Iio : I ⊆ Iio x := fun z hz => by
        by_contra hxz
        have hxz' : x ≤ z := not_lt.mp hxz
        exact hxnot (hI_conv.ordConnected.out hy₀ hz ⟨hyx.le, hxz'⟩)
      have hzero_Ioi : ∀ᵐ t, t ∈ (Iic x)ᶜ → φ t = 0 := by
        filter_upwards [hφ_zero] with t ht htx
        exact ht (fun htI => htx (show t ≤ x from le_of_lt (show t < x from hsub_Iio htI)))
      have hcdf1 : normCdf φ A x = 1 := by
        unfold normCdf
        have hsplit := integral_add_compl (s := Iic x) measurableSet_Iic hφ_int
        have hcompl0 : ∫ t in (Iic x)ᶜ, φ t = 0 := setIntegral_eq_zero_of_ae_eq_zero hzero_Ioi
        rw [hcompl0, add_zero, hA] at hsplit
        rw [hsplit, inv_mul_cancel₀ hApos.ne']
      linarith [hu.2]
  exact ⟨x, hxI, hx_eq⟩

/-- Smooth quantile inverse on `(0, 1)` for a function `φ` continuous and strictly positive on an
open interval `I`, zero a.e. outside `I`, with `∫ φ = A > 0`. -/
noncomputable def openQuantile (φ : ℝ → ℝ) (A : ℝ) (I : Set ℝ) (u : ℝ) : ℝ :=
  if h : u ∈ normCdf φ A '' I then Classical.choose h else 0

lemma openQuantile_spec {φ : ℝ → ℝ} {A : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hφ_int : Integrable φ volume) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hφ_cont : ContinuousOn φ I) (hφ_pos : ∀ t ∈ I, 0 < φ t)
    (hφ_zero : ∀ᵐ t, t ∉ I → φ t = 0)
    (hA : ∫ t, φ t = A) (hApos : 0 < A) :
    let Q := openQuantile φ A I
    (∀ u ∈ Ioo 0 1, Q u ∈ I ∧ normCdf φ A (Q u) = u) ∧
    (∀ x ∈ I, Q (normCdf φ A x) = x) ∧
    StrictMonoOn Q (Ioo 0 1) ∧
    ContinuousOn Q (Ioo 0 1) ∧
    (∀ u ∈ Ioo 0 1, HasDerivAt Q (A / φ (Q u)) u) := by
  obtain ⟨hstrict, himg⟩ := normCdf_strictMonoOn_and_image hI_open hI_conv hI_ne
    hφ_int hφ_nn hφ_cont hφ_pos hφ_zero hA hApos
  intro Q
  have hQ_mem : ∀ u ∈ Ioo 0 1, Q u ∈ I ∧ normCdf φ A (Q u) = u := fun u hu => by
    have hmem : u ∈ normCdf φ A '' I := himg.symm ▸ hu
    dsimp only [Q, openQuantile]
    rw [dite_eq_left hmem]
    exact Classical.choose_spec hmem
  have hQ_left : ∀ x ∈ I, Q (normCdf φ A x) = x := fun x hx => by
    have hu : normCdf φ A x ∈ Ioo 0 1 := himg ▸ mem_image_of_mem _ hx
    have ⟨hmem, heq⟩ := hQ_mem (normCdf φ A x) hu
    exact hstrict.injOn hmem hx heq
  have hQ_strict : StrictMonoOn Q (Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have ⟨hm1, he1⟩ := hQ_mem u₁ hu₁
    have ⟨hm2, he2⟩ := hQ_mem u₂ hu₂
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · rw [heq, he1] at he2; linarith
    · have := hstrict hm2 hm1 hgt
      linarith
  have hQ_cont : ContinuousOn Q (Ioo 0 1) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ⟨hxI, hxu⟩ := hQ_mem u hu
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hI_open (Q u) hxI
    set r := min (ε / 2) (δ₁ / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ₁)
    have hL : Q u - r ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show Q u - r - Q u = -r by ring, abs_neg, abs_of_pos hr]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁))
    have hR : Q u + r ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show Q u + r - Q u = r by ring, abs_of_pos hr]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁))
    have huL : normCdf φ A (Q u - r) < u := by
      have h := hstrict hL hxI (by linarith); rwa [hxu] at h
    have huR : u < normCdf φ A (Q u + r) := by
      have h := hstrict hxI hR (by linarith); rwa [hxu] at h
    refine ⟨min (u - normCdf φ A (Q u - r)) (normCdf φ A (Q u + r) - u),
      lt_min (sub_pos.mpr huL) (sub_pos.mpr huR), fun v hv hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hvL : normCdf φ A (Q u - r) < v := by
      have := (abs_lt.mp hdist).1
      linarith [min_le_left (u - normCdf φ A (Q u - r)) (normCdf φ A (Q u + r) - u)]
    have hvR : v < normCdf φ A (Q u + r) := by
      have := (abs_lt.mp hdist).2
      linarith [min_le_right (u - normCdf φ A (Q u - r)) (normCdf φ A (Q u + r) - u)]
    have hQL : Q u - r < Q v := by
      rw [← hQ_left (Q u - r) hL]
      exact hQ_strict (himg ▸ mem_image_of_mem _ hL) hv hvL
    have hQR : Q v < Q u + r := by
      rw [← hQ_left (Q u + r) hR]
      exact hQ_strict hv (himg ▸ mem_image_of_mem _ hR) hvR
    rw [abs_lt]
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    constructor <;> linarith
  have hQ_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt Q (A / φ (Q u)) u := fun u hu => by
    have ⟨hxI, _⟩ := hQ_mem u hu
    have hcontAt : ContinuousAt φ (Q u) := hφ_cont.continuousAt (hI_open.mem_nhds hxI)
    have hF_deriv : HasDerivAt (normCdf φ A) (A⁻¹ * φ (Q u)) (Q u) :=
      normCdf_hasDerivAt hφ_int hcontAt
    have hQ_contAt : ContinuousAt Q u := hQ_cont.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hne : A⁻¹ * φ (Q u) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hApos.ne') (hφ_pos (Q u) hxI).ne'
    have hfg : ∀ᶠ v in 𝓝 u, normCdf φ A (Q v) = v := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact (hQ_mem v hv).2
    have hd := HasDerivAt.of_local_left_inverse hQ_contAt hF_deriv hne hfg
    refine hd.congr_deriv ?_
    field_simp [hApos.ne', (hφ_pos (Q u) hxI).ne']
  exact ⟨hQ_mem, hQ_left, hQ_strict, hQ_cont, hQ_deriv⟩

/-! ### Section 2: 1D Prékopa–Leindler Inequality and Lemma 1(ii) -/

/-- **1D Prékopa–Leindler inequality** for continuous positive functions on open intervals:
if `φ, ψ, χ ≥ 0` are integrable, `φ` is continuous and positive on an open interval `I` (0 a.e.
outside `I`), `ψ` is continuous and positive on an open interval `J` (0 a.e. outside `J`),
`θ ∈ (0, 1)`, `χ` is continuous on `(1-θ)I + θJ`, and
`φ(x)^(1-θ) * ψ(y)^θ ≤ χ((1-θ)x + θy)` for all `x ∈ I, y ∈ J`, then
`(∫ φ)^(1-θ) * (∫ ψ)^θ ≤ ∫ χ`. -/
theorem prekopa_leindler_1d {φ ψ χ : ℝ → ℝ} {I J : Set ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_ne : J.Nonempty)
    (hφ_int : Integrable φ volume) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hφ_cont : ContinuousOn φ I) (hφ_pos : ∀ t ∈ I, 0 < φ t)
    (hφ_zero : ∀ᵐ t, t ∉ I → φ t = 0)
    (hψ_int : Integrable ψ volume) (hψ_nn : ∀ t, 0 ≤ ψ t)
    (hψ_cont : ContinuousOn ψ J) (hψ_pos : ∀ t ∈ J, 0 < ψ t)
    (hψ_zero : ∀ᵐ t, t ∉ J → ψ t = 0)
    (hχ_int : Integrable χ volume) (hχ_nn : ∀ t, 0 ≤ χ t)
    (hχ_cont : ContinuousOn χ ((fun p : ℝ × ℝ => (1 - θ) * p.1 + θ * p.2) '' (I ×ˢ J)))
    (hineq : ∀ x ∈ I, ∀ y ∈ J, φ x ^ (1 - θ) * ψ y ^ θ ≤ χ ((1 - θ) * x + θ * y)) :
    (∫ t, φ t) ^ (1 - θ) * (∫ t, ψ t) ^ θ ≤ ∫ t, χ t := by
  set A := ∫ t, φ t
  set B := ∫ t, ψ t
  have hApos : 0 < A := by
    obtain ⟨x₀, hx₀⟩ := hI_ne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open x₀ hx₀
    have hsub : Ioo (x₀ - ε) (x₀ + ε) ⊆ Function.support φ := fun t ht =>
      (hφ_pos t (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))).ne'
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hφ_nn hφ_int).mpr (by
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
        (measure_mono hsub))
  have hBpos : 0 < B := by
    obtain ⟨y₀, hy₀⟩ := hJ_ne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open y₀ hy₀
    have hsub : Ioo (y₀ - ε) (y₀ + ε) ⊆ Function.support ψ := fun t ht =>
      (hψ_pos t (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))).ne'
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hψ_nn hψ_int).mpr (by
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
        (measure_mono hsub))
  obtain ⟨hQ_mem, _, hQ_strict, hQ_cont, hQ_deriv⟩ := openQuantile_spec
    hI_open hI_conv hI_ne hφ_int hφ_nn hφ_cont hφ_pos hφ_zero rfl hApos
  obtain ⟨hR_mem, _, hR_strict, hR_cont, hR_deriv⟩ := openQuantile_spec
    hJ_open hJ_conv hJ_ne hψ_int hψ_nn hψ_cont hψ_pos hψ_zero rfl hBpos
  set Q := openQuantile φ A I
  set R := openQuantile ψ B J
  set w : ℝ → ℝ := fun u => (1 - θ) * Q u + θ * R u
  set w' : ℝ → ℝ := fun u => (1 - θ) * (A / φ (Q u)) + θ * (B / ψ (R u))
  -- For every `0 < a < b < 1`, `(b - a) * A^(1-θ) * B^θ ≤ ∫ χ`:
  have hsub_bound : ∀ a b : ℝ, 0 < a → a < b → b < 1 → (b - a) * (A ^ (1 - θ) * B ^ θ) ≤ ∫ t, χ t := by
    intro a b ha hab hb
    have hIcc_sub : Icc a b ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
    have hw_cont : ContinuousOn w (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact ((continuousOn_const.mul (hQ_cont.mono hIcc_sub)).add
        (continuousOn_const.mul (hR_cont.mono hIcc_sub)))
    have hw_deriv : ∀ u ∈ Ioo (min a b) (max a b), HasDerivWithinAt w (w' u) (Ioi u) u := by
      intro u hu
      rw [min_eq_left hab.le, max_eq_right hab.le] at hu
      have hu01 : u ∈ Ioo 0 1 := ⟨lt_trans ha hu.1, lt_trans hu.2 hb⟩
      have hd : HasDerivAt w (w' u) u :=
        ((hQ_deriv u hu01).const_mul (1 - θ)).add ((hR_deriv u hu01).const_mul θ)
      exact hd.hasDerivWithinAt
    have hw_img_sub : w '' Ioo (min a b) (max a b) ⊆
        (fun p : ℝ × ℝ => (1 - θ) * p.1 + θ * p.2) '' (I ×ˢ J) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [min_eq_left hab.le, max_eq_right hab.le] at hu
      have hu01 : u ∈ Ioo 0 1 := ⟨lt_trans ha hu.1, lt_trans hu.2 hb⟩
      exact ⟨(Q u, R u), ⟨(hQ_mem u hu01).1, (hR_mem u hu01).1⟩, rfl⟩
    have hχ_cont_img : ContinuousOn χ (w '' Ioo (min a b) (max a b)) :=
      hχ_cont.mono hw_img_sub
    have hcomp_cont : ContinuousOn (fun u => (χ ∘ w) u * w' u) (Icc a b) := by
      have hw_img_Icc : w '' Icc a b ⊆
          (fun p : ℝ × ℝ => (1 - θ) * p.1 + θ * p.2) '' (I ×ˢ J) := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(Q u, R u), ⟨(hQ_mem u (hIcc_sub hu)).1, (hR_mem u (hIcc_sub hu)).1⟩, rfl⟩
      have h1 : ContinuousOn (χ ∘ w) (Icc a b) :=
        (hχ_cont.mono hw_img_Icc).comp (by rwa [Set.uIcc_of_le hab.le] at hw_cont) (mapsTo_image w _)
      have hφQ_cont : ContinuousOn (fun u => φ (Q u)) (Icc a b) :=
        hφ_cont.comp (hQ_cont.mono hIcc_sub) fun u hu => (hQ_mem u (hIcc_sub hu)).1
      have hψR_cont : ContinuousOn (fun u => ψ (R u)) (Icc a b) :=
        hψ_cont.comp (hR_cont.mono hIcc_sub) fun u hu => (hR_mem u (hIcc_sub hu)).1
      have h2 : ContinuousOn w' (Icc a b) :=
        (continuousOn_const.mul (continuousOn_const.div hφQ_cont fun u hu =>
          (hφ_pos _ (hQ_mem u (hIcc_sub hu)).1).ne')).add
        (continuousOn_const.mul (continuousOn_const.div hψR_cont fun u hu =>
          (hψ_pos _ (hR_mem u (hIcc_sub hu)).1).ne'))
      exact h1.mul h2
    have hcov := intervalIntegral.integral_comp_mul_deriv''' hw_cont hw_deriv hχ_cont_img
      hχ_int.integrableOn (by rw [Set.uIcc_of_le hab.le]; exact hcomp_cont.integrableOn_Icc)
    have hwa_wb : w a ≤ w b := by
      have h1 : Q a < Q b := hQ_strict ⟨ha, lt_trans hab hb⟩ ⟨lt_trans ha hab, hb⟩ hab
      have h2 : R a < R b := hR_strict ⟨ha, lt_trans hab hb⟩ ⟨lt_trans ha hab, hb⟩ hab
      dsimp only [w]; nlinarith
    have hpoint : ∀ u ∈ Icc a b, A ^ (1 - θ) * B ^ θ ≤ (χ ∘ w) u * w' u := fun u hu => by
      have hu01 := hIcc_sub hu
      have hφ_p : 0 < φ (Q u) := hφ_pos _ (hQ_mem u hu01).1
      have hψ_p : 0 < ψ (R u) := hψ_pos _ (hR_mem u hu01).1
      have hχ_ge : φ (Q u) ^ (1 - θ) * ψ (R u) ^ θ ≤ χ (w u) :=
        hineq _ (hQ_mem u hu01).1 _ (hR_mem u hu01).1
      -- Weighted AM–GM: `(A / φ(Q u))^(1-θ) * (B / ψ(R u))^θ ≤ (1-θ)*(A/φ(Q u)) + θ*(B/ψ(R u)) = w' u`
      have hamgm : (A / φ (Q u)) ^ (1 - θ) * (B / ψ (R u)) ^ θ ≤ w' u :=
        Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ0.le
          (div_pos hApos hφ_p).le (div_pos hBpos hψ_p).le (by ring)
      have hmul := mul_le_mul hχ_ge hamgm (by positivity) (hχ_nn (w u))
      have hid : (φ (Q u) ^ (1 - θ) * ψ (R u) ^ θ) * ((A / φ (Q u)) ^ (1 - θ) * (B / ψ (R u)) ^ θ) =
          A ^ (1 - θ) * B ^ θ := by
        rw [Real.div_rpow hApos.le hφ_p.le, Real.div_rpow hBpos.le hψ_p.le]
        have h1 : φ (Q u) ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hφ_p _).ne'
        have h2 : ψ (R u) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hψ_p _).ne'
        field_simp [h1, h2]
      change A ^ (1 - θ) * B ^ θ ≤ χ (w u) * w' u
      linarith
    calc (b - a) * (A ^ (1 - θ) * B ^ θ)
        = ∫ _u in a..b, (A ^ (1 - θ) * B ^ θ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ u in a..b, (χ ∘ w) u * w' u :=
          intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
            (hcomp_cont.intervalIntegrable_of_Icc hab.le) hpoint
      _ = ∫ z in w a..w b, χ z := hcov
      _ = ∫ z in Ioc (w a) (w b), χ z := intervalIntegral.integral_of_le hwa_wb
      _ ≤ ∫ z, χ z := setIntegral_le_integral hχ_int (Eventually.of_forall hχ_nn)
  -- Let `a → 0⁺`, `b → 1⁻` (by contradiction):
  by_contra hlt
  push Not at hlt
  set M := A ^ (1 - θ) * B ^ θ
  have hMpos : 0 < M := mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
  set ε := min (1 / 4) ((M - ∫ t, χ t) / (4 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le2 : ε ≤ (M - ∫ t, χ t) / (4 * M) := min_le_right _ _
  have hbound := hsub_bound ε (1 - ε) hε_pos (by linarith) (by linarith)
  have h2εM : 2 * ε * M ≤ (M - ∫ t, χ t) / 2 := by
    have := mul_le_mul_of_nonneg_right hε_le2 (by positivity : (0 : ℝ) ≤ 2 * M)
    have hrhs : (M - ∫ t, χ t) / (4 * M) * (2 * M) = (M - ∫ t, χ t) / 2 := by
      field_simp [hMpos.ne']; ring
    linarith
  linarith

/-- Helper: the interior of a convex subset `S` of `ℝ` has `S \ interior S` of measure zero
(at most 2 endpoints). -/
lemma convex_diff_interior_measure_zero {S : Set ℝ} (hS : Convex ℝ S) :
    ∀ᵐ t : ℝ, t ∉ interior S → t ∉ S := by
  -- For any convex `S ⊆ ℝ`, `S \ interior S` has at most 2 points (hence countable, measure 0):
  have hcnt : (S \ interior S).Countable := by
    refine Set.Countable.mono ?_ ((Set.countable_singleton (sInf S)).union (Set.countable_singleton (sSup S)))
    intro x ⟨hxS, hxnot⟩
    by_contra hne
    simp only [mem_union, mem_singleton_iff, not_or] at hne
    -- Since `x ∈ S` and `x ≠ sInf S`, there exists `a ∈ S` with `a < x` (if bounded below, `sInf S < x`;
    -- if unbounded below, there is `a ∈ S` with `a < x`):
    have hexL : ∃ a ∈ S, a < x := by
      by_cases hbb : BddBelow S
      · have hle : sInf S ≤ x := csInf_le hbb hxS
        have hlt : sInf S < x := lt_of_le_of_ne hle (Ne.symm hne.1)
        exact exists_lt_of_csInf_lt ⟨x, hxS⟩ hlt
      · rw [bddBelow_def] at hbb; push Not at hbb
        exact hbb x
    have hexR : ∃ b ∈ S, x < b := by
      by_cases hba : BddAbove S
      · have hle : x ≤ sSup S := le_csSup hba hxS
        have hlt : x < sSup S := lt_of_le_of_ne hle hne.2
        exact exists_lt_of_lt_csSup ⟨x, hxS⟩ hlt
      · rw [bddAbove_def] at hba; push Not at hba
        exact hba x
    obtain ⟨a, haS, hax⟩ := hexL
    obtain ⟨b, hbS, hxb⟩ := hexR
    have hIoo : Ioo a b ⊆ S := fun y hy => hS.ordConnected.out haS hbS ⟨hy.1.le, hy.2.le⟩
    exact hxnot (mem_interior.mpr ⟨Ioo a b, hIoo, isOpen_Ioo, ⟨hax, hxb⟩⟩)
  have hmeas0 : volume (S \ interior S) = 0 := hcnt.measure_zero volume
  have hae : ∀ᵐ t : ℝ, t ∉ S \ interior S := by
    rw [ae_iff]
    convert hmeas0 using 2
    ext t; simp
  filter_upwards [hae] with t ht hnot htS
  exact ht ⟨htS, hnot⟩

/-- **Lemma 1(ii) — Prékopa's theorem for 1D log-concave densities (convolution):**
if `f` and `g` are log-concave densities on `ℝ`, then `f * g` is log-concave. -/
theorem logConcave_conv {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    LogConcaveLineDensity (Bridge.convDensity f g) := by
  have hpdf_conv : ∀ z : ℝ, pdf1 (Bridge.convDensity f g) z = ∫ y : ℝ, pdf1 f y * pdf1 g (z - y) := by
    intro z
    rw [← Bridge.integral_fin1_eq (fun y : ℝ => pdf1 f y * pdf1 g (z - y))]
    change (∫ y : Fin 1 → ℝ, f.pdf y * g.pdf ((fun _ => z) - y)) =
      ∫ y : Fin 1 → ℝ, pdf1 f (y 0) * pdf1 g (z - y 0)
    congr 1; funext x
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.eq_zero i).symm
    have hzx : (fun _ : Fin 1 => z - x 0) = (fun _ => z) - x := by
      funext i; simp [Fin.eq_zero i]
    simp only [pdf1, hx, hzx]
  obtain ⟨κg, Cg, hκg, hCg, hbg⟩ := logConcave_exp_bound hg
  have hprod_int : ∀ z : ℝ, Integrable (fun y : ℝ => pdf1 f y * pdf1 g (z - y)) volume := fun z => by
    refine ((pdf1_integrable f).const_mul Cg).mono'
      ((pdf1_ae_meas f).mul ((pdf1_ae_meas g).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pdf1_nonneg f y) (pdf1_nonneg g (z - y))), mul_comm Cg]
    have h1 : pdf1 g (z - y) ≤ Cg := by
      calc pdf1 g (z - y) ≤ Cg * Real.exp (-κg * |z - y|) := hbg (z - y)
        _ ≤ Cg * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (z - y)])) hCg.le
        _ = Cg := mul_one Cg
    exact mul_le_mul_of_nonneg_left h1 (pdf1_nonneg f y)
  have hSf_conv : Convex ℝ {y : ℝ | 0 < pdf1 f y} := hf.1
  have hSg_conv : Convex ℝ {y : ℝ | 0 < pdf1 g y} := hg.1
  have hSf_cont : ContinuousOn (pdf1 f) (interior {y : ℝ | 0 < pdf1 f y}) :=
    logConcave_continuousOn_interior hf
  have hSg_cont : ContinuousOn (pdf1 g) (interior {y : ℝ | 0 < pdf1 g y}) :=
    logConcave_continuousOn_interior hg
  -- Key step: for `z₀, z₁` with `(f*g)(z₀) > 0`, `(f*g)(z₁) > 0`, and `θ ∈ (0, 1)`,
  -- `(f*g)(z₀)^(1-θ) * (f*g)(z₁)^θ ≤ (f*g)((1-θ)z₀ + θz₁)`.
  have hPL : ∀ z₀ z₁ θ : ℝ, 0 < pdf1 (Bridge.convDensity f g) z₀ →
      0 < pdf1 (Bridge.convDensity f g) z₁ → 0 < θ → θ < 1 →
      pdf1 (Bridge.convDensity f g) z₀ ^ (1 - θ) * pdf1 (Bridge.convDensity f g) z₁ ^ θ ≤
        pdf1 (Bridge.convDensity f g) ((1 - θ) * z₀ + θ * z₁) := by
    intro z₀ z₁ θ hz₀ hz₁ hθ0 hθ1
    set z := (1 - θ) * z₀ + θ * z₁
    set φ : ℝ → ℝ := fun y => pdf1 f y * pdf1 g (z₀ - y)
    set ψ : ℝ → ℝ := fun y => pdf1 f y * pdf1 g (z₁ - y)
    set χ : ℝ → ℝ := fun y => pdf1 f y * pdf1 g (z - y)
    set S₀ := {y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (z₀ - y)}
    set S₁ := {y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (z₁ - y)}
    set Sz := {y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (z - y)}
    set I := interior S₀
    set J := interior S₁
    have hS_conv : ∀ w : ℝ, Convex ℝ ({y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)}) := fun w => by
      refine hSf_conv.inter fun x hx y hy a b ha hb hab => ?_
      change 0 < pdf1 g (w - (a • x + b • y))
      have : w - (a • x + b • y) = a • (w - x) + b • (w - y) := by simp only [smul_eq_mul]; linear_combination -w * hab
      rw [this]; exact hSg_conv hx hy ha hb hab
    have hS₀_conv : Convex ℝ S₀ := hS_conv z₀
    have hS₁_conv : Convex ℝ S₁ := hS_conv z₁
    have hSz_conv : Convex ℝ Sz := hS_conv z
    -- Nonemptiness of `I` and `J` (since `∫ φ > 0`, `S₀` cannot be a subsingleton):
    have hne_of_pos : ∀ w : ℝ, 0 < ∫ y, pdf1 f y * pdf1 g (w - y) →
        (interior ({y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)})).Nonempty := fun w hpos => by
      set Sw := {y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)}
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Sw.Subsingleton := by
        intro x hx y hy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (x + y) / 2 ∈ interior Sw := mem_interior.mpr ⟨Ioo x y,
            fun t ht => (hS_conv w).ordConnected.out hx hy ⟨ht.1.le, ht.2.le⟩, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
          rw [hemp] at hmem; exact hmem
        · have hmem : (x + y) / 2 ∈ interior Sw := mem_interior.mpr ⟨Ioo y x,
            fun t ht => (hS_conv w).ordConnected.out hy hx ⟨ht.1.le, ht.2.le⟩, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
          rw [hemp] at hmem; exact hmem
      have hzero : ∀ᵐ y : ℝ, pdf1 f y * pdf1 g (w - y) = 0 := by
        have hae : ∀ᵐ y : ℝ, y ∉ Sw := by rw [ae_iff]; simpa using hsub.countable.measure_zero volume
        filter_upwards [hae] with y hy
        by_contra hne
        have hpos_p : 0 < pdf1 f y * pdf1 g (w - y) :=
          lt_of_le_of_ne (mul_nonneg (pdf1_nonneg f y) (pdf1_nonneg g (w - y))) (Ne.symm hne)
        have hf_p : 0 < pdf1 f y := by
          by_contra hle; have h0 : pdf1 f y = 0 := le_antisymm (not_lt.mp hle) (pdf1_nonneg f y)
          rw [h0, zero_mul] at hpos_p; exact lt_irrefl _ hpos_p
        have hg_p : 0 < pdf1 g (w - y) := by
          by_contra hle; have h0 : pdf1 g (w - y) = 0 := le_antisymm (not_lt.mp hle) (pdf1_nonneg g (w - y))
          rw [h0, mul_zero] at hpos_p; exact lt_irrefl _ hpos_p
        exact hy ⟨hf_p, hg_p⟩
      rw [integral_eq_zero_of_ae hzero] at hpos
      exact lt_irrefl 0 hpos
    have hI_ne : I.Nonempty := hne_of_pos z₀ (hpdf_conv z₀ ▸ hz₀)
    have hJ_ne : J.Nonempty := hne_of_pos z₁ (hpdf_conv z₁ ▸ hz₁)
    -- Continuity of `y ↦ pdf1 f y * pdf1 g (w - y)` on `interior Sw`:
    have hcont_on : ∀ w : ℝ, ContinuousOn (fun y => pdf1 f y * pdf1 g (w - y))
        (interior ({y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)})) := fun w => by
      have hsub1 : interior ({y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)}) ⊆
          interior {y : ℝ | 0 < pdf1 f y} := interior_mono inter_subset_left
      have hsub2 : (fun y => w - y) '' interior ({y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)}) ⊆
          interior {y : ℝ | 0 < pdf1 g y} := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y ∈ interior {y : ℝ | 0 < pdf1 g (w - y)} := interior_mono inter_subset_right hy
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy'
        refine mem_interior.mpr ⟨Metric.ball (w - y) ε, fun t ht => ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
        have hmem : w - t ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
          have : w - t - y = -(t - (w - y)) := by ring
          rw [this, abs_neg]; exact ht
        have := interior_subset (hball hmem)
        simpa [sub_sub_cancel] using this
      exact (hSf_cont.mono hsub1).mul
        (hSg_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hsub2 (mem_image_of_mem _ hy))
    -- `(1-θ) I + θ J ⊆ interior Sz`:
    have hcomb_sub : (fun p : ℝ × ℝ => (1 - θ) * p.1 + θ * p.2) '' (I ×ˢ J) ⊆ interior Sz := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      set r := min ε₁ ε₂
      have hr : 0 < r := lt_min hε₁ hε₂
      refine mem_interior.mpr ⟨Metric.ball ((1 - θ) * x + θ * y) r, fun t ht => ?_,
        Metric.isOpen_ball, Metric.mem_ball_self hr⟩
      set δ := t - ((1 - θ) * x + θ * y)
      have hδ : |δ| < r := by rwa [Metric.mem_ball, Real.dist_eq] at ht
      have hx' : x + δ ∈ S₀ := interior_subset (hb₁ (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact lt_of_lt_of_le hδ (min_le_left _ _)))
      have hy' : y + δ ∈ S₁ := interior_subset (hb₂ (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact lt_of_lt_of_le hδ (min_le_right _ _)))
      have ht_eq : t = (1 - θ) • (x + δ) + θ • (y + δ) := by simp only [smul_eq_mul]; dsimp only [δ]; ring
      have hzt_eq : z - t = (1 - θ) • (z₀ - (x + δ)) + θ • (z₁ - (y + δ)) := by
        simp only [smul_eq_mul]; dsimp only [z, δ]; ring
      exact ⟨ht_eq ▸ hSf_conv hx'.1 hy'.1 (by linarith) hθ0.le (by ring),
        by change 0 < pdf1 g (z - t); rw [hzt_eq]; exact hSg_conv hx'.2 hy'.2 (by linarith) hθ0.le (by ring)⟩
    -- Pointwise Prékopa–Leindler hypothesis on `I ×ˢ J`:
    have hineq : ∀ x ∈ I, ∀ y ∈ J, φ x ^ (1 - θ) * ψ y ^ θ ≤ χ ((1 - θ) * x + θ * y) := by
      intro x hx y hy
      have hx' := interior_subset hx
      have hy' := interior_subset hy
      have hf_comb : pdf1 f x ^ (1 - θ) * pdf1 f y ^ θ ≤ pdf1 f ((1 - θ) * x + θ * y) := by
        have hx1 : 0 < pdf1 f x := hx'.1
        have hy1 : 0 < pdf1 f y := hy'.1
        have hlc := hf.2 hx1 hy1 (show (0 : ℝ) ≤ 1 - θ by linarith) hθ0.le (by ring)
        have hpos_c : 0 < pdf1 f ((1 - θ) * x + θ * y) :=
          hSf_conv hx1 hy1 (show (0 : ℝ) ≤ 1 - θ by linarith) hθ0.le (by ring)
        rw [Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hy1, ← Real.exp_add]
        calc Real.exp (Real.log (pdf1 f x) * (1 - θ) + Real.log (pdf1 f y) * θ)
            ≤ Real.exp (Real.log (pdf1 f ((1 - θ) * x + θ * y))) := by
              apply Real.exp_le_exp.mpr
              simp only [smul_eq_mul] at hlc
              change (1 - θ) * Real.log (pdf1 f x) + θ * Real.log (pdf1 f y) ≤
                Real.log (pdf1 f ((1 - θ) * x + θ * y)) at hlc
              linarith
          _ = pdf1 f ((1 - θ) * x + θ * y) := Real.exp_log hpos_c
      have hg_comb : pdf1 g (z₀ - x) ^ (1 - θ) * pdf1 g (z₁ - y) ^ θ ≤
          pdf1 g (z - ((1 - θ) * x + θ * y)) := by
        have hx2 : 0 < pdf1 g (z₀ - x) := hx'.2
        have hy2 : 0 < pdf1 g (z₁ - y) := hy'.2
        have hzeq : z - ((1 - θ) * x + θ * y) = (1 - θ) * (z₀ - x) + θ * (z₁ - y) := by
          dsimp only [z]; ring
        rw [hzeq]
        have hlc := hg.2 hx2 hy2 (show (0 : ℝ) ≤ 1 - θ by linarith) hθ0.le (by ring)
        have hpos_c : 0 < pdf1 g ((1 - θ) * (z₀ - x) + θ * (z₁ - y)) :=
          hSg_conv hx2 hy2 (show (0 : ℝ) ≤ 1 - θ by linarith) hθ0.le (by ring)
        rw [Real.rpow_def_of_pos hx2, Real.rpow_def_of_pos hy2, ← Real.exp_add]
        calc Real.exp (Real.log (pdf1 g (z₀ - x)) * (1 - θ) + Real.log (pdf1 g (z₁ - y)) * θ)
            ≤ Real.exp (Real.log (pdf1 g ((1 - θ) * (z₀ - x) + θ * (z₁ - y)))) := by
              apply Real.exp_le_exp.mpr
              simp only [smul_eq_mul] at hlc
              change (1 - θ) * Real.log (pdf1 g (z₀ - x)) + θ * Real.log (pdf1 g (z₁ - y)) ≤
                Real.log (pdf1 g ((1 - θ) * (z₀ - x) + θ * (z₁ - y))) at hlc
              linarith
          _ = pdf1 g ((1 - θ) * (z₀ - x) + θ * (z₁ - y)) := Real.exp_log hpos_c
      dsimp only [φ, ψ, χ]
      rw [Real.mul_rpow (pdf1_nonneg f x) (pdf1_nonneg g (z₀ - x)),
        Real.mul_rpow (pdf1_nonneg f y) (pdf1_nonneg g (z₁ - y))]
      have hrearr : (pdf1 f x ^ (1 - θ) * pdf1 g (z₀ - x) ^ (1 - θ)) *
          (pdf1 f y ^ θ * pdf1 g (z₁ - y) ^ θ) =
          (pdf1 f x ^ (1 - θ) * pdf1 f y ^ θ) *
          (pdf1 g (z₀ - x) ^ (1 - θ) * pdf1 g (z₁ - y) ^ θ) := by ring
      rw [hrearr]
      exact mul_le_mul hf_comb hg_comb (mul_nonneg (Real.rpow_nonneg (pdf1_nonneg g _) _)
        (Real.rpow_nonneg (pdf1_nonneg g _) _)) (pdf1_nonneg f _)
    have hzero_on : ∀ w : ℝ, ∀ᵐ t : ℝ, t ∉ interior ({y : ℝ | 0 < pdf1 f y} ∩ {y : ℝ | 0 < pdf1 g (w - y)}) →
        pdf1 f t * pdf1 g (w - t) = 0 := fun w => by
      filter_upwards [convex_diff_interior_measure_zero (hS_conv w)] with t ht hnot
      have hnotS := ht hnot
      by_contra hne
      have hpos_p : 0 < pdf1 f t * pdf1 g (w - t) :=
        lt_of_le_of_ne (mul_nonneg (pdf1_nonneg f t) (pdf1_nonneg g (w - t))) (Ne.symm hne)
      have hf_p : 0 < pdf1 f t := by
        by_contra hle; have h0 : pdf1 f t = 0 := le_antisymm (not_lt.mp hle) (pdf1_nonneg f t)
        rw [h0, zero_mul] at hpos_p; exact lt_irrefl _ hpos_p
      have hg_p : 0 < pdf1 g (w - t) := by
        by_contra hle; have h0 : pdf1 g (w - t) = 0 := le_antisymm (not_lt.mp hle) (pdf1_nonneg g (w - t))
        rw [h0, mul_zero] at hpos_p; exact lt_irrefl _ hpos_p
      exact hnotS ⟨hf_p, hg_p⟩
    rw [hpdf_conv z₀, hpdf_conv z₁, hpdf_conv z]
    exact prekopa_leindler_1d hθ0 hθ1 isOpen_interior hS₀_conv.interior hI_ne
      isOpen_interior hS₁_conv.interior hJ_ne
      (hprod_int z₀) (fun t => mul_nonneg (pdf1_nonneg f t) (pdf1_nonneg g (z₀ - t)))
      (hcont_on z₀) (fun t ht => mul_pos (interior_subset ht).1 (interior_subset ht).2) (hzero_on z₀)
      (hprod_int z₁) (fun t => mul_nonneg (pdf1_nonneg f t) (pdf1_nonneg g (z₁ - t)))
      (hcont_on z₁) (fun t ht => mul_pos (interior_subset ht).1 (interior_subset ht).2) (hzero_on z₁)
      (hprod_int z) (fun t => mul_nonneg (pdf1_nonneg f t) (pdf1_nonneg g (z - t)))
      ((hcont_on z).mono hcomb_sub) hineq
  -- Package as `LogConcaveLineDensity (Bridge.convDensity f g)`:
  unfold LogConcaveLineDensity
  refine ⟨fun z₀ hz₀ z₁ hz₁ a b ha hb hab => ?_, fun z₀ hz₀ z₁ hz₁ a b ha hb hab => ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hz₁
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hz₀
      · have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hle := hPL z₀ z₁ b hz₀ hz₁ hb' (by linarith)
        have hpos : 0 < pdf1 (Bridge.convDensity f g) z₀ ^ (1 - b) * pdf1 (Bridge.convDensity f g) z₁ ^ b :=
          mul_pos (Real.rpow_pos_of_pos hz₀ _) (Real.rpow_pos_of_pos hz₁ _)
        exact lt_of_lt_of_le hpos hle
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hz0' : 0 < pdf1 (Bridge.convDensity f g) z₀ := hz₀
        have hz1' : 0 < pdf1 (Bridge.convDensity f g) z₁ := hz₁
        have hle := hPL z₀ z₁ b hz0' hz1' hb' (by linarith)
        have hpos : 0 < pdf1 (Bridge.convDensity f g) z₀ ^ (1 - b) * pdf1 (Bridge.convDensity f g) z₁ ^ b :=
          mul_pos (Real.rpow_pos_of_pos hz0' _) (Real.rpow_pos_of_pos hz1' _)
        have hlog := Real.log_le_log hpos hle
        rw [Real.log_mul (Real.rpow_pos_of_pos hz0' _).ne' (Real.rpow_pos_of_pos hz1' _).ne',
          Real.log_rpow hz0', Real.log_rpow hz1'] at hlog
        simp only [smul_eq_mul]
        change (1 - b) * Real.log (pdf1 (Bridge.convDensity f g) z₀) +
          b * Real.log (pdf1 (Bridge.convDensity f g) z₁) ≤
          Real.log (pdf1 (Bridge.convDensity f g) ((1 - b) * z₀ + b * z₁))
        linarith

/-- **Lemma 1(ii) — Right tail function `t ↦ ∫_t^∞ f` is log-concave.** -/
theorem logConcave_tailFunc {f : Density 1} (hf : LogConcaveLineDensity f) :
    ConcaveOn ℝ {t : ℝ | 0 < tailFunc f t} (fun t => Real.log (tailFunc f t)) := by
  have hSf_conv : Convex ℝ {y : ℝ | 0 < pdf1 f y} := hf.1
  have hSf_cont : ContinuousOn (pdf1 f) (interior {y : ℝ | 0 < pdf1 f y}) :=
    logConcave_continuousOn_interior hf
  have hPL : ∀ t₀ t₁ θ : ℝ, 0 < tailFunc f t₀ → 0 < tailFunc f t₁ → 0 < θ → θ < 1 →
      tailFunc f t₀ ^ (1 - θ) * tailFunc f t₁ ^ θ ≤ tailFunc f ((1 - θ) * t₀ + θ * t₁) := by
    intro t₀ t₁ θ ht₀ ht₁ hθ0 hθ1
    set t := (1 - θ) * t₀ + θ * t₁
    set φ : ℝ → ℝ := (Ioi t₀).indicator (pdf1 f)
    set ψ : ℝ → ℝ := (Ioi t₁).indicator (pdf1 f)
    set χ : ℝ → ℝ := (Ioi t).indicator (pdf1 f)
    set I := interior {y : ℝ | 0 < pdf1 f y} ∩ Ioi t₀
    set J := interior {y : ℝ | 0 < pdf1 f y} ∩ Ioi t₁
    have hI_open : IsOpen I := isOpen_interior.inter isOpen_Ioi
    have hJ_open : IsOpen J := isOpen_interior.inter isOpen_Ioi
    have hI_conv : Convex ℝ I := hSf_conv.interior.inter (convex_Ioi t₀)
    have hJ_conv : Convex ℝ J := hSf_conv.interior.inter (convex_Ioi t₁)
    have hne_of_pos : ∀ s : ℝ, 0 < tailFunc f s → (interior {y : ℝ | 0 < pdf1 f y} ∩ Ioi s).Nonempty := fun s hpos => by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hzero : ∀ᵐ y : ℝ, (Ioi s).indicator (pdf1 f) y = 0 := by
        filter_upwards [convex_diff_interior_measure_zero hSf_conv] with y hy
        by_cases hys : y ∈ Ioi s
        · rw [Set.indicator_of_mem hys]
          have hnot_int : y ∉ interior {y : ℝ | 0 < pdf1 f y} := fun hmem =>
            Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hmem, hys⟩
          exact le_antisymm (not_lt.mp (hy hnot_int)) (pdf1_nonneg f y)
        · exact Set.indicator_of_notMem hys _
      have : tailFunc f s = 0 := by
        unfold tailFunc
        rw [← integral_indicator measurableSet_Ioi, integral_eq_zero_of_ae hzero]
      linarith
    have hI_ne : I.Nonempty := hne_of_pos t₀ ht₀
    have hJ_ne : J.Nonempty := hne_of_pos t₁ ht₁
    have hind_eq : ∀ s : ℝ, ∫ y, (Ioi s).indicator (pdf1 f) y = tailFunc f s := fun s =>
      integral_indicator measurableSet_Ioi
    have hind_cont : ∀ s : ℝ, ContinuousOn ((Ioi s).indicator (pdf1 f))
        (interior {y : ℝ | 0 < pdf1 f y} ∩ Ioi s) := fun s =>
      (hSf_cont.mono inter_subset_left).congr fun y hy => Set.indicator_of_mem hy.2 _
    have hind_zero : ∀ s : ℝ, ∀ᵐ y : ℝ, y ∉ (interior {y : ℝ | 0 < pdf1 f y} ∩ Ioi s) →
        (Ioi s).indicator (pdf1 f) y = 0 := fun s => by
      filter_upwards [convex_diff_interior_measure_zero hSf_conv] with y hy hnot
      by_cases hys : y ∈ Ioi s
      · rw [Set.indicator_of_mem hys]
        have hnot_int : y ∉ interior {y : ℝ | 0 < pdf1 f y} := fun h => hnot ⟨h, hys⟩
        exact le_antisymm (not_lt.mp (hy hnot_int)) (pdf1_nonneg f y)
      · exact Set.indicator_of_notMem hys _
    have hcomb_sub : (fun p : ℝ × ℝ => (1 - θ) * p.1 + θ * p.2) '' (I ×ˢ J) ⊆
        interior {y : ℝ | 0 < pdf1 f y} ∩ Ioi t := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      refine ⟨hSf_conv.interior hx.1 hy.1 (by linarith) hθ0.le (by ring), ?_⟩
      change t < (1 - θ) * x + θ * y
      have hx2 : t₀ < x := hx.2
      have hy2 : t₁ < y := hy.2
      dsimp only [t]; nlinarith
    have hineq : ∀ x ∈ I, ∀ y ∈ J, φ x ^ (1 - θ) * ψ y ^ θ ≤ χ ((1 - θ) * x + θ * y) := by
      intro x hx y hy
      have hxS : 0 < pdf1 f x := interior_subset hx.1
      have hyS : 0 < pdf1 f y := interior_subset hy.1
      have ht_mem : (1 - θ) * x + θ * y ∈ Ioi t := (hcomb_sub ⟨(x, y), ⟨hx, hy⟩, rfl⟩).2
      dsimp only [φ, ψ, χ]
      rw [Set.indicator_of_mem hx.2, Set.indicator_of_mem hy.2, Set.indicator_of_mem ht_mem]
      have hlc := hf.2 hxS hyS (show (0 : ℝ) ≤ 1 - θ by linarith) hθ0.le (by ring)
      have hpos_c : 0 < pdf1 f ((1 - θ) * x + θ * y) :=
        hSf_conv hxS hyS (show (0 : ℝ) ≤ 1 - θ by linarith) hθ0.le (by ring)
      rw [Real.rpow_def_of_pos hxS, Real.rpow_def_of_pos hyS, ← Real.exp_add]
      calc Real.exp (Real.log (pdf1 f x) * (1 - θ) + Real.log (pdf1 f y) * θ)
          ≤ Real.exp (Real.log (pdf1 f ((1 - θ) * x + θ * y))) := by
            apply Real.exp_le_exp.mpr
            simp only [smul_eq_mul] at hlc
            change (1 - θ) * Real.log (pdf1 f x) + θ * Real.log (pdf1 f y) ≤
              Real.log (pdf1 f ((1 - θ) * x + θ * y)) at hlc
            linarith
        _ = pdf1 f ((1 - θ) * x + θ * y) := Real.exp_log hpos_c
    rw [← hind_eq t₀, ← hind_eq t₁, ← hind_eq t]
    exact prekopa_leindler_1d hθ0 hθ1 hI_open hI_conv hI_ne hJ_open hJ_conv hJ_ne
      ((pdf1_integrable f).indicator measurableSet_Ioi)
      (fun y => Set.indicator_nonneg (fun _ _ => pdf1_nonneg f _) _)
      (hind_cont t₀) (fun y hy => by rw [Set.indicator_of_mem hy.2]; exact interior_subset hy.1) (hind_zero t₀)
      ((pdf1_integrable f).indicator measurableSet_Ioi)
      (fun y => Set.indicator_nonneg (fun _ _ => pdf1_nonneg f _) _)
      (hind_cont t₁) (fun y hy => by rw [Set.indicator_of_mem hy.2]; exact interior_subset hy.1) (hind_zero t₁)
      ((pdf1_integrable f).indicator measurableSet_Ioi)
      (fun y => Set.indicator_nonneg (fun _ _ => pdf1_nonneg f _) _)
      ((hind_cont t).mono hcomb_sub) hineq
  refine ⟨fun t₀ ht₀ t₁ ht₁ a b ha hb hab => ?_, fun t₀ ht₀ t₁ ht₁ a b ha hb hab => ?_⟩
  · have ht0' : 0 < tailFunc f t₀ := ht₀
    have ht1' : 0 < tailFunc f t₁ := ht₁
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using ht1'
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using ht0'
      · have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos ht0' _) (Real.rpow_pos_of_pos ht1' _))
          (hPL t₀ t₁ b ht0' ht1' hb' (by linarith))
  · have ht0' : 0 < tailFunc f t₀ := ht₀
    have ht1' : 0 < tailFunc f t₁ := ht₁
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hpos : 0 < tailFunc f t₀ ^ (1 - b) * tailFunc f t₁ ^ b :=
          mul_pos (Real.rpow_pos_of_pos ht0' _) (Real.rpow_pos_of_pos ht1' _)
        have hlog := Real.log_le_log hpos (hPL t₀ t₁ b ht0' ht1' hb' (by linarith))
        rw [Real.log_mul (Real.rpow_pos_of_pos ht0' _).ne' (Real.rpow_pos_of_pos ht1' _).ne',
          Real.log_rpow ht0', Real.log_rpow ht1'] at hlog
        simp only [smul_eq_mul]; linarith

/-- **Lemma 1(ii) — CDF `t ↦ ∫_{-∞}^t f` is log-concave.** -/
theorem logConcave_cdf {f : Density 1} (hf : LogConcaveLineDensity f) :
    ConcaveOn ℝ {t : ℝ | 0 < cdf f t} (fun t => Real.log (cdf f t)) := by
  -- Use reflection `f_ref(x) = f(-x)`: `cdf f t = tailFunc f_ref (-t)`.
  set f_ref := Bridge.scaleDensity1D f (a := -1) (by norm_num)
  have href_lc : LogConcaveLineDensity f_ref := logConcave_reflect hf
  have htail := logConcave_tailFunc href_lc
  have heq : ∀ t : ℝ, cdf f t = tailFunc f_ref (-t) := fun t => by
    unfold cdf tailFunc
    have hpdf : ∀ y : ℝ, pdf1 f_ref y = pdf1 f (-y) := fun y => by
      unfold f_ref pdf1 Bridge.scaleDensity1D; norm_num
    simp_rw [hpdf]
    have h1 : ∫ y in Ioi (-t), pdf1 f (-y) = ∫ y in Iio t, pdf1 f y := by
      have hcomp : ∫ y : ℝ, (Iio t).indicator (pdf1 f) (-y) = ∫ y : ℝ, (Iio t).indicator (pdf1 f) y :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y : ℝ => (Iio t).indicator (pdf1 f) y)
      have hpre : (fun y => (Iio t).indicator (pdf1 f) (-y)) = (Ioi (-t)).indicator (fun y => pdf1 f (-y)) := by
        funext y
        by_cases hy : -t < y
        · have hy' : -y < t := by linarith
          simp [Set.indicator_of_mem (show -y ∈ Iio t from hy'), Set.indicator_of_mem (show y ∈ Ioi (-t) from hy)]
        · have hy' : ¬ (-y < t) := by linarith
          simp [Set.indicator_of_notMem (show -y ∉ Iio t from hy'), Set.indicator_of_notMem (show y ∉ Ioi (-t) from hy)]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio, ← hpre]
      exact hcomp
    rw [h1]
    exact setIntegral_congr_set Iio_ae_eq_Iic.symm
  refine ⟨fun t₀ ht₀ t₁ ht₁ a b ha hb hab => ?_, fun t₀ ht₀ t₁ ht₁ a b ha hb hab => ?_⟩
  · change 0 < cdf f (a • t₀ + b • t₁)
    rw [heq]
    have hneg : -(a • t₀ + b • t₁) = a • (-t₀) + b • (-t₁) := by simp only [smul_eq_mul]; ring
    rw [hneg]
    exact htail.1 (show 0 < tailFunc f_ref (-t₀) by rwa [← heq])
      (show 0 < tailFunc f_ref (-t₁) by rwa [← heq]) ha hb hab
  · simp_rw [heq]
    have hneg : -(a • t₀ + b • t₁) = a • (-t₀) + b • (-t₁) := by simp only [smul_eq_mul]; ring
    rw [hneg]
    exact htail.2 (show 0 < tailFunc f_ref (-t₀) by rwa [← heq])
      (show 0 < tailFunc f_ref (-t₁) by rwa [← heq]) ha hb hab

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
