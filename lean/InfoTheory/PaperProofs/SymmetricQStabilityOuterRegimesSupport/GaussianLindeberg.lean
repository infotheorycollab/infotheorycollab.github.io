import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Standard Gaussian Moments and Fourth-Order Lindeberg Swap

Support lemmas for Propositions 1 and 2 of
`paper/symmetric-q-stability-outer-regimes/main.tex`:
- 1D standard Gaussian density `stdGaussPdf`, CDF `stdGaussCdf`, and moments through order 4,
- 2D orthogonal-invariance Gaussian convolution `gauss_conv_eq`,
- Smooth absolute value `phiDelta δ x = √(x^2 + δ^2)` with `‖phiDelta''''‖_∞ ≤ 3 δ^{-3}`,
- Dimension-free Lindeberg swap `lindeberg_swap_abs`.
-/

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

open MeasureTheory
open scoped BigOperators

/-! ### 1. Standard 1D Gaussian Density, Integrability, and Moments -/

/-- Standard 1D Gaussian probability density `φ(z) = (2π)^{-1/2} exp(-z^2/2)`. -/
noncomputable def stdGaussPdf (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)

/-- Standard 1D Gaussian CDF `Φ(w) = ∫_{-∞}^w φ(z) dz`. -/
noncomputable def stdGaussCdf (w : ℝ) : ℝ :=
  ∫ z in Set.Iic w, stdGaussPdf z

/-- `E|a + σ Z|` for `Z ~ N(0, 1)`. -/
noncomputable def gaussAbsExpect (a σ : ℝ) : ℝ :=
  ∫ z : ℝ, stdGaussPdf z * |a + σ * z|

lemma stdGaussPdf_pos (z : ℝ) : 0 < stdGaussPdf z := by
  unfold stdGaussPdf
  have hpi : 0 < 2 * Real.pi := by positivity
  positivity

lemma stdGaussPdf_nonneg (z : ℝ) : 0 ≤ stdGaussPdf z :=
  (stdGaussPdf_pos z).le

lemma stdGaussPdf_neg (z : ℝ) : stdGaussPdf (-z) = stdGaussPdf z := by
  unfold stdGaussPdf; ring_nf

lemma continuous_stdGaussPdf : Continuous stdGaussPdf := by
  unfold stdGaussPdf
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

lemma integrable_stdGaussPdf : Integrable stdGaussPdf := by
  unfold stdGaussPdf
  have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have heq : (fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z; congr 2; ring
  rw [heq]
  exact h.const_mul _

lemma integrable_stdGaussPdf_mul_abs_pow (k : ℕ) :
    Integrable (fun z : ℝ => stdGaussPdf z * |z| ^ k) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq : (fun z : ℝ => stdGaussPdf z * |z| ^ k) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) := by
    ext z
    unfold stdGaussPdf
    rw [Real.rpow_natCast]
    have hexp : -(z ^ 2) / 2 = -(1 / 2 : ℝ) * z ^ 2 := by ring
    rw [hexp]; ring
  have h2 : Integrable (fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) := by
    have hsplit : IntegrableOn (fun z : ℝ => z ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) hk
    have hpos : IntegrableOn (fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) (Set.Ioi 0) := by
      refine hsplit.congr_fun (fun z hz => ?_) measurableSet_Ioi
      rw [abs_of_pos hz]
    have hneg : IntegrableOn (fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) (Set.Iio 0) := by
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
        (f := fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
        ext z; simp [Set.mem_Ioi, Set.mem_Iio]
      rw [hpre] at hcomp
      have hfn : ((fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) ∘ Neg.neg) =
          fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
        ext z; simp [abs_neg]
      rw [hfn] at hcomp
      exact hcomp.mpr hpos
    have hunion : IntegrableOn (fun z : ℝ => |z| ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
        (Set.Iio 0 ∪ Set.Ioi 0) := hneg.union hpos
    rw [← integrableOn_univ]
    refine hunion.congr_set_ae ?_
    have hdiff : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = {0} := by
      ext z; simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        Set.mem_singleton_iff, not_or, not_lt]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
    rw [ae_eq_set]
    exact ⟨by rw [hdiff, Real.volume_singleton], by simp⟩
  rw [heq]
  exact h2.const_mul _

lemma integrable_stdGaussPdf_mul_pow (k : ℕ) :
    Integrable (fun z : ℝ => stdGaussPdf z * z ^ k) := by
  refine (integrable_stdGaussPdf_mul_abs_pow k).mono' ?_ ?_
  · exact (continuous_stdGaussPdf.mul (continuous_pow k)).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos z), abs_pow]

lemma integrable_stdGaussPdf_mul_of_linear_growth {h : ℝ → ℝ} (hcont : Continuous h)
    {C : ℝ} (hC : 0 ≤ C) (hgrow : ∀ x, |h x| ≤ C * (1 + |x|)) (a σ : ℝ) :
    Integrable (fun z : ℝ => stdGaussPdf z * h (a + σ * z)) := by
  have hdom : Integrable (fun z : ℝ =>
      (C * (1 + |a|)) * stdGaussPdf z + (C * |σ|) * (stdGaussPdf z * |z| ^ 1)) :=
    (integrable_stdGaussPdf.const_mul _).add ((integrable_stdGaussPdf_mul_abs_pow 1).const_mul _)
  refine hdom.mono' ?_ ?_
  · exact (continuous_stdGaussPdf.mul (hcont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos z), pow_one]
    have h1 : |h (a + σ * z)| ≤ C * (1 + |a| + |σ| * |z|) := by
      have htri : |a + σ * z| ≤ |a| + |σ| * |z| := by
        calc |a + σ * z| ≤ |a| + |σ * z| := abs_add_le a (σ * z)
          _ = |a| + |σ| * |z| := by rw [abs_mul]
      have := hgrow (a + σ * z)
      nlinarith
    have hpos := stdGaussPdf_nonneg z
    nlinarith

lemma integral_stdGaussPdf : ∫ z : ℝ, stdGaussPdf z = 1 := by
  unfold stdGaussPdf
  rw [integral_const_mul]
  have heq : (fun z : ℝ => Real.exp (-(z ^ 2) / 2)) = fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z; congr 1; ring
  rw [heq, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact inv_mul_cancel₀ hne

lemma integrable_stdGaussPdf_mul_abs : Integrable (fun z : ℝ => stdGaussPdf z * |z|) := by
  simpa using integrable_stdGaussPdf_mul_abs_pow 1

lemma integrable_stdGaussPdf_mul_id : Integrable (fun z : ℝ => stdGaussPdf z * z) := by
  simpa using integrable_stdGaussPdf_mul_pow 1

lemma integral_comp_affine (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x : ℝ, f (a * x + b) = |a|⁻¹ * ∫ y : ℝ, f y := by
  have h1 := Measure.integral_comp_mul_left (fun y => f (y + b)) a
  rw [smul_eq_mul, integral_add_right_eq_self, abs_inv] at h1
  exact h1

lemma integral_stdGaussPdf_mul_odd {g : ℝ → ℝ} (hodd : ∀ z, g (-z) = -g z) :
    ∫ z : ℝ, stdGaussPdf z * g z = 0 := by
  have h := integral_comp_affine (fun z : ℝ => stdGaussPdf z * g z) (-1) 0
  simp only [neg_one_mul, add_zero, abs_neg, abs_one, inv_one, one_mul] at h
  have hrew : (fun z : ℝ => stdGaussPdf (-z) * g (-z)) = fun z : ℝ => -(stdGaussPdf z * g z) := by
    ext z; rw [stdGaussPdf_neg, hodd]; ring
  rw [hrew, integral_neg] at h
  linarith

lemma integral_stdGaussPdf_mul_id : ∫ z : ℝ, stdGaussPdf z * z = 0 :=
  integral_stdGaussPdf_mul_odd (fun z => rfl)

lemma integral_stdGaussPdf_mul_cube : ∫ z : ℝ, stdGaussPdf z * z ^ 3 = 0 :=
  integral_stdGaussPdf_mul_odd (fun z => by ring)

lemma tendsto_pow_mul_exp_neg_half_sq_atTop (k : ℕ) :
    Filter.Tendsto (fun z : ℝ => z ^ k * Real.exp (-(z ^ 2) / 2)) Filter.atTop (nhds 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num) (k : ℝ)).tendsto_div_nhds_zero
  have hexp0 : Filter.Tendsto (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hmul : Filter.Tendsto (fun z : ℝ =>
      (z ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) / Real.exp (-(1 / 2 : ℝ) * z)) * Real.exp (-(1 / 2 : ℝ) * z))
      Filter.atTop (nhds (0 * 0)) := h.mul hexp0
  simp only [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', Real.rpow_natCast]
  congr 2; ring

private lemma tendsto_pow_mul_exp_neg_half_sq_atBot (k : ℕ) :
    Filter.Tendsto (fun z : ℝ => z ^ k * Real.exp (-(z ^ 2) / 2)) Filter.atBot (nhds 0) := by
  have h := (tendsto_pow_mul_exp_neg_half_sq_atTop k).comp Filter.tendsto_neg_atBot_atTop
  have h1 : Filter.Tendsto (fun z : ℝ => (-1 : ℝ) ^ k * ((-z) ^ k * Real.exp (-((-z) ^ 2) / 2)))
      Filter.atBot (nhds ((-1 : ℝ) ^ k * 0)) := h.const_mul _
  simp only [mul_zero] at h1
  refine h1.congr (fun z => ?_)
  have hpow : (-1 : ℝ) ^ k * (-z) ^ k = z ^ k := by rw [← mul_pow]; simp
  have hsq : (-z) ^ 2 = z ^ 2 := neg_sq z
  rw [hsq, ← mul_assoc, hpow]

lemma integral_stdGaussPdf_mul_sq : ∫ z : ℝ, stdGaussPdf z * z ^ 2 = 1 := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun t : ℝ => -t * Real.exp (-(t ^ 2) / 2))
      ((z ^ 2 - 1) * Real.exp (-(z ^ 2) / 2)) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) z := (hasDerivAt_id z).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
        (Real.exp (-(z ^ 2) / 2) * (-z)) z := by
      have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-z) z := by
        have := ((hasDerivAt_pow 2 z).neg).div_const 2
        convert this using 1; ring
      exact hpoly.exp
    convert h1.mul h2 using 1; ring
  have hint : Integrable (fun z : ℝ => (z ^ 2 - 1) * Real.exp (-(z ^ 2) / 2)) := by
    have h2 : Integrable (fun z : ℝ => stdGaussPdf z * z ^ 2) := integrable_stdGaussPdf_mul_pow 2
    have h0 : Integrable stdGaussPdf := integrable_stdGaussPdf
    have hcomb := (h2.sub h0).const_mul (Real.sqrt (2 * Real.pi))
    refine hcomb.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]
    unfold stdGaussPdf
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have htop : Filter.Tendsto (fun t : ℝ => -t * Real.exp (-(t ^ 2) / 2)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_mul_exp_neg_half_sq_atTop 1).neg
    simpa using h.congr (fun t => by ring)
  have hbot : Filter.Tendsto (fun t : ℝ => -t * Real.exp (-(t ^ 2) / 2)) Filter.atBot (nhds 0) := by
    have h := (tendsto_pow_mul_exp_neg_half_sq_atBot 1).neg
    simpa using h.congr (fun t => by ring)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self] at hftc
  have hmul : ∫ z : ℝ, (stdGaussPdf z * z ^ 2 - stdGaussPdf z) = 0 := by
    have heq : (fun z : ℝ => stdGaussPdf z * z ^ 2 - stdGaussPdf z) =
        fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * ((z ^ 2 - 1) * Real.exp (-(z ^ 2) / 2)) := by
      ext z; unfold stdGaussPdf; ring
    rw [heq, integral_const_mul, hftc, mul_zero]
  rw [integral_sub (integrable_stdGaussPdf_mul_pow 2) integrable_stdGaussPdf, integral_stdGaussPdf] at hmul
  linarith

lemma integral_stdGaussPdf_mul_pow_four : ∫ z : ℝ, stdGaussPdf z * z ^ 4 = 3 := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun t : ℝ => -(t ^ 3 + 3 * t) * Real.exp (-(t ^ 2) / 2))
      ((z ^ 4 - 3) * Real.exp (-(z ^ 2) / 2)) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 3 + 3 * t)) (-(3 * z ^ 2 + 3)) z := by
      have ha := hasDerivAt_pow 3 z
      have hb : HasDerivAt (fun t : ℝ => 3 * t) 3 z := by simpa using (hasDerivAt_id' z).const_mul 3
      convert (ha.add hb).fun_neg using 1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
        (Real.exp (-(z ^ 2) / 2) * (-z)) z := by
      have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-z) z := by
        have := ((hasDerivAt_pow 2 z).neg).div_const 2
        convert this using 1; ring
      exact hpoly.exp
    convert h1.mul h2 using 1; ring
  have hint : Integrable (fun z : ℝ => (z ^ 4 - 3) * Real.exp (-(z ^ 2) / 2)) := by
    have h4 : Integrable (fun z : ℝ => stdGaussPdf z * z ^ 4) := integrable_stdGaussPdf_mul_pow 4
    have h0 : Integrable stdGaussPdf := integrable_stdGaussPdf
    have hcomb := (h4.sub (h0.const_mul 3)).const_mul (Real.sqrt (2 * Real.pi))
    refine hcomb.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]
    unfold stdGaussPdf
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have htop : Filter.Tendsto (fun t : ℝ => -(t ^ 3 + 3 * t) * Real.exp (-(t ^ 2) / 2)) Filter.atTop (nhds 0) := by
    have h3 := (tendsto_pow_mul_exp_neg_half_sq_atTop 3).neg
    have h1 := ((tendsto_pow_mul_exp_neg_half_sq_atTop 1).const_mul 3).neg
    have hsum := h3.add h1
    simp only [neg_zero, mul_zero, add_zero] at hsum
    exact hsum.congr (fun t => by ring)
  have hbot : Filter.Tendsto (fun t : ℝ => -(t ^ 3 + 3 * t) * Real.exp (-(t ^ 2) / 2)) Filter.atBot (nhds 0) := by
    have h3 := (tendsto_pow_mul_exp_neg_half_sq_atBot 3).neg
    have h1 := ((tendsto_pow_mul_exp_neg_half_sq_atBot 1).const_mul 3).neg
    have hsum := h3.add h1
    simp only [neg_zero, mul_zero, add_zero] at hsum
    exact hsum.congr (fun t => by ring)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self] at hftc
  have hmul : ∫ z : ℝ, (stdGaussPdf z * z ^ 4 - 3 * stdGaussPdf z) = 0 := by
    have heq : (fun z : ℝ => stdGaussPdf z * z ^ 4 - 3 * stdGaussPdf z) =
        fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * ((z ^ 4 - 3) * Real.exp (-(z ^ 2) / 2)) := by
      ext z; unfold stdGaussPdf; ring
    rw [heq, integral_const_mul, hftc, mul_zero]
  rw [integral_sub (integrable_stdGaussPdf_mul_pow 4) (integrable_stdGaussPdf.const_mul 3),
    integral_const_mul, integral_stdGaussPdf] at hmul
  linarith

lemma integral_stdGaussPdf_mul_abs : ∫ z : ℝ, stdGaussPdf z * |z| = mu := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2))
      (z * Real.exp (-(z ^ 2) / 2)) z := by
    intro z
    have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-z) z := by
      have := ((hasDerivAt_pow 2 z).neg).div_const 2
      convert this using 1; ring
    convert hpoly.exp.neg using 1; ring
  have hint_pos : IntegrableOn (fun z : ℝ => z * Real.exp (-(z ^ 2) / 2)) (Set.Ioi 0) := by
    have h1 := (integrable_stdGaussPdf_mul_pow 1).const_mul (Real.sqrt (2 * Real.pi))
    refine h1.integrableOn.congr_fun (fun z _ => ?_) measurableSet_Ioi
    unfold stdGaussPdf
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have htop : Filter.Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_mul_exp_neg_half_sq_atTop 0).neg
    simpa using h.congr (fun t => by ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun z _ => hderiv z) hint_pos htop
  simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, sub_neg_eq_add, zero_add] at hftc
  have hIoi : ∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z * |z| = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have heq : Set.EqOn (fun z : ℝ => stdGaussPdf z * |z|)
        (fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (z * Real.exp (-(z ^ 2) / 2))) (Set.Ioi 0) := by
      intro z hz; dsimp only; unfold stdGaussPdf; rw [abs_of_pos (Set.mem_Ioi.mp hz)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hftc, mul_one]
  have hIio : ∫ z in Set.Iio (0 : ℝ), stdGaussPdf z * |z| = ∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z * |z| := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext z; simp [Set.mem_Ioi, Set.mem_Iio]
    have h := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun z : ℝ => stdGaussPdf z * |z|) (Set.Ioi 0)
    rw [hpre] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Iio (fun z _ => ?_)
    rw [stdGaussPdf_neg, abs_neg]
  have huniv : ∫ z : ℝ, stdGaussPdf z * |z| =
      (∫ z in Set.Iio (0 : ℝ), stdGaussPdf z * |z|) + (∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z * |z|) := by
    have hint := integrable_stdGaussPdf_mul_abs_pow 1
    simp only [pow_one] at hint
    rw [← setIntegral_univ, ← setIntegral_union (Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [Set.mem_Iio.mp hz1, Set.mem_Ioi.mp hz2])
      measurableSet_Ioi hint.integrableOn hint.integrableOn]
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    constructor
    · have : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = {0} := by
        ext z; simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff, not_or, not_lt]
        exact ⟨fun h => le_antisymm h.2 h.1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
      rw [this, Real.volume_singleton]
    · simp
  rw [huniv, hIio, hIoi]
  unfold mu
  rw [← two_mul, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [h2, hpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma gaussAbsExpect_zero_sigma (a : ℝ) : gaussAbsExpect a 0 = |a| := by
  unfold gaussAbsExpect
  simp only [zero_mul, add_zero, integral_mul_const, integral_stdGaussPdf, one_mul]

lemma gaussAbsExpect_abs_sub_le (a₁ σ₁ a₂ σ₂ : ℝ) :
    |gaussAbsExpect a₁ σ₁ - gaussAbsExpect a₂ σ₂| ≤ |a₁ - a₂| + mu * |σ₁ - σ₂| := by
  unfold gaussAbsExpect
  have hi1 := integrable_stdGaussPdf_mul_of_linear_growth continuous_abs (C := 1) (by norm_num)
    (fun x => by rw [abs_abs]; linarith) a₁ σ₁
  have hi2 := integrable_stdGaussPdf_mul_of_linear_growth continuous_abs (C := 1) (by norm_num)
    (fun x => by rw [abs_abs]; linarith) a₂ σ₂
  rw [← integral_sub hi1 hi2]
  have hdom : Integrable (fun z : ℝ => |a₁ - a₂| * stdGaussPdf z + |σ₁ - σ₂| * (stdGaussPdf z * |z|)) :=
    (integrable_stdGaussPdf.const_mul _).add (integrable_stdGaussPdf_mul_abs.const_mul _)
  calc |∫ z : ℝ, (stdGaussPdf z * |a₁ + σ₁ * z| - stdGaussPdf z * |a₂ + σ₂ * z|)|
      ≤ ∫ z : ℝ, abs (stdGaussPdf z * |a₁ + σ₁ * z| - stdGaussPdf z * |a₂ + σ₂ * z|) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, (|a₁ - a₂| * stdGaussPdf z + |σ₁ - σ₂| * (stdGaussPdf z * |z|)) := by
        refine integral_mono (hi1.sub hi2).abs hdom (fun z => ?_)
        rw [← mul_sub, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
        have htri : abs (|a₁ + σ₁ * z| - |a₂ + σ₂ * z|) ≤ |a₁ - a₂| + |σ₁ - σ₂| * |z| := by
          calc abs (|a₁ + σ₁ * z| - |a₂ + σ₂ * z|)
              ≤ |(a₁ + σ₁ * z) - (a₂ + σ₂ * z)| := abs_abs_sub_abs_le _ _
            _ = |(a₁ - a₂) + (σ₁ - σ₂) * z| := by congr 1; ring
            _ ≤ |a₁ - a₂| + |(σ₁ - σ₂) * z| := abs_add_le _ _
            _ = |a₁ - a₂| + |σ₁ - σ₂| * |z| := by rw [abs_mul]
        have hpos := stdGaussPdf_nonneg z
        nlinarith
    _ = |a₁ - a₂| * (∫ z : ℝ, stdGaussPdf z) + |σ₁ - σ₂| * (∫ z : ℝ, stdGaussPdf z * |z|) := by
        rw [integral_add (integrable_stdGaussPdf.const_mul _) (integrable_stdGaussPdf_mul_abs.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = |a₁ - a₂| + mu * |σ₁ - σ₂| := by
        rw [integral_stdGaussPdf, integral_stdGaussPdf_mul_abs]; ring

lemma continuous_gaussAbsExpect : Continuous (fun p : ℝ × ℝ => gaussAbsExpect p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (1 + mu), by unfold mu; positivity, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have hd1 : |q.1 - p.1| < ε / (1 + mu) := by
    have := (Prod.dist_eq (x := q) (y := p)).symm
    have h1 : dist q.1 p.1 ≤ dist q p := le_max_left _ _
    rw [Real.dist_eq] at h1; linarith
  have hd2 : |q.2 - p.2| < ε / (1 + mu) := by
    have h2 : dist q.2 p.2 ≤ dist q p := le_max_right _ _
    rw [Real.dist_eq] at h2; linarith
  have hmu_pos : 0 < mu := by unfold mu; positivity
  calc |gaussAbsExpect q.1 q.2 - gaussAbsExpect p.1 p.2|
      ≤ |q.1 - p.1| + mu * |q.2 - p.2| := gaussAbsExpect_abs_sub_le q.1 q.2 p.1 p.2
    _ < ε / (1 + mu) + mu * (ε / (1 + mu)) := by nlinarith
    _ = ε := by field_simp [show 1 + mu ≠ 0 by linarith]

/-- Exact formula `E|w + Z| = w (2 Φ(w) - 1) + 2 φ(w)` for `w ∈ ℝ`. -/
lemma gaussAbsExpect_one (w : ℝ) :
    gaussAbsExpect w 1 = w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w := by
  unfold gaussAbsExpect stdGaussCdf
  have hint : Integrable (fun z : ℝ => stdGaussPdf z * |w + 1 * z|) :=
    integrable_stdGaussPdf_mul_of_linear_growth continuous_abs (C := 1) (by norm_num)
      (fun x => by rw [abs_abs]; linarith) w 1
  have hsplit : ∫ z : ℝ, stdGaussPdf z * |w + 1 * z| =
      (∫ z in Set.Iic (-w), stdGaussPdf z * |w + 1 * z|) +
      (∫ z in Set.Ioi (-w), stdGaussPdf z * |w + 1 * z|) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := -w),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hleft : ∫ z in Set.Iic (-w), stdGaussPdf z * |w + 1 * z| =
      -w * (∫ z in Set.Iic (-w), stdGaussPdf z) - ∫ z in Set.Iic (-w), stdGaussPdf z * z := by
    have heq : Set.EqOn (fun z : ℝ => stdGaussPdf z * |w + 1 * z|)
        (fun z : ℝ => (-w) * stdGaussPdf z - stdGaussPdf z * z) (Set.Iic (-w)) := by
      intro z hz; dsimp only
      have hle : w + 1 * z ≤ 0 := by linarith [Set.mem_Iic.mp hz]
      rw [abs_of_nonpos hle]; ring
    rw [setIntegral_congr_fun measurableSet_Iic heq,
      integral_sub (integrable_stdGaussPdf.const_mul (-w)).integrableOn integrable_stdGaussPdf_mul_id.integrableOn,
      integral_const_mul]
  have hright : ∫ z in Set.Ioi (-w), stdGaussPdf z * |w + 1 * z| =
      w * (∫ z in Set.Ioi (-w), stdGaussPdf z) + ∫ z in Set.Ioi (-w), stdGaussPdf z * z := by
    have heq : Set.EqOn (fun z : ℝ => stdGaussPdf z * |w + 1 * z|)
        (fun z : ℝ => w * stdGaussPdf z + stdGaussPdf z * z) (Set.Ioi (-w)) := by
      intro z hz; dsimp only
      have hge : 0 ≤ w + 1 * z := by linarith [Set.mem_Ioi.mp hz]
      rw [abs_of_nonneg hge]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add (integrable_stdGaussPdf.const_mul w).integrableOn integrable_stdGaussPdf_mul_id.integrableOn,
      integral_const_mul]
  -- Evaluate `∫_{Ioi (-w)} stdGaussPdf z * z = stdGaussPdf (-w) = stdGaussPdf w`
  have htail : ∫ z in Set.Ioi (-w), stdGaussPdf z * z = stdGaussPdf w := by
    have hderiv : ∀ z : ℝ, HasDerivAt (fun t : ℝ => -stdGaussPdf t) (stdGaussPdf z * z) z := by
      intro z
      unfold stdGaussPdf
      have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-z) z := by
        have := ((hasDerivAt_pow 2 z).neg).div_const 2
        convert this using 1; ring
      convert (hpoly.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg using 1; ring
    have htop : Filter.Tendsto (fun t : ℝ => -stdGaussPdf t) Filter.atTop (nhds 0) := by
      have h := ((tendsto_pow_mul_exp_neg_half_sq_atTop 0).const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
      simp only [mul_zero, neg_zero] at h
      exact h.congr (fun t => by unfold stdGaussPdf; simp)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv (-w)).continuousAt.continuousWithinAt
      (fun z _ => hderiv z) integrable_stdGaussPdf_mul_id.integrableOn htop
    rw [sub_neg_eq_add, zero_add, stdGaussPdf_neg] at hftc
    exact hftc
  have hhead : ∫ z in Set.Iic (-w), stdGaussPdf z * z = -stdGaussPdf w := by
    have htot := integral_stdGaussPdf_mul_id
    have hsum : (∫ z in Set.Iic (-w), stdGaussPdf z * z) + (∫ z in Set.Ioi (-w), stdGaussPdf z * z) = 0 := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_stdGaussPdf_mul_id.integrableOn integrable_stdGaussPdf_mul_id.integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ, htot]
    linarith
  -- Symmetry: `∫_{Ioi (-w)} φ = ∫_{Iic w} φ` and `∫_{Iic (-w)} φ = 1 - ∫_{Iic w} φ`
  have hcdf_sym : ∫ z in Set.Ioi (-w), stdGaussPdf z = ∫ z in Set.Iic w, stdGaussPdf z := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ici (-w) = Set.Iic w := by ext z; simp [Set.mem_Iic]
    have h := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding stdGaussPdf (Set.Ici (-w))
    rw [hpre] at h
    have hcongr : ∫ z in Set.Iic w, stdGaussPdf (-z) = ∫ z in Set.Iic w, stdGaussPdf z :=
      setIntegral_congr_fun measurableSet_Iic (fun z _ => stdGaussPdf_neg z)
    rw [hcongr, integral_Ici_eq_integral_Ioi] at h
    exact h.symm
  have hcdf_comp : (∫ z in Set.Iic (-w), stdGaussPdf z) + (∫ z in Set.Ioi (-w), stdGaussPdf z) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ, integral_stdGaussPdf]
  rw [hsplit, hleft, hright, htail, hhead, hcdf_sym]
  rw [hcdf_sym] at hcdf_comp
  have h1 : ∫ z in Set.Iic (-w), stdGaussPdf z = 1 - ∫ z in Set.Iic w, stdGaussPdf z := by linarith
  rw [h1]; ring

/-! ### 2. 2D Gaussian Convolution (`s₁ Z₁ + s₂ Z₂ ≍ √(s₁² + s₂²) Z`) -/

/-- Convolution of two independent 1D standard Gaussians via planar orthogonal rotation. -/
lemma gauss_conv_eq {h : ℝ → ℝ} (hcont : Continuous h) {C : ℝ} (hC : 0 ≤ C)
    (hgrow : ∀ x, |h x| ≤ C * (1 + |x|)) (a s₁ s₂ : ℝ) :
    (∫ z₁ : ℝ, stdGaussPdf z₁ * (∫ z₂ : ℝ, stdGaussPdf z₂ * h (a + s₁ * z₁ + s₂ * z₂))) =
    ∫ z : ℝ, stdGaussPdf z * h (a + Real.sqrt (s₁ ^ 2 + s₂ ^ 2) * z) := by
  by_cases hs1 : s₁ = 0
  · subst hs1
    simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
      integral_mul_const, integral_stdGaussPdf, one_mul]
    rcases le_or_gt 0 s₂ with h2 | h2
    · rw [abs_of_nonneg h2]
    · rw [abs_of_neg h2]
      have hmp := integral_comp_affine (fun z : ℝ => stdGaussPdf z * h (a + (-s₂) * z)) (-1) 0
      simp only [neg_one_mul, add_zero, abs_neg, abs_one, inv_one, one_mul] at hmp
      rw [← hmp]; congr 1; ext z; rw [stdGaussPdf_neg]; congr 2; ring
  · set r := Real.sqrt (s₁ ^ 2 + s₂ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = s₁ ^ 2 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
    -- Step 1: Fubini to swap outer `z₁` and inner `z₂`
    let F : ℝ × ℝ → ℝ := fun p => stdGaussPdf p.1 * stdGaussPdf p.2 * h (a + s₁ * p.1 + s₂ * p.2)
    have hF_int : Integrable F := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (C * (1 + |a|)) * (stdGaussPdf p.1 * stdGaussPdf p.2) +
          (C * |s₁|) * ((stdGaussPdf p.1 * |p.1| ^ 1) * stdGaussPdf p.2) +
          (C * |s₂|) * (stdGaussPdf p.1 * (stdGaussPdf p.2 * |p.2| ^ 1))) :=
        (((integrable_stdGaussPdf.mul_prod integrable_stdGaussPdf).const_mul _).add
          (((integrable_stdGaussPdf_mul_abs_pow 1).mul_prod integrable_stdGaussPdf).const_mul _)).add
          ((integrable_stdGaussPdf.mul_prod (integrable_stdGaussPdf_mul_abs_pow 1)).const_mul _)
      refine hdom.mono' ?_ ?_
      · exact (((continuous_stdGaussPdf.comp continuous_fst).mul
          (continuous_stdGaussPdf.comp continuous_snd)).mul
          (hcont.comp ((continuous_const.add (continuous_const.mul continuous_fst)).add
            (continuous_const.mul continuous_snd)))).aestronglyMeasurable
      · filter_upwards with p
        dsimp [F]
        rw [abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos p.1),
          abs_of_pos (stdGaussPdf_pos p.2), pow_one, pow_one]
        have htri : |a + s₁ * p.1 + s₂ * p.2| ≤ |a| + |s₁| * |p.1| + |s₂| * |p.2| := by
          calc |a + s₁ * p.1 + s₂ * p.2| ≤ |a + s₁ * p.1| + |s₂ * p.2| := abs_add_le _ _
            _ ≤ |a| + |s₁ * p.1| + |s₂ * p.2| := by linarith [abs_add_le a (s₁ * p.1)]
            _ = |a| + |s₁| * |p.1| + |s₂| * |p.2| := by rw [abs_mul, abs_mul]
        have hh := hgrow (a + s₁ * p.1 + s₂ * p.2)
        have h1 : |h (a + s₁ * p.1 + s₂ * p.2)| ≤ C * (1 + |a|) + C * |s₁| * |p.1| + C * |s₂| * |p.2| := by
          nlinarith
        have hprod : 0 ≤ stdGaussPdf p.1 * stdGaussPdf p.2 :=
          mul_nonneg (stdGaussPdf_nonneg p.1) (stdGaussPdf_nonneg p.2)
        nlinarith
    have hswap1 : (∫ z₁ : ℝ, stdGaussPdf z₁ * (∫ z₂ : ℝ, stdGaussPdf z₂ * h (a + s₁ * z₁ + s₂ * z₂))) =
        ∫ z₂ : ℝ, ∫ z₁ : ℝ, F (z₁, z₂) := by
      have hlhs : (∫ z₁ : ℝ, stdGaussPdf z₁ * (∫ z₂ : ℝ, stdGaussPdf z₂ * h (a + s₁ * z₁ + s₂ * z₂))) =
          ∫ z₁ : ℝ, ∫ z₂ : ℝ, F (z₁, z₂) := by
        congr 1; ext z₁; rw [← integral_const_mul]; congr 1; ext z₂; dsimp [F]; ring
      rw [hlhs, MeasureTheory.integral_integral_swap hF_int]
    -- Step 2: For each fixed `z₂`, substitute `z₁ = (r / s₁) * u + (-s₂ / s₁) * z₂`
    have hinner : ∀ z₂ : ℝ,
        (∫ z₁ : ℝ, F (z₁, z₂)) =
        (r / |s₁|) * ∫ u : ℝ, stdGaussPdf u * stdGaussPdf ((r * z₂ - s₂ * u) / s₁) * h (a + r * u) := by
      intro z₂
      have hsub := integral_comp_affine (fun z₁ : ℝ => F (z₁, z₂)) (r / s₁) (-(s₂ / s₁) * z₂)
      rw [abs_div, abs_of_pos hr_pos, inv_div] at hsub
      have heq_int : ∫ z₁ : ℝ, F (z₁, z₂) =
          (r / |s₁|) * ∫ u : ℝ, F ((r / s₁) * u + (-(s₂ / s₁) * z₂), z₂) := by
        rw [hsub]
        have habs_ne : |s₁| ≠ 0 := abs_ne_zero.mpr hs1
        field_simp [hr_pos.ne', habs_ne]
      rw [heq_int]
      refine congr_arg (fun I => (r / |s₁|) * I) (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
      dsimp [F]
      have harg : a + s₁ * ((r / s₁) * u + -(s₂ / s₁) * z₂) + s₂ * z₂ = a + r * u := by
        field_simp [hs1]; ring
      have hsq : ((r / s₁) * u + -(s₂ / s₁) * z₂) ^ 2 + z₂ ^ 2 = u ^ 2 + ((r * z₂ - s₂ * u) / s₁) ^ 2 := by
        have hnum : (r * u - s₂ * z₂) ^ 2 + (s₁ * z₂) ^ 2 = (s₁ * u) ^ 2 + (r * z₂ - s₂ * u) ^ 2 := by
          have hl1 : (r * u - s₂ * z₂) ^ 2 + (s₁ * z₂) ^ 2 =
              r ^ 2 * u ^ 2 - 2 * r * s₂ * u * z₂ + (s₁ ^ 2 + s₂ ^ 2) * z₂ ^ 2 := by ring
          have hr1 : (s₁ * u) ^ 2 + (r * z₂ - s₂ * u) ^ 2 =
              (s₁ ^ 2 + s₂ ^ 2) * u ^ 2 - 2 * r * s₂ * u * z₂ + r ^ 2 * z₂ ^ 2 := by ring
          rw [hl1, hr1, hr2]
        have hdiv : ((r * u - s₂ * z₂) ^ 2 + (s₁ * z₂) ^ 2) / s₁ ^ 2 =
            ((s₁ * u) ^ 2 + (r * z₂ - s₂ * u) ^ 2) / s₁ ^ 2 := congr_arg (fun t => t / s₁ ^ 2) hnum
        have hl : ((r / s₁) * u + -(s₂ / s₁) * z₂) ^ 2 + z₂ ^ 2 =
            ((r * u - s₂ * z₂) ^ 2 + (s₁ * z₂) ^ 2) / s₁ ^ 2 := by field_simp [hs1]; ring
        have hr_eq : u ^ 2 + ((r * z₂ - s₂ * u) / s₁) ^ 2 =
            ((s₁ * u) ^ 2 + (r * z₂ - s₂ * u) ^ 2) / s₁ ^ 2 := by field_simp [hs1]
        rw [hl, hr_eq, hdiv]
      have hpdf : stdGaussPdf ((r / s₁) * u + -(s₂ / s₁) * z₂) * stdGaussPdf z₂ =
          stdGaussPdf u * stdGaussPdf ((r * z₂ - s₂ * u) / s₁) := by
        unfold stdGaussPdf
        have hexp : Real.exp (-(((r / s₁) * u + -(s₂ / s₁) * z₂) ^ 2) / 2) * Real.exp (-(z₂ ^ 2) / 2) =
            Real.exp (-(u ^ 2) / 2) * Real.exp (-(((r * z₂ - s₂ * u) / s₁) ^ 2) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hsq]
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((r / s₁) * u + -(s₂ / s₁) * z₂) ^ 2) / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z₂ ^ 2) / 2))
            = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-(((r / s₁) * u + -(s₂ / s₁) * z₂) ^ 2) / 2) * Real.exp (-(z₂ ^ 2) / 2)) := by ring
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-(u ^ 2) / 2) * Real.exp (-(((r * z₂ - s₂ * u) / s₁) ^ 2) / 2)) := by rw [hexp]
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((r * z₂ - s₂ * u) / s₁) ^ 2) / 2)) := by ring
      rw [harg, hpdf]
    -- Step 3: Fubini in `(z₂, u)` and integrate out `z₂` via 1D affine substitution
    let G : ℝ × ℝ → ℝ := fun p => stdGaussPdf p.2 * stdGaussPdf ((r * p.1 - s₂ * p.2) / s₁) * h (a + r * p.2)
    have hG_int : Integrable G := by
      have hG_meas : AEStronglyMeasurable G volume :=
        (((continuous_stdGaussPdf.comp continuous_snd).mul
          (continuous_stdGaussPdf.comp (((continuous_const.mul continuous_fst).sub
            (continuous_const.mul continuous_snd)).div_const s₁))).mul
          (hcont.comp (continuous_const.add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
      have hG_sw : Integrable (G ∘ Prod.swap) (volume.prod volume) := by
        rw [MeasureTheory.integrable_prod_iff (hG_meas.comp_measurePreserving Measure.measurePreserving_swap)]
        constructor
        · refine Filter.Eventually.of_forall fun u => ?_
          dsimp only [Function.comp_def, Prod.swap]
          have heq : (fun z₂ : ℝ => G (z₂, u)) =
              fun z₂ : ℝ => (stdGaussPdf u * h (a + r * u)) * stdGaussPdf ((r / s₁) * z₂ + (-(s₂ / s₁) * u)) := by
            ext z₂; dsimp [G]
            have harg : (r * z₂ - s₂ * u) / s₁ = (r / s₁) * z₂ + -(s₂ / s₁) * u := by field_simp [hs1]; ring
            rw [harg]; ring
          rw [heq]
          have hcomp : Integrable (fun z₂ : ℝ => stdGaussPdf ((r / s₁) * z₂ + (-(s₂ / s₁) * u))) :=
            (integrable_stdGaussPdf.comp_add_right (-(s₂ / s₁) * u)).comp_mul_left' (div_ne_zero hr_pos.ne' hs1)
          exact hcomp.const_mul _
        · dsimp only [Function.comp_def, Prod.swap]
          have heq : (fun u : ℝ => ∫ z₂ : ℝ, ‖G (z₂, u)‖) =
              fun u : ℝ => (|s₁| / r) * (stdGaussPdf u * |h (a + r * u)|) := by
            ext u
            have hpt : (fun z₂ : ℝ => ‖G (z₂, u)‖) =
                fun z₂ : ℝ => (stdGaussPdf u * |h (a + r * u)|) * stdGaussPdf ((r / s₁) * z₂ + (-(s₂ / s₁) * u)) := by
              ext z₂; dsimp [G]
              rw [abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos u),
                abs_of_pos (stdGaussPdf_pos _)]
              have harg : (r * z₂ - s₂ * u) / s₁ = (r / s₁) * z₂ + -(s₂ / s₁) * u := by field_simp [hs1]; ring
              rw [harg]; ring
            rw [hpt, integral_const_mul, integral_comp_affine stdGaussPdf (r / s₁) (-(s₂ / s₁) * u),
              integral_stdGaussPdf, abs_div, abs_of_pos hr_pos, inv_div, mul_one, mul_comm]
          rw [heq]
          exact ((integrable_stdGaussPdf_mul_of_linear_growth hcont hC hgrow a r).norm.congr
            (Filter.Eventually.of_forall fun u => by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos u)])).const_mul (|s₁| / r)
      have hG_sw' : Integrable (G ∘ Prod.swap) := hG_sw
      exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hG_sw'
    rw [hswap1]
    simp_rw [hinner]
    rw [integral_const_mul]
    have hswap2 : (∫ z₂ : ℝ, ∫ u : ℝ, G (z₂, u)) = ∫ u : ℝ, ∫ z₂ : ℝ, G (z₂, u) :=
      MeasureTheory.integral_integral_swap hG_int
    rw [hswap2]
    have houter : ∀ u : ℝ, (∫ z₂ : ℝ, G (z₂, u)) = (|s₁| / r) * (stdGaussPdf u * h (a + r * u)) := by
      intro u
      have heq : (fun z₂ : ℝ => G (z₂, u)) =
          fun z₂ : ℝ => (stdGaussPdf u * h (a + r * u)) * stdGaussPdf ((r / s₁) * z₂ + (-(s₂ / s₁) * u)) := by
        ext z₂; dsimp [G]
        have harg : (r * z₂ - s₂ * u) / s₁ = (r / s₁) * z₂ + -(s₂ / s₁) * u := by field_simp [hs1]; ring
        rw [harg]; ring
      rw [heq, integral_const_mul, integral_comp_affine stdGaussPdf (r / s₁) (-(s₂ / s₁) * u),
        integral_stdGaussPdf, abs_div, abs_of_pos hr_pos, inv_div, mul_one, mul_comm]
    simp_rw [houter]
    rw [integral_const_mul, ← mul_assoc]
    have habs_ne : |s₁| ≠ 0 := abs_ne_zero.mpr hs1
    rw [show r / |s₁| * (|s₁| / r) = 1 by field_simp [hr_pos.ne', habs_ne], one_mul]

/-! ### 3. Smooth Absolute Value `φ_δ(x) = √(x² + δ²)` and 4th Derivative Bound -/

/-- Smooth approximation `φ_δ(x) = √(x^2 + δ^2)` to `|x|`. -/
noncomputable def phiDelta (δ x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + δ ^ 2)

lemma abs_le_phiDelta (δ x : ℝ) : |x| ≤ phiDelta δ x := by
  unfold phiDelta
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

lemma phiDelta_le_abs_add {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : phiDelta δ x ≤ |x| + δ := by
  unfold phiDelta
  rw [← Real.sqrt_sq (by linarith [abs_nonneg x] : 0 ≤ |x| + δ)]
  apply Real.sqrt_le_sqrt
  have : (|x| + δ) ^ 2 = x ^ 2 + 2 * |x| * δ + δ ^ 2 := by rw [add_sq, sq_abs]
  linarith [mul_nonneg (abs_nonneg x) hδ]

lemma continuous_phiDelta (δ : ℝ) : Continuous (phiDelta δ) := by
  unfold phiDelta
  exact Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)

lemma phiDelta_derivs {δ : ℝ} (hδ : 0 < δ) :
    let d1 : ℝ → ℝ := fun x => x * (x ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ))
    let d2 : ℝ → ℝ := fun x => δ ^ 2 * (x ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))
    let d3 : ℝ → ℝ := fun x => -3 * δ ^ 2 * x * (x ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))
    let d4 : ℝ → ℝ := fun x => 3 * δ ^ 2 * (4 * x ^ 2 - δ ^ 2) * (x ^ 2 + δ ^ 2) ^ (-(7 / 2 : ℝ))
    (∀ x, HasDerivAt (phiDelta δ) (d1 x) x) ∧
    (∀ x, HasDerivAt d1 (d2 x) x) ∧
    (∀ x, HasDerivAt d2 (d3 x) x) ∧
    (∀ x, HasDerivAt d3 (d4 x) x) ∧
    (∀ x, |d4 x| ≤ 3 / δ ^ 3) := by
  intro d1 d2 d3 d4
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + δ ^ 2 := fun x => by positivity
  have hrpow : ∀ (p : ℝ) (x : ℝ), HasDerivAt (fun t : ℝ => (t ^ 2 + δ ^ 2) ^ p)
      (2 * p * x * (x ^ 2 + δ ^ 2) ^ (p - 1)) x := by
    intro p x
    have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + δ ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (δ ^ 2)
    have houter := (Real.hasDerivAt_rpow_const (Or.inl (hpos x).ne') (p := p)).comp x hinner
    dsimp only [Function.comp_def] at houter
    convert houter using 1; ring
  have hd1 : ∀ x, HasDerivAt (phiDelta δ) (d1 x) x := by
    intro x
    have heq : phiDelta δ = fun t => (t ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) := by
      ext t; unfold phiDelta; rw [Real.sqrt_eq_rpow]
    rw [heq]
    convert hrpow (1 / 2) x using 1
    dsimp [d1]; norm_num
  have hd2 : ∀ x, HasDerivAt d1 (d2 x) x := by
    intro x
    have h := (hasDerivAt_id' x).fun_mul (hrpow (-(1 / 2)) x)
    convert h using 1
    dsimp [d2]
    have hsplit : (x ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)) =
        (x ^ 2 + δ ^ 2) * (x ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' (hpos x).le (by norm_num)]
      congr 1; norm_num
    have hsub : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hsub, hsplit]; ring
  have hd3 : ∀ x, HasDerivAt d2 (d3 x) x := by
    intro x
    have h := (hrpow (-(3 / 2)) x).const_mul (δ ^ 2)
    convert h using 1
    dsimp [d3]
    have hsub : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hsub]; ring
  have hd4 : ∀ x, HasDerivAt d3 (d4 x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => -3 * δ ^ 2 * t) (-3 * δ ^ 2) x := by
      have h := (hasDerivAt_id' x).const_mul (-3 * δ ^ 2)
      rw [mul_one] at h; exact h
    have h := hlin.fun_mul (hrpow (-(5 / 2)) x)
    convert h using 1
    dsimp [d4]
    have hsplit : (x ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ)) =
        (x ^ 2 + δ ^ 2) * (x ^ 2 + δ ^ 2) ^ (-(7 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' (hpos x).le (by norm_num)]
      congr 1; norm_num
    have hsub : -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) := by norm_num
    rw [hsub, hsplit]; ring
  have hbd : ∀ x, |d4 x| ≤ 3 / δ ^ 3 := by
    intro x
    dsimp [d4]
    set u := x ^ 2 / δ ^ 2
    have hu : 0 ≤ u := by positivity
    have hbase : x ^ 2 + δ ^ 2 = δ ^ 2 * (1 + u) := by
      dsimp [u]; field_simp [hδ.ne']; ring
    have hnum : 4 * x ^ 2 - δ ^ 2 = δ ^ 2 * (4 * u - 1) := by
      dsimp [u]; field_simp [hδ.ne']
    have hrpow_eq : (x ^ 2 + δ ^ 2) ^ (-(7 / 2 : ℝ)) = δ ^ (-(7 : ℝ)) * (1 + u) ^ (-(7 / 2 : ℝ)) := by
      rw [hbase, Real.mul_rpow (sq_nonneg δ) (by linarith),
        show δ ^ 2 = δ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hδ.le]
      congr 2; norm_num
    rw [hnum, hrpow_eq]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (sq_pos_of_pos hδ), abs_of_pos (Real.rpow_pos_of_pos hδ _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) _)]
    have hpow_d : δ ^ 2 * δ ^ 2 * δ ^ (-(7 : ℝ)) = (δ ^ 3)⁻¹ := by
      rw [show δ ^ 2 * δ ^ 2 = δ ^ (4 : ℝ) by norm_cast; ring,
        ← Real.rpow_add hδ, show (4 : ℝ) + -7 = -(3 : ℝ) by norm_num,
        Real.rpow_neg hδ.le, show δ ^ (3 : ℝ) = δ ^ 3 by norm_cast]
    have hratio : |4 * u - 1| * (1 + u) ^ (-(7 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos (by linarith) _)]
      have hge1 : (1 + u) ^ (3 : ℝ) ≤ (1 + u) ^ (7 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [show (1 + u) ^ (3 : ℝ) = (1 + u) ^ 3 by norm_cast] at hge1
      by_cases hu4 : u ≤ 1 / 4
      · have habs : |4 * u - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h1 : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
        linarith
      · push Not at hu4
        rw [abs_of_pos (by linarith : 0 < 4 * u - 1)]
        have h3 : 4 * u - 1 ≤ (1 + u) ^ 3 := by
          have : (1 + u) ^ 3 - (4 * u - 1) = u ^ 3 + 2 * u ^ 2 + (u - 1 / 2) ^ 2 + 7 / 4 := by ring
          nlinarith [sq_nonneg (u - 1 / 2), pow_nonneg hu 3, sq_nonneg u]
        linarith
    calc 3 * δ ^ 2 * (δ ^ 2 * |4 * u - 1|) * (δ ^ (-(7 : ℝ)) * (1 + u) ^ (-(7 / 2 : ℝ)))
        = 3 * (δ ^ 2 * δ ^ 2 * δ ^ (-(7 : ℝ))) * (|4 * u - 1| * (1 + u) ^ (-(7 / 2 : ℝ))) := by ring
      _ = (3 / δ ^ 3) * (|4 * u - 1| * (1 + u) ^ (-(7 / 2 : ℝ))) := by rw [hpow_d]; ring
      _ ≤ (3 / δ ^ 3) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 3 / δ ^ 3 := mul_one _
  exact ⟨hd1, hd2, hd3, hd4, hbd⟩

/-! ### 4. Fourth-Order Taylor Remainder and Lindeberg Swap -/

/-- Fourth-order Taylor remainder bound from a uniform 4th-derivative bound `|h4| ≤ M`. -/
lemma taylor4_bound {h h1 h2 h3 h4 : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ x, HasDerivAt h (h1 x) x)
    (hd2 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hd3 : ∀ x, HasDerivAt h2 (h3 x) x)
    (hd4 : ∀ x, HasDerivAt h3 (h4 x) x)
    (hbd : ∀ x, |h4 x| ≤ M) (a d : ℝ) :
    |h (a + d) - (h a + h1 a * d + h2 a * d ^ 2 / 2 + h3 a * d ^ 3 / 6)| ≤ M / 24 * d ^ 4 := by
  -- Use auxiliary functions `r_k(t)` for `t` from `0` to `|d|` via sign `ε ∈ {-1, 1}`
  suffices hpos : ∀ (h h1 h2 h3 h4 : ℝ → ℝ),
      (∀ x, HasDerivAt h (h1 x) x) → (∀ x, HasDerivAt h1 (h2 x) x) →
      (∀ x, HasDerivAt h2 (h3 x) x) → (∀ x, HasDerivAt h3 (h4 x) x) →
      (∀ x, |h4 x| ≤ M) → ∀ (a t : ℝ), 0 ≤ t →
      |h (a + t) - (h a + h1 a * t + h2 a * t ^ 2 / 2 + h3 a * t ^ 3 / 6)| ≤ M / 24 * t ^ 4 by
    rcases le_or_gt 0 d with hd | hd
    · exact hpos h h1 h2 h3 h4 hd1 hd2 hd3 hd4 hbd a d hd
    · have hneg := hpos (fun x => h (-x)) (fun x => -h1 (-x)) (fun x => h2 (-x))
        (fun x => -h3 (-x)) (fun x => h4 (-x))
        (fun x => by
          have h := (hd1 (-x)).comp x (hasDerivAt_neg x)
          dsimp only [Function.comp_def] at h; simpa using h)
        (fun x => by
          have h := ((hd2 (-x)).comp x (hasDerivAt_neg x)).fun_neg
          dsimp only [Function.comp_def] at h; simpa using h)
        (fun x => by
          have h := (hd3 (-x)).comp x (hasDerivAt_neg x)
          dsimp only [Function.comp_def] at h; simpa using h)
        (fun x => by
          have h := ((hd4 (-x)).comp x (hasDerivAt_neg x)).fun_neg
          dsimp only [Function.comp_def] at h; simpa using h)
        (fun x => hbd (-x)) (-a) (-d) (by linarith)
      convert hneg using 2 <;> ring_nf
  intro h h1 h2 h3 h4 hd1 hd2 hd3 hd4 hbd a t ht
  -- Chain 4 monotonicity inequalities on `[0, t]` using `monotoneOn_of_deriv_nonneg`
  have hstep : ∀ (g g' : ℝ → ℝ) (c : ℝ) (k : ℕ),
      (∀ u, HasDerivAt g (g' u) u) → g 0 = 0 →
      (∀ u ≥ 0, |g' u| ≤ c * u ^ k) →
      ∀ u ≥ 0, |g u| ≤ c / (k + 1 : ℝ) * u ^ (k + 1) := by
    intro g g' c k hdg hg0 hgb u hu
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hupper : g u ≤ c / (k + 1 : ℝ) * u ^ (k + 1) := by
      have hd : ∀ v : ℝ, HasDerivAt (fun x => c / (k + 1 : ℝ) * x ^ (k + 1) - g x)
          (c * v ^ k - g' v) v := fun v => by
        have hp := (hasDerivAt_pow (k + 1) v).const_mul (c / (k + 1 : ℝ))
        convert hp.sub (hdg v) using 1
        push_cast; field_simp [hk.ne']
      have hmono : MonotoneOn (fun x => c / (k + 1 : ℝ) * x ^ (k + 1) - g x) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v _ => (hd v).continuousAt.continuousWithinAt)
          (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [interior_Ici] at hv; rw [(hd v).deriv]
            linarith [(abs_le.mp (hgb v hv.le)).2])
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      simp [hg0] at h0; linarith
    have hlower : -(c / (k + 1 : ℝ) * u ^ (k + 1)) ≤ g u := by
      have hd : ∀ v : ℝ, HasDerivAt (fun x => c / (k + 1 : ℝ) * x ^ (k + 1) + g x)
          (c * v ^ k + g' v) v := fun v => by
        have hp := (hasDerivAt_pow (k + 1) v).const_mul (c / (k + 1 : ℝ))
        convert hp.add (hdg v) using 1
        push_cast; field_simp [hk.ne']
      have hmono : MonotoneOn (fun x => c / (k + 1 : ℝ) * x ^ (k + 1) + g x) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v _ => (hd v).continuousAt.continuousWithinAt)
          (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [interior_Ici] at hv; rw [(hd v).deriv]
            linarith [(abs_le.mp (hgb v hv.le)).1])
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      simp [hg0] at h0; linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  have h3_bd : ∀ u ≥ 0, |h3 (a + u) - h3 a| ≤ M * u ^ 1 := by
    have := hstep (fun u => h3 (a + u) - h3 a) (fun u => h4 (a + u)) M 0
      (fun u => by simpa using ((hd4 (a + u)).comp u ((hasDerivAt_id u).const_add a)).sub_const (h3 a))
      (by simp) (fun u _ => by simpa using hbd (a + u))
    simpa using this
  have h2_bd : ∀ u ≥ 0, |h2 (a + u) - (h2 a + h3 a * u)| ≤ M / 2 * u ^ 2 := by
    have := hstep (fun u => h2 (a + u) - (h2 a + h3 a * u)) (fun u => h3 (a + u) - h3 a) M 1
      (fun u => by
        have ha := (hd3 (a + u)).comp u ((hasDerivAt_id' u).const_add a)
        dsimp only [Function.comp_def] at ha
        have hb := ((hasDerivAt_id' u).const_mul (h3 a)).const_add (h2 a)
        convert ha.fun_sub hb using 1; ring)
      (by simp) h3_bd
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using this
  have h1_bd : ∀ u ≥ 0, |h1 (a + u) - (h1 a + h2 a * u + h3 a * u ^ 2 / 2)| ≤ M / 6 * u ^ 3 := by
    have := hstep (fun u => h1 (a + u) - (h1 a + h2 a * u + h3 a * u ^ 2 / 2))
      (fun u => h2 (a + u) - (h2 a + h3 a * u)) (M / 2) 2
      (fun u => by
        have ha := (hd2 (a + u)).comp u ((hasDerivAt_id' u).const_add a)
        dsimp only [Function.comp_def] at ha
        have hb := ((hasDerivAt_id' u).const_mul (h2 a)).const_add (h1 a)
        have hc := ((hasDerivAt_pow 2 u).const_mul (h3 a)).div_const 2
        convert ha.fun_sub (hb.fun_add hc) using 1; norm_num; ring)
      (by simp) h2_bd
    intro u hu
    have hu' := this u hu
    convert hu' using 1; ring
  have h0_bd := hstep (fun u => h (a + u) - (h a + h1 a * u + h2 a * u ^ 2 / 2 + h3 a * u ^ 3 / 6))
    (fun u => h1 (a + u) - (h1 a + h2 a * u + h3 a * u ^ 2 / 2)) (M / 6) 3
    (fun u => by
      have ha := (hd1 (a + u)).comp u ((hasDerivAt_id' u).const_add a)
      dsimp only [Function.comp_def] at ha
      have hb := ((hasDerivAt_id' u).const_mul (h1 a)).const_add (h a)
      have hc := ((hasDerivAt_pow 2 u).const_mul (h2 a)).div_const 2
      have hd := ((hasDerivAt_pow 3 u).const_mul (h3 a)).div_const 6
      convert ha.fun_sub ((hb.fun_add hc).fun_add hd) using 1; norm_num; ring)
    (by simp) h1_bd t ht
  convert h0_bd using 1; ring

/-- One-step Lindeberg swap for a 4-times differentiable function with linear growth. -/
lemma lindeberg_one_step {h h1 h2 h3 h4 : ℝ → ℝ} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hcont : Continuous h) (hgrow : ∀ x, |h x| ≤ C * (1 + |x|))
    (hd1 : ∀ x, HasDerivAt h (h1 x) x) (hd2 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hd3 : ∀ x, HasDerivAt h2 (h3 x) x) (hd4 : ∀ x, HasDerivAt h3 (h4 x) x)
    (hbd : ∀ x, |h4 x| ≤ M) (a s : ℝ) :
    |(h (a + s) + h (a - s)) / 2 - ∫ z : ℝ, stdGaussPdf z * h (a + s * z)| ≤ M / 6 * s ^ 4 := by
  let P : ℝ → ℝ := fun d => h a + h1 a * d + h2 a * d ^ 2 / 2 + h3 a * d ^ 3 / 6
  have hR : ∀ d : ℝ, |h (a + d) - P d| ≤ M / 24 * d ^ 4 :=
    fun d => taylor4_bound hM hd1 hd2 hd3 hd4 hbd a d
  -- Rademacher side: `(P s + P (-s)) / 2 = h a + h2 a * s^2 / 2`
  have hrad : (h (a + s) + h (a - s)) / 2 - (h a + h2 a * s ^ 2 / 2) =
      ((h (a + s) - P s) + (h (a + (-s)) - P (-s))) / 2 := by
    dsimp [P]; ring_nf
  have hrad_bd : |(h (a + s) + h (a - s)) / 2 - (h a + h2 a * s ^ 2 / 2)| ≤ M / 24 * s ^ 4 := by
    rw [hrad, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := hR s
    have h2 := hR (-s)
    rw [show (-s) ^ 4 = s ^ 4 by ring] at h2
    linarith [abs_add_le (h (a + s) - P s) (h (a + (-s)) - P (-s))]
  -- Gaussian side: `∫ φ(z) P(s z) dz = h a + h2 a * s^2 / 2`
  have hint_P : Integrable (fun z : ℝ => stdGaussPdf z * P (s * z)) := by
    have heq : (fun z : ℝ => stdGaussPdf z * P (s * z)) = fun z : ℝ =>
        h a * stdGaussPdf z + (h1 a * s) * (stdGaussPdf z * z ^ 1) +
        (h2 a * s ^ 2 / 2) * (stdGaussPdf z * z ^ 2) +
        (h3 a * s ^ 3 / 6) * (stdGaussPdf z * z ^ 3) := by
      ext z; dsimp [P]; ring
    rw [heq]
    exact (((integrable_stdGaussPdf.const_mul _).add ((integrable_stdGaussPdf_mul_pow 1).const_mul _)).add
      ((integrable_stdGaussPdf_mul_pow 2).const_mul _)).add ((integrable_stdGaussPdf_mul_pow 3).const_mul _)
  have hint_P_val : ∫ z : ℝ, stdGaussPdf z * P (s * z) = h a + h2 a * s ^ 2 / 2 := by
    have heq : (fun z : ℝ => stdGaussPdf z * P (s * z)) = fun z : ℝ =>
        ((h a * stdGaussPdf z + (h1 a * s) * (stdGaussPdf z * z)) +
        (h2 a * s ^ 2 / 2) * (stdGaussPdf z * z ^ 2)) +
        (h3 a * s ^ 3 / 6) * (stdGaussPdf z * z ^ 3) := by
      ext z; dsimp [P]; ring
    have hi0 : Integrable (fun z : ℝ => h a * stdGaussPdf z) := integrable_stdGaussPdf.const_mul _
    have hi1 : Integrable (fun z : ℝ => (h1 a * s) * (stdGaussPdf z * z)) := integrable_stdGaussPdf_mul_id.const_mul _
    have hi2 : Integrable (fun z : ℝ => (h2 a * s ^ 2 / 2) * (stdGaussPdf z * z ^ 2)) := (integrable_stdGaussPdf_mul_pow 2).const_mul _
    have hi3 : Integrable (fun z : ℝ => (h3 a * s ^ 3 / 6) * (stdGaussPdf z * z ^ 3)) := (integrable_stdGaussPdf_mul_pow 3).const_mul _
    have hi01 : Integrable (fun z : ℝ => h a * stdGaussPdf z + (h1 a * s) * (stdGaussPdf z * z)) := hi0.add hi1
    have hi012 : Integrable (fun z : ℝ => (h a * stdGaussPdf z + (h1 a * s) * (stdGaussPdf z * z)) +
        (h2 a * s ^ 2 / 2) * (stdGaussPdf z * z ^ 2)) := hi01.add hi2
    rw [heq, integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_stdGaussPdf, integral_stdGaussPdf_mul_id, integral_stdGaussPdf_mul_sq,
      integral_stdGaussPdf_mul_cube]
    ring
  have hint_h : Integrable (fun z : ℝ => stdGaussPdf z * h (a + s * z)) :=
    integrable_stdGaussPdf_mul_of_linear_growth hcont hC hgrow a s
  have hgauss_bd : |(∫ z : ℝ, stdGaussPdf z * h (a + s * z)) - (h a + h2 a * s ^ 2 / 2)| ≤
      M / 8 * s ^ 4 := by
    rw [← hint_P_val, ← integral_sub hint_h hint_P]
    calc |∫ z : ℝ, (stdGaussPdf z * h (a + s * z) - stdGaussPdf z * P (s * z))|
        ≤ ∫ z : ℝ, |stdGaussPdf z * h (a + s * z) - stdGaussPdf z * P (s * z)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (M / 24 * s ^ 4) * (stdGaussPdf z * z ^ 4) := by
          refine integral_mono (hint_h.sub hint_P).abs ((integrable_stdGaussPdf_mul_pow 4).const_mul _) (fun z => ?_)
          rw [← mul_sub, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
          have hrz := hR (s * z)
          rw [mul_pow] at hrz
          have hpos := stdGaussPdf_nonneg z
          nlinarith
      _ = (M / 24 * s ^ 4) * (∫ z : ℝ, stdGaussPdf z * z ^ 4) := integral_const_mul _ _
      _ = M / 8 * s ^ 4 := by rw [integral_stdGaussPdf_mul_pow_four]; ring
  have htri : |(h (a + s) + h (a - s)) / 2 - ∫ z : ℝ, stdGaussPdf z * h (a + s * z)| ≤
      |(h (a + s) + h (a - s)) / 2 - (h a + h2 a * s ^ 2 / 2)| +
      |(∫ z : ℝ, stdGaussPdf z * h (a + s * z)) - (h a + h2 a * s ^ 2 / 2)| := by
    have heq : (h (a + s) + h (a - s)) / 2 - ∫ z : ℝ, stdGaussPdf z * h (a + s * z) =
        ((h (a + s) + h (a - s)) / 2 - (h a + h2 a * s ^ 2 / 2)) -
        ((∫ z : ℝ, stdGaussPdf z * h (a + s * z)) - (h a + h2 a * s ^ 2 / 2)) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

/-- Multi-step Lindeberg swap for `phiDelta δ`: swaps `m` independent Rademacher variables
    `∑ j, t j * X_j` with a single Gaussian `√(∑ j, t j ^ 2) Z`. -/
lemma lindeberg_swap_phiDelta {δ : ℝ} (hδ : 0 < δ) :
    ∀ (m : ℕ) (t : Fin m → ℝ) (a : ℝ),
    |expect (fun y : BoolCube m => phiDelta δ (a + ∑ j : Fin m, t j * bitSign (y j))) -
      ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + Real.sqrt (∑ j : Fin m, t j ^ 2) * z)| ≤
    (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ∑ j : Fin m, t j ^ 4 := by
  obtain ⟨hd1, hd2, hd3, hd4, hbd⟩ := phiDelta_derivs hδ
  have hgrow : ∀ x, |phiDelta δ x| ≤ (1 + δ) * (1 + |x|) := fun x => by
    have h1 := phiDelta_le_abs_add hδ.le x
    unfold phiDelta at h1 ⊢
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [abs_nonneg x]
  intro m
  induction m with
  | zero =>
    intro t a
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Real.sqrt_zero, zero_mul,
      integral_mul_const, integral_stdGaussPdf, one_mul, mul_zero]
    rw [expect_const, sub_self, abs_zero]
  | succ m ih =>
    intro t a
    -- Split `BoolCube (m + 1)` into head `y 0` and tail `Fin.tail y`
    let t0 : ℝ := t 0
    let t' : Fin m → ℝ := fun j => t j.succ
    have hsplit_exp : expect (fun y : BoolCube (m + 1) => phiDelta δ (a + ∑ j : Fin (m + 1), t j * bitSign (y j))) =
        (expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) +
         expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j)))) / 2 := by
      unfold expect
      rw [pow_succ, mul_inv]
      let e : Bool × BoolCube m ≃ BoolCube (m + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun y => (y 0, fun j => y j.succ)
          left_inv := fun ⟨b, y⟩ => by ext <;> simp
          right_inv := fun y => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : ∀ y' : BoolCube m,
          a + ∑ j : Fin (m + 1), t j * bitSign (e (true, y') j) =
          (a + t0) + ∑ j : Fin m, t' j * bitSign (y' j) := fun y' => by
        rw [Fin.sum_univ_succ]; simp [e, t0, t', bitSign]; ring
      have hfalse : ∀ y' : BoolCube m,
          a + ∑ j : Fin (m + 1), t j * bitSign (e (false, y') j) =
          (a - t0) + ∑ j : Fin m, t' j * bitSign (y' j) := fun y' => by
        rw [Fin.sum_univ_succ]; simp [e, t0, t', bitSign]; ring
      simp_rw [htrue, hfalse]
      ring
    -- Apply IH to `a + t0` and `a - t0`
    set σ' := Real.sqrt (∑ j : Fin m, t' j ^ 2)
    have h1 := ih t' (a + t0)
    have h2 := ih t' (a - t0)
    -- Step 2: swap `t0 * X_0` with `t0 * Z_0` inside `g(u) = ∫ φ(z) phiDelta δ (u + σ' z) dz`
    -- Wait: instead of differentiating under the integral, swap in the opposite order:
    -- `∫ φ(z) * ((phiDelta δ ((a + σ' z) + t0) + phiDelta δ ((a + σ' z) - t0)) / 2)`
    -- minus `∫ φ(z) * (∫ φ(z0) * phiDelta δ ((a + σ' z) + t0 * z0))`!
    have hswap_inner : ∀ z : ℝ,
        |(phiDelta δ ((a + σ' * z) + t0) + phiDelta δ ((a + σ' * z) - t0)) / 2 -
          ∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ ((a + σ' * z) + t0 * z0)| ≤
        (3 / δ ^ 3) / 6 * t0 ^ 4 := fun z =>
      lindeberg_one_step (by positivity) (by positivity) (continuous_phiDelta δ) hgrow
        hd1 hd2 hd3 hd4 hbd (a + σ' * z) t0
    have hint_plus : Integrable (fun z : ℝ => stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) :=
      integrable_stdGaussPdf_mul_of_linear_growth (continuous_phiDelta δ) (by positivity) hgrow (a + t0) σ'
    have hint_minus : Integrable (fun z : ℝ => stdGaussPdf z * phiDelta δ (a - t0 + σ' * z)) :=
      integrable_stdGaussPdf_mul_of_linear_growth (continuous_phiDelta δ) (by positivity) hgrow (a - t0) σ'
    have hconv : (∫ z : ℝ, stdGaussPdf z * (∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0))) =
        ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + Real.sqrt (∑ j : Fin (m + 1), t j ^ 2) * z) := by
      rw [gauss_conv_eq (continuous_phiDelta δ) (by positivity) hgrow a σ' t0]
      have hsq : σ' ^ 2 + t0 ^ 2 = ∑ j : Fin (m + 1), t j ^ 2 := by
        rw [Fin.sum_univ_succ, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        dsimp [t0, t']; ring
      rw [hsq]
    have hmid_bd :
        |((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
          (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2 -
          ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + Real.sqrt (∑ j : Fin (m + 1), t j ^ 2) * z)| ≤
        (1 / 2 : ℝ) * δ⁻¹ ^ 3 * t0 ^ 4 := by
      rw [← hconv]
      have hcomb : ((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
          (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2 =
          ∫ z : ℝ, stdGaussPdf z * ((phiDelta δ ((a + σ' * z) + t0) + phiDelta δ ((a + σ' * z) - t0)) / 2) := by
        rw [← integral_add hint_plus hint_minus, ← integral_div]
        congr 1; ext z
        have h1 : a + t0 + σ' * z = a + σ' * z + t0 := by ring
        have h2 : a - t0 + σ' * z = a + σ' * z - t0 := by ring
        rw [h1, h2]; ring
      have hint_avg : Integrable (fun z : ℝ => stdGaussPdf z *
          ((phiDelta δ ((a + σ' * z) + t0) + phiDelta δ ((a + σ' * z) - t0)) / 2)) := by
        have h := (hint_plus.add hint_minus).div_const 2
        refine h.congr (Filter.Eventually.of_forall fun z => ?_)
        dsimp only [Pi.add_apply]
        have h1 : a + t0 + σ' * z = a + σ' * z + t0 := by ring
        have h2 : a - t0 + σ' * z = a + σ' * z - t0 := by ring
        rw [h1, h2]; ring
      have hint_dbl : Integrable (fun z : ℝ => stdGaussPdf z *
          (∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0))) := by
        have hdom : Integrable (fun z : ℝ =>
            ((1 + δ) * (1 + |a| + |t0| * mu)) * stdGaussPdf z +
            ((1 + δ) * |σ'|) * (stdGaussPdf z * |z| ^ 1)) :=
          (integrable_stdGaussPdf.const_mul _).add ((integrable_stdGaussPdf_mul_abs_pow 1).const_mul _)
        refine hdom.mono' ?_ ?_
        · -- Continuous in `z` since `|(∫ ...) - (∫ ...)| ≤ |σ'| * |z₁ - z₂|`
          have hcont_inner : Continuous (fun z : ℝ => ∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0)) := by
            rw [Metric.continuous_iff]
            intro z ε hε
            refine ⟨ε / (|σ'| + 1), by positivity, fun z' hz' => ?_⟩
            rw [Real.dist_eq] at hz' ⊢
            have hi1 := integrable_stdGaussPdf_mul_of_linear_growth (continuous_phiDelta δ)
              (by positivity) hgrow (a + σ' * z') t0
            have hi2 := integrable_stdGaussPdf_mul_of_linear_growth (continuous_phiDelta δ)
              (by positivity) hgrow (a + σ' * z) t0
            rw [← integral_sub hi1 hi2]
            calc |∫ z0, (stdGaussPdf z0 * phiDelta δ (a + σ' * z' + t0 * z0) -
                    stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0))|
                ≤ ∫ z0, |stdGaussPdf z0 * phiDelta δ (a + σ' * z' + t0 * z0) -
                    stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0)| := abs_integral_le_integral_abs
              _ ≤ ∫ z0, (|σ'| * |z' - z|) * stdGaussPdf z0 := by
                  refine integral_mono (hi1.sub hi2).abs (integrable_stdGaussPdf.const_mul _) (fun z0 => ?_)
                  rw [← mul_sub, abs_mul, abs_of_pos (stdGaussPdf_pos z0)]
                  have hlip : |phiDelta δ (a + σ' * z' + t0 * z0) - phiDelta δ (a + σ' * z + t0 * z0)| ≤
                      |σ'| * |z' - z| := by
                    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := phiDelta δ)
                      (f' := fun x => x * (x ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)))
                      (s := Set.univ) (fun x _ => (hd1 x).hasDerivWithinAt)
                      (fun x _ => by
                        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
                          Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
                          div_le_one (Real.sqrt_pos.mpr (by positivity))]
                        exact abs_le_phiDelta δ x)
                      convex_univ (Set.mem_univ (a + σ' * z + t0 * z0)) (Set.mem_univ (a + σ' * z' + t0 * z0))
                    have hsub : (a + σ' * z' + t0 * z0) - (a + σ' * z + t0 * z0) = σ' * (z' - z) := by ring
                    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_mul, one_mul] at h1
                    exact h1
                  have hpos := stdGaussPdf_nonneg z0
                  nlinarith
              _ = |σ'| * |z' - z| := by rw [integral_const_mul, integral_stdGaussPdf, mul_one]
              _ < ε := by
                  have hden : 0 < |σ'| + 1 := by positivity
                  have : |σ'| * |z' - z| ≤ |σ'| * (ε / (|σ'| + 1)) :=
                    mul_le_mul_of_nonneg_left hz'.le (abs_nonneg _)
                  have : |σ'| * (ε / (|σ'| + 1)) < ε := by
                    rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
                  linarith
          exact (continuous_stdGaussPdf.mul hcont_inner).aestronglyMeasurable
        · filter_upwards with z
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos z), pow_one]
          have hi := integrable_stdGaussPdf_mul_of_linear_growth (continuous_phiDelta δ)
            (by positivity) hgrow (a + σ' * z) t0
          have hbd_in : |∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0)| ≤
              (1 + δ) * (1 + |a| + |σ'| * |z| + |t0| * mu) := by
            calc |∫ z0, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0)|
                ≤ ∫ z0, |stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0)| := abs_integral_le_integral_abs
              _ ≤ ∫ z0, ((1 + δ) * (1 + |a| + |σ'| * |z|)) * stdGaussPdf z0 +
                    ((1 + δ) * |t0|) * (stdGaussPdf z0 * |z0|) := by
                  refine integral_mono hi.abs ((integrable_stdGaussPdf.const_mul _).add
                    (integrable_stdGaussPdf_mul_abs.const_mul _)) (fun z0 => ?_)
                  rw [abs_mul, abs_of_pos (stdGaussPdf_pos z0)]
                  have hg := hgrow (a + σ' * z + t0 * z0)
                  have htri : |a + σ' * z + t0 * z0| ≤ |a| + |σ'| * |z| + |t0| * |z0| := by
                    calc |a + σ' * z + t0 * z0| ≤ |a + σ' * z| + |t0 * z0| := abs_add_le _ _
                      _ ≤ |a| + |σ' * z| + |t0 * z0| := by linarith [abs_add_le a (σ' * z)]
                      _ = |a| + |σ'| * |z| + |t0| * |z0| := by rw [abs_mul, abs_mul]
                  have hpos := stdGaussPdf_nonneg z0
                  have hbound1 : |phiDelta δ (a + σ' * z + t0 * z0)| ≤
                      (1 + δ) * (1 + |a| + |σ'| * |z|) + (1 + δ) * |t0| * |z0| := by nlinarith
                  nlinarith
              _ = (1 + δ) * (1 + |a| + |σ'| * |z| + |t0| * mu) := by
                  rw [integral_add (integrable_stdGaussPdf.const_mul _)
                    (integrable_stdGaussPdf_mul_abs.const_mul _),
                    integral_const_mul, integral_const_mul,
                    integral_stdGaussPdf, integral_stdGaussPdf_mul_abs]
                  ring
          have hpos := stdGaussPdf_nonneg z
          nlinarith
      rw [hcomb, ← integral_sub hint_avg hint_dbl]
      calc |∫ z : ℝ, (stdGaussPdf z * ((phiDelta δ ((a + σ' * z) + t0) + phiDelta δ ((a + σ' * z) - t0)) / 2) -
              stdGaussPdf z * (∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0)))|
          ≤ ∫ z : ℝ, |stdGaussPdf z * ((phiDelta δ ((a + σ' * z) + t0) + phiDelta δ ((a + σ' * z) - t0)) / 2) -
              stdGaussPdf z * (∫ z0 : ℝ, stdGaussPdf z0 * phiDelta δ (a + σ' * z + t0 * z0))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, ((3 / δ ^ 3) / 6 * t0 ^ 4) * stdGaussPdf z := by
            refine integral_mono (hint_avg.sub hint_dbl).abs (integrable_stdGaussPdf.const_mul _) (fun z => ?_)
            rw [← mul_sub, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
            have hz := hswap_inner z
            have hpos := stdGaussPdf_nonneg z
            nlinarith
        _ = (3 / δ ^ 3) / 6 * t0 ^ 4 := by rw [integral_const_mul, integral_stdGaussPdf, mul_one]
        _ = (1 / 2 : ℝ) * δ⁻¹ ^ 3 * t0 ^ 4 := by rw [inv_pow]; ring
    -- Combine IH on `a + t0` and `a - t0` with `hmid_bd`
    rw [hsplit_exp]
    have hsum4 : ∑ j : Fin (m + 1), t j ^ 4 = t0 ^ 4 + ∑ j : Fin m, t' j ^ 4 :=
      Fin.sum_univ_succ (f := fun j => t j ^ 4)
    rw [hsum4]
    have htri := abs_add_le
      ((expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) +
        expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j)))) / 2 -
       ((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
        (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2)
      (((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
        (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2 -
       ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + Real.sqrt (∑ j : Fin (m + 1), t j ^ 2) * z))
    have havg :
        |(expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) +
          expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j)))) / 2 -
         ((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
          (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2| ≤
        (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ∑ j : Fin m, t' j ^ 4 := by
      have heq :
          (expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) +
           expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j)))) / 2 -
          ((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
           (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2 =
          ((expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) -
            ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
           (expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j))) -
            ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le
        (expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) -
          ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z))
        (expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j))) -
          ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))]
    have hsum_eq :
        ((expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) +
          expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j)))) / 2 -
         ((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
          (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2) +
        (((∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + t0 + σ' * z)) +
          (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a - t0 + σ' * z))) / 2 -
         ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + Real.sqrt (∑ j : Fin (m + 1), t j ^ 2) * z)) =
        (expect (fun y' : BoolCube m => phiDelta δ ((a + t0) + ∑ j : Fin m, t' j * bitSign (y' j))) +
         expect (fun y' : BoolCube m => phiDelta δ ((a - t0) + ∑ j : Fin m, t' j * bitSign (y' j)))) / 2 -
        ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + Real.sqrt (∑ j : Fin (m + 1), t j ^ 2) * z) := by ring
    rw [hsum_eq] at htri
    dsimp [t0, t'] at havg hmid_bd ⊢
    linarith

/-- Dimension-free Lindeberg swap for `|·|`:
    `|E|a + ∑ t_j X_j| - E|a + √(∑ t_j^2) Z|| ≤ δ + (1/2) δ^{-3} ∑ t_j^4`. -/
lemma lindeberg_swap_abs {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (t : Fin m → ℝ) (a : ℝ) :
    |expect (fun y : BoolCube m => |a + ∑ j : Fin m, t j * bitSign (y j)|) -
      gaussAbsExpect a (Real.sqrt (∑ j : Fin m, t j ^ 2))| ≤
    δ + (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ∑ j : Fin m, t j ^ 4 := by
  have hphi := lindeberg_swap_phiDelta hδ m t a
  set σ := Real.sqrt (∑ j : Fin m, t j ^ 2)
  have hrad_lo : expect (fun y : BoolCube m => |a + ∑ j : Fin m, t j * bitSign (y j)|) ≤
      expect (fun y : BoolCube m => phiDelta δ (a + ∑ j : Fin m, t j * bitSign (y j))) :=
    expect_mono (fun y => abs_le_phiDelta δ _)
  have hrad_hi : expect (fun y : BoolCube m => phiDelta δ (a + ∑ j : Fin m, t j * bitSign (y j))) ≤
      expect (fun y : BoolCube m => |a + ∑ j : Fin m, t j * bitSign (y j)|) + δ := by
    calc expect (fun y : BoolCube m => phiDelta δ (a + ∑ j : Fin m, t j * bitSign (y j)))
        ≤ expect (fun y : BoolCube m => |a + ∑ j : Fin m, t j * bitSign (y j)| + δ) :=
          expect_mono (fun y => phiDelta_le_abs_add hδ.le _)
      _ = expect (fun y : BoolCube m => |a + ∑ j : Fin m, t j * bitSign (y j)|) + δ := by
          rw [expect_add, expect_const]
  have hint_abs := integrable_stdGaussPdf_mul_of_linear_growth continuous_abs (C := 1) (by norm_num)
    (fun x => by rw [abs_abs]; linarith) a σ
  have hint_phi := integrable_stdGaussPdf_mul_of_linear_growth (continuous_phiDelta δ)
    (C := 1 + δ) (by positivity)
    (fun x => by
      have h1 := phiDelta_le_abs_add hδ.le x
      unfold phiDelta at h1 ⊢
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg x]) a σ
  have hgauss_lo : gaussAbsExpect a σ ≤ ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + σ * z) := by
    unfold gaussAbsExpect
    refine integral_mono hint_abs hint_phi (fun z =>
      mul_le_mul_of_nonneg_left (abs_le_phiDelta δ _) (stdGaussPdf_nonneg z))
  have hgauss_hi : (∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + σ * z)) ≤ gaussAbsExpect a σ + δ := by
    unfold gaussAbsExpect
    calc ∫ z : ℝ, stdGaussPdf z * phiDelta δ (a + σ * z)
        ≤ ∫ z : ℝ, (stdGaussPdf z * |a + σ * z| + δ * stdGaussPdf z) := by
          refine integral_mono hint_phi (hint_abs.add (integrable_stdGaussPdf.const_mul δ)) (fun z => ?_)
          have := phiDelta_le_abs_add hδ.le (a + σ * z)
          nlinarith [stdGaussPdf_nonneg z]
      _ = (∫ z : ℝ, stdGaussPdf z * |a + σ * z|) + δ := by
          rw [integral_add hint_abs (integrable_stdGaussPdf.const_mul δ),
            integral_const_mul, integral_stdGaussPdf, mul_one]
  rw [abs_le] at hphi ⊢
  constructor <;> linarith

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
