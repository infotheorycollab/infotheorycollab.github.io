import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Cascade
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Regime
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.StandardGaussianTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Mills-ratio asymptotic `Φ̄(τ(x)) ~ a H(c) e^x`, uniformly on `[-2, 2 ln ℓ + 3]`. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem standardGaussianTail_eq_integral (x : ℝ) :
    standardGaussianTail x = ∫ u in Set.Ioi x, (√(2*π))⁻¹ * exp (-u^2/2) := by
  unfold standardGaussianTail
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun y => gaussianPDFReal_nonneg 0 1 y), integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp [gaussianPDFReal]

private theorem hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-u^2/2)) (-x * exp (-x^2/2)) x := by
  have h1 : HasDerivAt (fun u : ℝ => -u^2/2) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert h using 1
    push_cast; ring
  convert h1.exp using 1
  ring

private theorem gauss_integrable : Integrable (fun u : ℝ => exp (-u^2/2)) := by
  have h := integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only
  congr 1; ring

private theorem gauss_tendsto : Tendsto (fun u : ℝ => exp (-u^2/2)) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u^2/2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  refine (tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun u => ?_
  simp only [Function.comp]
  congr 1; ring

private theorem deriv_first {v : ℝ} (hv0 : v ≠ 0) :
    HasDerivAt (fun w : ℝ => -(w⁻¹ * exp (-w^2/2))) ((1 + (v^2)⁻¹) * exp (-v^2/2)) v := by
  have h : HasDerivAt (fun w : ℝ => -(w⁻¹ * exp (-w^2/2)))
      (-(-(v^2)⁻¹ * exp (-v^2/2) + v⁻¹ * (-v * exp (-v^2/2)))) v :=
    ((hasDerivAt_inv hv0).mul (hasDerivAt_gauss v)).neg
  have e : -(-(v^2)⁻¹ * exp (-v^2/2) + v⁻¹ * (-v * exp (-v^2/2))) =
      (1 + (v^2)⁻¹) * exp (-v^2/2) := by field_simp; ring
  rwa [e] at h

private theorem deriv_second {v : ℝ} (hv0 : v ≠ 0) :
    HasDerivAt (fun w : ℝ => -((w⁻¹ - (w^3)⁻¹) * exp (-w^2/2)))
      ((1 - 3*(v^4)⁻¹) * exp (-v^2/2)) v := by
  have h3 : HasDerivAt (fun w : ℝ => (w^3)⁻¹) (-(((3:ℕ):ℝ) * v^(3-1)) / (v^3)^2) v :=
    (hasDerivAt_pow 3 v).inv (pow_ne_zero 3 hv0)
  have h : HasDerivAt (fun w : ℝ => -((w⁻¹ - (w^3)⁻¹) * exp (-w^2/2)))
      (-((-(v^2)⁻¹ - (-(((3:ℕ):ℝ) * v^(3-1)) / (v^3)^2)) * exp (-v^2/2) +
        (v⁻¹ - (v^3)⁻¹) * (-v * exp (-v^2/2)))) v :=
    (((hasDerivAt_inv hv0).sub h3).mul (hasDerivAt_gauss v)).neg
  have e : -((-(v^2)⁻¹ - (-(((3:ℕ):ℝ) * v^(3-1)) / (v^3)^2)) * exp (-v^2/2) +
        (v⁻¹ - (v^3)⁻¹) * (-v * exp (-v^2/2))) = (1 - 3*(v^4)⁻¹) * exp (-v^2/2) := by
    push_cast; field_simp; ring
  rwa [e] at h

private theorem gauss_weighted_integrable {u C D : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    IntegrableOn (fun v : ℝ => (C + D*(v^m)⁻¹) * exp (-v^2/2)) (Set.Ioi u) := by
  have hI : IntegrableOn (fun v : ℝ => exp (-v^2/2)) (Set.Ioi u) := gauss_integrable.integrableOn
  have hm : Measurable fun v : ℝ => C + D*(v^m)⁻¹ :=
    measurable_const.add (measurable_const.mul (measurable_id.pow_const m).inv)
  refine Integrable.bdd_mul (c := |C| + |D|) hI hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_
  have h : u < v := hv
  have h1 : 0 < v := by linarith
  have h2 : (v^m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h3 : 0 ≤ (v^m)⁻¹ := inv_nonneg.mpr (pow_nonneg h1.le m)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg h3]
  exact mul_le_of_le_one_right (abs_nonneg _) h2

/-- Two-sided Mills bounds in the paper's normalization. -/
theorem mills_bounds {u : ℝ} (hu : 2 ≤ u) :
    (1/u - 1/u^3) * ((√(2*π))⁻¹ * exp (-u^2/2)) ≤ standardGaussianTail u ∧
    standardGaussianTail u ≤ (1/u) * ((√(2*π))⁻¹ * exp (-u^2/2)) := by
  have hu0 : 0 < u := by linarith
  have hπ : 0 < (√(2*π))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (by positivity))
  rw [standardGaussianTail_eq_integral, integral_const_mul]
  have hI : IntegrableOn (fun v : ℝ => exp (-v^2/2)) (Set.Ioi u) := gauss_integrable.integrableOn
  have hne (v : ℝ) (hv : v ∈ Set.Ici u) : v ≠ 0 := (hu0.trans_le hv).ne'
  have i1 : IntegrableOn (fun v : ℝ => (1 + (v^2)⁻¹) * exp (-v^2/2)) (Set.Ioi u) := by
    have h := gauss_weighted_integrable (C := 1) (D := 1) (by linarith : 1 ≤ u) 2
    simpa only [one_mul] using h
  have i2 : IntegrableOn (fun v : ℝ => (1 - 3*(v^4)⁻¹) * exp (-v^2/2)) (Set.Ioi u) := by
    have h := gauss_weighted_integrable (C := 1) (D := -3) (by linarith : 1 ≤ u) 4
    refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only
    ring
  have t0 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have t3 : Tendsto (fun w : ℝ => (w^3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop three_ne_zero)
  have t1 : Tendsto (fun w : ℝ => -(w⁻¹ * exp (-w^2/2))) atTop (𝓝 0) := by
    have h := (t0.mul gauss_tendsto).neg
    rwa [mul_zero, neg_zero] at h
  have t2 : Tendsto (fun w : ℝ => -((w⁻¹ - (w^3)⁻¹) * exp (-w^2/2))) atTop (𝓝 0) := by
    have h := ((t0.sub t3).mul gauss_tendsto).neg
    rwa [mul_zero, neg_zero] at h
  have e1 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v hv => deriv_first (hne v hv)) i1 t1
  have e2 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v hv => deriv_second (hne v hv)) i2 t2
  have m1 := setIntegral_mono_on hI i1 measurableSet_Ioi fun v hv => by
    have h : 0 ≤ (v^2)⁻¹ := inv_nonneg.mpr (sq_nonneg v)
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith)
  have m2 := setIntegral_mono_on i2 hI measurableSet_Ioi fun v hv => by
    have h : 0 ≤ (v^4)⁻¹ := inv_nonneg.mpr (by positivity)
    exact mul_le_of_le_one_left (exp_pos _).le (by linarith)
  rw [e1] at m1
  rw [e2] at m2
  constructor
  · calc _ = (√(2*π))⁻¹ * ((u⁻¹ - (u^3)⁻¹) * exp (-u^2/2)) := by rw [one_div, one_div]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hπ.le
  · calc _ ≤ (√(2*π))⁻¹ * (u⁻¹ * exp (-u^2/2)) := mul_le_mul_of_nonneg_left (by linarith) hπ.le
      _ = _ := by rw [one_div]; ring

theorem standardGaussianTail_anti : Antitone standardGaussianTail := by
  intro x y hxy
  exact measureReal_mono (Set.Ici_subset_Ici.mpr hxy)

theorem standardGaussianTail_nonneg (x : ℝ) : 0 ≤ standardGaussianTail x := measureReal_nonneg

/-- Two-sided standard normal tail. -/
theorem gaussian_abs_tail {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x | u ≤ |x|} ≤ 2 * exp (-u^2/2) := by
  have h1 := standard_gaussian_tail_upper u
  rw [max_eq_left hu] at h1
  have h2 : (gaussianReal 0 1).real (Set.Iic (-u)) = standardGaussianTail u := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    unfold standardGaussianTail
    conv_rhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1
    ext x
    simp [le_neg]
  have h3 : {x : ℝ | u ≤ |x|} ⊆ Set.Ici u ∪ Set.Iic (-u) := by
    intro x hx
    have hx' : u ≤ |x| := hx
    rcases le_abs.mp hx' with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [Set.mem_Iic]; linarith)
  calc _ ≤ _ := measureReal_mono h3
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by rw [h2]; change standardGaussianTail u + _ ≤ _; linarith

/-- The cutoff `τ(x) = √(ℓ+c) - x/√ℓ` for the independent normals. -/
def cutoff (ell c x : ℝ) : ℝ := √(ell + c) - x/√ell

/-- The scalar core of the Mills asymptotic, along an arbitrary sequence `x`. -/
theorem mills_scalar_limit {ell x : ℕ → ℝ} (c : ℝ) (hell : Tendsto ell atTop atTop)
    (hx : Tendsto (fun p => x p / √(ell p)) atTop (𝓝 0)) :
    Tendsto (fun p => standardGaussianTail (cutoff (ell p) c (x p)) /
      ((√(2*π))⁻¹ * (√(ell p))⁻¹ * exp (-(ell p)/2 - c/2 + x p))) atTop (𝓝 1) := by
  have hs : Tendsto (fun p => √(ell p)) atTop atTop := tendsto_sqrt_atTop.comp hell
  set u : ℕ → ℝ := fun p => cutoff (ell p) c (x p) with hu
  have hr : Tendsto (fun p => √(ell p + c) / √(ell p)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p => 1 + c/ell p) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hell)
    have h2 := (continuous_sqrt.tendsto _).comp h1
    rw [add_zero, sqrt_one] at h2
    refine h2.congr' ?_
    filter_upwards [hell.eventually_gt_atTop 0, hell.eventually_ge_atTop (-c)] with p h3 h4
    simp only [Function.comp]
    rw [← sqrt_div (by linarith)]
    congr 1
    field_simp
  have hx1 : Tendsto (fun p => x p / √(ell p) / √(ell p)) atTop (𝓝 0) := by
    simpa using hx.div_atTop hs
  -- `u/√ℓ → 1`
  have hur : Tendsto (fun p => u p / √(ell p)) atTop (𝓝 1) := by
    have h := hr.sub hx1
    rw [sub_zero] at h
    refine h.congr fun p => ?_
    simp only [hu, cutoff]
    ring
  have hutop : Tendsto u atTop atTop := by
    have h := hur.pos_mul_atTop one_pos hs
    refine h.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with p hp
    field_simp
  -- the exponent
  have hexp : Tendsto (fun p => -(u p)^2/2 - (-(ell p)/2 - c/2 + x p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => √(ell p) * (√(ell p + c) - √(ell p))) atTop (𝓝 (c/2)) := by
      have h2 := (tendsto_const_nhds (x := c)).div (hr.add_const 1) (by norm_num)
      rw [show c/(1+1) = c/2 by norm_num] at h2
      refine h2.congr' ?_
      filter_upwards [hell.eventually_gt_atTop 0, hell.eventually_ge_atTop (-c)] with p h3 h4
      have e1 : √(ell p) * √(ell p) = ell p := mul_self_sqrt h3.le
      have e2 : √(ell p + c) * √(ell p + c) = ell p + c := mul_self_sqrt (by linarith)
      have e3 : 0 < √(ell p) := sqrt_pos.mpr h3
      have e4 : 0 ≤ √(ell p + c) := sqrt_nonneg _
      simp only [Pi.div_apply]
      rw [div_eq_iff (by positivity)]
      field_simp
      nlinarith
    have h3 : Tendsto (fun p => x p / √(ell p) * ((√(ell p) * (√(ell p + c) - √(ell p))) / √(ell p)))
        atTop (𝓝 0) := by
      simpa using hx.mul (h1.div_atTop hs)
    have h4 : Tendsto (fun p => (x p / √(ell p))^2 / 2) atTop (𝓝 0) := by
      simpa using (hx.pow 2).div_const 2
    have h5 := h3.sub h4
    rw [sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [hell.eventually_gt_atTop 0, hell.eventually_ge_atTop (-c)] with p h6 h7
    have e1 : √(ell p) * √(ell p) = ell p := mul_self_sqrt h6.le
    have e2 : √(ell p + c) ^ 2 = ell p + c := sq_sqrt (by linarith)
    have e3 : 0 < √(ell p) := sqrt_pos.mpr h6
    simp only [hu, cutoff]
    have e4 : (√(ell p + c) - x p / √(ell p))^2 =
        ell p + c - 2 * √(ell p + c) * (x p / √(ell p)) + (x p / √(ell p))^2 := by
      rw [sub_sq, e2]
    rw [e4]
    field_simp
    ring
  have hexp' : Tendsto (fun p => exp (-(u p)^2/2) / exp (-(ell p)/2 - c/2 + x p)) atTop (𝓝 1) := by
    have h := (continuous_exp.tendsto _).comp hexp
    rw [exp_zero] at h
    exact h.congr fun p => by simp only [Function.comp]; rw [exp_sub]
  have hinv : Tendsto (fun p => √(ell p) / u p) atTop (𝓝 1) := by
    have h := hur.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun p => inv_div _ _
  have hlow : Tendsto (fun p => (√(ell p) / u p) * (1 - 1/(u p)^2) *
      (exp (-(u p)^2/2) / exp (-(ell p)/2 - c/2 + x p))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p => 1 - 1/(u p)^2) atTop (𝓝 (1-0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hutop))
    simpa using (hinv.mul h1).mul hexp'
  have hup : Tendsto (fun p => (√(ell p) / u p) *
      (exp (-(u p)^2/2) / exp (-(ell p)/2 - c/2 + x p))) atTop (𝓝 1) := by
    simpa using hinv.mul hexp'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hutop.eventually_ge_atTop 2, hs.eventually_gt_atTop 0] with p h1 h2
    have hπ : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
    have hu0 : 0 < u p := by linarith
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mills_bounds h1).1
    field_simp
  · filter_upwards [hutop.eventually_ge_atTop 2, hs.eventually_gt_atTop 0] with p h1 h2
    have hπ : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
    have hu0 : 0 < u p := by linarith
    rw [div_le_iff₀ (by positivity)]
    refine (mills_bounds h1).2.trans (le_of_eq ?_)
    field_simp

/-- `a H(c) e^x` in the normalization of the Gaussian density. -/
theorem parA_mul_cascade {p k : ℕ} (hL : 0 < parL p k) (hl : 0 < parEll p k) (c x : ℝ) :
    parA p k * cascadeParameter c * exp x =
      (√(2*π))⁻¹ * (√(parEll p k))⁻¹ * exp (-(parEll p k)/2 - c/2 + x) := by
  have h1 : exp (-(parEll p k)/2) = (√(parL p k))⁻¹ := by
    have : exp (parEll p k) = parL p k := exp_log hL
    rw [neg_div, exp_neg, ← this, ← exp_half]
  have h2 : √(4*π) = √2 * √(2*π) := by rw [← sqrt_mul two_pos.le]; congr 1; ring
  rw [exp_add, exp_sub, h1]
  unfold parA cascadeParameter
  rw [sqrt_div two_pos.le, sqrt_mul hL.le, h2, neg_div, exp_neg]
  have h3 : 0 < √(parL p k) := sqrt_pos.mpr hL
  have h4 : 0 < √(parEll p k) := sqrt_pos.mpr hl
  have h5 : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
  field_simp

/-- The Mills-ratio asymptotic, uniformly on `I_ℓ = [-2, 2 ln ℓ + 3]`. -/
theorem mills_uniform {k : ℕ → ℕ} (hL : Tendsto (fun p => parL p (k p)) atTop atTop) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in atTop, ∀ x ∈ Set.Icc (-2) (2 * log (parEll p (k p)) + 3),
      |standardGaussianTail (cutoff (parEll p (k p)) c x) /
        (parA p (k p) * cascadeParameter c * exp x) - 1| ≤ ε := by
  refine eventually_forall_of_seq (α := fun _ => ℝ) fun x => ?_
  have hell := parEll_tendsto hL
  -- clamp the sequence to the interval so that it always obeys the growth bound
  let y : ℕ → ℝ := fun p => max (-2) (min (x p) (2 * log (parEll p (k p)) + 3))
  have hy : Tendsto (fun p => y p / √(parEll p (k p))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (2 * log t + 3)/√t) atTop (𝓝 0) := by
      have h2 := ((log_pow_div_sqrt 1).const_mul 2).add
        ((tendsto_const_nhds (x := (3:ℝ))).div_atTop tendsto_sqrt_atTop)
      rw [mul_zero, zero_add] at h2
      refine h2.congr fun t => ?_
      rw [pow_one]; ring
    have h3 : Tendsto (fun t : ℝ => -2/√t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h3.comp hell) (h1.comp hell) ?_ ?_
    · filter_upwards with p
      simp only [Function.comp]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)
    · filter_upwards [hell.eventually_ge_atTop 1] with p hp
      simp only [Function.comp]
      refine div_le_div_of_nonneg_right (max_le ?_ (min_le_right _ _)) (sqrt_nonneg _)
      linarith [log_nonneg hp]
  have h := mills_scalar_limit c hell hy
  have h2 := h.eventually (Metric.closedBall_mem_nhds 1 hε)
  filter_upwards [h2, hL.eventually_gt_atTop 0, hell.eventually_gt_atTop 0] with p h3 h4 h5 hx
  have hyx : y p = x p := by simp only [y]; rw [min_eq_left hx.2, max_eq_right hx.1]
  rw [hyx, ← parA_mul_cascade h4 h5] at h3
  simpa [Real.dist_eq] using h3

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
