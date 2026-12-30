import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.RegularityKKT
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 4, Proposition 2, and Theorem 5: Logarithmic Mean, Monotone Rate Transforms, and Uniform $L^2$ Survival Approximation

Formalizes:
- Reciprocal logarithmic mean `recLogMean u v = ∫ z in (0 : ℝ)..1, (z * u + (1 - z) * v)⁻¹`,
  its identity `Real.log (u / v) = recLogMean u v * (u - v)`,
  the elementary bound `recLogMean u v * max u v ≤ 2 + 2 * |Real.log (u / v)|`,
  and the derivative lower bound `deriv (fun t => recLogMean (F t) (G t)) t ≥ 1`
  when `-F' ≥ F²` and `-G' ≥ G²`.
- Lemma 4 (`lem:ibp-boundary`): Vanishing of boundary terms at `0` and `∞` and Fubini
  integrability justification (using `absLogExpMoment = 𝔼[|log E|]`).
- Proposition 2 (`prop:monotone-transforms`): Strict monotonicity of the weighted rate
  transforms `𝒯_a(P) = c⁻¹ ∑ p_i / (r_i² + a²)` for every `a ≥ 0`.
- Theorem 5 (`thm:l2-survival`): Uniform unweighted $L^2$ survival-function approximation
  `∫₀^∞ [S(t) - c E₁(λ t)]² dt ≤ 4 c` for all `0 < λ ≤ 1`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Reciprocal Logarithmic Mean -/

/-- Reciprocal logarithmic mean `ℓ(u, v) = ∫₀¹ (z u + (1 - z) v)⁻¹ dz` for `u, v > 0`.
Closed form: `if u = v then u⁻¹ else Real.log (u / v) / (u - v)`. -/
noncomputable def recLogMean (u v : ℝ) : ℝ :=
  if u = v then u⁻¹ else Real.log (u / v) / (u - v)

/-- The exponential integral `E₁(z) = ∫_z^∞ e^{-v} / v dv`. -/
noncomputable def expIntE1 (z : ℝ) : ℝ :=
  ∫ v in Ioi z, Real.exp (-v) / v

lemma recLogMean_symm (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    recLogMean u v = recLogMean v u := by
  unfold recLogMean
  by_cases huv : u = v
  · simp [huv]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    rw [show v / u = (u / v)⁻¹ by field_simp, Real.log_inv]
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hsub' : v - u ≠ 0 := sub_ne_zero.mpr hvu
    field_simp
    ring

lemma recLogMean_mul_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    recLogMean u v * (u - v) = Real.log (u / v) := by
  unfold recLogMean
  by_cases huv : u = v
  · subst huv; simp [div_self hu.ne']
  · simp only [huv, ↓reduceIte]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr huv)

lemma recLogMean_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < recLogMean u v := by
  unfold recLogMean
  split_ifs with huv
  · exact inv_pos.mpr hu
  · rcases lt_or_gt_of_ne huv with hlt | hgt
    · have h1 : Real.log (u / v) < 0 := Real.log_neg (div_pos hu hv) ((div_lt_one hv).mpr hlt)
      have h2 : u - v < 0 := sub_neg.mpr hlt
      exact div_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < Real.log (u / v) := Real.log_pos ((one_lt_div hv).mpr hgt)
      have h2 : 0 < u - v := sub_pos.mpr hgt
      exact div_pos h1 h2

lemma recLogMean_eq_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    recLogMean u v = ∫ z in (0 : ℝ)..1, (z * u + (1 - z) * v)⁻¹ := by
  unfold recLogMean
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have heq : ∀ z : ℝ, (z * u + (1 - z) * u)⁻¹ = u⁻¹ := fun z => by congr 1; ring
    simp [heq]
  · simp only [huv, ↓reduceIte]
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
    let F : ℝ → ℝ := fun z => Real.log (z * u + (1 - z) * v) / (u - v)
    have hpos : ∀ z ∈ uIcc (0 : ℝ) 1, 0 < z * u + (1 - z) * v := by
      intro z hz
      rw [uIcc_of_le zero_le_one] at hz
      have h1 : 0 ≤ z * u := mul_nonneg hz.1 hu.le
      have h2 : 0 ≤ (1 - z) * v := mul_nonneg (sub_nonneg.mpr hz.2) hv.le
      by_cases hz0 : z = 0
      · subst hz0; simpa using hv
      · have hzpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
        linarith [mul_pos hzpos hu]
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((z * u + (1 - z) * v)⁻¹) z := by
      intro z hz
      have hlin : HasDerivAt (fun w => w * u + (1 - w) * v) (u - v) z := by
        have h1 := (hasDerivAt_id z).mul_const u
        have h2 := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).mul_const v
        convert h1.add h2 using 1
        · ext w; simp
        · ring
      have hlog := hlin.log (hpos z hz).ne'
      have hdiv := hlog.div_const (u - v)
      convert hdiv using 1
      field_simp [hsub]
    have hcont : ContinuousOn (fun z => (z * u + (1 - z) * v)⁻¹) (uIcc 0 1) := by
      refine ContinuousOn.inv₀
        ((continuousOn_id.mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
        fun z hz => (hpos z hz).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    dsimp [F]
    simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add]
    rw [← sub_div, ← Real.log_div hu.ne' hv.ne']

lemma recLogMean_le_inv_min {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    recLogMean u v ≤ (min u v)⁻¹ := by
  rw [recLogMean_eq_integral hu hv]
  have hm : 0 < min u v := lt_min hu hv
  have hcont : ContinuousOn (fun z : ℝ => (z * u + (1 - z) * v)⁻¹) (Icc 0 1) := by
    refine ContinuousOn.inv₀
      ((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
      fun z hz => ?_
    have hge : min u v ≤ z * u + (1 - z) * v := by
      have h1 : z * min u v ≤ z * u := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
      have h2 : (1 - z) * min u v ≤ (1 - z) * v :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
      linarith
    exact (lt_of_lt_of_le hm hge).ne'
  calc ∫ z in (0 : ℝ)..1, (z * u + (1 - z) * v)⁻¹
      ≤ ∫ _z in (0 : ℝ)..1, (min u v)⁻¹ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun z hz => ?_
        have hge : min u v ≤ z * u + (1 - z) * v := by
          have h1 : z * min u v ≤ z * u := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
          have h2 : (1 - z) * min u v ≤ (1 - z) * v :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
          linarith
        exact inv_anti₀ hm hge
    _ = (min u v)⁻¹ := by simp

/-- **Lemma 4 (Elementary Logarithmic-Mean Bound, eq. (31)):**
For any `u, v > 0`, `ℓ(u, v) * max(u, v) ≤ 2 + 2 * |log(u / v)|`. -/
theorem recLogMean_mul_max_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    recLogMean u v * max u v ≤ 2 + 2 * |Real.log (u / v)| := by
  let M := max u v
  let m := min u v
  have hm_pos : 0 < m := lt_min hu hv
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (min_le_max)
  by_cases hratio : M ≤ 2 * m
  · have h1 := recLogMean_le_inv_min hu hv
    have h2 : recLogMean u v * M ≤ m⁻¹ * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
    have h3 : m⁻¹ * M ≤ 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hm_pos]; linarith
    linarith [abs_nonneg (Real.log (u / v))]
  · push Not at hratio
    have hne : u ≠ v := by intro h; subst h; simp [M, m] at hratio; linarith
    have hMm : M = max u v ∧ m = min u v := ⟨rfl, rfl⟩
    have hell : recLogMean u v = Real.log (M / m) / (M - m) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [recLogMean_symm u v hu hv]
        unfold recLogMean
        simp only [Ne.symm hne, ↓reduceIte, M, m, max_eq_right hlt.le, min_eq_left hlt.le]
      · unfold recLogMean
        simp only [hne, ↓reduceIte, M, m, max_eq_left hgt.le, min_eq_right hgt.le]
    have habs : Real.log (M / m) = |Real.log (u / v)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [M, m, max_eq_right hlt.le, min_eq_left hlt.le]
        have hneg : Real.log (u / v) < 0 := Real.log_neg (div_pos hu hv) ((div_lt_one hv).mpr hlt)
        rw [abs_of_neg hneg, ← Real.log_inv, inv_div]
      · simp only [M, m, max_eq_left hgt.le, min_eq_right hgt.le]
        have hpos : 0 < Real.log (u / v) := Real.log_pos ((one_lt_div hv).mpr hgt)
        rw [abs_of_pos hpos]
    have hsub_pos : 0 < M - m := by linarith
    have hfrac : M / (M - m) ≤ 2 := by
      rw [div_le_iff₀ hsub_pos]; linarith
    rw [hell, habs]
    have heq : |Real.log (u / v)| / (M - m) * M = (M / (M - m)) * |Real.log (u / v)| := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right hfrac (abs_nonneg (Real.log (u / v)))
    linarith

/-- Derivative formula for `t ↦ recLogMean (F t) (G t)` via the integral representation. -/
theorem hasDerivAt_recLogMean_comp {F G : ℝ → ℝ} {t F' G' : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t)
    (hFpos : 0 < F t) (hGpos : 0 < G t) :
    HasDerivAt (fun s => recLogMean (F s) (G s))
      (∫ z in (0 : ℝ)..1, -(z * F' + (1 - z) * G') / (z * F t + (1 - z) * G t) ^ 2) t := by
  -- Use the neighborhood where F > 0 and G > 0, and differentiate under the integral sign on [0, 1]
  have hF_ev : ∀ᶠ s in 𝓝 t, 0 < F s := hF.continuousAt.eventually (lt_mem_nhds hFpos)
  have hG_ev : ∀ᶠ s in 𝓝 t, 0 < G s := hG.continuousAt.eventually (lt_mem_nhds hGpos)
  have heq : (fun s => recLogMean (F s) (G s)) =ᶠ[𝓝 t]
      fun s => ∫ z in (0 : ℝ)..1, (z * F s + (1 - z) * G s)⁻¹ := by
    filter_upwards [hF_ev, hG_ev] with s hFs hGs
    exact recLogMean_eq_integral hFs hGs
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  -- Direct differentiation of ∫₀¹ (z F(s) + (1 - z) G(s))⁻¹ dz at s = t
  -- Even simpler: prove via the closed form? No, at F t = G t the closed form has 0/0!
  -- So differentiating under the integral sign on compact [0, 1] is much cleaner.
  -- Choose ε > 0 such that on ball t ε, F s ≥ F t / 2, G s ≥ G t / 2, and |F' s|, |G' s|?
  -- Wait: we only assumed HasDerivAt at t (not on a ball)!
  -- With only HasDerivAt at t, we can prove HasDerivAt directly from the difference quotient!
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ s in 𝓝[≠] t,
      slope (fun s => ∫ z in (0 : ℝ)..1, (z * F s + (1 - z) * G s)⁻¹) t s =
      ∫ z in (0 : ℝ)..1,
        -(z * slope F t s + (1 - z) * slope G t s) /
          ((z * F s + (1 - z) * G s) * (z * F t + (1 - z) * G t)) := by
    filter_upwards [nhdsWithin_le_nhds (hF_ev.and hG_ev), self_mem_nhdsWithin] with s ⟨hFs, hGs⟩ hne
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hne
    have hcont_s : ContinuousOn (fun z : ℝ => (z * F s + (1 - z) * G s)⁻¹) (Icc 0 1) := by
      refine ContinuousOn.inv₀
        ((continuousOn_id.mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
        fun z hz => ?_
      have hm := lt_min hFs hGs
      have h1 : z * min (F s) (G s) ≤ z * F s := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
      have h2 : (1 - z) * min (F s) (G s) ≤ (1 - z) * G s :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
      exact (by linarith : 0 < z * F s + (1 - z) * G s).ne'
    have hcont_t : ContinuousOn (fun z : ℝ => (z * F t + (1 - z) * G t)⁻¹) (Icc 0 1) := by
      refine ContinuousOn.inv₀
        ((continuousOn_id.mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))
        fun z hz => ?_
      have hm := lt_min hFpos hGpos
      have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
      have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
      exact (by linarith : 0 < z * F t + (1 - z) * G t).ne'
    rw [slope_def_field, ← intervalIntegral.integral_sub
      (hcont_s.intervalIntegrable_of_Icc zero_le_one)
      (hcont_t.intervalIntegrable_of_Icc zero_le_one),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    have hWs : 0 < z * F s + (1 - z) * G s := by
      have := lt_min hFs hGs
      have h1 : z * min (F s) (G s) ≤ z * F s := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
      have h2 : (1 - z) * min (F s) (G s) ≤ (1 - z) * G s :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
      linarith
    have hWt : 0 < z * F t + (1 - z) * G t := by
      have := lt_min hFpos hGpos
      have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
      have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
      linarith
    simp only [slope_def_field]
    field_simp [hWs.ne', hWt.ne', hst]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
  -- Dominated convergence on [0, 1] as s → t (s ≠ t)
  have hF_sl : Tendsto (slope F t) (𝓝[≠] t) (𝓝 F') := hasDerivAt_iff_tendsto_slope.mp hF
  have hG_sl : Tendsto (slope G t) (𝓝[≠] t) (𝓝 G') := hasDerivAt_iff_tendsto_slope.mp hG
  let m₀ := min (F t) (G t) / 2
  have hm₀ : 0 < m₀ := half_pos (lt_min hFpos hGpos)
  let M_sl := |F'| + |G'| + 2
  have hM_sl : 0 < M_sl := by positivity
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M_sl / m₀ ^ 2) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [nhdsWithin_le_nhds (hF_ev.and hG_ev)] with s ⟨hFs, hGs⟩
    have hcont : ContinuousOn (fun z : ℝ =>
        -(z * slope F t s + (1 - z) * slope G t s) /
          ((z * F s + (1 - z) * G s) * (z * F t + (1 - z) * G t))) (Icc 0 1) := by
      refine ContinuousOn.div
        (((continuousOn_id.mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).neg)
        (((continuousOn_id.mul continuousOn_const).add
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).mul
          ((continuousOn_id.mul continuousOn_const).add
            ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)))
        fun z hz => ?_
      have hWs : 0 < z * F s + (1 - z) * G s := by
        have := lt_min hFs hGs
        have h1 : z * min (F s) (G s) ≤ z * F s := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
        have h2 : (1 - z) * min (F s) (G s) ≤ (1 - z) * G s :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
        linarith
      have hWt : 0 < z * F t + (1 - z) * G t := by
        have := lt_min hFpos hGpos
        have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
        have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
        linarith
      exact mul_ne_zero hWs.ne' hWt.ne'
    exact hcont.aestronglyMeasurable measurableSet_Icc |>.mono_set (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
  · have hF_ge : ∀ᶠ s in 𝓝[≠] t, m₀ ≤ F s :=
      nhdsWithin_le_nhds (hF.continuousAt.eventually (le_mem_nhds (show m₀ < F t by
        dsimp only [m₀]; linarith [min_le_left (F t) (G t), lt_min hFpos hGpos])))
    have hG_ge : ∀ᶠ s in 𝓝[≠] t, m₀ ≤ G s :=
      nhdsWithin_le_nhds (hG.continuousAt.eventually (le_mem_nhds (show m₀ < G t by
        dsimp only [m₀]; linarith [min_le_right (F t) (G t), lt_min hFpos hGpos])))
    have hF_bd : ∀ᶠ s in 𝓝[≠] t, |slope F t s| ≤ |F'| + 1 := by
      filter_upwards [hF_sl.eventually (Metric.ball_mem_nhds F' one_pos)] with s hs
      rw [Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub (slope F t s) F']
    have hG_bd : ∀ᶠ s in 𝓝[≠] t, |slope G t s| ≤ |G'| + 1 := by
      filter_upwards [hG_sl.eventually (Metric.ball_mem_nhds G' one_pos)] with s hs
      rw [Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub (slope G t s) G']
    filter_upwards [hF_ge, hG_ge, hF_bd, hG_bd] with s hFs hGs hFsl hGsl
    filter_upwards with z hz
    rw [uIoc_of_le zero_le_one] at hz
    have hz0 : 0 ≤ z := hz.1.le
    have hz1 : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
    have hWs : m₀ ≤ z * F s + (1 - z) * G s := by nlinarith
    have hWt : m₀ ≤ z * F t + (1 - z) * G t := by
      have : m₀ ≤ F t := by dsimp only [m₀]; have := min_le_left (F t) (G t); linarith [lt_min hFpos hGpos]
      have : m₀ ≤ G t := by dsimp only [m₀]; have := min_le_right (F t) (G t); linarith [lt_min hFpos hGpos]
      nlinarith
    have hnum : |-(z * slope F t s + (1 - z) * slope G t s)| ≤ M_sl := by
      rw [abs_neg]
      calc |z * slope F t s + (1 - z) * slope G t s|
          ≤ |z * slope F t s| + |(1 - z) * slope G t s| := abs_add_le _ _
        _ = z * |slope F t s| + (1 - z) * |slope G t s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg hz1]
        _ ≤ 1 * (|F'| + 1) + 1 * (|G'| + 1) := by nlinarith [abs_nonneg (slope F t s), abs_nonneg (slope G t s)]
        _ = M_sl := by dsimp [M_sl]; ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le hm₀ hWs) (lt_of_lt_of_le hm₀ hWt))]
    calc |-(z * slope F t s + (1 - z) * slope G t s)| /
          ((z * F s + (1 - z) * G s) * (z * F t + (1 - z) * G t))
        ≤ M_sl / (m₀ * m₀) :=
          div_le_div₀ hM_sl.le hnum (mul_pos hm₀ hm₀) (mul_le_mul hWs hWt hm₀.le (lt_of_lt_of_le hm₀ hWs).le)
      _ = M_sl / m₀ ^ 2 := by rw [sq]
  · filter_upwards with z hz
    rw [uIoc_of_le zero_le_one] at hz
    have hWt : 0 < z * F t + (1 - z) * G t := by
      have := lt_min hFpos hGpos
      have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1.le
      have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
      linarith
    have hnum_t : Tendsto (fun s => -(z * slope F t s + (1 - z) * slope G t s)) (𝓝[≠] t)
        (𝓝 (-(z * F' + (1 - z) * G'))) :=
      ((hF_sl.const_mul z).add (hG_sl.const_mul (1 - z))).neg
    have hden_t : Tendsto (fun s => (z * F s + (1 - z) * G s) * (z * F t + (1 - z) * G t))
        (𝓝[≠] t) (𝓝 ((z * F t + (1 - z) * G t) ^ 2)) := by
      rw [sq]
      exact (((hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul z).add
        ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (1 - z))).mul_const _
    exact hnum_t.div hden_t (pow_ne_zero 2 hWt.ne')

/-- Whenever `-F'(t) ≥ F(t)²` and `-G'(t) ≥ G(t)²`, the derivative of `t ↦ ℓ(F(t), G(t))` is `≥ 1`. -/
theorem recLogMean_deriv_ge_one {F G : ℝ → ℝ} {t F' G' : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t)
    (hFpos : 0 < F t) (hGpos : 0 < G t)
    (hFsq : F t ^ 2 ≤ -F') (hGsq : G t ^ 2 ≤ -G') :
    1 ≤ deriv (fun s => recLogMean (F s) (G s)) t := by
  rw [(hasDerivAt_recLogMean_comp hF hG hFpos hGpos).deriv]
  have hcont : ContinuousOn (fun z : ℝ => -(z * F' + (1 - z) * G') / (z * F t + (1 - z) * G t) ^ 2) (Icc 0 1) := by
    refine ContinuousOn.div
      (((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).neg)
      (((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).pow 2)
      fun z hz => ?_
    have := lt_min hFpos hGpos
    have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
    have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
    have hpos : 0 < z * F t + (1 - z) * G t := by linarith
    exact pow_ne_zero 2 hpos.ne'
  calc (1 : ℝ) = ∫ _z in (0 : ℝ)..1, (1 : ℝ) := by simp
    _ ≤ ∫ z in (0 : ℝ)..1, -(z * F' + (1 - z) * G') / (z * F t + (1 - z) * G t) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc zero_le_one) fun z hz => ?_
        have hWt : 0 < z * F t + (1 - z) * G t := by
          have := lt_min hFpos hGpos
          have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
          have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
          linarith
        rw [le_div_iff₀ (sq_pos_of_pos hWt), one_mul]
        -- Convexity of x ↦ x²: (z F + (1 - z) G)² ≤ z F² + (1 - z) G² ≤ - (z F' + (1 - z) G')
        have hconv : (z * F t + (1 - z) * G t) ^ 2 ≤ z * F t ^ 2 + (1 - z) * G t ^ 2 := by
          have hdiff : z * F t ^ 2 + (1 - z) * G t ^ 2 - (z * F t + (1 - z) * G t) ^ 2 =
              z * (1 - z) * (F t - G t) ^ 2 := by ring
          have hnn : 0 ≤ z * (1 - z) * (F t - G t) ^ 2 :=
            mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg _)
          linarith
        have hlin : z * F t ^ 2 + (1 - z) * G t ^ 2 ≤ -(z * F' + (1 - z) * G') := by
          have h1 : z * F t ^ 2 ≤ z * (-F') := mul_le_mul_of_nonneg_left hFsq hz.1
          have h2 : (1 - z) * G t ^ 2 ≤ (1 - z) * (-G') :=
            mul_le_mul_of_nonneg_left hGsq (sub_nonneg.mpr hz.2)
          linarith
        exact hconv.trans hlin

/-- Whenever `F'(t) < 0` and `G'(t) < 0`, the derivative of `t ↦ ℓ(F(t), G(t))` is strictly positive. -/
theorem recLogMean_deriv_pos {F G : ℝ → ℝ} {t F' G' : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t)
    (hFpos : 0 < F t) (hGpos : 0 < G t)
    (hFneg : F' < 0) (hGneg : G' < 0) :
    0 < deriv (fun s => recLogMean (F s) (G s)) t := by
  rw [(hasDerivAt_recLogMean_comp hF hG hFpos hGpos).deriv]
  have hmin : 0 < min (-F') (-G') := lt_min (neg_pos.mpr hFneg) (neg_pos.mpr hGneg)
  have hmax : 0 < max (F t) (G t) := lt_max_of_lt_left hFpos
  let c₀ := min (-F') (-G') / (max (F t) (G t)) ^ 2
  have hc₀ : 0 < c₀ := div_pos hmin (sq_pos_of_pos hmax)
  have hcont : ContinuousOn (fun z : ℝ => -(z * F' + (1 - z) * G') / (z * F t + (1 - z) * G t) ^ 2) (Icc 0 1) := by
    refine ContinuousOn.div
      (((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).neg)
      (((continuousOn_id.mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).pow 2)
      fun z hz => ?_
    have := lt_min hFpos hGpos
    have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
    have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
    have hpos : 0 < z * F t + (1 - z) * G t := by linarith
    exact pow_ne_zero 2 hpos.ne'
  calc 0 < c₀ := hc₀
    _ = ∫ _z in (0 : ℝ)..1, c₀ := by simp
    _ ≤ ∫ z in (0 : ℝ)..1, -(z * F' + (1 - z) * G') / (z * F t + (1 - z) * G t) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc zero_le_one) fun z hz => ?_
        have hWt_pos : 0 < z * F t + (1 - z) * G t := by
          have := lt_min hFpos hGpos
          have h1 : z * min (F t) (G t) ≤ z * F t := mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
          have h2 : (1 - z) * min (F t) (G t) ≤ (1 - z) * G t :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
          linarith
        have hWt_le : z * F t + (1 - z) * G t ≤ max (F t) (G t) := by
          have h1 : z * F t ≤ z * max (F t) (G t) := mul_le_mul_of_nonneg_left (le_max_left _ _) hz.1
          have h2 : (1 - z) * G t ≤ (1 - z) * max (F t) (G t) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hz.2)
          linarith
        have hnum_ge : min (-F') (-G') ≤ -(z * F' + (1 - z) * G') := by
          have h1 : z * min (-F') (-G') ≤ z * (-F') :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1
          have h2 : (1 - z) * min (-F') (-G') ≤ (1 - z) * (-G') :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2)
          linarith
        exact div_le_div₀ (hmin.le.trans hnum_ge) hnum_ge (sq_pos_of_pos hWt_pos) (sq_le_sq' (by linarith) hWt_le)

/-! ### Basic Properties of `expIntE1` and `finiteOutputPdf` Derivatives -/

lemma integrable_exp_div_Ioi {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun v => Real.exp (-v) / v) (Ioi z) := by
  have hmeas : Measurable (fun v => Real.exp (-v) / v) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) z).const_mul z⁻¹).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : z < v := hv
  have hv_pos : 0 < v := lt_trans hz hv'
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hv_pos.le), div_eq_mul_inv, mul_comm z⁻¹]
  simpa [neg_one_mul] using mul_le_mul_of_nonneg_left (inv_anti₀ hz hv'.le) (Real.exp_nonneg (-v))

lemma expIntE1_le_exp_div {z : ℝ} (hz : 0 < z) :
    expIntE1 z ≤ Real.exp (-z) / z := by
  unfold expIntE1
  have hdom : IntegrableOn (fun v => z⁻¹ * Real.exp (-1 * v)) (Ioi z) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) z).const_mul z⁻¹
  calc ∫ v in Ioi z, Real.exp (-v) / v
      ≤ ∫ v in Ioi z, z⁻¹ * Real.exp (-1 * v) := by
        refine setIntegral_mono_on (integrable_exp_div_Ioi hz) hdom measurableSet_Ioi fun v hv => ?_
        have hv' : z < v := hv
        rw [div_eq_mul_inv, mul_comm z⁻¹, neg_one_mul]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hz hv'.le) (Real.exp_nonneg (-v))
    _ = z⁻¹ * (∫ v in Ioi z, Real.exp (-1 * v)) := integral_const_mul _ _
    _ = Real.exp (-z) / z := by
        rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
        field_simp [hz.ne']

lemma expIntE1_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ expIntE1 z :=
  setIntegral_nonneg measurableSet_Ioi fun _ hv => div_nonneg (Real.exp_nonneg _) (lt_trans hz hv).le

lemma hasDerivAt_expIntE1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt expIntE1 (-(Real.exp (-z) / z)) z := by
  -- expIntE1 z = expIntE1 (z/2) - ∫_{z/2}^z (e^{-v}/v) dv
  have heq : expIntE1 =ᶠ[𝓝 z] fun w => expIntE1 (z / 2) - ∫ v in (z / 2)..w, Real.exp (-v) / v := by
    filter_upwards [eventually_gt_nhds (half_lt_self hz)] with w hw
    have hw_pos : 0 < w := lt_trans (half_pos hz) hw
    have hsplit : ∫ v in Ioi (z / 2), Real.exp (-v) / v =
        (∫ v in Ioc (z / 2) w, Real.exp (-v) / v) + ∫ v in Ioi w, Real.exp (-v) / v := by
      have hunion : Ioc (z / 2) w ∪ Ioi w = Ioi (z / 2) := Ioc_union_Ioi_eq_Ioi hw.le
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrable_exp_div_Ioi (half_pos hz)).mono_set (Ioc_subset_Ioi_self))
        (integrable_exp_div_Ioi hw_pos)]
    unfold expIntE1
    rw [intervalIntegral.integral_of_le hw.le]
    linarith
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hcont : ContinuousAt (fun v => Real.exp (-v) / v) z :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hz.ne'
  have hint : ∀ᶠ w in 𝓝 z, IntervalIntegrable (fun v => Real.exp (-v) / v) volume (z / 2) w := by
    filter_upwards [eventually_gt_nhds (half_lt_self hz)] with w hw
    have hcontOn : ContinuousOn (fun v => Real.exp (-v) / v) (Icc (z / 2) w) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun v hv => (lt_of_lt_of_le (half_pos hz) hv.1).ne'
    exact hcontOn.intervalIntegrable_of_Icc hw.le
  have hsm : StronglyMeasurableAtFilter (fun v => Real.exp (-v) / v) (𝓝 z) volume :=
    (by fun_prop : Measurable (fun v : ℝ => Real.exp (-v) / v)).stronglyMeasurable.stronglyMeasurableAtFilter
  have hd := intervalIntegral.integral_hasDerivAt_right (hint.self_of_nhds) hsm hcont
  convert (hasDerivAt_const z (expIntE1 (z / 2))).sub hd using 1
  simp

lemma finiteOutputPdf_deriv_le_neg_sq {m : ℕ} (μ : FiniteRateInput m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (finiteOutputPdf μ) (-(∑ i, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * t))) t ∧
      (finiteOutputPdf μ t) ^ 2 ≤ ∑ i, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * t) := by
  have hderiv : HasDerivAt (finiteOutputPdf μ)
      (-(∑ i, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * t))) t := by
    unfold finiteOutputPdf expChannelPdf
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => by
      have he : HasDerivAt (fun s => Real.exp (-μ.r i * s)) (-μ.r i * Real.exp (-μ.r i * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ.r i)).exp
      exact he.const_mul (μ.p i * μ.r i)
    convert h using 1
    · ext s; refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hderiv, ?_⟩
  -- Cauchy-Schwarz: (∑ (√p_i r_i e^{-r_i t / 2}) (√p_i e^{-r_i t / 2}))²
  -- ≤ (∑ p_i r_i² e^{-r_i t}) (∑ p_i e^{-r_i t}) ≤ ∑ p_i r_i² e^{-r_i t}
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin m => Real.sqrt (μ.p i) * μ.r i * Real.exp (-μ.r i * t / 2))
    (fun i : Fin m => Real.sqrt (μ.p i) * Real.exp (-μ.r i * t / 2))
  have hlhs : ∑ i : Fin m, (Real.sqrt (μ.p i) * μ.r i * Real.exp (-μ.r i * t / 2)) *
      (Real.sqrt (μ.p i) * Real.exp (-μ.r i * t / 2)) = finiteOutputPdf μ t := by
    unfold finiteOutputPdf expChannelPdf
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (μ.p i) * Real.sqrt (μ.p i) = μ.p i := Real.mul_self_sqrt (μ.hp_pos i).le
    have hexp : Real.exp (-μ.r i * t / 2) * Real.exp (-μ.r i * t / 2) = Real.exp (-μ.r i * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.sqrt (μ.p i) * μ.r i * Real.exp (-μ.r i * t / 2)) *
          (Real.sqrt (μ.p i) * Real.exp (-μ.r i * t / 2))
        = (Real.sqrt (μ.p i) * Real.sqrt (μ.p i)) * μ.r i *
            (Real.exp (-μ.r i * t / 2) * Real.exp (-μ.r i * t / 2)) := by ring
      _ = μ.p i * (μ.r i * Real.exp (-μ.r i * t)) := by rw [hsq, hexp]; ring
  have hrhs1 : ∑ i : Fin m, (Real.sqrt (μ.p i) * μ.r i * Real.exp (-μ.r i * t / 2)) ^ 2 =
      ∑ i : Fin m, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (μ.p i) ^ 2 = μ.p i := Real.sq_sqrt (μ.hp_pos i).le
    have hexp : Real.exp (-μ.r i * t / 2) ^ 2 = Real.exp (-μ.r i * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (Real.sqrt (μ.p i) * μ.r i * Real.exp (-μ.r i * t / 2)) ^ 2
        = Real.sqrt (μ.p i) ^ 2 * μ.r i ^ 2 * Real.exp (-μ.r i * t / 2) ^ 2 := by ring
      _ = μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * t) := by rw [hsq, hexp]
  have hrhs2 : ∑ i : Fin m, (Real.sqrt (μ.p i) * Real.exp (-μ.r i * t / 2)) ^ 2 ≤ 1 := by
    calc ∑ i : Fin m, (Real.sqrt (μ.p i) * Real.exp (-μ.r i * t / 2)) ^ 2
        = ∑ i : Fin m, μ.p i * Real.exp (-μ.r i * t) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsq : Real.sqrt (μ.p i) ^ 2 = μ.p i := Real.sq_sqrt (μ.hp_pos i).le
          have hexp : Real.exp (-μ.r i * t / 2) ^ 2 = Real.exp (-μ.r i * t) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc (Real.sqrt (μ.p i) * Real.exp (-μ.r i * t / 2)) ^ 2
              = Real.sqrt (μ.p i) ^ 2 * Real.exp (-μ.r i * t / 2) ^ 2 := by ring
            _ = μ.p i * Real.exp (-μ.r i * t) := by rw [hsq, hexp]
      _ ≤ ∑ i : Fin m, μ.p i * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ.hp_pos i).le
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (μ.hr_pos i).le) ht)
      _ = 1 := by simp [μ.hp_sum]
  rw [hlhs, hrhs1] at hcs
  have hnn : 0 ≤ ∑ i : Fin m, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * t) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (μ.hp_pos i).le (sq_nonneg _)) (Real.exp_nonneg _)
  nlinarith

lemma kktRefDensity_deriv_le_neg_sq {c lam t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlam : 0 < lam) (ht : 0 < t) :
    HasDerivAt (kktRefDensity c lam) (-(lam + t⁻¹) * kktRefDensity c lam t) t ∧
      (kktRefDensity c lam t) ^ 2 ≤ (lam + t⁻¹) * kktRefDensity c lam t := by
  have hderiv : HasDerivAt (kktRefDensity c lam) (-(lam + t⁻¹) * kktRefDensity c lam t) t := by
    unfold kktRefDensity
    have he : HasDerivAt (fun s => c * Real.exp (-lam * s)) (-lam * (c * Real.exp (-lam * t))) t := by
      have h1 := ((hasDerivAt_id t).const_mul (-lam)).exp.const_mul c
      convert h1 using 1
      · ext s; simp
      · simp only [id_eq]; ring
    have hd := he.div (hasDerivAt_id t) ht.ne'
    convert hd using 1
    · ext s; simp [div_eq_mul_inv]
    · simp only [id_eq]; field_simp [ht.ne']; ring
  refine ⟨hderiv, ?_⟩
  have hg_pos : 0 < kktRefDensity c lam t := div_pos (mul_pos hc0 (Real.exp_pos _)) ht
  have hexp_le : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht.le)
  have hg_le : kktRefDensity c lam t ≤ lam + t⁻¹ := by
    unfold kktRefDensity
    have h1 : c * Real.exp (-lam * t) / t ≤ 1 / t := by
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith [Real.exp_pos (-lam * t)]
    linarith [one_div t]
  rw [sq]
  exact mul_le_mul_of_nonneg_right hg_le hg_pos.le

/-! ### Lemma 4: Boundary Terms and Fubini Justification -/

/-- Weighted rate transform `𝒯_a(μ, c) = c⁻¹ ∑ i, p_i / (r_i² + a²)`. -/
noncomputable def weightedRateTransform {m : ℕ} (μ : FiniteRateInput m) (c a : ℝ) : ℝ :=
  c⁻¹ * ∑ i, μ.p i / (μ.r i ^ 2 + a ^ 2)

/-- **Lemma 4 (Part 1, boundary vanishing at `∞` for Proposition 2):**
For two finite positive exponential mixtures `F = f₂/c₂` and `G = f₁/c₁`,
`ℓ(F(t), G(t)) * (H(t)² + a² Q(t)²) → 0` as `t → ∞`. -/
theorem prop2_boundary_tendsto_zero {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (a : ℝ) :
    let F := fun t => finiteOutputPdf μ₂ t / c₂
    let G := fun t => finiteOutputPdf μ₁ t / c₁
    let H := fun t =>
      (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t) -
      (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t)
    let Q := fun t =>
      (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)) -
      (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t))
    Tendsto (fun t => recLogMean (F t) (G t) * (H t ^ 2 + a ^ 2 * Q t ^ 2)) atTop (𝓝 0) := by
  intro F G H Q
  -- Let rmin = min of all rates in μ₁ and μ₂ (> 0)
  have hmin1 : ∃ r₁ > 0, ∀ j, r₁ ≤ μ₁.r j := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ μ₁.r Finset.univ_nonempty
    exact ⟨μ₁.r j₀, μ₁.hr_pos j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
  have hmin2 : ∃ r₂ > 0, ∀ i, r₂ ≤ μ₂.r i := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ μ₂.r Finset.univ_nonempty
    exact ⟨μ₂.r i₀, μ₂.hr_pos i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨r₁, hr₁, hr₁_le⟩ := hmin1
  obtain ⟨r₂, hr₂, hr₂_le⟩ := hmin2
  let rmin := min r₁ r₂
  have hrmin : 0 < rmin := lt_min hr₁ hr₂
  -- |H t| ≤ C_H * (F t + G t) and |Q t| ≤ C_Q * (F t + G t) for all t ≥ 0
  let CH := max (1 / r₂) (1 / r₁)
  let CQ := max (1 / r₂ ^ 3) (1 / r₁ ^ 3)
  have hCH : 0 < CH := lt_max_of_lt_left (div_pos one_pos hr₂)
  have hCQ : 0 < CQ := lt_max_of_lt_left (div_pos one_pos (pow_pos hr₂ 3))
  have hH_le : ∀ t ≥ 0, |H t| ≤ CH * (F t + G t) := by
    intro t _
    have h1 : |∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t| ≤
        CH * F t := by
      have hnn : 0 ≤ ∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (div_nonneg (μ₂.hp_pos i).le hc₂.le)
          (div_nonneg (μ₂.hr_pos i).le (by positivity))) (mul_nonneg (μ₂.hr_pos i).le (Real.exp_nonneg _))
      rw [abs_of_nonneg hnn]
      dsimp [F]; unfold finiteOutputPdf
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hri : r₂ ≤ μ₂.r i := hr₂_le i
      have hri_sq : 0 < μ₂.r i ^ 2 := sq_pos_of_pos (μ₂.hr_pos i)
      have hfrac : μ₂.r i / (μ₂.r i ^ 2 + a ^ 2) ≤ CH := by
        calc μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)
            ≤ μ₂.r i / μ₂.r i ^ 2 := div_le_div_of_nonneg_left (μ₂.hr_pos i).le hri_sq (by linarith [sq_nonneg a])
          _ = 1 / μ₂.r i := by field_simp [(μ₂.hr_pos i).ne']
          _ ≤ 1 / r₂ := one_div_le_one_div_of_le hr₂ hri
          _ ≤ CH := le_max_left _ _
      have hcoeff : 0 ≤ (μ₂.p i / c₂) * expChannelPdf (μ₂.r i) t :=
        mul_nonneg (div_nonneg (μ₂.hp_pos i).le hc₂.le) (mul_nonneg (μ₂.hr_pos i).le (Real.exp_nonneg _))
      calc (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t
          = (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * ((μ₂.p i / c₂) * expChannelPdf (μ₂.r i) t) := by ring
        _ ≤ CH * ((μ₂.p i / c₂) * expChannelPdf (μ₂.r i) t) := mul_le_mul_of_nonneg_right hfrac hcoeff
        _ = CH * (μ₂.p i * expChannelPdf (μ₂.r i) t / c₂) := by ring
    have h2 : |∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t| ≤
        CH * G t := by
      have hnn : 0 ≤ ∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t :=
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (div_nonneg (μ₁.hp_pos j).le hc₁.le)
          (div_nonneg (μ₁.hr_pos j).le (by positivity))) (mul_nonneg (μ₁.hr_pos j).le (Real.exp_nonneg _))
      rw [abs_of_nonneg hnn]
      dsimp [G]; unfold finiteOutputPdf
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hrj : r₁ ≤ μ₁.r j := hr₁_le j
      have hrj_sq : 0 < μ₁.r j ^ 2 := sq_pos_of_pos (μ₁.hr_pos j)
      have hfrac : μ₁.r j / (μ₁.r j ^ 2 + a ^ 2) ≤ CH := by
        calc μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)
            ≤ μ₁.r j / μ₁.r j ^ 2 := div_le_div_of_nonneg_left (μ₁.hr_pos j).le hrj_sq (by linarith [sq_nonneg a])
          _ = 1 / μ₁.r j := by field_simp [(μ₁.hr_pos j).ne']
          _ ≤ 1 / r₁ := one_div_le_one_div_of_le hr₁ hrj
          _ ≤ CH := le_max_right _ _
      have hcoeff : 0 ≤ (μ₁.p j / c₁) * expChannelPdf (μ₁.r j) t :=
        mul_nonneg (div_nonneg (μ₁.hp_pos j).le hc₁.le) (mul_nonneg (μ₁.hr_pos j).le (Real.exp_nonneg _))
      calc (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t
          = (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * ((μ₁.p j / c₁) * expChannelPdf (μ₁.r j) t) := by ring
        _ ≤ CH * ((μ₁.p j / c₁) * expChannelPdf (μ₁.r j) t) := mul_le_mul_of_nonneg_right hfrac hcoeff
        _ = CH * (μ₁.p j * expChannelPdf (μ₁.r j) t / c₁) := by ring
    dsimp [H]
    calc |(∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t) -
          (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t)|
        ≤ |∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t| +
          |∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t| := abs_sub _ _
      _ ≤ CH * F t + CH * G t := add_le_add h1 h2
      _ = CH * (F t + G t) := by ring
  have hQ_le : ∀ t ≥ 0, |Q t| ≤ CQ * (F t + G t) := by
    intro t _
    have h1 : |∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)| ≤ CQ * F t := by
      have hnn : 0 ≤ ∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (div_nonneg (μ₂.hp_pos i).le hc₂.le)
          (div_nonneg (μ₂.hr_pos i).le (by positivity))) (Real.exp_nonneg _)
      rw [abs_of_nonneg hnn]
      dsimp [F]; unfold finiteOutputPdf expChannelPdf
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hri : r₂ ≤ μ₂.r i := hr₂_le i
      have hri_sq : 0 < μ₂.r i ^ 2 := sq_pos_of_pos (μ₂.hr_pos i)
      have hfrac : μ₂.r i / (μ₂.r i ^ 2 + a ^ 2) ≤ CQ * μ₂.r i := by
        calc μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)
            ≤ μ₂.r i / μ₂.r i ^ 2 := div_le_div_of_nonneg_left (μ₂.hr_pos i).le hri_sq (by linarith [sq_nonneg a])
          _ = (1 / μ₂.r i ^ 2) * μ₂.r i := by field_simp [(μ₂.hr_pos i).ne']
          _ ≤ (1 / r₂ ^ 3) * μ₂.r i := by
              have hrle : μ₂.r i ≤ 1 := μ₂.hr_le_one i
              have hr2_pos : 0 < r₂ ^ 3 := pow_pos hr₂ 3
              have h1 : r₂ ^ 3 ≤ r₂ ^ 2 := by nlinarith [hr₂, hr₂_le i]
              have h2 : r₂ ^ 2 ≤ μ₂.r i ^ 2 := sq_le_sq' (by linarith) hri
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hr2_pos (h1.trans h2)) (μ₂.hr_pos i).le
          _ ≤ CQ * μ₂.r i := mul_le_mul_of_nonneg_right (le_max_left _ _) (μ₂.hr_pos i).le
      have hcoeff : 0 ≤ (μ₂.p i / c₂) * Real.exp (-μ₂.r i * t) :=
        mul_nonneg (div_nonneg (μ₂.hp_pos i).le hc₂.le) (Real.exp_nonneg _)
      calc (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)
          = (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * ((μ₂.p i / c₂) * Real.exp (-μ₂.r i * t)) := by ring
        _ ≤ (CQ * μ₂.r i) * ((μ₂.p i / c₂) * Real.exp (-μ₂.r i * t)) :=
            mul_le_mul_of_nonneg_right hfrac hcoeff
        _ = CQ * (μ₂.p i * (μ₂.r i * Real.exp (-μ₂.r i * t)) / c₂) := by ring
    have h2 : |∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t)| ≤ CQ * G t := by
      have hnn : 0 ≤ ∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (div_nonneg (μ₁.hp_pos j).le hc₁.le)
          (div_nonneg (μ₁.hr_pos j).le (by positivity))) (Real.exp_nonneg _)
      rw [abs_of_nonneg hnn]
      dsimp [G]; unfold finiteOutputPdf expChannelPdf
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hrj : r₁ ≤ μ₁.r j := hr₁_le j
      have hrj_sq : 0 < μ₁.r j ^ 2 := sq_pos_of_pos (μ₁.hr_pos j)
      have hfrac : μ₁.r j / (μ₁.r j ^ 2 + a ^ 2) ≤ CQ * μ₁.r j := by
        calc μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)
            ≤ μ₁.r j / μ₁.r j ^ 2 := div_le_div_of_nonneg_left (μ₁.hr_pos j).le hrj_sq (by linarith [sq_nonneg a])
          _ = (1 / μ₁.r j ^ 2) * μ₁.r j := by field_simp [(μ₁.hr_pos j).ne']
          _ ≤ (1 / r₁ ^ 3) * μ₁.r j := by
              have hrle : μ₁.r j ≤ 1 := μ₁.hr_le_one j
              have hr1_pos : 0 < r₁ ^ 3 := pow_pos hr₁ 3
              have h1 : r₁ ^ 3 ≤ r₁ ^ 2 := by nlinarith [hr₁, hr₁_le j]
              have h2 : r₁ ^ 2 ≤ μ₁.r j ^ 2 := sq_le_sq' (by linarith) hrj
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hr1_pos (h1.trans h2)) (μ₁.hr_pos j).le
          _ ≤ CQ * μ₁.r j := mul_le_mul_of_nonneg_right (le_max_right _ _) (μ₁.hr_pos j).le
      have hcoeff : 0 ≤ (μ₁.p j / c₁) * Real.exp (-μ₁.r j * t) :=
        mul_nonneg (div_nonneg (μ₁.hp_pos j).le hc₁.le) (Real.exp_nonneg _)
      calc (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t)
          = (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * ((μ₁.p j / c₁) * Real.exp (-μ₁.r j * t)) := by ring
        _ ≤ (CQ * μ₁.r j) * ((μ₁.p j / c₁) * Real.exp (-μ₁.r j * t)) :=
            mul_le_mul_of_nonneg_right hfrac hcoeff
        _ = CQ * (μ₁.p j * (μ₁.r j * Real.exp (-μ₁.r j * t)) / c₁) := by ring
    dsimp [Q]
    calc |(∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)) -
          (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t))|
        ≤ |∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)| +
          |∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t)| := abs_sub _ _
      _ ≤ CQ * F t + CQ * G t := add_le_add h1 h2
      _ = CQ * (F t + G t) := by ring
  -- Also F(t) + G(t) ≤ (c₂⁻¹ + c₁⁻¹) e^{-rmin * t}, and |log(F t / G t)| ≤ C₀ + 2 t
  have hFG_upper : ∀ t ≥ 0, F t + G t ≤ (c₂⁻¹ + c₁⁻¹) * Real.exp (-rmin * t) := by
    intro t ht
    have hF : F t ≤ c₂⁻¹ * Real.exp (-rmin * t) := by
      dsimp [F]; rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₂.le)
      unfold finiteOutputPdf expChannelPdf
      calc ∑ i, μ₂.p i * (μ₂.r i * Real.exp (-μ₂.r i * t))
          ≤ ∑ i, μ₂.p i * Real.exp (-rmin * t) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ₂.hp_pos i).le
            have hexp : Real.exp (-μ₂.r i * t) ≤ Real.exp (-rmin * t) :=
              Real.exp_le_exp.mpr (by nlinarith [min_le_right r₁ r₂, hr₂_le i])
            nlinarith [μ₂.hr_le_one i, Real.exp_pos (-μ₂.r i * t)]
        _ = Real.exp (-rmin * t) := by rw [← Finset.sum_mul, μ₂.hp_sum, one_mul]
    have hG : G t ≤ c₁⁻¹ * Real.exp (-rmin * t) := by
      dsimp [G]; rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₁.le)
      unfold finiteOutputPdf expChannelPdf
      calc ∑ j, μ₁.p j * (μ₁.r j * Real.exp (-μ₁.r j * t))
          ≤ ∑ j, μ₁.p j * Real.exp (-rmin * t) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (μ₁.hp_pos j).le
            have hexp : Real.exp (-μ₁.r j * t) ≤ Real.exp (-rmin * t) :=
              Real.exp_le_exp.mpr (by nlinarith [min_le_left r₁ r₂, hr₁_le j])
            nlinarith [μ₁.hr_le_one j, Real.exp_pos (-μ₁.r j * t)]
        _ = Real.exp (-rmin * t) := by rw [← Finset.sum_mul, μ₁.hp_sum, one_mul]
    linarith
  let Clog := |Real.log (F 0)| + |Real.log (G 0)| + |Real.log c₂| + |Real.log c₁|
  have hlog_le : ∀ t ≥ 0, |Real.log (F t / G t)| ≤ Clog + 2 * t := by
    intro t ht
    have hFpos : 0 < F t := div_pos (finiteOutputPdf_pos μ₂ t) hc₂
    have hGpos : 0 < G t := div_pos (finiteOutputPdf_pos μ₁ t) hc₁
    have hF_lo : Real.log (F 0) - t ≤ Real.log (F t) := by
      have h0 : 0 < F 0 := div_pos (finiteOutputPdf_pos μ₂ 0) hc₂
      have hge : F 0 * Real.exp (-t) ≤ F t := by
        dsimp [F]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (finiteOutputPdf_ge_zero_exp μ₂ ht) hc₂.le
      have := Real.log_le_log (mul_pos h0 (Real.exp_pos _)) hge
      rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
    have hF_hi : Real.log (F t) ≤ -Real.log c₂ := by
      have hle : F t ≤ c₂⁻¹ := by dsimp [F]; rw [div_eq_mul_inv]; nlinarith [finiteOutputPdf_le_one μ₂ ht, inv_pos.mpr hc₂]
      have := Real.log_le_log hFpos hle
      rwa [Real.log_inv] at this
    have hG_lo : Real.log (G 0) - t ≤ Real.log (G t) := by
      have h0 : 0 < G 0 := div_pos (finiteOutputPdf_pos μ₁ 0) hc₁
      have hge : G 0 * Real.exp (-t) ≤ G t := by
        dsimp [G]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (finiteOutputPdf_ge_zero_exp μ₁ ht) hc₁.le
      have := Real.log_le_log (mul_pos h0 (Real.exp_pos _)) hge
      rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
    have hG_hi : Real.log (G t) ≤ -Real.log c₁ := by
      have hle : G t ≤ c₁⁻¹ := by dsimp [G]; rw [div_eq_mul_inv]; nlinarith [finiteOutputPdf_le_one μ₁ ht, inv_pos.mpr hc₁]
      have := Real.log_le_log hGpos hle
      rwa [Real.log_inv] at this
    rw [Real.log_div hFpos.ne' hGpos.ne', abs_le]
    have ha1 := neg_abs_le (Real.log (F 0))
    have ha2 := neg_abs_le (Real.log (G 0))
    have ha3 := le_abs_self (Real.log c₂)
    have ha4 := neg_abs_le (Real.log c₂)
    have ha5 := le_abs_self (Real.log c₁)
    have ha6 := neg_abs_le (Real.log c₁)
    have hnn1 := abs_nonneg (Real.log (F 0))
    have hnn2 := abs_nonneg (Real.log (G 0))
    have hnn3 := abs_nonneg (Real.log c₂)
    have hnn4 := abs_nonneg (Real.log c₁)
    dsimp [Clog]
    constructor <;> linarith
  -- Squeeze: 0 ≤ ℓ(F t, G t) * (H t ^ 2 + a^2 Q t ^ 2) ≤ K * (1 + t) * exp (-rmin * t) → 0
  let K := 4 * (CH ^ 2 + a ^ 2 * CQ ^ 2) * (c₂⁻¹ + c₁⁻¹)
  have htend_rhs : Tendsto (fun t => K * (2 + 2 * Clog + 4 * t) * Real.exp (-rmin * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.exp (-rmin * t)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrmin)).congr fun t => ?_
      simp [neg_mul]
    have h2 : Tendsto (fun t => t * Real.exp (-rmin * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hrmin)
      have hs := h.const_mul rmin⁻¹
      rw [mul_zero] at hs
      refine hs.congr fun t => ?_
      dsimp; rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hrmin.ne', one_mul, neg_mul]
    have hcomb := (h1.const_mul (K * (2 + 2 * Clog))).add (h2.const_mul (K * 4))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine hcomb.congr fun t => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    exact mul_nonneg (recLogMean_pos (div_pos (finiteOutputPdf_pos μ₂ t) hc₂)
      (div_pos (finiteOutputPdf_pos μ₁ t) hc₁)).le (by positivity)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hFpos : 0 < F t := div_pos (finiteOutputPdf_pos μ₂ t) hc₂
    have hGpos : 0 < G t := div_pos (finiteOutputPdf_pos μ₁ t) hc₁
    have hHQ : H t ^ 2 + a ^ 2 * Q t ^ 2 ≤ (CH ^ 2 + a ^ 2 * CQ ^ 2) * (F t + G t) ^ 2 := by
      have hH2 : H t ^ 2 ≤ CH ^ 2 * (F t + G t) ^ 2 := by
        have hle := hH_le t ht
        have h1 := mul_self_le_mul_self (abs_nonneg _) hle
        rw [← sq, sq_abs, ← sq] at h1
        linarith [show (CH * (F t + G t)) ^ 2 = CH ^ 2 * (F t + G t) ^ 2 by ring]
      have hQ2 : Q t ^ 2 ≤ CQ ^ 2 * (F t + G t) ^ 2 := by
        have hle := hQ_le t ht
        have h1 := mul_self_le_mul_self (abs_nonneg _) hle
        rw [← sq, sq_abs, ← sq] at h1
        linarith [show (CQ * (F t + G t)) ^ 2 = CQ ^ 2 * (F t + G t) ^ 2 by ring]
      nlinarith [sq_nonneg a]
    have hsum_le_2max : F t + G t ≤ 2 * max (F t) (G t) := by
      linarith [le_max_left (F t) (G t), le_max_right (F t) (G t)]
    have hell := recLogMean_mul_max_le hFpos hGpos
    have hlog := hlog_le t ht
    have hFG_bd := hFG_upper t ht
    have h1 : recLogMean (F t) (G t) * (F t + G t) ≤ 2 * (2 + 2 * (Clog + 2 * t)) := by
      calc recLogMean (F t) (G t) * (F t + G t)
          ≤ recLogMean (F t) (G t) * (2 * max (F t) (G t)) :=
            mul_le_mul_of_nonneg_left hsum_le_2max (recLogMean_pos hFpos hGpos).le
        _ = 2 * (recLogMean (F t) (G t) * max (F t) (G t)) := by ring
        _ ≤ 2 * (2 + 2 * |Real.log (F t / G t)|) := by linarith
        _ ≤ 2 * (2 + 2 * (Clog + 2 * t)) := by linarith
    have h2 : recLogMean (F t) (G t) * (F t + G t) ^ 2 ≤
        2 * (2 + 2 * Clog + 4 * t) * ((c₂⁻¹ + c₁⁻¹) * Real.exp (-rmin * t)) := by
      rw [sq, ← mul_assoc]
      have hnn : 0 ≤ 2 * (2 + 2 * (Clog + 2 * t)) := by
        have : 0 ≤ Clog := by dsimp [Clog]; positivity
        linarith
      calc recLogMean (F t) (G t) * (F t + G t) * (F t + G t)
          ≤ 2 * (2 + 2 * (Clog + 2 * t)) * ((c₂⁻¹ + c₁⁻¹) * Real.exp (-rmin * t)) :=
            mul_le_mul h1 hFG_bd (add_pos hFpos hGpos).le hnn
        _ = 2 * (2 + 2 * Clog + 4 * t) * ((c₂⁻¹ + c₁⁻¹) * Real.exp (-rmin * t)) := by ring
    calc recLogMean (F t) (G t) * (H t ^ 2 + a ^ 2 * Q t ^ 2)
        ≤ recLogMean (F t) (G t) * ((CH ^ 2 + a ^ 2 * CQ ^ 2) * (F t + G t) ^ 2) :=
          mul_le_mul_of_nonneg_left hHQ (recLogMean_pos hFpos hGpos).le
      _ = (CH ^ 2 + a ^ 2 * CQ ^ 2) * (recLogMean (F t) (G t) * (F t + G t) ^ 2) := by ring
      _ ≤ (CH ^ 2 + a ^ 2 * CQ ^ 2) *
            (2 * (2 + 2 * Clog + 4 * t) * ((c₂⁻¹ + c₁⁻¹) * Real.exp (-rmin * t))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ K * (2 + 2 * Clog + 4 * t) * Real.exp (-rmin * t) := by
          have hnn : 0 ≤ (CH ^ 2 + a ^ 2 * CQ ^ 2) * (2 + 2 * Clog + 4 * t) *
              (c₂⁻¹ + c₁⁻¹) * Real.exp (-rmin * t) := by
            have : 0 ≤ Clog := by dsimp [Clog]; positivity
            positivity
          dsimp [K]; linarith

/-- **Lemma 4 (Part 2, Fubini integrability majorant for Theorem 5):**
For fixed `μ`, `c > 0`, `λ > 0`, `|log(f(t)/g(t))| ≤ C₃ * (1 + t + |log t|)` on `(0, ∞)`,
so `∫₀^∞ p_r(t) |log(f(t)/g(t))| dt ≤ C₃ * (1 + 1/r + absLogExpMoment + |log r|)`. -/
theorem thm5_fubini_majorant {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∃ C₃ > 0, (∀ t > 0, |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)| ≤
        C₃ * (1 + t + |Real.log t|)) ∧
      (∀ r > 0, ∫ t in Ioi (0 : ℝ), expChannelPdf r t *
          |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)| ≤
        C₃ * (1 + r⁻¹ + absLogExpMoment + |Real.log r|)) := by
  let C₃ := max (max (|Real.log (finiteOutputPdf μ 0)| + |Real.log c|) (1 + lam)) 1
  have hC₃ : 0 < C₃ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpt : ∀ t > 0, |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)| ≤
      C₃ * (1 + t + |Real.log t|) := by
    intro t ht
    have hf_pos : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
    have hg_pos : 0 < kktRefDensity c lam t := div_pos (mul_pos hc (Real.exp_pos _)) ht
    have hlog_eq : Real.log (finiteOutputPdf μ t / kktRefDensity c lam t) =
        Real.log (finiteOutputPdf μ t) - Real.log c + lam * t + Real.log t := by
      rw [Real.log_div hf_pos.ne' hg_pos.ne']
      unfold kktRefDensity
      rw [Real.log_div (mul_pos hc (Real.exp_pos _)).ne' ht.ne',
        Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hf_lo : Real.log (finiteOutputPdf μ 0) - t ≤ Real.log (finiteOutputPdf μ t) := by
      have hf0 : 0 < finiteOutputPdf μ 0 := finiteOutputPdf_pos μ 0
      have h1 := Real.log_le_log (mul_pos hf0 (Real.exp_pos (-t))) (finiteOutputPdf_ge_zero_exp μ ht.le)
      rw [Real.log_mul hf0.ne' (Real.exp_pos (-t)).ne', Real.log_exp] at h1; linarith
    have hf_hi : Real.log (finiteOutputPdf μ t) ≤ 0 :=
      Real.log_nonpos hf_pos.le (finiteOutputPdf_le_one μ ht.le)
    have habs_f : |Real.log (finiteOutputPdf μ t)| ≤ |Real.log (finiteOutputPdf μ 0)| + t := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log (finiteOutputPdf μ 0)),
        abs_nonneg (Real.log (finiteOutputPdf μ 0))]
    rw [hlog_eq]
    calc |Real.log (finiteOutputPdf μ t) - Real.log c + lam * t + Real.log t|
        ≤ |Real.log (finiteOutputPdf μ t)| + |Real.log c| + |lam * t| + |Real.log t| := by
          have h1 := abs_add_le (Real.log (finiteOutputPdf μ t) - Real.log c + lam * t) (Real.log t)
          have h2 := abs_add_le (Real.log (finiteOutputPdf μ t) - Real.log c) (lam * t)
          have h3 := abs_sub (Real.log (finiteOutputPdf μ t)) (Real.log c)
          linarith
      _ ≤ (|Real.log (finiteOutputPdf μ 0)| + |Real.log c|) + (1 + lam) * t + 1 * |Real.log t| := by
          rw [abs_of_pos (mul_pos hlam ht)]; linarith
      _ ≤ C₃ * 1 + C₃ * t + C₃ * |Real.log t| := by
          have h1 : |Real.log (finiteOutputPdf μ 0)| + |Real.log c| ≤ C₃ :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have h2 : 1 + lam ≤ C₃ := le_trans (le_max_right _ _) (le_max_left _ _)
          have h3 : 1 ≤ C₃ := le_max_right _ _
          nlinarith [abs_nonneg (Real.log t)]
      _ = C₃ * (1 + t + |Real.log t|) := by ring
  refine ⟨C₃, hC₃, hpt, fun r hr => ?_⟩
  have h1 : IntegrableOn (fun t => expChannelPdf r t) (Ioi (0 : ℝ)) := by
    unfold expChannelPdf; exact (integrable_exp_rate hr).const_mul _
  have h2 : IntegrableOn (fun t => expChannelPdf r t * t) (Ioi (0 : ℝ)) := by
    have : (fun t => expChannelPdf r t * t) = fun t => r * (Real.exp (-r * t) * t) := by
      ext t; unfold expChannelPdf; ring
    rw [this]; exact (integrable_time_exp_rate hr).const_mul _
  have h3 : IntegrableOn (fun t => expChannelPdf r t * |Real.log t|) (Ioi (0 : ℝ)) := by
    have : (fun t => expChannelPdf r t * |Real.log t|) = fun t => r * (Real.exp (-r * t) * |Real.log t|) := by
      ext t; unfold expChannelPdf; ring
    rw [this]; exact (integrable_abs_log_exp_rate hr).const_mul _
  have hdom : IntegrableOn (fun t => C₃ * (expChannelPdf r t + expChannelPdf r t * t +
      expChannelPdf r t * |Real.log t|)) (Ioi (0 : ℝ)) :=
    ((h1.add h2).add h3).const_mul C₃
  have hlhs_int : IntegrableOn (fun t => expChannelPdf r t *
      |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)|) (Ioi (0 : ℝ)) := by
    have hmeas : Measurable (fun t => expChannelPdf r t *
        |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)|) := by
      unfold finiteOutputPdf expChannelPdf kktRefDensity; fun_prop
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ expChannelPdf r t from mul_nonneg hr.le (Real.exp_nonneg _)) (abs_nonneg _))]
    calc expChannelPdf r t * |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)|
        ≤ expChannelPdf r t * (C₃ * (1 + t + |Real.log t|)) :=
          mul_le_mul_of_nonneg_left (hpt t ht') (mul_nonneg hr.le (Real.exp_nonneg _))
      _ = C₃ * (expChannelPdf r t + expChannelPdf r t * t + expChannelPdf r t * |Real.log t|) := by ring
  calc ∫ t in Ioi (0 : ℝ), expChannelPdf r t * |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)|
      ≤ ∫ t in Ioi (0 : ℝ), C₃ * (expChannelPdf r t + expChannelPdf r t * t +
          expChannelPdf r t * |Real.log t|) := by
        refine setIntegral_mono_on hlhs_int hdom measurableSet_Ioi fun t ht => ?_
        calc expChannelPdf r t * |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)|
            ≤ expChannelPdf r t * (C₃ * (1 + t + |Real.log t|)) :=
              mul_le_mul_of_nonneg_left (hpt t ht) (mul_nonneg hr.le (Real.exp_nonneg _))
          _ = C₃ * (expChannelPdf r t + expChannelPdf r t * t + expChannelPdf r t * |Real.log t|) := by ring
    _ = C₃ * ((∫ t in Ioi (0 : ℝ), expChannelPdf r t) +
          (∫ t in Ioi (0 : ℝ), expChannelPdf r t * t) +
          (∫ t in Ioi (0 : ℝ), expChannelPdf r t * |Real.log t|)) := by
        rw [integral_const_mul]
        have h12 : IntegrableOn (fun t => expChannelPdf r t + expChannelPdf r t * t) (Ioi (0 : ℝ)) :=
          h1.add h2
        rw [integral_add h12 h3, integral_add h1 h2]
    _ ≤ C₃ * (1 + r⁻¹ + (absLogExpMoment + |Real.log r|)) := by
        rw [integral_expChannelPdf hr, integral_t_mul_expChannelPdf hr]
        gcongr
        exact integral_abs_log_expChannelPdf_le hr
    _ = C₃ * (1 + r⁻¹ + absLogExpMoment + |Real.log r|) := by ring

/-! ### Proposition 2: Strict Monotonicity of Weighted Rate Transforms -/

/-- **Proposition 2 (Strict Monotonicity of Weighted Rate Transforms):**
Let `μ₁, μ₂` be finite optimal rate inputs with multipliers `λ₁ > λ₂ > 0` and scales `c₁, c₂ > 0`,
satisfying the KKT log-tests at `P₁` and `P₂`, with `F = f₂/c₂` and `G = f₁/c₁` not identically
equal (in particular, whenever `P₂ > P₁`). Then for every `a ≥ 0`,
`𝒯_a(μ₁, c₁) < 𝒯_a(μ₂, c₂)`. -/
theorem monotone_weighted_rate_transform {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂)
    {c₁ c₂ lam₁ lam₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlam : lam₂ < lam₁)
    (hkkt₂ : ∀ i : Fin m₂,
      ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₂.r i) t *
        (Real.log ((finiteOutputPdf μ₂ t / c₂) / (finiteOutputPdf μ₁ t / c₁)) +
          (lam₂ - lam₁) * t) ≤ 0)
    (hkkt₁ : ∀ j : Fin m₁,
      0 ≤ ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₁.r j) t *
        (Real.log ((finiteOutputPdf μ₂ t / c₂) / (finiteOutputPdf μ₁ t / c₁)) +
          (lam₂ - lam₁) * t))
    (hne : ∃ t₀ > 0, finiteOutputPdf μ₂ t₀ / c₂ ≠ finiteOutputPdf μ₁ t₀ / c₁)
    (a : ℝ) :
    weightedRateTransform μ₁ c₁ a < weightedRateTransform μ₂ c₂ a := by
  let F : ℝ → ℝ := fun t => finiteOutputPdf μ₂ t / c₂
  let G : ℝ → ℝ := fun t => finiteOutputPdf μ₁ t / c₁
  let H : ℝ → ℝ := fun t =>
    (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t) -
    (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t)
  let Q : ℝ → ℝ := fun t =>
    (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)) -
    (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t))
  -- Derivatives: Q' = -H, -H' + a^2 Q = F - G
  have hQ_deriv : ∀ t, HasDerivAt Q (-H t) t := by
    intro t
    have hd2 : HasDerivAt (fun s => ∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * s))
        (-(∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) t)) t := by
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => by
        have he : HasDerivAt (fun s => Real.exp (-μ₂.r i * s)) (-μ₂.r i * Real.exp (-μ₂.r i * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ₂.r i)).exp
        exact he.const_mul ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)))
      convert h using 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by unfold expChannelPdf; ring
    have hd1 : HasDerivAt (fun s => ∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * s))
        (-(∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) t)) t := by
      have h := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => by
        have he : HasDerivAt (fun s => Real.exp (-μ₁.r j * s)) (-μ₁.r j * Real.exp (-μ₁.r j * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ₁.r j)).exp
        exact he.const_mul ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)))
      convert h using 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold expChannelPdf; ring
    convert hd2.sub hd1 using 1
    dsimp [H]; ring
  have hH_deriv : ∀ t, HasDerivAt H (a ^ 2 * Q t - (F t - G t)) t := by
    intro t
    have hd2 : HasDerivAt (fun s => ∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * expChannelPdf (μ₂.r i) s)
        (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * (-μ₂.r i * expChannelPdf (μ₂.r i) t)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have he : HasDerivAt (expChannelPdf (μ₂.r i)) (-μ₂.r i * expChannelPdf (μ₂.r i) t) t := by
        unfold expChannelPdf
        have h := ((hasDerivAt_id t).const_mul (-μ₂.r i)).exp.const_mul (μ₂.r i)
        convert h using 1
        · ext s; simp
        · simp only [id_eq]; ring
      exact he.const_mul _
    have hd1 : HasDerivAt (fun s => ∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * expChannelPdf (μ₁.r j) s)
        (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * (-μ₁.r j * expChannelPdf (μ₁.r j) t)) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have he : HasDerivAt (expChannelPdf (μ₁.r j)) (-μ₁.r j * expChannelPdf (μ₁.r j) t) t := by
        unfold expChannelPdf
        have h := ((hasDerivAt_id t).const_mul (-μ₁.r j)).exp.const_mul (μ₁.r j)
        convert h using 1
        · ext s; simp
        · simp only [id_eq]; ring
      exact he.const_mul _
    convert hd2.sub hd1 using 1
    have h2eq : (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * (-μ₂.r i * expChannelPdf (μ₂.r i) t)) =
        a ^ 2 * (∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t)) - F t := by
      dsimp [F]; unfold finiteOutputPdf
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hri := μ₂.hr_pos i
      have hden : μ₂.r i ^ 2 + a ^ 2 ≠ 0 := (by positivity : 0 < μ₂.r i ^ 2 + a ^ 2).ne'
      unfold expChannelPdf
      field_simp [hden, hc₂.ne']
      ring
    have h1eq : (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * (-μ₁.r j * expChannelPdf (μ₁.r j) t)) =
        a ^ 2 * (∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t)) - G t := by
      dsimp [G]; unfold finiteOutputPdf
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrj := μ₁.hr_pos j
      have hden : μ₁.r j ^ 2 + a ^ 2 ≠ 0 := (by positivity : 0 < μ₁.r j ^ 2 + a ^ 2).ne'
      unfold expChannelPdf
      field_simp [hden, hc₁.ne']
      ring
    rw [h2eq, h1eq]; dsimp [Q]; ring
  -- Define energy E(t) = (H(t)² + a² Q(t)²) / 2, so E'(t) = -H(t) * (F(t) - G(t))
  let E : ℝ → ℝ := fun t => (H t ^ 2 + a ^ 2 * Q t ^ 2) / 2
  have hE_deriv : ∀ t, HasDerivAt E (-(H t * (F t - G t))) t := by
    intro t
    have h1 : HasDerivAt (fun s => H s ^ 2) (2 * H t * (a ^ 2 * Q t - (F t - G t))) t := by
      convert (hH_deriv t).pow 2 using 1; ring
    have h2 : HasDerivAt (fun s => a ^ 2 * Q s ^ 2) (a ^ 2 * (2 * Q t * (-H t))) t := by
      convert ((hQ_deriv t).pow 2).const_mul (a ^ 2) using 1; ring
    have h3 := (h1.add h2).div_const 2
    convert h3 using 1; ring
  -- Also ℓ(t) = recLogMean (F t) (G t) has ℓ'(t) > 0 for all t ≥ 0
  let ℓ : ℝ → ℝ := fun t => recLogMean (F t) (G t)
  have hF_deriv : ∀ t ≥ 0, HasDerivAt F (-(∑ i, μ₂.p i * μ₂.r i ^ 2 * Real.exp (-μ₂.r i * t)) / c₂) t :=
    fun t ht => (finiteOutputPdf_deriv_le_neg_sq μ₂ ht).1.div_const c₂
  have hG_deriv : ∀ t ≥ 0, HasDerivAt G (-(∑ j, μ₁.p j * μ₁.r j ^ 2 * Real.exp (-μ₁.r j * t)) / c₁) t :=
    fun t ht => (finiteOutputPdf_deriv_le_neg_sq μ₁ ht).1.div_const c₁
  have hℓ_deriv_pos : ∀ t ≥ 0, 0 < deriv ℓ t := by
    intro t ht
    have hFn : -(∑ i, μ₂.p i * μ₂.r i ^ 2 * Real.exp (-μ₂.r i * t)) / c₂ < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (Finset.sum_pos (fun i _ =>
        mul_pos (mul_pos (μ₂.hp_pos i) (sq_pos_of_pos (μ₂.hr_pos i))) (Real.exp_pos _))
        Finset.univ_nonempty)) hc₂
    have hGn : -(∑ j, μ₁.p j * μ₁.r j ^ 2 * Real.exp (-μ₁.r j * t)) / c₁ < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (Finset.sum_pos (fun j _ =>
        mul_pos (mul_pos (μ₁.hp_pos j) (sq_pos_of_pos (μ₁.hr_pos j))) (Real.exp_pos _))
        Finset.univ_nonempty)) hc₁
    exact recLogMean_deriv_pos (hF_deriv t ht) (hG_deriv t ht)
      (div_pos (finiteOutputPdf_pos μ₂ t) hc₂) (div_pos (finiteOutputPdf_pos μ₁ t) hc₁) hFn hGn
  have hℓ_diff : ∀ t ≥ 0, HasDerivAt ℓ (deriv ℓ t) t := fun t ht =>
    (hasDerivAt_recLogMean_comp (hF_deriv t ht) (hG_deriv t ht)
      (div_pos (finiteOutputPdf_pos μ₂ t) hc₂) (div_pos (finiteOutputPdf_pos μ₁ t) hc₁)).differentiableAt.hasDerivAt
  have hcont_dℓ_all : ∀ T > 0, ContinuousOn (deriv ℓ) (Icc 0 T) := by
    intro T _ t ht
    have hF_c : Continuous F := by dsimp [F]; unfold finiteOutputPdf expChannelPdf; fun_prop
    have hG_c : Continuous G := by dsimp [G]; unfold finiteOutputPdf expChannelPdf; fun_prop
    have hF'_c : Continuous (fun s => -(∑ i, μ₂.p i * μ₂.r i ^ 2 * Real.exp (-μ₂.r i * s)) / c₂) := by fun_prop
    have hG'_c : Continuous (fun s => -(∑ j, μ₁.p j * μ₁.r j ^ 2 * Real.exp (-μ₁.r j * s)) / c₁) := by fun_prop
    have heq_d : ∀ s ∈ Icc 0 T, deriv ℓ s =
        ∫ z in (0 : ℝ)..1, -(z * (-(∑ i, μ₂.p i * μ₂.r i ^ 2 * Real.exp (-μ₂.r i * s)) / c₂) +
          (1 - z) * (-(∑ j, μ₁.p j * μ₁.r j ^ 2 * Real.exp (-μ₁.r j * s)) / c₁)) /
          (z * F s + (1 - z) * G s) ^ 2 := fun s hs =>
      (hasDerivAt_recLogMean_comp (hF_deriv s hs.1) (hG_deriv s hs.1)
        (div_pos (finiteOutputPdf_pos μ₂ s) hc₂) (div_pos (finiteOutputPdf_pos μ₁ s) hc₁)).deriv
    refine ContinuousWithinAt.congr ?_ heq_d (heq_d t ht)
    let Φ : ℝ × ℝ → ℝ := fun p =>
      -(p.2 * (-(∑ i, μ₂.p i * μ₂.r i ^ 2 * Real.exp (-μ₂.r i * p.1)) / c₂) +
        (1 - p.2) * (-(∑ j, μ₁.p j * μ₁.r j ^ 2 * Real.exp (-μ₁.r j * p.1)) / c₁)) /
        (p.2 * F p.1 + (1 - p.2) * G p.1) ^ 2
    have hcont_prod : ContinuousOn Φ (Icc 0 T ×ˢ Icc 0 1) := by
      refine ContinuousOn.div ?_ ?_ fun p hp => ?_
      · exact ((continuous_snd.mul (hF'_c.comp continuous_fst)).add
          ((continuous_const.sub continuous_snd).mul (hG'_c.comp continuous_fst))).neg.continuousOn
      · exact (((continuous_snd.mul (hF_c.comp continuous_fst)).add
          ((continuous_const.sub continuous_snd).mul (hG_c.comp continuous_fst))).pow 2).continuousOn
      · have hFp := div_pos (finiteOutputPdf_pos μ₂ p.1) hc₂
        have hGp := div_pos (finiteOutputPdf_pos μ₁ p.1) hc₁
        have hm := lt_min hFp hGp
        have h1 : p.2 * min (F p.1) (G p.1) ≤ p.2 * F p.1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hp.2.1
        have h2 : (1 - p.2) * min (F p.1) (G p.1) ≤ (1 - p.2) * G p.1 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hp.2.2)
        have hpos : 0 < p.2 * F p.1 + (1 - p.2) * G p.1 := by linarith
        exact pow_ne_zero 2 hpos.ne'
    obtain ⟨M_b, hM_b⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_prod
    rw [ContinuousWithinAt]
    change Tendsto (fun s => ∫ z in (0 : ℝ)..1, Φ (s, z)) (𝓝[Icc 0 T] t) (𝓝 (∫ z in (0 : ℝ)..1, Φ (t, z)))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M_b) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hc : ContinuousOn (fun z => Φ (s, z)) (Icc 0 1) :=
        hcont_prod.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hs, hz⟩)
      exact hc.aestronglyMeasurable measurableSet_Icc |>.mono_set
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards with z hz
      rw [uIoc_of_le zero_le_one] at hz
      exact hM_b (s, z) ⟨hs, hz.1.le, hz.2⟩
    · filter_upwards with z hz
      rw [uIoc_of_le zero_le_one] at hz
      exact hcont_prod.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hz.1.le, hz.2⟩) t ht
  -- Integration by parts on [0, T]:
  have hibp : ∀ T > 0, ∫ t in (0 : ℝ)..T, H t * Real.log (F t / G t) =
      ℓ 0 * E 0 - ℓ T * E T + ∫ t in (0 : ℝ)..T, deriv ℓ t * E t := by
    intro T hT
    have hd_prod : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun s => ℓ s * E s) (deriv ℓ t * E t - H t * Real.log (F t / G t)) t := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      have hprod := (hℓ_diff t ht.1).mul (hE_deriv t)
      convert hprod using 1
      have hlog := recLogMean_mul_sub (div_pos (finiteOutputPdf_pos μ₂ t) hc₂)
        (div_pos (finiteOutputPdf_pos μ₁ t) hc₁)
      dsimp [ℓ, F, G]
      rw [← hlog]; ring
    have hcont_Hlog : ContinuousOn (fun t => H t * Real.log (F t / G t)) (Icc 0 T) := by
      have hH_c : Continuous H := by dsimp [H]; unfold expChannelPdf; fun_prop
      have hF_c : Continuous F := by dsimp [F]; unfold finiteOutputPdf expChannelPdf; fun_prop
      have hG_c : Continuous G := by dsimp [G]; unfold finiteOutputPdf expChannelPdf; fun_prop
      exact (hH_c.mul (Continuous.log (hF_c.div hG_c (fun t => (div_pos (finiteOutputPdf_pos μ₁ t) hc₁).ne'))
        (fun t => (div_pos (div_pos (finiteOutputPdf_pos μ₂ t) hc₂)
          (div_pos (finiteOutputPdf_pos μ₁ t) hc₁)).ne'))).continuousOn
    have hE_c : Continuous E := by
      dsimp [E, H, Q]; unfold expChannelPdf; fun_prop
    have hint1 : IntervalIntegrable (fun t => deriv ℓ t * E t) volume 0 T :=
      ((hcont_dℓ_all T hT).mul hE_c.continuousOn).intervalIntegrable_of_Icc hT.le
    have hint2 : IntervalIntegrable (fun t => H t * Real.log (F t / G t)) volume 0 T :=
      hcont_Hlog.intervalIntegrable_of_Icc hT.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    linarith
  -- Now show H is not identically zero on (0, ∞): if H ≡ 0 on (0, ∞), then Q' = -H = 0 so Q is constant;
  -- since Q(t) → 0 as t → ∞, Q ≡ 0, so F - G = -H' + a² Q ≡ 0, contradicting hne!
  have hH_ne : ∃ t₁ > 0, H t₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hQ_const : ∀ t > 0, Q t = 0 := by
      -- Since Q' = -H = 0 on (0, ∞), Q is constant on (0, ∞); and Q(t) → 0 as t → ∞!
      have hQ_zero_lim : Tendsto Q atTop (𝓝 0) := by
        have htend_e : ∀ r > 0, Tendsto (fun t => Real.exp (-r * t)) atTop (𝓝 0) := fun r hr => by
          refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).congr fun t => ?_
          simp [neg_mul]
        have hsum_tend : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ),
            (∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) → Tendsto (fun t => ∑ i ∈ s, f i t) atTop (𝓝 0) := by
          intro ι _ s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            have h1 := hf a (Finset.mem_insert_self a s)
            have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            have h3 := h1.add h2
            rw [add_zero] at h3
            exact h3.congr fun t => (Finset.sum_insert ha).symm
        have h2 : Tendsto (fun t => ∑ i, (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) * Real.exp (-μ₂.r i * t))
            atTop (𝓝 0) := hsum_tend Finset.univ _ fun i _ => by
          simpa using (htend_e (μ₂.r i) (μ₂.hr_pos i)).const_mul ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)))
        have h1 : Tendsto (fun t => ∑ j, (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) * Real.exp (-μ₁.r j * t))
            atTop (𝓝 0) := hsum_tend Finset.univ _ fun j _ => by
          simpa using (htend_e (μ₁.r j) (μ₁.hr_pos j)).const_mul ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)))
        simpa [Q] using h2.sub h1
      intro t ht
      have hQ_eq : ∀ s > t, Q s = Q t := by
        intro s hs
        have hdiff : ∀ x ∈ Ioo t s, deriv Q x = 0 := fun x hx => by
          rw [(hQ_deriv x).deriv, hall x (lt_trans ht hx.1), neg_zero]
        have hsub := exists_deriv_eq_slope Q hs
          (fun x _ => (hQ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hQ_deriv x).differentiableAt.differentiableWithinAt)
        obtain ⟨c, hc, hce⟩ := hsub
        rw [hdiff c hc] at hce
        have hne0 : s - t ≠ 0 := (sub_pos.mpr hs).ne'
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hce.symm).resolve_right hne0)
      have hconst_lim : Tendsto Q atTop (𝓝 (Q t)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop t] with s hs
        exact (hQ_eq s hs).symm
      exact tendsto_nhds_unique hconst_lim hQ_zero_lim
    obtain ⟨t₀, ht₀, hFGne⟩ := hne
    have hH'_zero : deriv H t₀ = 0 := by
      have heq : H =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds ht₀] with s hs; exact hall s hs
      rw [heq.deriv_eq, deriv_const]
    have h1 := (hH_deriv t₀).deriv
    rw [hH'_zero, hQ_const t₀ ht₀, mul_zero, zero_sub] at h1
    exact hFGne (by linarith)
  obtain ⟨t₁, ht₁, hHt₁⟩ := hH_ne
  -- Therefore ∫₀^∞ H(t) log(F(t)/G(t)) dt > 0!
  -- Specifically, since ℓ' > 0 and E(t₁) > 0, ∫₀^{t₁+1} ℓ'(t) E(t) dt > 0;
  -- and for all T ≥ t₁ + 1, ∫₀^T H log(F/G) ≥ ∫₀^{t₁+1} ℓ' E - ℓ(T) E(T), with ℓ(T) E(T) → 0!
  have hE_pos_t1 : 0 < deriv ℓ t₁ * E t₁ := by
    have hE1 : 0 < E t₁ := by dsimp [E]; positivity
    exact mul_pos (hℓ_deriv_pos t₁ ht₁.le) hE1
  -- Combine with KKT inequalities:
  -- (lam₁ - lam₂) * (𝒯_a(μ₂, c₂) - 𝒯_a(μ₁, c₁)) ≥ ∫₀^∞ H(t) log(F(t)/G(t)) dt > 0
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ), H t * Real.log (F t / G t) := by
    -- Integrability of H * log(F/G) on Ioi 0
    have hHlog_int : IntegrableOn (fun t => H t * Real.log (F t / G t)) (Ioi (0 : ℝ)) := by
      have hterm : ∀ (r : ℝ), 0 < r →
          IntegrableOn (fun t => expChannelPdf r t * Real.log (F t / G t)) (Ioi (0 : ℝ)) := by
        intro r hr
        have hcongr : (fun t => expChannelPdf r t * Real.log (F t / G t)) =
            fun t => (expChannelPdf r t * Real.log (finiteOutputPdf μ₂ t) -
              expChannelPdf r t * Real.log (finiteOutputPdf μ₁ t)) +
              Real.log (c₁ / c₂) * expChannelPdf r t := by
          ext t
          have hF : 0 < F t := div_pos (finiteOutputPdf_pos μ₂ t) hc₂
          have hG : 0 < G t := div_pos (finiteOutputPdf_pos μ₁ t) hc₁
          have hf2 : 0 < finiteOutputPdf μ₂ t := finiteOutputPdf_pos μ₂ t
          have hf1 : 0 < finiteOutputPdf μ₁ t := finiteOutputPdf_pos μ₁ t
          dsimp [F, G]
          rw [Real.log_div hF.ne' hG.ne', Real.log_div hf2.ne' hc₂.ne', Real.log_div hf1.ne' hc₁.ne',
            Real.log_div hc₁.ne' hc₂.ne']
          ring
        rw [hcongr]
        have h1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ₂ hr
        have h2 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ₁ hr
        have h3 : IntegrableOn (fun t => Real.log (c₁ / c₂) * expChannelPdf r t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log (c₁ / c₂) * expChannelPdf r t) =
              fun t => (Real.log (c₁ / c₂) * r) * Real.exp (-r * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate hr).const_mul _
        exact (h1.sub h2).add h3
      have hsplit : (fun t => H t * Real.log (F t / G t)) =
          fun t => (∑ i, ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2))) *
            (expChannelPdf (μ₂.r i) t * Real.log (F t / G t))) -
          (∑ j, ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2))) *
            (expChannelPdf (μ₁.r j) t * Real.log (F t / G t))) := by
        ext t; dsimp [H]; rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      exact (integrable_finsetSum _ fun i _ => (hterm (μ₂.r i) (μ₂.hr_pos i)).const_mul _).sub
        (integrable_finsetSum _ fun j _ => (hterm (μ₁.r j) (μ₁.hr_pos j)).const_mul _)
    -- Show ∫₀^{t₁+1} ℓ'(t) E(t) dt > 0 by continuity at t₁
    have hsub_pos : 0 < ∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t := by
      -- Since deriv ℓ t * E t ≥ 0 everywhere and > 0 at t₁ ∈ (0, t₁ + 1), integral > 0
      -- Let δ = min (t₁ / 2) (1 / 2) and use continuity on [0, t₁ + 1]
      have hE_c : Continuous E := by dsimp [E, H, Q]; unfold expChannelPdf; fun_prop
      have hnn : ∀ t ∈ Icc (0 : ℝ) (t₁ + 1), 0 ≤ deriv ℓ t * E t := fun t ht =>
        mul_nonneg (hℓ_deriv_pos t ht.1).le (by dsimp [E]; positivity)
      -- Since deriv ℓ t ≥ c_ℓ > 0 on [0, t₁ + 1] (wait: we have hℓ_deriv_pos and continuity of E!)
      -- Actually, even simpler: on a small ball around t₁, E t ≥ E t₁ / 2 > 0, and
      -- ℓ(t₁ + δ) - ℓ(t₁ - δ) = ∫_{t₁-δ}^{t₁+δ} ℓ'(t) dt > 0 since ℓ is strictly increasing!
      have hE_ev : ∀ᶠ t in 𝓝 t₁, E t₁ / 2 < E t :=
        hE_c.continuousAt.eventually (lt_mem_nhds (half_lt_self (by dsimp [E]; positivity)))
      rw [Metric.eventually_nhds_iff] at hE_ev
      obtain ⟨δ, hδ, hδ_prop⟩ := hE_ev
      let δ' := min (min (δ / 2) (t₁ / 2)) (1 / 2)
      have hδ'_pos : 0 < δ' := by positivity
      have ha_pos : 0 ≤ t₁ - δ' := by
        have : δ' ≤ t₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hb_le : t₁ + δ' ≤ t₁ + 1 := by
        have : δ' ≤ 1 / 2 := min_le_right _ _
        linarith
      have hℓ_strict : ℓ (t₁ - δ') < ℓ (t₁ + δ') := by
        have hsm : StrictMonoOn ℓ (Icc (t₁ - δ') (t₁ + δ')) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (fun x hx => (hℓ_diff x (le_trans ha_pos hx.1)).continuousAt.continuousWithinAt)
            (fun x hx => hℓ_deriv_pos x (le_trans ha_pos (interior_subset hx).1))
        exact hsm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hsub_int : ∫ t in (t₁ - δ')..(t₁ + δ'), deriv ℓ t * E t ≤
          ∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t := by
        have hI1 : 0 ≤ ∫ t in (0 : ℝ)..(t₁ - δ'), deriv ℓ t * E t :=
          intervalIntegral.integral_nonneg ha_pos fun t ht => hnn t ⟨ht.1, by linarith [ht.2]⟩
        have hI3 : 0 ≤ ∫ t in (t₁ + δ')..(t₁ + 1), deriv ℓ t * E t :=
          intervalIntegral.integral_nonneg (by linarith) fun t ht => hnn t ⟨by linarith [ht.1], ht.2⟩
        have hcont_full : ContinuousOn (fun t => deriv ℓ t * E t) (Icc 0 (t₁ + 1)) :=
          (hcont_dℓ_all (t₁ + 1) (by linarith)).mul hE_c.continuousOn
        have hint1 : IntervalIntegrable (fun t => deriv ℓ t * E t) volume 0 (t₁ - δ') :=
          (hcont_full.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ha_pos
        have hint2 : IntervalIntegrable (fun t => deriv ℓ t * E t) volume (t₁ - δ') (t₁ + δ') :=
          (hcont_full.mono (Icc_subset_Icc ha_pos hb_le)).intervalIntegrable_of_Icc (by linarith)
        have hint3 : IntervalIntegrable (fun t => deriv ℓ t * E t) volume (t₁ + δ') (t₁ + 1) :=
          (hcont_full.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hb_le
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
        linarith
      have hlow : (E t₁ / 2) * (ℓ (t₁ + δ') - ℓ (t₁ - δ')) ≤
          ∫ t in (t₁ - δ')..(t₁ + δ'), deriv ℓ t * E t := by
        have hftc_ℓ : ∫ t in (t₁ - δ')..(t₁ + δ'), deriv ℓ t = ℓ (t₁ + δ') - ℓ (t₁ - δ') := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
          · rw [uIcc_of_le (by linarith)] at hx
            exact hℓ_diff x (le_trans ha_pos hx.1)
          · exact ((hcont_dℓ_all (t₁ + 1) (by linarith)).mono (Icc_subset_Icc ha_pos hb_le)).intervalIntegrable_of_Icc (by linarith)
        rw [← hftc_ℓ, ← intervalIntegral.integral_const_mul]
        have hint_l : IntervalIntegrable (fun t => (E t₁ / 2) * deriv ℓ t) volume (t₁ - δ') (t₁ + δ') :=
          (((hcont_dℓ_all (t₁ + 1) (by linarith)).mono (Icc_subset_Icc ha_pos hb_le)).intervalIntegrable_of_Icc (by linarith)).const_mul _
        have hint_r : IntervalIntegrable (fun t => deriv ℓ t * E t) volume (t₁ - δ') (t₁ + δ') :=
          (((hcont_dℓ_all (t₁ + 1) (by linarith)).mul hE_c.continuousOn).mono
            (Icc_subset_Icc ha_pos hb_le)).intervalIntegrable_of_Icc (by linarith)
        refine intervalIntegral.integral_mono_on (by linarith) hint_l hint_r fun t ht => ?_
        have hball : dist t t₁ < δ := by
          rw [Real.dist_eq, abs_lt]
          have : δ' ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          constructor <;> linarith [ht.1, ht.2]
        have hEt := (hδ_prop hball).le
        rw [mul_comm (E t₁ / 2)]
        exact mul_le_mul_of_nonneg_left hEt (hℓ_deriv_pos t (le_trans ha_pos ht.1)).le
      have hpos_prod : 0 < (E t₁ / 2) * (ℓ (t₁ + δ') - ℓ (t₁ - δ')) :=
        mul_pos (half_pos (by dsimp [E]; positivity)) (sub_pos.mpr hℓ_strict)
      linarith
    -- Take T → ∞ in hibp T:
    -- ∫₀^T H log(F/G) → ∫₀^∞ H log(F/G), and ℓ(T) E(T) → 0 by prop2_boundary_tendsto_zero,
    -- while ∫₀^T ℓ' E ≥ ∫₀^{t₁+1} ℓ' E > 0 for all T ≥ t₁ + 1!
    have hlim_int : Tendsto (fun T => ∫ t in (0 : ℝ)..T, H t * Real.log (F t / G t)) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), H t * Real.log (F t / G t))) :=
      intervalIntegral_tendsto_integral_Ioi 0 hHlog_int tendsto_id
    have hlim_bd : Tendsto (fun T => ℓ T * E T) atTop (𝓝 0) := by
      have h := (prop2_boundary_tendsto_zero μ₁ μ₂ hc₁ hc₂ a).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun T => by dsimp [ℓ, E, F, G, H, Q]; ring
    have hlim_rhs : Tendsto (fun T => (∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t) - ℓ T * E T) atTop
        (𝓝 (∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t)) := by
      simpa using (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t)).sub hlim_bd
    have hge : ∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t ≤
        ∫ t in Ioi (0 : ℝ), H t * Real.log (F t / G t) := by
      refine le_of_tendsto_of_tendsto hlim_rhs hlim_int ?_
      filter_upwards [eventually_ge_atTop (t₁ + 1)] with T hT
      have hTpos : 0 < T := by linarith
      rw [hibp T hTpos]
      have hℓE0 : 0 ≤ ℓ 0 * E 0 :=
        mul_nonneg (recLogMean_pos (div_pos (finiteOutputPdf_pos μ₂ 0) hc₂)
          (div_pos (finiteOutputPdf_pos μ₁ 0) hc₁)).le (by dsimp [E]; positivity)
      have hmono : ∫ t in (0 : ℝ)..(t₁ + 1), deriv ℓ t * E t ≤ ∫ t in (0 : ℝ)..T, deriv ℓ t * E t := by
        have hE_c : Continuous E := by dsimp [E, H, Q]; unfold expChannelPdf; fun_prop
        have hcont_T : ContinuousOn (fun t => deriv ℓ t * E t) (Icc 0 T) :=
          (hcont_dℓ_all T hTpos).mul hE_c.continuousOn
        have hint1 : IntervalIntegrable (fun t => deriv ℓ t * E t) volume 0 (t₁ + 1) :=
          (hcont_T.mono (Icc_subset_Icc_right hT)).intervalIntegrable_of_Icc (by linarith)
        have hint2 : IntervalIntegrable (fun t => deriv ℓ t * E t) volume (t₁ + 1) T :=
          (hcont_T.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hT
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hnn2 : 0 ≤ ∫ t in (t₁ + 1)..T, deriv ℓ t * E t :=
          intervalIntegral.integral_nonneg hT fun t ht =>
            mul_nonneg (hℓ_deriv_pos t (by linarith [ht.1])).le (by dsimp [E]; positivity)
        linarith
      linarith
    linarith
  -- Now use hkkt₂ and hkkt₁ to bound ∫₀^∞ H log(F/G) ≤ (lam₁ - lam₂) * (𝒯_a(μ₂, c₂) - 𝒯_a(μ₁, c₁))!
  have hkkt_ineq : ∫ t in Ioi (0 : ℝ), H t * Real.log (F t / G t) ≤
      (lam₁ - lam₂) * (weightedRateTransform μ₂ c₂ a - weightedRateTransform μ₁ c₁ a) := by
    have hterm_int : ∀ (r : ℝ), 0 < r →
        IntegrableOn (fun t => expChannelPdf r t * Real.log (F t / G t)) (Ioi (0 : ℝ)) ∧
        IntegrableOn (fun t => expChannelPdf r t * ((lam₂ - lam₁) * t)) (Ioi (0 : ℝ)) := by
      intro r hr
      constructor
      · have hcongr : (fun t => expChannelPdf r t * Real.log (F t / G t)) =
            fun t => (expChannelPdf r t * Real.log (finiteOutputPdf μ₂ t) -
              expChannelPdf r t * Real.log (finiteOutputPdf μ₁ t)) +
              Real.log (c₁ / c₂) * expChannelPdf r t := by
          ext t
          have hF : 0 < F t := div_pos (finiteOutputPdf_pos μ₂ t) hc₂
          have hG : 0 < G t := div_pos (finiteOutputPdf_pos μ₁ t) hc₁
          dsimp [F, G]
          rw [Real.log_div hF.ne' hG.ne', Real.log_div (finiteOutputPdf_pos μ₂ t).ne' hc₂.ne',
            Real.log_div (finiteOutputPdf_pos μ₁ t).ne' hc₁.ne', Real.log_div hc₁.ne' hc₂.ne']; ring
        rw [hcongr]
        have h3 : IntegrableOn (fun t => Real.log (c₁ / c₂) * expChannelPdf r t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log (c₁ / c₂) * expChannelPdf r t) =
              fun t => (Real.log (c₁ / c₂) * r) * Real.exp (-r * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate hr).const_mul _
        exact ((integrable_expChannelPdf_mul_log_finiteOutputPdf μ₂ hr).sub
          (integrable_expChannelPdf_mul_log_finiteOutputPdf μ₁ hr)).add h3
      · have : (fun t => expChannelPdf r t * ((lam₂ - lam₁) * t)) =
            fun t => ((lam₂ - lam₁) * r) * (Real.exp (-r * t) * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate hr).const_mul _
    have hsplit : ∫ t in Ioi (0 : ℝ), H t * Real.log (F t / G t) =
        (∑ i, ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2))) *
          ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₂.r i) t * Real.log (F t / G t)) -
        (∑ j, ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2))) *
          ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₁.r j) t * Real.log (F t / G t)) := by
      have heq : (fun t => H t * Real.log (F t / G t)) =
          fun t => (∑ i, ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2))) *
            (expChannelPdf (μ₂.r i) t * Real.log (F t / G t))) -
          (∑ j, ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2))) *
            (expChannelPdf (μ₁.r j) t * Real.log (F t / G t))) := by
        ext t; dsimp [H]; rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_sub
        (integrable_finsetSum _ fun i _ => (hterm_int (μ₂.r i) (μ₂.hr_pos i)).1.const_mul _)
        (integrable_finsetSum _ fun j _ => (hterm_int (μ₁.r j) (μ₁.hr_pos j)).1.const_mul _),
        integral_finsetSum _ fun i _ => (hterm_int (μ₂.r i) (μ₂.hr_pos i)).1.const_mul _,
        integral_finsetSum _ fun j _ => (hterm_int (μ₁.r j) (μ₁.hr_pos j)).1.const_mul _]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
    have h2_le : ∀ i, ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₂.r i) t * Real.log (F t / G t) ≤
        (lam₁ - lam₂) / μ₂.r i := by
      intro i
      have h := hkkt₂ i
      have hadd : (fun t => expChannelPdf (μ₂.r i) t * (Real.log (F t / G t) + (lam₂ - lam₁) * t)) =
          fun t => expChannelPdf (μ₂.r i) t * Real.log (F t / G t) +
            expChannelPdf (μ₂.r i) t * ((lam₂ - lam₁) * t) := by ext t; ring
      rw [hadd, integral_add (hterm_int (μ₂.r i) (μ₂.hr_pos i)).1 (hterm_int (μ₂.r i) (μ₂.hr_pos i)).2] at h
      have ht_val : ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₂.r i) t * ((lam₂ - lam₁) * t) =
          (lam₂ - lam₁) / μ₂.r i := by
        have : (fun t => expChannelPdf (μ₂.r i) t * ((lam₂ - lam₁) * t)) =
            fun t => (lam₂ - lam₁) * (expChannelPdf (μ₂.r i) t * t) := by ext t; ring
        rw [this, integral_const_mul, integral_t_mul_expChannelPdf (μ₂.hr_pos i), div_eq_mul_inv]
      rw [ht_val] at h
      have hneg : (lam₂ - lam₁) / μ₂.r i = -((lam₁ - lam₂) / μ₂.r i) := by ring
      linarith
    have h1_ge : ∀ j, (lam₁ - lam₂) / μ₁.r j ≤
        ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₁.r j) t * Real.log (F t / G t) := by
      intro j
      have h := hkkt₁ j
      have hadd : (fun t => expChannelPdf (μ₁.r j) t * (Real.log (F t / G t) + (lam₂ - lam₁) * t)) =
          fun t => expChannelPdf (μ₁.r j) t * Real.log (F t / G t) +
            expChannelPdf (μ₁.r j) t * ((lam₂ - lam₁) * t) := by ext t; ring
      rw [hadd, integral_add (hterm_int (μ₁.r j) (μ₁.hr_pos j)).1 (hterm_int (μ₁.r j) (μ₁.hr_pos j)).2] at h
      have ht_val : ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₁.r j) t * ((lam₂ - lam₁) * t) =
          (lam₂ - lam₁) / μ₁.r j := by
        have : (fun t => expChannelPdf (μ₁.r j) t * ((lam₂ - lam₁) * t)) =
            fun t => (lam₂ - lam₁) * (expChannelPdf (μ₁.r j) t * t) := by ext t; ring
        rw [this, integral_const_mul, integral_t_mul_expChannelPdf (μ₁.hr_pos j), div_eq_mul_inv]
      rw [ht_val] at h
      have hneg : (lam₂ - lam₁) / μ₁.r j = -((lam₁ - lam₂) / μ₁.r j) := by ring
      linarith
    rw [hsplit]
    have hsum2 : ∑ i, ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2))) *
          ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₂.r i) t * Real.log (F t / G t) ≤
        (lam₁ - lam₂) * weightedRateTransform μ₂ c₂ a := by
      unfold weightedRateTransform
      rw [mul_comm, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hw_nn : 0 ≤ (μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2)) :=
        mul_nonneg (div_nonneg (μ₂.hp_pos i).le hc₂.le) (div_nonneg (μ₂.hr_pos i).le (by positivity))
      calc ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2))) *
            ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₂.r i) t * Real.log (F t / G t)
          ≤ ((μ₂.p i / c₂) * (μ₂.r i / (μ₂.r i ^ 2 + a ^ 2))) * ((lam₁ - lam₂) / μ₂.r i) :=
            mul_le_mul_of_nonneg_left (h2_le i) hw_nn
        _ = c₂⁻¹ * (μ₂.p i / (μ₂.r i ^ 2 + a ^ 2) * (lam₁ - lam₂)) := by
            field_simp [(μ₂.hr_pos i).ne', hc₂.ne']
    have hsum1 : (lam₁ - lam₂) * weightedRateTransform μ₁ c₁ a ≤
        ∑ j, ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2))) *
          ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₁.r j) t * Real.log (F t / G t) := by
      unfold weightedRateTransform
      rw [mul_comm, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hw_nn : 0 ≤ (μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2)) :=
        mul_nonneg (div_nonneg (μ₁.hp_pos j).le hc₁.le) (div_nonneg (μ₁.hr_pos j).le (by positivity))
      calc c₁⁻¹ * (μ₁.p j / (μ₁.r j ^ 2 + a ^ 2) * (lam₁ - lam₂))
          = ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2))) * ((lam₁ - lam₂) / μ₁.r j) := by
            field_simp [(μ₁.hr_pos j).ne', hc₁.ne']
        _ ≤ ((μ₁.p j / c₁) * (μ₁.r j / (μ₁.r j ^ 2 + a ^ 2))) *
            ∫ t in Ioi (0 : ℝ), expChannelPdf (μ₁.r j) t * Real.log (F t / G t) :=
            mul_le_mul_of_nonneg_left (h1_ge j) hw_nn
    linarith
  have hdiff_pos : 0 < (lam₁ - lam₂) * (weightedRateTransform μ₂ c₂ a - weightedRateTransform μ₁ c₁ a) :=
    lt_of_lt_of_le hpos_int hkkt_ineq
  have hsub_pos : 0 < weightedRateTransform μ₂ c₂ a - weightedRateTransform μ₁ c₁ a :=
    (mul_pos_iff_of_pos_left (sub_pos.mpr hlam)).mp hdiff_pos
  linarith

/-! ### Theorem 5: Uniform $L^2$ Survival-Function Approximation -/

/-- Change of variables: `E₁(λ t) = ∫_{λ}^∞ e^{-r t} / r dr` for `λ > 0, t > 0`. -/
lemma expIntE1_mul_eq_rate_integral {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    expIntE1 (lam * t) = ∫ r in Ioi lam, Real.exp (-r * t) / r := by
  unfold expIntE1
  have hs := integral_comp_mul_right_Ioi (fun v => Real.exp (-v) / v) lam ht
  rw [smul_eq_mul] at hs
  calc ∫ v in Ioi (lam * t), Real.exp (-v) / v
      = t * (t⁻¹ * ∫ v in Ioi (lam * t), Real.exp (-v) / v) := by field_simp [ht.ne']
    _ = t * ∫ r in Ioi lam, Real.exp (-(r * t)) / (r * t) := by rw [← hs]
    _ = ∫ r in Ioi lam, t * (Real.exp (-(r * t)) / (r * t)) := (integral_const_mul _ _).symm
    _ = ∫ r in Ioi lam, Real.exp (-r * t) / r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr_pos : 0 < r := lt_trans hlam hr
        field_simp [ht.ne', hr_pos.ne']

/-- Elementary upper bound `E₁(z) ≤ 1 + |log z|` for all `z > 0`. -/
lemma expIntE1_le_one_add_abs_log {z : ℝ} (hz : 0 < z) :
    expIntE1 z ≤ 1 + |Real.log z| := by
  by_cases hz1 : 1 ≤ z
  · calc expIntE1 z ≤ Real.exp (-z) / z := expIntE1_le_exp_div hz
      _ ≤ 1 / 1 := by
          apply div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (by linarith)) one_pos hz1
      _ = 1 := div_one 1
      _ ≤ 1 + |Real.log z| := le_add_of_nonneg_right (abs_nonneg _)
  · push Not at hz1
    have hsplit : expIntE1 z = (∫ v in Ioc z 1, Real.exp (-v) / v) + expIntE1 1 := by
      unfold expIntE1
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrable_exp_div_Ioi hz).mono_set Ioc_subset_Ioi_self)
        (integrable_exp_div_Ioi one_pos), Ioc_union_Ioi_eq_Ioi hz1.le]
    have h1 : ∫ v in Ioc z 1, Real.exp (-v) / v ≤ -Real.log z := by
      have hle : ∫ v in Ioc z 1, Real.exp (-v) / v ≤ ∫ v in Ioc z 1, v⁻¹ := by
        have hinv_cont : ContinuousOn (fun v : ℝ => v⁻¹) (Icc z 1) :=
          continuousOn_inv₀.mono fun v hv => (lt_of_lt_of_le hz hv.1).ne'
        refine setIntegral_mono_on ((integrable_exp_div_Ioi hz).mono_set Ioc_subset_Ioi_self)
          (hinv_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc fun v hv => ?_
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (lt_trans hz hv.1).le)
          (Real.exp_le_one_iff.mpr (by linarith [lt_trans hz hv.1]))
      have hinv : ∫ v in Ioc z 1, v⁻¹ = -Real.log z := by
        rw [← intervalIntegral.integral_of_le hz1.le, integral_inv_of_pos hz one_pos]
        simp [Real.log_one]
      exact hle.trans_eq hinv
    have h2 : expIntE1 1 ≤ 1 := by
      calc expIntE1 1 ≤ Real.exp (-1) / 1 := expIntE1_le_exp_div one_pos
        _ ≤ 1 := by rw [div_one]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have hlog_neg : -Real.log z = |Real.log z| := (abs_of_neg (Real.log_neg hz hz1)).symm
    linarith

/-- **Lemma 4 (Part 3, boundary vanishing at `0⁺` for Theorem 5):**
`ℓ(f(t), g(t)) * (S(t) - c E₁(λ t))² → 0` as `t ↓ 0`. -/
theorem thm5_boundary_tendsto_zero_zero {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Tendsto (fun t => recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
      (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  -- For 0 < t ≤ min (1 / (2 lam)) (c / (2 * e)), g(t) = c e^{-λ t} / t ≥ c / (2 t)
  -- and ℓ(f t, g t) ≤ (2 + 2 |log(f/g)|) / g(t) ≤ C t (1 + |log t|),
  -- while |H(t)| ≤ 1 + c (1 + |log(λ t)|) ≤ C' (1 + |log t|),
  -- so ℓ(t) H(t)² ≤ C'' t (1 + |log t|)³ → 0 as t ↓ 0!
  obtain ⟨C₃, hC₃, hlog_bd, _⟩ := thm5_fubini_majorant μ hc hlam
  let K_H := 1 + c * (1 + |Real.log lam|) + c
  have hK_H : 0 < K_H := by positivity
  -- As t ↓ 0, t * (1 + |log t|)³ → 0
  have ht_log3 : Tendsto (fun t : ℝ => t * (1 + |Real.log t|) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    -- Expand (1 + |log t|)³ = 1 + 3|log t| + 3|log t|² + |log t|³; each t * |log t|^k → 0
    have hlog_k : ∀ k : ℕ, Tendsto (fun t : ℝ => t * |Real.log t| ^ k) (𝓝[>] 0) (𝓝 0) := by
      intro k
      have hp : (0 : ℝ) < (1 : ℝ) / (k + 1 : ℕ) := by positivity
      have hbase := tendsto_log_mul_rpow_nhdsGT_zero hp
      have hrpow : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / (k + 1 : ℕ))) (𝓝[>] 0) (𝓝 0) := by
        have htend := (Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ)) |>.tendsto
        rw [Real.zero_rpow hp.ne'] at htend
        exact htend.mono_left nhdsWithin_le_nhds
      have hprod := (hbase.abs.pow k).mul hrpow
      rw [abs_zero, mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht' _), mul_pow, mul_assoc,
        ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht'.le, ← Real.rpow_add ht']
      have hexp : (1 : ℝ) / (k + 1 : ℕ) * (k : ℝ) + (1 : ℝ) / (k + 1 : ℕ) = 1 := by
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      rw [hexp, Real.rpow_one, mul_comm]
    have hcomb := (((hlog_k 0).add ((hlog_k 1).const_mul 3)).add ((hlog_k 2).const_mul 3)).add (hlog_k 3)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun t => by ring
  let M₀ := (2 / (c * Real.exp (-lam))) * (2 + 2 * C₃ * 2) * K_H ^ 2
  have htend_rhs : Tendsto (fun t : ℝ => M₀ * (t * (1 + |Real.log t|) ^ 3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht_log3.const_mul M₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact mul_nonneg (recLogMean_pos (finiteOutputPdf_pos μ t)
      (div_pos (mul_pos hc (Real.exp_pos _)) ht')).le (sq_nonneg _)
  · have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht ht1
    have ht' : 0 < t := ht
    have hg_pos : 0 < kktRefDensity c lam t := div_pos (mul_pos hc (Real.exp_pos _)) ht'
    have hg_ge : c * Real.exp (-lam) / t ≤ kktRefDensity c lam t := by
      unfold kktRefDensity
      apply div_le_div_of_nonneg_right _ ht'.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc.le
    have hℓ_bd : recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) ≤
        (2 / (c * Real.exp (-lam))) * (2 + 2 * C₃ * 2) * t * (1 + |Real.log t|) := by
      have h1 := recLogMean_mul_max_le (finiteOutputPdf_pos μ t) hg_pos
      have h2 : recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) * kktRefDensity c lam t ≤
          2 + 2 * |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)| :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (recLogMean_pos (finiteOutputPdf_pos μ t) hg_pos).le).trans h1
      have h3 : 2 + 2 * |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)| ≤
          (2 + 2 * C₃ * 2) * (1 + |Real.log t|) := by
        have hlb := hlog_bd t ht'
        nlinarith [abs_nonneg (Real.log t)]
      have h4 : recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) ≤
          ((2 + 2 * C₃ * 2) * (1 + |Real.log t|)) / (c * Real.exp (-lam) / t) := by
        rw [le_div_iff₀ (div_pos (mul_pos hc (Real.exp_pos _)) ht')]
        exact (mul_le_mul_of_nonneg_left hg_ge
          (recLogMean_pos (finiteOutputPdf_pos μ t) hg_pos).le).trans (h2.trans h3)
      calc recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t)
          ≤ ((2 + 2 * C₃ * 2) * (1 + |Real.log t|)) / (c * Real.exp (-lam) / t) := h4
        _ = (1 / (c * Real.exp (-lam))) * (2 + 2 * C₃ * 2) * t * (1 + |Real.log t|) := by
            field_simp [hc.ne', (Real.exp_pos (-lam)).ne', ht'.ne']
        _ ≤ (2 / (c * Real.exp (-lam))) * (2 + 2 * C₃ * 2) * t * (1 + |Real.log t|) := by
            have hnn : 0 ≤ (2 + 2 * C₃ * 2) * t * (1 + |Real.log t|) := by positivity
            have hinv : 1 / (c * Real.exp (-lam)) ≤ 2 / (c * Real.exp (-lam)) := by
              gcongr; norm_num
            nlinarith
    have hH_bd : |finiteSurvival μ t - c * expIntE1 (lam * t)| ≤ K_H * (1 + |Real.log t|) := by
      have hS_le : finiteSurvival μ t ≤ 1 := by
        unfold finiteSurvival
        calc ∑ i, μ.p i * Real.exp (-μ.r i * t)
            ≤ ∑ i, μ.p i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith [μ.hr_pos i])) (μ.hp_pos i).le
          _ = 1 := by simp [μ.hp_sum]
      have hS_nn : 0 ≤ finiteSurvival μ t :=
        Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp_pos i).le (Real.exp_nonneg _)
      have hE1_le : expIntE1 (lam * t) ≤ 1 + |Real.log lam| + |Real.log t| := by
        have h1 := expIntE1_le_one_add_abs_log (mul_pos hlam ht')
        rw [Real.log_mul hlam.ne' ht'.ne'] at h1
        linarith [abs_add_le (Real.log lam) (Real.log t)]
      have hE1_nn : 0 ≤ expIntE1 (lam * t) := expIntE1_nonneg (mul_pos hlam ht')
      calc |finiteSurvival μ t - c * expIntE1 (lam * t)|
          ≤ |finiteSurvival μ t| + |c * expIntE1 (lam * t)| := abs_sub _ _
        _ = finiteSurvival μ t + c * expIntE1 (lam * t) := by
            rw [abs_of_nonneg hS_nn, abs_of_nonneg (mul_nonneg hc.le hE1_nn)]
        _ ≤ 1 + c * (1 + |Real.log lam| + |Real.log t|) := by nlinarith
        _ ≤ K_H * (1 + |Real.log t|) := by
            have hdiff : K_H * (1 + |Real.log t|) - (1 + c * (1 + |Real.log lam| + |Real.log t|)) =
                c + (1 + c + c * |Real.log lam|) * |Real.log t| := by dsimp [K_H]; ring
            have hnn : 0 ≤ c + (1 + c + c * |Real.log lam|) * |Real.log t| := by positivity
            linarith
    have hH2_bd : (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2 ≤
        K_H ^ 2 * (1 + |Real.log t|) ^ 2 := by
      have hsq := mul_self_le_mul_self (abs_nonneg _) hH_bd
      rw [← sq, sq_abs, ← sq] at hsq
      linarith [show (K_H * (1 + |Real.log t|)) ^ 2 = K_H ^ 2 * (1 + |Real.log t|) ^ 2 by ring]
    calc recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
          (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2
        ≤ ((2 / (c * Real.exp (-lam))) * (2 + 2 * C₃ * 2) * t * (1 + |Real.log t|)) *
            (K_H ^ 2 * (1 + |Real.log t|) ^ 2) :=
          mul_le_mul hℓ_bd hH2_bd (sq_nonneg _) (by positivity)
      _ = M₀ * (t * (1 + |Real.log t|) ^ 3) := by dsimp [M₀]; ring

/-- **Lemma 4 (Part 4, boundary vanishing at `∞` for Theorem 5):**
`ℓ(f(t), g(t)) * (S(t) - c E₁(λ t))² → 0` as `t → ∞`. -/
theorem thm5_boundary_tendsto_zero_top {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Tendsto (fun t => recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
      (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨r₀, hr₀, hr₀_le⟩ : ∃ r₀ > 0, ∀ i, r₀ ≤ μ.r i := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ μ.r Finset.univ_nonempty
    exact ⟨μ.r i₀, μ.hr_pos i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨C₃, hC₃, hlog_bd, _⟩ := thm5_fubini_majorant μ hc hlam
  let rmin := min r₀ lam
  have hrmin : 0 < rmin := lt_min hr₀ hlam
  let KH := max r₀⁻¹ lam⁻¹
  have hKH : 0 < KH := lt_max_of_lt_left (inv_pos.mpr hr₀)
  let M_fg := 1 + c
  let K_top := 2 * KH ^ 2 * (2 + 4 * C₃) * M_fg
  have htend_rhs : Tendsto (fun t => K_top * (1 + t) * Real.exp (-rmin * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.exp (-rmin * t)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrmin)).congr fun t => ?_
      simp [neg_mul]
    have h2 : Tendsto (fun t => t * Real.exp (-rmin * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hrmin)
      have hs := h.const_mul rmin⁻¹
      rw [mul_zero] at hs
      refine hs.congr fun t => ?_
      dsimp; rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hrmin.ne', one_mul, neg_mul]
    have hcomb := (h1.const_mul K_top).add (h2.const_mul K_top)
    rw [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun t => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (recLogMean_pos (finiteOutputPdf_pos μ t)
      (div_pos (mul_pos hc (Real.exp_pos _)) ht)).le (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht : 0 < t := lt_of_lt_of_le one_pos ht1
    have hf_pos : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
    have hg_pos : 0 < kktRefDensity c lam t := div_pos (mul_pos hc (Real.exp_pos _)) ht
    -- |H(t)| ≤ KH * (f(t) + g(t))
    have hS_le : finiteSurvival μ t ≤ r₀⁻¹ * finiteOutputPdf μ t := by
      unfold finiteSurvival finiteOutputPdf expChannelPdf
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : 1 ≤ r₀⁻¹ * μ.r i := by rw [inv_mul_eq_div, one_le_div hr₀]; exact hr₀_le i
      have hnn : 0 ≤ μ.p i * Real.exp (-μ.r i * t) := mul_nonneg (μ.hp_pos i).le (Real.exp_nonneg _)
      calc μ.p i * Real.exp (-μ.r i * t)
          = 1 * (μ.p i * Real.exp (-μ.r i * t)) := (one_mul _).symm
        _ ≤ (r₀⁻¹ * μ.r i) * (μ.p i * Real.exp (-μ.r i * t)) := mul_le_mul_of_nonneg_right h1 hnn
        _ = r₀⁻¹ * (μ.p i * (μ.r i * Real.exp (-μ.r i * t))) := by ring
    have hE1_le : c * expIntE1 (lam * t) ≤ lam⁻¹ * kktRefDensity c lam t := by
      have h1 := expIntE1_le_exp_div (mul_pos hlam ht)
      have h2 : c * (Real.exp (-(lam * t)) / (lam * t)) = lam⁻¹ * kktRefDensity c lam t := by
        unfold kktRefDensity; field_simp [hlam.ne', ht.ne']
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hc.le
    have hH_le : |finiteSurvival μ t - c * expIntE1 (lam * t)| ≤
        KH * (finiteOutputPdf μ t + kktRefDensity c lam t) := by
      have hS_nn : 0 ≤ finiteSurvival μ t :=
        Finset.sum_nonneg fun i _ => mul_nonneg (μ.hp_pos i).le (Real.exp_nonneg _)
      have hE1_nn : 0 ≤ c * expIntE1 (lam * t) := mul_nonneg hc.le (expIntE1_nonneg (mul_pos hlam ht))
      calc |finiteSurvival μ t - c * expIntE1 (lam * t)|
          ≤ finiteSurvival μ t + c * expIntE1 (lam * t) := by
            simpa [abs_of_nonneg hS_nn, abs_of_nonneg hE1_nn] using
              abs_sub (finiteSurvival μ t) (c * expIntE1 (lam * t))
        _ ≤ r₀⁻¹ * finiteOutputPdf μ t + lam⁻¹ * kktRefDensity c lam t := add_le_add hS_le hE1_le
        _ ≤ KH * finiteOutputPdf μ t + KH * kktRefDensity c lam t :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hf_pos.le)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hg_pos.le)
        _ = KH * (finiteOutputPdf μ t + kktRefDensity c lam t) := by ring
    have hH2_le : (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2 ≤
        KH ^ 2 * (finiteOutputPdf μ t + kktRefDensity c lam t) ^ 2 := by
      have hsq := mul_self_le_mul_self (abs_nonneg _) hH_le
      rw [← sq, sq_abs, ← sq] at hsq
      linarith [show (KH * (finiteOutputPdf μ t + kktRefDensity c lam t)) ^ 2 =
        KH ^ 2 * (finiteOutputPdf μ t + kktRefDensity c lam t) ^ 2 by ring]
    have hfg_le : finiteOutputPdf μ t + kktRefDensity c lam t ≤ M_fg * Real.exp (-rmin * t) := by
      have hf_e : finiteOutputPdf μ t ≤ Real.exp (-rmin * t) := by
        unfold finiteOutputPdf expChannelPdf
        calc ∑ i, μ.p i * (μ.r i * Real.exp (-μ.r i * t))
            ≤ ∑ i, μ.p i * Real.exp (-rmin * t) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ.hp_pos i).le
              have he : Real.exp (-μ.r i * t) ≤ Real.exp (-rmin * t) :=
                Real.exp_le_exp.mpr (by nlinarith [min_le_left r₀ lam, hr₀_le i])
              nlinarith [μ.hr_le_one i, Real.exp_pos (-μ.r i * t)]
          _ = Real.exp (-rmin * t) := by rw [← Finset.sum_mul, μ.hp_sum, one_mul]
      have hg_e : kktRefDensity c lam t ≤ c * Real.exp (-rmin * t) := by
        unfold kktRefDensity
        calc c * Real.exp (-lam * t) / t
            ≤ c * Real.exp (-lam * t) / 1 := by
              apply div_le_div_of_nonneg_left (mul_nonneg hc.le (Real.exp_nonneg _)) one_pos ht1
          _ = c * Real.exp (-lam * t) := div_one _
          _ ≤ c * Real.exp (-rmin * t) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_right r₀ lam])) hc.le
      dsimp [M_fg]; linarith
    have hlog_t : |Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)| ≤ 2 * C₃ * (1 + t) := by
      have h1 := hlog_bd t ht
      have hlogt : |Real.log t| ≤ t := by
        rw [abs_of_nonneg (Real.log_nonneg ht1)]; exact Real.log_le_self ht.le
      nlinarith
    have hℓ_fg : recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
        (finiteOutputPdf μ t + kktRefDensity c lam t) ≤ 2 * (2 + 4 * C₃) * (1 + t) := by
      have h1 := recLogMean_mul_max_le hf_pos hg_pos
      have h2 : finiteOutputPdf μ t + kktRefDensity c lam t ≤
          2 * max (finiteOutputPdf μ t) (kktRefDensity c lam t) := by
        linarith [le_max_left (finiteOutputPdf μ t) (kktRefDensity c lam t),
          le_max_right (finiteOutputPdf μ t) (kktRefDensity c lam t)]
      calc recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
            (finiteOutputPdf μ t + kktRefDensity c lam t)
          ≤ 2 * (recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
              max (finiteOutputPdf μ t) (kktRefDensity c lam t)) := by
            have := mul_le_mul_of_nonneg_left h2 (recLogMean_pos hf_pos hg_pos).le
            linarith
        _ ≤ 2 * (2 + 2 * (2 * C₃ * (1 + t))) := by linarith
        _ ≤ 2 * (2 + 4 * C₃) * (1 + t) := by nlinarith
    calc recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
          (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2
        ≤ KH ^ 2 * (recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
            (finiteOutputPdf μ t + kktRefDensity c lam t) *
            (finiteOutputPdf μ t + kktRefDensity c lam t)) := by
          have := mul_le_mul_of_nonneg_left hH2_le (recLogMean_pos hf_pos hg_pos).le
          linarith [show recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
            (KH ^ 2 * (finiteOutputPdf μ t + kktRefDensity c lam t) ^ 2) =
            KH ^ 2 * (recLogMean (finiteOutputPdf μ t) (kktRefDensity c lam t) *
            (finiteOutputPdf μ t + kktRefDensity c lam t) *
            (finiteOutputPdf μ t + kktRefDensity c lam t)) by ring]
      _ ≤ KH ^ 2 * ((2 * (2 + 4 * C₃) * (1 + t)) * (M_fg * Real.exp (-rmin * t))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact mul_le_mul hℓ_fg hfg_le (add_pos hf_pos hg_pos).le (by positivity)
      _ = K_top * (1 + t) * Real.exp (-rmin * t) := by dsimp [K_top]; ring

/-- Elementary integral `∫₁^∞ (1 + log r) / r² dr = 2`. -/
lemma integral_one_add_log_div_sq :
    (∫ r in Ioi (1 : ℝ), (1 + Real.log r) / r ^ 2) = 2 := by
  have hderiv : ∀ r ∈ Ioi (1 : ℝ), HasDerivAt (fun x => -(2 + Real.log x) / x) ((1 + Real.log r) / r ^ 2) r := by
    intro r hr
    have hr' : 0 < r := lt_trans one_pos hr
    have hnum : HasDerivAt (fun x => -(2 + Real.log x)) (-(r⁻¹)) r := by
      convert ((hasDerivAt_const r (2 : ℝ)).add (Real.hasDerivAt_log hr'.ne')).neg using 1
      ring
    have hdiv := hnum.div (hasDerivAt_id r) hr'.ne'
    convert hdiv using 1
    · ext x; rfl
    · simp only [id_eq]; field_simp [hr'.ne']; ring
  have hint : IntegrableOn (fun r => (1 + Real.log r) / r ^ 2) (Ioi (1 : ℝ)) := by
    -- Bounded by 2 * r^{-3/2} on (1, ∞) since log r ≤ 2 r^{1/2}
    have hpow : IntegrableOn (fun r : ℝ => r ^ (-(3 : ℝ) / 2)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) one_pos
    have hmeas : Measurable (fun r : ℝ => (1 + Real.log r) / r ^ 2) := by fun_prop
    refine (hpow.const_mul 3).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := lt_trans one_pos hr1
    have hlog : Real.log r ≤ 2 * r ^ ((1 : ℝ) / 2) := by
      have := Real.log_le_rpow_div hr0.le (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have h1_le : 1 ≤ r ^ ((1 : ℝ) / 2) := Real.one_le_rpow hr1.le (by norm_num)
    rw [Real.norm_of_nonneg (div_nonneg (by linarith [Real.log_nonneg hr1.le]) (sq_nonneg _))]
    calc (1 + Real.log r) / r ^ 2
        ≤ (3 * r ^ ((1 : ℝ) / 2)) / r ^ 2 := by gcongr; linarith
      _ = 3 * r ^ (-(3 : ℝ) / 2) := by
          rw [mul_div_assoc, ← Real.rpow_two r, ← Real.rpow_sub hr0]; norm_num
  have htend_top : Tendsto (fun T => -(2 + Real.log T) / T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(2 / T)) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (-2 : ℝ)
      rw [mul_zero] at h
      exact h.congr fun T => by ring
    have h2 : Tendsto (fun T : ℝ => -(Real.log T / T)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).neg
      simpa using this
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hT.ne']; ring
  have hlim_int := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
  have hftc : ∀ T > 1, ∫ r in (1 : ℝ)..T, (1 + Real.log r) / r ^ 2 = -(2 + Real.log T) / T + 2 := by
    intro T hT
    have hcont : ContinuousOn (fun r => (1 + Real.log r) / r ^ 2) (Icc 1 T) := by
      refine ContinuousOn.div (continuousOn_const.add (Real.continuousOn_log.mono fun r hr =>
        (lt_of_lt_of_le one_pos hr.1).ne')) (continuousOn_pow 2) fun r hr =>
        pow_ne_zero 2 (lt_of_lt_of_le one_pos hr.1).ne'
    have hd : ∀ r ∈ uIcc (1 : ℝ) T,
        HasDerivAt (fun x => -(2 + Real.log x) / x) ((1 + Real.log r) / r ^ 2) r := by
      intro r hr
      rw [uIcc_of_le hT.le] at hr
      have hr' : 0 < r := lt_of_lt_of_le one_pos hr.1
      have hnum : HasDerivAt (fun x => -(2 + Real.log x)) (-(r⁻¹)) r := by
        convert ((hasDerivAt_const r (2 : ℝ)).add (Real.hasDerivAt_log hr'.ne')).neg using 1
        ring
      have hdiv := hnum.div (hasDerivAt_id r) hr'.ne'
      convert hdiv using 1
      · ext x; rfl
      · simp only [id_eq]; field_simp [hr'.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hT.le)]
    simp [Real.log_one]
  have hlim_rhs : Tendsto (fun T => -(2 + Real.log T) / T + 2) atTop (𝓝 2) := by
    simpa using htend_top.add (tendsto_const_nhds (x := (2 : ℝ)))
  have hlim_eq : Tendsto (fun T => ∫ r in (1 : ℝ)..T, (1 + Real.log r) / r ^ 2) atTop (𝓝 2) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (hftc T hT).symm
  exact tendsto_nhds_unique hlim_int hlim_eq

/-- **Theorem 5 (Uniform $L^2$ Survival-Function Approximation):**
For every finite optimal rate input `μ` with `0 < λ ≤ 1` and `0 < c ≤ 1` satisfying the KKT
conditions `∫ p_{r_i} log(f/g) = 0` on `supp(μ)`, `∫ p_r log(f/g) ≥ 0` on `[λ, 1]`, and the
boundary contact `∫ p_1 log(f/g) = 0`, the output survival function `S(t)` satisfies
`∫₀^∞ [S(t) - c E₁(λ t)]² dt ≤ 4 c`. -/
theorem uniform_l2_survival_bound {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {c lam : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hkkt_supp : ∀ i : Fin m,
      ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t *
        Real.log (finiteOutputPdf μ t / kktRefDensity c lam t) = 0)
    (hkkt_dom : ∀ r ∈ Icc lam 1,
      0 ≤ ∫ t in Ioi (0 : ℝ), expChannelPdf r t *
        Real.log (finiteOutputPdf μ t / kktRefDensity c lam t))
    (hkkt_one :
      ∫ t in Ioi (0 : ℝ), expChannelPdf 1 t *
        Real.log (finiteOutputPdf μ t / kktRefDensity c lam t) = 0) :
    ∫ t in Ioi (0 : ℝ), (finiteSurvival μ t - c * expIntE1 (lam * t)) ^ 2 ≤ 4 * c := by
  let f := finiteOutputPdf μ
  let g := kktRefDensity c lam
  let H := fun t => finiteSurvival μ t - c * expIntE1 (lam * t)
  let ℓ := fun t => recLogMean (f t) (g t)
  -- Step 1: H'(t) = -(f(t) - g(t)) for t > 0
  have hH_deriv : ∀ t > 0, HasDerivAt H (-(f t - g t)) t := by
    intro t ht
    have hS : HasDerivAt (finiteSurvival μ) (-(f t)) t := by
      unfold finiteSurvival f finiteOutputPdf expChannelPdf
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => by
        have he : HasDerivAt (fun s => Real.exp (-μ.r i * s)) (-μ.r i * Real.exp (-μ.r i * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ.r i)).exp
        exact he.const_mul (μ.p i)
      convert h using 1
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    have hE : HasDerivAt (fun s => c * expIntE1 (lam * s)) (-(g t)) t := by
      have he1 := (hasDerivAt_expIntE1 (mul_pos hlam0 ht)).comp t ((hasDerivAt_id t).const_mul lam)
      have he2 := he1.const_mul c
      convert he2 using 1
      · ext s; rfl
      · change -(kktRefDensity c lam t) = _
        unfold kktRefDensity; field_simp [hlam0.ne', ht.ne']
    convert hS.sub hE using 1; ring
  -- Step 2: ℓ'(t) ≥ 1 for all t > 0
  have hℓ_ge1 : ∀ t > 0, 1 ≤ deriv ℓ t := fun t ht => by
    have hf_d := finiteOutputPdf_deriv_le_neg_sq μ ht.le
    have hg_d := kktRefDensity_deriv_le_neg_sq hc0 hc1 hlam0 ht
    exact recLogMean_deriv_ge_one hf_d.1 hg_d.1 (finiteOutputPdf_pos μ t)
      (div_pos (mul_pos hc0 (Real.exp_pos _)) ht)
      (by linarith [hf_d.2]) (by linarith [hg_d.2])
  -- Step 3: For every 0 < ε < T, 1/2 * ∫_ε^T H(t)² dt ≤ ∫_ε^T H(t) log(f/g) dt + 1/2 ℓ(T) H(T)² - 1/2 ℓ(ε) H(ε)²
  have hibp_bound : ∀ ε T, 0 < ε → ε < T →
      (1 / 2 : ℝ) * ∫ t in ε..T, H t ^ 2 ≤
        (∫ t in ε..T, H t * Real.log (f t / g t)) + (1 / 2 : ℝ) * (ℓ T * H T ^ 2 - ℓ ε * H ε ^ 2) := by
    intro ε T hε hεT
    have hℓ_diff : ∀ t ∈ uIcc ε T, HasDerivAt ℓ (deriv ℓ t) t := by
      intro t ht; rw [uIcc_of_le hεT.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      exact (hasDerivAt_recLogMean_comp (finiteOutputPdf_deriv_le_neg_sq μ ht0.le).1
        (kktRefDensity_deriv_le_neg_sq hc0 hc1 hlam0 ht0).1
        (finiteOutputPdf_pos μ t) (div_pos (mul_pos hc0 (Real.exp_pos _)) ht0)).differentiableAt.hasDerivAt
    have hd_prod : ∀ t ∈ uIcc ε T,
        HasDerivAt (fun s => (1 / 2 : ℝ) * (ℓ s * H s ^ 2))
          ((1 / 2 : ℝ) * deriv ℓ t * H t ^ 2 - H t * Real.log (f t / g t)) t := by
      intro t ht; rw [uIcc_of_le hεT.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      have hH2 : HasDerivAt (fun s => H s ^ 2) (2 * H t * (-(f t - g t))) t := by
        convert (hH_deriv t ht0).pow 2 using 1; ring
      have hprod := ((hℓ_diff t (by rw [uIcc_of_le hεT.le]; exact ht)).mul hH2).const_mul (1 / 2 : ℝ)
      convert hprod using 1
      have hlog := recLogMean_mul_sub (finiteOutputPdf_pos μ t)
        (show 0 < kktRefDensity c lam t from div_pos (mul_pos hc0 (Real.exp_pos (-lam * t))) ht0)
      dsimp only [ℓ, f, g]
      rw [← hlog]; ring
    have hH_cont : ContinuousOn H (Icc ε T) := by
      intro t ht; exact (hH_deriv t (lt_of_lt_of_le hε ht.1)).continuousAt.continuousWithinAt
    have hHlog_cont : ContinuousOn (fun t => H t * Real.log (f t / g t)) (Icc ε T) := by
      have hf_c : Continuous f := by unfold f finiteOutputPdf expChannelPdf; fun_prop
      have hg_c : ContinuousOn g (Icc ε T) := by
        unfold g kktRefDensity
        exact (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
          continuousOn_id fun t ht => (lt_of_lt_of_le hε ht.1).ne'
      exact hH_cont.mul (ContinuousOn.log (hf_c.continuousOn.div hg_c fun t ht =>
        (div_pos (mul_pos hc0 (Real.exp_pos _)) (lt_of_lt_of_le hε ht.1)).ne')
        fun t ht => (div_pos (finiteOutputPdf_pos μ t)
          (div_pos (mul_pos hc0 (Real.exp_pos _)) (lt_of_lt_of_le hε ht.1))).ne')
    -- Continuity of deriv ℓ on [ε, T] by dominated convergence on [0, 1]
    have hcont_dℓ : ContinuousOn (deriv ℓ) (Icc ε T) := by
      intro t ht
      have hf_c : Continuous f := by unfold f finiteOutputPdf expChannelPdf; fun_prop
      have hf'_c : Continuous (fun s => -(∑ i, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * s))) := by fun_prop
      have hg_c : ContinuousOn g (Icc ε T) := by
        unfold g kktRefDensity
        exact (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
          continuousOn_id fun s hs => (lt_of_lt_of_le hε hs.1).ne'
      have hinv_c : ContinuousOn (fun s : ℝ => s⁻¹) (Icc ε T) :=
        continuousOn_inv₀.mono fun s hs => (lt_of_lt_of_le hε hs.1).ne'
      have hg'_c : ContinuousOn (fun s => -(lam + s⁻¹) * g s) (Icc ε T) :=
        ((continuousOn_const.add hinv_c).neg).mul hg_c
      have heq_d : ∀ s ∈ Icc ε T, deriv ℓ s =
          ∫ z in (0 : ℝ)..1, -(z * (-(∑ i, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * s))) +
            (1 - z) * (-(lam + s⁻¹) * g s)) / (z * f s + (1 - z) * g s) ^ 2 := fun s hs =>
        (hasDerivAt_recLogMean_comp (finiteOutputPdf_deriv_le_neg_sq μ (lt_of_lt_of_le hε hs.1).le).1
          (kktRefDensity_deriv_le_neg_sq hc0 hc1 hlam0 (lt_of_lt_of_le hε hs.1)).1
          (finiteOutputPdf_pos μ s) (div_pos (mul_pos hc0 (Real.exp_pos _)) (lt_of_lt_of_le hε hs.1))).deriv
      refine ContinuousWithinAt.congr ?_ heq_d (heq_d t ht)
      have hcont_prod : ContinuousOn (fun p : ℝ × ℝ =>
          -(p.2 * (-(∑ i, μ.p i * μ.r i ^ 2 * Real.exp (-μ.r i * p.1))) +
            (1 - p.2) * (-(lam + p.1⁻¹) * g p.1)) / (p.2 * f p.1 + (1 - p.2) * g p.1) ^ 2)
          (Icc ε T ×ˢ Icc 0 1) := by
        refine ContinuousOn.div ?_ ?_ fun p hp => ?_
        · exact ((continuousOn_snd.mul (hf'_c.comp continuous_fst).continuousOn).add
            ((continuousOn_const.sub continuousOn_snd).mul
              (hg'_c.comp (continuousOn_fst (s := Icc ε T ×ˢ Icc 0 1)) fun p hp => hp.1))).neg
        · exact (((continuousOn_snd.mul (hf_c.comp continuous_fst).continuousOn).add
            ((continuousOn_const.sub continuousOn_snd).mul
              (hg_c.comp (continuousOn_fst (s := Icc ε T ×ˢ Icc 0 1)) fun p hp => hp.1))).pow 2)
        · have hfp := finiteOutputPdf_pos μ p.1
          have hgp : 0 < g p.1 := div_pos (mul_pos hc0 (Real.exp_pos (-lam * p.1))) (lt_of_lt_of_le hε hp.1.1)
          have hm := lt_min hfp hgp
          have h1 : p.2 * min (f p.1) (g p.1) ≤ p.2 * f p.1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hp.2.1
          have h2 : (1 - p.2) * min (f p.1) (g p.1) ≤ (1 - p.2) * g p.1 :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hp.2.2)
          have hpos : 0 < p.2 * f p.1 + (1 - p.2) * g p.1 := by linarith
          exact pow_ne_zero 2 hpos.ne'
      obtain ⟨M_b, hM_b⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_prod
      rw [ContinuousWithinAt]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M_b) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hc := hcont_prod.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hs, hz⟩)
        exact hc.aestronglyMeasurable measurableSet_Icc |>.mono_set
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        filter_upwards with z hz
        rw [uIoc_of_le zero_le_one] at hz
        exact hM_b (s, z) ⟨hs, hz.1.le, hz.2⟩
      · filter_upwards with z hz
        rw [uIoc_of_le zero_le_one] at hz
        exact hcont_prod.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨hs, hz.1.le, hz.2⟩) t ht
    have hint1 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * deriv ℓ t * H t ^ 2) volume ε T :=
      ((continuousOn_const.mul hcont_dℓ).mul (hH_cont.pow 2)).intervalIntegrable_of_Icc hεT.le
    have hint2 : IntervalIntegrable (fun t => H t * Real.log (f t / g t)) volume ε T :=
      hHlog_cont.intervalIntegrable_of_Icc hεT.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    have hmono : (1 / 2 : ℝ) * ∫ t in ε..T, H t ^ 2 ≤ ∫ t in ε..T, (1 / 2 : ℝ) * deriv ℓ t * H t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hεT.le
        ((continuousOn_const.mul (hH_cont.pow 2)).intervalIntegrable_of_Icc hεT.le) hint1 fun t ht => ?_
      have hge := hℓ_ge1 t (lt_of_lt_of_le hε ht.1)
      nlinarith [sq_nonneg (H t)]
    linarith
  -- Step 4: Upper bound on ∫₀^∞ H(t) log(f(t)/g(t)) dt ≤ 2 * c
  -- First, for every r > 1, ∫₀^∞ p_r(t) log(f(t)/g(t)) dt ≥ -1 - log r
  have hforb_lower : ∀ r > 1,
      -1 - Real.log r ≤ ∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t) := by
    intro r hr1
    have hr0 : 0 < r := lt_trans one_pos hr1
    -- From hkkt_one: ∫ p_1 log f = ∫ p_1 log g = log c + γ - lam, and f(t) ≤ f(0) gives log f(0) ≥ log c + γ - lam
    have hlogf0 : Real.log c + eulerLogConstant - lam ≤ Real.log (f 0) := by
      have hf0 : 0 < f 0 := finiteOutputPdf_pos μ 0
      -- f(t) ≤ f(0) for all t ≥ 0
      have hf_le0 : ∀ t ≥ 0, f t ≤ f 0 := fun t ht => by
        unfold f finiteOutputPdf expChannelPdf
        simp only [mul_zero, Real.exp_zero, mul_one]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (μ.hr_pos i).le (Real.exp_le_one_iff.mpr (by nlinarith [μ.hr_pos i])))
          (μ.hp_pos i).le
      -- ∫ p_1 log f ≤ ∫ p_1 log(f 0) = log(f 0)
      have h1 : ∫ t in Ioi (0 : ℝ), expChannelPdf 1 t * Real.log (f t) ≤ Real.log (f 0) := by
        have hconst : ∫ t in Ioi (0 : ℝ), expChannelPdf 1 t * Real.log (f 0) = Real.log (f 0) := by
          rw [integral_mul_const, integral_expChannelPdf one_pos, one_mul]
        rw [← hconst]
        have hexp1_int : IntegrableOn (expChannelPdf 1) (Ioi (0 : ℝ)) := by
          unfold expChannelPdf; exact (integrable_exp_rate one_pos).const_mul _
        refine setIntegral_mono_on (integrable_expChannelPdf_mul_log_finiteOutputPdf μ one_pos)
          (hexp1_int.mul_const (Real.log (f 0)))
          measurableSet_Ioi fun t ht =>
            mul_le_mul_of_nonneg_left (Real.log_le_log (finiteOutputPdf_pos μ t) (hf_le0 t ht.le))
              (mul_nonneg one_pos.le (Real.exp_nonneg _))
      -- Expand hkkt_one: 0 = ∫ p_1 log(f/g) = ∫ p_1 log f - (log c - lam + γ)
      have hexp1 : ∫ t in Ioi (0 : ℝ), expChannelPdf 1 t * Real.log (f t / g t) =
          (∫ t in Ioi (0 : ℝ), expChannelPdf 1 t * Real.log (f t)) - Real.log c + lam - eulerLogConstant := by
        have hcongr : (fun t => expChannelPdf 1 t * Real.log (f t / g t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
            (fun t => (expChannelPdf 1 t * Real.log (f t) - Real.log c * expChannelPdf 1 t) +
              (lam * (expChannelPdf 1 t * t) + expChannelPdf 1 t * Real.log t)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht' : 0 < t := ht
          have hg' : 0 < g t := div_pos (mul_pos hc0 (Real.exp_pos _)) ht'
          rw [Real.log_div (finiteOutputPdf_pos μ t).ne' hg'.ne']
          unfold g kktRefDensity
          rw [Real.log_div (mul_pos hc0 (Real.exp_pos _)).ne' ht'.ne',
            Real.log_mul hc0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        have ha1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ one_pos
        have ha2 : IntegrableOn (fun t => Real.log c * expChannelPdf 1 t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log c * expChannelPdf 1 t) = fun t => Real.log c * Real.exp (-1 * t) := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate one_pos).const_mul _
        have ha3 : IntegrableOn (fun t => lam * (expChannelPdf 1 t * t)) (Ioi (0 : ℝ)) := by
          have : (fun t => lam * (expChannelPdf 1 t * t)) = fun t => lam * (Real.exp (-1 * t) * t) := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_time_exp_rate one_pos).const_mul _
        have ha4 : IntegrableOn (fun t => expChannelPdf 1 t * Real.log t) (Ioi (0 : ℝ)) := by
          have : (fun t => expChannelPdf 1 t * Real.log t) = fun t => Real.exp (-1 * t) * Real.log t := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact integrable_log_exp_rate one_pos
        have ha12 : IntegrableOn (fun t => expChannelPdf 1 t * Real.log (f t) - Real.log c * expChannelPdf 1 t) (Ioi (0 : ℝ)) :=
          ha1.sub ha2
        have ha34 : IntegrableOn (fun t => lam * (expChannelPdf 1 t * t) + expChannelPdf 1 t * Real.log t) (Ioi (0 : ℝ)) :=
          ha3.add ha4
        rw [integral_congr_ae hcongr, integral_add ha12 ha34, integral_sub ha1 ha2, integral_add ha3 ha4,
          integral_const_mul, integral_const_mul, integral_expChannelPdf one_pos,
          integral_t_mul_expChannelPdf one_pos, integral_log_expChannelPdf one_pos, Real.log_one]
        ring
      rw [hexp1] at hkkt_one
      linarith
    -- Now use f(t) ≥ f(0) e^{-t} in ∫ p_r log(f/g)
    have hcongr_r : (fun t => expChannelPdf r t * Real.log (f t / g t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => (expChannelPdf r t * Real.log (f t) - Real.log c * expChannelPdf r t) +
          (lam * (expChannelPdf r t * t) + expChannelPdf r t * Real.log t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hg' : 0 < g t := div_pos (mul_pos hc0 (Real.exp_pos _)) ht'
      rw [Real.log_div (finiteOutputPdf_pos μ t).ne' hg'.ne']
      unfold g kktRefDensity
      rw [Real.log_div (mul_pos hc0 (Real.exp_pos _)).ne' ht'.ne',
        Real.log_mul hc0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have ha1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ hr0
    have ha2 : IntegrableOn (fun t => Real.log c * expChannelPdf r t) (Ioi (0 : ℝ)) := by
      have : (fun t => Real.log c * expChannelPdf r t) = fun t => (Real.log c * r) * Real.exp (-r * t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_exp_rate hr0).const_mul _
    have ha3 : IntegrableOn (fun t => lam * (expChannelPdf r t * t)) (Ioi (0 : ℝ)) := by
      have : (fun t => lam * (expChannelPdf r t * t)) = fun t => (lam * r) * (Real.exp (-r * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_time_exp_rate hr0).const_mul _
    have ha4 : IntegrableOn (fun t => expChannelPdf r t * Real.log t) (Ioi (0 : ℝ)) := by
      have : (fun t => expChannelPdf r t * Real.log t) = fun t => r * (Real.exp (-r * t) * Real.log t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_log_exp_rate hr0).const_mul _
    have ha12 : IntegrableOn (fun t => expChannelPdf r t * Real.log (f t) - Real.log c * expChannelPdf r t) (Ioi (0 : ℝ)) :=
      ha1.sub ha2
    have ha34 : IntegrableOn (fun t => lam * (expChannelPdf r t * t) + expChannelPdf r t * Real.log t) (Ioi (0 : ℝ)) :=
      ha3.add ha4
    have hexp_r : ∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t) =
        (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t)) - Real.log c + lam / r -
          eulerLogConstant - Real.log r := by
      rw [integral_congr_ae hcongr_r, integral_add ha12 ha34, integral_sub ha1 ha2, integral_add ha3 ha4,
        integral_const_mul, integral_const_mul, integral_expChannelPdf hr0,
        integral_t_mul_expChannelPdf hr0, integral_log_expChannelPdf hr0, div_eq_mul_inv]
      ring
    have hlogf_lower : Real.log (f 0) - r⁻¹ ≤ ∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t) := by
      have hf0 : 0 < f 0 := finiteOutputPdf_pos μ 0
      have h1 : IntegrableOn (fun t => Real.log (f 0) * expChannelPdf r t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log (f 0) * expChannelPdf r t) = fun t => (Real.log (f 0) * r) * Real.exp (-r * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate hr0).const_mul _
      have h2 : IntegrableOn (fun t => expChannelPdf r t * t) (Ioi (0 : ℝ)) := by
        have : (fun t => expChannelPdf r t * t) = fun t => r * (Real.exp (-r * t) * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate hr0).const_mul _
      have heval : ∫ t in Ioi (0 : ℝ), (Real.log (f 0) * expChannelPdf r t - expChannelPdf r t * t) =
          Real.log (f 0) - r⁻¹ := by
        rw [integral_sub h1 h2, integral_const_mul, integral_expChannelPdf hr0, integral_t_mul_expChannelPdf hr0, mul_one]
      rw [← heval]
      refine setIntegral_mono_on (h1.sub h2) ha1 measurableSet_Ioi fun t ht => ?_
      have hge := Real.log_le_log (mul_pos hf0 (Real.exp_pos (-t))) (finiteOutputPdf_ge_zero_exp μ ht.le)
      rw [Real.log_mul hf0.ne' (Real.exp_pos (-t)).ne', Real.log_exp] at hge
      have hnn : 0 ≤ expChannelPdf r t := mul_nonneg hr0.le (Real.exp_nonneg _)
      nlinarith
    rw [hexp_r]
    have hrem : 0 ≤ (1 - lam) * (1 - r⁻¹) :=
      mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1.le))
    rw [div_eq_mul_inv]; linarith
  -- Step 5: Compute ∫₀^∞ H(t) log(f(t)/g(t)) dt ≤ 2 * c via Fubini and take limits ε ↓ 0, T → ∞!
  -- First, show H * log(f/g) is integrable on (0, ∞) and ∫₀^∞ H log(f/g) ≤ 2 * c.
  obtain ⟨C₃, hC₃, hlog_bd, hmaj_r⟩ := thm5_fubini_majorant μ hc0 hlam0
  -- Integrability of (r, t) ↦ (e^{-rt} / r) * log(f(t)/g(t)) on Ioi lam × Ioi 0 (via Tonelli/Fubini)
  have hprod_int : Integrable (fun p : ℝ × ℝ => (Real.exp (-p.1 * p.2) / p.1) * Real.log (f p.2 / g p.2))
      ((volume.restrict (Ioi lam)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff]
    · constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := lt_trans hlam0 hr
        have heq : (fun t => (Real.exp (-r * t) / r) * Real.log (f t / g t)) =
            fun t => (r ^ 2)⁻¹ * (expChannelPdf r t * Real.log (f t / g t)) := by
          ext t; unfold expChannelPdf; field_simp [hr0.ne']
        rw [heq]
        -- Integrability of p_r * log(f/g) from hmaj_r domination
        have hdom_t : IntegrableOn (fun t => C₃ * (expChannelPdf r t + expChannelPdf r t * t +
            expChannelPdf r t * |Real.log t|)) (Ioi (0 : ℝ)) := by
          have h1 : IntegrableOn (fun t => expChannelPdf r t) (Ioi (0 : ℝ)) := by
            unfold expChannelPdf; exact (integrable_exp_rate hr0).const_mul _
          have h2 : IntegrableOn (fun t => expChannelPdf r t * t) (Ioi (0 : ℝ)) := by
            have : (fun t => expChannelPdf r t * t) = fun t => r * (Real.exp (-r * t) * t) := by
              ext t; unfold expChannelPdf; ring
            rw [this]; exact (integrable_time_exp_rate hr0).const_mul _
          have h3 : IntegrableOn (fun t => expChannelPdf r t * |Real.log t|) (Ioi (0 : ℝ)) := by
            have : (fun t => expChannelPdf r t * |Real.log t|) = fun t => r * (Real.exp (-r * t) * |Real.log t|) := by
              ext t; unfold expChannelPdf; ring
            rw [this]; exact (integrable_abs_log_exp_rate hr0).const_mul _
          exact ((h1.add h2).add h3).const_mul C₃
        have hmeas_t : Measurable (fun t => expChannelPdf r t * Real.log (f t / g t)) := by
          unfold f g finiteOutputPdf expChannelPdf kktRefDensity; fun_prop
        have hint_t : IntegrableOn (fun t => expChannelPdf r t * Real.log (f t / g t)) (Ioi (0 : ℝ)) := by
          refine hdom_t.mono' hmeas_t.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ expChannelPdf r t from mul_nonneg hr0.le (Real.exp_nonneg _)), Real.norm_eq_abs]
          have := hlog_bd t ht
          calc expChannelPdf r t * |Real.log (f t / g t)|
              ≤ expChannelPdf r t * (C₃ * (1 + t + |Real.log t|)) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg hr0.le (Real.exp_nonneg _))
            _ = C₃ * (expChannelPdf r t + expChannelPdf r t * t + expChannelPdf r t * |Real.log t|) := by ring
        exact hint_t.const_mul _
      · -- Outer integral ∫_{lam}^∞ r^{-2} * (C₃ * (1 + r⁻¹ + absLogExpMoment + |log r|)) dr < ∞
        have hpow2 : IntegrableOn (fun r : ℝ => r ^ (-(2 : ℝ))) (Ioi lam) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hlam0
        have hpow3 : IntegrableOn (fun r : ℝ => r ^ (-(3 : ℝ))) (Ioi lam) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hlam0
        have hpow32 : IntegrableOn (fun r : ℝ => r ^ (-(3 : ℝ) / 2)) (Ioi lam) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) hlam0
        have hK_log : ∀ r > lam, |Real.log r| ≤ |Real.log lam| + 2 * r ^ ((1 : ℝ) / 2) := by
          intro r hr
          have hr0 : 0 < r := lt_trans hlam0 hr
          by_cases hr1 : 1 ≤ r
          · rw [abs_of_nonneg (Real.log_nonneg hr1)]
            have := Real.log_le_rpow_div hr0.le (by norm_num : (0 : ℝ) < 1 / 2)
            linarith [abs_nonneg (Real.log lam)]
          · push Not at hr1
            rw [abs_of_neg (Real.log_neg hr0 hr1)]
            have hle : Real.log lam ≤ Real.log r := Real.log_le_log hlam0 hr.le
            have : -Real.log r ≤ -Real.log lam := by linarith
            have : -Real.log lam ≤ |Real.log lam| := neg_le_abs _
            linarith [Real.rpow_nonneg hr0.le ((1 : ℝ) / 2)]
        let A₁ := C₃ * (1 + absLogExpMoment + |Real.log lam|)
        have hdom_r : IntegrableOn (fun r : ℝ => A₁ * r ^ (-(2 : ℝ)) + C₃ * r ^ (-(3 : ℝ)) +
            (2 * C₃) * r ^ (-(3 : ℝ) / 2)) (Ioi lam) :=
          ((hpow2.const_mul A₁).add (hpow3.const_mul C₃)).add (hpow32.const_mul (2 * C₃))
        refine hdom_r.mono' ?_ ?_
        · exact (StronglyMeasurable.integral_prod_right
            (by unfold f g finiteOutputPdf expChannelPdf kktRefDensity; fun_prop :
              Measurable (fun p : ℝ × ℝ => ‖(Real.exp (-p.1 * p.2) / p.1) * Real.log (f p.2 / g p.2)‖)).stronglyMeasurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hr0 : 0 < r := lt_trans hlam0 hr
          have hnorm_eq : ∫ t in Ioi (0 : ℝ), ‖(Real.exp (-r * t) / r) * Real.log (f t / g t)‖ =
              (r ^ 2)⁻¹ * ∫ t in Ioi (0 : ℝ), expChannelPdf r t * |Real.log (f t / g t)| := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hr0.le), Real.norm_eq_abs]
            unfold expChannelPdf; field_simp [hr0.ne']
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq]
          have hm := hmaj_r r hr0
          have hl := hK_log r hr
          have hr2 : (r ^ 2)⁻¹ = r ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hr0.le, Real.rpow_two]
          have hr3 : (r ^ 2)⁻¹ * r⁻¹ = r ^ (-(3 : ℝ)) := by
            rw [Real.rpow_neg hr0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hr0.ne']
          have hr32 : (r ^ 2)⁻¹ * r ^ ((1 : ℝ) / 2) = r ^ (-(3 : ℝ) / 2) := by
            rw [hr2, ← Real.rpow_add hr0]; norm_num
          calc (r ^ 2)⁻¹ * ∫ t in Ioi (0 : ℝ), expChannelPdf r t * |Real.log (f t / g t)|
              ≤ (r ^ 2)⁻¹ * (C₃ * (1 + r⁻¹ + absLogExpMoment + |Real.log r|)) :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ ≤ (r ^ 2)⁻¹ * (C₃ * (1 + r⁻¹ + absLogExpMoment + (|Real.log lam| + 2 * r ^ ((1 : ℝ) / 2)))) := by
                gcongr
            _ = A₁ * (r ^ 2)⁻¹ + C₃ * ((r ^ 2)⁻¹ * r⁻¹) + (2 * C₃) * ((r ^ 2)⁻¹ * r ^ ((1 : ℝ) / 2)) := by
                dsimp [A₁]; ring
            _ = A₁ * r ^ (-(2 : ℝ)) + C₃ * r ^ (-(3 : ℝ)) + (2 * C₃) * r ^ (-(3 : ℝ) / 2) := by
                rw [hr3, hr32, hr2]
    · exact (by unfold f g finiteOutputPdf expChannelPdf kktRefDensity; fun_prop :
        Measurable (fun p : ℝ × ℝ => (Real.exp (-p.1 * p.2) / p.1) * Real.log (f p.2 / g p.2))).aestronglyMeasurable
  -- Fubini on the E₁ term: ∫₀^∞ c E₁(λ t) log(f/g) dt = c ∫_{λ}^∞ (∫₀^∞ p_r log(f/g) dt) / r² dr
  have hfubini_E1 : IntegrableOn (fun t => c * expIntE1 (lam * t) * Real.log (f t / g t)) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), c * expIntE1 (lam * t) * Real.log (f t / g t) =
        c * ∫ r in Ioi lam, (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2 := by
    have hint_t : IntegrableOn (fun t => ∫ r in Ioi lam, (Real.exp (-r * t) / r) * Real.log (f t / g t)) (Ioi (0 : ℝ)) :=
      hprod_int.integral_prod_right
    have heq_t : (fun t => c * expIntE1 (lam * t) * Real.log (f t / g t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => c * ∫ r in Ioi lam, (Real.exp (-r * t) / r) * Real.log (f t / g t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [integral_mul_const, ← expIntE1_mul_eq_rate_integral hlam0 ht]; ring
    refine ⟨(hint_t.const_mul c).congr (EventuallyEq.symm heq_t), ?_⟩
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun r t => (Real.exp (-r * t) / r) * Real.log (f t / g t)) hprod_int
    rw [integral_congr_ae heq_t, integral_const_mul, ← hswap]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := lt_trans hlam0 hr
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    unfold expChannelPdf; field_simp [hr0.ne']
  -- S term: ∫₀^∞ S(t) log(f/g) dt = ∑ (p_i / r_i) ∫₀^∞ p_{r_i} log(f/g) = 0
  have hS_int_zero : IntegrableOn (fun t => finiteSurvival μ t * Real.log (f t / g t)) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), finiteSurvival μ t * Real.log (f t / g t) = 0 := by
    have hterm : ∀ i : Fin m, IntegrableOn (fun t => (μ.p i / μ.r i) *
        (expChannelPdf (μ.r i) t * Real.log (f t / g t))) (Ioi (0 : ℝ)) := by
      intro i
      have hr0 := μ.hr_pos i
      have hdom_t : IntegrableOn (fun t => C₃ * (expChannelPdf (μ.r i) t + expChannelPdf (μ.r i) t * t +
          expChannelPdf (μ.r i) t * |Real.log t|)) (Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun t => expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
          unfold expChannelPdf; exact (integrable_exp_rate hr0).const_mul _
        have h2 : IntegrableOn (fun t => expChannelPdf (μ.r i) t * t) (Ioi (0 : ℝ)) := by
          have : (fun t => expChannelPdf (μ.r i) t * t) = fun t => μ.r i * (Real.exp (-μ.r i * t) * t) := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_time_exp_rate hr0).const_mul _
        have h3 : IntegrableOn (fun t => expChannelPdf (μ.r i) t * |Real.log t|) (Ioi (0 : ℝ)) := by
          have : (fun t => expChannelPdf (μ.r i) t * |Real.log t|) = fun t => μ.r i * (Real.exp (-μ.r i * t) * |Real.log t|) := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_abs_log_exp_rate hr0).const_mul _
        exact ((h1.add h2).add h3).const_mul C₃
      have hmeas_t : Measurable (fun t => expChannelPdf (μ.r i) t * Real.log (f t / g t)) := by
        unfold f g finiteOutputPdf expChannelPdf kktRefDensity; fun_prop
      have hint_t : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log (f t / g t)) (Ioi (0 : ℝ)) := by
        refine hdom_t.mono' hmeas_t.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ expChannelPdf (μ.r i) t from mul_nonneg hr0.le (Real.exp_nonneg _)), Real.norm_eq_abs]
        have := hlog_bd t ht
        calc expChannelPdf (μ.r i) t * |Real.log (f t / g t)|
            ≤ expChannelPdf (μ.r i) t * (C₃ * (1 + t + |Real.log t|)) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg hr0.le (Real.exp_nonneg _))
          _ = C₃ * (expChannelPdf (μ.r i) t + expChannelPdf (μ.r i) t * t + expChannelPdf (μ.r i) t * |Real.log t|) := by ring
      exact hint_t.const_mul _
    have heq : (fun t => finiteSurvival μ t * Real.log (f t / g t)) =
        fun t => ∑ i, (μ.p i / μ.r i) * (expChannelPdf (μ.r i) t * Real.log (f t / g t)) := by
      ext t; unfold finiteSurvival expChannelPdf; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by field_simp [(μ.hr_pos i).ne']
    rw [heq]
    refine ⟨integrable_finsetSum _ (fun i _ => hterm i), ?_⟩
    rw [integral_finsetSum _ (fun i _ => hterm i)]
    refine Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hkkt_supp i, mul_zero]
  -- Combine: ∫₀^∞ H log(f/g) ≤ 2 * c
  have hHlog_int : IntegrableOn (fun t => H t * Real.log (f t / g t)) (Ioi (0 : ℝ)) := by
    have heq : (fun t => H t * Real.log (f t / g t)) =
        fun t => finiteSurvival μ t * Real.log (f t / g t) -
          c * expIntE1 (lam * t) * Real.log (f t / g t) := by ext t; dsimp [H]; ring
    rw [heq]; exact hS_int_zero.1.sub hfubini_E1.1
  have hHlog_le : ∫ t in Ioi (0 : ℝ), H t * Real.log (f t / g t) ≤ 2 * c := by
    have heq : (fun t => H t * Real.log (f t / g t)) =
        fun t => finiteSurvival μ t * Real.log (f t / g t) -
          c * expIntE1 (lam * t) * Real.log (f t / g t) := by ext t; dsimp [H]; ring
    rw [heq, integral_sub hS_int_zero.1 hfubini_E1.1, hS_int_zero.2, hfubini_E1.2, zero_sub]
    -- Split ∫_{lam}^∞ = ∫_{lam}^1 + ∫_1^∞; the first is ≥ 0 by hkkt_dom, the second ≥ -2 by hforb_lower!
    have houter_int : IntegrableOn (fun r => (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2)
        (Ioi lam) := by
      have h1 := hprod_int.integral_prod_left
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := lt_trans hlam0 hr
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold expChannelPdf; field_simp [hr0.ne']
    have hsplit_r : ∫ r in Ioi lam, (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2 =
        (∫ r in Ioc lam 1, (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2) +
        (∫ r in Ioi (1 : ℝ), (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2) := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (houter_int.mono_set Ioc_subset_Ioi_self) (houter_int.mono_set (Ioi_subset_Ioi hlam1)),
        Ioc_union_Ioi_eq_Ioi hlam1]
    have hpart1 : 0 ≤ ∫ r in Ioc lam 1, (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun r hr =>
        div_nonneg (hkkt_dom r ⟨hr.1.le, hr.2⟩) (sq_nonneg _)
    have hpart2 : -2 ≤ ∫ r in Ioi (1 : ℝ), (∫ t in Ioi (0 : ℝ), expChannelPdf r t * Real.log (f t / g t)) / r ^ 2 := by
      have hneg_eq : ∫ r in Ioi (1 : ℝ), (-((1 + Real.log r) / r ^ 2)) = -2 := by
        rw [integral_neg, integral_one_add_log_div_sq]
      rw [← hneg_eq]
      have hint_l : IntegrableOn (fun r => -((1 + Real.log r) / r ^ 2)) (Ioi (1 : ℝ)) := by
        -- reuse from integral_one_add_log_div_sq? Just use integrability of (1 + log r) / r²
        have hpow : IntegrableOn (fun r : ℝ => r ^ (-(3 : ℝ) / 2)) (Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) one_pos
        refine ((hpow.const_mul 3).mono' (by fun_prop : Measurable (fun r : ℝ => (1 + Real.log r) / r ^ 2)).aestronglyMeasurable ?_).neg
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr1 : 1 < r := hr
        have hr0 : 0 < r := lt_trans one_pos hr1
        have hlog : Real.log r ≤ 2 * r ^ ((1 : ℝ) / 2) := by
          linarith [Real.log_le_rpow_div hr0.le (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1_le : 1 ≤ r ^ ((1 : ℝ) / 2) := Real.one_le_rpow hr1.le (by norm_num)
        rw [Real.norm_of_nonneg (div_nonneg (by linarith [Real.log_nonneg hr1.le]) (sq_nonneg _))]
        calc (1 + Real.log r) / r ^ 2
            ≤ (3 * r ^ ((1 : ℝ) / 2)) / r ^ 2 := by gcongr; linarith
          _ = 3 * r ^ (-(3 : ℝ) / 2) := by
              rw [mul_div_assoc, ← Real.rpow_two r, ← Real.rpow_sub hr0]; norm_num
      refine setIntegral_mono_on hint_l (houter_int.mono_set (Ioi_subset_Ioi hlam1)) measurableSet_Ioi fun r hr => ?_
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [hforb_lower r hr]) (sq_nonneg _)
    rw [hsplit_r]; nlinarith
  -- Step 6: Pass to the limit ε ↓ 0 and T → ∞ in hibp_bound to get ∫₀^∞ H(t)² dt ≤ 4 * c!
  -- First, for any fixed 0 < ε < T, taking T → ∞ and then ε ↓ 0 shows ∫_ε^T H² ≤ 4 c for all 0 < ε < T,
  -- which by monotone convergence gives both IntegrableOn (H^2) (Ioi 0) and ∫₀^∞ H² ≤ 4 c!
  have hbox_le : ∀ ε T, 0 < ε → ε < T → ∫ t in ε..T, H t ^ 2 ≤ 4 * c := by
    intro ε T hε hεT
    -- Fix ε₀ = ε; for all S > T, ∫_ε^T H² ≤ ∫_ε^S H² ≤ 2 ∫_ε^S H log(f/g) + ℓ(S) H(S)² - ℓ(ε) H(ε)²
    -- Actually, for any 0 < δ < ε < T < S:
    -- 1/2 ∫_ε^T H² ≤ 1/2 ∫_δ^S H² ≤ ∫_δ^S H log(f/g) + 1/2 ℓ(S) H(S)² - 1/2 ℓ(δ) H(δ)².
    -- Letting S → ∞ gives 1/2 ∫_ε^T H² ≤ ∫_{Ioi δ} H log(f/g) - 1/2 ℓ(δ) H(δ)².
    -- Letting δ ↓ 0 gives 1/2 ∫_ε^T H² ≤ ∫_{Ioi 0} H log(f/g) ≤ 2 * c!
    have hstep_δ : ∀ δ, 0 < δ → δ < ε →
        (1 / 2 : ℝ) * ∫ t in ε..T, H t ^ 2 ≤
          (∫ t in Ioi δ, H t * Real.log (f t / g t)) - (1 / 2 : ℝ) * (ℓ δ * H δ ^ 2) := by
      intro δ hδ hδε
      have hlim_S : Tendsto (fun S => (∫ t in δ..S, H t * Real.log (f t / g t)) +
          (1 / 2 : ℝ) * (ℓ S * H S ^ 2 - ℓ δ * H δ ^ 2)) atTop
          (𝓝 ((∫ t in Ioi δ, H t * Real.log (f t / g t)) - (1 / 2 : ℝ) * (ℓ δ * H δ ^ 2))) := by
        have h1 := intervalIntegral_tendsto_integral_Ioi δ
          (hHlog_int.mono_set (Ioi_subset_Ioi hδ.le)) tendsto_id
        have h2 := ((thm5_boundary_tendsto_zero_top μ hc0 hlam0).sub
          (tendsto_const_nhds (x := ℓ δ * H δ ^ 2))).const_mul (1 / 2 : ℝ)
        have hlim_eq : (∫ t in Ioi δ, H t * Real.log (f t / g t)) +
            (1 / 2 : ℝ) * (0 - ℓ δ * H δ ^ 2) =
            (∫ t in Ioi δ, H t * Real.log (f t / g t)) - (1 / 2 : ℝ) * (ℓ δ * H δ ^ 2) := by ring
        rw [← hlim_eq]
        exact h1.add h2
      refine ge_of_tendsto hlim_S ?_
      filter_upwards [eventually_gt_atTop T] with S hTS
      have hmono : ∫ t in ε..T, H t ^ 2 ≤ ∫ t in δ..S, H t ^ 2 := by
        have hH_c : ContinuousOn H (Icc δ S) :=
          fun t ht => (hH_deriv t (lt_of_lt_of_le hδ ht.1)).continuousAt.continuousWithinAt
        have hH_cont : ContinuousOn (fun t => H t ^ 2) (Icc δ S) := hH_c.pow 2
        have hi1 : IntervalIntegrable (fun t => H t ^ 2) volume δ ε :=
          (hH_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hδε.le
        have hi2 : IntervalIntegrable (fun t => H t ^ 2) volume ε T :=
          (hH_cont.mono (Icc_subset_Icc hδε.le hTS.le)).intervalIntegrable_of_Icc hεT.le
        have hi3 : IntervalIntegrable (fun t => H t ^ 2) volume T S :=
          (hH_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hTS.le
        have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
        have hn1 : 0 ≤ ∫ t in δ..ε, H t ^ 2 := intervalIntegral.integral_nonneg hδε.le fun _ _ => sq_nonneg _
        have hn3 : 0 ≤ ∫ t in T..S, H t ^ 2 := intervalIntegral.integral_nonneg hTS.le fun _ _ => sq_nonneg _
        linarith
      have hib := hibp_bound δ S hδ (by linarith)
      linarith
    -- Now let δ ↓ 0 in hstep_δ
    have hlim_δ : Tendsto (fun δ => (∫ t in Ioi δ, H t * Real.log (f t / g t)) -
        (1 / 2 : ℝ) * (ℓ δ * H δ ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ t in Ioi (0 : ℝ), H t * Real.log (f t / g t))) := by
      have h1 : Tendsto (fun δ => ∫ t in Ioi δ, H t * Real.log (f t / g t)) (𝓝[>] 0)
          (𝓝 (∫ t in Ioi (0 : ℝ), H t * Real.log (f t / g t))) := by
        -- Indicator convergence by dominated convergence
        have hdom : IntegrableOn (fun t => ‖H t * Real.log (f t / g t)‖) (Ioi (0 : ℝ)) := hHlog_int.norm
        have htend := tendsto_integral_filter_of_dominated_convergence
          (F := fun δ t => (Ioi δ).indicator (fun t => H t * Real.log (f t / g t)) t)
          (f := fun t => H t * Real.log (f t / g t))
          (bound := fun t => ‖H t * Real.log (f t / g t)‖)
          (μ := volume.restrict (Ioi (0 : ℝ))) (l := 𝓝[>] 0)
          (Eventually.of_forall fun δ => hHlog_int.aestronglyMeasurable.indicator measurableSet_Ioi)
          (Eventually.of_forall fun δ => Eventually.of_forall fun t => norm_indicator_le_norm_self _ _)
          hdom
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht' : 0 < t := ht
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [(tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ht')] with δ hδt
            exact (Set.indicator_of_mem (show t ∈ Ioi δ from hδt) (fun t => H t * Real.log (f t / g t))).symm)
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt hδ))]
      have h2 := (thm5_boundary_tendsto_zero_zero μ hc0 hlam0).const_mul (1 / 2 : ℝ)
      simpa [mul_zero, sub_zero] using h1.sub h2
    have hle_half : (1 / 2 : ℝ) * ∫ t in ε..T, H t ^ 2 ≤ ∫ t in Ioi (0 : ℝ), H t * Real.log (f t / g t) := by
      refine ge_of_tendsto hlim_δ ?_
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)] with δ hδ hδε
      exact hstep_δ δ hδ hδε
    linarith
  -- Finally, by monotone convergence on Ioc (1/(n+2)) (n+2) ↑ Ioi 0, ∫_{Ioi 0} H² ≤ 4 * c!
  have hH_c_Ioi : ContinuousOn H (Ioi (0 : ℝ)) :=
    fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt
  have hH2_cont : ContinuousOn (fun t => H t ^ 2) (Ioi (0 : ℝ)) := hH_c_Ioi.pow 2
  have hH2_aesm : AEStronglyMeasurable (fun t => H t ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    hH2_cont.aestronglyMeasurable measurableSet_Ioi
  -- Use lintegral_iSup on the monotone sequence of indicator functions of Ioc (1/(n+2)) (n+2)
  let A : ℕ → Set ℝ := fun n => Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)
  have hA_mono : Monotone A := by
    intro m n hmn x hx
    refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2.trans ?_⟩
    · apply one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    · exact_mod_cast Nat.add_le_add_right hmn 2
  have hA_union : (⋃ n : ℕ, A n) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioi, A, mem_Ioc]
    constructor
    · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
    · intro hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt x⁻¹
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt x
      let N := max n₁ n₂
      refine ⟨N, ?_, ?_⟩
      · have h1 : x⁻¹ < (N : ℝ) + 2 := by
          have : (n₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n₁ n₂
          linarith
        rw [one_div, inv_lt_comm₀ (by positivity) hx]
        exact h1
      · have : (n₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right n₁ n₂
        linarith
  have hlint_le : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (H t ^ 2) ≤ ENNReal.ofReal (4 * c) := by
    have hsup : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (H t ^ 2) = ⨆ n : ℕ, (A n).indicator (fun s => ENNReal.ofReal (H s ^ 2)) t := by
      intro t ht
      rw [← hA_union] at ht
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp ht
      apply le_antisymm
      · exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
      · refine iSup_le fun n => ?_
        by_cases hmem : t ∈ A n
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
    have hmono_ind : Monotone (fun n : ℕ => (A n).indicator (fun s => ENNReal.ofReal (H s ^ 2))) := by
      intro m n hmn s
      dsimp only
      by_cases hm : s ∈ A m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hA_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact zero_le
    have hmeas_ind : ∀ n : ℕ, AEMeasurable ((A n).indicator (fun s => ENNReal.ofReal (H s ^ 2)))
        (volume.restrict (Ioi (0 : ℝ))) := fun n =>
      (hH2_aesm.aemeasurable.ennreal_ofReal).indicator measurableSet_Ioc
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (H t ^ 2)
        = ∫⁻ t in Ioi (0 : ℝ), ⨆ n : ℕ, (A n).indicator (fun s => ENNReal.ofReal (H s ^ 2)) t :=
          setLIntegral_congr_fun measurableSet_Ioi hsup
      _ = ⨆ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), (A n).indicator (fun s => ENNReal.ofReal (H s ^ 2)) t :=
          lintegral_iSup' hmeas_ind (Eventually.of_forall fun _ => fun _ _ hmn => hmono_ind hmn _)
      _ ≤ ENNReal.ofReal (4 * c) := by
          refine iSup_le fun n => ?_
          have hsub : A n ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans (by positivity) hx.1
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hsub]
          have hlo : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hlt : 1 / ((n : ℝ) + 2) < (n : ℝ) + 2 := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          have hbox := hbox_le (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) hlo hlt
          have hcont_n : ContinuousOn (fun t => H t ^ 2) (Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) :=
            hH2_cont.mono fun x hx => lt_of_lt_of_le hlo hx.1
          have hint_n : IntegrableOn (fun t => H t ^ 2) (A n) :=
            hcont_n.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ => sq_nonneg _),
            ← intervalIntegral.integral_of_le hlt.le]
          exact ENNReal.ofReal_le_ofReal hbox
  have hH2_int : IntegrableOn (fun t => H t ^ 2) (Ioi (0 : ℝ)) := by
    refine ⟨hH2_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * c),
    ofReal_integral_eq_lintegral_ofReal hH2_int (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hlint_le

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
