import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Structure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 3: Curvature-Controlled Dual Box Bound and Concave-Chord Lower Bound (`prop:dual-box`)

Formalizes all three parts of Proposition 3 in `main.tex`:
1. `concave_chord_lower_bound`: For any finite discrete law `Q`, `γ ↦ I(√γ X; √γ X + Z)` is
   concave on `(0, ∞)`, yielding the chord lower bound `L(A) ≥ L_lo + κ (A^2 - A_lo^2)` on
   `[A_lo, A_hi]`.
2. `weighted_dual_box_bound`: For any symmetric finite discrete law `Q`, `f_q = i_Q` is even and
   satisfies `f_q''(x) ≤ 1`, yielding the quadratic Taylor upper bound and the affine-in-`α`
   dual box bound `I(P) - L(A) ≤ max_{α ∈ {α_L, α_U}} sup_{δ ∈ [-W, W]} Q_α(δ)`.
3. `dual_box_endpoint_reduction`: If `1 - α ≥ 2κ`, `Q_α` is convex on `[-W, W]` so its maximum
   is attained at `δ ∈ {-W, W}`; for arbitrary `α ∈ [0, 1]`, replacing `L_chord` by its tangent
   at `A_lo` yields a convex upper bound on `Q_α` whose maximum on `[-W, W]` is attained at
   `δ ∈ {-W, W}`.
-/

open scoped BigOperators Real
open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-! ### Part 1: I--MMSE identity, Gaussian-degradation MMSE monotonicity, and concave-chord bound -/

/-- Scaled mutual information `L_Q(A) = I(A X; A X + Z)` for `X ~ Q`. -/
noncomputable def scaledMI (Q : DiscreteLaw) (A : ℝ) : ℝ :=
  (Q.scaleLaw A).mutualInfo

/-- Posterior mean estimator for `X ~ Q` given `Y = s X + Z` (`s > 0`): `E[X | s X + Z = y]`. -/
noncomputable def scaledPostMean (Q : DiscreteLaw) (s y : ℝ) : ℝ :=
  (Q.scaleLaw s).postMean y / s

/-- Minimum mean-square error `mmse(X | s X + Z)` for `X ~ Q` and `s > 0`. -/
noncomputable def scaledMMSE (Q : DiscreteLaw) (s : ℝ) : ℝ :=
  ∑ i, Q.w i * ∫ z : ℝ, stdGauss z * (Q.x i - scaledPostMean Q s (s * Q.x i + z)) ^ 2

lemma scaledLaw_MFun (Q : DiscreteLaw) (s y : ℝ) :
    (Q.scaleLaw s).MFun y = ∑ i, Q.w i * Real.exp (s * Q.x i * y - (s * Q.x i) ^ 2 / 2) := rfl

/-- Pointwise Bayes-optimality identity: for any estimator `g(y)`,
`∑ w_i φ(y - s x_i) (x_i - g(y))^2 = ∑ w_i φ(y - s x_i) (x_i - m(y))^2 + p(y) (m(y) - g(y))^2`. -/
lemma pointwise_mmse_pythagoras (Q : DiscreteLaw) {s : ℝ} (hs : 0 < s) (y g : ℝ) :
    ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - g) ^ 2 =
      ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - scaledPostMean Q s y) ^ 2 +
        (Q.scaleLaw s).outPdf y * (scaledPostMean Q s y - g) ^ 2 := by
  let m := scaledPostMean Q s y
  have hmean : ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - m) = 0 := by
    have h1 : ∀ i, Q.w i * stdGauss (y - s * Q.x i) =
        stdGauss y * (Q.w i * Real.exp (s * Q.x i * y - (s * Q.x i) ^ 2 / 2)) := fun i => by
      unfold stdGauss
      have he : Real.exp (-(y - s * Q.x i) ^ 2 / 2) =
          Real.exp (-(y ^ 2) / 2) * Real.exp (s * Q.x i * y - (s * Q.x i) ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]; ring
    have hsum1 : ∑ i, Q.w i * stdGauss (y - s * Q.x i) * Q.x i =
        stdGauss y * ((Q.scaleLaw s).MFunDeriv y / s) := by
      unfold DiscreteLaw.MFunDeriv DiscreteLaw.scaleLaw
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1 i]; field_simp [hs.ne']
    have hout : ∑ i, Q.w i * stdGauss (y - s * Q.x i) = (Q.scaleLaw s).outPdf y :=
      (DiscreteLaw.outPdf_eq_sum (Q.scaleLaw s) y).symm
    have hsum2 : ∑ i, Q.w i * stdGauss (y - s * Q.x i) * m =
        stdGauss y * ((Q.scaleLaw s).MFun y * m) := by
      rw [← Finset.sum_mul, hout]
      unfold DiscreteLaw.outPdf; ring
    have hsplit : ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - m) =
        (∑ i, Q.w i * stdGauss (y - s * Q.x i) * Q.x i) -
        (∑ i, Q.w i * stdGauss (y - s * Q.x i) * m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hsum1, hsum2]
    dsimp only [m, scaledPostMean, DiscreteLaw.postMean]
    have hMne : (Q.scaleLaw s).MFun y ≠ 0 := ((Q.scaleLaw s).MFun_pos y).ne'
    field_simp [hs.ne', hMne]; ring
  have hexp : ∀ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - g) ^ 2 =
      Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - m) ^ 2 +
      2 * (m - g) * (Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - m)) +
      (m - g) ^ 2 * (Q.w i * stdGauss (y - s * Q.x i)) := fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, add_zero]
  have hout : ∑ i, Q.w i * stdGauss (y - s * Q.x i) = (Q.scaleLaw s).outPdf y :=
    (DiscreteLaw.outPdf_eq_sum (Q.scaleLaw s) y).symm
  rw [hout]; ring

/-- Gaussian integration by parts for `stdGauss z * postMean (a + z)`:
`∫ z φ(z) m_P(a + z) dz = ∫ φ(z) v_P(a + z) dz`. -/
lemma gaussian_ibp_postMean (P : DiscreteLaw) (a : ℝ) :
    ∫ z : ℝ, z * stdGauss z * P.postMean (a + z) =
      ∫ z : ℝ, stdGauss z * P.postVar (a + z) := by
  have h_deriv : ∀ z : ℝ, HasDerivAt (fun u => stdGauss u * P.postMean (a + u))
      (stdGauss z * P.postVar (a + z) - z * stdGauss z * P.postMean (a + z)) z := fun z => by
    have h1 : HasDerivAt stdGauss (-z * stdGauss z) z := by
      unfold stdGauss
      have hd : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-z) z := by
        convert ((hasDerivAt_pow 2 z).neg).div_const 2 using 1; ring
      convert hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring
    have h2 : HasDerivAt (fun u => P.postMean (a + u)) (P.postVar (a + z)) z := by
      simpa [Function.comp_def] using (P.hasDerivAt_postMean (a + z)).comp z ((hasDerivAt_id' z).const_add a)
    convert h1.mul h2 using 1; ring
  have hint_pm : Integrable (fun z : ℝ => z * stdGauss z * P.postMean (a + z)) volume := by
    refine ((integrable_abs_pow_mul_stdGauss 1).const_mul P.maxAbs).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hpm_c : Continuous P.postMean :=
        continuous_iff_continuousAt.mpr fun y => (P.hasDerivAt_postMean y).continuousAt
      exact ((continuous_id.mul continuous_stdGauss).mul (hpm_c.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
      have h1 := P.abs_postMean_le (a + z)
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))
      linarith
  have hint_diff : Integrable (fun z : ℝ => stdGauss z * P.postVar (a + z) - z * stdGauss z * P.postMean (a + z)) volume :=
    (P.integrable_stdGauss_mul_postVar a).sub hint_pm
  have hstd_top : Tendsto stdGauss atTop (𝓝 0) := by
    unfold stdGauss
    have h1 : Tendsto (fun z : ℝ => -(z ^ 2) / 2) atTop atBot := by
      have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa [Function.comp_def, neg_div] using
        tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hstd_bot : Tendsto stdGauss atBot (𝓝 0) := by
    have hrew : stdGauss = fun z => stdGauss (-z) := funext fun z => (stdGauss_even z).symm
    rw [hrew]; exact hstd_top.comp tendsto_neg_atBot_atTop
  have hlim_top : Tendsto (fun z : ℝ => stdGauss z * P.postMean (a + z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun z => ?_) (by simpa using hstd_top.const_mul P.maxAbs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z)]
    have := mul_le_mul_of_nonneg_left (P.abs_postMean_le (a + z)) (stdGauss_nonneg z)
    linarith
  have hlim_bot : Tendsto (fun z : ℝ => stdGauss z * P.postMean (a + z)) atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun z => ?_) (by simpa using hstd_bot.const_mul P.maxAbs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z)]
    have := mul_le_mul_of_nonneg_left (P.abs_postMean_le (a + z)) (stdGauss_nonneg z)
    linarith
  have hzero := integral_of_hasDerivAt_of_tendsto h_deriv hint_diff hlim_bot hlim_top
  rw [sub_self, integral_sub (P.integrable_stdGauss_mul_postVar a) hint_pm] at hzero
  linarith

set_option maxHeartbeats 400000 in
/-- I--MMSE derivative for any finite discrete law `Q`: `d/ds I(s X; s X + Z) = s * mmse(X | s X + Z)` for `s > 0`. -/
theorem hasDerivAt_scaledMI (Q : DiscreteLaw) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (scaledMI Q) (s * scaledMMSE Q s) s := by
  -- Use Topsøe identity on `s'` vs `s`: wait — `s` scales the atoms!
  -- Direct differentiation of `I(Q_s) = ∑ w_i (s^2 x_i^2 / 2 - ∫ φ(z) log M_{Q_s}(s x_i + z) dz)`!
  -- First compute `d/ds [∫ φ(z) log M_{Q_s}(s x_i + z) dz]` for each `i`.
  have hterm : ∀ i : Fin Q.n,
      HasDerivAt (fun u : ℝ => (Q.scaleLaw u).infoDensity (u * Q.x i))
        (s * Q.x i ^ 2 -
          (Q.x i * ∫ z : ℝ, stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) -
          (∫ z : ℝ, stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z))) s := by
    intro i
    unfold DiscreteLaw.infoDensity
    have hsq : HasDerivAt (fun u : ℝ => (u * Q.x i) ^ 2 / 2) (s * Q.x i ^ 2) s := by
      have h1 : HasDerivAt (fun u : ℝ => u * Q.x i) (Q.x i) s := by simpa using (hasDerivAt_id' s).mul_const (Q.x i)
      convert (h1.pow 2).div_const 2 using 1; ring
    -- Differentiate `F(u, z) = stdGauss z * log M_{Q_u}(u x_i + z)` w.r.t. `u` on `(s/2, 3s/2)`
    let R := (3 * s / 2 + 1) * Q.maxAbs
    let F : ℝ → ℝ → ℝ := fun u z => stdGauss z * Real.log ((Q.scaleLaw u).MFun (u * Q.x i + z))
    let F' : ℝ → ℝ → ℝ := fun u z => stdGauss z *
      ((∑ j, Q.w j * Real.exp (u * Q.x j * (u * Q.x i + z) - (u * Q.x j) ^ 2 / 2) *
          (Q.x j * (u * Q.x i + z) - u * Q.x j ^ 2 + u * Q.x j * Q.x i)) /
        (Q.scaleLaw u).MFun (u * Q.x i + z))
    have hF'_bound : ∀ u ∈ Set.Ioo (s / 2) (3 * s / 2), ∀ z : ℝ,
        ‖F' u z‖ ≤ (5 * s * Q.maxAbs ^ 2) * stdGauss z + Q.maxAbs * (|z| ^ 1 * stdGauss z) := by
      intro u hu z
      have hu0 : 0 < u := by linarith [hu.1]
      have hu_ub : u ≤ 3 * s / 2 := hu.2.le
      rw [Real.norm_eq_abs]
      dsimp only [F']
      rw [abs_mul, abs_of_pos (stdGauss_pos z), abs_div, abs_of_pos ((Q.scaleLaw u).MFun_pos _)]
      have hnum : |∑ j, Q.w j * Real.exp (u * Q.x j * (u * Q.x i + z) - (u * Q.x j) ^ 2 / 2) *
            (Q.x j * (u * Q.x i + z) - u * Q.x j ^ 2 + u * Q.x j * Q.x i)| ≤
          (5 * s * Q.maxAbs ^ 2 + Q.maxAbs * |z|) *
            (Q.scaleLaw u).MFun (u * Q.x i + z) := by
        unfold DiscreteLaw.MFun DiscreteLaw.scaleLaw
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Q.w_nonneg j) (Real.exp_pos _).le)]
        have hxj : |Q.x j| ≤ Q.maxAbs := Q.abs_x_le_maxAbs j
        have hxi : |Q.x i| ≤ Q.maxAbs := Q.abs_x_le_maxAbs i
        have hM_nn : 0 ≤ Q.maxAbs := le_trans (abs_nonneg _) hxj
        have hlin : |Q.x j * (u * Q.x i + z) - u * Q.x j ^ 2 + u * Q.x j * Q.x i| ≤
            5 * s * Q.maxAbs ^ 2 + Q.maxAbs * |z| := by
          have hrew : Q.x j * (u * Q.x i + z) - u * Q.x j ^ 2 + u * Q.x j * Q.x i =
              2 * u * Q.x j * Q.x i - u * Q.x j ^ 2 + Q.x j * z := by ring
          rw [hrew]
          have h1 : |2 * u * Q.x j * Q.x i| ≤ 3 * s * Q.maxAbs ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu0]
            have hmul : |Q.x j| * |Q.x i| ≤ Q.maxAbs * Q.maxAbs := mul_le_mul hxj hxi (abs_nonneg _) hM_nn
            nlinarith [sq_nonneg Q.maxAbs]
          have h2 : |u * Q.x j ^ 2| ≤ 3 * s / 2 * Q.maxAbs ^ 2 := by
            rw [abs_mul, abs_of_pos hu0, abs_pow]
            have : |Q.x j| ^ 2 ≤ Q.maxAbs ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxj 2
            nlinarith
          have h3 : |Q.x j * z| ≤ Q.maxAbs * |z| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxj (abs_nonneg z)
          have htri : |2 * u * Q.x j * Q.x i - u * Q.x j ^ 2 + Q.x j * z| ≤
              |2 * u * Q.x j * Q.x i| + |u * Q.x j ^ 2| + |Q.x j * z| := by
            have h12 := abs_add_le (2 * u * Q.x j * Q.x i - u * Q.x j ^ 2) (Q.x j * z)
            have h23 := abs_sub (2 * u * Q.x j * Q.x i) (u * Q.x j ^ 2)
            linarith
          have hnn : 0 ≤ s * Q.maxAbs ^ 2 := mul_nonneg hs.le (sq_nonneg _)
          linarith
        have := mul_le_mul_of_nonneg_left hlin (mul_nonneg (Q.w_nonneg j) (Real.exp_pos (u * Q.x j * (u * Q.x i + z) - (u * Q.x j) ^ 2 / 2)).le)
        linarith
      have hdiv := (div_le_iff₀ ((Q.scaleLaw u).MFun_pos _)).mpr hnum
      have := mul_le_mul_of_nonneg_left hdiv (stdGauss_nonneg z)
      rw [pow_one]; linarith
    have hint_F' : Integrable (F' s) volume := by
      refine (integrable_add_fun (integrable_stdGauss.const_mul _) ((integrable_abs_pow_mul_stdGauss 1).const_mul _)).mono'
        ?_ (ae_of_all _ fun z => hF'_bound s ⟨by linarith, by linarith⟩ z)
      have hcont : Continuous (F' s) := by
        dsimp only [F']
        refine continuous_stdGauss.mul (Continuous.div ?_ ?_ fun z => ((Q.scaleLaw s).MFun_pos _).ne')
        · have hsum_c : ∀ S : Finset (Fin Q.n), Continuous (fun z : ℝ =>
              ∑ j ∈ S, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
                (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2 + s * Q.x j * Q.x i)) := fun S => by
            induction S using Finset.cons_induction with
            | empty => simpa using continuous_const
            | cons a t ha ih =>
              simp_rw [Finset.sum_cons]
              exact Continuous.add
                ((continuous_const.mul (Real.continuous_exp.comp
                  ((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const))).mul
                  (((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const).add continuous_const)) ih
          exact hsum_c Finset.univ
        · exact (Q.scaleLaw s).continuous_MFun.comp (continuous_const.add continuous_id)
      exact hcont.aestronglyMeasurable
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := s) (s := Set.Ioo (s / 2) (3 * s / 2))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (bound := fun z => (5 * s * Q.maxAbs ^ 2) * stdGauss z + Q.maxAbs * (|z| ^ 1 * stdGauss z))
      (Eventually.of_forall fun u => ((Q.scaleLaw u).integrable_stdGauss_mul_log_MFun (u * Q.x i)).aestronglyMeasurable)
      ((Q.scaleLaw s).integrable_stdGauss_mul_log_MFun (s * Q.x i))
      hint_F'.aestronglyMeasurable
      (ae_of_all _ fun z u hu => hF'_bound u hu z)
      (integrable_add_fun (integrable_stdGauss.const_mul _) ((integrable_abs_pow_mul_stdGauss 1).const_mul _))
      (ae_of_all _ fun z u _ => by
        have hM_d : HasDerivAt (fun v : ℝ => (Q.scaleLaw v).MFun (v * Q.x i + z))
            (∑ j, Q.w j * Real.exp (u * Q.x j * (u * Q.x i + z) - (u * Q.x j) ^ 2 / 2) *
              (Q.x j * (u * Q.x i + z) - u * Q.x j ^ 2 + u * Q.x j * Q.x i)) u := by
          change HasDerivAt (fun v : ℝ => ∑ j : Fin Q.n, Q.w j * Real.exp (v * Q.x j * (v * Q.x i + z) - (v * Q.x j) ^ 2 / 2)) _ u
          refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
          have hexp_d : HasDerivAt (fun v : ℝ => v * Q.x j * (v * Q.x i + z) - (v * Q.x j) ^ 2 / 2)
              (Q.x j * (u * Q.x i + z) - u * Q.x j ^ 2 + u * Q.x j * Q.x i) u := by
            have h1 : HasDerivAt (fun v : ℝ => v * Q.x j) (Q.x j) u := by simpa using (hasDerivAt_id' u).mul_const (Q.x j)
            have h2 : HasDerivAt (fun v : ℝ => v * Q.x i + z) (Q.x i) u := by simpa using ((hasDerivAt_id' u).mul_const (Q.x i)).add_const z
            have h3 : HasDerivAt (fun v : ℝ => (v * Q.x j) ^ 2 / 2) (u * Q.x j ^ 2) u := by
              convert (h1.pow 2).div_const 2 using 1; ring
            convert (h1.mul h2).sub h3 using 1; ring
          convert (hexp_d.exp).const_mul (Q.w j) using 1; ring
        exact (hM_d.log ((Q.scaleLaw u).MFun_pos _).ne').const_mul (stdGauss z))
    have hcomb := hsq.sub hdiff.2
    convert hcomb using 1
    -- Split `∫ F' s z` into the `x_i * postMean` part and the remaining part
    have hsplit_F' : ∀ z : ℝ, F' s z =
        Q.x i * (stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) +
        stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z) := by
      intro z; dsimp only [F', DiscreteLaw.postMean, DiscreteLaw.MFunDeriv, DiscreteLaw.scaleLaw]
      have hsum_sp : ∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2 + s * Q.x j * Q.x i) =
          Q.x i * (∑ j, Q.w j * (s * Q.x j) * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2)) +
          ∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_sp]; ring
    have hint_p1 : Integrable (fun z : ℝ => Q.x i * (stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z))) volume :=
      ((Q.scaleLaw s).integrable_stdGauss_mul_postMean (s * Q.x i)).const_mul (Q.x i)
    have hint_p2 : Integrable (fun z : ℝ => stdGauss z *
        (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z)) volume := by
      have hrew : (fun z : ℝ => stdGauss z *
          (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z)) =
          fun z => F' s z - Q.x i * (stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) := by
        ext z; linarith [hsplit_F' z]
      rw [hrew]; exact hint_F'.sub hint_p1
    have hint_eq : ∫ z : ℝ, F' s z =
        Q.x i * (∫ z : ℝ, stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) +
        ∫ z : ℝ, stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z) := by
      simp_rw [hsplit_F']
      rw [integral_add hint_p1 hint_p2, integral_const_mul]
    rw [hint_eq]; ring
  -- Now sum over `i` with weights `Q.w i`!
  -- Notice the third term sums to `∫_y (∑_j w_j φ(y - s x_j) (x_j y - s x_j^2)) dy = 0`!
  -- Wait: for each `j`, `∫_y φ(y - s x_j) (x_j y - s x_j^2) dy = x_j * E[s x_j + Z - s x_j] = 0`!
  -- AND the first two terms sum to:
  -- `s * ∑ w_i x_i^2 - ∑ w_i x_i E[m_{Q_s}(s x_i + Z)]`
  -- `= s * (∑ w_i x_i^2 - E[X * m_{Q_s}(s X + Z) / s]) = s * scaledMMSE Q s`!
  -- Because by `pointwise_mmse_pythagoras` at `g = 0`, `E[X^2] = E[(X - m)^2] + E[m^2]` and `E[X m] = E[m^2]`!
  have hsum_d : HasDerivAt (scaledMI Q)
      (∑ i, Q.w i * (s * Q.x i ^ 2 -
        (Q.x i * ∫ z : ℝ, stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) -
        (∫ z : ℝ, stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z)))) s := by
    unfold scaledMI DiscreteLaw.mutualInfo DiscreteLaw.scaleLaw
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hterm i).const_mul (Q.w i)
  convert hsum_d using 1
  -- Show the third sum vanishes via shifting `y = s x_i + z`
  have hthird_zero : ∑ i, Q.w i * (∫ z : ℝ, stdGauss z *
      (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
        (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z)) = 0 := by
    have hshift : ∀ i : Fin Q.n, Q.w i * (∫ z : ℝ, stdGauss z *
        (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z)) =
        ∫ y : ℝ, Q.w i * stdGauss (y - s * Q.x i) *
          (∑ j, Q.w j * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * y - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun y := by
      intro i
      rw [← integral_const_mul]
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun z : ℝ => Q.w i * (stdGauss z *
          (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z))) (s * Q.x i)
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [add_sub_cancel]; ring
    simp_rw [hshift]
    have hint_y : ∀ i : Fin Q.n, Integrable (fun y : ℝ => Q.w i * stdGauss (y - s * Q.x i) *
        (∑ j, Q.w j * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * y - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun y) volume := by
      intro i
      refine (integrable_add_fun ((integrable_abs_pow_mul_stdGauss 1).comp_sub_right (s * Q.x i) |>.const_mul (Q.w i * Q.maxAbs))
        ((integrable_stdGauss.comp_sub_right (s * Q.x i)).const_mul (Q.w i * (s * Q.maxAbs ^ 2 + s * Q.maxAbs ^ 2)))).mono' ?_ (ae_of_all _ fun y => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.div ((continuous_const.mul (continuous_stdGauss.comp (continuous_id.sub continuous_const))).mul
          (?_)) (Q.scaleLaw s).continuous_MFun fun y => ((Q.scaleLaw s).MFun_pos y).ne'
        have hsum_c : ∀ S : Finset (Fin Q.n), Continuous (fun y : ℝ =>
            ∑ j ∈ S, Q.w j * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) * (Q.x j * y - s * Q.x j ^ 2)) := fun S => by
          induction S using Finset.cons_induction with
          | empty => simpa using continuous_const
          | cons a t ha ih =>
            simp_rw [Finset.sum_cons]
            exact Continuous.add
              ((continuous_const.mul (Real.continuous_exp.comp
                ((continuous_const.mul continuous_id).sub continuous_const))).mul
                ((continuous_const.mul continuous_id).sub continuous_const)) ih
        exact hsum_c Finset.univ
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (Q.w_nonneg i),
          abs_of_pos (stdGauss_pos _), abs_of_pos ((Q.scaleLaw s).MFun_pos y)]
        have hnum : |∑ j, Q.w j * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) * (Q.x j * y - s * Q.x j ^ 2)| ≤
            (Q.maxAbs * |y - s * Q.x i| + (s * Q.maxAbs ^ 2 + s * Q.maxAbs ^ 2)) * (Q.scaleLaw s).MFun y := by
          unfold DiscreteLaw.MFun DiscreteLaw.scaleLaw; rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Q.w_nonneg j) (Real.exp_pos _).le)]
          have hxj := Q.abs_x_le_maxAbs j; have hxi := Q.abs_x_le_maxAbs i
          have hM := le_trans (abs_nonneg _) hxj
          have hy : |y| ≤ |y - s * Q.x i| + s * Q.maxAbs := by
            have := abs_add_le (y - s * Q.x i) (s * Q.x i); simp only [sub_add_cancel] at this
            rw [abs_mul, abs_of_pos hs] at this
            nlinarith
          have h1 : |Q.x j * y - s * Q.x j ^ 2| ≤ Q.maxAbs * |y - s * Q.x i| + (s * Q.maxAbs ^ 2 + s * Q.maxAbs ^ 2) := by
            have htri := abs_sub (Q.x j * y) (s * Q.x j ^ 2)
            rw [abs_mul, abs_mul, abs_of_pos hs, abs_pow] at htri
            have hsq : |Q.x j| ^ 2 ≤ Q.maxAbs ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxj 2
            have hm1 : |Q.x j| * |y| ≤ Q.maxAbs * (|y - s * Q.x i| + s * Q.maxAbs) :=
              mul_le_mul hxj hy (abs_nonneg y) hM
            nlinarith
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Q.w_nonneg j) (Real.exp_pos (s * Q.x j * y - (s * Q.x j) ^ 2 / 2)).le)
          linarith
        have hdiv := (div_le_iff₀ ((Q.scaleLaw s).MFun_pos y)).mpr hnum
        have := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg (y - s * Q.x i)))
        change Q.w i * stdGauss (y - s * Q.x i) * |∑ j, Q.w j * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) * (Q.x j * y - s * Q.x j ^ 2)| / (Q.scaleLaw s).MFun y ≤
          Q.w i * Q.maxAbs * (|y - s * Q.x i| ^ 1 * stdGauss (y - s * Q.x i)) +
          Q.w i * (s * Q.maxAbs ^ 2 + s * Q.maxAbs ^ 2) * stdGauss (y - s * Q.x i)
        rw [pow_one, mul_div_assoc]
        linarith [show Q.w i * stdGauss (y - s * Q.x i) * (Q.maxAbs * |y - s * Q.x i| + (s * Q.maxAbs ^ 2 + s * Q.maxAbs ^ 2)) =
          Q.w i * Q.maxAbs * (|y - s * Q.x i| * stdGauss (y - s * Q.x i)) +
          Q.w i * (s * Q.maxAbs ^ 2 + s * Q.maxAbs ^ 2) * stdGauss (y - s * Q.x i) by ring]
    rw [← integral_finset_sum' _ fun i _ => hint_y i]
    have hsum_out : ∀ y : ℝ, ∑ i, Q.w i * stdGauss (y - s * Q.x i) *
        (∑ j, Q.w j * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * y - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun y =
        ∑ j, Q.w j * Q.x j * ((y - s * Q.x j) * stdGauss (y - s * Q.x j)) := by
      intro y
      have hout : ∑ i, Q.w i * stdGauss (y - s * Q.x i) = (Q.scaleLaw s).outPdf y :=
        (DiscreteLaw.outPdf_eq_sum (Q.scaleLaw s) y).symm
      rw [← Finset.sum_div, ← Finset.sum_mul, hout]
      unfold DiscreteLaw.outPdf
      have hMne : (Q.scaleLaw s).MFun y ≠ 0 := ((Q.scaleLaw s).MFun_pos y).ne'
      rw [mul_assoc, mul_comm ((Q.scaleLaw s).MFun y), ← mul_assoc, mul_div_cancel_right₀ _ hMne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstd : stdGauss (y - s * Q.x j) = stdGauss y * Real.exp (s * Q.x j * y - (s * Q.x j) ^ 2 / 2) := by
        unfold stdGauss; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hstd]; ring
    simp_rw [hsum_out]
    rw [integral_finset_sum' _ fun j _ => ((integrable_mul_stdGauss.comp_sub_right (s * Q.x j)).const_mul _)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => x * stdGauss x) (s * Q.x j),
      integral_mul_stdGauss, mul_zero]
  -- Simplify the first two sums to `s * scaledMMSE Q s`
  have hrew_sum : ∑ i, Q.w i * (s * Q.x i ^ 2 -
      (Q.x i * ∫ z : ℝ, stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) -
      (∫ z : ℝ, stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
        (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z))) =
      s * (∑ i, Q.w i * Q.x i ^ 2 - ∑ i, Q.w i * Q.x i * ∫ z : ℝ, stdGauss z * scaledPostMean Q s (s * Q.x i + z)) := by
    have hsp : ∀ i : Fin Q.n,
        Q.w i * (s * Q.x i ^ 2 -
          (Q.x i * ∫ z : ℝ, stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) -
          (∫ z : ℝ, stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
            (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z))) =
        s * (Q.w i * Q.x i ^ 2) - s * (Q.w i * Q.x i * ∫ z : ℝ, stdGauss z * scaledPostMean Q s (s * Q.x i + z)) -
        Q.w i * (∫ z : ℝ, stdGauss z * (∑ j, Q.w j * Real.exp (s * Q.x j * (s * Q.x i + z) - (s * Q.x j) ^ 2 / 2) *
          (Q.x j * (s * Q.x i + z) - s * Q.x j ^ 2)) / (Q.scaleLaw s).MFun (s * Q.x i + z)) := by
      intro i
      unfold scaledPostMean
      have hdiv : ∫ z : ℝ, stdGauss z * ((Q.scaleLaw s).postMean (s * Q.x i + z) / s) =
          (∫ z : ℝ, stdGauss z * (Q.scaleLaw s).postMean (s * Q.x i + z)) / s := by
        simp_rw [← mul_div_assoc, integral_div]
      rw [hdiv]; field_simp [hs.ne']; ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hthird_zero, sub_zero]; ring
  rw [hrew_sum]
  congr 1
  -- Show `scaledMMSE Q s = ∑ w_i x_i^2 - ∑ w_i x_i ∫ φ(z) m(s x_i + z) dz`
  -- by `pointwise_mmse_pythagoras` at `g = 0`!
  have hpyth_int : ∑ i, Q.w i * ∫ z : ℝ, stdGauss z * Q.x i ^ 2 =
      scaledMMSE Q s + ∫ y : ℝ, (Q.scaleLaw s).outPdf y * scaledPostMean Q s y ^ 2 := by
    -- Express both sides as `∫_y (∑_i w_i φ(y - s x_i) ...) dy`
    have hlhs : ∑ i, Q.w i * ∫ z : ℝ, stdGauss z * Q.x i ^ 2 =
        ∫ y : ℝ, ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - 0) ^ 2 := by
      rw [integral_finset_sum' _ fun i _ => ((integrable_stdGauss.comp_sub_right (s * Q.x i)).const_mul (Q.w i)).mul_const _]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sub_zero]
      rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_sub_right_eq_self, integral_stdGauss]
      ring
    have hrhs1 : scaledMMSE Q s =
        ∫ y : ℝ, ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - scaledPostMean Q s y) ^ 2 := by
      unfold scaledMMSE
      have hint_i : ∀ i : Fin Q.n, Integrable (fun y : ℝ => Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - scaledPostMean Q s y) ^ 2) volume := by
        intro i
        have hbd : ∀ y : ℝ, |Q.x i - scaledPostMean Q s y| ≤ 2 * Q.maxAbs := fun y => by
          have h1 := Q.abs_x_le_maxAbs i
          have h2 : |scaledPostMean Q s y| ≤ Q.maxAbs := by
            unfold scaledPostMean
            rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
            have hpm := (Q.scaleLaw s).abs_postMean_le y
            have hmax : (Q.scaleLaw s).maxAbs ≤ Q.maxAbs * s := by
              unfold DiscreteLaw.maxAbs DiscreteLaw.scaleLaw
              refine Finset.sup'_le _ _ fun j _ => ?_
              rw [abs_mul, abs_of_pos hs, mul_comm]
              exact mul_le_mul_of_nonneg_right (Q.abs_x_le_maxAbs j) hs.le
            linarith
          exact (abs_sub _ _).trans (by linarith)
        refine ((integrable_stdGauss.comp_sub_right (s * Q.x i)).const_mul (Q.w i * (2 * Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun y => ?_)
        · have hpm_c : Continuous (scaledPostMean Q s) :=
            (continuous_iff_continuousAt.mpr fun y => ((Q.scaleLaw s).hasDerivAt_postMean y).continuousAt).div_const s
          exact ((continuous_const.mul (continuous_stdGauss.comp (continuous_id.sub continuous_const))).mul
            ((continuous_const.sub hpm_c).pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg _)) (sq_nonneg _))]
          have hsq : (Q.x i - scaledPostMean Q s y) ^ 2 ≤ (2 * Q.maxAbs) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd y) 2
          have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg (y - s * Q.x i)))
          linarith
      rw [integral_finset_sum' _ fun i _ => hint_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun z : ℝ => Q.w i * (stdGauss z * (Q.x i - scaledPostMean Q s (s * Q.x i + z)) ^ 2)) (s * Q.x i)
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [add_sub_cancel]; ring
    have hint_m2 : Integrable (fun y : ℝ => (Q.scaleLaw s).outPdf y * scaledPostMean Q s y ^ 2) volume := by
      refine ((Q.scaleLaw s).integrable_outPdf.const_mul (Q.maxAbs ^ 2)).mono' ?_ (ae_of_all _ fun y => ?_)
      · have hpm_c : Continuous (scaledPostMean Q s) :=
          (continuous_iff_continuousAt.mpr fun y => ((Q.scaleLaw s).hasDerivAt_postMean y).continuousAt).div_const s
        exact ((continuous_stdGauss.mul (Q.scaleLaw s).continuous_MFun).mul (hpm_c.pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg ((Q.scaleLaw s).outPdf_pos y).le (sq_nonneg _))]
        have h2 : |scaledPostMean Q s y| ≤ Q.maxAbs := by
          unfold scaledPostMean; rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
          have hpm := (Q.scaleLaw s).abs_postMean_le y
          have hmax : (Q.scaleLaw s).maxAbs ≤ Q.maxAbs * s := by
            unfold DiscreteLaw.maxAbs DiscreteLaw.scaleLaw
            refine Finset.sup'_le _ _ fun j _ => ?_
            rw [abs_mul, abs_of_pos hs, mul_comm]
            exact mul_le_mul_of_nonneg_right (Q.abs_x_le_maxAbs j) hs.le
          linarith
        have hsq : scaledPostMean Q s y ^ 2 ≤ Q.maxAbs ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have := mul_le_mul_of_nonneg_left hsq ((Q.scaleLaw s).outPdf_pos y).le
        linarith
    have hint_mmse_y : Integrable (fun y : ℝ => ∑ i, Q.w i * stdGauss (y - s * Q.x i) * (Q.x i - scaledPostMean Q s y) ^ 2) volume := by
      refine integrable_finset_sum' _ fun i _ => ?_
      have hbd : ∀ y : ℝ, |Q.x i - scaledPostMean Q s y| ≤ 2 * Q.maxAbs := fun y => by
        have h1 := Q.abs_x_le_maxAbs i
        have h2 : |scaledPostMean Q s y| ≤ Q.maxAbs := by
          unfold scaledPostMean; rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
          have hpm := (Q.scaleLaw s).abs_postMean_le y
          have hmax : (Q.scaleLaw s).maxAbs ≤ Q.maxAbs * s := by
            unfold DiscreteLaw.maxAbs DiscreteLaw.scaleLaw
            refine Finset.sup'_le _ _ fun j _ => ?_
            rw [abs_mul, abs_of_pos hs, mul_comm]
            exact mul_le_mul_of_nonneg_right (Q.abs_x_le_maxAbs j) hs.le
          linarith
        exact (abs_sub _ _).trans (by linarith)
      refine ((integrable_stdGauss.comp_sub_right (s * Q.x i)).const_mul (Q.w i * (2 * Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun y => ?_)
      · have hpm_c : Continuous (scaledPostMean Q s) :=
          (continuous_iff_continuousAt.mpr fun y => ((Q.scaleLaw s).hasDerivAt_postMean y).continuousAt).div_const s
        exact ((continuous_const.mul (continuous_stdGauss.comp (continuous_id.sub continuous_const))).mul
          ((continuous_const.sub hpm_c).pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg _)) (sq_nonneg _))]
        have hsq : (Q.x i - scaledPostMean Q s y) ^ 2 ≤ (2 * Q.maxAbs) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd y) 2
        have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg (y - s * Q.x i)))
        linarith
    rw [hlhs, hrhs1, ← integral_add hint_mmse_y hint_m2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have := pointwise_mmse_pythagoras Q hs y 0
    simpa only [sub_zero] using this
  -- Also `∑ w_i x_i ∫ φ(z) m(s x_i + z) dz = ∫ p(y) m(y)^2 dy`!
  have hcross_eq : ∑ i, Q.w i * Q.x i * ∫ z : ℝ, stdGauss z * scaledPostMean Q s (s * Q.x i + z) =
      ∫ y : ℝ, (Q.scaleLaw s).outPdf y * scaledPostMean Q s y ^ 2 := by
    have hshift : ∀ i : Fin Q.n, Q.w i * Q.x i * ∫ z : ℝ, stdGauss z * scaledPostMean Q s (s * Q.x i + z) =
        ∫ y : ℝ, Q.w i * stdGauss (y - s * Q.x i) * Q.x i * scaledPostMean Q s y := by
      intro i
      rw [← integral_const_mul]
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun z : ℝ => Q.w i * Q.x i * (stdGauss z * scaledPostMean Q s (s * Q.x i + z))) (s * Q.x i)
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [add_sub_cancel]; ring
    simp_rw [hshift]
    have hint_c : ∀ i : Fin Q.n, Integrable (fun y : ℝ => Q.w i * stdGauss (y - s * Q.x i) * Q.x i * scaledPostMean Q s y) volume := by
      intro i
      have h1 := ((Q.scaleLaw s).integrable_stdGauss_mul_postMean (s * Q.x i)).comp_sub_right (s * Q.x i)
      refine (h1.const_mul (Q.w i * Q.x i / s)).congr (ae_of_all _ fun y => ?_)
      dsimp only [Function.comp_apply, scaledPostMean]; rw [add_sub_cancel]; ring
    rw [← integral_finset_sum' _ fun i _ => hint_c i]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← Finset.sum_mul, sq, ← mul_assoc]
    congr 1
    have hsum1 : ∑ i, Q.w i * stdGauss (y - s * Q.x i) * Q.x i =
        stdGauss y * ((Q.scaleLaw s).MFunDeriv y / s) := by
      unfold DiscreteLaw.MFunDeriv DiscreteLaw.scaleLaw
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstd : stdGauss (y - s * Q.x i) = stdGauss y * Real.exp (s * Q.x i * y - (s * Q.x i) ^ 2 / 2) := by
        unfold stdGauss; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hstd]; field_simp [hs.ne']
    rw [hsum1]
    unfold DiscreteLaw.outPdf scaledPostMean DiscreteLaw.postMean
    have hMne : (Q.scaleLaw s).MFun y ≠ 0 := ((Q.scaleLaw s).MFun_pos y).ne'
    field_simp [hs.ne', hMne]
  have hsum_x2 : ∑ i, Q.w i * ∫ z : ℝ, stdGauss z * Q.x i ^ 2 = ∑ i, Q.w i * Q.x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_stdGauss, one_mul]
  rw [hsum_x2] at hpyth_int
  linarith

set_option maxHeartbeats 800000 in
/-- Gaussian degradation monotonicity: `s ↦ scaledMMSE Q s` is antitone on `(0, ∞)`. -/
lemma scaledMMSE_antitone (Q : DiscreteLaw) : AntitoneOn (scaledMMSE Q) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁_pos : 0 < s₁ := Set.mem_Ioi.mp hs₁
  have hs₂_pos : 0 < s₂ := Set.mem_Ioi.mp hs₂
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  -- Let `c = s₁ / s₂ ∈ (0, 1)`, `σ = √(1 - c^2) > 0`, and define the smoothed estimator
  -- `g(y) := ∫ z', stdGauss z' * scaledPostMean Q s₁ (c * y + σ * z')`.
  let c := s₁ / s₂
  have hc0 : 0 < c := div_pos hs₁_pos hs₂_pos
  have hc1 : c < 1 := (div_lt_one hs₂_pos).mpr hlt
  let σ := Real.sqrt (1 - c ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by nlinarith)
  have hc2σ2 : c ^ 2 + σ ^ 2 = 1 := by dsimp [σ]; rw [Real.sq_sqrt (by nlinarith)]; ring
  let m₁ := scaledPostMean Q s₁
  let g : ℝ → ℝ := fun y => ∫ z' : ℝ, stdGauss z' * m₁ (c * y + σ * z')
  have hm₁_bd : ∀ y : ℝ, |m₁ y| ≤ Q.maxAbs := fun y => by
    dsimp only [m₁, scaledPostMean]; rw [abs_div, abs_of_pos hs₁_pos, div_le_iff₀ hs₁_pos]
    have hpm := (Q.scaleLaw s₁).abs_postMean_le y
    have hmax : (Q.scaleLaw s₁).maxAbs ≤ Q.maxAbs * s₁ := by
      unfold DiscreteLaw.maxAbs DiscreteLaw.scaleLaw
      refine Finset.sup'_le _ _ fun j _ => ?_
      rw [abs_mul, abs_of_pos hs₁_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (Q.abs_x_le_maxAbs j) hs₁_pos.le
    linarith
  have hm₁_cont : Continuous m₁ :=
    (continuous_iff_continuousAt.mpr fun y => ((Q.scaleLaw s₁).hasDerivAt_postMean y).continuousAt).div_const s₁
  have hg_bd : ∀ y : ℝ, |g y| ≤ Q.maxAbs := fun y => by
    have hint_m : Integrable (fun z' : ℝ => stdGauss z' * m₁ (c * y + σ * z')) volume := by
      refine (integrable_stdGauss.const_mul Q.maxAbs).mono' ?_ (ae_of_all _ fun z' => ?_)
      · exact (continuous_stdGauss.mul (hm₁_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z')]
        have := mul_le_mul_of_nonneg_left (hm₁_bd (c * y + σ * z')) (stdGauss_nonneg z'); linarith
    calc |g y| ≤ ∫ z' : ℝ, |stdGauss z' * m₁ (c * y + σ * z')| := abs_integral_le_integral_abs
      _ ≤ ∫ z' : ℝ, Q.maxAbs * stdGauss z' := by
          refine integral_mono hint_m.abs (integrable_stdGauss.const_mul Q.maxAbs) fun z' => ?_
          rw [abs_mul, abs_of_pos (stdGauss_pos z')]
          have := mul_le_mul_of_nonneg_left (hm₁_bd (c * y + σ * z')) (stdGauss_nonneg z'); linarith
      _ = Q.maxAbs := by rw [integral_const_mul, integral_stdGauss, mul_one]
  -- Step 1: By Bayes optimality (`pointwise_mmse_pythagoras`), `scaledMMSE Q s₂ ≤ ∑ w_i ∫ φ(z) (x_i - g(s₂ x_i + z))^2 dz`
  have hstep1 : scaledMMSE Q s₂ ≤ ∑ i, Q.w i * ∫ z : ℝ, stdGauss z * (Q.x i - g (s₂ * Q.x i + z)) ^ 2 := by
    -- Express both as `∫_y ∑_i w_i φ(y - s₂ x_i) (...) dy`
    have hg_cont : Continuous g := by
      refine continuous_iff_continuousAt.mpr fun y₀ => ?_
      refine continuousAt_of_dominated (bound := fun z' => Q.maxAbs * stdGauss z')
        (Eventually.of_forall fun y => (continuous_stdGauss.mul
          (hm₁_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
        (Eventually.of_forall fun y => ae_of_all _ fun z' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z')]
          have := mul_le_mul_of_nonneg_left (hm₁_bd (c * y + σ * z')) (stdGauss_nonneg z'); linarith)
        (integrable_stdGauss.const_mul Q.maxAbs)
        (ae_of_all _ fun z' => continuousAt_const.mul (hm₁_cont.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const)))
    have hint_g : ∀ i : Fin Q.n, Integrable (fun y : ℝ => Q.w i * stdGauss (y - s₂ * Q.x i) * (Q.x i - g y) ^ 2) volume := fun i => by
      refine ((integrable_stdGauss.comp_sub_right (s₂ * Q.x i)).const_mul (Q.w i * (2 * Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((continuous_const.mul (continuous_stdGauss.comp (continuous_id.sub continuous_const))).mul
          ((continuous_const.sub hg_cont).pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg _)) (sq_nonneg _))]
        have hsq : (Q.x i - g y) ^ 2 ≤ (2 * Q.maxAbs) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [Q.abs_x_le_maxAbs i, hg_bd y])) 2
        have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg (y - s₂ * Q.x i)))
        linarith
    have hint_m2 : ∀ i : Fin Q.n, Integrable (fun y : ℝ => Q.w i * stdGauss (y - s₂ * Q.x i) * (Q.x i - scaledPostMean Q s₂ y) ^ 2) volume := fun i => by
      have hm₂_bd : ∀ y : ℝ, |scaledPostMean Q s₂ y| ≤ Q.maxAbs := fun y => by
        unfold scaledPostMean; rw [abs_div, abs_of_pos hs₂_pos, div_le_iff₀ hs₂_pos]
        have hpm := (Q.scaleLaw s₂).abs_postMean_le y
        have hmax : (Q.scaleLaw s₂).maxAbs ≤ Q.maxAbs * s₂ := by
          unfold DiscreteLaw.maxAbs DiscreteLaw.scaleLaw
          refine Finset.sup'_le _ _ fun j _ => ?_
          rw [abs_mul, abs_of_pos hs₂_pos, mul_comm]
          exact mul_le_mul_of_nonneg_right (Q.abs_x_le_maxAbs j) hs₂_pos.le
        linarith
      refine ((integrable_stdGauss.comp_sub_right (s₂ * Q.x i)).const_mul (Q.w i * (2 * Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun y => ?_)
      · have hm₂_c : Continuous (scaledPostMean Q s₂) :=
          (continuous_iff_continuousAt.mpr fun y => ((Q.scaleLaw s₂).hasDerivAt_postMean y).continuousAt).div_const s₂
        exact ((continuous_const.mul (continuous_stdGauss.comp (continuous_id.sub continuous_const))).mul
          ((continuous_const.sub hm₂_c).pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg _)) (sq_nonneg _))]
        have hsq : (Q.x i - scaledPostMean Q s₂ y) ^ 2 ≤ (2 * Q.maxAbs) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [Q.abs_x_le_maxAbs i, hm₂_bd y])) 2
        have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Q.w_nonneg i) (stdGauss_nonneg (y - s₂ * Q.x i)))
        linarith
    have hlhs : scaledMMSE Q s₂ = ∫ y : ℝ, ∑ i, Q.w i * stdGauss (y - s₂ * Q.x i) * (Q.x i - scaledPostMean Q s₂ y) ^ 2 := by
      unfold scaledMMSE; rw [integral_finset_sum' _ fun i _ => hint_m2 i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun z : ℝ => Q.w i * (stdGauss z * (Q.x i - scaledPostMean Q s₂ (s₂ * Q.x i + z)) ^ 2)) (s₂ * Q.x i)
      rw [← hsub]; refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [add_sub_cancel]; ring
    have hrhs : ∑ i, Q.w i * ∫ z : ℝ, stdGauss z * (Q.x i - g (s₂ * Q.x i + z)) ^ 2 =
        ∫ y : ℝ, ∑ i, Q.w i * stdGauss (y - s₂ * Q.x i) * (Q.x i - g y) ^ 2 := by
      rw [integral_finset_sum' _ fun i _ => hint_g i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun z : ℝ => Q.w i * (stdGauss z * (Q.x i - g (s₂ * Q.x i + z)) ^ 2)) (s₂ * Q.x i)
      rw [← hsub]; refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [add_sub_cancel]; ring
    rw [hlhs, hrhs]
    refine integral_mono (integrable_finset_sum' _ fun i _ => hint_m2 i)
      (integrable_finset_sum' _ fun i _ => hint_g i) fun y => ?_
    have hpyth := pointwise_mmse_pythagoras Q hs₂_pos y (g y)
    have hnn : 0 ≤ (Q.scaleLaw s₂).outPdf y * (scaledPostMean Q s₂ y - g y) ^ 2 :=
      mul_nonneg ((Q.scaleLaw s₂).outPdf_pos y).le (sq_nonneg _)
    linarith
  -- Step 2: By Jensen's inequality (Cauchy--Schwarz for `stdGauss`), for every `x, y`:
  -- `(x - g(y))^2 ≤ ∫ z', stdGauss z' * (x - m₁(c * y + σ * z'))^2`
  have hjensen : ∀ x y : ℝ, (x - g y) ^ 2 ≤ ∫ z' : ℝ, stdGauss z' * (x - m₁ (c * y + σ * z')) ^ 2 := by
    intro x y
    let h : ℝ → ℝ := fun z' => x - m₁ (c * y + σ * z')
    have hdiff_eq : x - g y = ∫ z' : ℝ, stdGauss z' * h z' := by
      dsimp only [g, h]
      have hint_m : Integrable (fun z' : ℝ => stdGauss z' * m₁ (c * y + σ * z')) volume := by
        refine (integrable_stdGauss.const_mul Q.maxAbs).mono' ?_ (ae_of_all _ fun z' => ?_)
        · exact (continuous_stdGauss.mul (hm₁_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z')]
          have := mul_le_mul_of_nonneg_left (hm₁_bd (c * y + σ * z')) (stdGauss_nonneg z'); linarith
      have hrew : (fun z' : ℝ => stdGauss z' * (x - m₁ (c * y + σ * z'))) =
          fun z' => x * stdGauss z' - stdGauss z' * m₁ (c * y + σ * z') := by ext z'; ring
      rw [hrew, integral_sub (integrable_stdGauss.const_mul x) hint_m, integral_const_mul, integral_stdGauss, mul_one]
    -- `0 ≤ ∫ stdGauss z' * (h z' - (x - g y))^2 = ∫ stdGauss z' * (h z')^2 - (x - g y)^2`
    let μ := x - g y
    have hpt_nn : ∀ z' : ℝ, 0 ≤ stdGauss z' * (h z' - μ) ^ 2 := fun z' =>
      mul_nonneg (stdGauss_nonneg z') (sq_nonneg _)
    have hint_h1 : Integrable (fun z' : ℝ => stdGauss z' * h z') volume := by
      refine (integrable_stdGauss.const_mul (|x| + Q.maxAbs)).mono' ?_ (ae_of_all _ fun z' => ?_)
      · exact (continuous_stdGauss.mul (continuous_const.sub (hm₁_cont.comp
          (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z')]
        have hbd_h : |h z'| ≤ |x| + Q.maxAbs := by
          dsimp only [h]; linarith [abs_sub x (m₁ (c * y + σ * z')), hm₁_bd (c * y + σ * z')]
        have := mul_le_mul_of_nonneg_left hbd_h (stdGauss_nonneg z')
        linarith
    have hint_h2 : Integrable (fun z' : ℝ => stdGauss z' * h z' ^ 2) volume := by
      refine (integrable_stdGauss.const_mul ((|x| + Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun z' => ?_)
      · exact (continuous_stdGauss.mul ((continuous_const.sub (hm₁_cont.comp
          (continuous_const.add (continuous_const.mul continuous_id)))).pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z') (sq_nonneg _))]
        have hbd_h : |h z'| ≤ |x| + Q.maxAbs := by
          dsimp only [h]; linarith [abs_sub x (m₁ (c * y + σ * z')), hm₁_bd (c * y + σ * z')]
        have hsq : h z' ^ 2 ≤ (|x| + Q.maxAbs) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_h 2
        have := mul_le_mul_of_nonneg_left hsq (stdGauss_nonneg z'); linarith
    have hint_exp : ∫ z' : ℝ, stdGauss z' * (h z' - μ) ^ 2 =
        (∫ z' : ℝ, stdGauss z' * h z' ^ 2) - μ ^ 2 := by
      have hrew : (fun z' : ℝ => stdGauss z' * (h z' - μ) ^ 2) =
          fun z' => (stdGauss z' * h z' ^ 2 - (2 * μ) * (stdGauss z' * h z')) + μ ^ 2 * stdGauss z' := by ext z'; ring
      have hint_sub : Integrable (fun z' : ℝ => stdGauss z' * h z' ^ 2 - (2 * μ) * (stdGauss z' * h z')) volume :=
        hint_h2.sub (hint_h1.const_mul (2 * μ))
      rw [hrew, integral_add hint_sub (integrable_stdGauss.const_mul _),
        integral_sub hint_h2 (hint_h1.const_mul _), integral_const_mul, integral_const_mul,
        integral_stdGauss, ← hdiff_eq]
      dsimp [μ]; ring
    have hnn : 0 ≤ ∫ z' : ℝ, stdGauss z' * (h z' - μ) ^ 2 := integral_nonneg hpt_nn
    linarith
  -- Step 3: 2D Gaussian rotation invariance via 1D affine substitution + Fubini:
  -- `∫ z, stdGauss z * (∫ z', stdGauss z' * (x - m₁(s₁ * x + c * z + σ * z'))^2) = ∫ w, stdGauss w * (x - m₁(s₁ * x + w))^2`
  have hrot : ∀ x : ℝ,
      ∫ z : ℝ, stdGauss z * (∫ z' : ℝ, stdGauss z' * (x - m₁ (s₁ * x + c * z + σ * z')) ^ 2) =
        ∫ w : ℝ, stdGauss w * (x - m₁ (s₁ * x + w)) ^ 2 := by
    intro x
    let f : ℝ → ℝ := fun w => (x - m₁ (s₁ * x + w)) ^ 2
    have hf_cont : Continuous f :=
      (continuous_const.sub (hm₁_cont.comp (continuous_const.add continuous_id))).pow 2
    have hf_bd : ∀ w : ℝ, f w ≤ (|x| + Q.maxAbs) ^ 2 := fun w => by
      dsimp only [f]; rw [← sq_abs]
      have hbd_f : |x - m₁ (s₁ * x + w)| ≤ |x| + Q.maxAbs := by
        linarith [abs_sub x (m₁ (s₁ * x + w)), hm₁_bd (s₁ * x + w)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd_f 2
    have hgauss_id : ∀ z w : ℝ,
        stdGauss z * stdGauss ((w - c * z) / σ) = stdGauss w * stdGauss ((z - c * w) / σ) := fun z w => by
      unfold stdGauss
      have hexp1 : Real.exp (-(z ^ 2) / 2) * Real.exp (-(((w - c * z) / σ) ^ 2) / 2) =
          Real.exp (-(z ^ 2 + ((w - c * z) / σ) ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-(w ^ 2) / 2) * Real.exp (-(((z - c * w) / σ) ^ 2) / 2) =
          Real.exp (-(w ^ 2 + ((z - c * w) / σ) ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq_eq : z ^ 2 + ((w - c * z) / σ) ^ 2 = w ^ 2 + ((z - c * w) / σ) ^ 2 := by
        field_simp [hσ_pos.ne']
        nlinarith [hc2σ2]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((w - c * z) / σ) ^ 2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(z ^ 2) / 2) * Real.exp (-(((w - c * z) / σ) ^ 2) / 2)) := by ring
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            Real.exp (-(z ^ 2 + ((w - c * z) / σ) ^ 2) / 2) := by rw [hexp1]
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            Real.exp (-(w ^ 2 + ((z - c * w) / σ) ^ 2) / 2) := by rw [hsq_eq]
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(w ^ 2) / 2) * Real.exp (-(((z - c * w) / σ) ^ 2) / 2)) := by rw [← hexp2]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((z - c * w) / σ) ^ 2) / 2)) := by ring
    have hinner : ∀ z : ℝ,
        stdGauss z * (∫ z' : ℝ, stdGauss z' * f (c * z + σ * z')) =
          ∫ w : ℝ, σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w) := fun z => by
      have hsub1 : ∫ z' : ℝ, stdGauss z' * f (c * z + σ * z') =
          σ⁻¹ * ∫ u : ℝ, stdGauss (u / σ) * f (c * z + u) := by
        have hcomp := Measure.integral_comp_mul_left (fun u : ℝ => stdGauss (u / σ) * f (c * z + u)) σ
        simp only [abs_inv, abs_of_pos hσ_pos, smul_eq_mul] at hcomp
        have hrew : (fun z' : ℝ => stdGauss (σ * z' / σ) * f (c * z + σ * z')) =
            fun z' => stdGauss z' * f (c * z + σ * z') := by
          ext z'; rw [mul_div_cancel_left₀ _ hσ_pos.ne']
        rw [hrew] at hcomp; exact hcomp
      have hsub2 : ∫ u : ℝ, stdGauss (u / σ) * f (c * z + u) =
          ∫ w : ℝ, stdGauss ((w - c * z) / σ) * f w := by
        have := integral_sub_right_eq_self (μ := volume)
          (fun u : ℝ => stdGauss (u / σ) * f (c * z + u)) (c * z)
        rw [← this]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only; rw [add_sub_cancel]
      rw [hsub1, hsub2, ← mul_assoc, mul_comm (stdGauss z), mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only; rw [← mul_assoc (stdGauss z), hgauss_id z w]
    have hrew_lhs : (fun z : ℝ => stdGauss z * (∫ z' : ℝ, stdGauss z' * (x - m₁ (s₁ * x + c * z + σ * z')) ^ 2)) =
        fun z => ∫ w : ℝ, σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w) := by
      ext z
      have harg : ∀ z', s₁ * x + c * z + σ * z' = s₁ * x + (c * z + σ * z') := fun z' => by ring
      simp_rw [harg]; exact hinner z
    rw [hrew_lhs]
    -- Apply Fubini (`integral_integral_swap`)
    have hint_prod : Integrable (Function.uncurry fun z w : ℝ =>
        σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w)) (volume.prod volume) := by
      -- Product measurability + Tonelli bound via `integrable_prod_iff`
      have hcont : Continuous (Function.uncurry fun z w : ℝ =>
          σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w)) :=
        continuous_const.mul (((continuous_stdGauss.comp continuous_snd).mul
          (continuous_stdGauss.comp ((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const σ))).mul
          (hf_cont.comp continuous_snd))
      have hint_z_norm : ∀ w : ℝ, ∫ z : ℝ, ‖σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w)‖ =
          stdGauss w * f w := fun w => by
        have hnn : ∀ z : ℝ, 0 ≤ σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w) := fun z =>
          mul_nonneg (inv_nonneg.mpr hσ_pos.le) (mul_nonneg (mul_nonneg (stdGauss_nonneg w) (stdGauss_nonneg _)) (sq_nonneg _))
        simp_rw [Real.norm_of_nonneg (hnn _)]
        have hrew : (fun z : ℝ => σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w)) =
            fun z => (stdGauss w * f w) * (σ⁻¹ * stdGauss ((z - c * w) / σ)) := by ext z; ring
        rw [hrew, integral_const_mul, integral_const_mul]
        have hsub : ∫ z : ℝ, stdGauss ((z - c * w) / σ) = σ := by
          have h1 := integral_sub_right_eq_self (μ := volume) (fun u : ℝ => stdGauss (u / σ)) (c * w)
          rw [h1]
          have h2 := Measure.integral_comp_div stdGauss σ
          simp only [abs_of_pos hσ_pos, smul_eq_mul, integral_stdGauss, mul_one] at h2
          exact h2
        rw [hsub, inv_mul_cancel₀ hσ_pos.ne', mul_one]
      have hint_w : Integrable (fun w : ℝ => stdGauss w * f w) volume := by
        refine (integrable_stdGauss.const_mul ((|x| + Q.maxAbs) ^ 2)).mono'
          (continuous_stdGauss.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun w => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg w) (sq_nonneg _))]
        have := mul_le_mul_of_nonneg_left (hf_bd w) (stdGauss_nonneg w); linarith
      rw [integrable_prod_iff' hcont.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun w => ?_, ?_⟩
      · have hsub : Integrable (fun z : ℝ => stdGauss ((z - c * w) / σ)) volume :=
          (integrable_stdGauss.comp_div hσ_pos.ne').comp_sub_right (c * w)
        have hrew : (fun z : ℝ => Function.uncurry (fun z w : ℝ => σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w)) (z, w)) =
            fun z => (σ⁻¹ * stdGauss w * f w) * stdGauss ((z - c * w) / σ) := by ext z; dsimp [Function.uncurry]; ring
        rw [hrew]; exact hsub.const_mul _
      · refine hint_w.congr (ae_of_all _ fun w => ?_)
        exact (hint_z_norm w).symm
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hrew : (fun z : ℝ => σ⁻¹ * (stdGauss w * stdGauss ((z - c * w) / σ) * f w)) =
        fun z => (stdGauss w * f w) * (σ⁻¹ * stdGauss ((z - c * w) / σ)) := by ext z; ring
    dsimp only
    rw [hrew, integral_const_mul, integral_const_mul]
    have hsub : ∫ z : ℝ, stdGauss ((z - c * w) / σ) = σ := by
      have h1 := integral_sub_right_eq_self (μ := volume) (fun u : ℝ => stdGauss (u / σ)) (c * w)
      rw [h1]
      have h2 := Measure.integral_comp_div stdGauss σ
      simp only [abs_of_pos hσ_pos, smul_eq_mul, integral_stdGauss, mul_one] at h2
      exact h2
    rw [hsub, inv_mul_cancel₀ hσ_pos.ne', mul_one]
  -- Combine Steps 1, 2, 3
  refine hstep1.trans ?_
  unfold scaledMMSE
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Q.w_nonneg i)
  have hc_s2 : c * (s₂ * Q.x i) = s₁ * Q.x i := by dsimp [c]; field_simp [hs₂_pos.ne']
  have hint_g_z : Integrable (fun z : ℝ => stdGauss z * (Q.x i - g (s₂ * Q.x i + z)) ^ 2) volume := by
    refine (integrable_stdGauss.const_mul ((|Q.x i| + Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hg_cont : Continuous g := by
        refine continuous_iff_continuousAt.mpr fun y₀ => ?_
        refine continuousAt_of_dominated (bound := fun z' => Q.maxAbs * stdGauss z')
          (Eventually.of_forall fun y => (continuous_stdGauss.mul
            (hm₁_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
          (Eventually.of_forall fun y => ae_of_all _ fun z' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z')]
            have := mul_le_mul_of_nonneg_left (hm₁_bd (c * y + σ * z')) (stdGauss_nonneg z'); linarith)
          (integrable_stdGauss.const_mul Q.maxAbs)
          (ae_of_all _ fun z' => continuousAt_const.mul (hm₁_cont.continuousAt.comp
            ((continuousAt_const.mul continuousAt_id).add continuousAt_const)))
      exact (continuous_stdGauss.mul ((continuous_const.sub (hg_cont.comp (continuous_const.add continuous_id))).pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (sq_nonneg _))]
      have hsq : (Q.x i - g (s₂ * Q.x i + z)) ^ 2 ≤ (|Q.x i| + Q.maxAbs) ^ 2 := by
        have hbd_g : |Q.x i - g (s₂ * Q.x i + z)| ≤ |Q.x i| + Q.maxAbs := by
          linarith [abs_sub (Q.x i) (g (s₂ * Q.x i + z)), hg_bd (s₂ * Q.x i + z)]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_g 2
      have := mul_le_mul_of_nonneg_left hsq (stdGauss_nonneg z); linarith
  have hint_rhs : Integrable (fun z : ℝ => stdGauss z * ∫ z' : ℝ, stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2) volume := by
    refine (integrable_stdGauss.const_mul ((|Q.x i| + Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hc_int : Continuous (fun z : ℝ => ∫ z' : ℝ, stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2) := by
        refine continuous_iff_continuousAt.mpr fun z₀ => ?_
        refine continuousAt_of_dominated (bound := fun z' => (|Q.x i| + Q.maxAbs) ^ 2 * stdGauss z')
          (Eventually.of_forall fun z => (continuous_stdGauss.mul ((continuous_const.sub
            (hm₁_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).pow 2)).aestronglyMeasurable)
          (Eventually.of_forall fun z => ae_of_all _ fun z' => by
            rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z') (sq_nonneg _))]
            have hsq : (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2 ≤ (|Q.x i| + Q.maxAbs) ^ 2 := by
              have hbd_m : |Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')| ≤ |Q.x i| + Q.maxAbs := by
                linarith [abs_sub (Q.x i) (m₁ (s₁ * Q.x i + c * z + σ * z')), hm₁_bd (s₁ * Q.x i + c * z + σ * z')]
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_m 2
            have := mul_le_mul_of_nonneg_left hsq (stdGauss_nonneg z'); linarith)
          (integrable_stdGauss.const_mul _)
          (ae_of_all _ fun z' => continuousAt_const.mul ((continuousAt_const.sub
            (hm₁_cont.continuousAt.comp ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add continuousAt_const))).pow 2))
      exact (continuous_stdGauss.mul hc_int).aestronglyMeasurable
    · have hnn_in : 0 ≤ ∫ z' : ℝ, stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2 :=
        integral_nonneg fun z' => mul_nonneg (stdGauss_nonneg z') (sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) hnn_in)]
      have hin_le : ∫ z' : ℝ, stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2 ≤ (|Q.x i| + Q.maxAbs) ^ 2 := by
        have hint_in : Integrable (fun z' : ℝ => stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2) volume := by
          refine (integrable_stdGauss.const_mul ((|Q.x i| + Q.maxAbs) ^ 2)).mono' ?_ (ae_of_all _ fun z' => ?_)
          · exact (continuous_stdGauss.mul ((continuous_const.sub (hm₁_cont.comp
              (continuous_const.add (continuous_const.mul continuous_id)))).pow 2)).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z') (sq_nonneg _))]
            have hsq : (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2 ≤ (|Q.x i| + Q.maxAbs) ^ 2 := by
              have hbd_m : |Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')| ≤ |Q.x i| + Q.maxAbs := by
                linarith [abs_sub (Q.x i) (m₁ (s₁ * Q.x i + c * z + σ * z')), hm₁_bd (s₁ * Q.x i + c * z + σ * z')]
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_m 2
            have := mul_le_mul_of_nonneg_left hsq (stdGauss_nonneg z'); linarith
        calc ∫ z' : ℝ, stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2
            ≤ ∫ z' : ℝ, (|Q.x i| + Q.maxAbs) ^ 2 * stdGauss z' :=
              integral_mono hint_in (integrable_stdGauss.const_mul _) fun z' => by
                have hsq : (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2 ≤ (|Q.x i| + Q.maxAbs) ^ 2 := by
                  have hbd_m : |Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')| ≤ |Q.x i| + Q.maxAbs := by
                    linarith [abs_sub (Q.x i) (m₁ (s₁ * Q.x i + c * z + σ * z')), hm₁_bd (s₁ * Q.x i + c * z + σ * z')]
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_m 2
                have := mul_le_mul_of_nonneg_left hsq (stdGauss_nonneg z'); linarith
          _ = (|Q.x i| + Q.maxAbs) ^ 2 := by rw [integral_const_mul, integral_stdGauss, mul_one]
      have := mul_le_mul_of_nonneg_left hin_le (stdGauss_nonneg z); linarith
  calc ∫ z : ℝ, stdGauss z * (Q.x i - g (s₂ * Q.x i + z)) ^ 2
      ≤ ∫ z : ℝ, stdGauss z * ∫ z' : ℝ, stdGauss z' * (Q.x i - m₁ (s₁ * Q.x i + c * z + σ * z')) ^ 2 := by
        refine integral_mono hint_g_z hint_rhs fun z => ?_
        refine mul_le_mul_of_nonneg_left ?_ (stdGauss_nonneg z)
        have h := hjensen (Q.x i) (s₂ * Q.x i + z)
        have harg : ∀ z', c * (s₂ * Q.x i + z) + σ * z' = s₁ * Q.x i + c * z + σ * z' := fun z' => by
          rw [mul_add, hc_s2]
        simpa only [harg] using h
    _ = ∫ w : ℝ, stdGauss w * (Q.x i - m₁ (s₁ * Q.x i + w)) ^ 2 := hrot (Q.x i)

/-- Proposition 3(1): `γ ↦ I(√γ X; √γ X + Z)` is concave on `(0, ∞)`, yielding the concave-chord
lower bound on `[A_lo, A_hi]`. -/
theorem concave_chord_lower_bound (Q : DiscreteLaw) :
    ConcaveOn ℝ (Set.Ioi 0) (fun γ => scaledMI Q (Real.sqrt γ)) ∧
    ∀ {A_lo A_hi L_lo L_hi A : ℝ}, 0 < A_lo → A_lo < A_hi →
      L_lo ≤ scaledMI Q A_lo → L_hi ≤ scaledMI Q A_hi →
      A ∈ Set.Icc A_lo A_hi →
      L_lo + (L_hi - L_lo) / (A_hi ^ 2 - A_lo ^ 2) * (A ^ 2 - A_lo ^ 2) ≤ scaledMI Q A := by
  have hd : ∀ γ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u => scaledMI Q (Real.sqrt u)) ((1 / 2 : ℝ) * scaledMMSE Q (Real.sqrt γ)) γ := fun γ hγ => by
    have hγ0 : 0 < γ := Set.mem_Ioi.mp hγ
    have hsq_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    have h1 := hasDerivAt_scaledMI Q hsq_pos
    have h2 := Real.hasDerivAt_sqrt hγ0.ne'
    have hcomp := h1.comp γ h2
    refine hcomp.congr_deriv ?_
    field_simp [hsq_pos.ne']
  have hanti : AntitoneOn (deriv (fun u => scaledMI Q (Real.sqrt u))) (Set.Ioi 0) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hle
    rw [(hd γ₁ hγ₁).deriv, (hd γ₂ hγ₂).deriv]
    have h1 := scaledMMSE_antitone Q (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr hγ₁))
      (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr hγ₂)) (Real.sqrt_le_sqrt hle)
    linarith
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun γ => scaledMI Q (Real.sqrt γ)) := by
    let f : ℝ → ℝ := fun γ => scaledMI Q (Real.sqrt γ)
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hlt_case : ∀ u v : ℝ, 0 < u → 0 < v → u < v →
        ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
        α * f u + β * f v ≤ f (α * u + β * v) := by
      intro u v hu hv huv α β hα hβ hαβ
      rcases eq_or_lt_of_le hα with rfl | hα0
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp
      rcases eq_or_lt_of_le hβ with rfl | hβ0
      · have hα1 : α = 1 := by linarith
        subst hα1; simp
      let m := α * u + β * v
      have hm1 : m - u = β * (v - u) := by dsimp [m]; nlinarith
      have hm2 : v - m = α * (v - u) := by dsimp [m]; nlinarith
      have hum : u < m := by nlinarith [mul_pos hβ0 (sub_pos.mpr huv)]
      have hmv : m < v := by nlinarith [mul_pos hα0 (sub_pos.mpr huv)]
      obtain ⟨ξ₁, hξ₁, h1⟩ := exists_deriv_eq_slope f hum
        (fun z hz => (hd z (Set.mem_Ioi.mpr (lt_of_lt_of_le hu hz.1))).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (Set.mem_Ioi.mpr (lt_trans hu hz.1))).differentiableAt.differentiableWithinAt)
      obtain ⟨ξ₂, hξ₂, h2⟩ := exists_deriv_eq_slope f hmv
        (fun z hz => (hd z (Set.mem_Ioi.mpr (lt_of_lt_of_le (lt_trans hu hum) hz.1))).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (Set.mem_Ioi.mpr (lt_trans (lt_trans hu hum) hz.1))).differentiableAt.differentiableWithinAt)
      have hle_d : deriv f ξ₂ ≤ deriv f ξ₁ :=
        hanti (Set.mem_Ioi.mpr (lt_trans hu hξ₁.1))
          (Set.mem_Ioi.mpr (lt_trans (lt_trans hu hum) hξ₂.1)) (lt_trans hξ₁.2 hξ₂.1).le
      rw [h1, h2, hm1, hm2, div_le_div_iff₀ (mul_pos hα0 (sub_pos.mpr huv)) (mul_pos hβ0 (sub_pos.mpr huv))] at hle_d
      have hvu : 0 < v - u := sub_pos.mpr huv
      have hcancel : (f v - f m) * β ≤ (f m - f u) * α :=
        le_of_mul_le_mul_right (by linarith :
          (f v - f m) * β * (v - u) ≤ (f m - f u) * α * (v - u)) hvu
      have hle_m : α * f u + β * f v ≤ (α + β) * f m := by linarith
      rw [hαβ, one_mul] at hle_m; exact hle_m
    simp only [smul_eq_mul]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hlt_case x y hx hy hxy a b ha hb hab
    · have h1 : a * x + b * x = (a + b) * x := by ring
      have h2 : a * f x + b * f x = (a + b) * f x := by ring
      rw [h1, h2, hab, one_mul, one_mul]
    · have := hlt_case y x hy hx hyx b a hb ha (by linarith)
      rw [add_comm (b * y), add_comm (b * f y)] at this
      exact this
  refine ⟨hconc, fun {A_lo A_hi L_lo L_hi A} hlo hlt hL_lo hL_hi hA => ?_⟩
  have hden : 0 < A_hi ^ 2 - A_lo ^ 2 := by nlinarith
  let lam := (A ^ 2 - A_lo ^ 2) / (A_hi ^ 2 - A_lo ^ 2)
  have hlam0 : 0 ≤ lam := div_nonneg (by nlinarith [hA.1]) hden.le
  have hlam1 : lam ≤ 1 := by
    have hA2 : A ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ (le_trans hlo.le hA.1) hA.2 2
    exact (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - lam) * A_lo ^ 2 + lam * A_hi ^ 2 = A ^ 2 := by
    dsimp [lam]; field_simp [hden.ne']; ring
  have hc := hconc.2 (Set.mem_Ioi.mpr (sq_pos_of_pos hlo))
    (Set.mem_Ioi.mpr (sq_pos_of_pos (lt_trans hlo hlt))) (sub_nonneg.mpr hlam1) hlam0 (by ring)
  simp only [smul_eq_mul] at hc
  rw [hcomb, Real.sqrt_sq hlo.le, Real.sqrt_sq (lt_trans hlo hlt).le, Real.sqrt_sq (le_trans hlo.le hA.1)] at hc
  have hchord : L_lo + (L_hi - L_lo) / (A_hi ^ 2 - A_lo ^ 2) * (A ^ 2 - A_lo ^ 2) =
      (1 - lam) * L_lo + lam * L_hi := by dsimp [lam]; field_simp [hden.ne']; ring
  rw [hchord]
  nlinarith

/-! ### Part 2 & Part 3: Quadratic Taylor upper bound, Weighted Dual Box Bound, Endpoint Reduction -/

/-- Quadratic Taylor upper bound from `f'' ≤ 1`: `i_Q(x) ≤ i_Q(x₀) + i_Q'(x₀) (x - x₀) + (1/2) (x - x₀)^2`. -/
lemma infoDensity_quadratic_upper (Q : DiscreteLaw) (x₀ x : ℝ) :
    Q.infoDensity x ≤ Q.infoDensity x₀ + deriv Q.infoDensity x₀ * (x - x₀) + (x - x₀) ^ 2 / 2 := by
  let h : ℝ → ℝ := fun u => Q.infoDensity u - u ^ 2 / 2
  have hh_d : ∀ u : ℝ, HasDerivAt h (deriv Q.infoDensity u - u) u := fun u => by
    have h1 := Q.hasDerivAt_infoDensity u
    rw [← h1.deriv] at h1
    have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
    exact h1.sub h2
  have hh_d2 : ∀ u : ℝ, HasDerivAt (deriv h) (deriv (deriv Q.infoDensity) u - 1) u := fun u => by
    have heq : deriv h = fun v => deriv Q.infoDensity v - v := funext fun v => (hh_d v).deriv
    rw [heq]
    have h1 := Q.hasDerivAt_deriv_infoDensity u
    rw [← h1.deriv] at h1
    exact h1.sub (hasDerivAt_id' u)
  have hh'_anti : Antitone (deriv h) := antitone_of_deriv_nonpos (fun u => (hh_d2 u).differentiableAt) fun u => by
    rw [(hh_d2 u).deriv]; linarith [Q.deriv2_infoDensity_le_one u]
  have hbound : h x ≤ h x₀ + deriv h x₀ * (x - x₀) := by
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope h hlt
        (fun u _ => (hh_d u).continuousAt.continuousWithinAt)
        (fun u _ => (hh_d u).differentiableAt.differentiableWithinAt)
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      have h1 : deriv h x₀ ≤ deriv h ξ := hh'_anti hξ.2.le
      nlinarith
    · simp
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope h hgt
        (fun u _ => (hh_d u).continuousAt.continuousWithinAt)
        (fun u _ => (hh_d u).differentiableAt.differentiableWithinAt)
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
      have h1 : deriv h ξ ≤ deriv h x₀ := hh'_anti hξ.1.le
      nlinarith
  rw [(hh_d x₀).deriv] at hbound
  dsimp only [h] at hbound
  nlinarith

/-- The dual box quadratic `Q_α(δ)` from Proposition 3(2). -/
noncomputable def dualBoxQuad (Q : DiscreteLaw) (a₀ w A_c A_lo L_lo κ α δ : ℝ) : ℝ :=
  let U_a := Q.infoDensity a₀ + |deriv Q.infoDensity a₀| * w + w ^ 2 / 2
  α * U_a + (1 - α) * (Q.infoDensity A_c + deriv Q.infoDensity A_c * δ + δ ^ 2 / 2) -
    (L_lo + κ * ((A_c + δ) ^ 2 - A_lo ^ 2))

/-- Proposition 3(2): Weighted dual box bound for symmetric four-level inputs. -/
theorem weighted_dual_box_bound
    (Q : DiscreteLaw) (hQ_symm : Q.IsSymmetric)
    (Q_ref : DiscreteLaw)
    {A_lo A_hi L_lo L_hi a₀ w α_L α_U a A α : ℝ}
    (hlo : 0 < A_lo) (hlt : A_lo < A_hi)
    (hL_lo : L_lo ≤ scaledMI Q_ref A_lo) (hL_hi : L_hi ≤ scaledMI Q_ref A_hi)
    (hw : 0 ≤ w) (ha : a ∈ Set.Icc (a₀ - w) (a₀ + w))
    (hA : A ∈ Set.Icc A_lo A_hi)
    (hα_bounds : 0 ≤ α_L ∧ α_L ≤ α ∧ α ≤ α_U ∧ α_U ≤ 1) :
    let A_c := (A_lo + A_hi) / 2
    let κ := (L_hi - L_lo) / (A_hi ^ 2 - A_lo ^ 2)
    let δ := A - A_c
    (DiscreteLaw.fourLevelLaw A a α (le_trans hα_bounds.1 hα_bounds.2.1)
        (le_trans hα_bounds.2.2.1 hα_bounds.2.2.2)).mutualInfo - scaledMI Q_ref A ≤
      max (dualBoxQuad Q a₀ w A_c A_lo L_lo κ α_L δ) (dualBoxQuad Q a₀ w A_c A_lo L_lo κ α_U δ) := by
  intro A_c κ δ
  have hα0 : 0 ≤ α := le_trans hα_bounds.1 hα_bounds.2.1
  have hα1 : α ≤ 1 := le_trans hα_bounds.2.2.1 hα_bounds.2.2.2
  -- Step 1: Topsøe duality `I(P) ≤ α i_Q(a) + (1 - α) i_Q(A)`
  have htop : (DiscreteLaw.fourLevelLaw A a α hα0 hα1).mutualInfo ≤
      α * Q.infoDensity a + (1 - α) * Q.infoDensity A := by
    have hT := (DiscreteLaw.fourLevelLaw A a α hα0 hα1).topsoe_le Q
    have heven := DiscreteLaw.infoDensity_even_of_symm hQ_symm
    have hsum : ∑ i, (DiscreteLaw.fourLevelLaw A a α hα0 hα1).w i *
        Q.infoDensity ((DiscreteLaw.fourLevelLaw A a α hα0 hα1).x i) =
        α * Q.infoDensity a + (1 - α) * Q.infoDensity A := by
      change ∑ i : Fin 4, (![(1 - α) / 2, α / 2, α / 2, (1 - α) / 2] : Fin 4 → ℝ) i *
          Q.infoDensity ((![-A, -a, a, A] : Fin 4 → ℝ) i) = _
      simp [Fin.sum_univ_four, heven A, heven a]; ring
    linarith
  -- Step 2: Quadratic upper bounds on `i_Q(a)` and `i_Q(A)`
  have hia : Q.infoDensity a ≤ Q.infoDensity a₀ + |deriv Q.infoDensity a₀| * w + w ^ 2 / 2 := by
    have hq := infoDensity_quadratic_upper Q a₀ a
    have habs : |a - a₀| ≤ w := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h1 : deriv Q.infoDensity a₀ * (a - a₀) ≤ |deriv Q.infoDensity a₀| * w := by
      calc deriv Q.infoDensity a₀ * (a - a₀) ≤ |deriv Q.infoDensity a₀ * (a - a₀)| := le_abs_self _
        _ = |deriv Q.infoDensity a₀| * |a - a₀| := abs_mul _ _
        _ ≤ |deriv Q.infoDensity a₀| * w := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have h2 : (a - a₀) ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hiA : Q.infoDensity A ≤ Q.infoDensity A_c + deriv Q.infoDensity A_c * δ + δ ^ 2 / 2 := by
    simpa [δ] using infoDensity_quadratic_upper Q A_c A
  -- Step 3: Concave-chord lower bound on `scaledMI Q_ref A`
  have hL := (concave_chord_lower_bound Q_ref).2 hlo hlt hL_lo hL_hi hA
  have hA_eq : A_c + δ = A := by dsimp [δ]; ring
  have hle_α : (DiscreteLaw.fourLevelLaw A a α hα0 hα1).mutualInfo - scaledMI Q_ref A ≤
      dualBoxQuad Q a₀ w A_c A_lo L_lo κ α δ := by
    unfold dualBoxQuad; rw [hA_eq]
    have h1 := mul_le_mul_of_nonneg_left hia hα0
    have h2 := mul_le_mul_of_nonneg_left hiA (sub_nonneg.mpr hα1)
    linarith
  -- Step 4: `α ↦ dualBoxQuad ... α δ` is affine, so maximized at endpoints `{α_L, α_U}`
  refine hle_α.trans ?_
  unfold dualBoxQuad
  rcases le_or_gt (Q.infoDensity a₀ + |deriv Q.infoDensity a₀| * w + w ^ 2 / 2)
      (Q.infoDensity A_c + deriv Q.infoDensity A_c * δ + δ ^ 2 / 2) with hcmp | hcmp
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith [hα_bounds.2.1]
  · refine le_trans ?_ (le_max_right _ _)
    nlinarith [hα_bounds.2.2.1]

/-- Proposition 3(3): Endpoint reduction in `δ ∈ [-W, W]`. -/
theorem dual_box_endpoint_reduction
    (Q : DiscreteLaw) {A_lo A_hi L_lo L_hi a₀ w α δ : ℝ}
    (hlo : 0 < A_lo) (hlt : A_lo < A_hi) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : δ ∈ Set.Icc (-(A_hi - A_lo) / 2) ((A_hi - A_lo) / 2)) :
    let A_c := (A_lo + A_hi) / 2
    let W := (A_hi - A_lo) / 2
    let κ := (L_hi - L_lo) / (A_hi ^ 2 - A_lo ^ 2)
    (2 * κ ≤ 1 - α →
      dualBoxQuad Q a₀ w A_c A_lo L_lo κ α δ ≤
        max (dualBoxQuad Q a₀ w A_c A_lo L_lo κ α (-W)) (dualBoxQuad Q a₀ w A_c A_lo L_lo κ α W)) ∧
    (0 ≤ κ →
      let U_a := Q.infoDensity a₀ + |deriv Q.infoDensity a₀| * w + w ^ 2 / 2
      let Q_tan := fun d => α * U_a + (1 - α) * (Q.infoDensity A_c + deriv Q.infoDensity A_c * d + d ^ 2 / 2) -
        (L_lo + 2 * κ * A_lo * (d + W))
      dualBoxQuad Q a₀ w A_c A_lo L_lo κ α δ ≤ Q_tan δ ∧
        Q_tan δ ≤ max (Q_tan (-W)) (Q_tan W)) := by
  intro A_c W κ
  have hW : 0 < W := by dsimp [W]; linarith
  have hquad_end : ∀ (c₂ c₁ c₀ : ℝ), 0 ≤ c₂ →
      c₂ * δ ^ 2 + c₁ * δ + c₀ ≤ max (c₂ * (-W) ^ 2 + c₁ * (-W) + c₀) (c₂ * W ^ 2 + c₁ * W + c₀) := by
    intro c₂ c₁ c₀ hc₂
    have hδ_lo : -W ≤ δ := by dsimp [W]; linarith [hδ.1]
    have hδ_hi : δ ≤ W := by dsimp [W]; linarith [hδ.2]
    have hδ_sq : δ ^ 2 ≤ W ^ 2 := by
      have habs : |δ| ≤ W := abs_le.mpr ⟨hδ_lo, hδ_hi⟩
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rcases le_or_gt 0 c₁ with hc₁ | hc₁
    · refine le_trans ?_ (le_max_right _ _); nlinarith [hδ_hi]
    · refine le_trans ?_ (le_max_left _ _); nlinarith [hδ_lo]
  constructor
  · intro hconv
    unfold dualBoxQuad
    have hrew : ∀ d : ℝ,
        α * (Q.infoDensity a₀ + |deriv Q.infoDensity a₀| * w + w ^ 2 / 2) +
          (1 - α) * (Q.infoDensity A_c + deriv Q.infoDensity A_c * d + d ^ 2 / 2) -
          (L_lo + κ * ((A_c + d) ^ 2 - A_lo ^ 2)) =
        ((1 - α) / 2 - κ) * d ^ 2 + ((1 - α) * deriv Q.infoDensity A_c - 2 * κ * A_c) * d +
          (α * (Q.infoDensity a₀ + |deriv Q.infoDensity a₀| * w + w ^ 2 / 2) +
            (1 - α) * Q.infoDensity A_c - L_lo - κ * (A_c ^ 2 - A_lo ^ 2)) := fun d => by ring
    rw [hrew δ, hrew (-W), hrew W]
    exact hquad_end _ _ _ (by linarith)
  · intro hκ
    intro U_a Q_tan
    constructor
    · unfold dualBoxQuad
      dsimp only [Q_tan, U_a]
      have hAcW : A_c - W = A_lo := by dsimp [A_c, W]; ring
      have hsq : 2 * A_lo * (δ + W) ≤ (A_c + δ) ^ 2 - A_lo ^ 2 := by
        have h1 : A_c + δ = A_lo + (δ + W) := by linarith
        rw [h1]; nlinarith [sq_nonneg (δ + W)]
      nlinarith
    · have hrew : ∀ d : ℝ, Q_tan d =
          ((1 - α) / 2) * d ^ 2 + ((1 - α) * deriv Q.infoDensity A_c - 2 * κ * A_lo) * d +
            (α * U_a + (1 - α) * Q.infoDensity A_c - L_lo - 2 * κ * A_lo * W) := fun d => by
        dsimp only [Q_tan]; ring
      rw [hrew δ, hrew (-W), hrew W]
      exact hquad_end _ _ _ (by linarith)

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
