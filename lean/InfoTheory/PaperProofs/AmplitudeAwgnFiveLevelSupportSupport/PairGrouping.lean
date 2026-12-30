import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Structure

/-!
# Theorem 5 (Part 1): Analytic Pair-Grouping Four-Level Upper Bound (`thm:pair-grouping`)

Formalizes Part 1 of Theorem 5 in `main.tex`:
- `exp_binaryCap_strictConcave`: `t ↦ exp (B(t))` is strictly concave on `[√2, ∞)`, where
  `B(t) = I(B_t)` is the binary antipodal capacity at half-spacing `t`.
- `pair_grouping_bound`: For any `U > 0`, any `r₀ ∈ [√2, U / 3]`, and any (not necessarily
  symmetric) discrete law `P` on `[-U, U]` with `P.n ≤ 4`,
  `I(P) ≤ max (log (2 + exp (B(r₀)))) (log 2 + B((U - r₀) / 2))`.
-/

open scoped BigOperators Real
open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-- Binary antipodal mutual information `B(t) = I(B_t)` at half-spacing `t`. -/
noncomputable def binaryCap (t : ℝ) : ℝ := (DiscreteLaw.binaryLaw t).mutualInfo

lemma binaryCap_eq (t : ℝ) :
    binaryCap t = t ^ 2 - ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (t ^ 2 + t * z)) := by
  unfold binaryCap DiscreteLaw.mutualInfo
  have heven := DiscreteLaw.infoDensity_even_of_symm (P := DiscreteLaw.binaryLaw t)
    (fun i => by fin_cases i <;> simp [DiscreteLaw.binaryLaw])
  have hsum : ∑ i, (DiscreteLaw.binaryLaw t).w i * (DiscreteLaw.binaryLaw t).infoDensity ((DiscreteLaw.binaryLaw t).x i) =
      (DiscreteLaw.binaryLaw t).infoDensity t := by
    change ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
        (DiscreteLaw.binaryLaw t).infoDensity ((![-t, t] : Fin 2 → ℝ) i) = _
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, heven t]
    ring
  rw [hsum]
  unfold DiscreteLaw.infoDensity
  have hM : ∀ y : ℝ, (DiscreteLaw.binaryLaw t).MFun y = Real.exp (-(t ^ 2 / 2)) * Real.cosh (t * y) := by
    intro y
    unfold DiscreteLaw.MFun DiscreteLaw.binaryLaw
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_sq]
    rw [Real.cosh_eq, sub_eq_add_neg (-t * y), sub_eq_add_neg (t * y), Real.exp_add, Real.exp_add, neg_mul]
    ring
  have hlog : ∀ z : ℝ, stdGauss z * Real.log ((DiscreteLaw.binaryLaw t).MFun (t + z)) =
      -(t ^ 2 / 2) * stdGauss z + stdGauss z * Real.log (Real.cosh (t ^ 2 + t * z)) := by
    intro z
    rw [hM (t + z), Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
    have : t * (t + z) = t ^ 2 + t * z := by ring
    rw [this]; ring
  simp_rw [hlog]
  have hint2 : Integrable (fun z : ℝ => stdGauss z * Real.log (Real.cosh (t ^ 2 + t * z))) volume := by
    have hrew : (fun z : ℝ => stdGauss z * Real.log (Real.cosh (t ^ 2 + t * z))) =
        fun z => stdGauss z * Real.log ((DiscreteLaw.binaryLaw t).MFun (t + z)) + (t ^ 2 / 2) * stdGauss z := by
      ext z; linarith [hlog z]
    rw [hrew]
    exact integrable_add_fun ((DiscreteLaw.binaryLaw t).integrable_stdGauss_mul_log_MFun t)
      (integrable_stdGauss.const_mul _)
  rw [integral_add (integrable_stdGauss.const_mul _) hint2, integral_const_mul, integral_stdGauss]
  ring

lemma binaryCap_nonneg (t : ℝ) : 0 ≤ binaryCap t := by
  unfold binaryCap DiscreteLaw.mutualInfo
  refine Finset.sum_nonneg fun i _ => mul_nonneg ((DiscreteLaw.binaryLaw t).w_nonneg i) ?_
  rw [DiscreteLaw.infoDensity_eq_kl]
  let Q := DiscreteLaw.binaryLaw t
  have hpt : ∀ y : ℝ, stdGauss (y - Q.x i) - Q.outPdf y ≤
      stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y) := fun y => by
    have hkl := InformationTheory.klFun_nonneg (div_nonneg (stdGauss_pos (y - Q.x i)).le (Q.outPdf_pos y).le)
    have hmul := mul_nonneg (Q.outPdf_pos y).le hkl
    unfold InformationTheory.klFun at hmul
    have hQne : Q.outPdf y ≠ 0 := (Q.outPdf_pos y).ne'
    have hid : Q.outPdf y * (stdGauss (y - Q.x i) / Q.outPdf y * Real.log (stdGauss (y - Q.x i) / Q.outPdf y) +
        1 - stdGauss (y - Q.x i) / Q.outPdf y) =
        stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y) + Q.outPdf y - stdGauss (y - Q.x i) := by
      field_simp [hQne]
    linarith
  have hint1 : Integrable (fun y : ℝ => stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y)) volume := by
    have hrew : (fun y : ℝ => stdGauss (y - Q.x i) * Real.log (stdGauss (y - Q.x i) / Q.outPdf y)) =
        fun y => Q.x i * ((y - Q.x i) * stdGauss (y - Q.x i)) + (Q.x i ^ 2 / 2) * stdGauss (y - Q.x i) -
          stdGauss (y - Q.x i) * Real.log (Q.MFun y) := by
      ext y; unfold DiscreteLaw.outPdf
      rw [Real.log_div (stdGauss_pos _).ne' (mul_pos (stdGauss_pos y) (Q.MFun_pos y)).ne',
        Real.log_mul (stdGauss_pos y).ne' (Q.MFun_pos y).ne', log_stdGauss, log_stdGauss]; ring
    rw [hrew]
    exact (((integrable_mul_stdGauss.comp_sub_right _).const_mul _).add
      ((integrable_stdGauss.comp_sub_right _).const_mul _)).sub (Q.integrable_stdGauss_sub_mul_log_MFun _)
  have hint0 : Integrable (fun y : ℝ => stdGauss (y - Q.x i) - Q.outPdf y) volume :=
    (integrable_stdGauss.comp_sub_right (Q.x i)).sub Q.integrable_outPdf
  have hle := integral_mono hint0 hint1 hpt
  rw [integral_sub (integrable_stdGauss.comp_sub_right (Q.x i)) Q.integrable_outPdf,
    integral_sub_right_eq_self, integral_stdGauss, Q.integral_outPdf, sub_self] at hle
  exact hle

/-- I--MMSE derivative for the binary antipodal law: `B'(t) = t * m(t)` for `t ≥ 0`. -/
theorem hasDerivAt_binaryCap {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt binaryCap (t * binaryMMSE (t ^ 2)) t := by
  have heq : binaryCap = fun s => s ^ 2 - ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (s ^ 2 + s * z)) :=
    funext binaryCap_eq
  rw [heq]
  have hlogcosh_le : ∀ u : ℝ, |Real.log (Real.cosh u)| ≤ |u| := fun u => by
    rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh u))]
    have hle : Real.cosh u ≤ Real.exp |u| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u)]
    have := Real.log_le_log (Real.cosh_pos u) hle; rwa [Real.log_exp] at this
  have htanh_le : ∀ u : ℝ, |Real.tanh u| ≤ 1 := fun u => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u), div_le_one (Real.cosh_pos u)]
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hint_F : ∀ s : ℝ, Integrable (fun z : ℝ => stdGauss z * Real.log (Real.cosh (s ^ 2 + s * z))) volume := fun s => by
    refine (integrable_add_fun (integrable_stdGauss.const_mul (s ^ 2))
      ((integrable_abs_pow_mul_stdGauss 1).const_mul |s|)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_stdGauss.mul ((Real.continuous_cosh.comp
        (continuous_const.add (continuous_const.mul continuous_id))).log
        (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
      have h1 := (hlogcosh_le (s ^ 2 + s * z)).trans (abs_add_le (s ^ 2) (s * z))
      rw [abs_of_nonneg (sq_nonneg s), abs_mul] at h1
      have := mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg z)
      linarith
  have hint_F' : Integrable (fun z : ℝ => stdGauss z * (Real.tanh (t ^ 2 + t * z) * (2 * t + z))) volume := by
    refine (integrable_add_fun (integrable_stdGauss.const_mul (2 * |t|))
      (integrable_abs_pow_mul_stdGauss 1)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_stdGauss.mul ((continuous_tanh'.comp
        (continuous_const.add (continuous_const.mul continuous_id))).mul
        (continuous_const.add continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
      have h1 := htanh_le (t ^ 2 + t * z)
      have h2 : |2 * t + z| ≤ 2 * |t| + |z| := by
        calc |2 * t + z| ≤ |2 * t| + |z| := abs_add_le _ _
          _ = 2 * |t| + |z| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have h3 : |Real.tanh (t ^ 2 + t * z)| * |2 * t + z| ≤ 2 * |t| + |z| := by
        calc |Real.tanh (t ^ 2 + t * z)| * |2 * t + z| ≤ 1 * |2 * t + z| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |2 * t + z| := one_mul _
          _ ≤ 2 * |t| + |z| := h2
      have := mul_le_mul_of_nonneg_left h3 (stdGauss_nonneg z)
      linarith
  let M := 2 * (|t| + 1)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => stdGauss z * Real.log (Real.cosh (s ^ 2 + s * z)))
    (F' := fun s z => stdGauss z * (Real.tanh (s ^ 2 + s * z) * (2 * s + z)))
    (x₀ := t) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (bound := fun z => M * stdGauss z + |z| ^ 1 * stdGauss z)
    (Eventually.of_forall fun s => (hint_F s).aestronglyMeasurable)
    (hint_F t) hint_F'.aestronglyMeasurable
    (ae_of_all _ fun z s hs => by
      have hsM : |s| ≤ |t| + 1 := by
        have hdist : |s - t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
        have := abs_add_le (s - t) t; simp only [sub_add_cancel] at this; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
      have h1 := htanh_le (s ^ 2 + s * z)
      have h2 : |2 * s + z| ≤ M + |z| := by
        calc |2 * s + z| ≤ |2 * s| + |z| := abs_add_le _ _
          _ = 2 * |s| + |z| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ M + |z| := by dsimp [M]; linarith
      have h3 : |Real.tanh (s ^ 2 + s * z)| * |2 * s + z| ≤ M + |z| := by
        calc |Real.tanh (s ^ 2 + s * z)| * |2 * s + z| ≤ 1 * |2 * s + z| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |2 * s + z| := one_mul _
          _ ≤ M + |z| := h2
      have := mul_le_mul_of_nonneg_left h3 (stdGauss_nonneg z)
      linarith)
    (integrable_add_fun (integrable_stdGauss.const_mul M) (integrable_abs_pow_mul_stdGauss 1))
    (ae_of_all _ fun z s _ => by
      have harg : HasDerivAt (fun u => u ^ 2 + u * z) (2 * s + z) s := by
        convert (hasDerivAt_pow 2 s).add ((hasDerivAt_id' s).mul_const z) using 1; ring
      have hcosh : HasDerivAt (fun u => Real.cosh (u ^ 2 + u * z))
          (Real.sinh (s ^ 2 + s * z) * (2 * s + z)) s :=
        HasDerivAt.comp s (Real.hasDerivAt_cosh _) harg
      have hlog : HasDerivAt (fun u => Real.log (Real.cosh (u ^ 2 + u * z)))
          (Real.tanh (s ^ 2 + s * z) * (2 * s + z)) s := by
        have := hcosh.log (Real.cosh_pos _).ne'
        convert this using 1; rw [Real.tanh_eq_sinh_div_cosh]; ring
      exact hlog.const_mul (stdGauss z))
  have hcomb := (hasDerivAt_pow 2 t).sub hdiff.2
  convert hcomb using 1
  -- Evaluate `∫ stdGauss z * (tanh(t^2 + t z) * (2 t + z)) = 2 t (1 - m(t)) + t m(t)`
  have ⟨hsech_id, htanh_id⟩ := binary_sech_tanh_identities (sq_nonneg t)
  rw [Real.sqrt_sq ht] at hsech_id htanh_id
  have h_ibp := gaussian_ibp_tanh t (t ^ 2)
  have hint_t1 : Integrable (fun z : ℝ => (2 * t) * (stdGauss z * Real.tanh (t ^ 2 + t * z))) volume := by
    refine (integrable_stdGauss.const_mul (2 * |t|)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_const.mul (continuous_stdGauss.mul (continuous_tanh'.comp
        (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (stdGauss_pos z)]
      have h1 := mul_le_mul_of_nonneg_left (htanh_le (t ^ 2 + t * z)) (stdGauss_nonneg z)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * |t|)
      linarith
  have hint_t2 : Integrable (fun z : ℝ => z * stdGauss z * Real.tanh (t ^ 2 + t * z)) volume := by
    refine (integrable_abs_pow_mul_stdGauss 1).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((continuous_id.mul continuous_stdGauss).mul (continuous_tanh'.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
      have h1 := mul_le_mul_of_nonneg_left (htanh_le (t ^ 2 + t * z)) (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))
      linarith
  have hrew : (fun z : ℝ => stdGauss z * (Real.tanh (t ^ 2 + t * z) * (2 * t + z))) =
      fun z => (2 * t) * (stdGauss z * Real.tanh (t ^ 2 + t * z)) +
        z * stdGauss z * Real.tanh (t ^ 2 + t * z) := by ext z; ring
  rw [hrew, integral_add hint_t1 hint_t2, integral_const_mul, htanh_id]
  have harg1 : (fun z : ℝ => z * stdGauss z * Real.tanh (t ^ 2 + t * z)) =
      fun z => z * stdGauss z * Real.tanh (t * z + t ^ 2) := by ext z; ring_nf
  rw [harg1, h_ibp]
  have harg2 : (fun z : ℝ => stdGauss z * (Real.cosh (t * z + t ^ 2))⁻¹ ^ 2) =
      fun z => stdGauss z * (Real.cosh (t ^ 2 + t * z))⁻¹ ^ 2 := by ext z; ring_nf
  rw [harg2, hsech_id]
  ring

/-- `m(t) = binaryMMSE (t^2)` satisfies `m'(t) < -t * m(t)` for `t > 0`. -/
lemma hasDerivAt_binaryMMSE_sq_lt {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, HasDerivAt (fun s => binaryMMSE (s ^ 2)) d t ∧ d < -t * binaryMMSE (t ^ 2) := by
  have heq : ∀ s ≥ 0, binaryMMSE (s ^ 2) = Real.exp (-(s ^ 2) / 2) * ∫ y : ℝ, stdGauss y * (Real.cosh (s * y))⁻¹ := by
    intro s hs; unfold binaryMMSE; rw [Real.sqrt_sq hs]
  have htanh_le : ∀ u : ℝ, |Real.tanh u| ≤ 1 := fun u => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u), div_le_one (Real.cosh_pos u)]
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hint_F' : Integrable (fun y : ℝ => stdGauss y * (-(Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y))) volume := by
    refine (integrable_abs_pow_mul_stdGauss 1).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (continuous_stdGauss.mul (((continuous_tanh'.comp (continuous_const.mul continuous_id)).mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          (fun _ => (Real.cosh_pos _).ne'))).mul continuous_id).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (stdGauss_pos y),
        abs_of_pos (inv_pos.mpr (Real.cosh_pos _)), pow_one]
      have h1 : |Real.tanh (t * y)| ≤ 1 := htanh_le _
      have h2 : (Real.cosh (t * y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      have h3 : |Real.tanh (t * y)| * (Real.cosh (t * y))⁻¹ ≤ 1 := by
        calc |Real.tanh (t * y)| * (Real.cosh (t * y))⁻¹ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (inv_nonneg.mpr (Real.cosh_pos _).le) zero_le_one
          _ = 1 := one_mul _
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg y)
      have h5 := mul_le_mul_of_nonneg_left h4 (stdGauss_nonneg y)
      linarith
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => stdGauss y * (Real.cosh (s * y))⁻¹)
    (F' := fun s y => stdGauss y * (-(Real.tanh (s * y) * (Real.cosh (s * y))⁻¹ * y)))
    (x₀ := t) (s := Set.Ioo (t / 2) (3 * t / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
    (bound := fun y => |y| ^ 1 * stdGauss y)
    (Eventually.of_forall fun s => (integrable_stdGauss_sech s).aestronglyMeasurable)
    (integrable_stdGauss_sech t) hint_F'.aestronglyMeasurable
    (ae_of_all _ fun y s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (stdGauss_pos y),
        abs_of_pos (inv_pos.mpr (Real.cosh_pos _)), pow_one]
      have h1 : |Real.tanh (s * y)| ≤ 1 := htanh_le _
      have h2 : (Real.cosh (s * y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      have h3 : |Real.tanh (s * y)| * (Real.cosh (s * y))⁻¹ ≤ 1 := by
        calc |Real.tanh (s * y)| * (Real.cosh (s * y))⁻¹ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (inv_nonneg.mpr (Real.cosh_pos _).le) zero_le_one
          _ = 1 := one_mul _
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg y)
      have h5 := mul_le_mul_of_nonneg_left h4 (stdGauss_nonneg y)
      linarith)
    (integrable_abs_pow_mul_stdGauss 1)
    (ae_of_all _ fun y s _ => by
      have h1 : HasDerivAt (fun u : ℝ => u * y) y s := by simpa using (hasDerivAt_id' s).mul_const y
      have h2 : HasDerivAt (fun u : ℝ => Real.cosh (u * y)) (Real.sinh (s * y) * y) s :=
        (Real.hasDerivAt_cosh _).comp s h1
      have h3 : HasDerivAt (fun u : ℝ => (Real.cosh (u * y))⁻¹)
          (-(Real.sinh (s * y) * y) / Real.cosh (s * y) ^ 2) s := h2.inv (Real.cosh_pos _).ne'
      have h4 : HasDerivAt (fun u : ℝ => (Real.cosh (u * y))⁻¹)
          (-(Real.tanh (s * y) * (Real.cosh (s * y))⁻¹ * y)) s := by
        convert h3 using 1
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (s * y)).ne']
      exact h4.const_mul (stdGauss y))
  have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) (-t * Real.exp (-(t ^ 2) / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
    convert h1.exp using 1; ring
  have hprod := hexp_d.mul hdiff.2
  have hprod_eq : HasDerivAt (fun s => binaryMMSE (s ^ 2))
      ((-t * Real.exp (-(t ^ 2) / 2)) * (∫ y : ℝ, stdGauss y * (Real.cosh (t * y))⁻¹) +
        Real.exp (-(t ^ 2) / 2) * (∫ y : ℝ, stdGauss y * (-(Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)))) t := by
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact heq s (le_of_lt hs)
  refine ⟨_, hprod_eq, ?_⟩
  rw [heq t ht.le]
  -- Show `∫ stdGauss y * (tanh(t*y) * sech(t*y) * y) > 0`
  have hpos_int : 0 < ∫ y : ℝ, stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y) := by
    have hnn : ∀ y : ℝ, 0 ≤ stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y) := fun y => by
      refine mul_nonneg (stdGauss_nonneg y) ?_
      have hsign : 0 ≤ Real.tanh (t * y) * y := by
        rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div]
        refine div_nonneg ?_ (Real.cosh_pos _).le
        rcases le_or_gt 0 y with hy | hy
        · exact mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.le hy)) hy
        · exact mul_nonneg_of_nonpos_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hy.le)) hy.le
      have hrew : Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y = (Real.tanh (t * y) * y) * (Real.cosh (t * y))⁻¹ := by ring
      rw [hrew]
      exact mul_nonneg hsign (inv_nonneg.mpr (Real.cosh_pos _).le)
    have hcont : Continuous (fun y : ℝ => stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)) :=
      continuous_stdGauss.mul (((continuous_tanh'.comp (continuous_const.mul continuous_id)).mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
          (fun _ => (Real.cosh_pos _).ne'))).mul continuous_id)
    have hint_pos : Integrable (fun y : ℝ => stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)) volume := by
      have : (fun y : ℝ => stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)) =
          fun y => -(stdGauss y * (-(Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y))) := by ext y; ring
      rw [this]; exact hint_F'.neg
    have h1_pos : 0 < stdGauss 1 * (Real.tanh (t * 1) * (Real.cosh (t * 1))⁻¹ * 1) := by
      rw [mul_one, mul_one]
      have htanh_pos : 0 < Real.tanh t := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)
      exact mul_pos (stdGauss_pos 1) (mul_pos htanh_pos (inv_pos.mpr (Real.cosh_pos t)))
    exact integral_pos_of_integrable_nonneg_ne_zero (x := 1) hcont hint_pos hnn h1_pos.ne'
  have hneg_int : ∫ y : ℝ, stdGauss y * (-(Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)) =
      -(∫ y : ℝ, stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)) := by
    have : (fun y : ℝ => stdGauss y * (-(Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y))) =
        fun y => -(stdGauss y * (Real.tanh (t * y) * (Real.cosh (t * y))⁻¹ * y)) := by ext y; ring
    rw [this, integral_neg]
  rw [hneg_int]
  nlinarith [Real.exp_pos (-(t ^ 2) / 2)]

/-- Linear MMSE bound: `binaryMMSE (t^2) ≤ (1 + t^2)⁻¹` for `t ≥ 0`. -/
lemma binaryMMSE_sq_le_linear {t : ℝ} (ht : 0 ≤ t) :
    binaryMMSE (t ^ 2) ≤ (1 + t ^ 2)⁻¹ := by
  let c := t / (1 + t ^ 2)
  have hpt : ∀ y : ℝ,
      Real.exp (-(t ^ 2) / 2) * (stdGauss y * (Real.cosh (t * y))⁻¹) ≤
        (1 / 2 : ℝ) * (stdGauss (y - t) * (1 - c * y) ^ 2) +
        (1 / 2 : ℝ) * (stdGauss (y + t) * (-1 - c * y) ^ 2) := by
    intro y
    have hsp : stdGauss (y - t) = stdGauss y * Real.exp (-(t ^ 2) / 2) * Real.exp (t * y) := by
      unfold stdGauss; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hsm : stdGauss (y + t) = stdGauss y * Real.exp (-(t ^ 2) / 2) * Real.exp (-(t * y)) := by
      unfold stdGauss; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hsp, hsm]
    have hcosh := Real.cosh_pos (t * y)
    have hsinh_cosh : Real.cosh (t * y) ^ 2 - Real.sinh (t * y) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (t * y)
    have halg : (1 / 2 : ℝ) * (stdGauss y * Real.exp (-(t ^ 2) / 2) * Real.exp (t * y) * (1 - c * y) ^ 2) +
        (1 / 2 : ℝ) * (stdGauss y * Real.exp (-(t ^ 2) / 2) * Real.exp (-(t * y)) * (-1 - c * y) ^ 2) =
        stdGauss y * Real.exp (-(t ^ 2) / 2) *
          (Real.cosh (t * y) * (1 + (c * y) ^ 2) - 2 * Real.sinh (t * y) * (c * y)) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [halg]
    have hsq : Real.cosh (t * y) * (1 + (c * y) ^ 2) - 2 * Real.sinh (t * y) * (c * y) -
        (Real.cosh (t * y))⁻¹ =
        Real.cosh (t * y) * (c * y - Real.tanh (t * y)) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh.ne']
      nlinarith [hsinh_cosh]
    have hge : (Real.cosh (t * y))⁻¹ ≤
        Real.cosh (t * y) * (1 + (c * y) ^ 2) - 2 * Real.sinh (t * y) * (c * y) := by
      nlinarith [mul_nonneg hcosh.le (sq_nonneg (c * y - Real.tanh (t * y)))]
    have := mul_le_mul_of_nonneg_left hge (mul_nonneg (stdGauss_nonneg y) (Real.exp_pos (-(t ^ 2) / 2)).le)
    linarith
  have hint_l : Integrable (fun y : ℝ => Real.exp (-(t ^ 2) / 2) * (stdGauss y * (Real.cosh (t * y))⁻¹)) volume :=
    (integrable_stdGauss_sech t).const_mul _
  have hint_quad : ∀ (a b : ℝ), Integrable (fun z : ℝ => stdGauss z * (a + b * z) ^ 2) volume := fun a b => by
    have hrew : (fun z : ℝ => stdGauss z * (a + b * z) ^ 2) =
        fun z => a ^ 2 * stdGauss z + (2 * a * b * (z * stdGauss z) + b ^ 2 * (z ^ 2 * stdGauss z)) := by
      ext z; ring
    rw [hrew]
    exact integrable_add_fun (integrable_stdGauss.const_mul _)
      (integrable_add_fun (integrable_mul_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _))
  have hint_r1 : Integrable (fun y : ℝ => (1 / 2 : ℝ) * (stdGauss (y - t) * (1 - c * y) ^ 2)) volume := by
    have h1 := (hint_quad (1 - c * t) (-c)).comp_sub_right t
    refine (h1.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun y => ?_)
    dsimp only [Function.comp_apply]; ring
  have hint_r2 : Integrable (fun y : ℝ => (1 / 2 : ℝ) * (stdGauss (y + t) * (-1 - c * y) ^ 2)) volume := by
    have h1 := (hint_quad (-1 + c * t) (-c)).comp_add_right t
    refine (h1.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun y => ?_)
    dsimp only [Function.comp_apply]; ring
  have hle := integral_mono hint_l (integrable_add_fun hint_r1 hint_r2) hpt
  rw [integral_const_mul, integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul] at hle
  -- Compute `∫ stdGauss (y - t) * (1 - c * y)^2 = (1 - c*t)^2 + c^2`
  have hval1 : ∫ y : ℝ, stdGauss (y - t) * (1 - c * y) ^ 2 = (1 - c * t) ^ 2 + c ^ 2 := by
    have hsub := integral_sub_right_eq_self (μ := volume) (fun z : ℝ => stdGauss z * ((1 - c * t) + (-c) * z) ^ 2) t
    have hrew : (fun y : ℝ => stdGauss (y - t) * (1 - c * y) ^ 2) =
        fun y => stdGauss (y - t) * ((1 - c * t) + (-c) * (y - t)) ^ 2 := by ext y; ring
    rw [hrew, hsub]
    have hexp : (fun z : ℝ => stdGauss z * ((1 - c * t) + (-c) * z) ^ 2) =
        fun z => (1 - c * t) ^ 2 * stdGauss z +
          ((2 * (1 - c * t) * (-c)) * (z * stdGauss z) + (-c) ^ 2 * (z ^ 2 * stdGauss z)) := by ext z; ring
    rw [hexp, integral_add (integrable_stdGauss.const_mul _)
        (integrable_add_fun (integrable_mul_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _)),
      integral_add (integrable_mul_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_stdGauss, integral_mul_stdGauss, integral_sq_mul_stdGauss]
    ring
  have hval2 : ∫ y : ℝ, stdGauss (y + t) * (-1 - c * y) ^ 2 = (1 - c * t) ^ 2 + c ^ 2 := by
    have hsub := integral_add_right_eq_self (μ := volume) (fun z : ℝ => stdGauss z * ((-1 + c * t) + (-c) * z) ^ 2) t
    have hrew : (fun y : ℝ => stdGauss (y + t) * (-1 - c * y) ^ 2) =
        fun y => stdGauss (y + t) * ((-1 + c * t) + (-c) * (y + t)) ^ 2 := by ext y; ring
    rw [hrew, hsub]
    have hexp : (fun z : ℝ => stdGauss z * ((-1 + c * t) + (-c) * z) ^ 2) =
        fun z => (-1 + c * t) ^ 2 * stdGauss z +
          ((2 * (-1 + c * t) * (-c)) * (z * stdGauss z) + (-c) ^ 2 * (z ^ 2 * stdGauss z)) := by ext z; ring
    rw [hexp, integral_add (integrable_stdGauss.const_mul _)
        (integrable_add_fun (integrable_mul_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _)),
      integral_add (integrable_mul_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_stdGauss, integral_mul_stdGauss, integral_sq_mul_stdGauss]
    ring
  rw [hval1, hval2] at hle
  unfold binaryMMSE; rw [Real.sqrt_sq ht]
  have hcid : (1 / 2 : ℝ) * ((1 - c * t) ^ 2 + c ^ 2) + (1 / 2 : ℝ) * ((1 - c * t) ^ 2 + c ^ 2) = (1 + t ^ 2)⁻¹ := by
    dsimp [c]; have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  linarith

lemma binaryMMSE_sq_pos (t : ℝ) : 0 < binaryMMSE (t ^ 2) := by
  unfold binaryMMSE
  refine mul_pos (Real.exp_pos _) ?_
  exact integral_pos_of_integrable_nonneg_ne_zero
    (f := fun y : ℝ => stdGauss y * (Real.cosh (Real.sqrt (t ^ 2) * y))⁻¹) (x := 0)
    (continuous_stdGauss.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun _ => (Real.cosh_pos _).ne')))
    (integrable_stdGauss_sech (Real.sqrt (t ^ 2)))
    (fun y => mul_nonneg (stdGauss_nonneg y) (inv_nonneg.mpr (Real.cosh_pos _).le))
    (mul_pos (stdGauss_pos 0) (inv_pos.mpr (Real.cosh_pos (Real.sqrt (t ^ 2) * 0)))).ne'

/-- Theorem 5(1a): `t ↦ exp (B(t))` is strictly concave on `[√2, ∞)`. -/
theorem exp_binaryCap_strictConcave :
    StrictConcaveOn ℝ (Set.Ici (Real.sqrt 2)) (fun t => Real.exp (binaryCap t)) := by
  -- Show `deriv (fun t => exp (B(t)))` is strictly decreasing on `[√2, ∞)`
  have hd1 : ∀ t ≥ 0, HasDerivAt (fun s => Real.exp (binaryCap s))
      (Real.exp (binaryCap t) * (t * binaryMMSE (t ^ 2))) t := fun t ht =>
    (hasDerivAt_binaryCap ht).exp
  have hd2_neg : ∀ t ∈ Set.Ioi (Real.sqrt 2),
      ∃ d2 : ℝ, HasDerivAt (fun s => Real.exp (binaryCap s) * (s * binaryMMSE (s ^ 2))) d2 t ∧ d2 < 0 := by
    intro t ht
    have ht_gt : Real.sqrt 2 < t := Set.mem_Ioi.mp ht
    have ht_pos : 0 < t := lt_trans (Real.sqrt_pos.mpr (by norm_num)) ht_gt
    obtain ⟨dm, hdm, hdm_lt⟩ := hasDerivAt_binaryMMSE_sq_lt ht_pos
    have hprod1 : HasDerivAt (fun s => s * binaryMMSE (s ^ 2)) (1 * binaryMMSE (t ^ 2) + t * dm) t :=
      (hasDerivAt_id' t).mul hdm
    have hprod2 := (hd1 t ht_pos.le).mul hprod1
    refine ⟨_, hprod2, ?_⟩
    have hm_pos : 0 < binaryMMSE (t ^ 2) := binaryMMSE_sq_pos t
    have hm_le : binaryMMSE (t ^ 2) ≤ (1 + t ^ 2)⁻¹ := binaryMMSE_sq_le_linear ht_pos.le
    have ht2_gt : 2 < t ^ 2 := by
      have := pow_lt_pow_left₀ ht_gt (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by norm_num)] at this
    have hfactor : (1 - t ^ 2) + t ^ 2 * binaryMMSE (t ^ 2) < 0 := by
      have h1 : t ^ 2 * binaryMMSE (t ^ 2) ≤ t ^ 2 * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hm_le (sq_nonneg t)
      have h2 : 1 - t ^ 2 + t ^ 2 * (1 + t ^ 2)⁻¹ < 0 := by
        have hden : 0 < 1 + t ^ 2 := by positivity
        rw [← div_eq_mul_inv, show 1 - t ^ 2 + t ^ 2 / (1 + t ^ 2) = (1 + t ^ 2 - t ^ 4) / (1 + t ^ 2) by
          field_simp [hden.ne']; ring]
        exact div_neg_of_neg_of_pos (by nlinarith) hden
      linarith
    have hB'' : binaryMMSE (t ^ 2) + t * dm < (1 - t ^ 2) * binaryMMSE (t ^ 2) := by nlinarith
    have hsum : (t * binaryMMSE (t ^ 2)) ^ 2 + (1 * binaryMMSE (t ^ 2) + t * dm) < 0 := by
      have : (t * binaryMMSE (t ^ 2)) ^ 2 + (1 - t ^ 2) * binaryMMSE (t ^ 2) =
          binaryMMSE (t ^ 2) * ((1 - t ^ 2) + t ^ 2 * binaryMMSE (t ^ 2)) := by ring
      nlinarith [mul_neg_of_pos_of_neg hm_pos hfactor]
    have hrew : Real.exp (binaryCap t) * (t * binaryMMSE (t ^ 2)) * (t * binaryMMSE (t ^ 2)) +
        Real.exp (binaryCap t) * (1 * binaryMMSE (t ^ 2) + t * dm) =
        Real.exp (binaryCap t) * ((t * binaryMMSE (t ^ 2)) ^ 2 + (1 * binaryMMSE (t ^ 2) + t * dm)) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsum
  have hderiv_anti : StrictAntiOn (fun s => Real.exp (binaryCap s) * (s * binaryMMSE (s ^ 2))) (Set.Ici (Real.sqrt 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (Real.sqrt 2)) ?_ ?_
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (Set.mem_Ici.mp ht)
      obtain ⟨_, hdm, _⟩ := hasDerivAt_binaryMMSE_sq_lt ht_pos
      exact ((hd1 t ht_pos.le).continuousAt.mul (continuousAt_id.mul hdm.continuousAt)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨d2, hd2, hd2_neg⟩ := hd2_neg t ht
      rwa [hd2.deriv]
  -- Deduce `StrictConcaveOn` from MVT + `hderiv_anti`
  refine ⟨convex_Ici (Real.sqrt 2), fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hlt_case : ∀ u v : ℝ, Real.sqrt 2 ≤ u → Real.sqrt 2 ≤ v → u < v →
      ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
      α * Real.exp (binaryCap u) + β * Real.exp (binaryCap v) < Real.exp (binaryCap (α * u + β * v)) := by
    intro u v hu hv huv α β hα hβ hαβ
    let m := α * u + β * v
    have hα_eq : α = 1 - β := by linarith
    have hm1 : m - u = β * (v - u) := by dsimp [m]; rw [hα_eq]; ring
    have hm2 : v - m = α * (v - u) := by dsimp [m]; rw [hα_eq]; ring
    have hum : u < m := by nlinarith [mul_pos hβ (sub_pos.mpr huv)]
    have hmv : m < v := by nlinarith [mul_pos hα (sub_pos.mpr huv)]
    have hcont : ContinuousOn (fun s => Real.exp (binaryCap s)) (Set.Ici 0) :=
      fun s hs => (hd1 s (Set.mem_Ici.mp hs)).continuousAt.continuousWithinAt
    have hu0 : 0 ≤ u := le_trans (Real.sqrt_nonneg 2) hu
    obtain ⟨ξ₁, hξ₁, h1⟩ := exists_deriv_eq_slope (fun s => Real.exp (binaryCap s)) hum
      (hcont.mono fun z hz => Set.mem_Ici.mpr (by linarith [hz.1]))
      (fun z hz => (hd1 z (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
    obtain ⟨ξ₂, hξ₂, h2⟩ := exists_deriv_eq_slope (fun s => Real.exp (binaryCap s)) hmv
      (hcont.mono fun z hz => Set.mem_Ici.mpr (by linarith [hz.1]))
      (fun z hz => (hd1 z (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
    rw [(hd1 ξ₁ (by linarith [hξ₁.1])).deriv] at h1
    rw [(hd1 ξ₂ (by linarith [hξ₂.1])).deriv] at h2
    have hanti := hderiv_anti (Set.mem_Ici.mpr (le_trans hu hξ₁.1.le))
      (Set.mem_Ici.mpr (le_trans hu (lt_trans hum hξ₂.1).le)) (lt_trans hξ₁.2 hξ₂.1)
    dsimp only at hanti
    rw [h1, h2] at hanti
    rw [hm1, hm2, div_lt_div_iff₀ (mul_pos hα (sub_pos.mpr huv)) (mul_pos hβ (sub_pos.mpr huv))] at hanti
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hcancel : (Real.exp (binaryCap v) - Real.exp (binaryCap m)) * β <
        (Real.exp (binaryCap m) - Real.exp (binaryCap u)) * α :=
      lt_of_mul_lt_mul_right (by linarith :
        (Real.exp (binaryCap v) - Real.exp (binaryCap m)) * β * (v - u) <
          (Real.exp (binaryCap m) - Real.exp (binaryCap u)) * α * (v - u)) hvu.le
    have h1' : α * Real.exp (binaryCap u) + β * Real.exp (binaryCap v) < Real.exp (binaryCap m) * (α + β) := by linarith
    rw [hαβ, mul_one] at h1'; exact h1'
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hlt_case x y hx hy hlt a b ha hb hab
  · rw [add_comm (a * x), add_comm (a * Real.exp (binaryCap x))]
    exact hlt_case y x hy hx hgt b a hb ha (by linarith)

/-- `binaryCap` is nondecreasing on `[0, ∞)`. -/
lemma binaryCap_mono : MonotoneOn binaryCap (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht => (hasDerivAt_binaryCap (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_binaryCap (Set.mem_Ici.mp (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(hasDerivAt_binaryCap (le_of_lt ht)).deriv]
  exact mul_nonneg (le_of_lt ht) (binaryMMSE_sq_pos t).le

/-! ### Pair-grouping upper bound via Topsøe mixture duality -/

/-- Translation invariance of `infoDensity`: shifting all atoms of `Q` by `c` shifts `i_Q` by `c`. -/
lemma infoDensity_shift (Q : DiscreteLaw) (c x : ℝ) :
    (DiscreteLaw.mk Q.n (fun i => Q.x i + c) Q.w Q.w_nonneg Q.sum_w).infoDensity (x + c) =
      Q.infoDensity x := by
  rw [DiscreteLaw.infoDensity_eq_kl, DiscreteLaw.infoDensity_eq_kl]
  let Q' : DiscreteLaw := ⟨Q.n, fun i => Q.x i + c, Q.w, Q.w_nonneg, Q.sum_w⟩
  have hpdf : ∀ y : ℝ, Q'.outPdf (y + c) = Q.outPdf y := fun y => by
    rw [DiscreteLaw.outPdf_eq_sum, DiscreteLaw.outPdf_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Q']; congr 2; ring
  have hsub := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => stdGauss (y - (x + c)) * Real.log (stdGauss (y - (x + c)) / Q'.outPdf y)) c
  rw [← hsub]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [hpdf y, show y + c - (x + c) = y - x by ring]

/-- Pointwise density domination implies `infoDensity` upper bound:
if `Q.outPdf y ≥ α * R.outPdf y` for all `y` (`α > 0`), then `i_Q(x) ≤ i_R(x) - log α`. -/
lemma infoDensity_le_of_outPdf_ge {Q R : DiscreteLaw} {α : ℝ} (hα : 0 < α)
    (hdom : ∀ y : ℝ, α * R.outPdf y ≤ Q.outPdf y) (x : ℝ) :
    Q.infoDensity x ≤ R.infoDensity x - Real.log α := by
  rw [Q.infoDensity_eq_kl, R.infoDensity_eq_kl]
  have hpt : ∀ y : ℝ, stdGauss (y - x) * Real.log (stdGauss (y - x) / Q.outPdf y) ≤
      stdGauss (y - x) * Real.log (stdGauss (y - x) / R.outPdf y) - Real.log α * stdGauss (y - x) := fun y => by
    have hlog : Real.log (stdGauss (y - x) / Q.outPdf y) ≤
        Real.log (stdGauss (y - x) / R.outPdf y) - Real.log α := by
      have hle : stdGauss (y - x) / Q.outPdf y ≤ stdGauss (y - x) / (α * R.outPdf y) :=
        div_le_div_of_nonneg_left (stdGauss_nonneg _) (mul_pos hα (R.outPdf_pos y)) (hdom y)
      have h1 := Real.log_le_log (div_pos (stdGauss_pos _) (Q.outPdf_pos y)) hle
      rw [mul_comm α, div_mul_eq_div_div, Real.log_div (div_pos (stdGauss_pos _) (R.outPdf_pos y)).ne' hα.ne'] at h1
      exact h1
    have := mul_le_mul_of_nonneg_left hlog (stdGauss_nonneg (y - x))
    linarith
  have hint_kl : ∀ S : DiscreteLaw, Integrable (fun y : ℝ => stdGauss (y - x) * Real.log (stdGauss (y - x) / S.outPdf y)) volume := fun S => by
    have hrew : (fun y : ℝ => stdGauss (y - x) * Real.log (stdGauss (y - x) / S.outPdf y)) =
        fun y => x * ((y - x) * stdGauss (y - x)) + (x ^ 2 / 2) * stdGauss (y - x) -
          stdGauss (y - x) * Real.log (S.MFun y) := by
      ext y; unfold DiscreteLaw.outPdf
      rw [Real.log_div (stdGauss_pos _).ne' (mul_pos (stdGauss_pos y) (S.MFun_pos y)).ne',
        Real.log_mul (stdGauss_pos y).ne' (S.MFun_pos y).ne', log_stdGauss, log_stdGauss]; ring
    rw [hrew]
    exact (((integrable_mul_stdGauss.comp_sub_right _).const_mul _).add
      ((integrable_stdGauss.comp_sub_right _).const_mul _)).sub (S.integrable_stdGauss_sub_mul_log_MFun _)
  have hle := integral_mono (hint_kl Q) (show Integrable (fun y => stdGauss (y - x) * Real.log (stdGauss (y - x) / R.outPdf y) - Real.log α * stdGauss (y - x)) volume from (hint_kl R).sub ((integrable_stdGauss.comp_sub_right x).const_mul _)) hpt
  rw [integral_sub (hint_kl R) ((integrable_stdGauss.comp_sub_right x).const_mul _),
    integral_const_mul, integral_sub_right_eq_self, integral_stdGauss, mul_one] at hle
  exact hle

/-- For any `P` with all atoms in `{a, b, c, d}`, grouping `{a, b}` (half-gap `t₁ = |b-a|/2`) and
`{c, d}` (half-gap `t₂ = |d-c|/2`) gives `I(P) ≤ log (exp (B(t₁)) + exp (B(t₂)))`. -/
lemma two_pair_grouping_bound {P : DiscreteLaw} {a b c d : ℝ}
    (hmem : ∀ i, P.x i = a ∨ P.x i = b ∨ P.x i = c ∨ P.x i = d) :
    P.mutualInfo ≤ Real.log (Real.exp (binaryCap (|b - a| / 2)) + Real.exp (binaryCap (|d - c| / 2))) := by
  let t₁ := |b - a| / 2
  let t₂ := |d - c| / 2
  let c₁ := (a + b) / 2
  let c₂ := (c + d) / 2
  let Z := Real.exp (binaryCap t₁) + Real.exp (binaryCap t₂)
  have hZ : 0 < Z := by positivity
  let p₁ := Real.exp (binaryCap t₁) / Z
  let p₂ := Real.exp (binaryCap t₂) / Z
  have hp₁ : 0 < p₁ := div_pos (Real.exp_pos _) hZ
  have hp₂ : 0 < p₂ := div_pos (Real.exp_pos _) hZ
  let Q : DiscreteLaw := {
    n := 4
    x := ![a, b, c, d]
    w := ![p₁ / 2, p₁ / 2, p₂ / 2, p₂ / 2]
    w_nonneg := fun i => by fin_cases i <;> dsimp <;> linarith
    sum_w := by
      simp [Fin.sum_univ_four]
      dsimp [p₁, p₂, Z]; field_simp [hZ.ne']; ring
  }
  -- Pair 1 shifted binary law `R₁ = (1/2) δ_a + (1/2) δ_b`
  let R₁ : DiscreteLaw := ⟨(DiscreteLaw.binaryLaw t₁).n, fun i => (DiscreteLaw.binaryLaw t₁).x i + c₁,
    (DiscreteLaw.binaryLaw t₁).w, (DiscreteLaw.binaryLaw t₁).w_nonneg, (DiscreteLaw.binaryLaw t₁).sum_w⟩
  let R₂ : DiscreteLaw := ⟨(DiscreteLaw.binaryLaw t₂).n, fun i => (DiscreteLaw.binaryLaw t₂).x i + c₂,
    (DiscreteLaw.binaryLaw t₂).w, (DiscreteLaw.binaryLaw t₂).w_nonneg, (DiscreteLaw.binaryLaw t₂).sum_w⟩
  have hdom1 : ∀ y : ℝ, p₁ * R₁.outPdf y ≤ Q.outPdf y := fun y => by
    rw [DiscreteLaw.outPdf_eq_sum, DiscreteLaw.outPdf_eq_sum]
    change p₁ * ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
        stdGauss (y - ((![-t₁, t₁] : Fin 2 → ℝ) i + c₁)) ≤
      ∑ i : Fin 4, (![p₁ / 2, p₁ / 2, p₂ / 2, p₂ / 2] : Fin 4 → ℝ) i *
        stdGauss (y - (![a, b, c, d] : Fin 4 → ℝ) i)
    simp [Fin.sum_univ_two, Fin.sum_univ_four]
    have hnn : 0 ≤ p₂ / 2 * stdGauss (y - c) + p₂ / 2 * stdGauss (y - d) := by
      have := stdGauss_nonneg (y - c); have := stdGauss_nonneg (y - d); positivity
    rcases le_or_gt a b with hab | hab
    · have h1 : -t₁ + c₁ = a := by dsimp [t₁, c₁]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
      have h2 : t₁ + c₁ = b := by dsimp [t₁, c₁]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
      rw [h1, h2]
      linarith [show p₁ * (1 / 2 * stdGauss (y - a) + 1 / 2 * stdGauss (y - b)) =
        p₁ / 2 * stdGauss (y - a) + p₁ / 2 * stdGauss (y - b) by ring]
    · have h1 : -t₁ + c₁ = b := by dsimp [t₁, c₁]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
      have h2 : t₁ + c₁ = a := by dsimp [t₁, c₁]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
      rw [h1, h2]
      linarith [show p₁ * (1 / 2 * stdGauss (y - b) + 1 / 2 * stdGauss (y - a)) =
        p₁ / 2 * stdGauss (y - a) + p₁ / 2 * stdGauss (y - b) by ring]
  have hdom2 : ∀ y : ℝ, p₂ * R₂.outPdf y ≤ Q.outPdf y := fun y => by
    rw [DiscreteLaw.outPdf_eq_sum, DiscreteLaw.outPdf_eq_sum]
    change p₂ * ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
        stdGauss (y - ((![-t₂, t₂] : Fin 2 → ℝ) i + c₂)) ≤
      ∑ i : Fin 4, (![p₁ / 2, p₁ / 2, p₂ / 2, p₂ / 2] : Fin 4 → ℝ) i *
        stdGauss (y - (![a, b, c, d] : Fin 4 → ℝ) i)
    simp [Fin.sum_univ_two, Fin.sum_univ_four]
    have hnn : 0 ≤ p₁ / 2 * stdGauss (y - a) + p₁ / 2 * stdGauss (y - b) := by
      have := stdGauss_nonneg (y - a); have := stdGauss_nonneg (y - b); positivity
    rcases le_or_gt c d with hcd | hcd
    · have h1 : -t₂ + c₂ = c := by dsimp [t₂, c₂]; rw [abs_of_nonneg (sub_nonneg.mpr hcd)]; ring
      have h2 : t₂ + c₂ = d := by dsimp [t₂, c₂]; rw [abs_of_nonneg (sub_nonneg.mpr hcd)]; ring
      rw [h1, h2]
      linarith [show p₂ * (1 / 2 * stdGauss (y - c) + 1 / 2 * stdGauss (y - d)) =
        p₂ / 2 * stdGauss (y - c) + p₂ / 2 * stdGauss (y - d) by ring]
    · have h1 : -t₂ + c₂ = d := by dsimp [t₂, c₂]; rw [abs_of_neg (sub_neg.mpr hcd)]; ring
      have h2 : t₂ + c₂ = c := by dsimp [t₂, c₂]; rw [abs_of_neg (sub_neg.mpr hcd)]; ring
      rw [h1, h2]
      linarith [show p₂ * (1 / 2 * stdGauss (y - d) + 1 / 2 * stdGauss (y - c)) =
        p₂ / 2 * stdGauss (y - c) + p₂ / 2 * stdGauss (y - d) by ring]
  have hbin_id : ∀ t : ℝ, (DiscreteLaw.binaryLaw t).infoDensity t = binaryCap t ∧
      (DiscreteLaw.binaryLaw t).infoDensity (-t) = binaryCap t := fun t => by
    have heven := DiscreteLaw.infoDensity_even_of_symm (P := DiscreteLaw.binaryLaw t)
      (fun i => by fin_cases i <;> simp [DiscreteLaw.binaryLaw])
    have hsum : binaryCap t = (DiscreteLaw.binaryLaw t).infoDensity t := by
      unfold binaryCap DiscreteLaw.mutualInfo
      change ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
          (DiscreteLaw.binaryLaw t).infoDensity ((![-t, t] : Fin 2 → ℝ) i) = _
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, heven t]
      ring
    exact ⟨hsum.symm, by rw [heven t, hsum]⟩
  have hQ_ub : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → Q.infoDensity x ≤ Real.log Z := by
    intro x hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · have hle := infoDensity_le_of_outPdf_ge hp₁ hdom1 a
      have hR : R₁.infoDensity a = binaryCap t₁ := by
        rcases le_or_gt a b with hab | hab
        · have ha : a = -t₁ + c₁ := by dsimp [t₁, c₁]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
          dsimp only [R₁]; rw [ha, infoDensity_shift]; exact (hbin_id t₁).2
        · have ha : a = t₁ + c₁ := by dsimp [t₁, c₁]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
          dsimp only [R₁]; rw [ha, infoDensity_shift]; exact (hbin_id t₁).1
      rw [hR, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle; linarith
    · have hle := infoDensity_le_of_outPdf_ge hp₁ hdom1 b
      have hR : R₁.infoDensity b = binaryCap t₁ := by
        rcases le_or_gt a b with hab | hab
        · have hb : b = t₁ + c₁ := by dsimp [t₁, c₁]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
          dsimp only [R₁]; rw [hb, infoDensity_shift]; exact (hbin_id t₁).1
        · have hb : b = -t₁ + c₁ := by dsimp [t₁, c₁]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
          dsimp only [R₁]; rw [hb, infoDensity_shift]; exact (hbin_id t₁).2
      rw [hR, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle; linarith
    · have hle := infoDensity_le_of_outPdf_ge hp₂ hdom2 c
      have hR : R₂.infoDensity c = binaryCap t₂ := by
        rcases le_or_gt c d with hcd | hcd
        · have hc : c = -t₂ + c₂ := by dsimp [t₂, c₂]; rw [abs_of_nonneg (sub_nonneg.mpr hcd)]; ring
          dsimp only [R₂]; rw [hc, infoDensity_shift]; exact (hbin_id t₂).2
        · have hc : c = t₂ + c₂ := by dsimp [t₂, c₂]; rw [abs_of_neg (sub_neg.mpr hcd)]; ring
          dsimp only [R₂]; rw [hc, infoDensity_shift]; exact (hbin_id t₂).1
      rw [hR, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle; linarith
    · have hle := infoDensity_le_of_outPdf_ge hp₂ hdom2 d
      have hR : R₂.infoDensity d = binaryCap t₂ := by
        rcases le_or_gt c d with hcd | hcd
        · have hd : d = t₂ + c₂ := by dsimp [t₂, c₂]; rw [abs_of_nonneg (sub_nonneg.mpr hcd)]; ring
          dsimp only [R₂]; rw [hd, infoDensity_shift]; exact (hbin_id t₂).1
        · have hd : d = -t₂ + c₂ := by dsimp [t₂, c₂]; rw [abs_of_neg (sub_neg.mpr hcd)]; ring
          dsimp only [R₂]; rw [hd, infoDensity_shift]; exact (hbin_id t₂).2
      rw [hR, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle; linarith
  calc P.mutualInfo ≤ ∑ i, P.w i * Q.infoDensity (P.x i) := P.topsoe_le Q
    _ ≤ ∑ i, P.w i * Real.log Z := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hQ_ub (P.x i) (hmem i)) (P.w_nonneg i)
    _ = (∑ i, P.w i) * Real.log Z := (Finset.sum_mul _ _ _).symm
    _ = Real.log Z := by rw [P.sum_w, one_mul]

/-- Grouping one pair `{a, b}` (half-gap `t = |b - a| / 2`) and two singletons `{c}`, `{d}` gives
`I(P) ≤ log (2 + exp (B(t)))`. -/
lemma one_pair_two_singleton_bound {P : DiscreteLaw} {a b c d : ℝ}
    (hmem : ∀ i, P.x i = a ∨ P.x i = b ∨ P.x i = c ∨ P.x i = d) :
    P.mutualInfo ≤ Real.log (2 + Real.exp (binaryCap (|b - a| / 2))) := by
  let t := |b - a| / 2
  let mid := (a + b) / 2
  let Z := 2 + Real.exp (binaryCap t)
  have hZ : 0 < Z := by positivity
  let p₁ := Real.exp (binaryCap t) / Z
  let p₂ := 1 / Z
  have hp₁ : 0 < p₁ := div_pos (Real.exp_pos _) hZ
  have hp₂ : 0 < p₂ := div_pos one_pos hZ
  let Q : DiscreteLaw := {
    n := 4
    x := ![a, b, c, d]
    w := ![p₁ / 2, p₁ / 2, p₂, p₂]
    w_nonneg := fun i => by fin_cases i <;> dsimp <;> linarith
    sum_w := by
      simp [Fin.sum_univ_four]
      dsimp [p₁, p₂, Z]; field_simp [hZ.ne']; ring
  }
  let R₁ : DiscreteLaw := ⟨(DiscreteLaw.binaryLaw t).n, fun i => (DiscreteLaw.binaryLaw t).x i + mid,
    (DiscreteLaw.binaryLaw t).w, (DiscreteLaw.binaryLaw t).w_nonneg, (DiscreteLaw.binaryLaw t).sum_w⟩
  let Rc : DiscreteLaw := ⟨1, ![c], ![1], fun i => by fin_cases i; norm_num, by simp⟩
  let Rd : DiscreteLaw := ⟨1, ![d], ![1], fun i => by fin_cases i; norm_num, by simp⟩
  have hdom1 : ∀ y : ℝ, p₁ * R₁.outPdf y ≤ Q.outPdf y := fun y => by
    rw [DiscreteLaw.outPdf_eq_sum, DiscreteLaw.outPdf_eq_sum]
    change p₁ * ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
        stdGauss (y - ((![-t, t] : Fin 2 → ℝ) i + mid)) ≤
      ∑ i : Fin 4, (![p₁ / 2, p₁ / 2, p₂, p₂] : Fin 4 → ℝ) i *
        stdGauss (y - (![a, b, c, d] : Fin 4 → ℝ) i)
    simp [Fin.sum_univ_two, Fin.sum_univ_four]
    have hnn : 0 ≤ p₂ * stdGauss (y - c) + p₂ * stdGauss (y - d) := by
      have := stdGauss_nonneg (y - c); have := stdGauss_nonneg (y - d); positivity
    rcases le_or_gt a b with hab | hab
    · have h1 : -t + mid = a := by dsimp [t, mid]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
      have h2 : t + mid = b := by dsimp [t, mid]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
      rw [h1, h2]
      linarith [show p₁ * (1 / 2 * stdGauss (y - a) + 1 / 2 * stdGauss (y - b)) =
        p₁ / 2 * stdGauss (y - a) + p₁ / 2 * stdGauss (y - b) by ring]
    · have h1 : -t + mid = b := by dsimp [t, mid]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
      have h2 : t + mid = a := by dsimp [t, mid]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
      rw [h1, h2]
      linarith [show p₁ * (1 / 2 * stdGauss (y - b) + 1 / 2 * stdGauss (y - a)) =
        p₁ / 2 * stdGauss (y - a) + p₁ / 2 * stdGauss (y - b) by ring]
  have hdomc : ∀ y : ℝ, p₂ * Rc.outPdf y ≤ Q.outPdf y := fun y => by
    rw [DiscreteLaw.outPdf_eq_sum, DiscreteLaw.outPdf_eq_sum]
    change p₂ * (∑ i : Fin 1, (![(1 : ℝ)] : Fin 1 → ℝ) i * stdGauss (y - (![c] : Fin 1 → ℝ) i)) ≤
      ∑ i : Fin 4, (![p₁ / 2, p₁ / 2, p₂, p₂] : Fin 4 → ℝ) i *
        stdGauss (y - (![a, b, c, d] : Fin 4 → ℝ) i)
    simp [Fin.sum_univ_one, Fin.sum_univ_four]
    have h1 := stdGauss_nonneg (y - a); have h2 := stdGauss_nonneg (y - b); have h3 := stdGauss_nonneg (y - d)
    nlinarith
  have hdomd : ∀ y : ℝ, p₂ * Rd.outPdf y ≤ Q.outPdf y := fun y => by
    rw [DiscreteLaw.outPdf_eq_sum, DiscreteLaw.outPdf_eq_sum]
    change p₂ * (∑ i : Fin 1, (![(1 : ℝ)] : Fin 1 → ℝ) i * stdGauss (y - (![d] : Fin 1 → ℝ) i)) ≤
      ∑ i : Fin 4, (![p₁ / 2, p₁ / 2, p₂, p₂] : Fin 4 → ℝ) i *
        stdGauss (y - (![a, b, c, d] : Fin 4 → ℝ) i)
    simp [Fin.sum_univ_one, Fin.sum_univ_four]
    have h1 := stdGauss_nonneg (y - a); have h2 := stdGauss_nonneg (y - b); have h3 := stdGauss_nonneg (y - c)
    nlinarith
  have hdirac_zero : ∀ u : ℝ, (DiscreteLaw.mk 1 ![u] ![1] (fun i => by fin_cases i; norm_num) (by simp)).infoDensity u = 0 := fun u => by
    rw [DiscreteLaw.infoDensity_eq_kl]
    have hpdf : ∀ y, (DiscreteLaw.mk 1 ![u] ![1] (fun i => by fin_cases i; norm_num) (by simp)).outPdf y = stdGauss (y - u) := fun y => by
      rw [DiscreteLaw.outPdf_eq_sum]; simp
    simp_rw [hpdf, div_self (stdGauss_pos _).ne', Real.log_one, mul_zero, integral_zero]
  have hbin_id : (DiscreteLaw.binaryLaw t).infoDensity t = binaryCap t ∧
      (DiscreteLaw.binaryLaw t).infoDensity (-t) = binaryCap t := by
    have heven := DiscreteLaw.infoDensity_even_of_symm (P := DiscreteLaw.binaryLaw t)
      (fun i => by fin_cases i <;> simp [DiscreteLaw.binaryLaw])
    have hsum : binaryCap t = (DiscreteLaw.binaryLaw t).infoDensity t := by
      unfold binaryCap DiscreteLaw.mutualInfo
      change ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i *
          (DiscreteLaw.binaryLaw t).infoDensity ((![-t, t] : Fin 2 → ℝ) i) = _
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, heven t]
      ring
    exact ⟨hsum.symm, by rw [heven t, hsum]⟩
  have hQ_ub : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → Q.infoDensity x ≤ Real.log Z := by
    intro x hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · have hle := infoDensity_le_of_outPdf_ge hp₁ hdom1 a
      have hR : R₁.infoDensity a = binaryCap t := by
        rcases le_or_gt a b with hab | hab
        · have ha : a = -t + mid := by dsimp [t, mid]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
          dsimp only [R₁]; rw [ha, infoDensity_shift]; exact hbin_id.2
        · have ha : a = t + mid := by dsimp [t, mid]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
          dsimp only [R₁]; rw [ha, infoDensity_shift]; exact hbin_id.1
      rw [hR, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle; linarith
    · have hle := infoDensity_le_of_outPdf_ge hp₁ hdom1 b
      have hR : R₁.infoDensity b = binaryCap t := by
        rcases le_or_gt a b with hab | hab
        · have hb : b = t + mid := by dsimp [t, mid]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
          dsimp only [R₁]; rw [hb, infoDensity_shift]; exact hbin_id.1
        · have hb : b = -t + mid := by dsimp [t, mid]; rw [abs_of_neg (sub_neg.mpr hab)]; ring
          dsimp only [R₁]; rw [hb, infoDensity_shift]; exact hbin_id.2
      rw [hR, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle; linarith
    · have hle := infoDensity_le_of_outPdf_ge hp₂ hdomc c
      dsimp only [p₂, Rc] at hle
      rw [hdirac_zero c, one_div, Real.log_inv] at hle; linarith
    · have hle := infoDensity_le_of_outPdf_ge hp₂ hdomd d
      dsimp only [p₂, Rd] at hle
      rw [hdirac_zero d, one_div, Real.log_inv] at hle; linarith
  calc P.mutualInfo ≤ ∑ i, P.w i * Q.infoDensity (P.x i) := P.topsoe_le Q
    _ ≤ ∑ i, P.w i * Real.log Z := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hQ_ub (P.x i) (hmem i)) (P.w_nonneg i)
    _ = (∑ i, P.w i) * Real.log Z := (Finset.sum_mul _ _ _).symm
    _ = Real.log Z := by rw [P.sum_w, one_mul]

/-- Theorem 5(1b): Pair-grouping upper bound for any (not necessarily symmetric) discrete input `P`
on `[-U, U]` with `P.n ≤ 4`. -/
theorem pair_grouping_bound {U r₀ : ℝ} (hU : 0 < U) (hr₀_lo : Real.sqrt 2 ≤ r₀) (hr₀_hi : r₀ ≤ U / 3)
    (P : DiscreteLaw) (hn : P.n ≤ 4) (hsupp : ∀ i, |P.x i| ≤ U) :
    P.mutualInfo ≤ max (Real.log (2 + Real.exp (binaryCap r₀))) (Real.log 2 + binaryCap ((U - r₀) / 2)) := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr₀_lo
  -- Embed the ≤ 4 atoms into 4 reals `y₁ ≤ y₂ ≤ y₃ ≤ y₄` in `[-U, U]`
  -- (by repeating `P.x ⟨0, P.n_pos⟩` if `P.n < 4`, then sorting the 4 reals)
  let raw : Fin 4 → ℝ := fun k => if h : k.1 < P.n then P.x ⟨k.1, h⟩ else P.x ⟨0, P.n_pos⟩
  have hraw_supp : ∀ k, |raw k| ≤ U := fun k => by
    dsimp [raw]; split_ifs with h
    · exact hsupp ⟨k.1, h⟩
    · exact hsupp ⟨0, P.n_pos⟩
  have hraw_mem : ∀ i : Fin P.n, ∃ k : Fin 4, P.x i = raw k := fun i =>
    ⟨⟨i.1, lt_of_lt_of_le i.2 hn⟩, by simp [raw, i.2]⟩
  -- Sort `raw 0, raw 1, raw 2, raw 3` via `Tuple.sort`
  let σ := Tuple.sort raw
  let x₁ := raw (σ 0)
  let x₂ := raw (σ 1)
  let x₃ := raw (σ 2)
  let x₄ := raw (σ 3)
  have hmono := Tuple.monotone_sort raw
  have hx12 : x₁ ≤ x₂ := hmono (by decide : (0 : Fin 4) ≤ 1)
  have hx23 : x₂ ≤ x₃ := hmono (by decide : (1 : Fin 4) ≤ 2)
  have hx34 : x₃ ≤ x₄ := hmono (by decide : (2 : Fin 4) ≤ 3)
  have hx1_lo : -U ≤ x₁ := (abs_le.mp (hraw_supp (σ 0))).1
  have hx4_hi : x₄ ≤ U := (abs_le.mp (hraw_supp (σ 3))).2
  have hmem4 : ∀ i, P.x i = x₁ ∨ P.x i = x₂ ∨ P.x i = x₃ ∨ P.x i = x₄ := fun i => by
    obtain ⟨k, hk⟩ := hraw_mem i
    have hk_eq : k = σ (σ.symm k) := (Equiv.apply_symm_apply σ k).symm
    rw [hk, hk_eq]
    generalize σ.symm k = j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  by_cases hgap1 : (x₂ - x₁) / 2 ≤ r₀
  · refine le_trans ?_ (le_max_left _ _)
    have h1 := one_pair_two_singleton_bound (a := x₁) (b := x₂) (c := x₃) (d := x₄) hmem4
    have habs : |x₂ - x₁| / 2 = (x₂ - x₁) / 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hx12)]
    rw [habs] at h1
    refine h1.trans (Real.log_le_log (by positivity) ?_)
    have hB := binaryCap_mono (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ (x₂ - x₁) / 2))
      (Set.mem_Ici.mpr hr₀_pos.le) hgap1
    linarith [Real.exp_le_exp.mpr hB]
  · by_cases hgap2 : (x₃ - x₂) / 2 ≤ r₀
    · refine le_trans ?_ (le_max_left _ _)
      have hmem' : ∀ i, P.x i = x₂ ∨ P.x i = x₃ ∨ P.x i = x₁ ∨ P.x i = x₄ := fun i => by
        rcases hmem4 i with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      have h1 := one_pair_two_singleton_bound (a := x₂) (b := x₃) (c := x₁) (d := x₄) hmem'
      have habs : |x₃ - x₂| / 2 = (x₃ - x₂) / 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hx23)]
      rw [habs] at h1
      refine h1.trans (Real.log_le_log (by positivity) ?_)
      have hB := binaryCap_mono (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ (x₃ - x₂) / 2))
        (Set.mem_Ici.mpr hr₀_pos.le) hgap2
      linarith [Real.exp_le_exp.mpr hB]
    · by_cases hgap3 : (x₄ - x₃) / 2 ≤ r₀
      · refine le_trans ?_ (le_max_left _ _)
        have hmem' : ∀ i, P.x i = x₃ ∨ P.x i = x₄ ∨ P.x i = x₁ ∨ P.x i = x₂ := fun i => by
          rcases hmem4 i with h | h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have h1 := one_pair_two_singleton_bound (a := x₃) (b := x₄) (c := x₁) (d := x₂) hmem'
        have habs : |x₄ - x₃| / 2 = (x₄ - x₃) / 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hx34)]
        rw [habs] at h1
        refine h1.trans (Real.log_le_log (by positivity) ?_)
        have hB := binaryCap_mono (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ (x₄ - x₃) / 2))
          (Set.mem_Ici.mpr hr₀_pos.le) hgap3
        linarith [Real.exp_le_exp.mpr hB]
      · -- All three adjacent half-gaps exceed `r₀`: group `{x₁, x₂}` and `{x₃, x₄}`
        push Not at hgap1 hgap2 hgap3
        refine le_trans ?_ (le_max_right _ _)
        let t₁ := (x₂ - x₁) / 2
        let t₂ := (x₄ - x₃) / 2
        have h1 := two_pair_grouping_bound (a := x₁) (b := x₂) (c := x₃) (d := x₄) hmem4
        have habs1 : |x₂ - x₁| / 2 = t₁ := by dsimp [t₁]; rw [abs_of_nonneg (sub_nonneg.mpr hx12)]
        have habs2 : |x₄ - x₃| / 2 = t₂ := by dsimp [t₂]; rw [abs_of_nonneg (sub_nonneg.mpr hx34)]
        rw [habs1, habs2] at h1
        have hmid_le : (t₁ + t₂) / 2 ≤ (U - r₀) / 2 := by dsimp [t₁, t₂]; linarith
        have hconc := exp_binaryCap_strictConcave.concaveOn.2
          (Set.mem_Ici.mpr (le_trans hr₀_lo hgap1.le))
          (Set.mem_Ici.mpr (le_trans hr₀_lo hgap3.le))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconc
        have hmid_eq : (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂ = (t₁ + t₂) / 2 := by ring
        rw [hmid_eq] at hconc
        have hB_mono := binaryCap_mono (Set.mem_Ici.mpr (by dsimp [t₁, t₂]; linarith))
          (Set.mem_Ici.mpr (by linarith)) hmid_le
        have hsum_le : Real.exp (binaryCap t₁) + Real.exp (binaryCap t₂) ≤
            2 * Real.exp (binaryCap ((U - r₀) / 2)) := by
          have hexp_le := Real.exp_le_exp.mpr hB_mono
          linarith
        calc P.mutualInfo ≤ Real.log (Real.exp (binaryCap t₁) + Real.exp (binaryCap t₂)) := h1
          _ ≤ Real.log (2 * Real.exp (binaryCap ((U - r₀) / 2))) :=
              Real.log_le_log (by positivity) hsum_le
          _ = Real.log 2 + binaryCap ((U - r₀) / 2) := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
