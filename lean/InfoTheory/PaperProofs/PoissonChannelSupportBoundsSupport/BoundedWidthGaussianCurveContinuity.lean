import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianWidthDerivative

/-! # Joint continuity of the Gaussian binary divergence and its testing slope -/

open scoped Topology
open Filter MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma gaussian_pair_abs_near {q v : ℝ × ℝ} (hv : v ∈ Metric.ball q 1) :
    |v.1| ≤ |q.1| + 1 ∧ |v.2| ≤ |q.2| + 1 := by
  have h : |v.1 - q.1| < 1 ∧ |v.2 - q.2| < 1 := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] using hv
  have hl := abs_add_le (v.1 - q.1) q.1
  have hr := abs_add_le (v.2 - q.2) q.2
  rw [sub_add_cancel] at hl hr
  exact ⟨hl.trans (by linarith [h.1]), hr.trans (by linarith [h.2])⟩

private lemma abs_log_cosh_le_for_continuity (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x))]
  have h : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos x) h

/-- The scalar Gaussian binary divergence is continuous in width and testing coordinate. -/
theorem symBinaryGaussDiv_joint_continuous :
    Continuous (fun q : ℝ × ℝ => symBinaryGaussDiv q.1 q.2) := by
  let F := fun (q : ℝ × ℝ) (z : ℝ) => gaussPdf z * Real.log (Real.cosh (q.1 * (q.2 + z)))
  change Continuous (fun q : ℝ × ℝ => q.2 ^ 2 / 2 + q.1 ^ 2 / 2 - ∫ z, F q z)
  apply ((continuous_snd.pow 2).div_const 2 |>.add ((continuous_fst.pow 2).div_const 2)).sub
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hg : Continuous gaussPdf := by unfold gaussPdf; fun_prop
  have hf (v : ℝ × ℝ) : Continuous (F v) := by
    unfold F
    exact hg.mul ((show Continuous (fun z : ℝ => Real.cosh (v.1 * (v.2 + z))) by fun_prop).log
      (fun _ => (Real.cosh_pos _).ne'))
  have hF (z : ℝ) : Continuous (fun v : ℝ × ℝ => F v z) := by
    unfold F
    exact continuous_const.mul
      ((show Continuous (fun v : ℝ × ℝ => Real.cosh (v.1 * (v.2 + z))) by fun_prop).log
        (fun _ => (Real.cosh_pos _).ne'))
  let M := (|q.1| + 1) * (|q.2| + 2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hdom : Integrable (fun z : ℝ => gaussPdf z * (M * (1 + z ^ 2))) volume := by
    have hh := integrable_gaussPdf_mul_quad (f := fun z : ℝ => M * (1 + z ^ 2))
      0 M hM (by fun_prop) (fun z => by rw [abs_of_nonneg (mul_nonneg hM (by positivity : 0 ≤ 1 + z ^ 2))])
    simpa only [sub_zero] using hh
  have hnear : ∀ᶠ v in 𝓝 q, v ∈ Metric.ball q 1 := Metric.ball_mem_nhds q zero_lt_one
  refine continuousAt_of_dominated (Eventually.of_forall fun v => (hf v).aestronglyMeasurable)
    (hnear.mono fun v hv => Eventually.of_forall fun z => ?_)
    hdom (Eventually.of_forall fun z => (hF z).continuousAt)
  have hq := gaussian_pair_abs_near hv
  unfold F
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
  apply mul_le_mul_of_nonneg_left _ (gaussPdf_pos z).le
  refine (abs_log_cosh_le_for_continuity _).trans ?_
  rw [abs_mul]
  have hZ : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
  have h₁ : |v.2 + z| ≤ (|q.2| + 2) * (1 + z ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    have hh := mul_nonneg (show 0 ≤ |q.2| + 1 by positivity) (sq_nonneg z)
    nlinarith only [hZ, hq.2, hh]
  exact (mul_le_mul hq.1 h₁ (abs_nonneg _) (by positivity)).trans_eq (by unfold M; ring)

/-- The Gaussian testing slope is continuous in width and testing coordinate. -/
theorem symBinaryGaussDiv_slope_joint_continuous :
    Continuous (fun q : ℝ × ℝ => deriv (symBinaryGaussDiv q.1) q.2) := by
  let F := fun (q : ℝ × ℝ) (z : ℝ) => gaussPdf z * (q.1 * Real.tanh (q.1 * (q.2 + z)))
  have heq : (fun q : ℝ × ℝ => deriv (symBinaryGaussDiv q.1) q.2) =
      fun q => q.2 - ∫ z : ℝ, F q z := by
    funext q
    rw [(symBinaryGaussDiv_hasDerivAt_test q.1 q.2).deriv]
    simp only [gaussSmooth, F, one_mul]
  rw [heq]
  apply continuous_snd.sub
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hTan : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun _ => (Real.cosh_pos _).ne')
  have hg : Continuous gaussPdf := by unfold gaussPdf; fun_prop
  have hF (v : ℝ × ℝ) : Continuous (F v) := by
    unfold F
    exact hg.mul (continuous_const.mul (hTan.comp (by fun_prop)))
  have hV (z : ℝ) : Continuous (fun v : ℝ × ℝ => F v z) := by
    unfold F
    exact continuous_const.mul (continuous_fst.mul (hTan.comp (by fun_prop)))
  let M := |q.1| + 1
  have hdom : Integrable (fun z : ℝ => gaussPdf z * M) volume :=
    (by simpa only [sub_zero] using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M
  have hnear : ∀ᶠ v in 𝓝 q, v ∈ Metric.ball q 1 := Metric.ball_mem_nhds q zero_lt_one
  refine continuousAt_of_dominated (Eventually.of_forall fun v => (hF v).aestronglyMeasurable)
    (hnear.mono fun v hv => Eventually.of_forall fun z => ?_)
    hdom (Eventually.of_forall fun z => (hV z).continuousAt)
  unfold F
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z), abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
      (gaussian_pair_abs_near hv).1) (gaussPdf_pos z).le

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_joint_continuous,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_slope_joint_continuous] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
