import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianWidthDerivative
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContactGeometry

/-! # The derivative of the Gaussian central contrast along varying widths -/

open scoped Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma gaussian_log_cosh_diagonal_integrable (a : ℝ) :
    Integrable (fun z : ℝ => gaussPdf z * Real.log (Real.cosh (a * (a + z)))) volume := by
  have hC : Continuous (fun x : ℝ => Real.log (Real.cosh x)) :=
    Real.continuous_cosh.log (fun _ => (Real.cosh_pos _).ne')
  have hB (x : ℝ) : |Real.log (Real.cosh x)| ≤ 0 + 1 * |x| := by
    have h : Real.cosh x ≤ Real.exp |x| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
    rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x)), zero_add, one_mul]
    simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos x) h
  have h := integrable_gaussPdf_mul_linear (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) hC hB a (a * a)
  exact h.congr (Eventually.of_forall fun z => by dsimp only; congr 3; ring)

private lemma symBinaryGaussDiv_diagonal_hasDerivAt (a : ℝ) :
    HasDerivAt (fun v => symBinaryGaussDiv v v)
      (2 * a - ∫ z : ℝ, gaussPdf z * ((2 * a + z) * Real.tanh (a * (a + z)))) a := by
  let F := fun (v z : ℝ) => gaussPdf z * Real.log (Real.cosh (v * (v + z)))
  let G := fun (v z : ℝ) => gaussPdf z * ((2 * v + z) * Real.tanh (v * (v + z)))
  have hg : Continuous gaussPdf := by unfold gaussPdf; fun_prop
  have hTan : Continuous Real.tanh := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun _ => (Real.cosh_pos _).ne')
  have hF (v : ℝ) : Continuous (F v) := by
    unfold F
    exact hg.mul ((by fun_prop : Continuous fun z : ℝ => Real.cosh (v * (v + z))).log
      (fun _ => (Real.cosh_pos _).ne'))
  have hG (v : ℝ) : Continuous (G v) := by
    unfold G
    exact hg.mul ((continuous_const.add continuous_id).mul (hTan.comp (by fun_prop)))
  have hD (v z : ℝ) : HasDerivAt (fun u => F u z) (G v z) v := by
    have hp : HasDerivAt (fun u : ℝ => u * (u + z)) (2 * v + z) v := by
      refine ((hasDerivAt_id v).mul ((hasDerivAt_id v).add_const z)).congr_deriv ?_
      simp
      ring
    have hL := ((Real.hasDerivAt_cosh (v * (v + z))).log (Real.cosh_pos _).ne').congr_deriv
      (Real.tanh_eq_sinh_div_cosh _).symm
    have h := (hL.comp v hp).const_mul (gaussPdf z)
    exact h.congr_deriv (by unfold G; ring)
  let M := 2 * (|a| + 1) + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hbound (z v : ℝ) (hv : v ∈ Metric.ball a 1) :
      ‖G v z‖ ≤ gaussPdf z * (M * (1 + z ^ 2)) := by
    have hv' : |v - a| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hv
    have hvabs : |v| ≤ |a| + 1 := by
      have h := abs_add_le (v - a) a
      rw [sub_add_cancel] at h
      linarith only [h, hv']
    have hz : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z), abs_mul]
    apply mul_le_mul_of_nonneg_left _ (gaussPdf_pos z).le
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold M
    nlinarith only [hvabs, hz, mul_nonneg (abs_nonneg a) (sq_nonneg z), sq_nonneg z]
  have hInt : Integrable (fun z : ℝ => gaussPdf z * (M * (1 + z ^ 2))) volume := by
    have hnonneg (z : ℝ) : 0 ≤ M * (1 + z ^ 2) := by positivity
    have h := integrable_gaussPdf_mul_quad (f := fun z : ℝ => M * (1 + z ^ 2))
      0 M hM (by fun_prop) (fun z => by rw [abs_of_nonneg (hnonneg z)])
    simpa only [sub_zero] using h
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a zero_lt_one)
    (Eventually.of_forall fun v => (hF v).aestronglyMeasurable)
    (gaussian_log_cosh_diagonal_integrable a) (hG a).aestronglyMeasurable
    (Eventually.of_forall fun z v hv => hbound z v hv) hInt
    (Eventually.of_forall fun z v _ => hD v z)).2
  have hQ : HasDerivAt (fun v : ℝ => v ^ 2 / 2 + v ^ 2 / 2) (2 * a) a := by
    refine (((hasDerivAt_id a).pow 2).div_const 2 |>.add
      (((hasDerivAt_id a).pow 2).div_const 2)).congr_deriv ?_
    simp
    ring
  exact hQ.sub hI

private lemma gaussian_diag_derivative_eq_parts (a : ℝ) :
    deriv (fun v => symBinaryGaussDiv v v) a =
      deriv (fun v => symBinaryGaussDiv v a) a + deriv (symBinaryGaussDiv a) a := by
  let T := fun z : ℝ => Real.tanh (a * (a + z))
  rw [(symBinaryGaussDiv_diagonal_hasDerivAt a).deriv,
    (symBinaryGaussDiv_hasDerivAt_width a a).deriv, (symBinaryGaussDiv_hasDerivAt_test a a).deriv]
  simp only [gaussSmooth, one_mul]
  change 2 * a - (∫ z : ℝ, gaussPdf z * ((2 * a + z) * T z)) =
    (a - ∫ z : ℝ, gaussPdf z * ((a + z) * T z)) +
      (a - ∫ z : ℝ, gaussPdf z * (a * T z))
  have hTc : Continuous T := by
    unfold T
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact (by fun_prop : Continuous (fun z : ℝ => Real.sinh (a * (a + z)))).div
      (by fun_prop) (fun _ => (Real.cosh_pos _).ne')
  have htBd (z : ℝ) : |T z| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hInt : Integrable (fun z => gaussPdf z * T z) volume := by
    simpa only [sub_zero] using integrable_gaussPdf_mul_quad 0 1 zero_le_one hTc.measurable
      (fun z => (htBd z).trans (by nlinarith [sq_nonneg z]))
  have hInt₁ : Integrable (fun z => gaussPdf z * ((a + z) * T z)) volume := by
    have hC : Continuous (fun z : ℝ => (a + z) * T z) :=
      (continuous_const.add continuous_id).mul hTc
    have h := integrable_gaussPdf_mul_quad 0 (|a| + 1) (by positivity) hC.measurable
      (fun z => by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (htBd z)).trans
          ((abs_add_le _ _).trans ?_)
        nlinarith only [sq_nonneg (|z| - 1 / 2), sq_abs z, sq_nonneg z,
          mul_nonneg (abs_nonneg a) (sq_nonneg z)])
    simpa only [sub_zero] using h
  have hInt₂ : Integrable (fun z => gaussPdf z * (a * T z)) volume := by
    exact (hInt.const_mul a).congr (Eventually.of_forall fun z => by ring)
  have hEq (z : ℝ) : gaussPdf z * ((2 * a + z) * T z) =
      gaussPdf z * ((a + z) * T z) + gaussPdf z * (a * T z) := by ring
  simp_rw [hEq]
  rw [integral_add hInt₁ hInt₂]
  ring

/-- The derivative of the optimized Gaussian central contrast is the
fixed-testing-coordinate width term minus the two moving endpoint terms. -/
theorem symBinaryGaussContrast_deriv_eq_width_parts (a : ℝ) :
    let w := fun t => deriv (fun x => symBinaryGaussDiv x t) a
    let s := deriv (symBinaryGaussDiv a)
    deriv symBinaryGaussContrast a =
      w 0 - (w a + w (-a) + s a - s (-a)) / 2 := by
  intro w s
  have hE : symBinaryGaussContrast = (fun x => symBinaryGaussDiv x 0) -
      (fun x => symBinaryGaussDiv x x) := by
    funext x
    unfold symBinaryGaussContrast
    rw [symBinaryGaussDiv_neg]
    simp only [Pi.sub_apply]
    ring
  have h₁ := ((symBinaryGaussDiv_hasDerivAt_width a 0).differentiableAt.hasDerivAt)
  have h₂ := ((symBinaryGaussDiv_diagonal_hasDerivAt a).differentiableAt.hasDerivAt)
  rw [hE, (h₁.sub h₂).deriv, gaussian_diag_derivative_eq_parts]
  have hw : w (-a) = w a := by
    unfold w
    simp_rw [symBinaryGaussDiv_neg]
  have hs : s (-a) = -s a := by
    let D := symBinaryGaussDiv a
    have hd := (symBinaryGaussDiv_hasDerivAt_test a (-a)).differentiableAt.hasDerivAt
    have h := hd.comp a (hasDerivAt_neg' a)
    have he : D ∘ Neg.neg = D := funext (symBinaryGaussDiv_neg a)
    change HasDerivAt (D ∘ Neg.neg) (s (-a) * (-1)) a at h
    rw [he] at h
    have h' := h.deriv
    change s a = s (-a) * (-1) at h'
    linarith only [h']
  rw [hw, hs]
  unfold w s
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrast_deriv_eq_width_parts
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
