import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold

/-! # Width and testing derivatives of the Gaussian binary divergence -/

open scoped Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma log_cosh_abs_le_abs (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x))]
  have h : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos x) h

private lemma gaussEnvelope_integrable (M : ℝ) :
    Integrable (fun z : ℝ => (M + (M + 1) * (1 + z ^ 2)) * gaussPdf z) volume := by
  have h0 : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
  have h2 := integrable_gaussPdf_mul_quad (f := fun z : ℝ => z ^ 2) 0 1
    zero_le_one (by fun_prop : Measurable fun z : ℝ => z ^ 2) (by
      intro z
      rw [abs_of_nonneg (sq_nonneg z)]
      linarith)
  have h := (h0.const_mul (2 * M + 1)).add (h2.const_mul (M + 1))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, sub_zero]
  ring

private lemma abs_add_le_quad (t z : ℝ) : |t + z| ≤ |t| + 1 + z ^ 2 := by
  have hz : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
  exact (abs_add_le t z).trans (by linarith)

private lemma hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun v : ℝ => Real.log (Real.cosh v)) (Real.tanh x) x := by
  exact ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').congr_deriv
    (Real.tanh_eq_sinh_div_cosh x).symm

private lemma logCoshKernel_integrable (a t : ℝ) :
    Integrable (fun z : ℝ => gaussPdf z * Real.log (Real.cosh (a * (t + z)))) volume := by
  have h := integrable_gaussPdf_mul_linear (F := fun x => Real.log (Real.cosh x))
    (A := 0) (B := 1) (by norm_num) (by norm_num)
    (Real.continuous_cosh.log (fun _ => (Real.cosh_pos _).ne'))
    (fun x => by simpa only [zero_add, one_mul] using log_cosh_abs_le_abs x) a (a * t)
  exact h.congr (Eventually.of_forall fun z => by
    dsimp only
    rw [show a * (t + z) = a * t + a * z by ring])

/-- Width differentiation at a fixed testing coordinate. -/
theorem symBinaryGaussDiv_hasDerivAt_width (a t : ℝ) :
    HasDerivAt (fun u => symBinaryGaussDiv u t)
      (a - ∫ z : ℝ, gaussPdf z * ((t + z) * Real.tanh (a * (t + z)))) a := by
  let F := fun (u z : ℝ) => gaussPdf z * Real.log (Real.cosh (u * (t + z)))
  let G := fun (u z : ℝ) => gaussPdf z * ((t + z) * Real.tanh (u * (t + z)))
  have hF (u : ℝ) : Continuous (F u) := by
    unfold F
    have hg : Continuous gaussPdf := by unfold gaussPdf; fun_prop
    exact hg.mul ((by fun_prop : Continuous (fun z : ℝ => Real.cosh (u * (t + z)))).log
      (fun _ => (Real.cosh_pos _).ne'))
  have hG (u : ℝ) : Continuous (G u) := by
    unfold G
    have hg : Continuous gaussPdf := by unfold gaussPdf; fun_prop
    have htanh : Continuous Real.tanh := by
      rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun _ => (Real.cosh_pos _).ne')
    exact hg.mul ((continuous_const.add continuous_id).mul (htanh.comp (by fun_prop)))
  have hD (u z : ℝ) : HasDerivAt (fun v => F v z) (G u z) u := by
    have h := ((hasDerivAt_log_cosh (u * (t + z))).comp u ((hasDerivAt_id u).mul_const (t + z))).const_mul
      (gaussPdf z)
    exact h.congr_deriv (by unfold G; ring)
  have hbd (z u : ℝ) : ‖G u z‖ ≤ (|t| + (|t| + 1) * (1 + z ^ 2)) * gaussPdf z := by
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussPdf_pos z), mul_comm (gaussPdf z)]
    apply mul_le_mul_of_nonneg_right _ (gaussPdf_pos z).le
    calc
      _ ≤ |t + z| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le
      _ ≤ |t| + 1 + z ^ 2 := abs_add_le_quad t z
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ |t| + 1 by linarith [abs_nonneg t])
          (show 0 ≤ 1 + z ^ 2 by positivity)
        simpa only [one_mul, add_assoc] using add_le_add (show |t| ≤ |t| from le_rfl) h
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := (univ : Set ℝ))
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 a) (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
    (logCoshKernel_integrable a t) (hG a).aestronglyMeasurable
    (Eventually.of_forall fun z u _ => hbd z u) (gaussEnvelope_integrable |t|)
    (Eventually.of_forall fun z u _ => hD u z)).2
  have hQ : HasDerivAt (fun u : ℝ => t ^ 2 / 2 + u ^ 2 / 2) a a := by
    refine ((((hasDerivAt_id a).pow 2).div_const 2).const_add (t ^ 2 / 2)).congr_deriv ?_
    simp
  exact hQ.sub hI


/-- The first testing derivative is the Gaussian expectation of the binary score. -/
theorem symBinaryGaussDiv_hasDerivAt_test (a t : ℝ) :
    HasDerivAt (symBinaryGaussDiv a)
      (t - gaussSmooth (fun x => a * Real.tanh (a * x)) 1 t) t := by
  let L := fun v : ℝ => Real.log (Real.cosh (a * v))
  let S := gaussSmooth L 1
  let q := fun v : ℝ => v ^ 2 / 2 + a ^ 2 / 2
  have heq : symBinaryGaussDiv a = q - S := by
    funext v
    simp only [symBinaryGaussDiv, q, S, gaussSmooth, one_mul, L, Pi.sub_apply]
  have hL₁ : deriv L = fun v => a * Real.tanh (a * v) := by
    funext v
    have h := (hasDerivAt_log_cosh (a * v)).comp v ((hasDerivAt_id v).const_mul a)
    exact (h.congr_deriv (by ring)).deriv
  obtain ⟨hL, hbd⟩ := log_cosh_contDiff_bounds a
  obtain ⟨hS, hT⟩ := gaussSmooth_contDiff_w 0 (by positivity : 0 ≤ 256 * (|a| + 1) ^ 6)
    (hL.of_le (by norm_num)) (fun j hj hj' => hbd j hj (by omega)) 1
  have hs := congrFun (hT 1 (by omega)) t
  have hs' : HasDerivAt S (gaussSmooth (fun x => a * Real.tanh (a * x)) 1 t) t := by
    have h := (hS.differentiable (by norm_num) t).hasDerivAt
    change HasDerivAt S (deriv S t) t at h
    change iteratedDeriv 1 S t = gaussSmooth (iteratedDeriv 1 L) 1 t at hs
    rw [iteratedDeriv_one, iteratedDeriv_one, hL₁] at hs
    exact hs ▸ h
  have hq : HasDerivAt q t t := by
    refine ((((hasDerivAt_id t).pow 2).div_const 2).add_const (a ^ 2 / 2)).congr_deriv ?_
    simp
  rw [heq]
  exact hq.sub hs'

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_hasDerivAt_width,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_hasDerivAt_test] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
