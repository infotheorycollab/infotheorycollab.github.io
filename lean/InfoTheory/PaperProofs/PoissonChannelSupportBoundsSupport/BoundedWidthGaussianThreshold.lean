import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthExpansion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian transversality in Theorem 5(2)

Differentiate the normalized binary contrast under the Gaussian and unit-interval integrals.
At each positive interpolation parameter the derivative is positive by pairing opposite
arguments of the tilted Gaussian density. The endpoint limits then locate a unique simple
positive root, with a uniform positive derivative in a neighborhood of that root.
-/

open scoped Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Ioc 0 1)

private instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

private noncomputable def thresholdMeasure : Measure (ℝ × ℝ) :=
  unitMeasure.prod volume

private lemma thresholdMeasure_ae_unit :
    ∀ᵐ p ∂thresholdMeasure, p.1 ∈ Ioc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ s ∂unitMeasure, s ∈ Ioc (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc)

private noncomputable def thresholdArg (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * p.2 + a ^ 2 * p.1

private noncomputable def thresholdKernel (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussPdf p.2 * Real.tanh (thresholdArg a p)

private noncomputable def thresholdDerivKernel (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussPdf p.2 * (p.2 + 2 * a * p.1) * (Real.cosh (thresholdArg a p))⁻¹ ^ 2

private lemma hasDerivAt_tanh_cosh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from
    funext Real.tanh_eq_sinh_div_cosh]
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine h.congr_deriv ?_
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]

private lemma continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh_cosh x).continuousAt

private lemma hasDerivAt_thresholdKernel (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun x => thresholdKernel x p) (thresholdDerivKernel a p) a := by
  have harg : HasDerivAt (fun x : ℝ => thresholdArg x p) (p.2 + 2 * a * p.1) a := by
    have h := ((hasDerivAt_id a).mul_const p.2).add (((hasDerivAt_id a).pow 2).mul_const p.1)
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one, one_mul, id_eq,
      Nat.cast_ofNat] at h
    exact h
  have h := ((hasDerivAt_tanh_cosh (thresholdArg a p)).comp a harg).const_mul (gaussPdf p.2)
  refine h.congr_deriv (show _ = thresholdDerivKernel a p from ?_)
  unfold thresholdDerivKernel
  ring

private lemma thresholdKernel_continuous (a : ℝ) : Continuous (thresholdKernel a) := by
  unfold thresholdKernel thresholdArg
  exact (by unfold gaussPdf; fun_prop : Continuous (fun p : ℝ × ℝ => gaussPdf p.2)).mul
    (continuous_tanh.comp (by fun_prop))

private lemma thresholdDerivKernel_continuous' (a : ℝ) :
    Continuous (thresholdDerivKernel a) := by
  have hnorm : Continuous (fun p : ℝ × ℝ => gaussPdf p.2) := by unfold gaussPdf; fun_prop
  have hcosh : Continuous (fun p : ℝ × ℝ => Real.cosh (thresholdArg a p)) := by
    unfold thresholdArg
    fun_prop
  exact (hnorm.mul (by fun_prop)).mul ((hcosh.inv₀ (fun _ => (Real.cosh_pos _).ne')).pow 2)

private lemma thresholdDerivKernel_continuous (p : ℝ × ℝ) :
    Continuous (fun a => thresholdDerivKernel a p) := by
  have hcosh : Continuous (fun a : ℝ => Real.cosh (thresholdArg a p)) := by
    unfold thresholdArg
    fun_prop
  have hlin : Continuous (fun a : ℝ => p.2 + 2 * a * p.1) := by fun_prop
  exact (continuous_const.mul hlin).mul ((hcosh.inv₀ (fun _ => (Real.cosh_pos _).ne')).pow 2)

private lemma sq_inv_cosh_le_one (x : ℝ) : (Real.cosh x)⁻¹ ^ 2 ≤ 1 := by
  have hp := inv_nonneg.mpr (Real.cosh_pos x).le
  have hu := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]

private lemma thresholdKernel_norm_le (a : ℝ) (p : ℝ × ℝ) :
    ‖thresholdKernel a p‖ ≤ gaussPdf p.2 := by
  rw [Real.norm_eq_abs, thresholdKernel, abs_mul, abs_of_pos (gaussPdf_pos _)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one (thresholdArg a p)).le
    (gaussPdf_pos p.2).le

private lemma gaussPdf_integrable : Integrable gaussPdf volume := by
  simpa only [sub_zero] using integrable_gaussPdf_shift 0

private lemma thresholdKernel_integrable (a : ℝ) :
    Integrable (thresholdKernel a) thresholdMeasure :=
  (gaussPdf_integrable.comp_snd unitMeasure).mono'
    (thresholdKernel_continuous a).aestronglyMeasurable
    (Eventually.of_forall (thresholdKernel_norm_le a))

private lemma thresholdDerivKernel_norm_le {a A : ℝ} (ha : |a| ≤ A) (p : ℝ × ℝ)
    (hs : p.1 ∈ Ioc (0 : ℝ) 1) :
    ‖thresholdDerivKernel a p‖ ≤ gaussPdf p.2 * (|p.2| + 2 * A) := by
  have hsAbs : |p.1| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
  have hprod : |2 * a * p.1| ≤ 2 * A := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |a| * |p.1| ≤ 2 * |a| * 1 :=
        mul_le_mul_of_nonneg_left hsAbs (by positivity)
      _ ≤ 2 * A := by rw [mul_one]; linarith
  have harg := (abs_add_le p.2 (2 * a * p.1)).trans (add_le_add_right hprod _)
  rw [Real.norm_eq_abs, thresholdDerivKernel, abs_mul, abs_mul,
    abs_of_pos (gaussPdf_pos _),
    abs_of_nonneg (sq_nonneg (Real.cosh (thresholdArg a p))⁻¹)]
  calc
    gaussPdf p.2 * |p.2 + 2 * a * p.1| * (Real.cosh (thresholdArg a p))⁻¹ ^ 2
        ≤ gaussPdf p.2 * |p.2 + 2 * a * p.1| * 1 :=
      mul_le_mul_of_nonneg_left (sq_inv_cosh_le_one _)
        (mul_nonneg (gaussPdf_pos _).le (abs_nonneg _))
    _ ≤ gaussPdf p.2 * (|p.2| + 2 * A) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left harg (gaussPdf_pos _).le

private lemma thresholdDeriv_envelope_integrable {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun z : ℝ => gaussPdf z * (|z| + 2 * A)) volume := by
  have h := integrable_gaussPdf_mul_linear (F := fun z : ℝ => |z| + 2 * A)
    (A := 2 * A) (B := 1) (by positivity) (by norm_num) (by fun_prop)
    (fun z => by rw [abs_of_nonneg (by positivity), one_mul, add_comm]) 1 0
  simpa only [one_mul, zero_add] using h

private lemma thresholdDerivKernel_integrable (a : ℝ) :
    Integrable (thresholdDerivKernel a) thresholdMeasure :=
  ((thresholdDeriv_envelope_integrable (abs_nonneg a)).comp_snd unitMeasure).mono'
    (thresholdDerivKernel_continuous' a).aestronglyMeasurable
    (thresholdMeasure_ae_unit.mono (thresholdDerivKernel_norm_le le_rfl))

/-- Left-hand side of the manuscript's Gaussian threshold equation. -/
noncomputable def gaussBinaryThresholdMean (a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ z : ℝ, gaussPdf z * Real.tanh (a * z + a ^ 2 * s)

private lemma gaussBinaryThresholdMean_eq_integral (a : ℝ) :
    gaussBinaryThresholdMean a = ∫ p, thresholdKernel a p ∂thresholdMeasure := by
  rw [gaussBinaryThresholdMean, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (integral_prod (thresholdKernel a) (thresholdKernel_integrable a)).symm

private noncomputable def gaussBinaryThresholdSlope (a : ℝ) : ℝ :=
  ∫ p, thresholdDerivKernel a p ∂thresholdMeasure

private lemma threshold_abs_le_of_near {a x : ℝ} (hx : x ∈ Metric.ball a 1) :
    |x| ≤ |a| + 1 := by
  have hx' : |x - a| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
  have h := abs_add_le (x - a) a
  rw [sub_add_cancel] at h
  linarith

private lemma gaussBinaryThresholdMean_hasDerivAt (a : ℝ) :
    HasDerivAt gaussBinaryThresholdMean (gaussBinaryThresholdSlope a) a := by
  rw [show gaussBinaryThresholdMean = fun x => ∫ p, thresholdKernel x p ∂thresholdMeasure from
    funext gaussBinaryThresholdMean_eq_integral, gaussBinaryThresholdSlope]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a zero_lt_one)
    (Eventually.of_forall fun x => (thresholdKernel_continuous x).aestronglyMeasurable)
    (thresholdKernel_integrable a)
    (thresholdDerivKernel_continuous' a).aestronglyMeasurable
    (thresholdMeasure_ae_unit.mono fun p hp x hx =>
      thresholdDerivKernel_norm_le (threshold_abs_le_of_near hx) p hp)
    ((thresholdDeriv_envelope_integrable (A := |a| + 1) (by positivity)).comp_snd unitMeasure)
    (Eventually.of_forall fun p x _ => hasDerivAt_thresholdKernel x p)).2

private lemma gaussBinaryThresholdSlope_continuous : Continuous gaussBinaryThresholdSlope := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ Metric.ball a 1 := Metric.ball_mem_nhds a zero_lt_one
  exact continuousAt_of_dominated
    (Eventually.of_forall fun x => (thresholdDerivKernel_continuous' x).aestronglyMeasurable)
    (hnear.mono fun x hx =>
      thresholdMeasure_ae_unit.mono fun p hp =>
        thresholdDerivKernel_norm_le (threshold_abs_le_of_near hx) p hp)
    ((thresholdDeriv_envelope_integrable (A := |a| + 1) (by positivity)).comp_snd unitMeasure)
    (Eventually.of_forall fun p => (thresholdDerivKernel_continuous p).continuousAt)

/-- The positive first moment of the tilted Gaussian weighted by `sech²`. -/
private lemma threshold_tilted_moment_pos {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    0 < ∫ z : ℝ, gaussPdf z * (a * z + μ) * (Real.cosh (a * z + μ))⁻¹ ^ 2 := by
  let f : ℝ → ℝ := fun w => w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2))
  let norm : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hnorm : 0 < norm := by dsimp [norm]; positivity
  have hpoint (z : ℝ) :
      gaussPdf z * (a * z + μ) * (Real.cosh (a * z + μ))⁻¹ ^ 2 = norm * f (a * z + μ) := by
    unfold gaussPdf f norm
    have he : -((a * z + μ - μ) ^ 2) / (2 * a ^ 2) = -(z ^ 2) / 2 := by
      field_simp [ha.ne']; ring
    rw [he]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  apply mul_pos hnorm
  have h := Measure.integral_comp_mul_left (fun w => f (w + μ)) a
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul, integral_add_right_eq_self] at h
  rw [h]
  exact mul_pos (inv_pos.mpr ha) (stein_pairing_odd_sech_sq_pos ha hμ)

private lemma thresholdDeriv_integral_pos {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    0 < ∫ z : ℝ, thresholdDerivKernel a (s, z) := by
  let F : ℝ → ℝ := fun z => gaussPdf z * (Real.cosh (a * z + a ^ 2 * s))⁻¹ ^ 2
  have hF0 (z : ℝ) : 0 ≤ F z := mul_nonneg (gaussPdf_pos z).le (sq_nonneg _)
  have hF : Integrable F volume :=
    gaussPdf_integrable.mono' (by unfold F gaussPdf; fun_prop (disch := exact (Real.cosh_pos _).ne'))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z), ← mul_one (gaussPdf z)]
        exact mul_le_mul_of_nonneg_left (sq_inv_cosh_le_one _) (gaussPdf_pos z).le)
  let G : ℝ → ℝ := fun z => gaussPdf z * (a * z + a ^ 2 * s) *
    (Real.cosh (a * z + a ^ 2 * s))⁻¹ ^ 2
  have hG : Integrable G volume := by
    have h := integrable_gaussPdf_mul_linear (F := fun z : ℝ => |a * z + a ^ 2 * s|)
      (A := a ^ 2 * s) (B := a) (by positivity) ha.le (by fun_prop)
      (fun z => by
        rw [abs_abs]
        have ht := abs_add_le (a * z) (a ^ 2 * s)
        rw [abs_mul, abs_of_pos ha, abs_of_pos (by positivity : 0 < a ^ 2 * s)] at ht
        simpa [add_comm] using ht) 1 0
    have h' : Integrable (fun z : ℝ => gaussPdf z * |a * z + a ^ 2 * s|) volume := by
      simpa only [one_mul, zero_add] using h
    refine h'.mono' (by unfold G gaussPdf; fun_prop (disch := exact (Real.cosh_pos _).ne'))
      (Eventually.of_forall fun z => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (gaussPdf_pos _),
      abs_of_nonneg (sq_nonneg (Real.cosh (a * z + a ^ 2 * s))⁻¹)]
    exact mul_le_of_le_one_right (mul_nonneg (gaussPdf_pos _).le (abs_nonneg _))
      (sq_inv_cosh_le_one _)
  have hpoint (z : ℝ) : thresholdDerivKernel a (s, z) = (a * s) * F z + a⁻¹ * G z := by
    dsimp [thresholdDerivKernel, thresholdArg, F, G]
    field_simp [ha.ne']
    ring
  simp_rw [hpoint]
  rw [integral_add (hF.const_mul _) (hG.const_mul _), integral_const_mul, integral_const_mul]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (integral_nonneg hF0))
    (mul_pos (inv_pos.mpr ha) (threshold_tilted_moment_pos ha (by positivity)))

private lemma gaussBinaryThresholdSlope_pos {a : ℝ} (ha : 0 < a) :
    0 < gaussBinaryThresholdSlope a := by
  rw [gaussBinaryThresholdSlope, thresholdMeasure,
    integral_prod _ (thresholdDerivKernel_integrable a)]
  let S : ℝ → ℝ := fun s => ∫ z : ℝ, thresholdDerivKernel a (s, z)
  have hS (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < S s :=
    thresholdDeriv_integral_pos ha hs.1
  have hSi : IntegrableOn S (Ioc 0 1) volume :=
    (thresholdDerivKernel_integrable a).integral_prod_left
  change 0 < ∫ s in Ioc (0 : ℝ) 1, S s
  have hS0 : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ S s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hS s hs).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hS0 hSi).mpr ?_
  have inter_eq : Function.support S ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 :=
    Set.inter_eq_self_of_subset_right fun s hs => (hS s hs).ne'
  rw [inter_eq, Real.volume_Ioc]
  norm_num

private lemma gaussBinaryThresholdMean_strictMono :
    StrictMonoOn gaussBinaryThresholdMean (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · exact (fun a _ => (gaussBinaryThresholdMean_hasDerivAt a).continuousAt.continuousWithinAt)
  · intro a ha
    rw [(gaussBinaryThresholdMean_hasDerivAt a).deriv]
    exact gaussBinaryThresholdSlope_pos (interior_subset ha)

private lemma tanh_tendsto_one_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have hrat := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have he (x : ℝ) : (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) = Real.tanh x := by
    have hsc : Real.exp (-(2 * x)) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) =
          ((1 - Real.exp (-(2 * x))) * Real.exp x) /
            ((1 + Real.exp (-(2 * x))) * Real.exp x) :=
        (mul_div_mul_right _ _ (Real.exp_pos x).ne').symm
      _ = Real.tanh x := by simp only [sub_mul, add_mul, one_mul, hsc, Real.tanh_eq]
  change Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
    atTop (𝓝 ((1 - 0) / (1 + 0))) at hrat
  exact (by simpa only [div_one, sub_zero, add_zero] using hrat : Tendsto
    (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
    atTop (𝓝 1)).congr he

private lemma thresholdArg_tendsto_atTop (p : ℝ × ℝ) (hp : 0 < p.1) :
    Tendsto (fun a => thresholdArg a p) atTop atTop := by
  have hlin : Tendsto (fun a : ℝ => p.1 * a + p.2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hp)
  exact (tendsto_id.atTop_mul_atTop₀ hlin).congr
    (fun a => by simp only [id_eq, thresholdArg]; ring)

private lemma gaussBinaryThresholdMean_tendsto_one :
    Tendsto gaussBinaryThresholdMean atTop (𝓝 1) := by
  have hnorm : ∫ p : ℝ × ℝ, gaussPdf p.2 ∂thresholdMeasure = 1 := by
    rw [thresholdMeasure, integral_prod _ (gaussPdf_integrable.comp_snd unitMeasure)]
    simp only [integral_gaussPdf_eq_one, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, unitMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  rw [show gaussBinaryThresholdMean = fun x => ∫ p, thresholdKernel x p ∂thresholdMeasure from
    funext gaussBinaryThresholdMean_eq_integral, ← hnorm]
  exact tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ => gaussPdf p.2)
    (Eventually.of_forall fun a => (thresholdKernel_continuous a).aestronglyMeasurable)
    (Eventually.of_forall fun a => Eventually.of_forall (thresholdKernel_norm_le a))
    (gaussPdf_integrable.comp_snd unitMeasure)
    (thresholdMeasure_ae_unit.mono fun p hp => by
      simpa only [thresholdKernel, Function.comp_apply, mul_one] using
        (tanh_tendsto_one_atTop.comp (thresholdArg_tendsto_atTop p hp.1)).const_mul (gaussPdf p.2))

private lemma gaussBinaryThresholdMean_zero : gaussBinaryThresholdMean 0 = 0 := by
  simp [gaussBinaryThresholdMean]

/-- The Gaussian binary threshold equation has a unique positive solution. -/
theorem gaussBinaryThresholdMean_existsUnique :
    ∃! a : ℝ, 0 < a ∧ gaussBinaryThresholdMean a = 1 / 2 := by
  have h := gaussBinaryThresholdMean_tendsto_one.eventually
    (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨top, htop, htopG⟩ := ((eventually_gt_atTop (0 : ℝ)).and h).exists
  obtain ⟨a, ha, haG⟩ := intermediate_value_Icc htop.le
    (fun x _ => (gaussBinaryThresholdMean_hasDerivAt x).continuousAt.continuousWithinAt)
    (show (1 / 2 : ℝ) ∈ Icc (gaussBinaryThresholdMean 0) (gaussBinaryThresholdMean top) from
      ⟨by rw [gaussBinaryThresholdMean_zero]; norm_num, htopG.le⟩)
  have haPos : 0 < a := by
    refine lt_of_le_of_ne ha.1 ?_
    intro hEq
    rw [← hEq, gaussBinaryThresholdMean_zero] at haG
    norm_num at haG
  exact ⟨a, ⟨haPos, haG⟩, fun b hb =>
    gaussBinaryThresholdMean_strictMono.injOn hb.1 haPos (hb.2.trans haG.symm)⟩

private lemma gauss_log_cosh_integrable (a b : ℝ) :
    Integrable (fun z : ℝ => gaussPdf z * Real.log (Real.cosh (a * z + b))) volume := by
  have hbound (x : ℝ) : |Real.log (Real.cosh x)| ≤ 0 + 1 * |x| := by
    have hcosh_lo := Real.one_le_cosh x
    have hcosh_hi : Real.cosh x ≤ Real.exp |x| := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_le_exp.mpr (le_abs_self x)
      have h₂ := Real.exp_le_exp.mpr (neg_le_abs x)
      linarith
    rw [abs_of_nonneg (Real.log_nonneg hcosh_lo), zero_add, one_mul]
    calc
      Real.log (Real.cosh x) ≤ Real.log (Real.exp |x|) :=
        Real.log_le_log (Real.cosh_pos x) hcosh_hi
      _ = |x| := Real.log_exp _
  have hcont : Continuous (fun x : ℝ => Real.log (Real.cosh x)) :=
    Real.continuous_cosh.log (fun _ => (Real.cosh_pos _).ne')
  have h := integrable_gaussPdf_mul_linear (F := fun x => Real.log (Real.cosh x))
    (A := 0) (B := 1) (by norm_num) (by norm_num)
    hcont hbound a b
  simpa only [add_comm b] using h

/-- The divergence against a symmetric Gaussian binary prior is even in the input. -/
lemma symBinaryGaussDiv_neg (a t : ℝ) :
    symBinaryGaussDiv a (-t) = symBinaryGaussDiv a t := by
  unfold symBinaryGaussDiv
  rw [neg_sq]
  apply congrArg (fun v : ℝ => t ^ 2 / 2 + a ^ 2 / 2 - v)
  rw [← MeasureTheory.integral_neg_eq_self
    (fun z : ℝ => gaussPdf z * Real.log (Real.cosh (a * (-t + z)))) volume]
  apply integral_congr_ae
  filter_upwards [] with z
  have hg : gaussPdf (-z) = gaussPdf z := by simp only [gaussPdf, neg_sq]
  rw [hg, show a * (-t + -z) = -(a * (t + z)) by ring, Real.cosh_neg]

private lemma thresholdKernel_interval_integral (a z : ℝ) :
    a ^ 2 * (∫ s in (0 : ℝ)..1, thresholdKernel a (s, z)) =
      gaussPdf z * (Real.log (Real.cosh (a * z + a ^ 2)) - Real.log (Real.cosh (a * z))) := by
  let f : ℝ → ℝ := fun s => Real.log (Real.cosh (a * z + a ^ 2 * s))
  have hderiv (s : ℝ) : HasDerivAt f (a ^ 2 * Real.tanh (a * z + a ^ 2 * s)) s := by
    have h := (Real.hasDerivAt_cosh (a * z + a ^ 2 * s)).log
      (Real.cosh_pos _).ne'
    have h' : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh (a * z + a ^ 2 * s))
        (a * z + a ^ 2 * s) := h.congr_deriv (Real.tanh_eq_sinh_div_cosh _).symm
    have harg : HasDerivAt (fun x : ℝ => a * z + a ^ 2 * x) (a ^ 2) s := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id s).const_mul (a ^ 2)).const_add (a * z))
    exact (h'.comp s harg).congr_deriv (mul_comm _ _)
  have hcont : Continuous (fun s : ℝ => a ^ 2 * Real.tanh (a * z + a ^ 2 * s)) :=
    continuous_const.mul (continuous_tanh.comp (by fun_prop))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 1)
  have hmul :
      (∫ s in (0 : ℝ)..1, a ^ 2 * thresholdKernel a (s, z)) =
        ∫ s in (0 : ℝ)..1, gaussPdf z * (a ^ 2 * Real.tanh (a * z + a ^ 2 * s)) := by
    apply intervalIntegral.integral_congr
    intro s _
    unfold thresholdKernel thresholdArg
    ring
  rw [← intervalIntegral.integral_const_mul, hmul, intervalIntegral.integral_const_mul, hFTC]
  simp [f]

/-- The signed Gaussian binary contrast is the normalized threshold equation times `a²`. -/
theorem symBinaryGaussContrast_eq_thresholdMean (a : ℝ) :
    symBinaryGaussContrast a = a ^ 2 * (gaussBinaryThresholdMean a - 1 / 2) := by
  have hswap : gaussBinaryThresholdMean a =
      ∫ z : ℝ, ∫ s in (0 : ℝ)..1, thresholdKernel a (s, z) := by
    rw [gaussBinaryThresholdMean_eq_integral, thresholdMeasure,
      integral_prod_symm _ (thresholdKernel_integrable a)]
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), unitMeasure]
  have h1 := gauss_log_cosh_integrable a (a ^ 2)
  have h0 := gauss_log_cosh_integrable a 0
  have heval : a ^ 2 * gaussBinaryThresholdMean a =
      (∫ z : ℝ, gaussPdf z * Real.log (Real.cosh (a * z + a ^ 2))) -
        ∫ z : ℝ, gaussPdf z * Real.log (Real.cosh (a * z)) := by
    rw [hswap, ← integral_const_mul]
    calc
      (∫ z : ℝ, a ^ 2 * (∫ s in (0 : ℝ)..1, thresholdKernel a (s, z))) =
          ∫ z : ℝ, gaussPdf z *
            (Real.log (Real.cosh (a * z + a ^ 2)) - Real.log (Real.cosh (a * z))) :=
        integral_congr_ae (Eventually.of_forall (thresholdKernel_interval_integral a))
      _ = _ := by
        simp_rw [mul_sub]
        simpa only [add_zero] using integral_sub h1 h0
  rw [symBinaryGaussContrast, symBinaryGaussDiv_neg]
  unfold symBinaryGaussDiv
  have hshift : (fun z : ℝ => gaussPdf z * Real.log (Real.cosh (a * (a + z)))) =
      fun z => gaussPdf z * Real.log (Real.cosh (a * z + a ^ 2)) := by
    ext z
    rw [show a * (a + z) = a * z + a ^ 2 by ring]
  rw [hshift]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
  linarith [show a ^ 2 * (gaussBinaryThresholdMean a - 1 / 2) =
    a ^ 2 * gaussBinaryThresholdMean a - a ^ 2 / 2 by ring]

private noncomputable def gaussBinaryContrastSlope (a : ℝ) : ℝ :=
  2 * a * (gaussBinaryThresholdMean a - 1 / 2) + a ^ 2 * gaussBinaryThresholdSlope a

private lemma symBinaryGaussContrast_hasDerivAt (a : ℝ) :
    HasDerivAt symBinaryGaussContrast (gaussBinaryContrastSlope a) a := by
  have hEq : symBinaryGaussContrast = fun x => x ^ 2 * (gaussBinaryThresholdMean x - 1 / 2) :=
    funext symBinaryGaussContrast_eq_thresholdMean
  rw [hEq]
  have hd := ((hasDerivAt_id a).pow 2).mul
    ((gaussBinaryThresholdMean_hasDerivAt a).sub_const (1 / 2))
  rw [show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one] at hd
  exact hd

/-- Existence, uniqueness and strict transversality of the positive Gaussian contrast root. -/
theorem symBinaryGaussContrast_unique_transverse :
    ∃ a : ℝ, 0 < a ∧ symBinaryGaussContrast a = 0 ∧
      (∀ x : ℝ, 0 < x → symBinaryGaussContrast x = 0 → x = a) ∧
      0 < deriv symBinaryGaussContrast a := by
  obtain ⟨a, ⟨ha, haG⟩, huniq⟩ := gaussBinaryThresholdMean_existsUnique
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · rw [symBinaryGaussContrast_eq_thresholdMean, haG, sub_self, mul_zero]
  · intro x hx hx0
    rw [symBinaryGaussContrast_eq_thresholdMean, mul_eq_zero] at hx0
    exact huniq x ⟨hx, sub_eq_zero.mp (hx0.resolve_left (pow_ne_zero 2 hx.ne'))⟩
  · rw [(symBinaryGaussContrast_hasDerivAt a).deriv, gaussBinaryContrastSlope,
      haG, sub_self, mul_zero, zero_add]
    exact mul_pos (pow_pos ha _) (gaussBinaryThresholdSlope_pos ha)

/-- The Gaussian contrast changes from negative to positive at its positive root. -/
theorem symBinaryGaussContrast_sign_of_root {aStar a : ℝ}
    (hStar : 0 < aStar) (ha : 0 < a) (hroot : symBinaryGaussContrast aStar = 0) :
    (symBinaryGaussContrast a < 0 ↔ a < aStar) ∧
      (0 < symBinaryGaussContrast a ↔ aStar < a) := by
  have h₀ : gaussBinaryThresholdMean aStar = 1 / 2 := by
    rw [symBinaryGaussContrast_eq_thresholdMean, mul_eq_zero] at hroot
    exact sub_eq_zero.mp (hroot.resolve_left (pow_ne_zero 2 hStar.ne'))
  have hm := gaussBinaryThresholdMean_strictMono
  rw [symBinaryGaussContrast_eq_thresholdMean, ← h₀]
  have hSq := sq_pos_of_pos ha
  constructor
  · constructor
    · intro h
      by_contra! haStar
      exact h.not_ge (mul_nonneg hSq.le (sub_nonneg.mpr (hm.monotoneOn hStar ha haStar)))
    · intro haStar
      exact mul_neg_of_pos_of_neg hSq (sub_neg.mpr (hm ha hStar haStar))
  · rw [mul_pos_iff_of_pos_left hSq, sub_pos]
    exact (hm.lt_iff_lt hStar ha)

/-- A neighborhood of the Gaussian threshold on which its contrast has uniformly positive
derivative. These are the Gaussian-side hypotheses of the Poisson perturbation estimate. -/
theorem symBinaryGaussContrast_transverse_local :
    ∃ a δ c : ℝ, 0 < a ∧ 0 < δ ∧ 0 < a - δ ∧ 0 < c ∧
      symBinaryGaussContrast a = 0 ∧
      ContinuousOn symBinaryGaussContrast (Icc (a - δ) (a + δ)) ∧
      ∀ x ∈ Ioo (a - δ) (a + δ),
        HasDerivAt symBinaryGaussContrast (deriv symBinaryGaussContrast x) x ∧
          c ≤ deriv symBinaryGaussContrast x := by
  obtain ⟨a, ha, ha0, _, hderiv⟩ := symBinaryGaussContrast_unique_transverse
  have hmean : Continuous gaussBinaryThresholdMean :=
    continuous_iff_continuousAt.mpr fun x => (gaussBinaryThresholdMean_hasDerivAt x).continuousAt
  have hslope : Continuous gaussBinaryContrastSlope := by
    unfold gaussBinaryContrastSlope
    exact ((continuous_const.mul continuous_id).mul (hmean.sub continuous_const)).add
      ((continuous_id.pow _).mul gaussBinaryThresholdSlope_continuous)
  let c := deriv symBinaryGaussContrast a / 2
  have hc : 0 < c := by unfold c; positivity
  have hca : c < gaussBinaryContrastSlope a := by
    rw [← (symBinaryGaussContrast_hasDerivAt a).deriv]
    unfold c
    linarith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hslope.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hca))
  let δ := min (r / 2) (a / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : δ ≤ a / 2 := min_le_right _ _
  have hδr : δ ≤ r / 2 := min_le_left _ _
  refine ⟨a, δ, c, ha, hδ, by linarith, hc, ha0, ?_, ?_⟩
  · exact fun x _ => (symBinaryGaussContrast_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    have hmem : x ∈ Metric.ball a r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := symBinaryGaussContrast_hasDerivAt x
    rw [hd.deriv]
    exact ⟨hd, (show c < gaussBinaryContrastSlope x from hsub hmem).le⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gaussBinaryThresholdMean_existsUnique,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_neg,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrast_eq_thresholdMean,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrast_unique_transverse,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrast_sign_of_root,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrast_transverse_local] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
