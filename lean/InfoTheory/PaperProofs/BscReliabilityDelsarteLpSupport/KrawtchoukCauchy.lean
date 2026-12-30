import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarboux
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Lean.Util.CollectAxioms

/-!
# Cauchy-circle estimates for real Krawtchouk arguments

The coefficient formula uses the principal complex powers on the unit disk.
Differentiation in the real polynomial argument is justified on the fixed
integration circle before applying the same modulus estimate to both formulas.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set Filter MeasureTheory Metric Complex
open scoped Topology

private lemma realChoose_eq_ringChoose (x : ℝ) (j : ℕ) : realChoose x j = Ring.choose x j := by
  induction j with
  | zero => simp [realChoose]
  | succ j ih =>
    have hdesc : (descPochhammer ℤ (j + 1)).smeval x =
        (descPochhammer ℤ j).smeval x * (x - (j : ℝ)) := by
      simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_natCast]
    rw [Ring.descPochhammer_eq_factorial_smul_choose,
      Ring.descPochhammer_eq_factorial_smul_choose] at hdesc
    simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hdesc
    rw [realChoose, ih, div_eq_iff (show (j : ℝ) + 1 ≠ 0 by positivity)]
    apply mul_left_cancel₀ (show (j.factorial : ℝ) ≠ 0 by positivity)
    calc
      _ = (j.factorial : ℝ) * Ring.choose x j * (x - (j : ℝ)) := by ring
      _ = ((j : ℝ) + 1) * (j.factorial : ℝ) * Ring.choose x (j + 1) := hdesc.symm
      _ = _ := by ring

private def krawtchoukGenerating (n : ℕ) (x : ℝ) (u : ℂ) : ℂ :=
  (1 - u) ^ (x : ℂ) * (1 + u) ^ (((n : ℝ) - x : ℝ) : ℂ)

private def krawtchoukLogDifference (u : ℂ) : ℂ :=
  Complex.log (1 - u) - Complex.log (1 + u)

private def krawtchoukCircleCoefficient (k : ℕ) (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ u in C((0 : ℂ), r), (u ^ (k + 1))⁻¹ • f u

private lemma iteratedDeriv_one_add_cpow_zero (x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun u : ℂ => (1 + u) ^ (x : ℂ)) 0 =
      (k.factorial : ℂ) * (realChoose x k : ℂ) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (x : ℂ))).factorial_smul 1 k
  rw [realChoose_eq_ringChoose, Complex.ofReal_choose, iteratedDeriv_eq_iteratedFDeriv]
  simpa [nsmul_eq_mul, smul_eq_mul, binomialSeries] using h.symm

private lemma iteratedDeriv_one_sub_cpow_zero (x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun u : ℂ => (1 - u) ^ (x : ℂ)) 0 =
      (-1 : ℂ) ^ k * ((k.factorial : ℂ) * (realChoose x k : ℂ)) := by
  simpa only [← sub_eq_add_neg, neg_zero, smul_eq_mul, iteratedDeriv_one_add_cpow_zero] using
    (iteratedDeriv_comp_neg k (fun u : ℂ => (1 + u) ^ (x : ℂ)) 0)

private lemma iteratedDeriv_krawtchoukGenerating (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (krawtchoukGenerating n x) 0 = (k.factorial : ℂ) * (krawtchouk n k x : ℂ) := by
  have h₁ : AnalyticAt ℂ (fun u : ℂ => (1 - u) ^ (x : ℂ)) 0 := by
    have h : AnalyticAt ℂ (fun u : ℂ => (1 + u) ^ (x : ℂ)) (-(0 : ℂ)) := by
      simpa only [neg_zero] using
        (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (x : ℂ))).analyticAt
    simpa only [Function.comp_def, sub_eq_add_neg] using
      h.comp (analyticAt_id.neg : AnalyticAt ℂ (fun u : ℂ => -u) 0)
  have h₂ := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (((n : ℝ) - x : ℝ) : ℂ))).analyticAt
  unfold krawtchoukGenerating krawtchouk
  rw [iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hfact : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hplus := iteratedDeriv_one_add_cpow_zero ((n : ℝ) - x) (k - j)
  push_cast at hplus
  rw [iteratedDeriv_one_sub_cpow_zero, hplus, ← hfact]
  ring

private lemma krawtchoukGenerating_diffOn_closedBall (n : ℕ) (x : ℝ) {r : ℝ} (hr : r < 1) :
    DifferentiableOn ℂ (krawtchoukGenerating n x) (closedBall 0 r) := by
  have hd₁ : DifferentiableOn ℂ (fun u : ℂ => (1 - u) ^ (x : ℂ)) (closedBall 0 r) := by
    apply ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
    intro u hu
    have hunorm : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu).trans_lt hr
    simpa [← sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -u) (by simpa using hunorm)
  have hd₂ : DifferentiableOn ℂ (fun u : ℂ => (1 + u) ^ (((n : ℝ) - x : ℝ) : ℂ)) (closedBall 0 r) := by
    apply ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).cpow_const
    intro u hu
    exact Complex.mem_slitPlane_of_norm_lt_one ((mem_closedBall_zero_iff.mp hu).trans_lt hr)
  exact hd₁.mul hd₂

private lemma krawtchouk_eq_circleCoefficient (n k : ℕ) (x : ℝ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (krawtchouk n k x : ℂ) = krawtchoukCircleCoefficient k r (krawtchoukGenerating n x) := by
  have h := (krawtchoukGenerating_diffOn_closedBall n x hr₁).circleIntegral_one_div_sub_center_pow_smul hr₀ k
  unfold krawtchoukCircleCoefficient
  rw [show (fun u : ℂ => (u ^ (k + 1))⁻¹ • krawtchoukGenerating n x u) =
      (fun u : ℂ => (1 / (u - 0) ^ (k + 1)) • krawtchoukGenerating n x u) by simp [one_div],
    h, iteratedDeriv_krawtchoukGenerating]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero]

private lemma norm_krawtchoukCircleCoefficient_le (k : ℕ) {r C : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (h : ∀ u ∈ sphere (0 : ℂ) r, ‖f u‖ ≤ C) :
    ‖krawtchoukCircleCoefficient k r f‖ ≤ C / r ^ k := by
  unfold krawtchoukCircleCoefficient
  calc
    _ ≤ r * (C / r ^ (k + 1)) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
      intro u hu
      rw [norm_smul, norm_inv, norm_pow, mem_sphere_zero_iff_norm.mp hu, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (h u hu) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp [hr.ne']

private lemma norm_one_sub_add_bounds {u : ℂ} {r : ℝ} (hu : ‖u‖ = r) :
    (1 - r ≤ ‖1 - u‖ ∧ ‖1 - u‖ ≤ 1 + r) ∧
    (1 - r ≤ ‖1 + u‖ ∧ ‖1 + u‖ ≤ 1 + r) := by
  constructor
  · constructor
    · have h := norm_add_le (1 - u) u
      rwa [sub_add_cancel, norm_one, hu, ← sub_le_iff_le_add] at h
    · simpa only [norm_one, hu] using norm_sub_le (1 : ℂ) u
  · constructor
    · have h := norm_sub_le (1 + u) u
      rwa [add_sub_cancel_right, norm_one, hu, ← sub_le_iff_le_add] at h
    · simpa only [norm_one, hu] using norm_add_le (1 : ℂ) u

private lemma norm_krawtchoukGenerating_le {n : ℕ} {x r : ℝ} {u : ℂ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hx₀ : 0 ≤ x) (hx : x ≤ (1 / 2 - r / (1 + r ^ 2)) * (n : ℝ)) (hu : ‖u‖ = r) :
    ‖krawtchoukGenerating n x u‖ ≤ (1 - r) ^ x * (1 + r) ^ ((n : ℝ) - x) := by
  let c := u.re / r
  have hc := abs_le.mp ((Complex.abs_re_le_norm u).trans_eq hu)
  have hc₁ : -1 ≤ c := (le_div_iff₀ hr₀).mpr (by simpa using hc.1)
  have hc₂ : c ≤ 1 := (div_le_iff₀ hr₀).mpr (by simpa using hc.2)
  have hru : 2 * r * c = 2 * u.re := by dsimp [c]; field_simp [hr₀.ne']
  have hsq : r ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← hu, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hm : ‖(1 : ℂ) - u‖ ^ 2 = 1 + r ^ 2 - 2 * r * c := by
    rw [hru, hsq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hp : ‖(1 : ℂ) + u‖ ^ 2 = 1 + r ^ 2 + 2 * r * c := by
    rw [hru, hsq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hmono := cauchy_circle_modulus_max hr₀ hr₁ (Nat.cast_nonneg n) hx₀ hx hc₁ hc₂
  rw [← hm, ← hp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hmono
  have hbounds := norm_one_sub_add_bounds hu
  have ha : 0 < ‖(1 : ℂ) - u‖ := (sub_pos.mpr hr₁).trans_le hbounds.1.1
  have hb : 0 < ‖(1 : ℂ) + u‖ := (sub_pos.mpr hr₁).trans_le hbounds.2.1
  have hmr : 0 < 1 - r := sub_pos.mpr hr₁
  have hpr : 0 < 1 + r := by linarith
  rw [krawtchoukGenerating, norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real]
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _))
    (mul_pos (Real.rpow_pos_of_pos hmr _) (Real.rpow_pos_of_pos hpr _))).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ha, Real.log_rpow hb, Real.log_rpow hmr, Real.log_rpow hpr]
  norm_num at hmono
  nlinarith only [hmono]

private lemma norm_krawtchoukLogDifference_le {r : ℝ} {u : ℂ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hu : ‖u‖ = r) :
    ‖krawtchoukLogDifference u‖ ≤ Real.log ((1 + r) / (1 - r)) + Real.pi := by
  have hu_re := abs_le.mp ((Complex.abs_re_le_norm u).trans_eq hu)
  have hm_re : 0 < (1 - u).re := by simp only [Complex.sub_re, Complex.one_re]; linarith [hu_re.2]
  have hp_re : 0 < (1 + u).re := by simp only [Complex.add_re, Complex.one_re]; linarith [hu_re.1]
  have hm_arg := Complex.abs_arg_le_pi_div_two_iff.mpr hm_re.le
  have hp_arg := Complex.abs_arg_le_pi_div_two_iff.mpr hp_re.le
  have hn := norm_one_sub_add_bounds hu
  have hlo := sub_pos.mpr hr₁
  have hhi : 0 < 1 + r := by linarith
  have hLm := Real.log_le_log hlo hn.1.1
  have hLp := Real.log_le_log hlo hn.2.1
  have hUm := Real.log_le_log (hlo.trans_le hn.1.1) hn.1.2
  have hUp := Real.log_le_log (hlo.trans_le hn.2.1) hn.2.2
  have hre : |(krawtchoukLogDifference u).re| ≤ Real.log ((1 + r) / (1 - r)) := by
    unfold krawtchoukLogDifference
    rw [Complex.sub_re, Complex.log_re, Complex.log_re, Real.log_div hhi.ne' hlo.ne', abs_le]
    exact ⟨by linarith, by linarith⟩
  have him : |(krawtchoukLogDifference u).im| ≤ Real.pi := by
    unfold krawtchoukLogDifference
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    calc
      _ ≤ |(1 - u).arg| + |(1 + u).arg| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (Complex.arg (1 - u)) 0 (Complex.arg (1 + u))
      _ ≤ Real.pi := by linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)

private lemma hasDerivAt_integral_Icc_of_continuous_param {F F' : ℝ → ℝ → ℂ}
    {a b x : ℝ} (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ y θ : ℝ, HasDerivAt (fun t => F t θ) (F' y θ) y) :
    HasDerivAt (fun y => ∫ θ in Icc a b, F y θ) (∫ θ in Icc a b, F' x θ) x := by
  let T := Icc a b
  let U := ball x (1 : ℝ)
  let μ := volume.restrict T
  have hT : IsCompact T := isCompact_Icc
  have hU : IsCompact (closedBall x (1 : ℝ)) := isCompact_closedBall _ _
  have hnorm : Continuous (fun p : ℝ × ℝ => ‖F' p.1 p.2‖) := hF'.norm
  obtain ⟨B, hB⟩ := (hU.prod hT).bddAbove_image hnorm.continuousOn
  have hFt (y : ℝ) : Continuous (F y) := hF.comp (continuous_const.prodMk continuous_id)
  have hF't : Continuous (F' x) := hF'.comp (continuous_const.prodMk continuous_id)
  have hμ : ∀ᵐ θ ∂μ, θ ∈ T := ae_restrict_mem measurableSet_Icc
  have hdom : ∀ᵐ θ ∂μ, ∀ y ∈ U, ‖F' y θ‖ ≤ B := by
    filter_upwards [hμ] with θ hθ y hy
    have hpair : (y, θ) ∈ closedBall x (1 : ℝ) ×ˢ T := ⟨ball_subset_closedBall hy, hθ⟩
    exact hB (mem_image_of_mem (fun p : ℝ × ℝ => ‖F' p.1 p.2‖) hpair)
  have hconst : Integrable (fun _ : ℝ => B) μ :=
    integrableOn_const hT.measure_lt_top.ne
  have hInt : Integrable (F x) μ := (hFt x).continuousOn.integrableOn_Icc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := U) (μ := μ) (bound := fun _ : ℝ => B) (x₀ := x)
    (ball_mem_nhds _ (by norm_num)) (Eventually.of_forall fun y => (hFt y).aestronglyMeasurable)
    hInt hF't.aestronglyMeasurable hdom hconst (Eventually.of_forall fun θ y _ => hd y θ)).2

private lemma hasDerivAt_weighted_exp_integral {A B W : ℝ → ℂ} {a b x : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hW : Continuous W) :
    HasDerivAt (fun y : ℝ => ∫ θ in Icc a b, W θ * Complex.exp ((y : ℂ) * A θ + B θ))
      (∫ θ in Icc a b, W θ * (Complex.exp ((x : ℂ) * A θ + B θ) * A θ)) x := by
  let F (y θ : ℝ) := W θ * Complex.exp ((y : ℂ) * A θ + B θ)
  let F' (y θ : ℝ) := W θ * (Complex.exp ((y : ℂ) * A θ + B θ) * A θ)
  have hcoe : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
  have hExp : Continuous (fun p : ℝ × ℝ => Complex.exp ((p.1 : ℂ) * A p.2 + B p.2)) :=
    Complex.continuous_exp.comp ((hcoe.mul (hA.comp continuous_snd)).add (hB.comp continuous_snd))
  have hF : Continuous (Function.uncurry F) := (hW.comp continuous_snd).mul hExp
  have hF' : Continuous (Function.uncurry F') :=
    (hW.comp continuous_snd).mul (hExp.mul (hA.comp continuous_snd))
  have hd (y θ : ℝ) : HasDerivAt (fun t => F t θ) (F' y θ) y := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    have harg : HasDerivAt (fun t : ℝ => (t : ℂ) * A θ + B θ) (A θ) y := by
      simpa only [one_mul] using (hcast.mul_const (A θ)).add_const (B θ)
    exact harg.cexp.const_mul (W θ)
  exact hasDerivAt_integral_Icc_of_continuous_param
    (F := F) (F' := F') (a := a) (b := b) (x := x) hF hF' hd

private lemma krawtchoukCircleCoefficient_eq_integral (k : ℕ) (r : ℝ) (f : ℂ → ℂ) :
    krawtchoukCircleCoefficient k r f = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        (circleMap 0 r θ * Complex.I) * ((circleMap 0 r θ) ^ (k + 1))⁻¹ * f (circleMap 0 r θ) := by
  unfold krawtchoukCircleCoefficient
  rw [circleIntegral_def_Icc, smul_eq_mul]
  refine congrArg (fun X : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * X) ?_
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [deriv_circleMap, smul_eq_mul, mul_assoc]

private lemma hasDerivAt_krawtchoukCircleCoefficient (n k : ℕ) (x : ℝ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    HasDerivAt (fun y : ℝ => krawtchoukCircleCoefficient k r (krawtchoukGenerating n y))
      (krawtchoukCircleCoefficient k r
        (fun u => krawtchoukLogDifference u * krawtchoukGenerating n x u)) x := by
  let u := circleMap (0 : ℂ) r
  have hu : ∀ θ, ‖u θ‖ = r := fun θ => by simp [u, abs_of_pos hr₀]
  have hu₀ : ∀ θ, u θ ≠ 0 := fun θ => norm_pos_iff.mp (by rw [hu]; exact hr₀)
  have hm : ∀ θ, 1 - u θ ∈ Complex.slitPlane := fun θ => by
    simpa only [sub_eq_add_neg] using
      (Complex.mem_slitPlane_of_norm_lt_one (z := -u θ) (by simpa only [norm_neg, hu] using hr₁))
  have hp : ∀ θ, 1 + u θ ∈ Complex.slitPlane := fun θ =>
    Complex.mem_slitPlane_of_norm_lt_one (by rw [hu]; exact hr₁)
  let A (θ : ℝ) := krawtchoukLogDifference (u θ)
  let B (θ : ℝ) := (n : ℂ) * Complex.log (1 + u θ)
  let W (θ : ℝ) := (u θ * Complex.I) * ((u θ) ^ (k + 1))⁻¹
  have huc : Continuous u := continuous_circleMap _ _
  have hL₁ : Continuous (fun θ => Complex.log (1 - u θ)) := (continuous_const.sub huc).clog hm
  have hL₂ : Continuous (fun θ => Complex.log (1 + u θ)) := (continuous_const.add huc).clog hp
  have hA : Continuous A := hL₁.sub hL₂
  have hB : Continuous B := continuous_const.mul hL₂
  have hW : Continuous W := (huc.mul continuous_const).mul ((huc.pow _).inv₀ fun θ => pow_ne_zero _ (hu₀ θ))
  have heq (y θ : ℝ) : Complex.exp ((y : ℂ) * A θ + B θ) = krawtchoukGenerating n y (u θ) := by
    unfold A B krawtchoukLogDifference krawtchoukGenerating
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hm θ)),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hp θ)), ← Complex.exp_add]
    push_cast
    congr 1
    ring
  let T := Icc (0 : ℝ) (2 * Real.pi)
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hValue : (fun y : ℝ => krawtchoukCircleCoefficient k r (krawtchoukGenerating n y)) =
      (fun y : ℝ => c * ∫ θ in T, W θ * Complex.exp ((y : ℂ) * A θ + B θ)) := by
    funext y
    rw [krawtchoukCircleCoefficient_eq_integral]
    refine congrArg (fun X : ℂ => c * X) ?_
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    change W θ * krawtchoukGenerating n y (u θ) = W θ * Complex.exp ((y : ℂ) * A θ + B θ)
    rw [heq y θ]
  have hDerivative : krawtchoukCircleCoefficient k r
      (fun u => krawtchoukLogDifference u * krawtchoukGenerating n x u) =
      c * ∫ θ in T, W θ * (Complex.exp ((x : ℂ) * A θ + B θ) * A θ) := by
    rw [krawtchoukCircleCoefficient_eq_integral]
    refine congrArg (fun X : ℂ => c * X) ?_
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    change W θ * (A θ * krawtchoukGenerating n x (u θ)) =
      W θ * (Complex.exp ((x : ℂ) * A θ + B θ) * A θ)
    rw [heq x θ, mul_comm (A θ) (krawtchoukGenerating n x (u θ))]
  rw [hValue, hDerivative]
  exact (hasDerivAt_weighted_exp_integral (a := 0) (b := 2 * Real.pi) (x := x) hA hB hW).const_mul c

private lemma differentiable_realChoose (k : ℕ) : Differentiable ℝ (fun x => realChoose x k) := by
  induction k with
  | zero => simp [realChoose]
  | succ k ih =>
    change Differentiable ℝ (fun x : ℝ => realChoose x k * (x - (k : ℝ)) / ((k : ℝ) + 1))
    exact (ih.fun_mul (differentiable_id.sub_const (k : ℝ))).div_const ((k : ℝ) + 1)

private lemma deriv_krawtchouk_eq_circleCoefficient (n k : ℕ) (x : ℝ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    ((deriv (krawtchouk n k) x : ℝ) : ℂ) = krawtchoukCircleCoefficient k r
      (fun u => krawtchoukLogDifference u * krawtchoukGenerating n x u) := by
  have hdiff : Differentiable ℝ (krawtchouk n k) := by
    unfold krawtchouk
    apply Differentiable.fun_sum
    intro j _
    exact ((differentiable_realChoose j).const_mul ((-1 : ℝ) ^ j)).mul
      ((differentiable_realChoose (k - j)).comp (differentiable_id.const_sub (n : ℝ)))
  have hDeriv := (hdiff x).hasDerivAt.ofReal_comp
  have hCircle := hasDerivAt_krawtchoukCircleCoefficient n k x hr₀ hr₁
  simp_rw [← krawtchouk_eq_circleCoefficient n k _ hr₀ hr₁] at hCircle
  exact hDeriv.unique hCircle

/-- The Cauchy-circle bounds for the real Krawtchouk polynomial and its real derivative. -/
theorem krawtchouk_cauchy_circle_bounds_of_radius {n k : ℕ} {x r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hx₀ : 0 ≤ x)
    (hx : x ≤ (1 / 2 - r / (1 + r ^ 2)) * (n : ℝ)) :
    |krawtchouk n k x| ≤ (1 - r) ^ x * (1 + r) ^ ((n : ℝ) - x) / r ^ k ∧
    |deriv (krawtchouk n k) x| ≤ (Real.log ((1 + r) / (1 - r)) + Real.pi) *
      ((1 - r) ^ x * (1 + r) ^ ((n : ℝ) - x) / r ^ k) := by
  have hbound u (hu : u ∈ sphere (0 : ℂ) r) :=
    norm_krawtchoukGenerating_le hr₀ hr₁ hx₀ hx (mem_sphere_zero_iff_norm.mp hu)
  constructor
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, krawtchouk_eq_circleCoefficient n k x hr₀ hr₁]
    exact norm_krawtchoukCircleCoefficient_le k hr₀ hbound
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, deriv_krawtchouk_eq_circleCoefficient n k x hr₀ hr₁,
      ← mul_div_assoc]
    apply norm_krawtchoukCircleCoefficient_le k hr₀
    intro u hu
    rw [norm_mul]
    have hlog := norm_krawtchoukLogDifference_le hr₀ hr₁ (mem_sphere_zero_iff_norm.mp hu)
    exact mul_le_mul hlog (hbound u hu) (norm_nonneg _) ((norm_nonneg _).trans hlog)

/-- Appendix A, Cauchy-circle bounds with the printed radius and distance cutoff. -/
theorem krawtchouk_cauchy_circle_bounds {n k : ℕ} {τ x : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2) (_hk : k ≤ n)
    (hx₀ : 0 ≤ x) (hx : x ≤ (1 / 2 - Real.sqrt (τ * (1 - τ))) * (n : ℝ)) :
    let r := Real.sqrt (τ / (1 - τ))
    |krawtchouk n k x| ≤ (1 - r) ^ x * (1 + r) ^ ((n : ℝ) - x) / r ^ k ∧
    |deriv (krawtchouk n k) x| ≤ (Real.log ((1 + r) / (1 - r)) + Real.pi) *
      ((1 - r) ^ x * (1 + r) ^ ((n : ℝ) - x) / r ^ k) := by
  obtain ⟨hr₀, hr₁, hδ, _⟩ := cauchy_circle_r_identities hτ₀ hτ₁
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [hδ] at hx
  exact krawtchouk_cauchy_circle_bounds_of_radius hr₀ hr₁ hx₀ hx

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``krawtchouk_cauchy_circle_bounds_of_radius, ``krawtchouk_cauchy_circle_bounds] do
    let axs ← collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
