import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold
import Mathlib.Analysis.Convex.Deriv

/-!
# Gaussian binary contact geometry

The second derivative of the Gaussian binary divergence increases strictly on
the positive half-line. This determines the only possible contacts on the
amplitude interval and gives the edge slope and midpoint curvature at the first transition.
-/

open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma gaussSmooth_odd_pos {F : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hF : Continuous F) (hbd : ∀ x, |F x| ≤ 1)
    (hodd : ∀ x, F (-x) = -F x) (hpos : ∀ x, 0 < x → 0 < F x) :
    0 < gaussSmooth F 1 t := by
  let f := fun x : ℝ => gaussPdf (x - t) * F x
  have hf : Integrable f volume := by
    have hcont : Continuous f := by
      unfold f
      exact (by unfold gaussPdf; fun_prop : Continuous fun x : ℝ => gaussPdf (x - t)).mul hF
    refine (integrable_gaussPdf_shift t).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, show f x = gaussPdf (x - t) * F x from rfl, abs_mul,
      abs_of_pos (gaussPdf_pos _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbd x) (gaussPdf_pos (x - t)).le
  have hshift : gaussSmooth F 1 t = ∫ x : ℝ, f x := by
    have h := integral_add_right_eq_self (μ := volume) f t
    unfold gaussSmooth
    simp only [f, add_sub_cancel_right, one_mul] at h ⊢
    simpa only [add_comm] using h
  rw [hshift]
  have hsplit : ∫ x : ℝ, f x = ∫ x in Ioi (0 : ℝ), f x + f (-x) := by
    have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
    rw [← setIntegral_univ, huniv, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn]
    have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f (-x) := by
      have h := integral_comp_neg_Ioi (f := f) (c := (0 : ℝ))
      rw [neg_zero] at h
      exact h.symm
    rw [hneg, add_comm, integral_add hf.integrableOn hf.comp_neg.integrableOn]
  rw [hsplit]
  let g := fun x : ℝ => f x + f (-x)
  have hgp (x : ℝ) (hx : 0 < x) : 0 < g x := by
    have hpdf : gaussPdf (-x - t) < gaussPdf (x - t) := by
      unfold gaussPdf
      apply mul_lt_mul_of_pos_left
      · exact Real.exp_lt_exp.mpr (by nlinarith)
      · positivity
    have he : g x = F x * (gaussPdf (x - t) - gaussPdf (-x - t)) := by
      unfold g f
      rw [hodd]
      ring
    rw [he]
    exact mul_pos (hpos x hx) (sub_pos.mpr hpdf)
  change 0 < ∫ x in Ioi (0 : ℝ), g x
  have hgi : IntegrableOn g (Ioi 0) volume := hf.integrableOn.add hf.comp_neg.integrableOn
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hgp x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnn hgi).2
  rw [Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support g from
    fun x hx => (hgp x hx).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private lemma hasDerivAt_tanh_sech_sq (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]

/-- The binary Gaussian divergence is smooth enough for the contact derivative tests. -/
theorem symBinaryGaussDiv_contDiff_three (a : ℝ) : ContDiff ℝ 3 (symBinaryGaussDiv a) := by
  let L := fun x : ℝ => Real.log (Real.cosh (a * x))
  obtain ⟨hL, hLbd⟩ := log_cosh_contDiff_bounds a
  have hS := (gaussSmooth_contDiff_w 2 (by positivity : 0 ≤ 256 * (|a| + 1) ^ 6)
    (hL.of_le (by norm_num)) (fun j hj hj' => hLbd j hj (by omega)) 1).1
  have hEq : symBinaryGaussDiv a = fun x => x ^ 2 / 2 + a ^ 2 / 2 - gaussSmooth L 1 x := by
    funext x
    simp only [symBinaryGaussDiv, gaussSmooth, one_mul, L]
  rw [hEq]
  exact (((contDiff_id.pow 2).div_const 2).add contDiff_const).sub hS

private lemma symBinaryGaussDiv_third_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < iteratedDeriv 3 (symBinaryGaussDiv a) t := by
  let L := fun x : ℝ => Real.log (Real.cosh (a * x))
  let J := fun x : ℝ => Real.tanh (a * x) * (Real.cosh (a * x))⁻¹ ^ 2
  let S := gaussSmooth L 1
  have hC (x : ℝ) : HasDerivAt (fun x => Real.cosh (a * x)) (Real.sinh (a * x) * a) x := by
    have h := (Real.hasDerivAt_cosh (a * x)).comp x ((hasDerivAt_id x).const_mul a)
    change HasDerivAt (fun y => Real.cosh (a * y)) (Real.sinh (a * x) * (a * 1)) x at h
    simpa only [mul_one] using h
  have hL₁ : deriv L = fun x : ℝ => a * Real.tanh (a * x) := by
    funext x
    exact ((hC x).log (Real.cosh_pos _).ne').congr_deriv
      (by rw [Real.tanh_eq_sinh_div_cosh]; ring) |>.deriv
  have hL₂ : deriv (deriv L) = fun x : ℝ => a ^ 2 * (Real.cosh (a * x))⁻¹ ^ 2 := by
    funext x
    rw [hL₁]
    have h := ((hasDerivAt_tanh_sech_sq (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul a
    exact (h.congr_deriv (by ring)).deriv
  have hL₃ : iteratedDeriv 3 L = fun x : ℝ => -(2 * a ^ 3) * J x := by
    funext x
    rw [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ (n := 2),
      show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ (n := 1), iteratedDeriv_one, hL₂]
    have hcosh := (Real.cosh_pos (a * x)).ne'
    have h := (((hC x).inv hcosh).pow 2).const_mul (a ^ 2)
    refine (h.congr_deriv ?_).deriv
    unfold J
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [Pi.inv_apply, show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
    field_simp [hcosh]
    ring
  have hJcont : Continuous J := by
    have htanh : Continuous Real.tanh :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh_sech_sq x).continuousAt
    have harg : Continuous (fun x : ℝ => a * x) := by fun_prop
    exact (htanh.comp harg).mul (((Real.continuous_cosh.comp harg).inv₀
      (fun _ => (Real.cosh_pos _).ne')).pow 2)
  have hJbd (x : ℝ) : |J x| ≤ 1 := by
    rw [show J x = Real.tanh (a * x) * (Real.cosh (a * x))⁻¹ ^ 2 from rfl, abs_mul,
      abs_of_nonneg (sq_nonneg (Real.cosh (a * x))⁻¹)]
    have h := pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos (a * x)).le)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh (a * x))) (n := 2)
    simpa only [one_mul] using mul_le_mul (Real.abs_tanh_lt_one (a * x)).le h (sq_nonneg _) zero_le_one
  have hJodd (x : ℝ) : J (-x) = -J x := by
    unfold J
    rw [mul_neg, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_neg, Real.cosh_neg, neg_div, neg_mul]
  have hJpos (x : ℝ) (hx : 0 < x) : 0 < J x := by
    unfold J
    rw [Real.tanh_eq_sinh_div_cosh]
    refine mul_pos (div_pos ?_ (Real.cosh_pos _)) (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _)))
    exact Real.sinh_pos_iff.mpr (mul_pos ha hx)
  obtain ⟨hLcd, hbd⟩ := log_cosh_contDiff_bounds a
  obtain ⟨hS, hSderiv⟩ := gaussSmooth_contDiff_w 2 (by positivity : 0 ≤ 256 * (|a| + 1) ^ 6)
    (hLcd.of_le (by norm_num)) (fun j hj hj' => hbd j hj (by omega)) 1
  have hSd : ContDiff ℝ 2 (deriv S) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) S from hS)).2.2
  have hSdd : ContDiff ℝ 1 (deriv (deriv S)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (deriv S) from hSd)).2.2
  have hD₁ : deriv (symBinaryGaussDiv a) = fun x => x - deriv S x := by
    funext x
    have hquad : HasDerivAt (fun y : ℝ => y ^ 2 / 2 + a ^ 2 / 2) x x := by
      have h := (((hasDerivAt_id x).pow 2).div_const 2).add_const (a ^ 2 / 2)
      refine h.congr_deriv ?_
      simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, id_eq, mul_one, Nat.cast_ofNat]
      ring
    have h := hquad.sub (hS.differentiable (by norm_num) x).hasDerivAt
    exact (h.congr_of_eventuallyEq (Eventually.of_forall (fun y => by
      simp only [Pi.sub_apply, symBinaryGaussDiv, gaussSmooth, one_mul]))).deriv
  have hD₂ : deriv (deriv (symBinaryGaussDiv a)) = fun x => 1 - deriv (deriv S) x := by
    funext x
    rw [hD₁]
    exact ((hasDerivAt_id x).sub (hSd.differentiable (by norm_num) x).hasDerivAt).deriv
  have hD₃ : iteratedDeriv 3 (symBinaryGaussDiv a) = -(iteratedDeriv 3 S) := by
    funext x
    simp only [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ (n := 2),
      show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ (n := 1), iteratedDeriv_one, Pi.neg_apply]
    rw [hD₂]
    exact ((hSdd.differentiable (by norm_num) x).hasDerivAt.const_sub 1).deriv
  rw [hD₃, Pi.neg_apply, show iteratedDeriv 3 S = gaussSmooth (iteratedDeriv 3 L) 1 from
    hSderiv 3 (by norm_num), hL₃]
  have hEq : -(gaussSmooth (fun x => -(2 * a ^ 3) * J x) 1 t) = (2 * a ^ 3) * gaussSmooth J 1 t := by
    unfold gaussSmooth
    simp_rw [show ∀ x : ℝ, gaussPdf x * (-(2 * a ^ 3) * J (t + 1 * x)) =
      -(2 * a ^ 3) * (gaussPdf x * J (t + 1 * x)) by intro x; ring]
    rw [integral_const_mul, neg_mul, neg_neg]
  rw [hEq]
  exact mul_pos (by positivity) (gaussSmooth_odd_pos ht hJcont hJbd hJodd hJpos)

/-- On the nonnegative half-line the second derivative increases strictly. -/
theorem symBinaryGaussDiv_second_deriv_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (deriv (deriv (symBinaryGaussDiv a))) (Ici 0) := by
  have hd := symBinaryGaussDiv_contDiff_three a
  have h₁ : ContDiff ℝ 2 (deriv (symBinaryGaussDiv a)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) _ from hd)).2.2
  have h₂ : ContDiff ℝ 1 (deriv (deriv (symBinaryGaussDiv a))) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) _ from h₁)).2.2
  refine strictMonoOn_of_deriv_pos (convex_Ici _) h₂.continuous.continuousOn fun x hx => ?_
  have hx' : 0 < x := by rwa [interior_Ici] at hx
  have h := symBinaryGaussDiv_third_pos ha hx'
  simpa only [show (3 : ℕ) = 2 + 1 by decide, iteratedDeriv_succ (n := 2),
    show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ (n := 1), iteratedDeriv_one] using h

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_contDiff_three,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_second_deriv_strictMonoOn] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
