import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowingLower
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftAttainment
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The quadratic remainder in the complete shadowing norm at the antidegradable boundary. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Asymptotics Filter Topology

private theorem analyticAt_boundary_radical :
    AnalyticAt ℝ (fun δ : ℝ => tStarClosed (1 / 4 - δ)) 0 := by
  let p : ℝ → ℝ := fun δ => 1 / 4 - δ
  let a : ℝ → ℝ := fun δ => depolA (p δ)
  let b : ℝ → ℝ := fun δ => depolB (p δ)
  let η : ℝ → ℝ := fun δ => depolEta (p δ)
  let d : ℝ → ℝ := fun δ => shadowD (p δ)
  let radicand : ℝ → ℝ := fun δ => a δ * d δ * ((d δ + 4 * a δ) ^ 2 - 1)
  let denominator : ℝ → ℝ := fun δ => 16 * a δ ^ 2 + 4 * a δ * d δ - 1
  have hp : AnalyticAt ℝ p 0 := analyticAt_const.sub analyticAt_id
  have ha : AnalyticAt ℝ a 0 := analyticAt_const.sub hp
  have hb : AnalyticAt ℝ b 0 := hp.div_const
  have hη : AnalyticAt ℝ η 0 :=
    analyticAt_const.sub (analyticAt_const.mul hp).div_const
  have hd : AnalyticAt ℝ d 0 :=
    (analyticAt_const.mul (hη.pow 2)).div (analyticAt_const.mul hb)
      (by norm_num [b, p, depolB])
  have hr : AnalyticAt ℝ radicand 0 :=
    (ha.mul hd).mul (((hd.add (analyticAt_const.mul ha)).pow 2).sub analyticAt_const)
  have hr_pos : 0 < radicand 0 := by
    norm_num [radicand, a, d, p, depolA, shadowD, depolEta, depolB]
  have hsqrt : AnalyticAt ℝ (fun δ => Real.sqrt (radicand δ)) 0 := by
    refine (((hr.log hr_pos).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr ?_
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hr_pos)] with δ hδ
    simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ, Pi.mul_apply]
  have hden : AnalyticAt ℝ denominator 0 :=
    ((analyticAt_const.mul (ha.pow 2)).add ((analyticAt_const.mul ha).mul hd)).sub
      analyticAt_const
  exact (hd.neg.add (analyticAt_const.mul hsqrt)).div hden
    (by norm_num [denominator, a, d, p, depolA, shadowD, depolEta, depolB])

/-- Theorem 4(2) with the stated second-order remainder as `δ` tends to zero from above. -/
theorem thm_shadowing_exact_quadratic_remainder :
    (fun δ : ℝ => tStarInf (1 / 4 - δ) - (1 + 7 / 2 * δ))
      =O[𝓝[>] 0] (fun δ : ℝ => δ ^ 2) := by
  let f : ℝ → ℝ := fun δ => tStarClosed (1 / 4 - δ)
  have hf0 : f 0 = 1 := by
    change tStarClosed (1 / 4 - 0) = 1
    rw [sub_zero]
    unfold tStarClosed
    dsimp only
    have ha : depolA (1 / 4) = 3 / 4 := by norm_num [depolA]
    have hd : shadowD (1 / 4) = 4 := by norm_num [shadowD, depolEta, depolB]
    rw [ha, hd]
    have hsqrt : Real.sqrt ((3 / 4 : ℝ) * 4 * ((4 + 4 * (3 / 4 : ℝ)) ^ 2 - 1)) = 12 := by
      rw [show (3 / 4 : ℝ) * 4 * ((4 + 4 * (3 / 4 : ℝ)) ^ 2 - 1) = (12 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num
  have hAnalytic : AnalyticAt ℝ f 0 := analyticAt_boundary_radical
  obtain ⟨series, hs⟩ := hAnalytic
  have hderiv := hs.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add, hf0, smul_eq_mul, ← div_eq_inv_mul] at hderiv
  have hderivValue : series 1 (fun _ => (1 : ℝ)) = 7 / 2 :=
    tendsto_nhds_unique hderiv thm_shadowing_slope
  have hcoef (δ : ℝ) : series 1 (fun _ => δ) = 7 / 2 * δ := by
    have h := (series 1).map_smul_univ (fun _ => δ) (fun _ => 1)
    simpa only [smul_eq_mul, mul_one, Fin.prod_univ_one, hderivValue, mul_comm] using h
  have hsum (δ : ℝ) : series.partialSum 2 δ = 1 + 7 / 2 * δ := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hs.coeff_zero, hcoef, hf0]
  refine ((hs.isBigO_sub_partialSum_pow 2).mono nhdsWithin_le_nhds).congr' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with δ hδ
    rw [zero_add, hsum, (thm_shadowing_exact_lt_quarter (by linarith [hδ.2])
      (by linarith [hδ.1])).1]
  · exact EventuallyEq.of_eq (funext fun δ => by rw [Real.norm_eq_abs, sq_abs])

theorem depol_shadowLiftInf_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    genericShadowLiftInf (V_depol p) = (tStarInf p : EReal) := by
  apply genericShadowLiftInf_eq_realInf
  by_cases hp : 1 / 4 ≤ p
  · obtain ⟨T, J, hJ, hL, _⟩ := thm_shadowing_upper_closed_ge_quarter hp hp1
    exact ⟨T, J, hJ, hL⟩
  · obtain ⟨T, J, hJ, hL, _⟩ := thm_shadowing_upper_lt_quarter hp0 (lt_of_not_ge hp)
    exact ⟨T, J, hJ, hL⟩

run_cmd do
  for result in #[``thm_shadowing_exact_quadratic_remainder, ``depol_shadowLiftInf_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
