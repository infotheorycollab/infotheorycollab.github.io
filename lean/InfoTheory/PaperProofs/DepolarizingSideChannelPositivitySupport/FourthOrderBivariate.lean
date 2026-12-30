import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.FaithfulAxes
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.LocalSmoothness
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.PauliReflections
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.WeightedRemainder

/-! The uniform two-coordinate estimate in the fourth-order obstruction. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Asymptotics Filter
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Topology

/-- Every state in the two-parameter reference family is classical on the input qubit. -/
theorem sigmaEps_classical_on_physical_domain {ez ex : ℝ} (hσ : IsDensityMatrix (sigmaEps ez ex)) :
    IsClassicalOnQubitInput (sigmaEps ez ex) := by
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
    sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput ez ex 0 0
      (by simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hσ.1)

/-- The diagonal limit determines the exact coefficient of the bivariate expansion.
The remainder is bounded by a constant times the product of the coordinate squares
and the sum of their squares in a full neighborhood of the origin. -/
theorem deltaJ_bivariate_remainder {p : ℝ}
    (hp0 : 0 < p) (hp34 : p < 3 / 4) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      |deltaJ p z.1 z.2 β - (Q2 p * β ^ 2 + Q1 p * β + Q0 p) * z.1 ^ 2 * z.2 ^ 2| ≤
        C * z.1 ^ 2 * z.2 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
  have hp1 : p < 1 := hp34.trans (by norm_num)
  have hB := depolRApply_isStrictlyPos_of_input hp0.le hp1.le sigmaEps_origin_isStrictlyPos
  have hE := depolCompRApply_isStrictlyPos_of_input hp0 hp1 sigmaEps_origin_isStrictlyPos
  obtain ⟨r, hr, hFaith, hSmooth⟩ := deltaJ_contDiffOn_near_origin (n := 6) β hB hE
  let s : ℝ := min r 1
  have hs : 0 < s := lt_min hr zero_lt_one
  have hSub : Metric.ball (0 : ℝ × ℝ) s ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hSubOne : Metric.ball (0 : ℝ × ℝ) s ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (min_le_right _ _)
  let f : ℝ × ℝ → ℝ := fun z => deltaJ p z.1 z.2 β
  have hZeroX (y : ℝ) (hy : (0, y) ∈ Metric.ball (0 : ℝ × ℝ) s) : f (0, y) = 0 := by
    obtain ⟨hyB, hyE⟩ := hFaith (0, y) (hSub hy)
    exact deltaJ_ez_zero hp0.le hp1.le hyB hyE β
  have hZeroY (x : ℝ) (hx : (x, 0) ∈ Metric.ball (0 : ℝ × ℝ) s) : f (x, 0) = 0 := by
    have hx1 := hSubOne hx
    change (x, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) 1 at hx1
    rw [← ball_prod_same] at hx1
    have hxAbs : |x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx1.1
    exact deltaJ_ex_zero hp0 hp1 (abs_lt.mp hxAbs).1 (abs_lt.mp hxAbs).2 β
  have hEvenX (z : ℝ × ℝ) (hz : z ∈ Metric.ball 0 s) : f (-z.1, z.2) = f z :=
    deltaJ_reflect_ez (hFaith z (hSub hz)).1 (hFaith z (hSub hz)).2
  have hEvenY (z : ℝ × ℝ) (hz : z ∈ Metric.ball 0 s) : f (z.1, -z.2) = f z :=
    deltaJ_reflect_ex (hFaith z (hSub hz)).1 (hFaith z (hSub hz)).2
  obtain ⟨G, hGC, hG, hGex, hGey⟩ :=
    factor_two_coordinate_squares hs (hSmooth.mono hSub) hZeroX hEvenX hZeroY hEvenY
  let diag : ℝ → ℝ × ℝ := fun t => (t, t)
  have hDiag : Tendsto diag (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt diag 0 := by dsimp [diag]; fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hGlim : Tendsto (G ∘ diag) (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
    (hGC.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hs)).tendsto.comp hDiag
  have hDiagEq : (G ∘ diag) =ᶠ[𝓝[>] (0 : ℝ)] (fun t => deltaJ p t t β / t ^ 4) := by
    filter_upwards [hDiag (Metric.ball_mem_nhds 0 hs), self_mem_nhdsWithin] with t ht ht0
    have hpos : 0 < t := ht0
    have hAt : deltaJ p t t β = t ^ 2 * t ^ 2 * G (t, t) := hG (t, t) ht
    change G (t, t) = deltaJ p t t β / t ^ 4
    rw [hAt]
    field_simp [hpos.ne']
  have hCoeff : G 0 = Q2 p * β ^ 2 + Q1 p * β + Q0 p :=
    tendsto_nhds_unique_of_eventuallyEq hGlim (thm_fourth_order_limit hp0 hp34 β) hDiagEq
  obtain ⟨C, hC, hRem⟩ := quadratic_remainder_of_coordinate_reflections hs hGC hGex hGey
  refine ⟨C, hC, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hs, hRem] with z hz hR
  have hTerm : deltaJ p z.1 z.2 β - (Q2 p * β ^ 2 + Q1 p * β + Q0 p) * z.1 ^ 2 * z.2 ^ 2 =
      (z.1 ^ 2 * z.2 ^ 2) * (G z - G 0) := by
    rw [← hCoeff, show deltaJ p z.1 z.2 β = z.1 ^ 2 * z.2 ^ 2 * G z from hG z hz]
    ring
  rw [hTerm, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg z.1) (sq_nonneg z.2))]
  exact (mul_le_mul_of_nonneg_left hR (mul_nonneg (sq_nonneg z.1) (sq_nonneg z.2))).trans_eq (by ring)

/-- The stated fourth-order expansion in asymptotic notation on the plane. -/
theorem deltaJ_bivariate_isBigO {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4) (β : ℝ) :
    (fun z : ℝ × ℝ =>
      deltaJ p z.1 z.2 β - (Q2 p * β ^ 2 + Q1 p * β + Q0 p) * z.1 ^ 2 * z.2 ^ 2)
      =O[𝓝 0] (fun z : ℝ × ℝ => z.1 ^ 2 * z.2 ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) := by
  obtain ⟨C, _hC, h⟩ := deltaJ_bivariate_remainder hp0 hp34 β
  refine IsBigO.of_bound C ?_
  filter_upwards [h] with z hz
  have hNonneg : 0 ≤ z.1 ^ 2 * z.2 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by positivity
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg hNonneg]
  simpa only [mul_assoc] using hz

run_cmd do
  for result in #[``sigmaEps_classical_on_physical_domain,
      ``deltaJ_bivariate_remainder, ``deltaJ_bivariate_isBigO] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
