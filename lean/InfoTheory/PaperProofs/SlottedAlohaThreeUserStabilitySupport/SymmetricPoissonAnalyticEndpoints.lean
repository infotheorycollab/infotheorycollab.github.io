import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Analytic signed square-root coordinates at simple graph endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Filter Set
open scoped Topology

theorem aloha_analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ Real.sqrt x := by
  have ha : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y * (1 / 2 : ℝ))) x :=
    analyticAt_rexp.comp ((analyticAt_log hx).mul analyticAt_const)
  refine ha.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- At a simple zero, a quadratic real parameter makes the signed
square-root height regular and makes the boundary ratio analytic and
odd. The orientation e is positive at a left endpoint and negative at a
right endpoint. -/
theorem aloha_signed_sqrt_endpoint {h n : ℝ → ℝ} {a e : ℝ}
    (hA : AnalyticAt ℝ h a) (hnA : AnalyticAt ℝ n a)
    (h0 : h a = 0) (hn0 : n a = 0) (hD : 0 < e * deriv h a) :
    let X := fun t : ℝ => a + e * t ^ 2
    let R := fun t : ℝ => Real.sqrt (e * dslope h a (X t))
    let Y := fun t : ℝ => t * R t
    let κ := fun t : ℝ => t * (e * dslope n a (X t)) / R t
    AnalyticAt ℝ X 0 ∧ AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ κ 0 ∧
    X 0 = a ∧ Y 0 = 0 ∧ 0 < deriv Y 0 ∧
    (∀ t, κ (-t) = -κ t) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), 0 < R t ∧ Y t ^ 2 = h (X t) ∧ κ t = n (X t) / Y t) := by
  let X := fun t : ℝ => a + e * t ^ 2
  let D := fun t : ℝ => e * dslope h a (X t)
  let N := fun t : ℝ => e * dslope n a (X t)
  let R := fun t : ℝ => Real.sqrt (D t)
  let Y := fun t : ℝ => t * R t
  let κ := fun t : ℝ => t * N t / R t
  change AnalyticAt ℝ X 0 ∧ AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ κ 0 ∧
    X 0 = a ∧ Y 0 = 0 ∧ 0 < deriv Y 0 ∧
    (∀ t, κ (-t) = -κ t) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), 0 < R t ∧ Y t ^ 2 = h (X t) ∧ κ t = n (X t) / Y t)
  have hX : AnalyticAt ℝ X 0 := analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  have hX0 : X 0 = a := by simp [X]
  have hDA : AnalyticAt ℝ D 0 := analyticAt_const.mul ((hA.dslope a).comp_of_eq hX hX0)
  have hNA : AnalyticAt ℝ N 0 := analyticAt_const.mul ((hnA.dslope a).comp_of_eq hX hX0)
  have hD0 : 0 < D 0 := by simpa only [D, hX0, dslope_same] using hD
  have hRA : AnalyticAt ℝ R 0 := (aloha_analyticAt_sqrt_of_pos hD0).comp hDA
  have hR0 : 0 < R 0 := Real.sqrt_pos.mpr hD0
  have hYD : HasDerivAt Y (R 0) 0 := by
    simpa [Y, Pi.mul_def] using (hasDerivAt_id (0 : ℝ)).mul hRA.differentiableAt.hasDerivAt
  refine ⟨hX, analyticAt_id.mul hRA, (analyticAt_id.mul hNA).div hRA hR0.ne', hX0,
    by simp [Y], hYD.deriv.symm ▸ hR0, ?_, ?_⟩
  · intro t
    simp [κ, N, R, D, X, neg_div]
  · filter_upwards [continuousAt_const.eventually_lt hDA.continuousAt hD0] with t hDt
    have hRt : 0 < R t := Real.sqrt_pos.mpr hDt
    have hh : t ^ 2 * D t = h (X t) := by
      have he := sub_smul_dslope h a (X t)
      rw [smul_eq_mul, h0, sub_zero, show X t - a = e * t ^ 2 by dsimp [X]; ring] at he
      simpa [D, mul_left_comm, mul_comm, mul_assoc] using he
    have hn : t ^ 2 * N t = n (X t) := by
      have he := sub_smul_dslope n a (X t)
      rw [smul_eq_mul, hn0, sub_zero, show X t - a = e * t ^ 2 by dsimp [X]; ring] at he
      simpa [N, mul_left_comm, mul_comm, mul_assoc] using he
    refine ⟨hRt, ?_, ?_⟩
    · change (t * Real.sqrt (D t)) ^ 2 = h (X t)
      rw [mul_pow, Real.sq_sqrt hDt.le, hh]
    · change t * N t / R t = n (X t) / (t * R t)
      rw [← hn]
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht, hRt.ne']

open Lean Elab Command in
run_cmd do
  for n in [``aloha_analyticAt_sqrt_of_pos, ``aloha_signed_sqrt_endpoint] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
