import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedFourier
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedEntropy
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing from the Gaussian Fourier modes to the entropy. A positive
lower bound on the variance gives one summable envelope. -/

open MeasureTheory Filter Set
open scoped Real Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "H" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem mode_majorant {α β : ℝ} (h : α ≤ β) (x : ℝ) (j : ℤ) :
    ‖wrapMode β j * Real.cos (2*π*j*x)‖ ≤ wrapMode α j := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ wrapMode β j by
    unfold wrapMode; positivity)]
  refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (sq_nonneg _)) (sq_nonneg _)))

private theorem density_bounded {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (h : α ≤ L⁻¹^2)
    (x : UnitAddCircle) :
    wrapDensity L x ∈ Icc (0:ℝ) (∑' j, wrapMode α j) := by
  refine ⟨(wrapDensity_pos hL x).le,?_⟩
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    rw [← (wrapDensity_hasSum_fourier hL x).tsum_eq]
    exact (le_abs_self _).trans (tsum_of_norm_bounded (wrapMode_summable hα).hasSum
      (mode_majorant h x))

private theorem mode_entropy_limit (L : ℝ → ℝ) (M : ℤ → ℝ) (F : UnitAddCircle → ℝ)
    {α : ℝ} (hα : 0 < α) (hb : ∀ᶠ p in atTop, 0 < L p ∧ α ≤ (L p)⁻¹^2)
    (hm : ∀ j, Tendsto (fun p => wrapMode ((L p)⁻¹^2) j) atTop (𝓝 (M j)))
    (hf : ∀ x : ℝ, (∑' j : ℤ, M j * Real.cos (2*π*j*x)) = F (x : UnitAddCircle)) :
    Tendsto (fun p => wrapEntropy (L p)) atTop
      (𝓝 (-(∫ x, F x * Real.log (F x) ∂H))) := by
  have ht (x : UnitAddCircle) : Tendsto (fun p => wrapDensity (L p) x) atTop (𝓝 (F x)) := by
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      have hm' (j : ℤ) := (hm j).mul_const (Real.cos (2*π*j*x))
      have hg : Tendsto (fun p => ∑' j : ℤ,
          wrapMode ((L p)⁻¹^2) j * Real.cos (2*π*j*x)) atTop
          (𝓝 (∑' j : ℤ, M j * Real.cos (2*π*j*x))) :=
        tendsto_tsum_of_dominated_convergence (wrapMode_summable hα) hm'
          (hb.mono fun _ h => mode_majorant h.2 x)
      rw [hf] at hg
      exact hg.congr' (hb.mono fun p h => (wrapDensity_hasSum_fourier h.1 x).tsum_eq)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := ∑' j, wrapMode α j)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  unfold wrapEntropy
  apply Tendsto.neg
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun p => (Real.continuous_mul_log.comp
      (wrapDensity_continuous (L p))).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [hb] with p h
    exact ae_of_all _ fun x => hC _ (density_bounded hα h.1 h.2 x)
  · exact ae_of_all _ fun x => Real.continuous_mul_log.continuousAt.tendsto.comp (ht x)

theorem wrapEntropy_tendsto_positive (L : ℝ → ℝ) (hL : ∀ᶠ p in atTop, 0 < L p)
    {D : ℝ} (hD : 0 < D)
    (h : Tendsto (fun p => (L p)⁻¹^2) atTop (𝓝 (D⁻¹^2))) :
    Tendsto (fun p => wrapEntropy (L p)) atTop (𝓝 (wrapEntropy D)) := by
  have hd : 0 < D⁻¹^2 := by positivity
  exact mode_entropy_limit L (wrapMode (D⁻¹^2)) (wrapDensity D) (half_pos hd)
    (hL.and (h.eventually_const_le (half_lt_self hd)))
    (fun j => (h.const_mul (-2*π^2*(j:ℝ)^2)).rexp)
    (fun x => (wrapDensity_hasSum_fourier hD x).tsum_eq)

theorem wrapEntropy_tendsto_uniform (L : ℝ → ℝ) (hL : ∀ᶠ p in atTop, 0 < L p)
    (h : Tendsto (fun p => (L p)⁻¹^2) atTop atTop) :
    Tendsto (fun p => wrapEntropy (L p)) atTop (𝓝 0) := by
  let M := fun j : ℤ => if j = 0 then (1:ℝ) else 0
  have hm (j : ℤ) : Tendsto (fun p => wrapMode ((L p)⁻¹^2) j) atTop (𝓝 (M j)) := by
    by_cases hj : j = 0
    · simp [hj,wrapMode,M,tendsto_const_nhds]
    have hc : 0 < 2*π^2*(j:ℝ)^2 := by positivity
    simpa [wrapMode,M,hj,Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop hc)
  have hf (x : ℝ) : (∑' j : ℤ, M j * Real.cos (2*π*j*x)) = 1 := by
    rw [tsum_eq_single 0 (fun j hj => by simp [M,hj])]
    simp [M]
  simpa using mode_entropy_limit L M (fun _ => 1) zero_lt_one
    (hL.and (h.eventually (eventually_ge_atTop 1))) hm hf

open Lean in
run_cmd do
  for decl in [``wrapEntropy_tendsto_positive,``wrapEntropy_tendsto_uniform] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
