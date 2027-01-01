import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-! Absolute likelihood deviation from truncation and variance. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- An integrable ensemble likelihood of mean one is close in mean absolute
deviation when a pointwise smaller truncation loses little mean and has small variance. -/
theorem likelihood_deviation_le_truncation_and_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L Z : Ω → ℝ}
    (hL : Integrable L μ) (hZ : MemLp Z 2 μ)
    (hNorm : (∫ ω, L ω ∂μ) = 1) (hPoint : ∀ᵐ ω ∂μ, Z ω ≤ L ω) {V : ℝ}
    (hVar : Var[Z; μ] ≤ V) :
    (∫ ω, |L ω - 1| ∂μ) ≤ 2 * (∫ ω, L ω - Z ω ∂μ) + Real.sqrt V := by
  let z := ∫ ω, Z ω ∂μ
  have hi := hZ.integrable (by norm_num)
  have hz : z ≤ 1 := (integral_mono_ae hi hL hPoint).trans hNorm.le
  have hCentered : MemLp (fun ω => |Z ω - z|) 2 μ :=
    (hZ.sub (memLp_const z)).abs
  have hDeviation : (∫ ω, |Z ω - z| ∂μ) ≤ Real.sqrt V := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hVar
    have h := variance_nonneg (fun ω => |Z ω - z|) μ
    rw [variance_eq_sub hCentered] at h
    rw [variance_eq_integral hZ.aemeasurable]
    simpa only [Pi.pow_apply, sq_abs, z] using sub_nonneg.mp h
  have hLoss : Integrable (fun ω => L ω - Z ω) μ := hL.sub hi
  have hCenter : Integrable (fun ω => |Z ω - z|) μ := hCentered.integrable (by norm_num)
  have hLossMean : (∫ ω, L ω - Z ω ∂μ) = 1 - z := by
    rw [integral_sub hL hi, hNorm]
  calc
    _ ≤ ∫ ω, (L ω - Z ω) + |Z ω - z| + (1 - z) ∂μ := by
      apply integral_mono_ae (hL.sub (integrable_const _)).abs
        ((hLoss.add hCenter).add (integrable_const _))
      filter_upwards [hPoint] with ω hω
      change |L ω - 1| ≤ (L ω - Z ω) + |Z ω - z| + (1 - z)
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (Z ω - z), neg_le_abs (Z ω - z)]
    _ ≤ _ := by
      have hSum : Integrable (fun ω => (L ω - Z ω) + |Z ω - z|) μ := hLoss.add hCenter
      rw [integral_add hSum (integrable_const (1 - z)), integral_add hLoss hCenter, integral_const]
      simp only [probReal_univ, one_smul]
      linarith only [hDeviation, hLossMean]

open Lean in
run_cmd do
  let decl := ``likelihood_deviation_le_truncation_and_variance
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
