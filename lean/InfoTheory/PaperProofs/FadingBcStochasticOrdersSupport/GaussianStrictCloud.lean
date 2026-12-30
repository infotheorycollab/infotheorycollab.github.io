import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-! Strictness mechanism for the Gaussian cloud curvature representation.
The identification of the cloud-information gap with the curvature integral
is an explicit separate obligation. -/
open MeasureTheory Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- A strictly positive curvature kernel detects any positive continuous
truncation-order gap on the positive axis. -/
theorem gaussian_cloud_strict_from_curvature (κ Δ : ℝ → ℝ)
    (hΔ : Continuous Δ) (hΔ0 : ∀ t, 0 ≤ Δ t) (hκ0 : ∀ t, 0 ≤ κ t)
    (hκ : ∀ t, 0 < t → 0 < κ t)
    (hw : ∃ t, 0 < t ∧ 0 < Δ t)
    (hi : Integrable (fun t => κ t * Δ t) volume) :
    0 < ∫ t, κ t * Δ t := by
  let U := Set.Ioi (0 : ℝ) ∩ {t | 0 < Δ t}
  have ho : IsOpen U := isOpen_Ioi.inter (isOpen_lt continuous_const hΔ)
  obtain ⟨t, ht, htΔ⟩ := hw
  have hmeasure : 0 < volume U := ho.measure_pos volume ⟨t, ht, htΔ⟩
  have hsubset : U ⊆ Function.support (fun t => κ t * Δ t) := by
    intro x hx
    exact ne_of_gt (mul_pos (hκ x hx.1) hx.2)
  have hs : 0 < volume (Function.support (fun t => κ t * Δ t)) :=
    lt_of_lt_of_le hmeasure (measure_mono hsubset)
  apply (integral_pos_iff_support_of_nonneg (fun t => mul_nonneg (hκ0 t) (hΔ0 t)) hi).2 hs

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_cloud_strict_from_curvature).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_cloud_strict_from_curvature depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
