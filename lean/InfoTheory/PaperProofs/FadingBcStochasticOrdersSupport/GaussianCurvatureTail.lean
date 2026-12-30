import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Exact inverse-tail primitive of the scalar Gaussian curvature kernel. -/
open Filter MeasureTheory Set
open scoped Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- For a nonnegative eigenvalue the inverse-square curvature is integrable
on every nonnegative tail, and its integral is the stated rational function.
The zero-eigenvalue case is included. -/
theorem gaussian_curvature_tail {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ => a^2/(1+a*t)^2) (Ioi u) ∧
    (∫ t in Ioi u, a^2/(1+a*t)^2) = a/(1+a*u) := by
  by_cases haz : a = 0
  · subst a
    simp
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hd (x : ℝ) (hx : x ∈ Ici u) :
        HasDerivAt (fun t : ℝ => -(a/(1+a*t))) (a^2/(1+a*x)^2) x := by
      have hx0 : 0 ≤ x := hu.trans hx
      have hn : 1+a*x ≠ 0 := by positivity
      have h := ((hasDerivAt_const x a).div
        ((hasDerivAt_const x 1).add ((hasDerivAt_const x a).mul (hasDerivAt_id x))) hn).neg
      convert h using 1
      · ext t
        rfl
      · dsimp
        field_simp
        ring
    have ht : Tendsto (fun t : ℝ => -(a/(1+a*t))) atTop (𝓝 0) := by
      have hh : Tendsto (fun t : ℝ => 1+a*t) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 ((tendsto_const_mul_atTop_of_pos hap).2 tendsto_id)
      have hi := tendsto_inv_atTop_zero.comp hh
      simpa [div_eq_mul_inv] using (hi.const_mul a).neg
    have hp (x : ℝ) (_ : x ∈ Ioi u) : 0 ≤ a^2/(1+a*x)^2 := by positivity
    have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp ht
    refine ⟨hi, ?_⟩
    have hv := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht
    simpa using hv

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_curvature_tail).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_curvature_tail depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
