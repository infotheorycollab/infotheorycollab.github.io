import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.LinearEstimatorAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory
open scoped Classical BigOperators
set_option maxHeartbeats 300000

/-- Exact raw-second-moment identity for the block no-intercept estimator.
The joint law is arbitrary; no centering or coordinate independence is used. -/
theorem blockLinearEstimator_expected_error {n : ℕ}
    (J : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (hx : Integrable (fun z => ∑ i, (z.1 i)^2) J)
    (hn : Integrable (fun z => ∑ i, (z.2 i)^2) J)
    (hcross : Integrable (fun z => ∑ i, z.1 i * z.2 i) J) (t c : ℝ) :
    (∫ z, ∑ i, (z.1 i - c * (Real.sqrt t * z.1 i + z.2 i))^2 ∂J) =
      (1-c*Real.sqrt t)^2 * (∫ z, ∑ i, (z.1 i)^2 ∂J) +
      c^2 * (∫ z, ∑ i, (z.2 i)^2 ∂J) -
      2*c*(1-c*Real.sqrt t) * (∫ z, ∑ i, z.1 i*z.2 i ∂J) := by
  have he : (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i, (z.1 i - c * (Real.sqrt t * z.1 i + z.2 i))^2) =
      (fun z => (1-c*Real.sqrt t)^2 * (∑ i, (z.1 i)^2) +
        c^2 * (∑ i, (z.2 i)^2) - 2*c*(1-c*Real.sqrt t) * (∑ i, z.1 i*z.2 i)) := by
    funext z
    exact blockLinearEstimator_error z.1 z.2 t c
  rw [he]
  let A := fun z : (Fin n → ℝ) × (Fin n → ℝ) => (1-c*Real.sqrt t)^2 * (∑ i, (z.1 i)^2)
  let B := fun z : (Fin n → ℝ) × (Fin n → ℝ) => c^2 * (∑ i, (z.2 i)^2)
  let C := fun z : (Fin n → ℝ) × (Fin n → ℝ) => 2*c*(1-c*Real.sqrt t) * (∑ i, z.1 i*z.2 i)
  have hA : Integrable A J := hx.const_mul _
  have hB : Integrable B J := hn.const_mul _
  have hC : Integrable C J := hcross.const_mul _
  change (∫ z, (A+B-C) z ∂J) = _
  rw [integral_sub' (hA.add hB) hC, integral_add' hA hB]
  simp only [A,B,C, integral_const_mul]

/-- Sharp average estimator risk from the three raw block moments. -/
theorem blockLinearEstimator_expected_optimal {n : ℕ}
    (J : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (hx : Integrable (fun z => ∑ i, (z.1 i)^2) J)
    (hn : Integrable (fun z => ∑ i, (z.2 i)^2) J)
    (hcross : Integrable (fun z => ∑ i, z.1 i * z.2 i) J)
    (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hX : (∫ z, ∑ i, (z.1 i)^2 ∂J) = n*v)
    (hN : (∫ z, ∑ i, (z.2 i)^2 ∂J) = n)
    (hXN : (∫ z, ∑ i, z.1 i * z.2 i ∂J) = 0) :
    let c := Real.sqrt t * v / (1+t*v)
    (∫ z, ∑ i, (z.1 i - c * (Real.sqrt t * z.1 i + z.2 i))^2 ∂J) = n * (v/(1+t*v)) := by
  dsimp only
  rw [blockLinearEstimator_expected_error J hx hn hcross, hX, hN, hXN]
  simp only [mul_zero, sub_zero]
  calc
    _ = (n : ℝ) * ((1-(Real.sqrt t*v/(1+t*v))*Real.sqrt t)^2*v + (Real.sqrt t*v/(1+t*v))^2) := by ring
    _ = _ := by rw [blockLinearEstimator_optimal v t hv ht]

open Lean in
run_cmd do
  for decl in #[``blockLinearEstimator_expected_error, ``blockLinearEstimator_expected_optimal] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
