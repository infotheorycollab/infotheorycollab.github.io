import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorIMMSE
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.LinearEstimatorRisk
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

/-- The infimum over measurable estimators is bounded by the optimized
no-intercept risk when the independent input/noise joint law has the three
specified raw moments. Proving those moment facts for the Gaussian product
is a separate obligation. -/
theorem blockGainMMSE_le_rawMomentRisk {n : ℕ} (μ : Measure (Fin n → ℝ))
    (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hx : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, (z.1 i)^2)
      (μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))))
    (hn : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, (z.2 i)^2)
      (μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))))
    (hcross : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, z.1 i*z.2 i)
      (μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))))
    (hX : (∫ z, ∑ i, (z.1 i)^2 ∂(μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))) = n*v)
    (hN : (∫ z, ∑ i, (z.2 i)^2 ∂(μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))) = n)
    (hXN : (∫ z, ∑ i, z.1 i*z.2 i ∂(μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))) = 0) :
    blockGainMMSE μ t ≤ ENNReal.ofReal (n * (v/(1+t*v))) := by
  let c := Real.sqrt t * v / (1+t*v)
  let J := μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun y => c • y
  have hg : Measurable g := by unfold g; fun_prop
  have hphi : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (blockPower (p.1 - g p.2))) := by
    unfold blockPower g
    fun_prop
  have hchannel : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      (z.1, Real.sqrt t • z.1 + z.2)) := by fun_prop
  have hint : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i, (z.1 i - c * (Real.sqrt t * z.1 i + z.2 i))^2) J := by
    have h := ((hx.const_mul ((1-c*Real.sqrt t)^2)).add (hn.const_mul (c^2))).sub
      (hcross.const_mul (2*c*(1-c*Real.sqrt t)))
    convert h using 1
    funext z
    exact blockLinearEstimator_error z.1 z.2 t c
  refine (iInf_le (fun g : {g : (Fin n → ℝ) → (Fin n → ℝ) // Measurable g} =>
    ∫⁻ z, ENNReal.ofReal (blockPower (z.1 - g.val z.2)) ∂blockGainJoint μ t) ⟨g,hg⟩).trans_eq ?_
  change (∫⁻ z, ENNReal.ofReal (blockPower (z.1 - g z.2)) ∂blockGainJoint μ t) = _
  rw [blockGainJoint, lintegral_map hphi hchannel]
  change (∫⁻ z, ENNReal.ofReal (∑ i, (z.1 i - c * (Real.sqrt t * z.1 i + z.2 i))^2) ∂J) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z => by positivity)]
  congr 1
  exact blockLinearEstimator_expected_optimal J hx hn hcross v t hv ht hX hN hXN

open Lean in
run_cmd do
  for decl in #[``blockGainMMSE_le_rawMomentRisk] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
