import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorIMMSE
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Set
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped Classical ENNReal NNReal BigOperators Topology
set_option maxHeartbeats 1600000

/-- Weighted input-information difference. Identification with message
information requires the separate finite-message Markov chain rule. -/
def blockConditionalInformationProxy {n m : ℕ} (μ : Measure (Fin n → ℝ))
    (μc : Fin m → Measure (Fin n → ℝ)) (weights : Fin m → ℝ) (t : ℝ) : ℝ :=
  ((jointInformation (blockGainJoint μ t)).toReal -
    ∑ i, weights i * (jointInformation (blockGainJoint (μc i) t)).toReal) / n

/-- Finite conditioning preserves positive-SNR I-MMSE differentiability.
Each conditional law is separately a finite-power probability; zero weights
are permitted. The conditional laws and weights are not assumed to arise
from a message, so the Markov chain rule remains a distinct obligation. -/
theorem blockConditionalInformationProxy_derivative
    (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {n m : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (μc : Fin m → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (μc i)]
    (weights : Fin m → ℝ) (hμ : Integrable blockPower μ)
    (hc : ∀ i, Integrable blockPower (μc i)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (blockConditionalInformationProxy μ μc weights)
      (((blockGainMMSE μ t).toReal / 2 -
        ∑ i, weights i * ((blockGainMMSE (μc i) t).toReal / 2)) / n) t := by
  have h0 := hI n hn μ hμ t ht
  have hsum : HasDerivAt
      (fun s => ∑ i, weights i * (jointInformation (blockGainJoint (μc i) s)).toReal)
      (∑ i, weights i * ((blockGainMMSE (μc i) t).toReal / 2)) t := by
    have hs := HasDerivAt.sum (u := Finset.univ)
      (fun (i : Fin m) _ => (hI n hn (μc i) (hc i) t ht).const_mul (weights i))
    convert hs using 1
    funext s
    simp only [Finset.sum_apply]
  exact (h0.sub hsum).div_const _

open Lean in
run_cmd do
  for decl in #[``blockConditionalInformationProxy_derivative] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
