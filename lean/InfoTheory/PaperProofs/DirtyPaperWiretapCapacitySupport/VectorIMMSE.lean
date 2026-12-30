import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.InputMMSE
import Mathlib.Probability.Distributions.Gaussian.Multivariate
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Set
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped Classical ENNReal NNReal BigOperators Topology
set_option maxHeartbeats 300000

/-- Squared Euclidean norm of a real block (not the Pi sup norm). -/
def blockPower {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

/-- Actual independent unit-Gaussian SNR channel, jointly with its input. -/
def blockGainJoint {n : ℕ} (μ : Measure (Fin n → ℝ)) (t : ℝ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))).map
    (fun z => (z.1, Real.sqrt t • z.1 + z.2))

/-- Bayes squared-error risk on the actual channel, with Borel estimators.
The equality of this infimum with the conditional-mean risk is a separate
Hilbert-space identification and is not built into the cited premise. -/
def blockGainMMSE {n : ℕ} (μ : Measure (Fin n → ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ⨅ g : {g : (Fin n → ℝ) → (Fin n → ℝ) // Measurable g},
    ∫⁻ z, ENNReal.ofReal (blockPower (z.1 - g.val z.2)) ∂blockGainJoint μ t

/-- Guo--Shamai--Verdú, IEEE Trans. Inf. Theory 51(4), 1261--1282
(2005), Theorem 2, Eq. (22), specialized to a real identity matrix and
positive SNR. The accessible author preprint checked was arXiv:cs/0412108v1;
the 2005 published-version metadata is DOI 10.1109/TIT.2005.844072.
This states only the derivative identity for a finite-power input law. -/
def GuoShamaiVerdu2005FiniteVectorIMMSE : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ],
    Integrable blockPower μ → ∀ t > 0,
      HasDerivAt (fun s => (jointInformation (blockGainJoint μ s)).toReal)
        ((blockGainMMSE μ t).toReal / 2) t

/-- The cited vector identity gives differentiability and continuity of the
actual input--observation information curve at every positive SNR. -/
theorem blockGainInformation_regular (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : Integrable blockPower μ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun s => (jointInformation (blockGainJoint μ s)).toReal) t ∧
    ContinuousAt (fun s => (jointInformation (blockGainJoint μ s)).toReal) t ∧
    deriv (fun s => (jointInformation (blockGainJoint μ s)).toReal) t =
      (blockGainMMSE μ t).toReal / 2 := by
  have h := hI n hn μ hμ t ht
  exact ⟨h.differentiableAt, h.continuousAt, h.deriv⟩

open Lean in
run_cmd do
  for decl in #[``GuoShamaiVerdu2005FiniteVectorIMMSE, ``blockGainInformation_regular] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
