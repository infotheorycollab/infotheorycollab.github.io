import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalModel
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The independent auxiliary and helper laws used in the memoryless coding lemma. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- `A` and `J` have independent laws, and the encoder transmits `X = encode A`.
Observation kernels add fresh noise independently of the pair. -/
structure MemorylessLaw where
  Aux : Type
  [measurableAux : MeasurableSpace Aux]
  aux : Measure Aux
  [auxProbability : IsProbabilityMeasure aux]
  helper : Measure ℝ
  [helperProbability : IsProbabilityMeasure helper]
  encode : Aux → ℝ
  measurable_encode : Measurable encode

attribute [instance] MemorylessLaw.measurableAux MemorylessLaw.auxProbability
  MemorylessLaw.helperProbability

namespace MemorylessLaw

variable (law : MemorylessLaw)

/-- Each observation given `A` draws independent `J` and a standard Gaussian, then outputs
`encode A + helperGain * J + noiseScale * N`. -/
def observationKernel (helperGain noiseScale : ℝ) : Kernel law.Aux ℝ :=
  (Kernel.id ×ₖ Kernel.const law.Aux (law.helper.prod (gaussianReal 0 1))).map
    (fun p => law.encode p.1 + helperGain * p.2.1 + noiseScale * p.2.2)

instance (helperGain noiseScale : ℝ) : IsMarkovKernel (law.observationKernel helperGain noiseScale) := by
  unfold observationKernel
  have hm : Measurable (fun p : law.Aux × (ℝ × ℝ) =>
    law.encode p.1 + helperGain * p.2.1 + noiseScale * p.2.2) := by
    exact ((law.measurable_encode.comp measurable_fst).add (by fun_prop)).add (by fun_prop)
  exact Kernel.IsMarkovKernel.map _ hm

/-- The joint law of the auxiliary and a single observation. Bob uses `(1+d, 1)` and Eve
uses `(1, τ)`, including the noiseless case `τ = 0`. -/
def observationJoint (helperGain noiseScale : ℝ) : Measure (law.Aux × ℝ) :=
  law.aux ⊗ₘ law.observationKernel helperGain noiseScale

instance (helperGain noiseScale : ℝ) :
    IsProbabilityMeasure (law.observationJoint helperGain noiseScale) := by
  unfold observationJoint
  infer_instance

def information (helperGain noiseScale : ℝ) : ℝ≥0∞ :=
  let joint := law.observationJoint helperGain noiseScale
  klDiv joint (joint.fst.prod joint.snd)

def eavesdropperInformationDensity (τ : ℝ) : law.Aux × ℝ → ℝ :=
  let joint := law.observationJoint 1 τ
  llr joint (joint.fst.prod joint.snd)

def logMoment (τ s : ℝ) : ℝ :=
  Real.log (∫ z, Real.exp (s * law.eavesdropperInformationDensity τ z) ∂law.observationJoint 1 τ)

/-- The printed exponential moment and right derivative conditions on Eve's information
density, expressed under the joint input/output law. -/
def ExponentialMomentOK (τ : ℝ) : Prop :=
  (∃ s > 0, Integrable (fun z => Real.exp (s * law.eavesdropperInformationDensity τ z))
    (law.observationJoint 1 τ)) ∧
  law.information 1 τ ≠ ∞ ∧
  HasDerivWithinAt (law.logMoment τ) (law.information 1 τ).toReal (Set.Ici 0) 0

/-- The strict single-letter power slack and finite fourth moment in Lemma 2(1). -/
def PowerSlack (P Q : ℝ) : Prop :=
  Integrable (fun a => law.encode a ^ 2) law.aux ∧
  Integrable (fun a => law.encode a ^ 4) law.aux ∧
  Integrable (fun j => j ^ 2) law.helper ∧
  (∫ a, law.encode a ^ 2 ∂law.aux) < P ∧ (∫ j, j ^ 2 ∂law.helper) < Q

end MemorylessLaw

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
