import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EmulationKL
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ForwardedNoiseFiber

/-! Conditional transport reduces the forwarded-noise comparison to the KL cost
of one Gaussian postprocessing kernel. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open MimoIcConstantDof GaussianDhtAffineBridge

variable {E : Type} [MeasurableSpace E]

/-- Talagrand's Gaussian transport bound with measurable choice of couplings
(Villani, Corollary 5.22), stated for a joint law and half the squared distance. -/
def ConditionalTransport (γ : Measure E) (cost : E → E → ℝ≥0∞) : Prop :=
  ∀ P : Measure (E × E), IsProbabilityMeasure P → conditionalReferenceKL P γ ≠ ⊤ →
    ∃ μ : Measure ((E × E) × E), IsProbabilityMeasure μ ∧ μ.fst = P ∧
      μ.map (fun p ↦ (p.1.1, p.2)) = P.fst.prod γ ∧
      (∫⁻ p, cost p.1.2 p.2 ∂μ) ≤ conditionalReferenceKL P γ

/-- The diagonal coupling witnesses the transport conclusion for independent noise. -/
theorem transport_independent (γ ρ : Measure E) [IsProbabilityMeasure γ] [IsProbabilityMeasure ρ]
    (cost : E → E → ℝ≥0∞) (hc : Measurable (Function.uncurry cost)) (hz : ∀ t, cost t t = 0) :
    ∃ μ : Measure ((E × E) × E), IsProbabilityMeasure μ ∧ μ.fst = ρ.prod γ ∧
      μ.map (fun p ↦ (p.1.1, p.2)) = ρ.prod γ ∧ (∫⁻ p, cost p.1.2 p.2 ∂μ) = 0 := by
  let f (z : E × E) := (z,z.2)
  have hf : Measurable f := measurable_id.prodMk measurable_snd
  refine ⟨(ρ.prod γ).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hf]
    exact Measure.map_id
  · rw [Measure.map_map (by fun_prop) hf]
    exact Measure.map_id
  · have h : Measurable (fun p : (E × E) × E ↦ cost p.1.2 p.2) :=
      hc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    rw [lintegral_map h hf]
    simp [f,hz]

def observationLaw (P : Measure (E × E)) (f : E → E → E) :=
  P.map (fun p ↦ (p.1, f p.1 p.2))

variable [StandardBorelSpace E] [Nonempty E]

/-- A simulator that is exact on fresh noise and Lipschitz in relative entropy
transfers a transportation inequality to an information inequality. -/
theorem transport_fiber_bound (γ : Measure E) [IsProbabilityMeasure γ] (cost : E → E → ℝ≥0∞)
    (hT : ConditionalTransport γ cost) (A B : E → E → E)
    (hA : Measurable (Function.uncurry A))
    (Q : Kernel E E) [IsMarkovKernel Q] (w : ℝ≥0∞)
    (hsim : ∀ ρ : Measure E, IsProbabilityMeasure ρ →
      ((ρ.prod γ) ⊗ₘ Q.comap (Function.uncurry A) hA).map (fun p ↦ (p.1.1, p.2)) =
        observationLaw (ρ.prod γ) B)
    (hcost : ∀ x n g, w * klDiv (Q (A x g)) (Q (A x n)) ≤ cost n g)
    (P : Measure (E × E)) [IsProbabilityMeasure P] :
    w * jointMutualInformation (observationLaw (P.fst.prod γ) B) ≤
      w * jointMutualInformation (observationLaw P A) + conditionalReferenceKL P γ := by
  by_cases h : conditionalReferenceKL P γ = ⊤
  · simp [h]
  obtain ⟨μ, hμ, hf, hg, hc⟩ := hT P inferInstance h
  let f (p : (E × E) × E) := (p.1.1, p.2)
  have hm : Measurable f := by unfold f; fun_prop
  let K := Q.comap (Function.uncurry A) hA
  let x (p : (E × E) × E) := p.1.1
  let t (p : (E × E) × E) := A p.1.1 p.1.2
  have ht : Measurable t := hA.comp measurable_fst
  have hY : (μ ⊗ₘ K.comap f hm).map (fun p ↦ (x p.1, p.2)) =
      observationLaw (P.fst.prod γ) B := by
    have hF : μ.map f = P.fst.prod γ := hg
    have hMap := compProd_push_input μ f hm K
    rw [hF] at hMap
    rw [← hsim _ inferInstance]
    change _ = ((P.fst.prod γ) ⊗ₘ K).map _
    rw [← hMap, Measure.map_map (by fun_prop) (hm.prodMap measurable_id)]
    rfl
  have hX : μ.map (fun p ↦ (x p,t p)) = observationLaw P A := by
    unfold observationLaw
    rw [← hf, Measure.fst, Measure.map_map
      (show Measurable (fun p : E × E ↦ (p.1, A p.1 p.2)) from measurable_fst.prodMk hA)
      measurable_fst]
    rfl
  have hI := emulation_cost_bound μ x t (measurable_fst.comp measurable_fst) ht (K.comap f hm) Q
  rw [hY, hX] at hI
  refine (mul_le_mul_right hI w).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl (le_trans ?_ hc)
  have hmeas : Measurable (fun p ↦ klDiv ((K.comap f hm) p) (Q (t p))) :=
    measurable_conditional_kl (K.comap f hm) (Q.comap t ht)
  rw [← lintegral_const_mul _ hmeas]
  exact lintegral_mono fun p ↦ hcost p.1.1 p.1.2 p.2

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
