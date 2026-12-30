import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.GaussianSimulation
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.NLetterModel

/-! Scalar and parallel forwarded-noise inequalities. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open InfoTheory CarbonCopyingDirtyPaper

def halfCost (n g : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((n - g)^2 / 2)

/-- Talagrand's Gaussian transportation inequality and measurable selection,
specialized to the scalar standard Gaussian. -/
def ScalarGaussianTransport := ConditionalTransport (gaussianReal 0 1) halfCost

/-- Proposition 2, in additive form, including infinite costs. -/
theorem forwarded_noise_inequality (ht : ScalarGaussianTransport) : ForwardedNoiseInequality := by
  intro Ω V _ _ _ _ μ _ a ha x n z v hx hn hz hv _ hN hind hZ hfresh
  exact forwarded_via_simulator (gaussianReal 0 1) (gaussianReal 0 (residualVariance a))
    halfCost ht (fun x g ↦ a*x + g) (fun x z ↦ x + z) (fun t e ↦ t / a + e)
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop) _
    (scalar_fresh_law ha) (scalar_simulator_cost ha le_rfl) μ x n z v hx hn hz hv hN hind hZ hfresh

def blockCost {d : ℕ} (n g : Fin d → ℝ) : ℝ≥0∞ := ∑ i, halfCost (n i) (g i)

/-- The corresponding published transport and selection input in Euclidean space. -/
def VectorGaussianTransport := ∀ d : ℕ, 0 < d → ConditionalTransport (awgnNoise d 1) blockCost

universe u v

def VectorForwardedNoiseInequality : Prop :=
  ∀ {Ω : Type u} {V : Type v} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (_ : 0 < d)
    (a : ℝ) (_ : 1 < a) (b : Fin d → ℝ) (_ : ∀ i, a ≤ b i)
    (x n z : Ω → Fin d → ℝ) (v : Ω → V),
    Measurable x → Measurable n → Measurable z → Measurable v →
    (∀ i, Integrable (fun p ↦ (x p i)^2) μ) →
    μ.map n = awgnNoise d 1 → IndepFun n x μ →
    μ.map z = awgnNoise d 1 → IndepFun z (fun p ↦ (x p, n p, v p)) μ →
    ENNReal.ofReal (a^2 - 1) * conditionalMutualInformation μ x (fun p i ↦ x p i + z p i) v ≤
      ENNReal.ofReal (a^2 - 1) *
        conditionalMutualInformation μ x (fun p i ↦ b i * x p i + n p i) v +
        conditionalMutualInformation μ v n x

variable {d : ℕ}

private def residualNoise (b : Fin d → ℝ) :=
  Measure.pi (fun i ↦ gaussianReal 0 (residualVariance (b i)))

private instance (b : Fin d → ℝ) : IsProbabilityMeasure (residualNoise b) := by
  unfold residualNoise
  infer_instance

private theorem vector_fresh_law (b : Fin d → ℝ) (hb : ∀ i, 1 < b i) (x : Fin d → ℝ) :
    ((awgnNoise d 1).prod (residualNoise b)).map
      (fun p i ↦ (b i * x i + p.1 i) / b i + p.2 i) =
      (awgnNoise d 1).map (fun z i ↦ x i + z i) := by
  let γ : Fin d → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let ε : Fin d → Measure ℝ := fun i ↦ gaussianReal 0 (residualVariance (b i))
  let f (i : Fin d) (p : ℝ × ℝ) := (b i * x i + p.1) / b i + p.2
  let g (i : Fin d) (z : ℝ) := x i + z
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  have hg (i) : Measurable (g i) := by unfold g; fun_prop
  have : ∀ i, IsProbabilityMeasure (((γ i).prod (ε i)).map (f i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have : ∀ i, IsProbabilityMeasure ((γ i).map (g i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) γ ε
  rw [show awgnNoise d 1 = Measure.pi γ by simp [awgnNoise,γ],
    show residualNoise b = Measure.pi ε from rfl, ← hmp.map_eq,
    Measure.map_map (by fun_prop) hmp.measurable]
  change (Measure.pi (fun i ↦ (γ i).prod (ε i))).map (fun p i ↦ f i (p i)) =
    (Measure.pi γ).map (fun z i ↦ g i (z i))
  rw [Measure.pi_map_pi (f := f) (fun i ↦ (hf i).aemeasurable),
    Measure.pi_map_pi (f := g) (fun i ↦ (hg i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i ↦ scalar_fresh_law (hb i) (x i))

private theorem vector_cost {a : ℝ} (ha : 1 < a) (b : Fin d → ℝ) (hb : ∀ i, a ≤ b i)
    (x n g : Fin d → ℝ) :
    ENNReal.ofReal (a^2-1) *
      klDiv ((residualNoise b).map (fun z i ↦ (b i * x i + g i) / b i + z i))
        ((residualNoise b).map (fun z i ↦ (b i * x i + n i) / b i + z i)) ≤ blockCost n g := by
  let ε : Fin d → Measure ℝ := fun i ↦ gaussianReal 0 (residualVariance (b i))
  let f (v : Fin d → ℝ) (i : Fin d) (z : ℝ) := (b i * x i + v i) / b i + z
  have hf (v i) : Measurable (f v i) := by unfold f; fun_prop
  have : ∀ v i, IsProbabilityMeasure ((ε i).map (f v i)) :=
    fun v i ↦ (Measure.isProbabilityMeasure_map_iff (hf v i).aemeasurable).mpr inferInstance
  change _ * klDiv ((Measure.pi ε).map (fun z i ↦ f g i (z i)))
    ((Measure.pi ε).map (fun z i ↦ f n i (z i))) ≤ _
  rw [Measure.pi_map_pi (f := f g) (fun i ↦ (hf g i).aemeasurable),
    Measure.pi_map_pi (f := f n) (fun i ↦ (hf n i).aemeasurable), klDiv_pi_pi, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ scalar_simulator_cost ha (hb i) (x i) (n i) (g i))

/-- Proposition 3, without any product structure on the source or its posterior. -/
theorem vector_forwarded_noise_inequality (ht : VectorGaussianTransport) :
    VectorForwardedNoiseInequality := by
  intro Ω V _ _ _ _ μ _ d hd a ha b hb x n z v hx hn hz hv _ hN hind hZ hfresh
  exact forwarded_via_simulator (awgnNoise d 1) (residualNoise b) blockCost (ht d hd)
    (fun x g i ↦ b i * x i + g i) (fun x z i ↦ x i + z i) (fun t e i ↦ t i / b i + e i)
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop) _
    (vector_fresh_law b (fun i ↦ ha.trans_le (hb i))) (vector_cost ha b hb)
    μ x n z v hx hn hz hv hN hind hZ hfresh

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
