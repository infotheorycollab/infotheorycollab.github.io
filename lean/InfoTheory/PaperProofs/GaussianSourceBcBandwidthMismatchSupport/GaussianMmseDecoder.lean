import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Physical receiver MMSE and a measurable decoder attaining it. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Physical receiver output and its observation sigma-algebra. -/
def JsccCode.receiverOutput {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) (ω : code.Ω) : Fin n → ℝ :=
  code.X ω + code.Z j ω

theorem JsccCode.receiverOutput_measurable {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) : Measurable (code.receiverOutput j) :=
  code.X_meas.add (code.Z_meas j)

/-- The normalized posterior source MMSE for an actual receiver, independent
of the decoder initially chosen for that receiver. -/
def JsccCode.receiverMmse {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) : ℝ :=
  let H := MeasurableSpace.comap (code.receiverOutput j) inferInstance
  letI : MeasurableSpace code.Ω := code.mΩ
  (∫ ω, (conditionalCrossCovariance code.prob H code.S code.S ω).trace ∂code.prob) / (k : ℝ)

/-- The trace of the conditional covariance integrates to the risk of the
conditional-mean estimator. -/
theorem conditionalTrace_integral_eq_posteriorMse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {n : ℕ} {U : Ω → Fin n → ℝ} (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) :
    (∫ ω, (@conditionalCrossCovariance Ω (Fin n) (Fin n) mΩ μ H U U ω).trace ∂μ) =
      ∫ ω, vecNormSq (U ω - fun i => μ[fun y => U y i | H] ω) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let M (ω : Ω) (i : Fin n) := μ[fun y => U y i | H] ω
  let A := conditionalCrossCovariance μ H U U
  have hLp (i : Fin n) : MemLp (fun ω => M ω i) 2 μ := (hU i).condExp (by norm_num)
  have hAi (i : Fin n) : Integrable (fun ω => A ω i i) μ :=
    integrable_condExp.sub ((hLp i).integrable_mul (hLp i))
  have hRisk (i : Fin n) : Integrable (fun ω => (U ω i - M ω i) ^ 2) μ :=
    ((hU i).sub (hLp i)).integrable_sq
  change (∫ ω, ∑ i, A ω i i ∂μ) = ∫ ω, ∑ i, (U ω i - M ω i) ^ 2 ∂μ
  rw [integral_finsetSum Finset.univ (fun i _ => hAi i), integral_finsetSum Finset.univ (fun i _ => hRisk i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hCentered := condExp_centered_mul hH (hU i) (hU i)
  change μ[fun ω => (U ω i - M ω i) * (U ω i - M ω i) | H] =ᵐ[μ]
    (fun ω => A ω i i) at hCentered
  rw [← integral_congr_ae hCentered, integral_condExp hH]
  simp only [pow_two]

/-- Every receiver admits a measurable decoder which attains the normalized
MMSE on the same code sample. -/
theorem JsccCode.exists_receiverMmse_decoder {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) :
    ∃ g : (Fin n → ℝ) → Fin k → ℝ, Measurable g ∧
      Integrable (fun ω => vecNormSq (code.S ω - g (code.receiverOutput j ω))) code.prob ∧
      (∫ ω, vecNormSq (code.S ω - g (code.receiverOutput j ω)) ∂code.prob) / (k : ℝ) =
        code.receiverMmse j := by
  let H := MeasurableSpace.comap (code.receiverOutput j) inferInstance
  letI : MeasurableSpace code.Ω := code.mΩ
  let M (ω : code.Ω) (i : Fin k) := code.prob[fun y => code.S y i | H] ω
  have hH : H ≤ code.mΩ := (code.receiverOutput_measurable j).comap_le
  have hMeas : @Measurable code.Ω (Fin k → ℝ) H inferInstance M :=
    (@measurable_pi_iff code.Ω (Fin k) (fun _ => ℝ) H _ M).mpr fun i =>
      (stronglyMeasurable_condExp (μ := code.prob) (m := H) (f := fun ω => code.S ω i)).measurable
  obtain ⟨g, hg, hFactor⟩ := hMeas.exists_eq_measurable_comp
  have hEval (ω : code.Ω) : M ω = g (code.receiverOutput j ω) := congrFun hFactor ω
  have hS (i : Fin k) : MemLp (fun ω => code.S ω i) 2 code.prob :=
    memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i
  have hLp (i : Fin k) : MemLp (fun ω => M ω i) 2 code.prob := (hS i).condExp (by norm_num)
  refine ⟨g, hg, ?_, ?_⟩
  · simp_rw [← hEval]
    unfold vecNormSq
    exact integrable_finsetSum Finset.univ fun i _ => ((hS i).sub (hLp i)).integrable_sq
  · unfold JsccCode.receiverMmse
    simp_rw [← hEval]
    exact congrArg (fun x => x / (k : ℝ)) (conditionalTrace_integral_eq_posteriorMse hH hS).symm

/-- Choose the posterior mean as each receiver's decoder, keeping the
source, channel noises, and encoder on the original sample space. -/
def JsccCode.withMmseDecoders {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) : JsccCode K P N k n :=
  { code with
    g := fun j => Classical.choose (code.exists_receiverMmse_decoder j)
    g_meas := fun j => (Classical.choose_spec (code.exists_receiverMmse_decoder j)).1
    dist_sq_int := fun j => (Classical.choose_spec (code.exists_receiverMmse_decoder j)).2.1 }

theorem JsccCode.withMmseDecoders_distortion {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) :
    code.withMmseDecoders.distortion j = code.receiverMmse j :=
  (Classical.choose_spec (code.exists_receiverMmse_decoder j)).2.2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
