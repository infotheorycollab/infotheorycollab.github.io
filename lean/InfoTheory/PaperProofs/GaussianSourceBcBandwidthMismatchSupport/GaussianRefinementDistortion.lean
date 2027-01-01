import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRefinementErrorBudget
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Regularity

/-! Distortion after reliable transmission of a finite refinement message. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Bounded reconstructions and an independent maximal-error digital
channel retain the noiseless refinement distortion up to a vanishing
term controlled by the source second moment. -/
theorem gaussianRefinement_distortion_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k r M : ℕ} (C : AwgnCode r M)
    (N : ℝ) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hMax : ∀ m, awgnErrorProb C N m ≤ ENNReal.ofReal ε)
    (S : Ω → Fin k → ℝ) (hS : Measurable S) (hS₂ : Integrable (fun ω => vecNormSq (S ω)) μ)
    (msg : Ω → Fin M) (hMsg : Measurable msg)
    (out : Fin M × Ω → Fin k → ℝ) (hOut : Measurable out)
    (hEnergy : ∀ m ω, vecNormSq (out (m, ω)) ≤ B) :
    let ν := awgnNoise r N
    let demod (z : Ω × (Fin r → ℝ)) := C.decoder (C.encoder (msg z.1) + z.2)
    let L (z : Ω × (Fin r → ℝ)) := vecNormSq (S z.1 - out (demod z, z.1))
    let G (ω : Ω) := vecNormSq (S ω - out (msg ω, ω))
    Integrable L (μ.prod ν) ∧
      (∫ z, L z ∂(μ.prod ν)) ≤ (∫ ω, G ω ∂μ) + ε * (2 * (∫ ω, vecNormSq (S ω) ∂μ) + 2 * B) := by
  intro ν demod L G
  let E := {z : Ω × (Fin r → ℝ) | demod z ≠ msg z.1}
  let W (ω : Ω) := 2 * vecNormSq (S ω) + 2 * B
  have hW : Integrable W μ := (hS₂.const_mul 2).add (integrable_const _)
  have hW₀ (ω : Ω) : 0 ≤ W ω :=
    add_nonneg (mul_nonneg (by norm_num) (vecNormSq_nonneg _)) (mul_nonneg (by norm_num) hB)
  have hFst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hDemod : Measurable demod := C.measurable_decoder.comp
    (((measurable_of_finite C.encoder).comp (hMsg.comp measurable_fst)).add measurable_snd)
  have hL : Measurable L := measurable_vecNormSq.comp
    ((hS.comp measurable_fst).sub (hOut.comp (hDemod.prodMk measurable_fst)))
  have hG : Measurable G := measurable_vecNormSq.comp (hS.sub (hOut.comp (hMsg.prodMk measurable_id)))
  have hWL (z : Ω × (Fin r → ℝ)) : L z ≤ W z.1 :=
    (vecNormSq_sub_le _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hEnergy _ _) (by norm_num)) _)
  have hWG (ω : Ω) : G ω ≤ W ω :=
    (vecNormSq_sub_le _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hEnergy _ _) (by norm_num)) _)
  have hLI : Integrable L (μ.prod ν) := by
    refine (hFst.integrable_comp_of_integrable hW).mono' hL.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    exact hWL z
  have hGI : Integrable G μ := by
    refine hW.mono' hG.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    exact hWG ω
  obtain ⟨hErr, hBudget⟩ := awgn_maximalError_weighted_loss μ C N hε hMax msg hMsg W hW hW₀
  have hComp (z : Ω × (Fin r → ℝ)) : L z ≤ G z.1 + E.indicator (W ∘ Prod.fst) z := by
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact (hWL z).trans (le_add_of_nonneg_left (vecNormSq_nonneg _))
    · rw [Set.indicator_of_notMem hz, add_zero]
      have hCorrect : demod z = msg z.1 := Classical.not_not.mp hz
      unfold L G
      rw [hCorrect]
  refine ⟨hLI, ?_⟩
  calc
    _ ≤ ∫ z, G z.1 + E.indicator (W ∘ Prod.fst) z ∂(μ.prod ν) :=
      integral_mono hLI ((hFst.integrable_comp_of_integrable hGI).add hErr) hComp
    _ = (∫ z, (G ∘ Prod.fst) z ∂(μ.prod ν)) +
        ∫ z, E.indicator (W ∘ Prod.fst) z ∂(μ.prod ν) :=
      integral_add (hFst.integrable_comp_of_integrable hGI) hErr
    _ = (∫ ω, G ω ∂μ) + ∫ z, E.indicator (W ∘ Prod.fst) z ∂(μ.prod ν) := by
      have hg := integral_map (μ := μ.prod ν) hFst.measurable.aemeasurable hG.aestronglyMeasurable
      rw [hFst.map_eq] at hg
      exact congrArg (fun x => x + ∫ z, E.indicator (W ∘ Prod.fst) z ∂(μ.prod ν)) hg.symm
    _ ≤ _ := by
      have h := add_le_add_right hBudget (∫ ω, G ω ∂μ)
      unfold W at h
      rw [integral_add (hS₂.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at h
      exact h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
