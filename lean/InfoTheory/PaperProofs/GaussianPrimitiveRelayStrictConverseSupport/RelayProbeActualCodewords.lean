import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCodewordCompression
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeGaussianEquality

/-! Transport–I–MMSE inequalities on the true transmitted-codeword state. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Lemma 4 for an arbitrary code and finite prior. The posterior divergence is
evaluated on the equivalent distinct-codeword law of the original observation. -/
theorem relayProbe_transport_actualCodewords [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hn : 0 < n)
    (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] {T : ℝ} (hT : 0 < T) :
    let m t := c.relayProbeMeanRisk_prior S t π
    let L t := c.relayProbeInformation_prior S t π
    let κ t := c.compressed.relayProbeKappa S t (π.map c.compressedLabel)
    let d := Real.exp (-2 * (condEnt (priorLaw n π) (c.J S) (c.codewordLabel ∘ Prod.fst) / (n : ℝ)))
    let k := (sSup (stateGaussianJointCorrelations
      ((priorLaw n π).map (c.actualCodewordState S)) (c.actualCodewordSlice S))) ^ 2
    ((∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) ≤ k) ∧
      (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t)) ≤ k - d := by
  have h := c.compressed.relayProbe_transport_inequalities hCT hIM c.compressed_injective
    hn S (π.map c.compressedLabel) hT
  dsimp only at h ⊢
  simp_rw [c.compressed_relayProbeMeanRisk S, c.compressed_relayProbeInformation S,
    c.compressed_relayProbeInitialEntropyPower S π] at h
  rw [c.actualCodewordCorrelations_eq S π]
  exact h

/-- The exact equality assertion in Lemma 4 on the true codeword and relay-index
state. No injectivity hypothesis is imposed on the original code. -/
theorem relayProbe_transport_gaussianEquality_actualCodewords [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hn : 0 < n)
    (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (a : Set.range c.x × Fin K → V n)
    (hGaussian : ∀ᵐ f ∂((priorLaw n π).map (c.actualCodewordState S)),
      c.actualCodewordSlice S f = (gam n 1).map (fun z => a f +
        Real.sqrt (Real.exp (-2 *
          (condEnt (priorLaw n π) (c.J S) (c.codewordLabel ∘ Prod.fst) / (n : ℝ)))) • z))
    {T : ℝ} (hT : 0 < T) :
    let m t := c.relayProbeMeanRisk_prior S t π
    let L t := c.relayProbeInformation_prior S t π
    let κ t := c.compressed.relayProbeKappa S t (π.map c.compressedLabel)
    let d := Real.exp (-2 * (condEnt (priorLaw n π) (c.J S) (c.codewordLabel ∘ Prod.fst) / (n : ℝ)))
    let k := (sSup (stateGaussianJointCorrelations
      ((priorLaw n π).map (c.actualCodewordState S)) (c.actualCodewordSlice S))) ^ 2
    ((∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) = k) ∧
      (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t)) = k - d := by
  let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
  let π' := π.map c.compressedLabel
  let ρ' := (priorLaw n π').map (fun p => (p.1, c.compressed.J S p))
  have hState : ρ'.map E = (priorLaw n π).map (c.actualCodewordState S) :=
    c.compressed_actualCodewordState_map S π
  have hGaussian' : ∀ᵐ f ∂ρ', c.compressed.relaySliceKernel S f =
      (gam n 1).map (fun z => (a ∘ E) f + Real.sqrt
        (c.compressed.relayProbeInitialEntropyPower S π') • z) := by
    rw [← hState] at hGaussian
    refine (ae_of_ae_map E.measurable.aemeasurable hGaussian).mono ?_
    intro f hf
    have hK : c.actualCodewordSlice S (E f) = c.compressed.relaySliceKernel S f := by
      change c.compressed.relaySliceKernel S (E.symm (E f)) = _
      rw [E.symm_apply_apply]
    rw [hK] at hf
    rw [c.compressed_relayProbeInitialEntropyPower S π]
    exact hf
  have h := c.compressed.relayProbe_transport_gaussian_equality hCT hIM c.compressed_injective
    hn S π' (a ∘ E) hGaussian' hT
  dsimp only [π'] at h
  dsimp only at h ⊢
  simp_rw [c.compressed_relayProbeMeanRisk S, c.compressed_relayProbeInformation S,
    c.compressed_relayProbeInitialEntropyPower S π] at h
  rw [c.actualCodewordCorrelations_eq S π]
  exact h

/-- Lemma 5(iii)'s unconditional inequality uses the actual relay-state
correlation, not a correlation conditioned on a choice of message label. -/
theorem relayProbe_informationSquare_actualCodewords [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hn : 0 < n)
    (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] {t : ℝ} (ht : 0 < t) :
    let L := c.relayProbeInformation_prior S t π
    let d := Real.exp (-2 * (condEnt (priorLaw n π) (c.J S) (c.codewordLabel ∘ Prod.fst) / (n : ℝ)))
    L ^ 2 / t + d * Real.exp (-L) ≤ (sSup (stateGaussianJointCorrelations
      ((priorLaw n π).map (c.actualCodewordState S)) (c.actualCodewordSlice S))) ^ 2 := by
  have h := c.compressed.relayProbe_information_square_bound hCT hIM c.compressed_injective
    hn S (π.map c.compressedLabel) ht
  dsimp only at h ⊢
  simp_rw [c.compressed_relayProbeInformation S t π,
    c.compressed_relayProbeInitialEntropyPower S π] at h
  rw [c.actualCodewordCorrelations_eq S π]
  exact h

/-- Lemma 5(iii)'s interval bound under the actual transmitted-codeword
near-equality hypothesis, allowing repetitions in the original message codebook. -/
theorem relayProbe_informationSublevel_actualCodewords [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE)
    (p : RelayParams) (hn : 0 < n) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 ≤ ε) (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ (1 / (n : ℝ)) * mi (priorLaw n π) (c.codewordLabel ∘ Prod.fst)
      (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hLarge : p.kMax ε < a ^ 2 / t + p.dMin ε * Real.exp (-a)) :
    ∀ s, 0 ≤ s → s ≤ t → c.relayProbeInformation_prior p.S12 s π < a := by
  let π' := π.map c.compressedLabel
  have hNear' : p.b - ε ≤ c.compressed.priorRateMI π' p.S12 p.S13 := by
    rw [c.compressed_priorRateMI p.S12 p.S13 π]
    exact hNear
  obtain ⟨_, hd, hdk, hk, _, _⟩ := c.compressed.pinning_on_prior π' hCT p hn hε hK hNear'
  have hdPos : 0 < p.dMin ε := mul_pos p.a_pos (Real.exp_pos _)
  obtain ⟨hAnti, hIntegral⟩ :=
    c.compressed.relayProbe_conditionalIMMSE hIM c.compressed_injective p.S12 π'
  have hPos (s : ℝ) :=
    c.compressed.relayProbe_conditionalMeanError_pos hn c.compressed_injective p.S12 s π'
  have hFirst :=
    c.compressed.relayProbe_transport_first hCT hIM c.compressed_injective hn p.S12 π' ht
  have hBound := (lemma_5_part3 ht hAnti
    (fun s _ => (hPos s).le) hIntegral hFirst hdk).2
      hdPos hd (hk.trans (min_le_right _ _)) ha hLarge
  intro s hs hst
  rw [← c.compressed_relayProbeInformation p.S12 s π]
  exact hBound s hs hst

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
