import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.MainTheorems
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeActualCodewords

/-! Construct the stability profile of an arbitrary finite relay input law. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Every stability-profile field apart from the per-SNR test follows from the
operational Gaussian probe and pinning estimates on the codeword law. -/
theorem relayCodeProfile_of_perSnrTest [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (p : RelayParams)
    (hn : 0 < n) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 ≤ ε) (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ (1 / (n : ℝ)) * mi (priorLaw n π) (c.codewordLabel ∘ Prod.fst)
      (fun z => (c.Y p.S13 z, c.J p.S12 z)))
    (hTest : let m t := c.relayProbeMeanRisk_prior p.S12 t π
      let κ t := c.compressed.relayProbeKappa p.S12 t (π.map c.compressedLabel)
      ∀ t w, 0 ≤ t → 0 < w → p.Phi (m t + w) w ≤
        p.beta ε + Real.sqrt (2 * p.S12 * (m t + w) * (1 + m t / w) * κ t)) :
    Nonempty (CodeProfile p ε) := by
  let π' := π.map c.compressedLabel
  let m := fun t => c.compressed.relayProbeMeanRisk_prior p.S12 t π'
  let L := fun t => c.compressed.relayProbeInformation_prior p.S12 t π'
  let κ := fun t => c.compressed.relayProbeKappa p.S12 t π'
  let d := c.compressed.relayProbeInitialEntropyPower p.S12 π'
  let k := (sSup (c.compressed.relayPriorCorrelations p.S12 π')) ^ 2
  have hNear' : p.b - ε ≤ c.compressed.priorRateMI π' p.S12 p.S13 := by
    rw [c.compressed_priorRateMI p.S12 p.S13 π]
    exact hNear
  obtain ⟨_, hd_min, hd_le_k, hk, _, _⟩ :=
    c.compressed.pinning_on_prior π' hCT p hn hε hK hNear'
  obtain ⟨hAnti, hInt⟩ :=
    c.compressed.relayProbe_conditionalIMMSE hIM c.compressed_injective p.S12 π'
  have hTest' (t w : ℝ) (ht : 0 ≤ t) (hw : 0 < w) : p.Phi (m t + w) w ≤
      p.beta ε + Real.sqrt (2 * p.S12 * (m t + w) * (1 + m t / w) * κ t) := by
    change p.Phi (c.compressed.relayProbeMeanRisk_prior p.S12 t π' + w) w ≤ _
    simp only [m, π', c.compressed_relayProbeMeanRisk p.S12 t π]
    exact hTest t w ht hw
  exact ⟨{
    d := d
    k := k
    m := m
    L := L
    κ := κ
    hd_min := hd_min
    hd_le_k := hd_le_k
    hk_max := hk.trans (min_le_right _ _)
    hk_le_one := hk.trans (min_le_left _ _)
    hm_anti := hAnti
    hm_nn := fun t _ => (c.compressed.relayProbe_conditionalMeanError_pos hn
      c.compressed_injective p.S12 t π').le
    hm_le_inv := fun _ ht => c.compressed.relayProbe_conditionalMeanError_le_prior hn p.S12 ht π'
    hL_def := hInt
    hκ_nn := fun t _ => (c.compressed.relayProbeKappa_identity hn c.compressed_injective p.S12 t π').1
    hκ_eq := fun t _ => (c.compressed.relayProbeKappa_identity hn c.compressed_injective p.S12 t π').2.2
    htim := fun _ hT => c.compressed.relayProbe_transport_first hCT hIM c.compressed_injective
      hn p.S12 π' hT
    htest := hTest'
  }⟩

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
