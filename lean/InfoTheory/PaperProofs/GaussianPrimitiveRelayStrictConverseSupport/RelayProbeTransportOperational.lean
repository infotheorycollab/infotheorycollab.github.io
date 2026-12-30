import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeFiniteTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordPinning

/-! The relay transport–I–MMSE inequalities and operational probe bound. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The entropy-power lower bound on the squared correlation holds for every
finite relay prior. -/
theorem relayProbe_entropyPower_le_correlation [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hn : 0 < n) (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.relayProbeInitialEntropyPower S π ≤ (sSup (c.relayPriorCorrelations S π)) ^ 2 := by
  let e := condEnt (priorLaw n π) (c.J S) Prod.fst / (n : ℝ)
  let R := c.relayPriorCorrelations S π
  have hBdd : BddAbove R := ⟨1, fun _ hr => c.relayPriorCorrelations_le_one hn S π hr⟩
  obtain ⟨r, hr, hCorr⟩ := c.exists_relayPriorCorrelation hCT hn S π
  have hSup : Real.exp (-e) ≤ sSup R := hCorr.trans (le_csSup hBdd hr)
  calc
    _ = Real.exp (-e) ^ 2 := by
      unfold relayProbeInitialEntropyPower
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hSup 2

/-- The first transport inequality of Lemma 4 follows by taking the uniform
right-endpoint sums of the actual relay probe risk. -/
theorem relayProbe_transport_first [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] {T : ℝ} (hT : 0 < T) :
    let m t := c.relayProbeMeanRisk_prior S t π
    let L t := c.relayProbeInformation_prior S t π
    let d := c.relayProbeInitialEntropyPower S π
    let k := (sSup (c.relayPriorCorrelations S π)) ^ 2
    (∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) ≤ k := by
  let m t := c.relayProbeMeanRisk_prior S t π
  let L t := c.relayProbeInformation_prior S t π
  let d := c.relayProbeInitialEntropyPower S π
  let k := (sSup (c.relayPriorCorrelations S π)) ^ 2
  obtain ⟨hAnti, _⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  change (∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) ≤ k
  refine lemma_4_first hT hAnti
    (fun t _ => (c.relayProbe_conditionalMeanError_pos hn hinj S t π).le) ?_
  intro j hj
  let Δ := T / (j : ℝ)
  let u := Real.sqrt Δ
  have hΔ : 0 < Δ := div_pos hT (Nat.cast_pos.mpr hj)
  have hu : 0 < u := Real.sqrt_pos.mpr hΔ
  have hsq : u ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hTerm : (j : ℝ) * Δ = T := by dsimp [Δ]; field_simp [(Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj) : (j : ℝ) ≠ 0)]
  have h := c.relayProbe_finiteTransport_prior hCT hIM hinj hn S π hj hu
  change (∑ i : Fin j, u ^ 2 * m (((i.1 + 1 : ℕ) : ℝ) * u ^ 2) ^ 2) +
    d * Real.exp (-L ((j : ℝ) * u ^ 2)) ≤ k at h
  rw [hsq, hTerm] at h
  exact h

/-- Both inequalities in Lemma 4 for the actual joint codeword, relay index,
relay output, and Gaussian probe, under any finite codeword prior. -/
theorem relayProbe_transport_inequalities [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] {T : ℝ} (hT : 0 < T) :
    let m t := c.relayProbeMeanRisk_prior S t π
    let L t := c.relayProbeInformation_prior S t π
    let κ t := c.relayProbeKappa S t π
    let d := c.relayProbeInitialEntropyPower S π
    let k := (sSup (c.relayPriorCorrelations S π)) ^ 2
    ((∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) ≤ k) ∧
      (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t)) ≤ k - d := by
  let first := c.relayProbe_transport_first hCT hIM hinj hn S π hT
  obtain ⟨hAnti, hIntegral⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  exact ⟨first, lemma_4_deficit hT (Real.exp_pos _) hAnti
    (fun t _ => (c.relayProbe_conditionalMeanError_pos hn hinj S t π).le) hIntegral
    (fun t _ => (c.relayProbeKappa_identity hn hinj S t π).2.2) first⟩

/-- The first assertion of Lemma 5(iii) applies to the actual finite-prior
conditional Gaussian probe at every positive probe SNR. -/
theorem relayProbe_information_square_bound [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] {t : ℝ} (ht : 0 < t) :
    let L := c.relayProbeInformation_prior S t π
    let d := c.relayProbeInitialEntropyPower S π
    L ^ 2 / t + d * Real.exp (-L) ≤ (sSup (c.relayPriorCorrelations S π)) ^ 2 := by
  obtain ⟨hAnti, hIntegral⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  exact (lemma_5_part3 ht hAnti
    (fun s _ => (c.relayProbe_conditionalMeanError_pos hn hinj S s π).le) hIntegral
    (c.relayProbe_transport_first hCT hIM hinj hn S π ht)
    (c.relayProbe_entropyPower_le_correlation hCT hn S π)).1

/-- Under the actual near-equality hypothesis of the manuscript, the strict
sublevel bound for the finite-prior probe applies on the whole interval. -/
theorem relayProbe_information_sublevel_on_codewords [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (p : RelayParams) (hn : 0 < n) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 ≤ ε) (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ (1 / (n : ℝ)) * mi (priorLaw n π) ((c.codewordEquiv hinj) ∘ Prod.fst)
      (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hLarge : p.kMax ε < a ^ 2 / t + p.dMin ε * Real.exp (-a)) :
    ∀ s, 0 ≤ s → s ≤ t → c.relayProbeInformation_prior p.S12 s π < a := by
  have hRate : mi (priorLaw n π) ((c.codewordEquiv hinj) ∘ Prod.fst)
      (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)) =
      mi (priorLaw n π) Prod.fst (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)) := by
    let Ω := Fin M × V n × V n
    let μ := priorLaw n π
    let W := (Prod.fst : Ω → Fin M)
    let Y (ω : Ω) := (c.Y p.S13 ω, c.J p.S12 ω)
    let e := (c.codewordEquiv hinj).toEquiv
    have hW : Measurable W := measurable_fst
    have hY : Measurable Y := (c.measurable_Y p.S13).prodMk (c.measurable_J p.S12)
    have hC : Measurable (fun _ : Ω => ()) := measurable_const
    have hMarg := condEnt_equiv_finite (μ := μ) hW hC e
    have hCond := condEnt_equiv_finite (μ := μ) hW hY e
    change condEnt μ (e ∘ W) (fun _ => ()) - condEnt μ (e ∘ W) Y =
      condEnt μ W (fun _ => ()) - condEnt μ W Y
    exact congrArg₂ (· - ·) hMarg hCond
  rw [hRate] at hNear
  obtain ⟨_, hd, hdk, hk, _, _⟩ := c.pinning_on_prior π hCT p hn hε hK hNear
  have hdPos : 0 < p.dMin ε := mul_pos p.a_pos (Real.exp_pos _)
  obtain ⟨hAnti, hIntegral⟩ := c.relayProbe_conditionalIMMSE hIM hinj p.S12 π
  exact (lemma_5_part3 ht hAnti
    (fun s _ => (c.relayProbe_conditionalMeanError_pos hn hinj p.S12 s π).le) hIntegral
    (c.relayProbe_transport_first hCT hIM hinj hn p.S12 π ht) hdk).2
      hdPos hd (hk.trans (min_le_right _ _)) ha hLarge

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
