import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaAuxiliaryVariation
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaMirrorVariation
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaCurvatureAttainment
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaChordDecimalChecks

/-! # Transferring the tilted chord upper bound to the fixed rational witness -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

private theorem certifiedBsscAuxiliaryValue_eq_marginals :
    let W := bcPower binarySkewSymmetricBC 1
    let G := oneBitBinaryAux certifiedBsscG₀ certifiedBsscG₁
      (by norm_num [certifiedBsscG₀]) (by norm_num [certifiedBsscG₁])
    let ν := dmcToBlackwellMeasure G
    certifiedBsscAuxiliaryValue = funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo
      certifiedBsscLam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform := by
  intro W G ν
  have hY : (oneBitBinaryAux 1 (1 / 2) (by norm_num) (by norm_num)).mutualInfo = (marginalFst W).mutualInfo := by
    funext p
    exact (leftReceiverInfo_eq_dmc p).symm.trans (leftReceiverInfo_eq_bssc_power p)
  have hZ : (oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)).mutualInfo = (marginalSnd W).mutualInfo := by
    funext p
    change (oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)).mutualInfo p =
      (marginalSnd (bcPower binarySkewSymmetricBC 1)).mutualInfo p
    rw [← bssc_y_mi_skew, ← leftReceiverInfo_eq_bssc_power, oneBit_complement_mass, ← auxiliaryInfo_eq_dmc]
    let t := p.pmf (fun _ => true)
    change auxiliaryInfo (1 / 2) 0 t = leftReceiverInfo (1 - t)
    unfold auxiliaryInfo leftReceiverInfo
    have hZero : binaryEntropy 0 = 0 := by norm_num [binaryEntropy, negPLogP, log2]
    rw [Known.binaryEntropy_half, hZero, show (1 - t) * (1 / 2) + t * 0 = (1 - t) / 2 by ring]
    ring
  change funcFGKlam (oneBitBinaryAux 1 (1 / 2) (by norm_num) (by norm_num)).mutualInfo
    (oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)).mutualInfo certifiedBsscLam ν
    (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform = _
  rw [hY, hZ]

/-- The actual rational witness value differs from the tilted root's chord
value by at most thirty times the row rounding error. -/
theorem certifiedBsscAuxiliaryValue_le_tilted_chord_add (cw : ChordWitness) {g₀ g₁ ε : ℝ}
    (hLam : cw.lam = certifiedBsscLam) (hε : 0 ≤ ε)
    (h₀ : g₀ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) (h₁ : g₁ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8))
    (hRow₀ : |certifiedBsscG₀ - g₀| ≤ ε) (hRow₁ : |certifiedBsscG₁ - g₁| ≤ ε)
    (hEnvelope : ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁)) :
    certifiedBsscAuxiliaryValue ≤ cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) + 30 * ε := by
  let W := bcPower binarySkewSymmetricBC 1
  have h₀' : g₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have h₁' : g₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  let G := oneBitBinaryAux certifiedBsscG₀ certifiedBsscG₁
    (by norm_num [certifiedBsscG₀]) (by norm_num [certifiedBsscG₁])
  let ν := dmcToBlackwellMeasure G
  let H := oneBitBinaryAux g₀ g₁ h₀' h₁'
  let μ := dmcToBlackwellMeasure H
  have hYabove : BddAbove (Set.range (marginalFst W).mutualInfo) := by
    obtain ⟨C, hC⟩ := Bridge.dmc_mutualInfo_bddAbove (marginalFst W)
    refine ⟨C, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hC ⟨p, rfl⟩
  have hYbelow : BddBelow (Set.range (marginalFst W).mutualInfo) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact Known.dmc_mutualInfo_nonneg _ _⟩
  have hDist (p : ProbDist (BoolVec 1)) : |blackwellMI ν p - blackwellMI μ p| ≤ 6 * ε := by
    rw [blackwellMI_dmcToBlackwellMeasure G p, blackwellMI_dmcToBlackwellMeasure H p]
    change |G.mutualInfo p - H.mutualInfo p| ≤ 6 * ε
    dsimp only [G, H]
    rw [← auxiliaryInfo_eq_dmc, ← auxiliaryInfo_eq_dmc]
    exact auxiliaryInfo_distance_le g₀ g₁ certifiedBsscG₀ certifiedBsscG₁ ε h₀ h₁
      (by norm_num [certifiedBsscG₀, Set.mem_Icc]) (by norm_num [certifiedBsscG₁, Set.mem_Icc])
      hRow₀ hRow₁ ⟨p.nonneg _, Bridge.pmf_le_one p _⟩
  have hStable := funcFGKlam_uniform_mirror_le_of_auxiliary_distance (marginalFst W).mutualInfo (marginalSnd W).mutualInfo
    certifiedBsscLam ν μ (by norm_num [certifiedBsscLam]) (by norm_num [certifiedBsscLam])
    (fun p => (bssc_y_mi_skew p).symm) hYabove hYbelow (6 * ε) (by positivity) hDist
  have hAttain := cw.bssc_FGK_attains_chord_of_scalar_checks g₀ g₁ h₀' h₁' hEnvelope
  rw [hLam] at hAttain
  rw [certifiedBsscAuxiliaryValue_eq_marginals]
  change funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo certifiedBsscLam ν
    (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform ≤ _
  refine hStable.trans_eq ?_
  rw [hAttain]
  ring

private theorem fgkWeighted_root_rows_close_to_printed {z : Fin 6 → ℝ} (hz : z ∈ optimizerBox fgkWeightedOptimizerCenter) :
    |certifiedBsscG₀ - z 0| ≤ 1 / 10 ^ 18 ∧ |certifiedBsscG₁ - z 1| ≤ 1 / 10 ^ 18 := by
  have h (i : Fin 6) : |z i - fgkWeightedOptimizerCenter i| ≤ optimizerBoxRadius + 1 / optimizerBoxScale := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm (z - fgkWeightedOptimizerCenter) i).trans (optimizerBox_norm_le hz)
  have h₀ := abs_le.mp (h 0)
  have h₁ := abs_le.mp (h 1)
  norm_num [fgkWeightedOptimizerCenter, optimizerBoxRadius, optimizerBoxScale] at h₀ h₁
  constructor
  · apply abs_le.mpr
    norm_num [certifiedBsscG₀]
    exact ⟨by linarith only [h₀.2], by linarith only [h₀.1]⟩
  · apply abs_le.mpr
    norm_num [certifiedBsscG₁]
    exact ⟨by linarith only [h₁.2], by linarith only [h₁.1]⟩

/-- The fixed rational mirror pair in the manuscript lies below the printed
decimal bound by comparison with the exact tilted chord. -/
theorem certifiedBsscAuxiliaryValue_le_printed_decimal :
    certifiedBsscAuxiliaryValue ≤ (3692969459692060 : ℝ) / 10 ^ 16 := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hBox, _, hEnvelope⟩ := fgkWeighted_stationary_exact_envelope_in_box
  have hRows₀ : g₀ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have hRows₁ : g₁ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  obtain ⟨hDist₀, hDist₁⟩ := fgkWeighted_root_rows_close_to_printed hBox
  have hVariation := certifiedBsscAuxiliaryValue_le_tilted_chord_add cw hLam
    (ε := 1 / 10 ^ 18) (by norm_num) hRows₀ hRows₁ hDist₀ hDist₁ hEnvelope
  have hUpper := (fgk_exactChord_value_in_printed_interval true cw hLam hBox).2
  norm_num [fgkChordDecimalUpper] at hUpper
  linarith only [hUpper, hVariation]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.certifiedBsscAuxiliaryValue_le_tilted_chord_add,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.certifiedBsscAuxiliaryValue_le_printed_decimal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
