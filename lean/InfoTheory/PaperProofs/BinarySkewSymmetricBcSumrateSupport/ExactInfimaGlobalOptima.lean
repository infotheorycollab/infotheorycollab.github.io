import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaChordDecimalChecks
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaCurvatureAttainment
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktConcreteSigns

/-! # Exact one-letter minima over all Blackwell measures -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

noncomputable def bsscOneBitFJ (ν : BlackwellMeasure 1) : ℝ :=
  let W := bcPower binarySkewSymmetricBC 1
  funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform

noncomputable def bsscOneBitFGK (lam : ℝ) (νρ : BlackwellMeasure 1 × BlackwellMeasure 1) : ℝ :=
  let W := bcPower binarySkewSymmetricBC 1
  funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo lam νρ.1 νρ.2 ProbDist.uniform

/-- The one-auxiliary infinite-dimensional infimum is in the printed decimal
interval and the reported binary symmetric measure is its unique minimizer. -/
theorem bssc_FJ_exact_infimum :
    sInf (Set.range bsscOneBitFJ) ∈ Set.Icc (3693173060305694 / 10 ^ 16 : ℝ) (3693173060305736 / 10 ^ 16) ∧
      ∃ a, ∃ ha : a ∈ Set.Icc (189954107110431 / 10 ^ 15 : ℝ) (189954107110432 / 10 ^ 15),
        let ν := dmcToBlackwellMeasure (oneBitBinaryAux a (1 - a)
          ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩)
        bsscOneBitFJ ν = sInf (Set.range bsscOneBitFJ) ∧
          ∀ μ, bsscOneBitFJ μ = sInf (Set.range bsscOneBitFJ) → μ = ν := by
  obtain ⟨a, ha, cw, hLam, hBox, hRoot, hEnvelope⟩ := fj_stationary_exact_envelope_in_box
  have ha' : a ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have haUnit : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'.1.le, by linarith [ha'.2]⟩
  let ν := dmcToBlackwellMeasure (oneBitBinaryAux a (1 - a) haUnit
    ⟨sub_nonneg.mpr haUnit.2, sub_le_self _ haUnit.1⟩)
  obtain ⟨h₁, h₂, hL, hM⟩ := singleKkt_signs_in_optimizerBox cw hBox
  obtain ⟨hMin, hUnique⟩ := cw.bssc_FJ_unique_of_symmetric_signs hLam ha' hRoot hEnvelope h₁ h₂ hL hM
  have hInf : sInf (Set.range bsscOneBitFJ) = bsscOneBitFJ ν := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ν, rfl⟩, ?_⟩
    rintro _ ⟨μ, rfl⟩
    exact hMin μ
  have hValue : bsscOneBitFJ ν = cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo a (1 - a)) :=
    cw.bssc_FJ_attains_chord_of_scalar_checks hLam a haUnit
      hEnvelope.innerConcave hEnvelope.innerMajorant hEnvelope.outerContact
  refine ⟨?_, a, ha, hInf.symm, ?_⟩
  · rw [hInf, hValue]
    exact fj_exactChord_value_in_printed_interval cw hLam hBox
  · intro μ hμ
    rw [hInf] at hμ
    exact hUnique μ hμ

private theorem bssc_FGK_infimum_of_root (weighted : Bool) (cw : ChordWitness) {g₀ g₁ : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (hRows : 3 * g₀ < g₁)
    (hContact : 2 < 3 * g₁ - g₀) (hLam : cw.lam = if weighted then certifiedBsscLam else 0)
    (hBox : ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox
      (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter))
    (hRoot : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0)
    (hEnvelope : ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁)) :
    let F := bsscOneBitFGK (if weighted then certifiedBsscLam else 0)
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩)
    let ρ := ν.reindex (tauBoolVecEquiv 1)
    sInf (Set.range F) ∈ Set.Icc (fgkChordDecimalLower weighted : ℝ) (fgkChordDecimalUpper weighted : ℝ) ∧
      F (ν, ρ) = sInf (Set.range F) ∧ ∀ μ σ, F (μ, σ) = sInf (Set.range F) → μ = ν ∧ σ = ρ := by
  intro F ν ρ
  have hne : g₀ ≠ g₁ := by intro h; rw [h] at hRows; linarith only [hRows, h₁.1]
  obtain ⟨hS₀, hS₁, hS₃, hS₄, hLeft, hMiddle, hRight⟩ := pairKkt_signs_in_optimizerBox weighted cw hLam hBox
  obtain ⟨hMin, hUnique⟩ := cw.bssc_FGK_unique_of_odds_signs h₀ h₁ hne hRows hContact hRoot hEnvelope
    hS₀ hS₁ hS₃ hS₄ hLeft hMiddle hRight
  rw [hLam] at hMin hUnique
  have hInf : sInf (Set.range F) = F (ν, ρ) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨(ν, ρ), rfl⟩, ?_⟩
    rintro _ ⟨⟨μ, σ⟩, rfl⟩
    exact hMin μ σ
  have hValue := cw.bssc_FGK_attains_chord_of_scalar_checks g₀ g₁
    ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩ hEnvelope
  rw [hLam] at hValue
  have hValue' : F (ν, ρ) = _ := hValue
  refine ⟨?_, hInf.symm, ?_⟩
  · rw [hInf, hValue']
    exact fgk_exactChord_value_in_printed_interval weighted cw hLam hBox
  · intro μ σ h
    rw [hInf] at h
    exact hUnique μ σ h

/-- The unweighted two-auxiliary global infimum and its uniquely attaining
binary mirror pair. -/
theorem bssc_FGK_zero_exact_infimum :
    let F := bsscOneBitFGK 0
    sInf (Set.range F) ∈ Set.Icc (3692971966457761 / 10 ^ 16 : ℝ) (3692971966457813 / 10 ^ 16) ∧
      ∃ g₀, ∃ h₀ : g₀ ∈ Set.Icc (173136453673063 / 10 ^ 15 : ℝ) (173136453673064 / 10 ^ 15),
      ∃ g₁, ∃ h₁ : g₁ ∈ Set.Icc (793131580830799 / 10 ^ 15 : ℝ) (793131580830800 / 10 ^ 15),
        let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁
          ⟨by linarith [h₀.1], by linarith [h₀.2]⟩ ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)
        let ρ := ν.reindex (tauBoolVecEquiv 1)
        F (ν, ρ) = sInf (Set.range F) ∧ ∀ μ σ, F (μ, σ) = sInf (Set.range F) → μ = ν ∧ σ = ρ := by
  intro F
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hBox, hRoot, hEnvelope⟩ := fgk_stationary_exact_envelope_in_box
  have h₀' : g₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have h₁' : g₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  obtain ⟨hValue, hMin, hUnique⟩ := bssc_FGK_infimum_of_root false cw h₀' h₁'
    (by linarith [h₀.2, h₁.1]) (by linarith [h₀.2, h₁.1]) hLam hBox (by rwa [hLam]) hEnvelope
  refine ⟨?_, g₀, h₀, g₁, h₁, hMin, hUnique⟩
  simpa [F, fgkChordDecimalLower, fgkChordDecimalUpper] using hValue

/-- The tilted two-auxiliary global infimum and its uniquely attaining
binary mirror pair at the exact printed tilt. -/
theorem bssc_FGK_tilted_exact_infimum :
    let F := bsscOneBitFGK certifiedBsscLam
    sInf (Set.range F) ∈ Set.Icc (3692969459692008 / 10 ^ 16 : ℝ) (3692969459692060 / 10 ^ 16) ∧
      ∃ g₀, ∃ h₀ : g₀ ∈ Set.Icc (173046733679276 / 10 ^ 15 : ℝ) (173046733679277 / 10 ^ 15),
      ∃ g₁, ∃ h₁ : g₁ ∈ Set.Icc (793038357576405 / 10 ^ 15 : ℝ) (793038357576406 / 10 ^ 15),
        let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁
          ⟨by linarith [h₀.1], by linarith [h₀.2]⟩ ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)
        let ρ := ν.reindex (tauBoolVecEquiv 1)
        F (ν, ρ) = sInf (Set.range F) ∧ ∀ μ σ, F (μ, σ) = sInf (Set.range F) → μ = ν ∧ σ = ρ := by
  intro F
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hBox, hRoot, hEnvelope⟩ := fgkWeighted_stationary_exact_envelope_in_box
  have h₀' : g₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have h₁' : g₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  obtain ⟨hValue, hMin, hUnique⟩ := bssc_FGK_infimum_of_root true cw h₀' h₁'
    (by linarith [h₀.2, h₁.1]) (by linarith [h₀.2, h₁.1]) hLam hBox (by rwa [hLam]) hEnvelope
  refine ⟨?_, g₀, h₀, g₁, h₁, hMin, hUnique⟩
  refine ⟨?_, ?_⟩
  · simpa [F, fgkChordDecimalLower] using hValue.1
  · have hUpper := hValue.2
    norm_num [fgkChordDecimalUpper] at hUpper
    linarith only [hUpper]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FJ_exact_infimum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FGK_zero_exact_infimum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FGK_tilted_exact_infimum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
