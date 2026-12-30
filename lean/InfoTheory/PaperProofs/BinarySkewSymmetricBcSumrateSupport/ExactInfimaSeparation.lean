import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRationalBounds
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaUpper

/-! # The zero-weight lower certificate and strict comparison -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

/-- The exact rational zero-weight chord used for the Stage 2 lower bound. -/
noncomputable def fgkZeroLowerChord : ChordWitness where
  rL := 776447331013859443 / 10 ^ 18
  xL := 231541023344775093 / 10 ^ 18
  xR := 885744156274419763 / 10 ^ 18
  bR := 767988510342658197 / 10 ^ 18
  lam := 0
  hxL0 := by norm_num
  hxL_lt := by norm_num
  hrL_gt := by norm_num
  hrL_lt := by norm_num
  hxR_lt := by norm_num
  hbR_gt := by norm_num
  hbR_lt := by norm_num
  hlam0 := by norm_num
  hlam1 := by norm_num

def fgkZeroLowerMultiplier₀ : ℚ := -909301615878237 / 10 ^ 18

def fgkZeroLowerMultiplier₁ : ℚ := -296202095256457 / (5 * 10 ^ 17)

private theorem auxiliaryInfo_zero_rows : auxiliaryInfo 0 0 = fun _ => 0 := by
  funext t
  norm_num [auxiliaryInfo, binaryEntropy, negPLogP, log2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem fgkZeroLowerRationalComparison :
    (3692971966457761 : ℚ) / 10 ^ 16 ≤
      rationalZeroWeightChordLower 72 0 0 (776447331013859443 / 10 ^ 18)
        (231541023344775093 / 10 ^ 18) (885744156274419763 / 10 ^ 18) (767988510342658197 / 10 ^ 18) +
        fgkZeroLowerMultiplier₀ + fgkZeroLowerMultiplier₁ := by
  decide +kernel

private theorem fgkZeroLowerValue :
    (3692971966457761 : ℝ) / 10 ^ 16 ≤ fgkZeroLowerChord.C0 (f_a (1 / 2)) +
      (fgkZeroLowerMultiplier₀ : ℝ) + (fgkZeroLowerMultiplier₁ : ℝ) := by
  have h := rationalZeroWeightChordLower_sound 72 0 0 (776447331013859443 / 10 ^ 18)
    (231541023344775093 / 10 ^ 18) (885744156274419763 / 10 ^ 18) (767988510342658197 / 10 ^ 18)
    fgkZeroLowerChord rfl (by norm_num [fgkZeroLowerChord]) (by norm_num [fgkZeroLowerChord])
    (by norm_num [fgkZeroLowerChord]) (by norm_num [fgkZeroLowerChord])
  rw [Rat.cast_zero, auxiliaryInfo_zero_rows] at h
  simp only [ChordWitness.auxiliaryChordValue, mul_zero, add_zero, sub_zero] at h
  have hRat := Rat.cast_le (K := ℝ) |>.mpr fgkZeroLowerRationalComparison
  push_cast at hRat
  exact hRat.trans (add_le_add (add_le_add h le_rfl) le_rfl)

set_option maxHeartbeats 1200000 in
/-- The certified pointwise inequality gives the printed lower endpoint for
every pair of Blackwell laws at the zero-weight uniform prior. -/
theorem bssc_FGK_zero_pointwise_lower
    (hScalar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fgkZeroLowerMultiplier₀ : ℝ) * t + (fgkZeroLowerMultiplier₁ : ℝ) * (1 - t) ≤
        fgkZeroLowerChord.ell1 t (1 - t)) :
    let W := bcPower binarySkewSymmetricBC 1
    ∀ ν ρ : BlackwellMeasure 1, (3692971966457761 : ℝ) / 10 ^ 16 ≤
      funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo 0 ν ρ ProbDist.uniform := by
  intro W ν ρ
  have h := (fgkZeroLowerChord.bssc_oneBit_lower_of_scalar_affine_minorants
    fgkZeroLowerMultiplier₀ fgkZeroLowerMultiplier₁).1 hScalar ν ρ
  exact fgkZeroLowerValue.trans h

set_option maxHeartbeats 1200000 in
/-- The scalar Stage 2 lower check and the Stage 1 upper bound imply the strict
printed separation over the full product of one-letter Blackwell domains. -/
theorem bssc_strict_separation_of_certified_scalar_bounds
    (hScalar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fgkZeroLowerMultiplier₀ : ℝ) * t + (fgkZeroLowerMultiplier₁ : ℝ) * (1 - t) ≤
        fgkZeroLowerChord.ell1 t (1 - t))
    (hUpper : certifiedBsscAuxiliaryValue ≤ (3692969459692060 : ℝ) / 10 ^ 16) :
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun ℓ : BlackwellMeasure 1 × BlackwellMeasure 1 =>
      funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo 0 ℓ.1 ℓ.2 ProbDist.uniform
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤ certifiedBsscAuxiliaryValue ∧
      certifiedBsscAuxiliaryValue ≤ (3692969459692060 : ℝ) / 10 ^ 16 ∧
      (3692969459692060 : ℝ) / 10 ^ 16 < (3692971966457761 : ℝ) / 10 ^ 16 ∧
      (3692971966457761 : ℝ) / 10 ^ 16 ≤ sInf (Set.range F) ∧
      (2506765 : ℝ) / 10 ^ 13 ≤ sInf (Set.range F) - certifiedBsscAuxiliaryValue := by
  intro W F
  have hLower : (3692971966457761 : ℝ) / 10 ^ 16 ≤ sInf (Set.range F) := by
    refine le_csInf ?_ ?_
    · let ν := dmcToBlackwellMeasure (oneBitBinaryAux 0 0 (by norm_num) (by norm_num))
      exact ⟨F (ν, ν), ⟨(ν, ν), rfl⟩⟩
    · rintro _ ⟨⟨ν, ρ⟩, rfl⟩
      exact bssc_FGK_zero_pointwise_lower hScalar ν ρ
  exact ⟨bsscSumCapacity_le_certified_auxiliary_pair, hUpper, by norm_num, hLower,
    by linarith only [hLower, hUpper]⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FGK_zero_pointwise_lower,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_strict_separation_of_certified_scalar_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
