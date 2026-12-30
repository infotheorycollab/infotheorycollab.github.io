import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaEvaluation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEntropyEnclosures

/-! # Rational entropy enclosures for the finite published-value corrections -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
  (entropyTermLower entropyTermUpper entropyTermEnclosure_bounds)

private structure RationalBounds where
  lower : ℚ
  upper : ℚ

private def RationalBounds.encloses (B : RationalBounds) (v : ℝ) : Prop :=
  (B.lower : ℝ) ≤ v ∧ v ≤ (B.upper : ℝ)

private def RationalBounds.add (A B : RationalBounds) : RationalBounds :=
  ⟨A.lower + B.lower, A.upper + B.upper⟩

private def RationalBounds.sub (A B : RationalBounds) : RationalBounds :=
  ⟨A.lower - B.upper, A.upper - B.lower⟩

private def RationalBounds.scale (q : ℚ) (B : RationalBounds) : RationalBounds :=
  if 0 ≤ q then ⟨q * B.lower, q * B.upper⟩ else ⟨q * B.upper, q * B.lower⟩

private def RationalBounds.exact (q : ℚ) : RationalBounds := ⟨q, q⟩

private theorem RationalBounds.add_sound {A B : RationalBounds} {x y : ℝ}
    (hA : A.encloses x) (hB : B.encloses y) : (A.add B).encloses (x + y) := by
  unfold RationalBounds.encloses RationalBounds.add
  push_cast
  exact ⟨add_le_add hA.1 hB.1, add_le_add hA.2 hB.2⟩

private theorem RationalBounds.sub_sound {A B : RationalBounds} {x y : ℝ}
    (hA : A.encloses x) (hB : B.encloses y) : (A.sub B).encloses (x - y) := by
  unfold RationalBounds.encloses RationalBounds.sub
  push_cast
  exact ⟨sub_le_sub hA.1 hB.2, sub_le_sub hA.2 hB.1⟩

private theorem RationalBounds.scale_sound (q : ℚ) {B : RationalBounds} {x : ℝ}
    (hB : B.encloses x) : (B.scale q).encloses ((q : ℝ) * x) := by
  unfold RationalBounds.encloses RationalBounds.scale
  split_ifs with h
  · have hq : 0 ≤ (q : ℝ) := by exact_mod_cast h
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hB.1 hq, mul_le_mul_of_nonneg_left hB.2 hq⟩
  · have hq : (q : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hB.2 hq, mul_le_mul_of_nonpos_left hB.1 hq⟩

private def entropyBounds (bits : ℕ) (p : ℚ) : RationalBounds :=
  ⟨entropyTermLower bits p + entropyTermLower bits (1 - p),
    entropyTermUpper bits p + entropyTermUpper bits (1 - p)⟩

private theorem entropyBounds_sound (bits : ℕ) (p : ℚ) :
    (entropyBounds bits p).encloses (binaryEntropy (p : ℝ)) := by
  have h₀ := entropyTermEnclosure_bounds bits p
  have h₁ := entropyTermEnclosure_bounds bits (1 - p)
  push_cast at h₁
  unfold entropyBounds RationalBounds.encloses binaryEntropy
  push_cast
  exact ⟨add_le_add h₀.1 h₁.1, add_le_add h₀.2 h₁.2⟩

private def yCurveBounds (bits : ℕ) (p : ℚ) : RationalBounds :=
  (entropyBounds bits (p / 2)).sub (RationalBounds.exact p)

private theorem yCurveBounds_sound (bits : ℕ) (p : ℚ) :
    (yCurveBounds bits p).encloses (leftReceiverInfo (p : ℝ)) := by
  unfold yCurveBounds leftReceiverInfo
  have hp := entropyBounds_sound bits (p / 2)
  push_cast at hp
  exact RationalBounds.sub_sound hp ⟨le_rfl, le_rfl⟩

private def gCurveBounds (bits : ℕ) (g₀ g₁ p : ℚ) : RationalBounds :=
  (entropyBounds bits ((1 - p) * g₀ + p * g₁)).sub
    (((entropyBounds bits g₀).scale (1 - p)).add ((entropyBounds bits g₁).scale p))

private theorem gCurveBounds_sound (bits : ℕ) (g₀ g₁ p : ℚ) :
    (gCurveBounds bits g₀ g₁ p).encloses (auxiliaryInfo (g₀ : ℝ) (g₁ : ℝ) (p : ℝ)) := by
  unfold gCurveBounds auxiliaryInfo
  have h := RationalBounds.sub_sound (entropyBounds_sound bits ((1 - p) * g₀ + p * g₁))
    (RationalBounds.add_sound (RationalBounds.scale_sound (1 - p) (entropyBounds_sound bits g₀))
      (RationalBounds.scale_sound p (entropyBounds_sound bits g₁)))
  push_cast at h
  exact h

private def zeroWeightChordBounds (bits : ℕ) (g₀ g₁ rL xL xR bR : ℚ) : RationalBounds :=
  let g := gCurveBounds bits g₀ g₁
  let y := yCurveBounds bits
  let d := fun t => (g t).sub (y t)
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := 1 - wL
  let uL := xL / rL
  let uB := 1 / (2 * bR)
  ((((y (1 / 2)).add ((d xL).scale (-wL))).add ((d rL).scale (2 * wL * uL))).add
    ((d xR).scale wR)).add (((g (1 - bR)).sub (g bR)).scale uB)

/-- An executable rational lower endpoint for the zero-weight five-point chord. -/
def rationalZeroWeightChordLower (bits : ℕ) (g₀ g₁ rL xL xR bR : ℚ) : ℚ :=
  (zeroWeightChordBounds bits g₀ g₁ rL xL xR bR).lower

/-- The finite entropy calculation bounds the exact scalar expression used by
the two published-parameter corrections. -/
theorem rationalZeroWeightChordLower_sound (bits : ℕ) (g₀ g₁ rL xL xR bR : ℚ)
    (cw : ChordWitness) (hLam : cw.lam = 0) (hr : cw.rL = (rL : ℝ)) (hxL : cw.xL = (xL : ℝ))
    (hxR : cw.xR = (xR : ℝ)) (hb : cw.bR = (bR : ℝ)) :
    (rationalZeroWeightChordLower bits g₀ g₁ rL xL xR bR : ℝ) ≤
      cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo (g₀ : ℝ) (g₁ : ℝ)) := by
  let d := fun t => (gCurveBounds bits g₀ g₁ t).sub (yCurveBounds bits t)
  have hd (t : ℚ) : (d t).encloses (auxiliaryInfo (g₀ : ℝ) (g₁ : ℝ) (t : ℝ) - leftReceiverInfo (t : ℝ)) :=
    RationalBounds.sub_sound (gCurveBounds_sound bits g₀ g₁ t) (yCurveBounds_sound bits t)
  let wL : ℚ := (xR - 1 / 2) / (xR - xL)
  let wR : ℚ := 1 - wL
  let uL : ℚ := xL / rL
  let uB : ℚ := 1 / (2 * bR)
  have hMid := RationalBounds.sub_sound (gCurveBounds_sound bits g₀ g₁ (1 - bR))
    (gCurveBounds_sound bits g₀ g₁ bR)
  have h := RationalBounds.add_sound (RationalBounds.add_sound (RationalBounds.add_sound
    (RationalBounds.add_sound (yCurveBounds_sound bits (1 / 2)) (RationalBounds.scale_sound (-wL) (hd xL)))
    (RationalBounds.scale_sound (2 * wL * uL) (hd rL))) (RationalBounds.scale_sound wR (hd xR)))
    (RationalBounds.scale_sound uB hMid)
  refine h.1.trans_eq ?_
  simp only [wL, wR, uL, uB]
  push_cast
  unfold ChordWitness.C0 ChordWitness.auxiliaryChordValue ChordWitness.wR ChordWitness.wL
    ChordWitness.uL1 ChordWitness.uB1 f_a leftReceiverInfo
  rw [hLam, hr, hxL, hxR, hb, Known.binaryEntropy_half]
  have hHalfMul (t : ℝ) : (1 / 2) * t = t / 2 := by ring
  simp only [hHalfMul, mul_one]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
/-- Kernel evaluation of the lower endpoint at Geng's published auxiliary parameters. -/
theorem gengPublishedRationalComparison : (36931732823010 : ℚ) / 10 ^ 14 ≤
    rationalZeroWeightChordLower 68 (189986556858845 / 10 ^ 15) (810013443141155 / 10 ^ 15)
      (97153156543 / 125000000000) (118536834811 / 500000000000) (220863462693 / 250000000000) (3 / 4) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
/-- Kernel evaluation of the lower endpoint at the published GLN skew-mirror pair. -/
theorem glnPublishedRationalComparison : (36929725609757 : ℚ) / 10 ^ 14 ≤
    rationalZeroWeightChordLower 68 (173670782688446 / 10 ^ 15) (793595839081043 / 10 ^ 15)
      (388377053391 / 500000000000) (57956485427 / 250000000000) (221491217401 / 250000000000)
      (767977612133 / 1000000000000) := by
  decide +kernel

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.rationalZeroWeightChordLower_sound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gengPublishedRationalComparison,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.glnPublishedRationalComparison] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
