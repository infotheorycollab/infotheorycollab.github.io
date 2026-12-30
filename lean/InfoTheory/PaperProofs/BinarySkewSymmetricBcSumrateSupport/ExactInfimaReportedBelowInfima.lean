import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktLowerCertificate
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaSeparation

/-! # Global lower comparisons at the two previously reported values -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

private def fjLeft : ℚ := 236985828030278111 / 10 ^ 18
private def fjInner : ℚ := 77702129400137063 / 10 ^ 17
private def fjRight : ℚ := 220811436004299107 / 250000000000000000
private def fjWeight : ℚ := (fjRight - 1 / 2) / (fjRight - fjLeft)
private def fjAffine : ℚ := -843250601108560 / 10 ^ 18

private noncomputable def fjLowerChord : ChordWitness where
  xL := fjLeft
  rL := fjInner
  xR := fjRight
  bR := 3 / 4
  lam := 0
  hxL0 := by norm_num [fjLeft]
  hxL_lt := by norm_num [fjLeft]
  hrL_gt := by norm_num [fjInner]
  hrL_lt := by norm_num [fjInner, fjRight]
  hxR_lt := by norm_num [fjRight]
  hbR_gt := by norm_num
  hbR_lt := by norm_num
  hlam0 := by norm_num
  hlam1 := by norm_num

/-- A positive margin in the scalar certificate suffices to compare directly
with the published value, with no need to use the full-precision infimum bound. -/
def fjReportedLowerData : KktLowerData 3 where
  priors := ![fjLeft, fjInner, fjRight]
  weights := ![-fjWeight, 2 * fjWeight * (fjLeft / fjInner), 1 - fjWeight]
  symmetric := true
  multiplier₀ := fjAffine
  multiplier₁ := fjAffine

private def fgkLeft : ℚ := 231541023344775093 / 10 ^ 18
private def fgkInner : ℚ := 776447331013859443 / 10 ^ 18
private def fgkRight : ℚ := 885744156274419763 / 10 ^ 18
private def fgkMirror : ℚ := 767988510342658197 / 10 ^ 18
private def fgkWeight : ℚ := (fgkRight - 1 / 2) / (fgkRight - fgkLeft)
private def fgkAffine₀ : ℚ := -909601615877237 / 10 ^ 18
private def fgkAffine₁ : ℚ := -592704190511914 / 10 ^ 18

def fgkReportedLowerData : KktLowerData 5 where
  priors := ![fgkLeft, fgkInner, fgkRight, 1 - fgkMirror, fgkMirror]
  weights := ![-fgkWeight, 2 * fgkWeight * (fgkLeft / fgkInner), 1 - fgkWeight,
    1 / (2 * fgkMirror), -(1 / (2 * fgkMirror))]
  symmetric := false
  multiplier₀ := fgkAffine₀
  multiplier₁ := fgkAffine₁

theorem fjReportedPriors_mem (i : Fin 3) : (fjReportedLowerData.priors i : ℝ) ∈ Set.Icc 0 1 := by
  fin_cases i <;> norm_num [fjReportedLowerData, fjLeft, fjInner, fjRight, Set.mem_Icc]

theorem fgkReportedPriors_mem (i : Fin 5) : (fgkReportedLowerData.priors i : ℝ) ∈ Set.Icc 0 1 := by
  fin_cases i <;> norm_num [fgkReportedLowerData, fgkLeft, fgkInner, fgkRight, fgkMirror, Set.mem_Icc]

private theorem fjReportedLower_gap (x : ℝ) :
    fjReportedLowerData.gap x =
      fjLowerChord.ell1J x (1 - x) - ((fjAffine : ℝ) * x + (fjAffine : ℝ) * (1 - x)) := by
  unfold KktLowerData.gap kktLinearKernel
  rw [ChordWitness.ell1J_eq (cw := fjLowerChord) rfl]
  simp only [fjReportedLowerData, ↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, fjWeight, fjLowerChord, ChordWitness.wL,
    ChordWitness.wR, ChordWitness.uL1]
  push_cast
  rw [show 1 - (1 - x) = x by ring]
  ring

private theorem fgkReportedLower_gap (x : ℝ) :
    fgkReportedLowerData.gap x =
      fgkZeroLowerChord.ell1 x (1 - x) - ((fgkAffine₀ : ℝ) * x + (fgkAffine₁ : ℝ) * (1 - x)) := by
  unfold KktLowerData.gap kktLinearKernel ChordWitness.ell1
  simp only [fgkReportedLowerData, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, fgkWeight, fgkZeroLowerChord, ChordWitness.wL,
    ChordWitness.wR, ChordWitness.uL1, ChordWitness.uB1, fgkLeft, fgkInner, fgkRight, fgkMirror]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem fjReportedBaselineRational :
    (369316568803963 : ℚ) / 10 ^ 15 <
      rationalZeroWeightChordLower 72 0 0 fjInner fjLeft fjRight (3 / 4) + fjAffine + fjAffine := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem fgkReportedBaselineRational :
    (369296340638082 : ℚ) / 10 ^ 15 <
      rationalZeroWeightChordLower 72 0 0 fgkInner fgkLeft fgkRight fgkMirror + fgkAffine₀ + fgkAffine₁ := by
  decide +kernel

private theorem auxiliaryInfo_zero_rows : auxiliaryInfo 0 0 = fun _ => 0 := by
  funext t
  norm_num [auxiliaryInfo, binaryEntropy, negPLogP, log2]

private theorem zeroWeightChord_baseline_lower (cw : ChordWitness) (r x y b : ℚ) (hl : cw.lam = 0)
    (hr : cw.rL = (r : ℝ)) (hx : cw.xL = (x : ℝ)) (hy : cw.xR = (y : ℝ)) (hb : cw.bR = (b : ℝ)) :
    (rationalZeroWeightChordLower 72 0 0 r x y b : ℝ) ≤ cw.C0 (f_a (1 / 2)) := by
  have h := rationalZeroWeightChordLower_sound 72 0 0 r x y b cw hl hr hx hy hb
  rw [Rat.cast_zero, auxiliaryInfo_zero_rows] at h
  simpa only [ChordWitness.auxiliaryChordValue, mul_zero, add_zero, sub_zero] using h

private theorem fjReportedBelowCoarseValue :
    (369316568803963 : ℝ) / 10 ^ 15 < fjLowerChord.C0 (f_a (1 / 2)) + (fjAffine : ℝ) + (fjAffine : ℝ) := by
  have hBase := zeroWeightChord_baseline_lower fjLowerChord fjInner fjLeft fjRight (3 / 4) rfl
    (by norm_num [fjLowerChord]) (by norm_num [fjLowerChord]) (by norm_num [fjLowerChord]) (by norm_num [fjLowerChord])
  have hReported := (Rat.cast_lt (K := ℝ)).mpr fjReportedBaselineRational
  push_cast at hReported
  exact hReported.trans_le (add_le_add (add_le_add hBase le_rfl) le_rfl)

private theorem fgkReportedBelowCoarseValue :
    (369296340638082 : ℝ) / 10 ^ 15 < fgkZeroLowerChord.C0 (f_a (1 / 2)) +
      (fgkAffine₀ : ℝ) + (fgkAffine₁ : ℝ) := by
  have hBase := zeroWeightChord_baseline_lower fgkZeroLowerChord fgkInner fgkLeft fgkRight fgkMirror rfl
    (by norm_num [fgkZeroLowerChord, fgkInner]) (by norm_num [fgkZeroLowerChord, fgkLeft])
    (by norm_num [fgkZeroLowerChord, fgkRight]) (by norm_num [fgkZeroLowerChord, fgkMirror])
  have hReported := (Rat.cast_lt (K := ℝ)).mpr fgkReportedBaselineRational
  push_cast at hReported
  exact hReported.trans_le (add_le_add (add_le_add hBase le_rfl) le_rfl)

/-- The global comparison in Theorem 3(d) follows from finite scalar KKT
certificates with a coarser margin than the precision needed in parts (a) and (b). -/
theorem bssc_reported_values_below_infima_of_scalar_checks
    (hJ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fjReportedLowerData.gap x)
    (hGK : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fgkReportedLowerData.gap x) :
    let W := bcPower binarySkewSymmetricBC 1
    let FJ := fun ν : BlackwellMeasure 1 =>
      funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform
    let FGK := fun ν : BlackwellMeasure 1 × BlackwellMeasure 1 =>
      funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo 0 ν.1 ν.2 ProbDist.uniform
    (369316568803963 : ℝ) / 10 ^ 15 < sInf (Set.range FJ) ∧
      (369296340638082 : ℝ) / 10 ^ 15 < sInf (Set.range FGK) := by
  intro W FJ FGK
  let ν₀ := dmcToBlackwellMeasure (oneBitBinaryAux 0 0 (by norm_num) (by norm_num))
  have hJMinorant (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fjAffine : ℝ) * t + (fjAffine : ℝ) * (1 - t) ≤ fjLowerChord.ell1J t (1 - t) := by
    have h := hJ t ht
    rwa [fjReportedLower_gap, sub_nonneg] at h
  have hGKMinorant (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fgkAffine₀ : ℝ) * t + (fgkAffine₁ : ℝ) * (1 - t) ≤ fgkZeroLowerChord.ell1 t (1 - t) := by
    have h := hGK t ht
    rwa [fgkReportedLower_gap, sub_nonneg] at h
  refine ⟨fjReportedBelowCoarseValue.trans_le (le_csInf ⟨FJ ν₀, ν₀, rfl⟩ ?_),
    fgkReportedBelowCoarseValue.trans_le (le_csInf ⟨FGK (ν₀, ν₀), (ν₀, ν₀), rfl⟩ ?_)⟩
  · rintro _ ⟨ν, rfl⟩
    exact (fjLowerChord.bssc_oneBit_lower_of_scalar_affine_minorants fjAffine fjAffine).2 rfl hJMinorant ν
  · rintro _ ⟨⟨ν, ρ⟩, rfl⟩
    exact (fgkZeroLowerChord.bssc_oneBit_lower_of_scalar_affine_minorants fgkAffine₀ fgkAffine₁).1
      hGKMinorant ν ρ

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_reported_values_below_infima_of_scalar_checks
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
