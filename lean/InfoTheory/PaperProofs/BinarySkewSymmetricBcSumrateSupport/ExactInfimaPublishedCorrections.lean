import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaEvaluation
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaUpper
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRationalBounds

/-! # The scalar lower certificates at the published auxiliary channels -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

private noncomputable def gengPublishedCrossover : ℝ := 189986556858845 / 10 ^ 15
private noncomputable def glnPublishedRow₀ : ℝ := 173670782688446 / 10 ^ 15
private noncomputable def glnPublishedRow₁ : ℝ := 793595839081043 / 10 ^ 15

private noncomputable def gengPublishedChord : ChordWitness where
  xL := 118536834811 / 500000000000
  rL := 97153156543 / 125000000000
  xR := 220863462693 / 250000000000
  bR := 3 / 4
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

private noncomputable def glnPublishedChord : ChordWitness where
  xL := 57956485427 / 250000000000
  rL := 388377053391 / 500000000000
  xR := 221491217401 / 250000000000
  bR := 767977612133 / 1000000000000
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

/-- The symmetric binary parameter and its exact rounded chord give the printed
lower bound and the minimum amount by which the reported `F_J` number was low. -/
theorem geng_published_value_lower_of_scalar_check
    (hCheck : (36931732823010 : ℝ) / 10 ^ 14 ≤ gengPublishedChord.C0 (f_a (1 / 2)) +
      gengPublishedChord.auxiliaryChordValue (auxiliaryInfo gengPublishedCrossover (1 - gengPublishedCrossover))) :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux gengPublishedCrossover (1 - gengPublishedCrossover)
      (by norm_num [gengPublishedCrossover]) (by norm_num [gengPublishedCrossover]))
    let V := funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform
    (36931732823010 : ℝ) / 10 ^ 14 ≤ V ∧
      (759426 : ℝ) / 10 ^ 12 ≤ V - 369316568803963 / 10 ^ 15 := by
  intro W ν V
  have hSym (p : ProbDist (BoolVec 1)) :
      blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p = blackwellMI ν p := by
    dsimp only [ν]
    rw [auxiliaryInfo_eq_reflected_blackwellMI, auxiliaryInfo_symmetric_prior,
      blackwellMI_dmcToBlackwellMeasure, auxiliaryInfo_eq_dmc]
  have hEq := funcFJ_eq_funcFGKlam_zero_of_symmetric (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν hSym
    (ProbDist.uniform : ProbDist (BoolVec 1))
  have hValue : (36931732823010 : ℝ) / 10 ^ 14 ≤ V := by
    change _ ≤ funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform
    rw [hEq]
    exact hCheck.trans (gengPublishedChord.bssc_FGK_chord_lower_at_binary gengPublishedCrossover
      (1 - gengPublishedCrossover) (by norm_num [gengPublishedCrossover]) (by norm_num [gengPublishedCrossover]))
  exact ⟨hValue, by linarith only [hValue]⟩

/-- The printed skew-mirror pair and its exact rounded chord give the corresponding
lower bound and correction for the published zero-weight `F_GK` value. -/
theorem gln_published_value_lower_of_scalar_check
    (hCheck : (36929725609757 : ℝ) / 10 ^ 14 ≤ glnPublishedChord.C0 (f_a (1 / 2)) +
      glnPublishedChord.auxiliaryChordValue (auxiliaryInfo glnPublishedRow₀ glnPublishedRow₁)) :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux glnPublishedRow₀ glnPublishedRow₁
      (by norm_num [glnPublishedRow₀]) (by norm_num [glnPublishedRow₁]))
    let V := funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo 0 ν
      (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform
    (36929725609757 : ℝ) / 10 ^ 14 ≤ V ∧
      (915459 : ℝ) / 10 ^ 12 ≤ V - 369296340638082 / 10 ^ 15 := by
  intro W ν V
  have hValue : (36929725609757 : ℝ) / 10 ^ 14 ≤ V :=
    hCheck.trans (glnPublishedChord.bssc_FGK_chord_lower_at_binary glnPublishedRow₀ glnPublishedRow₁
      (by norm_num [glnPublishedRow₀]) (by norm_num [glnPublishedRow₁]))
  exact ⟨hValue, by linarith only [hValue]⟩

/-- The reported `F_J` value at the published crossover has the stated rigorous correction. -/
theorem geng_published_value_lower :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux gengPublishedCrossover (1 - gengPublishedCrossover)
      (by norm_num [gengPublishedCrossover]) (by norm_num [gengPublishedCrossover]))
    let V := funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform
    (36931732823010 : ℝ) / 10 ^ 14 ≤ V ∧
      (759426 : ℝ) / 10 ^ 12 ≤ V - 369316568803963 / 10 ^ 15 := by
  apply geng_published_value_lower_of_scalar_check
  have hSound := rationalZeroWeightChordLower_sound 68 (189986556858845 / 10 ^ 15) (810013443141155 / 10 ^ 15)
    (97153156543 / 125000000000) (118536834811 / 500000000000) (220863462693 / 250000000000) (3 / 4)
    gengPublishedChord rfl (by norm_num [gengPublishedChord]) (by norm_num [gengPublishedChord])
    (by norm_num [gengPublishedChord]) (by norm_num [gengPublishedChord])
  have h := (Rat.cast_le (K := ℝ)).mpr gengPublishedRationalComparison
  have hCheck := h.trans hSound
  norm_num [gengPublishedCrossover] at hCheck ⊢
  exact hCheck

/-- The reported zero-weight `F_GK` value at the published skew-mirror pair has
the other rigorous correction in Theorem 3(d). -/
theorem gln_published_value_lower :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux glnPublishedRow₀ glnPublishedRow₁
      (by norm_num [glnPublishedRow₀]) (by norm_num [glnPublishedRow₁]))
    let V := funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo 0 ν
      (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform
    (36929725609757 : ℝ) / 10 ^ 14 ≤ V ∧
      (915459 : ℝ) / 10 ^ 12 ≤ V - 369296340638082 / 10 ^ 15 := by
  apply gln_published_value_lower_of_scalar_check
  have hSound := rationalZeroWeightChordLower_sound 68 (173670782688446 / 10 ^ 15) (793595839081043 / 10 ^ 15)
    (388377053391 / 500000000000) (57956485427 / 250000000000) (221491217401 / 250000000000)
    (767977612133 / 1000000000000) glnPublishedChord rfl (by norm_num [glnPublishedChord])
    (by norm_num [glnPublishedChord]) (by norm_num [glnPublishedChord]) (by norm_num [glnPublishedChord])
  have h := (Rat.cast_le (K := ℝ)).mpr glnPublishedRationalComparison
  have hCheck := h.trans hSound
  norm_num [glnPublishedRow₀, glnPublishedRow₁] at hCheck ⊢
  exact hCheck

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.geng_published_value_lower_of_scalar_check,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gln_published_value_lower_of_scalar_check,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.geng_published_value_lower,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gln_published_value_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
