import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaChordIntervals
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRootParameterIntervals

/-! # The printed decimal enclosures at each exact chord witness -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open RootExpression RootInterval

private def chordDecimalCheck (box : Fin 7 → RootInterval) (l u : ℚ) : Prop :=
  match intervals box (fun _ => point 0) exactChordExpression with
  | some (v, _) => l ≤ v.lower ∧ v.upper ≤ u
  | none => False

private instance (box : Fin 7 → RootInterval) (l u : ℚ) : Decidable (chordDecimalCheck box l u) := by
  unfold chordDecimalCheck
  split <;> infer_instance

private theorem chordDecimalCheck_sound (cw : ChordWitness) (g₀ g₁ : ℝ) (box : Fin 7 → RootInterval) {l u : ℚ}
    (hBox : ∀ i, (box i).Contains (![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] i))
    (hCert : chordDecimalCheck box l u) :
    cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) ∈ Set.Icc (l : ℝ) (u : ℝ) := by
  cases h : intervals box (fun _ => point 0) exactChordExpression with
  | none => simp [chordDecimalCheck, h] at hCert
  | some data =>
    obtain ⟨v, d⟩ := data
    have hOrder : l ≤ v.lower ∧ v.upper ≤ u := by simpa [chordDecimalCheck, h] using hCert
    have hValue := exactChordExpression_interval_contains cw g₀ g₁ box hBox h
    exact ⟨(Rat.cast_le.mpr hOrder.1).trans hValue.1, hValue.2.trans (Rat.cast_le.mpr hOrder.2)⟩

def fgkChordDecimalLower (weighted : Bool) : ℚ :=
  if weighted then 3692969459692008 / 10 ^ 16 else 3692971966457761 / 10 ^ 16

def fgkChordDecimalUpper (weighted : Bool) : ℚ :=
  if weighted then 3692969459692033 / 10 ^ 16 else 3692971966457813 / 10 ^ 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem fjChordDecimalCertificate : chordDecimalCheck singleChordObjectiveBox
    (3693173060305694 / 10 ^ 16) (3693173060305736 / 10 ^ 16) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem fgkChordDecimalCertificate (weighted : Bool) : chordDecimalCheck (pairChordObjectiveBox weighted)
    (fgkChordDecimalLower weighted) (fgkChordDecimalUpper weighted) := by
  cases weighted <;> decide +kernel

/-- The symmetric chord value is independent of the mirror contact at zero
weight, because the mirror contributions cancel. -/
private theorem auxiliaryChordValue_eq_of_symmetric (cw : ChordWitness) (hLam : cw.lam = 0) (a : ℝ) :
    cw.auxiliaryChordValue (auxiliaryInfo a (1 - a)) =
      -cw.wL * auxiliaryInfo a (1 - a) cw.xL + 2 * cw.wL * cw.uL1 * auxiliaryInfo a (1 - a) cw.rL +
        cw.wR * auxiliaryInfo a (1 - a) cw.xR := by
  unfold ChordWitness.auxiliaryChordValue
  rw [hLam, auxiliaryInfo_symmetric_prior]
  ring

theorem fj_exactChord_value_in_printed_interval (cw : ChordWitness) {a : ℝ} (hLam : cw.lam = 0)
    (hz : ![a, cw.rL, cw.xL, cw.xR] ∈ optimizerBox fjOptimizerCenter) :
    cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo a (1 - a)) ∈
      Set.Icc (3693173060305694 / 10 ^ 16 : ℝ) (3693173060305736 / 10 ^ 16) := by
  let cw' : ChordWitness := { cw with bR := 3 / 4, hbR_gt := by norm_num, hbR_lt := by norm_num }
  have hLam' : cw'.lam = 0 := hLam
  have hValue := chordDecimalCheck_sound cw' a (1 - a) singleChordObjectiveBox
    (singleChordObjectiveBox_contains cw' hLam' rfl hz) fjChordDecimalCertificate
  have hEq : cw'.C0 (f_a (1 / 2)) + cw'.auxiliaryChordValue (auxiliaryInfo a (1 - a)) =
      cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo a (1 - a)) := by
    rw [auxiliaryChordValue_eq_of_symmetric cw' hLam' a, auxiliaryChordValue_eq_of_symmetric cw hLam a]
    rfl
  rw [hEq] at hValue
  push_cast at hValue
  exact hValue

theorem fgk_exactChord_value_in_printed_interval (weighted : Bool) (cw : ChordWitness) {g₀ g₁ : ℝ}
    (hLam : cw.lam = if weighted then certifiedBsscLam else 0)
    (hz : ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox
      (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter)) :
    cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) ∈
      Set.Icc (fgkChordDecimalLower weighted : ℝ) (fgkChordDecimalUpper weighted : ℝ) :=
  chordDecimalCheck_sound cw g₀ g₁ (pairChordObjectiveBox weighted)
    (pairChordObjectiveBox_contains weighted cw hLam hz) (fgkChordDecimalCertificate weighted)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fj_exactChord_value_in_printed_interval,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_exactChord_value_in_printed_interval] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
