import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EffectiveBracketSearch
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBracketSoundness

/-! Computable certificate search followed by exact coded running extrema. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem computable_monotone_brackets_of_certificates
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hP : ComputablePred (fun z : ℕ × ℕ => P z.1 z.2))
    (hex : ∀ k, ∃ n, P k n)
    (lowerCode upperCode : ℕ → ℕ) (hlow : Computable lowerCode) (hup : Computable upperCode)
    (C : ℝ)
    (hsound : ∀ k n, P k n →
      (decodeBudgetRational (lowerCode n) : ℝ) ≤ C ∧
      C ≤ (decodeBudgetRational (upperCode n) : ℝ) ∧
      ((decodeBudgetRational (upperCode n)-decodeBudgetRational (lowerCode n) : ℚ) : ℝ)
        < 1/((k : ℝ)+1)) :
    ∃ lo hi : ℕ → ℕ, Computable lo ∧ Computable hi ∧
      Monotone (fun k => decodeBudgetRational (lo k)) ∧
      Antitone (fun k => decodeBudgetRational (hi k)) ∧ ∀ k,
      (decodeBudgetRational (lo k) : ℝ) ≤ C ∧
      C ≤ (decodeBudgetRational (hi k) : ℝ) ∧
      ((decodeBudgetRational (hi k)-decodeBudgetRational (lo k) : ℚ) : ℝ)
        < 1/((k : ℝ)+1) := by
  obtain ⟨lo,hi,hlo,hhi,hbr⟩ := computable_brackets_of_certificates P hP hex
    lowerCode upperCode hlow hup decodeBudgetRational C hsound
  refine ⟨runningMaxRationalCode lo, runningMinRationalCode hi,
    runningMaxRationalCode_computable hlo, runningMinRationalCode_computable hhi,
    runningMaxRationalCode_mono lo, runningMinRationalCode_antitone hi, ?_⟩
  intro k
  have hs := coded_running_brackets_sound lo hi C (fun j => ⟨(hbr j).1, (hbr j).2.1⟩) k
  exact ⟨hs.1, hs.2.1, lt_of_le_of_lt hs.2.2 (hbr k).2.2⟩

run_cmd do
  for declaration in #[``computable_monotone_brackets_of_certificates] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
