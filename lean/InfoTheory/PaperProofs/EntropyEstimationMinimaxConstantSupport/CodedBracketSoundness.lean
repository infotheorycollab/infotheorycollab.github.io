import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedRunningBrackets
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Running coded extrema preserve soundness and shrink each current gap. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem codedRunningLower_sound (f : ℕ → ℕ) (C : ℝ)
    (h : ∀ n, (decodeBudgetRational (f n) : ℝ) ≤ C) :
    ∀ n, (decodeBudgetRational (runningMaxRationalCode f n) : ℝ) ≤ C := by
  intro n
  induction n with
  | zero => exact h 0
  | succ n ih =>
    change (decodeBudgetRational (maxRationalCode (runningMaxRationalCode f n, f (n+1))) : ℝ) ≤ C
    rw [decode_maxRationalCode, Rat.cast_max]
    exact max_le ih (h (n+1))

theorem codedRunningUpper_sound (f : ℕ → ℕ) (C : ℝ)
    (h : ∀ n, C ≤ (decodeBudgetRational (f n) : ℝ)) :
    ∀ n, C ≤ (decodeBudgetRational (runningMinRationalCode f n) : ℝ) := by
  intro n
  induction n with
  | zero => exact h 0
  | succ n ih =>
    change C ≤ (decodeBudgetRational (minRationalCode (runningMinRationalCode f n, f (n+1))) : ℝ)
    rw [decode_minRationalCode, Rat.cast_min]
    exact le_min ih (h (n+1))

theorem codedRunningLower_dominates (f : ℕ → ℕ) (n : ℕ) :
    decodeBudgetRational (f n) ≤ decodeBudgetRational (runningMaxRationalCode f n) := by
  cases n with
  | zero => rfl
  | succ n =>
    change decodeBudgetRational (f (n+1)) ≤
      decodeBudgetRational (maxRationalCode (runningMaxRationalCode f n, f (n+1)))
    rw [decode_maxRationalCode]
    exact le_max_right _ _

theorem codedRunningUpper_dominated (f : ℕ → ℕ) (n : ℕ) :
    decodeBudgetRational (runningMinRationalCode f n) ≤ decodeBudgetRational (f n) := by
  cases n with
  | zero => rfl
  | succ n =>
    change decodeBudgetRational (minRationalCode (runningMinRationalCode f n, f (n+1))) ≤
      decodeBudgetRational (f (n+1))
    rw [decode_minRationalCode]
    exact min_le_right _ _

theorem coded_running_brackets_sound (lo hi : ℕ → ℕ) (C : ℝ)
    (h : ∀ n, (decodeBudgetRational (lo n) : ℝ) ≤ C ∧
      C ≤ (decodeBudgetRational (hi n) : ℝ)) : ∀ n,
    (decodeBudgetRational (runningMaxRationalCode lo n) : ℝ) ≤ C ∧
      C ≤ (decodeBudgetRational (runningMinRationalCode hi n) : ℝ) ∧
      ((decodeBudgetRational (runningMinRationalCode hi n) -
        decodeBudgetRational (runningMaxRationalCode lo n) : ℚ) : ℝ) ≤
      ((decodeBudgetRational (hi n) - decodeBudgetRational (lo n) : ℚ) : ℝ) := by
  intro n
  refine ⟨codedRunningLower_sound lo C (fun k => (h k).1) n,
    codedRunningUpper_sound hi C (fun k => (h k).2) n, ?_⟩
  exact_mod_cast sub_le_sub (codedRunningUpper_dominated hi n) (codedRunningLower_dominates lo n)

run_cmd do
  for declaration in #[``codedRunningLower_sound, ``codedRunningUpper_sound,
      ``codedRunningLower_dominates, ``codedRunningUpper_dominated, ``coded_running_brackets_sound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
