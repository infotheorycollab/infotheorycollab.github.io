import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Draft: finite running extrema produce monotone rational brackets. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem range_succ_nonempty (n : ℕ) : (Finset.range (n+1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩

def rationalRunningLower (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n+1)).sup' (range_succ_nonempty n) f

def rationalRunningUpper (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n+1)).inf' (range_succ_nonempty n) f

theorem rationalRunningLower_mono (f : ℕ → ℚ) : Monotone (rationalRunningLower f) := by
  intro m n hmn
  unfold rationalRunningLower
  apply Finset.sup'_le
  intro i hi
  apply Finset.le_sup' f
  simp only [Finset.mem_range] at hi ⊢
  omega

theorem rationalRunningUpper_antitone (f : ℕ → ℚ) : Antitone (rationalRunningUpper f) := by
  intro m n hmn
  unfold rationalRunningUpper
  apply Finset.le_inf'
  intro i hi
  apply Finset.inf'_le f
  simp only [Finset.mem_range] at hi ⊢
  omega

theorem rationalRunningLower_le (f : ℕ → ℚ) (n : ℕ) : f n ≤ rationalRunningLower f n := by
  unfold rationalRunningLower
  exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem rationalRunningUpper_le (f : ℕ → ℚ) (n : ℕ) : rationalRunningUpper f n ≤ f n := by
  unfold rationalRunningUpper
  exact Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- Running extrema remain sound and have no larger gap than the current
bracket. -/
theorem rational_running_brackets_sound (lo hi : ℕ → ℚ) (C : ℝ)
    (hsound : ∀ n, (lo n : ℝ) ≤ C ∧ C ≤ (hi n : ℝ)) :
    ∀ n, (rationalRunningLower lo n : ℝ) ≤ C ∧
      C ≤ (rationalRunningUpper hi n : ℝ) ∧
      ((rationalRunningUpper hi n-rationalRunningLower lo n : ℚ) : ℝ) ≤
        ((hi n-lo n : ℚ) : ℝ) := by
  intro n
  obtain ⟨i, hi', hlo⟩ := Finset.exists_mem_eq_sup' (range_succ_nonempty n) lo
  obtain ⟨j, hj', hhi⟩ := Finset.exists_mem_eq_inf' (range_succ_nonempty n) hi
  constructor
  · change (((Finset.range (n+1)).sup' (range_succ_nonempty n) lo : ℚ) : ℝ) ≤ C
    rw [hlo]
    exact (hsound i).1
  constructor
  · change C ≤ (((Finset.range (n+1)).inf' (range_succ_nonempty n) hi : ℚ) : ℝ)
    rw [hhi]
    exact (hsound j).2
  · exact_mod_cast sub_le_sub (rationalRunningUpper_le hi n) (rationalRunningLower_le lo n)

run_cmd do
  for declaration in #[``rationalRunningLower, ``rationalRunningUpper,
      ``rationalRunningLower_mono, ``rationalRunningUpper_antitone,
      ``rationalRunningLower_le, ``rationalRunningUpper_le, ``rational_running_brackets_sound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
