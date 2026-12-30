import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrefixSplit
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Finite averaging across the independent prefix and suffix of a polar word. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Fraction of words at a fixed depth satisfying an event. -/
noncomputable def wordEventFraction {n : ℕ} (event : Word n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) / 2 ^ n

theorem wordEventFraction_indicator {n : ℕ} (event : Word n → Prop) :
    letI := Classical.decPred event
    wordEventFraction event = (∑ w : Word n, if event w then (1 : ℝ) else 0) / 2 ^ n := by
  classical
  unfold wordEventFraction
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

theorem wordEventFraction_mono {n : ℕ} {event larger : Word n → Prop}
    (h : ∀ w, event w → larger w) : wordEventFraction event ≤ wordEventFraction larger := by
  classical
  unfold wordEventFraction
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w (Finset.mem_filter.mp hw).2⟩))) (by positivity)

theorem wordEventFraction_equiv {n : ℕ} (e : Word n ≃ Word n) (event : Word n → Prop) :
    wordEventFraction (fun w => event (e w)) = wordEventFraction event := by
  classical
  rw [wordEventFraction_indicator, wordEventFraction_indicator]
  congr 1
  exact e.sum_comp (fun w => if event w then (1 : ℝ) else 0)

theorem wordEventFraction_le_one {n : ℕ} (event : Word n → Prop) : wordEventFraction event ≤ 1 := by
  classical
  unfold wordEventFraction
  have hcard : (Finset.univ.filter event).card ≤ (Finset.univ : Finset (Word n)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).2
  rw [one_mul]
  exact_mod_cast hcard

theorem wordEventFraction_split {s t : ℕ} (event : Word (s + t) → Prop) :
    wordEventFraction event =
      (∑ u : Word s, wordEventFraction (fun v => event (joinWords s t (u, v)))) / 2 ^ s := by
  classical
  simp only [wordEventFraction_indicator, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← (joinWords s t).sum_comp, Fintype.sum_prod_type, pow_add, mul_inv_rev, mul_assoc]

/-- Exceptional prefixes may all fail. Conditional suffix failure on every other
prefix contributes at most the same uniform bound to the total. -/
theorem wordEventFraction_twoStage {s t : ℕ} (middle : Word s → Prop) (failure : Word (s + t) → Prop)
    {δ ε : ℝ} (hε : 0 ≤ ε) (hmid : wordEventFraction middle ≤ δ)
    (hsuffix : ∀ u, ¬middle u → wordEventFraction (fun v => failure (joinWords s t (u, v))) ≤ ε) :
    wordEventFraction failure ≤ δ + ε := by
  classical
  rw [wordEventFraction_split]
  have hp (u : Word s) : wordEventFraction (fun v => failure (joinWords s t (u, v))) ≤
      (if middle u then (1 : ℝ) else 0) + ε := by
    by_cases hu : middle u
    · rw [ite_eq_left hu]
      exact (wordEventFraction_le_one _).trans (le_add_of_nonneg_right hε)
    · simpa [hu] using hsuffix u hu
  calc
    _ ≤ (∑ u : Word s, ((if middle u then (1 : ℝ) else 0) + ε)) / 2 ^ s :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hp u) (by positivity)
    _ = wordEventFraction middle + ε := by
      rw [Finset.sum_add_distrib, add_div, ← wordEventFraction_indicator, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    _ ≤ _ := add_le_add hmid le_rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
