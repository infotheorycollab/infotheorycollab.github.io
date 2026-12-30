import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Lemmas

/-! Draft: the raw rational decoding covers every rational number. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem decodeBudgetRational_surjective : Function.Surjective decodeBudgetRational := by
  intro q
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr q.den_ne_zero)
  have heq := q.num_div_den
  cases hn : q.num with
  | ofNat n =>
    refine ⟨Nat.pair 0 (Nat.pair n (q.den-1)), ?_⟩
    simp only [decodeBudgetRational, Nat.unpair_pair, Nat.zero_mod, if_pos rfl]
    have hc : ((q.den-1 : ℕ) : ℚ)+1 = q.den := by exact_mod_cast hd
    rw [hc]
    simpa [hn] using heq
  | negSucc n =>
    refine ⟨Nat.pair 1 (Nat.pair (n+1) (q.den-1)), ?_⟩
    simp only [decodeBudgetRational, Nat.unpair_pair, Nat.mod_eq_of_lt (by decide : 1 < 2),
      if_neg (by decide : (1 : ℕ) ≠ 0)]
    have hc : ((q.den-1 : ℕ) : ℚ)+1 = q.den := by exact_mod_cast hd
    rw [hc]
    simp only [hn, Int.cast_negSucc] at heq
    simpa only [Nat.cast_add, Nat.cast_one, neg_div] using heq

run_cmd do
  for declaration in #[``decodeBudgetRational_surjective] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
