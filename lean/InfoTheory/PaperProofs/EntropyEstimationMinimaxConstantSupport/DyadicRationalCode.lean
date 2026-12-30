import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! An explicit natural code for each positive dyadic precision. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def dyadicRationalCode (m : ℕ) : ℕ :=
  Nat.pair 0 (Nat.pair 1 (2^m - 1))

theorem dyadicRationalCode_primrec : Primrec dyadicRationalCode := by
  unfold dyadicRationalCode
  have hp : Primrec (fun m : ℕ => 2^m) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  exact Primrec₂.pair.comp (Primrec.const 0)
    (Primrec₂.pair.comp (Primrec.const 1)
      (Primrec.nat_sub.comp hp (Primrec.const 1)))

theorem decode_dyadicRationalCode (m : ℕ) :
    decodeBudgetRational (dyadicRationalCode m) = (1/2 : ℚ)^m := by
  have hp : 0 < 2^m := pow_pos (by decide : 0 < (2 : ℕ)) _
  simp only [dyadicRationalCode, decodeBudgetRational, Nat.unpair_pair, Nat.zero_mod,
    if_true, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hp)), Nat.cast_pow,
    Nat.cast_ofNat]
  push_cast
  rw [div_pow]
  norm_num

run_cmd do
  for declaration in #[``dyadicRationalCode, ``dyadicRationalCode_primrec,
      ``decode_dyadicRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
