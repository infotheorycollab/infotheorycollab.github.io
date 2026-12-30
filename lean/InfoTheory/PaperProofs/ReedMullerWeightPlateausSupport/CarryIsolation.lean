import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Exact digit carries of the rational lift of a nonclassical polynomial. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators

noncomputable def dyadicLift (S : ℕ → ℤ) (depth : ℕ) : ℚ :=
  ∑ h ∈ range (depth+1), (S h : ℚ) / 2^(h+1)

noncomputable def dyadicDigit (z : ℚ) (j : ℕ) : ℤ :=
  ⌊2^(j+1)*z⌋ % 2

noncomputable def dyadicCarry (S : ℕ → ℤ) (depth j : ℕ) : ℤ :=
  ⌊∑ h ∈ Finset.Ico (j+1) (depth+1), (2:ℚ)^(j+1) * ((S h : ℚ) / 2^(h+1))⌋

theorem dyadicDigit_int_shift (z : ℚ) (j : ℕ) (k : ℤ) :
    dyadicDigit (z + k) j = dyadicDigit z j := by
  unfold dyadicDigit
  rw [mul_add, show (2:ℚ)^(j+1)*(k:ℚ) = ((2 * ((2:ℤ)^j*k) : ℤ):ℚ) by
    push_cast; rw [pow_succ]; ring, Int.floor_add_intCast]
  omega

theorem dyadicDigit_eq_sum_and_carry (S : ℕ → ℤ) {depth j : ℕ} (hj : j ≤ depth) :
    dyadicDigit (dyadicLift S depth) j = (S j + dyadicCarry S depth j) % 2 := by
  let L : ℤ := ∑ h ∈ range j, (2:ℤ)^(j-h-1) * S h
  have heven : (∑ h ∈ range j, (2:ℚ)^(j+1) * ((S h : ℚ) / 2^(h+1))) =
      ((2*L : ℤ) : ℚ) := by
    unfold L
    push_cast
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro h hh
    have hlt := Finset.mem_range.1 hh
    have he : j+1 = (h+1)+(j-h-1)+1 := by omega
    have hpow : (2:ℚ)^(j+1) = (2:ℚ)^(h+1) * (2:ℚ)^(j-h-1) * 2 := by
      conv_lhs => rw [he, pow_succ, pow_add]
    rw [hpow]
    field_simp <;> ring
  unfold dyadicDigit dyadicLift dyadicCarry
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hj),
    Finset.sum_range_succ, heven]
  have heq : (2:ℚ)^(j+1) * ((S j : ℚ) / 2^(j+1)) = (S j : ℚ) := by
    field_simp
  rw [heq, ← Int.cast_add, Int.floor_intCast_add]
  have hmod : ∀ a b : ℤ, (2 * a + b) % 2 = b % 2 := fun a b => by omega
  rw [add_assoc]
  exact hmod L _

theorem dyadicCarry_depends_only_on_lower_cost {S S' : ℕ → ℤ} {depth j : ℕ}
    (h : ∀ i, j < i → i ≤ depth → S i = S' i) :
    dyadicCarry S depth j = dyadicCarry S' depth j := by
  unfold dyadicCarry
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_Ico.1 hi; omega)
    (by have := Finset.mem_Ico.1 hi; omega)]

open Lean in
run_cmd do
  for name in #[``dyadicDigit_int_shift, ``dyadicDigit_eq_sum_and_carry,
      ``dyadicCarry_depends_only_on_lower_cost] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
