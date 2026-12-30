import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSerializationIndexWork
import Mathlib.Data.Rat.Floor

/-! # Mixed-radix Bernstein indices on rational registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork

/-- The floor primitive turns exact rational division into natural division
when the loaded words represent natural integers. -/
def registerQuotient (numerator divisor : ℚ) : ℚ := (⌊numerator / divisor⌋ : ℤ)

def registerRemainder (numerator divisor : ℚ) : ℚ :=
  numerator - divisor * registerQuotient numerator divisor

@[simp] theorem registerQuotient_nat (n d : ℕ) :
    registerQuotient (n : ℚ) (d : ℚ) = ((n / d : ℕ) : ℚ) := by
  rw [registerQuotient, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat]
  norm_cast

@[simp] theorem registerRemainder_nat (n d : ℕ) :
    registerRemainder (n : ℚ) (d : ℚ) = ((n % d : ℕ) : ℚ) := by
  rw [registerRemainder, registerQuotient_nat, sub_eq_iff_eq_add]
  exact_mod_cast (Nat.mod_add_div n d).symm

/-- A canonical rational power, two floors, and arithmetic produce the exact
coordinate of the existing matrix serialization order. -/
theorem unrankDigit_register {m d : ℕ} (z : Fin (m ^ d)) (i : Fin d) :
    registerRemainder (registerQuotient (z.val : ℚ) ((m : ℚ) ^ i.val)) (m : ℚ) =
      ((finFunctionFinEquiv.symm z i).val : ℚ) := by
  rw [← Nat.cast_pow, registerQuotient_nat, registerRemainder_nat, ← unrankDigit_result z i]
  simp [unrankDigit, binary, exact]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork
