import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveGridGeneration

/-! # Counting the mixed-radix index arithmetic in the exact LP serializer -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace ArithmeticWork

def natPower (m : ℕ) : ℕ → ArithmeticWork ℕ
  | 0 => exact 1
  | i + 1 => binary (· * ·) (natPower m i) (exact m)

@[simp] theorem natPower_result (m i : ℕ) : (natPower m i).result = m ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [natPower, binary, exact, ih, pow_succ]

@[simp] theorem natPower_steps (m i : ℕ) : (natPower m i).steps = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [natPower, binary, exact, ih]

/-- Evaluate a coordinate of the mixed-radix index used in Bernstein matrix serialization. -/
def unrankDigit (m z i : ℕ) : ArithmeticWork ℕ :=
  binary (· % ·) (binary (· / ·) (exact z) (natPower m i)) (exact m)

@[simp] theorem unrankDigit_result {m d : ℕ} (z : Fin (m ^ d)) (i : Fin d) :
    (unrankDigit m z.val i.val).result = (finFunctionFinEquiv.symm z i).val := by
  simp only [unrankDigit, binary, exact, natPower_result]
  rfl

theorem unrankDigit_steps {m d : ℕ} (z : Fin (m ^ d)) (i : Fin d) :
    (unrankDigit m z.val i.val).steps = i.val + 2 := by
  simp [unrankDigit, binary, exact, Nat.add_assoc]

theorem unrankDigit_register_bound {m d S : ℕ} (hm : m ≤ S) (hS : 0 < S)
    (z : Fin (m ^ d)) (i : Fin d) :
    z.val ≤ S ^ d ∧
      (∀ j ≤ i.val, (natPower m j).result ≤ S ^ d) ∧
      z.val / (natPower m i.val).result ≤ S ^ d ∧
      (unrankDigit m z.val i.val).result ≤ S ^ d := by
  have hz : z.val ≤ S ^ d := z.isLt.le.trans (Nat.pow_le_pow_left hm _)
  have hp (j : ℕ) (hj : j ≤ i.val) : (natPower m j).result ≤ S ^ d := by
    rw [natPower_result]
    exact (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right hS (hj.trans i.isLt.le))
  have hq := (Nat.div_le_self z.val (natPower m i.val).result).trans hz
  exact ⟨hz, hp, hq, (Nat.mod_le _ _).trans hq⟩

end ArithmeticWork
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
