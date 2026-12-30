import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEncodingBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogEnclosures

/-! # Intermediate sizes in range reduction and atanh evaluation -/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

theorem binaryPower_height (e : ℤ) :
    BernsteinRatHeight ((2 : ℚ) ^ e) e.natAbs := by
  have htwo : BernsteinRatHeight (2 : ℚ) 1 := by
    simpa using BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · simpa [zpow_natCast] using htwo.pow n
  · simpa [zpow_neg, zpow_natCast] using (htwo.pow n).inv

theorem binaryMantissa_height {q : ℚ} {B : ℕ} (hq : 0 < q) (hheight : BernsteinRatHeight q B) :
    BernsteinRatHeight (binaryMantissa q) (2 * B) := by
  have hexp := binaryLogIndex_bound hq B hheight.1 hheight.2
  unfold binaryMantissa
  simpa only [two_mul] using hheight.div ((binaryPower_height (Int.log 2 q)).mono hexp)

theorem atanhArgument_height {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) :
    BernsteinRatHeight (atanhArgument q) (2 * B + 2) := by
  unfold atanhArgument
  exact ((hq.sub BernsteinRatHeight.one).div (hq.add BernsteinRatHeight.one)).mono (by omega)

/-- Uniform height of each summand up to the given truncation index. -/
def atanhTermHeight (B terms : ℕ) : ℕ :=
  (2 * B + 3) * (2 * terms + 1)

theorem atanhTerm_height {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) {j terms : ℕ}
    (hj : j ≤ terms) :
    BernsteinRatHeight (atanhArgument q ^ (2 * j + 1) / (2 * (j : ℚ) + 1))
      (atanhTermHeight B terms) := by
  have hden : BernsteinRatHeight (2 * (j : ℚ) + 1) (2 * j + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := 2 * j + 1) |>.le))
  have hterm := ((atanhArgument_height hq).pow (2 * j + 1)).div hden
  refine hterm.mono ?_
  unfold atanhTermHeight
  calc
    _ = (2 * B + 3) * (2 * j + 1) := by ring
    _ ≤ (2 * B + 3) * (2 * terms + 1) := Nat.mul_le_mul_left _ (by omega)

/-- A common polynomial bound for the heights of all partial sums. -/
theorem atanhPartialSum_height {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) {m terms : ℕ}
    (hm : m ≤ terms) :
    BernsteinRatHeight (atanhLogLower m q) (1 + terms * (atanhTermHeight B terms + 1)) := by
  have hsum := BernsteinRatHeight.sum (range m)
    (fun j => atanhArgument q ^ (2 * j + 1) / (2 * (j : ℚ) + 1))
    (fun j hj => atanhTerm_height hq ((mem_range.mp hj).le.trans hm))
  have htwo : BernsteinRatHeight (2 : ℚ) 1 := by
    simpa using BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  unfold atanhLogLower
  refine (htwo.mul hsum).mono ?_
  simp only [card_range]
  gcongr

/-- Polynomial height of the finite tail computation. -/
theorem atanhLogTail_height {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (terms : ℕ) :
    BernsteinRatHeight (atanhLogTail terms q) (atanhTermHeight B terms + 4 * B + 6) := by
  have hu := atanhArgument_height hq
  have htwo : BernsteinRatHeight (2 : ℚ) 1 := by
    simpa using BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  have hlinear : BernsteinRatHeight (2 * (terms : ℚ) + 1) (2 * terms + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := 2 * terms + 1) |>.le))
  unfold atanhLogTail
  refine ((htwo.mul (hu.pow (2 * terms + 1))).div
    (hlinear.mul (BernsteinRatHeight.one.sub (hu.pow 2)))).mono ?_
  unfold atanhTermHeight
  ring_nf
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
