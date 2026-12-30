import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalAtanhEvaluation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBitPrimitives
import Mathlib.Data.Nat.Size

/-! # Binary rational arithmetic for the finite evaluators -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private def signedMultiplyBinary (width : ℕ) (a b : ℤ) : ℤ :=
  let n := multiplyBinary b.natAbs width a.natAbs
  if (a < 0) = (b < 0) then (n : ℤ) else -(n : ℤ)

private theorem signedMultiplyBinary_eq {width : ℕ} {a b : ℤ} (ha : a.natAbs < 2 ^ width) :
    signedMultiplyBinary width a b = a * b := by
  rw [signedMultiplyBinary, multiplyBinary_eq _ ha]
  have pos {z : ℤ} (h : ¬ z < 0) : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (le_of_not_gt h)
  have neg {z : ℤ} (h : z < 0) : (z.natAbs : ℤ) = -z := by
    rw [← Int.abs_eq_natAbs, abs_of_neg h]
  by_cases hA : a < 0 <;> by_cases hB : b < 0
  · simp [hA, hB, neg hA, neg hB]
  · simp [hA, hB, neg hA, pos hB]
  · simp [hA, hB, pos hA, neg hB]
  · simp [hA, hB, pos hA, pos hB]

/-- Generate the unreduced fraction through binary multiply and signed addition
or subtraction. The reciprocal's numerator and denominator use the reduced
input's components. -/
private def arithmeticFraction (width : ℕ) (s : AtanhArithmeticStep) : ℤ × ℕ :=
  let x := s.left
  let y := s.right
  match s.op with
  | .add =>
    (signedMultiplyBinary width x.num y.den + signedMultiplyBinary width y.num x.den,
      multiplyBinary y.den width x.den)
  | .sub =>
    (signedMultiplyBinary width x.num y.den - signedMultiplyBinary width y.num x.den,
      multiplyBinary y.den width x.den)
  | .mul =>
    (signedMultiplyBinary width x.num y.num, multiplyBinary y.den width x.den)
  | .div =>
    let yn := y.num.sign * (y.den : ℤ)
    let yd := if y.num = 0 then 1 else y.num.natAbs
    (signedMultiplyBinary width x.num yn, multiplyBinary yd width x.den)

/-- Return the canonical components and the division count used for reduction. -/
def AtanhArithmeticStep.executeBinaryEvaluation (B : ℕ) (s : AtanhArithmeticStep) : (ℤ × ℕ) × ℕ :=
  let raw := arithmeticFraction (B + 1) s
  normalizeFractionBinaryEvaluation (2 * B + 2) raw.1 raw.2

def AtanhArithmeticStep.executeBinary (B : ℕ) (s : AtanhArithmeticStep) : ℤ × ℕ :=
  (s.executeBinaryEvaluation B).1

/-- Each recorded division processes exactly `2 * B + 2` input digits. -/
theorem AtanhArithmeticStep.executeBinary_divisionDigits_le (B : ℕ) (s : AtanhArithmeticStep) :
    (s.executeBinaryEvaluation B).2 * (2 * B + 2) ≤ (2 * (2 * B + 2) + 2) * (2 * B + 2) := by
  unfold AtanhArithmeticStep.executeBinaryEvaluation
  exact Nat.mul_le_mul_right _ (normalizeFractionBinaryEvaluation_divisions_le _ _ _)

private theorem product_size {a b B : ℕ} (ha : a ≤ 2 ^ B) (hb : b ≤ 2 ^ B) :
    a * b ≤ 2 ^ (2 * B) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul ha hb

private theorem plusMinus_size {a b : ℤ} {B : ℕ}
    (ha : a.natAbs ≤ 2 ^ (2 * B)) (hb : b.natAbs ≤ 2 ^ (2 * B)) :
    (a + b).natAbs < 2 ^ (2 * B + 2) ∧ (a - b).natAbs < 2 ^ (2 * B + 2) := by
  have hp := Nat.two_pow_pos (2 * B)
  rw [pow_add]
  norm_num
  exact ⟨(Int.natAbs_add_le _ _).trans_lt (by omega),
    (Int.natAbs_sub_le _ _).trans_lt (by omega)⟩

private theorem arithmeticFraction_spec {B : ℕ} {s : AtanhArithmeticStep} (h : s.InputsFit B) :
    let raw := arithmeticFraction (B + 1) s
    raw.1.natAbs < 2 ^ (2 * B + 2) ∧ raw.2 < 2 ^ (2 * B + 2) ∧
      mkRat raw.1 raw.2 = s.value := by
  rcases s with ⟨op, x, y⟩
  have hd : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hx : BernsteinRatHeight x B := h.1
  have hy : BernsteinRatHeight y B := h.2
  have hz : 2 ^ (2 * B) < 2 ^ (2 * B + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hxd : x.den < 2 ^ (B + 1) := hx.2.trans_lt hd
  have hxn : x.num.natAbs < 2 ^ (B + 1) := hx.1.trans_lt hd
  have hyn : y.num.natAbs < 2 ^ (B + 1) := hy.1.trans_lt hd
  have hxy : (x.num * (y.den : ℤ)).natAbs ≤ 2 ^ (2 * B) := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using product_size hx.1 hy.2
  have hyx : (y.num * (x.den : ℤ)).natAbs ≤ 2 ^ (2 * B) := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using product_size hy.1 hx.2
  have hden := (product_size hx.2 hy.2).trans_lt hz
  cases op
  · simp only [arithmeticFraction, signedMultiplyBinary_eq hxn, signedMultiplyBinary_eq hyn,
      multiplyBinary_eq _ hxd, AtanhArithmeticStep.value, AtanhOperation.eval]
    exact ⟨(plusMinus_size hxy hyx).1, hden, (Rat.add_def' _ _).symm⟩
  · simp only [arithmeticFraction, signedMultiplyBinary_eq hxn, signedMultiplyBinary_eq hyn,
      multiplyBinary_eq _ hxd, AtanhArithmeticStep.value, AtanhOperation.eval]
    exact ⟨(plusMinus_size hxy hyx).2, hden, (Rat.sub_def' _ _).symm⟩
  · simp only [arithmeticFraction, signedMultiplyBinary_eq hxn, multiplyBinary_eq _ hxd,
      AtanhArithmeticStep.value, AtanhOperation.eval]
    refine ⟨?_, hden, (Rat.mul_def' _ _).symm⟩
    simpa only [Int.natAbs_mul] using (product_size hx.1 hy.1).trans_lt hz
  · simp only [arithmeticFraction, signedMultiplyBinary_eq hxn, multiplyBinary_eq _ hxd,
      AtanhArithmeticStep.value, AtanhOperation.eval, ← Rat.num_inv, ← Rat.den_inv]
    refine ⟨?_, ?_, (Rat.mul_def' x y⁻¹).symm⟩
    · simpa only [Int.natAbs_mul] using (product_size hx.1 hy.inv.1).trans_lt hz
    · exact (product_size hx.2 hy.inv.2).trans_lt hz

theorem AtanhArithmeticStep.executeBinary_eq {B : ℕ} {s : AtanhArithmeticStep} (h : s.InputsFit B) :
    s.executeBinary B = (s.value.num, s.value.den) := by
  obtain ⟨hn, hd, heq⟩ := arithmeticFraction_spec h
  let raw := arithmeticFraction (B + 1) s
  change normalizeFractionBinary (2 * B + 2) raw.1 raw.2 = _
  rw [normalizeFractionBinary_eq hn hd, heq]

/-- Materialize the resulting rational register with the binary routines.
Both normalization obligations are carried by the correctness proof. -/
def AtanhArithmeticStep.valueBinaryOfFits (B : ℕ) (s : AtanhArithmeticStep)
    (h : s.InputsFit B) : ℚ :=
  let p := s.executeBinary B
  have he : p = (s.value.num, s.value.den) := s.executeBinary_eq h
  ⟨p.1, p.2, by rw [he]; exact s.value.den_nz, by rw [he]; exact s.value.reduced⟩

theorem AtanhArithmeticStep.valueBinaryOfFits_eq {B : ℕ} {s : AtanhArithmeticStep}
    (h : s.InputsFit B) :
    s.valueBinaryOfFits B h = s.value := by
  exact Rat.ext (congrArg Prod.fst (s.executeBinary_eq h)) (congrArg Prod.snd (s.executeBinary_eq h))

/-- Calculate a sufficient width by scanning the two binary components. -/
def rationalRegisterWidth (q : ℚ) : ℕ :=
  max q.num.natAbs.size q.den.size

theorem rationalRegisterWidth_fit (q : ℚ) : BernsteinRatHeight q (rationalRegisterWidth q) :=
  ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

theorem rationalRegisterWidth_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    rationalRegisterWidth q ≤ B + 1 := by
  have hp : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact max_le (Nat.size_le.mpr (h.1.trans_lt hp)) (Nat.size_le.mpr (h.2.trans_lt hp))

/-- A total binary interpretation of a rational instruction. -/
def AtanhArithmeticStep.valueBinary (s : AtanhArithmeticStep) : ℚ :=
  let B := max (rationalRegisterWidth s.left) (rationalRegisterWidth s.right)
  s.valueBinaryOfFits B
    ⟨(rationalRegisterWidth_fit s.left).mono (le_max_left _ _),
      (rationalRegisterWidth_fit s.right).mono (le_max_right _ _)⟩

theorem AtanhArithmeticStep.valueBinary_eq (s : AtanhArithmeticStep) :
    s.valueBinary = s.value :=
  s.valueBinaryOfFits_eq
    ⟨(rationalRegisterWidth_fit s.left).mono (le_max_left _ _),
      (rationalRegisterWidth_fit s.right).mono (le_max_right _ _)⟩

/-- Compare the canonical fractions using the two signed cross-products. -/
def rationalCompareBinary (B : ℕ) (x y : ℚ) : Bool :=
  decide (signedMultiplyBinary (B + 1) x.num y.den ≤ signedMultiplyBinary (B + 1) y.num x.den)

theorem rationalCompareBinary_eq {B : ℕ} {x y : ℚ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    rationalCompareBinary B x y = decide (x ≤ y) := by
  have h := Nat.pow_lt_pow_right (a := 2) (by decide : 1 < 2) (show B < B + 1 by omega)
  rw [rationalCompareBinary, signedMultiplyBinary_eq (hx.1.trans_lt h),
    signedMultiplyBinary_eq (hy.1.trans_lt h)]
  simp only [Rat.le_iff]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
