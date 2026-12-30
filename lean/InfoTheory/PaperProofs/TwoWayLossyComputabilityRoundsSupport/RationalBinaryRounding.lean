import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalOperationBinary
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBinaryPrecision

/-! # Fixed-width range reduction and rounding for rational enclosures -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private def divideSignedFloor (width : ℕ) (num : ℤ) (den : ℕ) : ℤ :=
  let p := divideBinary den width num.natAbs
  if num < 0 then -(p.1 : ℤ) - (if p.2 = 0 then 0 else 1) else (p.1 : ℤ)

private theorem divideSignedFloor_eq {width : ℕ} {num : ℤ} {den : ℕ}
    (hn : num.natAbs < 2 ^ width) (hd : 0 < den) :
    divideSignedFloor width num den = num / (den : ℤ) := by
  rw [divideSignedFloor, divideBinary_eq hd hn]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg num
  · have hm : ¬ (m : ℤ) < 0 := by omega
    simp only [hm, ite_false, Int.natAbs_natCast, Int.natCast_ediv]
  · by_cases hz : m = 0
    · simp [hz]
    · have hm : -(m : ℤ) < 0 := by omega
      have hs : (den : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hd)
      simp only [hm, ite_true, Int.natAbs_neg, Int.natAbs_natCast, Int.natCast_ediv, Int.neg_ediv, hs,
        Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]

/-- Compute a rational floor by a single signed binary division. -/
def rationalBinaryFloor (B : ℕ) (q : ℚ) : ℤ :=
  divideSignedFloor (B + 1) q.num q.den

theorem rationalBinaryFloor_eq {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    rationalBinaryFloor B q = ⌊q⌋ := by
  have hp : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [rationalBinaryFloor, divideSignedFloor_eq (h.1.trans_lt hp) q.pos, Rat.floor_def']

/-- Compute a rational ceiling using the floor of its negation. -/
def rationalBinaryCeil (B : ℕ) (q : ℚ) : ℤ :=
  -rationalBinaryFloor B (-q)

theorem rationalBinaryCeil_eq {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    rationalBinaryCeil B q = ⌈q⌉ := by
  rw [rationalBinaryCeil, rationalBinaryFloor_eq h.neg, Int.floor_neg, neg_neg]

/-- A dyadic power is a shifted single bit in either component of the fraction. -/
def binaryDyadicPower (e : ℤ) : ℚ :=
  let n := (1 : ℕ) <<< e.natAbs
  if e < 0 then (n : ℚ)⁻¹ else (n : ℚ)

theorem binaryDyadicPower_eq (e : ℤ) : binaryDyadicPower e = (2 : ℚ) ^ e := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have hn : ¬ (n : ℤ) < 0 := by omega
    simp [binaryDyadicPower, Nat.shiftLeft_eq, hn, zpow_natCast]
  · by_cases h : n = 0
    · simp [binaryDyadicPower, h, Nat.shiftLeft_eq]
    · simp [binaryDyadicPower, Nat.shiftLeft_eq, h, zpow_neg, zpow_natCast]

private def seekBinaryExponent (q : ℚ) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if rationalCompareBinary B (binaryDyadicPower (((i + 1 : ℕ) : ℤ) - B)) q then i + 1
    else seekBinaryExponent q B i

/-- Search the `2 * B + 1` possible exponents by binary comparisons with shifted ones. -/
def rationalBinaryExponent (q : ℚ) (B : ℕ) : ℤ :=
  (seekBinaryExponent q B (2 * B) : ℤ) - B

theorem rationalBinaryExponent_eq {q : ℚ} {B : ℕ} (hq : 0 < q) (h : BernsteinRatHeight q B) :
    rationalBinaryExponent q B = Int.log 2 q := by
  let e := Int.log 2 q
  let j := (e + (B : ℤ)).toNat
  have he := binaryLogIndex_bound hq B h.1 h.2
  have heB : |e| ≤ (B : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr he
  obtain ⟨helo, hehi⟩ := abs_le.mp heB
  have hjZ : (j : ℤ) = e + (B : ℤ) := Int.toNat_of_nonneg (by omega)
  have hj : j ≤ 2 * B := by omega
  have hseek (n : ℕ) (hn : n ≤ 2 * B) (hjn : j ≤ n) :
      seekBinaryExponent q B n = j := by
    induction n with
    | zero =>
      have h0 : j = 0 := by omega
      exact h0.symm
    | succ n ih =>
      let z : ℤ := ((n + 1 : ℕ) : ℤ) - B
      have hz : z.natAbs ≤ B := by
        apply Int.ofNat_le.mp
        rw [← Int.abs_eq_natAbs, abs_le]
        constructor <;> dsimp [z] <;> omega
      have hheight := (binaryPower_height z).mono hz
      change (if rationalCompareBinary B (binaryDyadicPower z) q then n + 1 else seekBinaryExponent q B n) = j
      rw [binaryDyadicPower_eq, rationalCompareBinary_eq hheight h]
      by_cases ht : (2 : ℚ) ^ z ≤ q
      · simp only [ht, decide_true, ite_true]
        have hm := Int.log_mono_right (b := 2) (zpow_pos (by decide : (0 : ℚ) < 2) z) ht
        have hLog : Int.log 2 ((2 : ℚ) ^ z) = z := Int.log_zpow (by decide : 1 < (2 : ℕ)) z
        rw [hLog] at hm
        change z ≤ e at hm
        dsimp [z] at hm
        omega
      · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
        have hne : j ≠ n + 1 := by
          intro heq
          have hz' : z = e := by
            dsimp [z]
            omega
          apply ht
          rw [hz']
          exact Int.zpow_log_le_self (by decide : 1 < (2 : ℕ)) hq
        exact ih (by omega) (by omega)
  rw [rationalBinaryExponent, hseek _ (by rfl) hj, hjZ]
  omega

private theorem binaryPrecision_le_iff_dyadic {t : ℚ} (ht : 0 < t) (n : ℕ) :
    binaryPrecision t ≤ n ↔ (1 / 2 : ℚ) ^ n ≤ t := by
  unfold binaryPrecision
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hceil : ⌈t⁻¹⌉₊ ≤ 2 ^ n ↔ t⁻¹ ≤ (2 : ℚ) ^ n := by
    rw [Nat.ceil_le]
    push_cast
    rfl
  rw [hceil]
  simpa only [inv_inv, one_div, inv_pow] using
    (inv_le_inv₀ (pow_pos (by decide : (0 : ℚ) < 2) n) (inv_pos.mpr ht)).symm

private def seekBinaryPrecision (t : ℚ) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let prev := seekBinaryPrecision t B n
    if rationalCompareBinary B (binaryDyadicPower (-(prev : ℤ))) t then prev else n + 1

/-- Compute the least requested precision with at most `B` binary comparisons. -/
def rationalBinaryPrecision (B : ℕ) (t : ℚ) : ℕ :=
  seekBinaryPrecision t B B

theorem rationalBinaryPrecision_eq {B : ℕ} {t : ℚ} (ht : 0 < t) (h : BernsteinRatHeight t B) :
    rationalBinaryPrecision B t = binaryPrecision t := by
  let b := binaryPrecision t
  have hb : b ≤ B := binaryPrecision_bound ht h.2
  have htwo : BernsteinRatHeight (2 : ℚ) 1 :=
    BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  have hhalf : BernsteinRatHeight (1 / 2 : ℚ) 1 := by
    simpa only [one_div] using htwo.inv
  have aux (n : ℕ) (hn : n ≤ B) : seekBinaryPrecision t B n = min n b := by
    induction n with
    | zero => simp [seekBinaryPrecision]
    | succ n ih =>
      have hmn : min n b ≤ B := (min_le_left _ _).trans (by omega)
      have htest : BernsteinRatHeight ((1 / 2 : ℚ) ^ min n b) B := by
        apply (hhalf.pow _).mono
        simpa only [mul_one] using hmn
      rw [seekBinaryPrecision, ih (by omega)]
      have exactPower : binaryDyadicPower (-(↑(min n b) : ℤ)) = (1 / 2 : ℚ) ^ min n b := by
        rw [binaryDyadicPower_eq, zpow_neg, zpow_natCast]
        simp only [one_div, inv_pow]
      rw [exactPower, rationalCompareBinary_eq htest h]
      by_cases hb' : b ≤ n
      · have hi := (binaryPrecision_le_iff_dyadic ht b).mp (le_refl b)
        simp only [min_eq_right hb', hi, decide_true, ite_true, min_eq_right (hb'.trans (Nat.le_succ _))]
      · have ht' : ¬ (1 / 2 : ℚ) ^ n ≤ t := fun h => hb' ((binaryPrecision_le_iff_dyadic ht n).mpr h)
        have hn' : n + 1 ≤ b := by omega
        simp only [min_eq_left (by omega : n ≤ b), ht', decide_false, Bool.false_eq_true, ite_false,
          min_eq_left hn']
  exact (aux B (le_refl B)).trans (min_eq_right hb)

/-- Execute the checked logarithm loop with binary rational arithmetic and
binary range reduction and rounding at the widths read from its registers. -/
def rationalBinaryLog2Evaluation (bits : ℕ) (q : ℚ) : ℚ × ℚ :=
  rationalLog2EvaluationUsing AtanhArithmeticStep.valueBinary
    (fun a => if 0 < a then rationalBinaryExponent a (rationalRegisterWidth a) else 0)
    (fun a => rationalBinaryFloor (rationalRegisterWidth a) a)
    (fun a => rationalBinaryCeil (rationalRegisterWidth a) a) bits q

theorem rationalBinaryLog2Evaluation_eq (bits : ℕ) (q : ℚ) :
    rationalBinaryLog2Evaluation bits q = rationalLog2Evaluation bits q := by
  have hArith : AtanhArithmeticStep.valueBinary = AtanhArithmeticStep.value :=
    funext AtanhArithmeticStep.valueBinary_eq
  have hExp : (fun a : ℚ => if 0 < a then rationalBinaryExponent a (rationalRegisterWidth a) else 0) =
      Int.log 2 := by
    funext a
    by_cases ha : 0 < a
    · simp only [ha, ite_true, rationalBinaryExponent_eq ha (rationalRegisterWidth_fit a)]
    · simp only [ha, ite_false, Int.log_of_right_le_zero 2 (le_of_not_gt ha)]
  have hFloor : (fun a : ℚ => rationalBinaryFloor (rationalRegisterWidth a) a) = Int.floor :=
    funext fun a => rationalBinaryFloor_eq (rationalRegisterWidth_fit a)
  have hCeil : (fun a : ℚ => rationalBinaryCeil (rationalRegisterWidth a) a) = Int.ceil :=
    funext fun a => rationalBinaryCeil_eq (rationalRegisterWidth_fit a)
  rw [rationalBinaryLog2Evaluation, hArith, hExp, hFloor, hCeil]
  rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
