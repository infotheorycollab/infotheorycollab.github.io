import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEncodingBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogEnclosures

/-! # Size bounds for dyadic logarithm enclosures -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Both endpoint encodings have size linear in input height and requested precision. -/
theorem log2Enclosure_encoding (bits inputBits : ℕ) {q : ℚ} (hq : 0 < q)
    (hnum : q.num.natAbs ≤ 2 ^ inputBits) (hden : q.den ≤ 2 ^ inputBits) :
    let B := bits + inputBits + 4
    (log2Lower bits q).num.natAbs ≤ 2 ^ B ∧ (log2Lower bits q).den ≤ 2 ^ B ∧
      (log2Upper bits q).num.natAbs ≤ 2 ^ B ∧ (log2Upper bits q).den ≤ 2 ^ B := by
  let B := bits + inputBits + 4
  let D : ℕ := 2 ^ (bits + 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have he : 2 ^ (inputBits + 2) * D = 2 ^ B := by
    dsimp [D, B]
    rw [← pow_add]
    congr 1 <;> omega
  have hbound : ((Int.log 2 q).natAbs : ℝ) + 2 ≤ ((inputBits + 2 : ℕ) : ℝ) := by
    have hi : ((Int.log 2 q).natAbs : ℝ) ≤ (inputBits : ℝ) := by
      exact_mod_cast binaryLogIndex_bound hq inputBits hnum hden
    push_cast
    linarith
  have hsize {r : ℚ} (hd : ∃ n : ℤ, r = (n : ℚ) / (2 : ℚ) ^ (bits + 2))
      (hr : |(r : ℝ)| ≤ ((Int.log 2 q).natAbs : ℝ) + 2) :
      r.num.natAbs ≤ 2 ^ B ∧ r.den ≤ 2 ^ B := by
    obtain ⟨n, hn⟩ := hd
    have hfrac : r = (n : ℚ) / (D : ℚ) := by simpa [D] using hn
    have hred : r.den ≤ D := by
      rw [hfrac]
      exact Nat.le_of_dvd hD (den_dvd_of_int_div_nat n D)
    have hnr := natAbs_num_le_mul_den r (hr.trans hbound)
    have hwidth : inputBits + 2 ≤ 2 ^ (inputBits + 2) := Nat.lt_two_pow_self.le
    constructor
    · exact hnr.trans ((Nat.mul_le_mul hwidth hred).trans_eq he)
    · refine hred.trans ?_
      rw [← he]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  have hm := log2Enclosure_magnitude bits hq
  have hlo := hsize (log2Lower_dyadic bits q) hm.1
  have hhi := hsize (log2Upper_dyadic bits q) hm.2
  exact ⟨hlo.1, hlo.2, hhi.1, hhi.2⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
