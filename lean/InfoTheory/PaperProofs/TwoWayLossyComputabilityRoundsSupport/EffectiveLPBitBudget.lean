import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import Mathlib.Data.Nat.Log
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic

/-! # Bit lengths of the actual rational LP encoding -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem encodePosNum_length (n : PosNum) :
    (Computability.encodePosNum n).length = PosNum.natSize n := by
  induction n <;> simp [Computability.encodePosNum, PosNum.natSize, *]

private theorem encodeNum_length (n : Num) : (Computability.encodeNum n).length = Nat.size (n : ℕ) := by
  cases n with
  | zero => rfl
  | pos n => exact (encodePosNum_length n).trans (PosNum.natSize_to_nat n)

private theorem encodeNat_length (n : ℕ) : (Computability.encodeNat n).length = Nat.size n := by
  unfold Computability.encodeNat
  rw [encodeNum_length, Num.to_of_nat]

private theorem size_eq_clog_succ (n : ℕ) : Nat.size n = Nat.clog 2 (n + 1) := by
  apply le_antisymm
  · exact Nat.size_le.mpr ((Nat.lt_succ_self n).trans_le (Nat.le_pow_clog (by decide) _))
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.succ_le_of_lt (Nat.lt_size_self n))

theorem encodeRational_length (q : ℚ) : (encodeRational q).length =
    3 + 2 * (Nat.clog 2 (q.num.natAbs + 1) + Nat.clog 2 (q.den + 1)) := by
  simp only [encodeRational, encodeSizedNat, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil, encodeNat_length, size_eq_clog_succ]
  omega

private theorem foldl_bitLength_le (l : List ℚ) {B seed : ℕ}
    (hs : seed ≤ B) (h : ∀ q ∈ l, (encodeRational q).length ≤ B) :
    l.foldl (fun m q => max m (encodeRational q).length) seed ≤ B := by
  induction l generalizing seed with
  | nil => exact hs
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hs (h q (by simp))) (fun a ha => h a (by simp [ha]))

theorem EncodedRationalLP.maxBitLength_le (P : EncodedRationalLP) {B : ℕ}
    (hA : ∀ i j, (encodeRational (P.coef i j)).length ≤ B)
    (hb : ∀ i, (encodeRational (P.rhs i)).length ≤ B)
    (hc : ∀ j, (encodeRational (P.objective j)).length ≤ B) :
    P.maxBitLength ≤ B := by
  apply foldl_bitLength_le P.entries (Nat.zero_le B)
  intro q hq
  unfold EncodedRationalLP.entries at hq
  rcases List.mem_append.mp hq with ho | hr
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
    exact hc j
  · obtain ⟨row, hm, hq⟩ := List.mem_flatten.mp hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    rcases List.mem_append.mp hq with he | he
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact hA i j
    · have : q = P.rhs i := by simpa using he
      exact this ▸ hb i


private theorem flatten_length_of_constant {α : Type} (rows : List (List α)) (width : ℕ)
    (h : ∀ row ∈ rows, row.length = width) : rows.flatten.length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [List.flatten_cons, List.length_append, h row (by simp), ih (fun r hr => h r (by simp [hr]))]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem EncodedRationalLP.entries_length (P : EncodedRationalLP) :
    P.entries.length = P.numVariables + P.numConstraints * (P.numVariables + 1) := by
  unfold entries
  rw [List.length_append, List.length_ofFn, flatten_length_of_constant _ (P.numVariables + 1)]
  · rw [List.length_ofFn]
  · intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp

private theorem length_flatMap_le {α β : Type} (f : α → List β) (l : List α)
    {W : ℕ} (h : ∀ a ∈ l, (f a).length ≤ W) : (l.flatMap f).length ≤ l.length * W := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hh := Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    exact hh.trans (le_of_eq (Nat.add_comm _ _))

private theorem foldl_bitLength_ge (l : List ℚ) (seed : ℕ) :
    seed ≤ l.foldl (fun m q => max m (encodeRational q).length) seed := by
  induction l generalizing seed with
  | nil => rfl
  | cons q qs ih =>
    exact (le_max_left _ _).trans (ih _)

private theorem mem_bitLength_le (l : List ℚ) (seed : ℕ) (q : ℚ) (hq : q ∈ l) :
    (encodeRational q).length ≤ l.foldl (fun m q => max m (encodeRational q).length) seed := by
  induction l generalizing seed with
  | nil => simp at hq
  | cons a l ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (le_max_right _ _).trans (foldl_bitLength_ge l _)
    · exact ih _ hq

private theorem encodeSizedNat_length_le (n : ℕ) :
    (encodeSizedNat n).length ≤ 2 * n + 1 := by
  have hs : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [encodeSizedNat, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    encodeNat_length]
  omega

/-- The entire input tape length has a polynomial bound in the dimensions and maximum
coefficient bit width, including both self-delimiting dimension prefixes. -/
theorem EncodedRationalLP.encoded_length_le (P : EncodedRationalLP) :
    P.encode.length ≤ 2 * (P.numVariables + P.numConstraints) + 2 +
      (P.numVariables + P.numConstraints * (P.numVariables + 1)) * P.maxBitLength := by
  have hdata := length_flatMap_le encodeRational P.entries
    (W := P.maxBitLength) (fun q hq => mem_bitLength_le P.entries 0 q hq)
  rw [entries_length] at hdata
  have hv := encodeSizedNat_length_le P.numVariables
  have hc := encodeSizedNat_length_le P.numConstraints
  simp only [encode, List.length_append]
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
