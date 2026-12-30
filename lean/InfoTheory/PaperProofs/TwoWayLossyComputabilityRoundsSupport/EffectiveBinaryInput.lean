import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Finite binary representation of the uniform rational input -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private def parseLengthPrefix : List Bool → ℕ → Option (ℕ × List Bool)
  | [], _ => none
  | false :: tail, n => some (n, tail)
  | true :: tail, n => parseLengthPrefix tail (n + 1)

private theorem parseLengthPrefix_replicate (n k : ℕ) (tail : List Bool) :
    parseLengthPrefix (List.replicate n true ++ false :: tail) k = some (k + n, tail) := by
  induction n generalizing k with
  | zero => simp [parseLengthPrefix]
  | succ n ih => simp [List.replicate_succ, parseLengthPrefix, ih, Nat.add_comm, Nat.add_left_comm]

/-- Read one self-delimiting binary natural and leave the rest of the input. -/
def decodeSizedNat (bits : List Bool) : Option (ℕ × List Bool) := do
  let (n, tail) ← parseLengthPrefix bits 0
  return (Computability.decodeNat (tail.take n), tail.drop n)

theorem decodeSizedNat_encode (n : ℕ) (suffix : List Bool) :
    decodeSizedNat (encodeSizedNat n ++ suffix) = some (n, suffix) := by
  unfold decodeSizedNat encodeSizedNat
  simp [List.append_assoc, parseLengthPrefix_replicate]

/-- Read one rational represented by a sign bit and two self-delimiting naturals. -/
def decodeRational : List Bool → Option (ℚ × List Bool)
  | [] => none
  | sign :: tail => do
    let (n, tail') ← decodeSizedNat tail
    let (d, rest) ← decodeSizedNat tail'
    return ((if sign then -(n : ℚ) else (n : ℚ)) / (d : ℚ), rest)

theorem decodeRational_encode (q : ℚ) (suffix : List Bool) :
    decodeRational (encodeRational q ++ suffix) = some (q, suffix) := by
  have hcast : (if q.num < 0 then -(q.num.natAbs : ℚ) else (q.num.natAbs : ℚ)) = (q.num : ℚ) := by
    split_ifs with hn
    · have he : -(q.num.natAbs : ℤ) = q.num := by
        simpa [abs_of_neg hn] using congrArg Neg.neg (Int.natCast_natAbs q.num)
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun n : ℤ => (n : ℚ)) he
    · have he : (q.num.natAbs : ℤ) = q.num := by
        simpa [abs_of_nonneg (le_of_not_gt hn)] using Int.natCast_natAbs q.num
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun n : ℤ => (n : ℚ)) he
  have hcast' : (if q < 0 then -|(q.num : ℚ)| else |(q.num : ℚ)|) = (q.num : ℚ) := by
    simpa using hcast
  unfold decodeRational encodeRational
  simp [decodeSizedNat_encode, List.append_assoc]
  rw [hcast', Rat.num_div_den]

private def decodeRationals : ℕ → List Bool → Option (List ℚ × List Bool)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
    let (q, tail) ← decodeRational bits
    let (qs, rest) ← decodeRationals n tail
    return (q :: qs, rest)

private theorem decodeRationals_encode (qs : List ℚ) (tail : List Bool) :
    decodeRationals qs.length (qs.flatMap encodeRational ++ tail) = some (qs, tail) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [decodeRationals, List.append_assoc, decodeRational_encode, ih]

private def encodeTable {m n : ℕ} (p : Fin m × Fin n → ℚ) : List Bool :=
  (List.ofFn (p ∘ finProdFinEquiv.symm)).flatMap encodeRational

private theorem decodeRationals_encodeTable {m n : ℕ} (f : Fin m × Fin n → ℚ) (suffix : List Bool) :
    decodeRationals (m * n) (encodeTable f ++ suffix) = some (List.ofFn (f ∘ finProdFinEquiv.symm), suffix) := by
  simpa [encodeTable] using decodeRationals_encode (List.ofFn (f ∘ finProdFinEquiv.symm)) suffix

private def decodedTable (m n : ℕ) (decoded : List ℚ) (p : Fin m × Fin n) : ℚ :=
  decoded[(finProdFinEquiv p).val]?.getD 0

private theorem decodeTable_encode {m n : ℕ} (f : Fin m × Fin n → ℚ) :
    decodedTable m n (List.ofFn (f ∘ finProdFinEquiv.symm)) = f := by
  funext p
  have h : (finProdFinEquiv p).val < (List.ofFn (f ∘ finProdFinEquiv.symm)).length := by
    simpa using (finProdFinEquiv p).isLt
  unfold decodedTable
  rw [List.getElem?_eq_getElem h]
  simp only [List.getElem_ofFn, Option.getD_some, Function.comp_apply]
  change f (finProdFinEquiv.symm (finProdFinEquiv p)) = f p
  rw [Equiv.symm_apply_apply]

namespace RationalTwoWayInput

/-- The complete rational instance and requested tolerance as a binary string. -/
def binaryEncoding (I : RationalTwoWayInput) : List Bool :=
  encodeSizedNat I.k ++ encodeSizedNat I.l ++ encodeTable I.p ++
    encodeTable (fun p => I.d₁ p.1 p.2) ++ encodeTable (fun p => I.d₂ p.1 p.2) ++
    encodeRational I.D.1 ++ encodeRational I.D.2 ++ encodeRational I.tolerance

/-- Recover the functions on finite alphabets from finite decoded tables. -/
def decodeBinary (bits : List Bool) : Option (RationalTwoWayInput × List Bool) := do
  let (k, t1) ← decodeSizedNat bits
  let (l, t2) ← decodeSizedNat t1
  let (p, t3) ← decodeRationals (k * l) t2
  let (d₁, t4) ← decodeRationals (k * k) t3
  let (d₂, t5) ← decodeRationals (l * l) t4
  let (D₁, t6) ← decodeRational t5
  let (D₂, t7) ← decodeRational t6
  let (γ, tail) ← decodeRational t7
  return (⟨k, l, decodedTable k l p, fun x x' => decodedTable k k d₁ (x, x'),
    fun y y' => decodedTable l l d₂ (y, y'), (D₁, D₂), γ⟩, tail)

theorem decodeBinary_encode (I : RationalTwoWayInput) (suffix : List Bool) :
    decodeBinary (I.binaryEncoding ++ suffix) = some (I, suffix) := by
  obtain ⟨k, l, p, d₁, d₂, ⟨D₁, D₂⟩, γ⟩ := I
  simp [binaryEncoding, decodeBinary, List.append_assoc, decodeSizedNat_encode,
    decodeRationals_encodeTable, decodeRational_encode, decodeTable_encode]

theorem binaryEncoding_injective : Function.Injective RationalTwoWayInput.binaryEncoding := by
  intro a b h
  have he : some (a, ([] : List Bool)) = some (b, ([] : List Bool)) := by
    rw [← a.decodeBinary_encode [], h, b.decodeBinary_encode []]
  exact congrArg Prod.fst (Option.some.inj he)

end RationalTwoWayInput

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
