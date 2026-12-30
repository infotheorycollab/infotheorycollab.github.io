import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinWork
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInput

/-! # Work of binary natural-number decoding -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace ArithmeticWork

/-- Read a least-significant-bit-first positive binary numeral. Each recursive
step performs a shift and, when necessary, an increment. -/
def positiveBinaryValue : List Bool → ArithmeticWork ℕ
  | [] => exact 1
  | false :: bs => binary (· * ·) (exact 2) (positiveBinaryValue bs)
  | true :: bs =>
    if bs.isEmpty then exact 1 else
      binary (· + ·) (binary (· * ·) (exact 2) (positiveBinaryValue bs)) (exact 1)

theorem positiveBinaryValue_result (bits : List Bool) :
    (positiveBinaryValue bits).result = (Computability.decodePosNum bits : ℕ) := by
  induction bits with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [positiveBinaryValue, Computability.decodePosNum, binary, exact, ih, two_mul]
    · cases l
      · rfl
      · simp [positiveBinaryValue, Computability.decodePosNum, binary, exact, ih, two_mul]

theorem positiveBinaryValue_steps (bits : List Bool) : (positiveBinaryValue bits).steps ≤ 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp only [positiveBinaryValue, binary, exact, List.length_cons]
    · omega
    · split <;> dsimp only <;> omega

/-- Decode a natural numeral using the same binary encoding as the LP and the original input. -/
def naturalBinaryValue (bits : List Bool) : ArithmeticWork ℕ :=
  if bits.isEmpty then exact 0 else positiveBinaryValue bits

theorem naturalBinaryValue_result (bits : List Bool) :
    (naturalBinaryValue bits).result = Computability.decodeNat bits := by
  cases bits <;> simp [naturalBinaryValue, Computability.decodeNat, Computability.decodeNum,
    positiveBinaryValue_result, exact]

theorem naturalBinaryValue_steps (bits : List Bool) : (naturalBinaryValue bits).steps ≤ 2 * bits.length := by
  unfold naturalBinaryValue
  split
  · exact Nat.zero_le _
  · exact positiveBinaryValue_steps bits


private def lengthPrefixWork : List Bool → ℕ → ArithmeticWork (Option (ℕ × List Bool))
  | [], _ => ⟨none, 1⟩
  | false :: tail, n => ⟨some (n, tail), 1⟩
  | true :: tail, n =>
    let t := lengthPrefixWork tail (n + 1)
    ⟨t.result, t.steps + 2⟩

private theorem lengthPrefixWork_encoded (n k : ℕ) (tail : List Bool) :
    let w := lengthPrefixWork (List.replicate n true ++ false :: tail) k
    w.result = some (k + n, tail) ∧ w.steps = 2 * n + 1 := by
  induction n generalizing k with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hv, hs⟩ := ih (k + 1)
    simp only [List.replicate_succ, List.cons_append, lengthPrefixWork, hv, hs]
    constructor
    · congr 2; omega
    · omega

/-- Read a self-delimiting natural, charging prefix and payload scans and
the shifts and additions for conversion. The trailing bits are left unconsumed. -/
def sizedNatWork (bits : List Bool) : ArithmeticWork (Option (ℕ × List Bool)) :=
  let header := lengthPrefixWork bits 0
  match header.result with
  | none => ⟨none, header.steps⟩
  | some (n, tail) =>
    let v := naturalBinaryValue (tail.take n)
    ⟨some (v.result, tail.drop n), header.steps + 2 * min n tail.length + v.steps⟩

theorem sizedNatWork_encoded (n : ℕ) (tail : List Bool) :
    let w := sizedNatWork (encodeSizedNat n ++ tail)
    w.result = some (n, tail) ∧ w.steps ≤ 3 * (encodeSizedNat n).length := by
  let payload := Computability.encodeNat n
  have hp := lengthPrefixWork_encoded payload.length 0 (payload ++ tail)
  have hpv : (lengthPrefixWork
      (List.replicate payload.length true ++ false :: (payload ++ tail)) 0).result =
      some (payload.length, payload ++ tail) := by
    simpa only [Nat.zero_add] using hp.1
  have hps := hp.2
  have henc : encodeSizedNat n = List.replicate payload.length true ++ [false] ++ payload := rfl
  have hdec : (naturalBinaryValue payload).result = n := by
    simp [payload, naturalBinaryValue_result]
  have hsteps := naturalBinaryValue_steps payload
  simp only [sizedNatWork, henc, List.append_assoc, List.cons_append, List.nil_append, hpv, hps,
    List.take_left, List.drop_left, hdec, List.length_append, List.length_replicate, List.length_cons,
]
  have hm := min_le_left payload.length (payload.length + tail.length)
  exact ⟨True.intro, by omega⟩


/-- Two length-prefixed natural reads followed by the signed rational quotient. -/
def rationalWork : List Bool → ArithmeticWork (Option (ℚ × List Bool))
  | [] => ⟨none, 1⟩
  | sign :: tail =>
    let numerator := sizedNatWork tail
    match numerator.result with
    | none => ⟨none, numerator.steps + 1⟩
    | some (n, rest) =>
      let denominator := sizedNatWork rest
      match denominator.result with
      | none => ⟨none, numerator.steps + denominator.steps + 1⟩
      | some (d, suffix) =>
        ⟨some ((if sign then -(n : ℚ) else (n : ℚ)) / (d : ℚ), suffix),
          numerator.steps + denominator.steps + 5⟩

/-- A valid rational frame is decoded exactly with a linear count of shifts,
scans, and rational arithmetic primitives. -/
theorem rationalWork_encoded (q : ℚ) (suffix : List Bool) :
    let calculation := rationalWork (encodeRational q ++ suffix)
    calculation.result = some (q, suffix) ∧ calculation.steps ≤ 3 * (encodeRational q).length + 2 := by
  obtain ⟨hn, hnsteps⟩ := sizedNatWork_encoded q.num.natAbs (encodeSizedNat q.den ++ suffix)
  obtain ⟨hd, hdsteps⟩ := sizedNatWork_encoded q.den suffix
  have hcorrect : (rationalWork (encodeRational q ++ suffix)).result = decodeRational (encodeRational q ++ suffix) := by
    simp [encodeRational, decodeRational, rationalWork, List.append_assoc, hn, hd, decodeSizedNat_encode]
  refine ⟨hcorrect.trans (decodeRational_encode q suffix), ?_⟩
  simp only [encodeRational, List.cons_append, List.append_assoc, rationalWork, hn, hd, List.length_cons,
    List.length_append]
  omega


/-- Read a known-size table from a concatenation of rational encodings. -/
def rationalListWork : ℕ → List Bool → ArithmeticWork (Option (List ℚ × List Bool))
  | 0, tape => exact (some ([], tape))
  | n + 1, tape =>
    let head := rationalWork tape
    match head.result with
    | none => ⟨none, head.steps + 1⟩
    | some (q, tail) =>
      let rest := rationalListWork n tail
      ⟨rest.result.map (fun qr => (q :: qr.1, qr.2)), head.steps + rest.steps + 1⟩

theorem rationalListWork_encoded (qs : List ℚ) (suffix : List Bool) :
    let bits := qs.flatMap encodeRational
    let work := rationalListWork qs.length (bits ++ suffix)
    work.result = some (qs, suffix) ∧ work.steps ≤ 3 * (bits.length + qs.length) := by
  induction qs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons q qs ih =>
    obtain ⟨hq, hc⟩ := rationalWork_encoded q (qs.flatMap encodeRational ++ suffix)
    obtain ⟨hr, hs⟩ := ih
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, rationalListWork, hq, hr,
      Option.map_some, List.length_append]
    exact ⟨True.intro, by omega⟩


/-- Table entries in the fixed row order used by the binary input codec. -/
def sourcePayload (I : RationalTwoWayInput) : List ℚ :=
  List.ofFn (I.p ∘ finProdFinEquiv.symm) ++
    List.ofFn ((fun z : Fin I.k × Fin I.k => I.d₁ z.1 z.2) ∘ finProdFinEquiv.symm) ++
    List.ofFn ((fun z : Fin I.l × Fin I.l => I.d₂ z.1 z.2) ∘ finProdFinEquiv.symm) ++
    [I.D.1, I.D.2, I.tolerance]

theorem sourcePayload_length (I : RationalTwoWayInput) :
    (sourcePayload I).length = I.k * I.l + I.k * I.k + I.l * I.l + 3 := by
  simp [sourcePayload, Nat.add_assoc]

theorem binaryEncoding_fields (I : RationalTwoWayInput) :
    I.binaryEncoding = encodeSizedNat I.k ++ encodeSizedNat I.l ++ (sourcePayload I).flatMap encodeRational := by
  unfold sourcePayload RationalTwoWayInput.binaryEncoding
  simp [List.flatMap_append, List.append_assoc]
  rfl

/-- Read both dimensions and then the exact number of rational entries in the
three tables, both distortion targets, and the tolerance. -/
def sourceDecodeWork (bits : List Bool) : ArithmeticWork (Option ((ℕ × ℕ × List ℚ) × List Bool)) :=
  let x := sizedNatWork bits
  match x.result with
  | none => ⟨none, x.steps + 1⟩
  | some (k, rest) =>
    let y := sizedNatWork rest
    match y.result with
    | none => ⟨none, x.steps + y.steps + 1⟩
    | some (l, data) =>
      let z := rationalListWork (k * l + k * k + l * l + 3) data
      ⟨z.result.map (fun r => ((k, l, r.1), r.2)), x.steps + y.steps + z.steps + 8⟩

theorem sourceDecodeWork_encoded (I : RationalTwoWayInput) (suffix : List Bool) :
    let work := sourceDecodeWork (I.binaryEncoding ++ suffix)
    work.result = some ((I.k, I.l, sourcePayload I), suffix) ∧
      work.steps ≤ 3 * (I.binaryEncoding.length + (sourcePayload I).length) + 8 := by
  let bits := (sourcePayload I).flatMap encodeRational
  obtain ⟨hK, hk⟩ := sizedNatWork_encoded I.k (encodeSizedNat I.l ++ bits ++ suffix)
  obtain ⟨hL, hl⟩ := sizedNatWork_encoded I.l (bits ++ suffix)
  obtain ⟨hp, hs⟩ := rationalListWork_encoded (sourcePayload I) suffix
  rw [sourcePayload_length] at hp hs
  simp only [List.append_assoc, bits] at hK hk hL hl
  simp only [binaryEncoding_fields, List.append_assoc, sourceDecodeWork, hK, hL, hp,
    Option.map_some, List.length_append]
  have hPayload := sourcePayload_length I
  exact ⟨True.intro, by omega⟩

end ArithmeticWork
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
