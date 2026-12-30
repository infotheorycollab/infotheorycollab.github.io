import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveLP
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryAdditionWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBatchExecution

/-! # Fixed field-copy templates for rational primitive LPs -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Negate a canonical signed word. Its first numerator-length flag distinguishes zero. -/
def negateEncodedRationalWord : List Bool → List Bool
  | sign :: true :: tail => (!sign) :: true :: tail
  | word => word

def encodedRationalWordIsZero : List Bool → Bool
  | _ :: false :: _ => true
  | _ => false

private theorem encodeRational_nonzeroPrefix {q : ℚ} (hq : q ≠ 0) :
    ∃ rest, encodeRational q = decide (q.num < 0) :: true :: rest := by
  cases hl : (Computability.encodeNat q.num.natAbs).length with
  | zero =>
    have hEmpty := List.length_eq_zero_iff.mp hl
    have hValue := BinaryAddition.wordValue_encodeNat q.num.natAbs
    rw [hEmpty] at hValue
    exact (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq) hValue.symm).elim
  | succ n =>
    refine ⟨List.replicate n true ++ [false] ++ Computability.encodeNat q.num.natAbs ++
      encodeSizedNat q.den, ?_⟩
    simp only [encodeRational, encodeSizedNat, hl, List.replicate_succ, List.cons_append, List.append_assoc]

theorem encodedRationalWordIsZero_encode (q : ℚ) :
    encodedRationalWordIsZero (encodeRational q) = decide (q = 0) := by
  by_cases hq : q = 0
  · subst q
    rfl
  obtain ⟨tail, ht⟩ := encodeRational_nonzeroPrefix hq
  rw [ht]
  simp [encodedRationalWordIsZero, hq]

theorem negateEncodedRationalWord_encode (q : ℚ) :
    negateEncodedRationalWord (encodeRational q) = encodeRational (-q) := by
  by_cases hq : q = 0
  · subst q
    rfl
  have hn := Rat.num_ne_zero.mpr hq
  obtain ⟨tail, ht⟩ := encodeRational_nonzeroPrefix hq
  have hs : decide (-q.num < 0) = !(decide (q.num < 0)) := by
    by_cases h : q.num < 0
    · have h' : ¬ -q.num < 0 := by omega
      simp only [h, h', decide_true, decide_false, Bool.not_true]
    · have h' : -q.num < 0 := by omega
      simp only [h, h', decide_true, decide_false, Bool.not_false]
  have hOpposite : encodeRational (-q) = (!(decide (q.num < 0))) :: true :: tail := by
    unfold encodeRational at ht ⊢
    rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg, hs]
    exact congrArg (fun rest => (!(decide (q.num < 0))) :: rest) (List.cons.inj ht).2
  rw [ht, hOpposite]
  rfl

/-- One field of the constant LP tape. -/
inductive RationalPrimitiveField where
  | zero | one | negOne | left | negLeft | right | negRight
  deriving DecidableEq

namespace RationalPrimitiveField

def value (x y : ℚ) : RationalPrimitiveField → ℚ
  | .zero => 0
  | .one => 1
  | .negOne => -1
  | .left => x
  | .negLeft => -x
  | .right => y
  | .negRight => -y

def negate : RationalPrimitiveField → RationalPrimitiveField
  | .zero => .zero
  | .one => .negOne
  | .negOne => .one
  | .left => .negLeft
  | .negLeft => .left
  | .right => .negRight
  | .negRight => .right

@[simp] theorem value_negate (x y : ℚ) (f : RationalPrimitiveField) :
    value x y f.negate = -value x y f := by
  cases f <;> simp [value, negate]

def word (left right : List Bool) : RationalPrimitiveField → List Bool
  | .zero => encodeRational 0
  | .one => encodeRational 1
  | .negOne => encodeRational (-1)
  | .left => left
  | .negLeft => negateEncodedRationalWord left
  | .right => right
  | .negRight => negateEncodedRationalWord right

theorem word_encode (x y : ℚ) (f : RationalPrimitiveField) :
    word (encodeRational x) (encodeRational y) f = encodeRational (value x y f) := by
  cases f <;> simp [word, value, negateEncodedRationalWord_encode]

end RationalPrimitiveField

private def primitiveRelationFields (op : AtanhOperation) (rightIsZero : Bool) :
    RationalPrimitiveField × RationalPrimitiveField × RationalPrimitiveField :=
  match op with
  | .add => (.negOne, .one, .right)
  | .sub => (.negOne, .one, .negRight)
  | .mul => (.negRight, .one, .zero)
  | .div => if rightIsZero then (.zero, .one, .zero) else (.negOne, .right, .zero)

/-- The fourteen fields following the two constant dimension headers. -/
def rationalPrimitiveLPFields (op : AtanhOperation) (rightIsZero : Bool) :
    List RationalPrimitiveField :=
  let (a, b, c) := primitiveRelationFields op rightIsZero
  [.zero, .one, .one, .zero, .left, .negOne, .zero, .negLeft, a, b, c, a.negate, b.negate, c.negate]

theorem rationalPrimitiveLPFields_length (op : AtanhOperation) (rightIsZero : Bool) :
    (rationalPrimitiveLPFields op rightIsZero).length = 14 := by
  cases op <;> cases rightIsZero <;> rfl

theorem rationalPrimitiveLPFields_entries (op : AtanhOperation) (x y : ℚ) :
    (rationalPrimitiveLPFields op (decide (y = 0))).map (RationalPrimitiveField.value x y) =
      (rationalPrimitiveLP op x y).entries := by
  cases op <;> by_cases h : y = 0 <;>
    simp [rationalPrimitiveLPFields, primitiveRelationFields, RationalPrimitiveField.value,
      RationalPrimitiveField.negate, rationalPrimitiveLP, rationalPrimitiveRelation, EncodedRationalLP.entries,
      List.ofFn_succ, h]

/-- Produce an arithmetic LP tape using only the two operand words and literal fields. -/
def rationalPrimitiveLPTape (op : AtanhOperation) (left right : List Bool) : List Bool :=
  encodeSizedNat 2 ++ encodeSizedNat 4 ++
    (rationalPrimitiveLPFields op (encodedRationalWordIsZero right)).flatMap
      (RationalPrimitiveField.word left right)

theorem rationalPrimitiveLPTape_encode (op : AtanhOperation) (x y : ℚ) :
    rationalPrimitiveLPTape op (encodeRational x) (encodeRational y) = (rationalPrimitiveLP op x y).encode := by
  rw [rationalPrimitiveLPTape, encodedRationalWordIsZero_encode, EncodedRationalLP.encode]
  change _ = encodeSizedNat 2 ++ encodeSizedNat 4 ++ _
  rw [← rationalPrimitiveLPFields_entries, List.flatMap_map]
  exact congrArg (fun tape => encodeSizedNat 2 ++ encodeSizedNat 4 ++ tape)
    (List.flatMap_congr (fun f _ => RationalPrimitiveField.word_encode x y f))

private theorem RationalPrimitiveField.value_height {x y : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) (f : RationalPrimitiveField) :
    BernsteinRatHeight (f.value x y) B := by
  cases f
  · exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
  · exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  · exact BernsteinRatHeight.one.neg.mono (Nat.zero_le _)
  · exact hx
  · exact hx.neg
  · exact hy
  · exact hy.neg

private theorem field_length_le {x y : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) (f : RationalPrimitiveField) :
    (encodeRational (f.value x y)).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using (f.value_height hx hy).bitLength_le

private theorem maxBitLength_le_entries (P : EncodedRationalLP) {B : ℕ}
    (h : ∀ q ∈ P.entries, (encodeRational q).length ≤ B) : P.maxBitLength ≤ B := by
  apply P.maxBitLength_le
  · intro i j
    apply h
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    refine ⟨List.ofFn (P.coef i) ++ [P.rhs i], List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro i
    apply h
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    exact ⟨List.ofFn (P.coef i) ++ [P.rhs i], List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_append_right _ (by simp)⟩
  · intro j
    exact h _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

theorem rationalPrimitiveLP_maxBitLength_le {x y : ℚ} {B : ℕ} (op : AtanhOperation)
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    (rationalPrimitiveLP op x y).maxBitLength ≤ 4 * B + 7 := by
  apply maxBitLength_le_entries
  intro q hq
  rw [← rationalPrimitiveLPFields_entries] at hq
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hq
  exact field_length_le hx hy f

theorem rationalPrimitiveLPTape_length_le {x y : ℚ} {B : ℕ} (op : AtanhOperation)
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    (rationalPrimitiveLPTape op (encodeRational x) (encodeRational y)).length ≤ 14 + 14 * (4 * B + 7) := by
  rw [rationalPrimitiveLPTape_encode]
  let P := rationalPrimitiveLP op x y
  calc
    P.encode.length ≤ 14 + 14 * P.maxBitLength := P.encoded_length_le
    _ ≤ 14 + 14 * (4 * B + 7) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (rationalPrimitiveLP_maxBitLength_le op hx hy)) _

/-- The solver's bound for a primitive depends polynomially on the operand height. -/
def KhachiyanBinarySolver.rationalPrimitiveLP_inTime_bound (solver : KhachiyanBinarySolver)
    (op : AtanhOperation) {x y : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    Turing.TM2OutputsInTime solver.machine.tm
      ((rationalPrimitiveLPTape op (encodeRational x) (encodeRational y)).map solver.machine.inputAlphabet.symm)
      (some ((encodeRational (op.eval x y)).map solver.machine.outputAlphabet.symm))
      (solver.prefactor * (4 * B + 14) ^ solver.degree) := by
  rw [rationalPrimitiveLPTape_encode]
  apply TimedTransducer.enlargeTime (solver.rationalPrimitiveLP_inTime op x y)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
    have h := rationalPrimitiveLP_maxBitLength_le op hx hy
    omega) _)

/-- A reusable call receipt for the exact binary arithmetic operation. -/
def KhachiyanBinarySolver.rationalPrimitiveCall (solver : KhachiyanBinarySolver)
    (op : AtanhOperation) {x y : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    LPBatchMachine.Call solver.machine where
  request := rationalPrimitiveLPTape op (encodeRational x) (encodeRational y)
  reply := encodeRational (op.eval x y)
  fuel := solver.prefactor * (4 * B + 14) ^ solver.degree
  run := solver.rationalPrimitiveLP_inTime_bound op hx hy

theorem KhachiyanBinarySolver.rationalPrimitiveCall_reply_length (solver : KhachiyanBinarySolver)
    (op : AtanhOperation) {x y : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    (solver.rationalPrimitiveCall op hx hy).reply.length ≤ 4 * (B + B + 1) + 7 := by
  have h : (AtanhArithmeticStep.mk op x y).InputsFit B := ⟨hx, hy⟩
  simpa only [KhachiyanBinarySolver.rationalPrimitiveCall, AtanhArithmeticStep.value,
    encodeRational_length, bernsteinRatBitLength] using h.value.bitLength_le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
