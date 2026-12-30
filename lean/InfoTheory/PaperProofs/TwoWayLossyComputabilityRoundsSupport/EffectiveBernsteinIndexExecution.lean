import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRoundingInitialization
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexRegisters

/-! # Timed quotient and remainder on the canonical rational index registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinIndexExecution

open StateTransition Turing TimedTransducer RationalRegisters ArithmeticWork
open DyadicRounding hiding input output

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev IndexField := InputField ⊕ Fin 4

abbrev numerator : IndexField := .inr 0
abbrev divisor : IndexField := .inr 1
abbrev quotient : IndexField := .inr 2
abbrev remainder : IndexField := .inr 3

abbrev floorFields (a : IndexField ↪ R) : InputField ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ h => Sum.inl.inj (a.injective h)⟩

private abbrev floorInput : IndexField := .inl (.inl DyadicRounding.input)
private abbrev floorOutput : IndexField := .inl (.inl DyadicRounding.output)
private abbrev zero : IndexField := .inl (.inl (.inl .zero))
private abbrev one : IndexField := .inl (.inl (.inl .one))
private abbrev two : IndexField := .inl (.inl (.inl .two))
private abbrev precision : IndexField := .inl precisionField
private abbrev height : IndexField := .inl heightField

/-- The bound word and the constants are caller-provided. Scratch cells and
the previous quotient and remainder can contain any values of the same width. -/
structure Loaded (a : IndexField ↪ R) (s : RegisterState R) (n d B : ℕ) : Prop where
  numerator_eq : s.bank (a numerator) = (n : ℚ)
  divisor_eq : s.bank (a divisor) = (d : ℚ)
  precision_eq : s.bank (a precision) = 0
  height_eq : s.bank (a height) = (B : ℚ)
  zero_eq : s.bank (a zero) = 0
  one_eq : s.bank (a one) = 1
  two_eq : s.bank (a two) = 2
  width : Width (Function.Embedding.refl R) B s

private theorem fraction_height {n d B : ℕ} (hn : n ≤ 2 ^ B) (hd : d ≤ 2 ^ B) :
    BernsteinRatHeight ((n : ℚ) / d) B := by
  let q := (n : ℚ) / d
  by_cases h : d = 0
  · simp only [h, Nat.cast_zero, div_zero]
    exact BernsteinRatHeight.zero.mono (Nat.zero_le B)
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast h
  obtain ⟨c, heN, heD⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (n : ℤ) hd'
  change (n : ℤ) = c * q.num at heN
  change (d : ℤ) = c * q.den at heD
  have hc : 0 < c.natAbs := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [Int.natAbs_eq_zero.mp hz, zero_mul] at heD
    exact hd' heD
  have hn' : n = c.natAbs * q.num.natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs heN
  have hd' : d = c.natAbs * q.den := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs heD
  constructor
  · exact (Nat.le_mul_of_pos_left _ hc).trans (hn'.ge.trans hn)
  · exact (Nat.le_mul_of_pos_left _ hc).trans (hd'.ge.trans hd)

omit [DecidableEq R] [Fintype R] in
private theorem numerator_bound {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : n ≤ 2 ^ B := by
  have hh := h.width.1 (a numerator)
  change BernsteinRatHeight (s.bank (a numerator)) B at hh
  rw [h.numerator_eq] at hh
  simpa using hh.1

omit [DecidableEq R] [Fintype R] in
private theorem ratio_height {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : BernsteinRatHeight ((n : ℚ) / d) B := by
  have hh := h.width.1 (a divisor)
  change BernsteinRatHeight (s.bank (a divisor)) B at hh
  rw [h.divisor_eq] at hh
  exact fraction_height (numerator_bound h) (by simpa using hh.1)

private def divide (a : IndexField ↪ R) : Instruction R :=
  ins a .div numerator divisor floorInput

def prepared (a : IndexField ↪ R) (s : RegisterState R) : RegisterState R :=
  s.next (divide a)

def scanned (a : IndexField ↪ R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  finished (roundingFields (floorFields a)) false (B + 1) (initialized (floorFields a) (prepared a s) B 0)

omit [Fintype R] in
private theorem divide_fits {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ} (h : Loaded a s n d B) :
    Fits B (divide a) s ∧ Width (Function.Embedding.refl R) B (prepared a s) :=
  width_next h.width .div (a numerator) (a divisor) (a floorInput) (by
    simpa only [Function.Embedding.refl_apply, AtanhOperation.eval, h.numerator_eq, h.divisor_eq] using ratio_height h)

omit [Fintype R] in
private theorem prepared_loaded {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : LoadedInput (floorFields a) (prepared a s) ((n : ℚ) / d) B 0 := by
  have keep (f : IndexField) (hf : f ≠ floorInput) :
      (prepared a s).bank (a f) = s.bank (a f) :=
    next_ne a .div numerator divisor floorInput f s hf
  have hWidth := (divide_fits h).2
  refine ⟨?_, ?_, (keep height (by decide)).trans h.height_eq, (keep zero (by decide)).trans h.zero_eq,
    (keep one (by decide)).trans h.one_eq, (keep two (by decide)).trans h.two_eq,
    ⟨fun r => (hWidth.1 r).mono (Nat.le_succ B), fun side => (hWidth.2 side).trans (by omega)⟩⟩
  · change (prepared a s).bank (a floorInput) = _
    rw [show (prepared a s).bank (a floorInput) = _ from next_eq a .div numerator divisor floorInput s]
    change s.bank (a numerator) / s.bank (a divisor) = _
    rw [h.numerator_eq, h.divisor_eq]
  · change (prepared a s).bank (a precision) = (0 : ℕ)
    exact (keep precision (by decide)).trans h.precision_eq

def resetFields : List IndexField :=
  floorInput :: inputWrites.map Sum.inl

theorem scanned_preserves {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) (r : R) (hr : ∀ f ∈ resetFields, r ≠ a f) :
    (scanned a s B).bank r = s.bank r := by
  have hp := prepared_loaded h
  have hRounded := fromInput_preserves hp false r (fun f hf =>
    hr (.inl f) (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))
  have hd : r ≠ a floorInput := hr _ (List.mem_cons_self)
  change (scanned a s B).bank r = s.bank r
  rw [show (scanned a s B).bank r = (prepared a s).bank r from hRounded]
  exact (divide a).execute_other s.bank hd

private theorem scanned_keep {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) (f : IndexField) (hf : f ∉ resetFields) :
    (scanned a s B).bank (a f) = s.bank (a f) :=
  scanned_preserves h (a f) (fun _ hg he => hf ((a.injective he).symm ▸ hg))

theorem scanned_quotient {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ} (h : Loaded a s n d B) :
    (scanned a s B).bank (a floorOutput) = (n / d : ℕ) := by
  have ht := floorBank (floorFields a) (ratio_height h) (prepared_loaded h)
  exact ht.trans (registerQuotient_nat n d)

def finishCode (a : IndexField ↪ R) : List (Instruction R) :=
  [ins a .add floorOutput zero quotient,
    ins a .mul divisor quotient remainder,
    ins a .sub numerator remainder remainder]

def resetCode (a : IndexField ↪ R) : List (Instruction R) :=
  resetFields.map (ins a .add zero zero)

def committed (a : IndexField ↪ R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  sequenceResult (finishCode a) (scanned a s B)

def result (a : IndexField ↪ R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  sequenceResult (resetCode a) (committed a s B)

omit [Fintype R] in
private theorem sequence_preserves (code : List (Instruction R)) (s : RegisterState R) (r : R)
    (hr : ∀ i ∈ code, r ≠ i.destination) : (sequenceResult code s).bank r = s.bank r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    exact (ih (s.next i) (fun j hj => hr j (List.mem_cons_of_mem _ hj))).trans
      (i.execute_other s.bank (hr i List.mem_cons_self))

private theorem committed_model {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) :
    let H := 2 * (B + 1) + 3
    let v := scanned a s B
    let w := committed a s B
    Routine.validTrace (fun i state => state.next i) (Fits H) (finishCode a) v ∧
      Width (Function.Embedding.refl R) H w ∧
      w.bank (a quotient) = (n / d : ℕ) ∧ w.bank (a remainder) = (n % d : ℕ) ∧
      ∀ side, (w.held side).length ≤ 4 * B + 7 := by
  let H := 2 * (B + 1) + 3
  let v := scanned a s B
  let t := v.next (ins a .add floorOutput zero quotient)
  let u := t.next (ins a .mul divisor quotient remainder)
  let w := u.next (ins a .sub numerator remainder remainder)
  have hv : Width (Function.Embedding.refl R) H v :=
    fromInput_width (ratio_height h) (prepared_loaded h) false
  have hN := numerator_bound h
  have hFloor : v.bank (a floorOutput) = (n / d : ℕ) := scanned_quotient h
  have hZero : v.bank (a zero) = 0 :=
    (scanned_keep h zero (by decide)).trans h.zero_eq
  have hDivisor : v.bank (a divisor) = (d : ℚ) :=
    (scanned_keep h divisor (by decide)).trans h.divisor_eq
  have hNumerator : v.bank (a numerator) = (n : ℚ) :=
    (scanned_keep h numerator (by decide)).trans h.numerator_eq
  have hQuotient : t.bank (a quotient) = (n / d : ℕ) := by
    change (v.next (ins a .add floorOutput zero quotient)).bank (a quotient) = _
    rw [next_eq]
    change v.bank (a floorOutput) + v.bank (a zero) = _
    rw [hFloor, hZero, add_zero]
  have hFirst := width_next hv .add (a floorOutput) (a zero) (a quotient)
    (show BernsteinRatHeight (AtanhOperation.add.eval (v.bank (a floorOutput)) (v.bank (a zero))) H by
      change BernsteinRatHeight (v.bank (a floorOutput) + v.bank (a zero)) H
      rw [hFloor, hZero, add_zero]
      exact (BernsteinRatHeight.natCast ((Nat.div_le_self n d).trans hN)).mono (by dsimp [H]; omega))
  have hProduct : t.bank (a divisor) * t.bank (a quotient) = (↑(d * (n / d)) : ℚ) := by
    rw [(next_ne a .add floorOutput zero quotient divisor v (by decide)).trans hDivisor,
      hQuotient, Nat.cast_mul]
  have hProductHeight : BernsteinRatHeight (↑(d * (n / d)) : ℚ) B :=
    BernsteinRatHeight.natCast ((by simpa only [Nat.mul_comm d] using Nat.div_mul_le_self n d :
      d * (n / d) ≤ n).trans hN)
  have hSecond := width_next hFirst.2 .mul (a divisor) (a quotient) (a remainder)
    (show BernsteinRatHeight (AtanhOperation.mul.eval (t.bank (a divisor)) (t.bank (a quotient))) H by
      change BernsteinRatHeight (t.bank (a divisor) * t.bank (a quotient)) H
      rw [hProduct]
      exact hProductHeight.mono (by dsimp [H]; omega))
  have huN : u.bank (a numerator) = (n : ℚ) :=
    (next_ne a .mul divisor quotient remainder numerator t (by decide)).trans
      ((next_ne a .add floorOutput zero quotient numerator v (by decide)).trans hNumerator)
  have huR : u.bank (a remainder) = (↑(d * (n / d)) : ℚ) := by
    change (t.next (ins a .mul divisor quotient remainder)).bank (a remainder) = _
    rw [next_eq]
    exact hProduct
  have hRem : AtanhOperation.sub.eval (u.bank (a numerator)) (u.bank (a remainder)) = (n % d : ℕ) := by
    change u.bank (a numerator) - u.bank (a remainder) = _
    rw [huN, huR, Nat.cast_mul, ← registerQuotient_nat n d]
    exact registerRemainder_nat n d
  have hThird := width_next hSecond.2 .sub (a numerator) (a remainder) (a remainder)
    (show BernsteinRatHeight (AtanhOperation.sub.eval (u.bank (a numerator)) (u.bank (a remainder))) H by
      rw [hRem]
      exact (BernsteinRatHeight.natCast ((Nat.mod_le n d).trans hN)).mono (by dsimp [H]; omega))
  have hQ : w.bank (a quotient) = (n / d : ℕ) :=
    (next_ne a .sub numerator remainder remainder quotient u (by decide)).trans
      ((next_ne a .mul divisor quotient remainder quotient t (by decide)).trans hQuotient)
  have hR : w.bank (a remainder) = (n % d : ℕ) := (next_eq a .sub numerator remainder remainder u).trans hRem
  refine ⟨⟨hFirst.1, hSecond.1, hThird.1, trivial⟩, hThird.2, hQ, hR, ?_⟩
  intro side
  cases side
  · change (encodeRational (u.bank (a numerator))).length ≤ _
    rw [huN, encodeRational_length, ← bernsteinRatBitLength]
    exact (BernsteinRatHeight.natCast hN).bitLength_le
  · change (encodeRational (u.bank (a remainder))).length ≤ _
    rw [huR, encodeRational_length, ← bernsteinRatBitLength]
    exact hProductHeight.bitLength_le

omit [Fintype R] in
private theorem committed_preserves (a : IndexField ↪ R) (s : RegisterState R) (B : ℕ) (r : R)
    (hq : r ≠ a quotient) (hr : r ≠ a remainder) :
    (committed a s B).bank r = (scanned a s B).bank r := by
  apply sequence_preserves
  intro i hi
  simp only [finishCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact hq
  · exact hr
  · exact hr

omit [Fintype R] in
private theorem reset_model (a : IndexField ↪ R) (fields : List IndexField) (s : RegisterState R)
    {B H : ℕ} (hw : Width (Function.Embedding.refl R) H s) (hz : s.bank (a zero) = 0)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) (hkeep : zero ∉ fields) :
    let code := fields.map (ins a .add zero zero)
    let w := sequenceResult code s
    Routine.validTrace (fun i state => state.next i) (Fits H) code s ∧
      (∀ r : R, w.bank r = if r ∈ fields.map a then 0 else s.bank r) ∧
      ∀ side, (w.held side).length ≤ 4 * B + 7 := by
  induction fields generalizing s with
  | nil =>
    simp only [List.map_nil, Routine.validTrace, List.not_mem_nil, ite_false, true_and]
    exact ⟨fun _ => rfl, hHeld⟩
  | cons f fields ih =>
    let t := s.next (ins a .add zero zero f)
    have he : AtanhOperation.add.eval (s.bank (a zero)) (s.bank (a zero)) = 0 := by
      simp [AtanhOperation.eval, hz]
    have hStep := width_next hw .add (a zero) (a zero) (a f) (by
      rw [Function.Embedding.refl_apply, he]
      exact BernsteinRatHeight.zero.mono (Nat.zero_le H))
    have htz : t.bank (a zero) = 0 :=
      (next_ne a .add zero zero f zero s (fun heq => hkeep (heq.symm ▸ List.mem_cons_self))).trans hz
    have htBank : t.bank = Function.update s.bank (a f) 0 := by
      change Function.update s.bank (a f) (AtanhOperation.add.eval (s.bank (a zero)) (s.bank (a zero))) = _
      rw [he]
    have htHeld (side : Bool) : (t.held side).length ≤ 4 * B + 7 := by
      have hh : (encodeRational (s.bank (a zero))).length ≤ 4 * B + 7 := by
        rw [hz, encodeRational_length, ← bernsteinRatBitLength]
        exact (BernsteinRatHeight.zero.mono (Nat.zero_le B)).bitLength_le
      cases side <;> exact hh
    obtain ⟨hvalid, hbank, hheld⟩ := ih t hStep.2 htz htHeld (fun hf => hkeep (List.mem_cons_of_mem _ hf))
    refine ⟨⟨hStep.1, hvalid⟩, fun r => ?_, hheld⟩
    change (sequenceResult (fields.map (ins a .add zero zero)) t).bank r = _
    rw [hbank r, htBank]
    by_cases hr : r ∈ fields.map a
    · simp [hr]
    · by_cases heq : r = a f
      · simp [heq]
      · simp [hr, heq]

private theorem result_model {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) :
    Routine.validTrace (fun i state => state.next i) (Fits (2 * (B + 1) + 3)) (resetCode a) (committed a s B) ∧
      (∀ r : R, (result a s B).bank r = if r ∈ resetFields.map a then 0 else (committed a s B).bank r) ∧
      ∀ side, ((result a s B).held side).length ≤ 4 * B + 7 := by
  have hc := committed_model h
  have hZ := (committed_preserves a s B (a zero)
    (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans
    ((scanned_keep h zero (by decide)).trans h.zero_eq)
  exact reset_model a resetFields (committed a s B) hc.2.1 hZ hc.2.2.2.2 (by decide)

omit [DecidableEq R] [Fintype R] in
private theorem miss_of_address {a : IndexField ↪ R} {f : IndexField} (hf : f ∉ resetFields) :
    a f ∉ resetFields.map a := by
  rintro h
  obtain ⟨g, hg, he⟩ := List.mem_map.mp h
  exact hf ((a.injective he) ▸ hg)

theorem result_quotient {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : (result a s B).bank (a quotient) = (n / d : ℕ) := by
  rw [(result_model h).2.1, ite_eq_right (miss_of_address (by decide))]
  exact (committed_model h).2.2.1

theorem result_remainder {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : (result a s B).bank (a remainder) = (n % d : ℕ) := by
  rw [(result_model h).2.1, ite_eq_right (miss_of_address (by decide))]
  exact (committed_model h).2.2.2.1

theorem result_preserves {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) (r : R)
    (hr : ∀ f ∈ resetFields, r ≠ a f) (hq : r ≠ a quotient) (hrem : r ≠ a remainder) :
    (result a s B).bank r = s.bank r := by
  have hMiss : r ∉ resetFields.map a := by
    rintro hr'
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hr'
    exact hr f hf he.symm
  rw [(result_model h).2.1, ite_eq_right hMiss, committed_preserves a s B r hq hrem]
  exact scanned_preserves h r hr

theorem result_preservesOutside {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) (r : R) (hr : ∀ f, r ≠ a f) :
    (result a s B).bank r = s.bank r :=
  result_preserves h r (fun f _ => hr f) (hr quotient) (hr remainder)

theorem result_width {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : Width (Function.Embedding.refl R) B (result a s B) := by
  refine ⟨fun r => ?_, (result_model h).2.2⟩
  change BernsteinRatHeight ((result a s B).bank r) B
  by_cases hScratch : r ∈ resetFields.map a
  · rw [(result_model h).2.1, ite_eq_left hScratch]
    exact BernsteinRatHeight.zero.mono (Nat.zero_le B)
  · by_cases hq : r = a quotient
    · subst r
      rw [result_quotient h]
      exact BernsteinRatHeight.natCast ((Nat.div_le_self n d).trans (numerator_bound h))
    · by_cases hr : r = a remainder
      · subst r
        rw [result_remainder h]
        exact BernsteinRatHeight.natCast ((Nat.mod_le n d).trans (numerator_bound h))
      · rw [result_preserves h r (fun f hf he => hScratch (List.mem_map.mpr ⟨f, hf, he.symm⟩)) hq hr]
        exact h.width.1 r

theorem result_numerator {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : (result a s B).bank (a numerator) = (n : ℚ) :=
  (result_preserves h (a numerator) (fun _ hf he => (by decide : numerator ∉ resetFields)
    ((a.injective he).symm ▸ hf)) (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans h.numerator_eq

theorem result_divisor {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) : (result a s B).bank (a divisor) = (d : ℚ) :=
  (result_preserves h (a divisor) (fun _ hf he => (by decide : divisor ∉ resetFields)
    ((a.injective he).symm ▸ hf)) (a.injective.ne (by decide)) (a.injective.ne (by decide))).trans h.divisor_eq

theorem result_words (solver : KhachiyanBinarySolver) {a : IndexField ↪ R} {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) :
    memory solver (result a s B) (slot (a quotient)) = encodeRational (registerQuotient (n : ℚ) (d : ℚ)) ∧
      memory solver (result a s B) (slot (a remainder)) = encodeRational (registerRemainder (n : ℚ) (d : ℚ)) := by
  simp only [memory_slot, result_quotient h, result_remainder h, registerQuotient_nat, registerRemainder_nat,
    and_self]

def routine (solver : KhachiyanBinarySolver) (a : IndexField ↪ R) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver [divide a]).followedBy
    ((fromInputRoutine solver (floorFields a) false).followedBy
      ((RationalRegisters.routine solver (finishCode a)).followedBy
        (RationalRegisters.routine solver (resetCode a))))

def budget (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  (stepBudget solver B + 1) +
    ((initializationBudget solver B 0 + roundingBudget solver (B + 1)) +
      ((3 * stepBudget solver (2 * (B + 1) + 3) + 1) +
        (resetFields.length * stepBudget solver (2 * (B + 1) + 3) + 1)))

/-- Every stage runs on the same finite tapes, including the complete division
and signed-floor subroutines. Clearing the used workspace gives the caller the
original height bound for the next index operation. -/
def inTime (solver : KhachiyanBinarySolver) (a : IndexField ↪ R) {s : RegisterState R} {n d B : ℕ}
    (h : Loaded a s n d B) :
    (routine solver a).Runs (memory solver s) (memory solver (result a s B)) (budget solver B) := by
  have hDivide := sequenceInPolynomialTime solver [divide a] s ⟨(divide_fits h).1, trivial⟩
  have hFloor := floorInTime solver (floorFields a) (ratio_height h) (prepared_loaded h)
  have hFinish := sequenceInPolynomialTime solver (finishCode a) (scanned a s B) (committed_model h).1
  have hReset := sequenceInPolynomialTime solver (resetCode a) (committed a s B) (result_model h).1
  have hRun := Routine.followedByInTime _ _ hDivide
    (Routine.followedByInTime _ _ hFloor (Routine.followedByInTime _ _ hFinish hReset))
  simpa only [routine, result, finishCode, resetCode, List.length_cons, List.length_nil, List.length_map, Nat.zero_add,
    Nat.reduceAdd, Nat.one_mul, budget] using hRun

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinIndexExecution
