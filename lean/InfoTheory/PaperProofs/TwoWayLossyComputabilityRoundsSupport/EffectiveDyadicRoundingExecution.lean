import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRegisterRounding

/-! # Exact lower and upper dyadic endpoints from initialized rational registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding

open StateTransition Turing TimedTransducer RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev RoundingField := Field ⊕ Fin 3

abbrev input : RoundingField := .inr 0
abbrev scale : RoundingField := .inr 1
abbrev output : RoundingField := .inr 2

def scanFields (a : RoundingField ↪ R) : Field ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ h => Sum.inl.inj (a.injective h)⟩

def scaledInput (above : Bool) (p : ℕ) (q : ℚ) : ℚ :=
  if above then -((2 : ℚ) ^ p * q) else (2 : ℚ) ^ p * q

def rounded (above : Bool) (p : ℕ) (q : ℚ) : ℚ :=
  if above then upper p q else lower p q

theorem log2_endpoints (bits : ℕ) (q : ℚ) :
    (rounded false (bits + 2) ((Int.log 2 q : ℚ) +
      atanhLogLower (bits + 2) (binaryMantissa q) / (atanhLogLower (bits + 2) 2 + atanhLogTail (bits + 2) 2)),
     rounded true (bits + 2) ((Int.log 2 q : ℚ) +
      (atanhLogLower (bits + 2) (binaryMantissa q) + atanhLogTail (bits + 2) (binaryMantissa q)) /
        atanhLogLower (bits + 2) 2)) =
    (log2Lower bits q, log2Upper bits q) :=
  rfl

/-- The scale, starting span, and count are already in canonical form.
The input and output registers remain separate from the scan workspace. -/
structure Seed (a : RoundingField ↪ R) (s : RegisterState R) (q : ℚ) (p M : ℕ) : Prop where
  input_eq : s.bank (a input) = q
  scale_eq : s.bank (a scale) = (2 : ℚ) ^ p
  scan : ScanModel (scanFields a) s (s.bank (a (.inl .value))) (M + 1) (start M)
  width : Width a (2 * M + 3) s

def prepareCode (a : RoundingField ↪ R) (above : Bool) : List (Instruction R) :=
  ins a .mul scale input (.inl .value) ::
    (if above then [ins a .sub (.inl .zero) (.inl .value) (.inl .value)] else [])

def finishCode (a : RoundingField ↪ R) (above : Bool) : List (Instruction R) :=
  ins a .div (.inl .lower) scale output ::
    (if above then [ins a .sub (.inl .zero) output output] else [])

def prepared (a : RoundingField ↪ R) (above : Bool) (s : RegisterState R) : RegisterState R :=
  sequenceResult (prepareCode a above) s

def scanned (a : RoundingField ↪ R) (above : Bool) (M : ℕ) (s : RegisterState R) : RegisterState R :=
  stateAfter (scanFields a) (prepared a above s) (M + 1)

def finished (a : RoundingField ↪ R) (above : Bool) (M : ℕ) (s : RegisterState R) : RegisterState R :=
  sequenceResult (finishCode a above) (scanned a above M s)

omit [Fintype R] in
private theorem prepared_bank {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p M : ℕ}
    (h : Seed a s q p M) (above : Bool) :
    (prepared a above s).bank =
      Function.update s.bank (a (.inl .value)) (scaledInput above p q) := by
  have hz : s.bank (a (.inl .zero)) = 0 := h.scan.zero
  cases above <;> simp [prepared, prepareCode, sequenceResult_bank, ins, scaledInput, Instruction.execute,
    AtanhOperation.eval, Function.update, Function.update_idem, a.apply_eq_iff_eq, h.input_eq, h.scale_eq, hz]

omit [Fintype R] in
private theorem prepared_model {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p M : ℕ}
    (h : Seed a s q p M) (above : Bool) :
    ScanModel (scanFields a) (prepared a above s) (scaledInput above p q) (M + 1) (start M) := by
  have keep (f : Field) (hf : f ≠ .value) :
      (prepared a above s).bank (scanFields a f) = s.bank (scanFields a f) := by
    rw [prepared_bank h]
    exact Function.update_of_ne (fun he => hf (Sum.inl.inj (a.injective he))) _ _
  refine ⟨?_, (keep .lower (by decide)).trans h.scan.lower, (keep .step (by decide)).trans h.scan.step,
    (keep .counter (by decide)).trans h.scan.counter, (keep .zero (by decide)).trans h.scan.zero,
    (keep .one (by decide)).trans h.scan.one, (keep .two (by decide)).trans h.scan.two⟩
  rw [prepared_bank h]
  exact Function.update_self _ _ _

omit [Fintype R] in
private theorem prepare_fits {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p B : ℕ}
    (h : Seed a s q p (B + p + 1)) (hq : BernsteinRatHeight q B) (above : Bool) :
    Routine.validTrace (fun i v => v.next i) (Fits (2 * (B + p + 1) + 3)) (prepareCode a above) s ∧
      Width a (2 * (B + p + 1) + 3) (prepared a above s) := by
  let H := 2 * (B + p + 1) + 3
  have hMulV : AtanhOperation.mul.eval (s.bank (a scale)) (s.bank (a input)) = (2 : ℚ) ^ p * q := by
    rw [AtanhOperation.eval, h.scale_eq, h.input_eq]
  have hMul : BernsteinRatHeight (AtanhOperation.mul.eval (s.bank (a scale)) (s.bank (a input))) H := by
    rw [hMulV]
    exact (scaled_height hq p).mono (by dsimp [H]; omega)
  have hFirst := width_next h.width .mul scale input (.inl .value) hMul
  cases above
  · exact ⟨⟨hFirst.1, trivial⟩, hFirst.2⟩
  · let first := s.next (ins a .mul scale input (.inl .value))
    have hz : first.bank (a (.inl .zero)) = 0 :=
      (next_ne a .mul scale input (.inl .value) (.inl .zero) s (by decide)).trans h.scan.zero
    have hNeg : BernsteinRatHeight
        (AtanhOperation.sub.eval (first.bank (a (.inl .zero))) (first.bank (a (.inl .value)))) H := by
      simp only [AtanhOperation.eval, hz, zero_sub]
      rw [next_eq]
      exact hMul.neg
    have hSecond := width_next hFirst.2 .sub (.inl .zero) (.inl .value) (.inl .value) hNeg
    exact ⟨⟨hFirst.1, hSecond.1, trivial⟩, hSecond.2⟩

omit [Fintype R] in
private theorem finish_fits {a : RoundingField ↪ R} {s : RegisterState R} {p M : ℕ}
    (h : Width a (2 * M + 3) s) (hLower : BernsteinRatHeight (s.bank (a (.inl .lower))) M)
    (hScale : s.bank (a scale) = (2 : ℚ) ^ p) (hp : p ≤ M)
    (hz : s.bank (a (.inl .zero)) = 0) (above : Bool) :
    Routine.validTrace (fun i v => v.next i) (Fits (2 * M + 3)) (finishCode a above) s ∧
      Width a (2 * M + 3) (sequenceResult (finishCode a above) s) := by
  have hScaleHeight : BernsteinRatHeight (s.bank (a scale)) p := by
    rw [hScale]
    simpa [zpow_natCast] using binaryPower_height (p : ℤ)
  have hDiv : BernsteinRatHeight (AtanhOperation.div.eval (s.bank (a (.inl .lower))) (s.bank (a scale)))
      (2 * M + 3) := (hLower.div hScaleHeight).mono (by omega)
  have hFirst := width_next h .div (.inl .lower) scale output hDiv
  cases above
  · exact ⟨⟨hFirst.1, trivial⟩, hFirst.2⟩
  · let first := s.next (ins a .div (.inl .lower) scale output)
    have hZ : first.bank (a (.inl .zero)) = 0 :=
      (next_ne a .div (.inl .lower) scale output (.inl .zero) s (by decide)).trans hz
    have hNeg : BernsteinRatHeight (AtanhOperation.sub.eval (first.bank (a (.inl .zero))) (first.bank (a output)))
        (2 * M + 3) := by
      simp only [AtanhOperation.eval, hZ, zero_sub]
      rw [next_eq]
      exact hDiv.neg
    have hSecond := width_next hFirst.2 .sub (.inl .zero) output output hNeg
    exact ⟨⟨hFirst.1, hSecond.1, trivial⟩, hSecond.2⟩

omit [Fintype R] in
private theorem prepared_width {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p B : ℕ}
    (h : Seed a s q p (B + p + 1)) (hq : BernsteinRatHeight q B) (above : Bool) :
    Width (scanFields a) (2 * (B + p + 1) + 3) (prepared a above s) :=
  ⟨fun f => (prepare_fits h hq above).2.1 (.inl f), (prepare_fits h hq above).2.2⟩

omit [Fintype R] in
private theorem signed_height {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (above : Bool) (p : ℕ) :
    BernsteinRatHeight (scaledInput above p q) (B + p + 1) := by
  have h := (scaled_height hq p).mono (Nat.le_succ _)
  cases above
  · exact h
  · exact h.neg

omit [Fintype R] in
private theorem signed_bound {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (above : Bool) (p : ℕ) :
    |scaledInput above p q| < (2 : ℚ) ^ (B + p + 1) := by
  cases above <;> simpa [scaledInput] using scaled_strict_bound hq p

omit [Fintype R] in
private theorem scanned_extra {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p M : ℕ}
    (h : Seed a s q p M) (above : Bool) (f : Fin 3) :
    (scanned a above M s).bank (a (.inr f)) = s.bank (a (.inr f)) := by
  unfold scanned
  rw [stateAfter_preserves_other (scanFields a) _ _ (fun _ he => Sum.inr_ne_inl (a.injective he)),
    prepared_bank h, Function.update_of_ne (fun he => Sum.inr_ne_inl (a.injective he))]

omit [Fintype R] in
private theorem scanned_width {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p B : ℕ}
    (h : Seed a s q p (B + p + 1)) (hq : BernsteinRatHeight q B) (above : Bool) :
    let M := B + p + 1
    Width a (2 * M + 3) (scanned a above M s) ∧
      BernsteinRatHeight ((scanned a above M s).bank (a (.inl .lower))) M := by
  have hEnd := scanFinal_width (signed_height hq above p) le_rfl (prepared_model h above)
    (start_bracket (signed_bound hq above p)) (start_bounded _) (prepared_width h hq above)
  refine ⟨⟨?_, hEnd.1.2⟩, hEnd.2⟩
  intro f
  rcases f with f | f
  · exact hEnd.1.1 f
  · rw [scanned_extra h]
    exact h.width.1 (.inr f)

omit [Fintype R] in
private theorem scanned_zero {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p B : ℕ}
    (h : Seed a s q p (B + p + 1)) (hq : BernsteinRatHeight q B) (above : Bool) :
    (scanned a above (B + p + 1) s).bank (a (.inl .zero)) = 0 := by
  exact scanResult_zero (signed_height hq above p) le_rfl (prepared_model h above)
    (start_bracket (signed_bound hq above p)) (start_bounded _) (prepared_width h hq above)

/-- An executable lower or upper endpoint routine, using the initialized powers
and canonical rational registers supplied by the surrounding evaluator. -/
def roundingRoutine (solver : KhachiyanBinarySolver) (a : RoundingField ↪ R) (above : Bool) :
    Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (prepareCode a above)).followedBy
    ((scanRoutine solver (scanFields a)).followedBy (RationalRegisters.routine solver (finishCode a above)))

def roundingBudget (solver : KhachiyanBinarySolver) (M : ℕ) : ℕ :=
  scanBudget solver M (M + 1) + 4 * stepBudget solver (2 * M + 3) + 2

def roundingInTime (solver : KhachiyanBinarySolver) (a : RoundingField ↪ R) (above : Bool)
    {s : RegisterState R} {q : ℚ} {B p : ℕ} (hq : BernsteinRatHeight q B)
    (h : Seed a s q p (B + p + 1)) :
    (roundingRoutine solver a above).Runs (memory solver s)
      (memory solver (finished a above (B + p + 1) s)) (roundingBudget solver (B + p + 1)) := by
  let M := B + p + 1
  have hPrepare := sequenceInPolynomialTime solver (prepareCode a above) s (prepare_fits h hq above).1
  have hScan := scanInTime solver (scanFields a) (prepared a above s) (signed_height hq above p)
    le_rfl (prepared_model h above) (start_bracket (signed_bound hq above p)) (start_bounded _)
    (prepared_width h hq above)
  have hScale : (scanned a above M s).bank (a scale) = (2 : ℚ) ^ p :=
    (scanned_extra h above 1).trans h.scale_eq
  have hh := scanned_width h hq above
  have hFinish := sequenceInPolynomialTime solver (finishCode a above) (scanned a above M s)
    (finish_fits hh.1 hh.2 hScale (by omega) (scanned_zero h hq above) above).1
  have hRun := Routine.followedByInTime _ _ hPrepare (Routine.followedByInTime _ _ hScan hFinish)
  apply enlargeTime hRun
  cases above <;> simp [roundingBudget, prepareCode, finishCode] <;> omega

omit [Fintype R] in
theorem finished_width {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (hq : BernsteinRatHeight q B) (h : Seed a s q p (B + p + 1)) (above : Bool) :
    Width a (2 * (B + p + 1) + 3) (finished a above (B + p + 1) s) := by
  have hScale := (scanned_extra h above 1).trans h.scale_eq
  have hScan := scanned_width h hq above
  exact (finish_fits hScan.1 hScan.2 hScale (by omega) (scanned_zero h hq above) above).2

/-- The bounded rounding scan and its surrounding arithmetic only write these slots. -/
def roundingWrites : List RoundingField :=
  [.inl .value, .inl .lower, .inl .step, .inl .counter, .inl .candidate, .inl .difference, output]

omit [Fintype R] in
theorem finished_preserves {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {p M : ℕ}
    (h : Seed a s q p M) (above : Bool) (r : R)
    (hr : ∀ f ∈ roundingWrites, r ≠ a f) :
    (finished a above M s).bank r = s.bank r := by
  have hPrep : (prepared a above s).bank r = s.bank r := by
    rw [prepared_bank h, Function.update_of_ne (hr (.inl .value) (by decide))]
  have hDigit (v : RegisterState R) : (stepState (scanFields a) v).bank r = v.bank r := by
    let fields := scanFields a
    have miss (f : Field) (hf : (Sum.inl f : RoundingField) ∈ roundingWrites) : r ≠ fields f :=
      hr (.inl f) hf
    have hCmp : (compared fields v).bank r = v.bank r := by
      rw [compared_bank, Function.update_of_ne (miss .difference (by decide)),
        Function.update_of_ne (miss .candidate (by decide))]
    have hAccept : (accepted fields v).bank r = v.bank r := by
      unfold accepted
      split
      · rw [accept_bank, Function.update_of_ne (miss .lower (by decide)), hCmp]
      · exact hCmp
    rw [stepState, advance_bank, Function.update_of_ne (miss .counter (by decide)),
      Function.update_of_ne (miss .step (by decide)), hAccept]
  have hScan (n : ℕ) : (stateAfter (scanFields a) (prepared a above s) n).bank r = s.bank r := by
    induction n with
    | zero => exact hPrep
    | succ n ih => exact (hDigit _).trans ih
  have keep (v : RegisterState R) (op : AtanhOperation) (left right : RoundingField) :
      (v.next (ins a op left right output)).bank r = v.bank r :=
    (ins a op left right output).execute_other v.bank (hr output (by decide))
  cases above
  · exact (keep _ .div (.inl .lower) scale).trans (hScan (M + 1))
  · exact (keep _ .sub (.inl .zero) output).trans
      ((keep _ .div (.inl .lower) scale).trans (hScan (M + 1)))

omit [Fintype R] in
theorem rounded_bank (a : RoundingField ↪ R) (above : Bool)
    {s : RegisterState R} {q : ℚ} {B p : ℕ} (hq : BernsteinRatHeight q B)
    (h : Seed a s q p (B + p + 1)) :
    (finished a above (B + p + 1) s).bank (a output) = rounded above p q := by
  let M := B + p + 1
  have hFloor : (scanned a above M s).bank (a (.inl .lower)) = (⌊scaledInput above p q⌋ : ℤ) :=
    scanResult_floor (signed_height hq above p) le_rfl (prepared_model h above)
      (start_bracket (signed_bound hq above p)) (start_bounded _) (prepared_width h hq above)
  have hScale : (scanned a above M s).bank (a scale) = (2 : ℚ) ^ p :=
    (scanned_extra h above 1).trans h.scale_eq
  have hZero : (scanned a above M s).bank (a (.inl .zero)) = 0 := scanned_zero h hq above
  cases above
  · simp [finished, finishCode, sequenceResult_bank, ins, Instruction.execute, AtanhOperation.eval,
      hFloor, hScale, rounded, lower, scaledInput, M]
  · simp [finished, finishCode, sequenceResult_bank, ins, Instruction.execute, AtanhOperation.eval,
      Function.update, a.apply_eq_iff_eq, hFloor, hScale, hZero, rounded, upper, scaledInput, M,
      Int.floor_neg, neg_div]

omit [Fintype R] in
theorem rounded_output (solver : KhachiyanBinarySolver) (a : RoundingField ↪ R) (above : Bool)
    {s : RegisterState R} {q : ℚ} {B p : ℕ} (hq : BernsteinRatHeight q B)
    (h : Seed a s q p (B + p + 1)) :
    memory solver (finished a above (B + p + 1) s) (slot (a output)) =
      encodeRational (rounded above p q) := by
  rw [memory_slot, rounded_bank a above hq h]

omit [Fintype R] in
theorem finished_lower_held {a : RoundingField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (hq : BernsteinRatHeight q B) (h : Seed a s q p (B + p + 1)) (side : Bool) :
    ((finished a false (B + p + 1) s).held side).length ≤ 4 * (B + p + 1) + 7 := by
  let M := B + p + 1
  let before := scanned a false M s
  have hFloor : BernsteinRatHeight (before.bank (a (.inl .lower))) M := (scanned_width h hq false).2
  have hScale : BernsteinRatHeight (before.bank (a scale)) M := by
    change BernsteinRatHeight ((scanned a false M s).bank (a scale)) M
    rw [scanned_extra h false 1, h.scale_eq]
    have hPow : BernsteinRatHeight ((2 : ℚ) ^ p) p := by
      simpa [zpow_natCast] using binaryPower_height (p : ℤ)
    exact hPow.mono (by dsimp [M]; omega)
  cases side
  · change (encodeRational (before.bank (a (.inl .lower)))).length ≤ _
    simpa only [encodeRational_length, bernsteinRatBitLength] using hFloor.bitLength_le
  · change (encodeRational (before.bank (a scale))).length ≤ _
    simpa only [encodeRational_length, bernsteinRatBitLength] using hScale.bitLength_le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding
