import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRoundingExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicPowerRegisters

/-! # Load dyadic rounding scales from the requested precision and height -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding

open StateTransition Turing TimedTransducer RationalRegisters

abbrev InputField := RoundingField ⊕ Fin 3
abbrev precisionField : InputField := .inr 0
abbrev heightField : InputField := .inr 1
abbrev spanField : InputField := .inr 2

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev roundingFields (a : InputField ↪ R) : RoundingField ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ h => Sum.inl.inj (a.injective h)⟩

private def powerField (span : Bool) : PowerRegisters.Address → InputField
  | .inl .accumulator => if span then .inl (.inl .step) else .inl scale
  | .inl .counter => .inl (.inl .counter)
  | .inl .base => .inl (.inl .two)
  | .inl .one => .inl (.inl .one)
  | .inr false => if span then spanField else precisionField
  | .inr true => .inl (.inl .zero)

abbrev powerFields (a : InputField ↪ R) (span : Bool) : PowerRegisters.Address ↪ R :=
  ⟨fun f => a (powerField span f), by
    intro f g h
    have hi := a.injective h
    cases span <;> rcases f with f | f <;> rcases g with g | g <;>
      cases f <;> cases g <;> simp_all [powerField, precisionField, spanField, scale]⟩

def spanCode (a : InputField ↪ R) : List (Instruction R) :=
  [ins a .add heightField precisionField spanField,
    ins a .add spanField (.inl (.inl .one)) spanField]

def cellCode (a : InputField ↪ R) : List (Instruction R) :=
  [ins a .sub (.inl (.inl .zero)) (.inl (.inl .step)) (.inl (.inl .lower)),
    ins a .add spanField (.inl (.inl .one)) (.inl (.inl .counter))]

def scaleReady (a : InputField ↪ R) (s : RegisterState R) (p : ℕ) : RegisterState R :=
  PowerRegisters.result (powerFields a false) s p

def exponentReady (a : InputField ↪ R) (s : RegisterState R) (p : ℕ) : RegisterState R :=
  sequenceResult (spanCode a) (scaleReady a s p)

def spanReady (a : InputField ↪ R) (s : RegisterState R) (B p : ℕ) : RegisterState R :=
  PowerRegisters.result (powerFields a true) (exponentReady a s p) (B + p + 1)

def initialized (a : InputField ↪ R) (s : RegisterState R) (B p : ℕ) : RegisterState R :=
  sequenceResult (cellCode a) (spanReady a s B p)

/-- Load the source rational, its admissible height bound, the requested
precision, and constants zero, one, and two. No dyadic powers are preloaded. -/
structure LoadedInput (a : InputField ↪ R) (s : RegisterState R) (q : ℚ) (B p : ℕ) : Prop where
  input_eq : s.bank (a (.inl input)) = q
  precision_eq : s.bank (a precisionField) = (p : ℚ)
  height_eq : s.bank (a heightField) = (B : ℚ)
  zero_eq : s.bank (a (.inl (.inl .zero))) = 0
  one_eq : s.bank (a (.inl (.inl .one))) = 1
  two_eq : s.bank (a (.inl (.inl .two))) = 2
  width : Width (Function.Embedding.refl R) (B + p + 1) s

omit [DecidableEq R] [Fintype R] in
private theorem scale_loaded {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) :
    PowerRegisters.Loaded (powerFields a false) s p :=
  ⟨h.precision_eq, h.zero_eq, h.two_eq, h.one_eq⟩

private theorem scale_other {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) (f : InputField)
    (hc : f ≠ .inl (.inl .counter)) (hs : f ≠ .inl scale) :
    (scaleReady a s p).bank (a f) = s.bank (a f) :=
  PowerRegisters.result_other (scale_loaded h) (a.injective.ne hc) (a.injective.ne hs)

private theorem exponent_front {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) :
    (exponentReady a s p).bank =
      Function.update (scaleReady a s p).bank (a spanField) ((B + p + 1 : ℕ) : ℚ) := by
  have hb := (scale_other h heightField (by decide) (by decide)).trans h.height_eq
  have hp := (scale_other h precisionField (by decide) (by decide)).trans h.precision_eq
  have ho := (scale_other h (.inl (.inl .one)) (by decide) (by decide)).trans h.one_eq
  simp only [exponentReady, sequenceResult_bank, spanCode, List.foldl_cons, List.foldl_nil, ins,
    Instruction.execute, AtanhOperation.eval, Function.update_self,
    Function.update_of_ne (a.injective.ne (by decide : (Sum.inl (Sum.inl Field.one) : InputField) ≠ spanField)),
    Function.update_idem, hb, hp, ho, Nat.cast_add, Nat.cast_one]

private theorem exponent_other {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) (f : InputField) (hf : f ≠ spanField) :
    (exponentReady a s p).bank (a f) = (scaleReady a s p).bank (a f) := by
  rw [exponent_front h, Function.update_of_ne (a.injective.ne hf)]

private theorem span_loaded {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) :
    PowerRegisters.Loaded (powerFields a true) (exponentReady a s p) (B + p + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (exponentReady a s p).bank (a spanField) = _
    rw [exponent_front h, Function.update_self]
  · exact (exponent_other h _ (by decide)).trans ((scale_other h _ (by decide) (by decide)).trans h.zero_eq)
  · exact (exponent_other h _ (by decide)).trans ((scale_other h _ (by decide) (by decide)).trans h.two_eq)
  · exact (exponent_other h _ (by decide)).trans ((scale_other h _ (by decide) (by decide)).trans h.one_eq)

private theorem span_other {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) (f : InputField)
    (hc : f ≠ .inl (.inl .counter)) (hs : f ≠ .inl (.inl .step)) :
    (spanReady a s B p).bank (a f) = (exponentReady a s p).bank (a f) :=
  PowerRegisters.result_other (span_loaded h) (a.injective.ne hc) (a.injective.ne hs)

private theorem span_setup_fits {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) :
    let M := B + p + 1
    Routine.validTrace (fun i v => v.next i) (Fits M) (spanCode a) (scaleReady a s p) ∧
      Width (Function.Embedding.refl R) M (exponentReady a s p) := by
  let M := B + p + 1
  let v := scaleReady a s p
  let w := v.next (ins a .add heightField precisionField spanField)
  have hv := PowerRegisters.result_width (scale_loaded h) (show p ≤ M by dsimp [M]; omega) h.width
  have hb : v.bank (a heightField) = (B : ℚ) := (scale_other h _ (by decide) (by decide)).trans h.height_eq
  have hp : v.bank (a precisionField) = (p : ℚ) := (scale_other h _ (by decide) (by decide)).trans h.precision_eq
  have hFirstVal : BernsteinRatHeight (AtanhOperation.add.eval (v.bank (a heightField))
      (v.bank (a precisionField))) M := by
    simp only [AtanhOperation.eval, hb, hp, ← Nat.cast_add]
    exact BernsteinRatHeight.natCast ((show B + p ≤ M by dsimp [M]; omega).trans (Nat.lt_two_pow_self (n := M)).le)
  let first := width_next hv .add (a heightField) (a precisionField) (a spanField) hFirstVal
  have hw : w.bank (a spanField) = ((B + p : ℕ) : ℚ) := by
    change (v.next (ins a .add heightField precisionField spanField)).bank (a spanField) = _
    simp only [next_eq, AtanhOperation.eval, hb, hp, Nat.cast_add]
  have ho : w.bank (a (.inl (.inl .one))) = 1 :=
    (next_ne a .add heightField precisionField spanField (.inl (.inl .one)) v (by decide)).trans
      ((scale_other h _ (by decide) (by decide)).trans h.one_eq)
  have hSecondVal : BernsteinRatHeight (AtanhOperation.add.eval (w.bank (a spanField))
      (w.bank (a (.inl (.inl .one))))) M := by
    simp only [AtanhOperation.eval, hw, ho, ← Nat.cast_succ]
    exact BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := M)).le
  let second := width_next first.2 .add (a spanField) (a (.inl (.inl .one))) (a spanField) hSecondVal
  exact ⟨⟨first.1, second.1, trivial⟩, second.2⟩

private theorem cell_setup_fits {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) :
    let M := B + p + 1
    Routine.validTrace (fun i v => v.next i) (Fits (2 * M + 3)) (cellCode a) (spanReady a s B p) ∧
      Width (Function.Embedding.refl R) (2 * M + 3) (initialized a s B p) := by
  let M := B + p + 1
  let H := 2 * M + 3
  let v := spanReady a s B p
  let w := v.next (ins a .sub (.inl (.inl .zero)) (.inl (.inl .step)) (.inl (.inl .lower)))
  have hv := PowerRegisters.result_width (span_loaded h) (le_rfl : M ≤ M) (span_setup_fits h).2
  have hwide : Width (Function.Embedding.refl R) H v :=
    ⟨fun r => (hv.1 r).mono (by dsimp [H]; omega), fun side => (hv.2 side).trans (by dsimp [H]; omega)⟩
  have hz : v.bank (a (.inl (.inl .zero))) = 0 :=
    (span_other h _ (by decide) (by decide)).trans
      ((exponent_other h _ (by decide)).trans ((scale_other h _ (by decide) (by decide)).trans h.zero_eq))
  have hPow : v.bank (a (.inl (.inl .step))) = (2 : ℚ) ^ M := PowerRegisters.result_accumulator (span_loaded h)
  have hFirstVal : BernsteinRatHeight (AtanhOperation.sub.eval (v.bank (a (.inl (.inl .zero))))
      (v.bank (a (.inl (.inl .step))))) H := by
    simp only [AtanhOperation.eval, hz, hPow, zero_sub]
    exact ((by simpa [zpow_natCast] using binaryPower_height (M : ℤ) :
      BernsteinRatHeight ((2 : ℚ) ^ M) M).neg).mono (by dsimp [H]; omega)
  let first := width_next hwide .sub (a (.inl (.inl .zero))) (a (.inl (.inl .step))) (a (.inl (.inl .lower))) hFirstVal
  have hw : w.bank (a spanField) = (M : ℚ) :=
    (next_ne a .sub (.inl (.inl .zero)) (.inl (.inl .step)) (.inl (.inl .lower)) spanField v (by decide)).trans
      ((span_other h _ (by decide) (by decide)).trans (by rw [exponent_front h, Function.update_self]))
  have ho : w.bank (a (.inl (.inl .one))) = 1 :=
    (next_ne a .sub (.inl (.inl .zero)) (.inl (.inl .step)) (.inl (.inl .lower)) (.inl (.inl .one)) v (by decide)).trans
      ((span_other h _ (by decide) (by decide)).trans
        ((exponent_other h _ (by decide)).trans ((scale_other h _ (by decide) (by decide)).trans h.one_eq)))
  have hSecondVal : BernsteinRatHeight (AtanhOperation.add.eval (w.bank (a spanField))
      (w.bank (a (.inl (.inl .one))))) H := by
    simp only [AtanhOperation.eval, hw, ho, ← Nat.cast_succ]
    exact (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := M + 1)).le).mono (by dsimp [H]; omega)
  let second := width_next first.2 .add (a spanField) (a (.inl (.inl .one))) (a (.inl (.inl .counter))) hSecondVal
  exact ⟨⟨first.1, second.1, trivial⟩, second.2⟩

/-- Compute both powers from the actual loaded exponent and height bound, then load the signed cell. -/
def initializationRoutine (solver : KhachiyanBinarySolver) (a : InputField ↪ R) : Routine (Alphabet solver R) :=
  (PowerRegisters.routine solver (powerFields a false)).followedBy
    ((RationalRegisters.routine solver (spanCode a)).followedBy
      ((PowerRegisters.routine solver (powerFields a true)).followedBy
        (RationalRegisters.routine solver (cellCode a))))

def initializationBudget (solver : KhachiyanBinarySolver) (B p : ℕ) : ℕ :=
  let M := B + p + 1
  PowerRegisters.budget solver M p +
    (2 * stepBudget solver M + 1 + (PowerRegisters.budget solver M M + (2 * stepBudget solver (2 * M + 3) + 1)))

def initializationInTime (solver : KhachiyanBinarySolver) (a : InputField ↪ R)
    {s : RegisterState R} {q : ℚ} {B p : ℕ} (h : LoadedInput a s q B p) :
    (initializationRoutine solver a).Runs (memory solver s) (memory solver (initialized a s B p))
      (initializationBudget solver B p) := by
  have hScale := PowerRegisters.inTime solver (scale_loaded h) (by omega) h.width
  have hExponent := sequenceInPolynomialTime solver (spanCode a) (scaleReady a s p) (span_setup_fits h).1
  have hSpan := PowerRegisters.inTime solver (span_loaded h) le_rfl (span_setup_fits h).2
  have hCell := sequenceInPolynomialTime solver (cellCode a) (spanReady a s B p) (cell_setup_fits h).1
  exact Routine.followedByInTime _ _ hScale (Routine.followedByInTime _ _ hExponent
    (Routine.followedByInTime _ _ hSpan hCell))

omit [Fintype R] in
private theorem cell_bank (a : InputField ↪ R) (s : RegisterState R) :
    (sequenceResult (cellCode a) s).bank =
      Function.update (Function.update s.bank (a (.inl (.inl .lower)))
        (s.bank (a (.inl (.inl .zero))) - s.bank (a (.inl (.inl .step)))))
        (a (.inl (.inl .counter))) (s.bank (a spanField) + s.bank (a (.inl (.inl .one)))) := by
  simp only [sequenceResult_bank, cellCode, List.foldl_cons, List.foldl_nil, ins, Instruction.execute,
    AtanhOperation.eval,
    Function.update_of_ne (a.injective.ne (by decide : spanField ≠ .inl (.inl .lower))),
    Function.update_of_ne (a.injective.ne (by decide :
      (Sum.inl (Sum.inl Field.one) : InputField) ≠ .inl (.inl .lower)))]

omit [Fintype R] in
private theorem cell_other (a : InputField ↪ R) (s : RegisterState R) (f : InputField)
    (hc : f ≠ .inl (.inl .counter)) (hl : f ≠ .inl (.inl .lower)) :
    (sequenceResult (cellCode a) s).bank (a f) = s.bank (a f) := by
  rw [cell_bank, Function.update_of_ne (a.injective.ne hc), Function.update_of_ne (a.injective.ne hl)]

theorem initialized_seed {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) :
    Seed (roundingFields a) (initialized a s B p) q p (B + p + 1) := by
  let M := B + p + 1
  let v := spanReady a s B p
  have kept (f : InputField) (hc : f ≠ .inl (.inl .counter)) (hs : f ≠ .inl (.inl .step))
      (he : f ≠ spanField) (hd : f ≠ .inl scale) : v.bank (a f) = s.bank (a f) :=
    (span_other h f hc hs).trans ((exponent_other h f he).trans (scale_other h f hc hd))
  have hz : v.bank (a (.inl (.inl .zero))) = 0 :=
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans h.zero_eq
  have ho : v.bank (a (.inl (.inl .one))) = 1 :=
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans h.one_eq
  have ht : v.bank (a (.inl (.inl .two))) = 2 :=
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans h.two_eq
  have hSpan : v.bank (a (.inl (.inl .step))) = (2 : ℚ) ^ M := PowerRegisters.result_accumulator (span_loaded h)
  have hCount : v.bank (a spanField) = (M : ℚ) := by
    rw [span_other h _ (by decide) (by decide), exponent_front h, Function.update_self]
  have hScale : v.bank (a (.inl scale)) = (2 : ℚ) ^ p :=
    (span_other h _ (by decide) (by decide)).trans ((exponent_other h _ (by decide)).trans
      (PowerRegisters.result_accumulator (scale_loaded h)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (cell_other a v _ (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide) (by decide)).trans h.input_eq)
  · exact (cell_other a v _ (by decide) (by decide)).trans hScale
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (sequenceResult (cellCode a) v).bank (a (.inl (.inl .lower))) = (start M : ℚ)
      rw [cell_bank, Function.update_of_ne (a.injective.ne (by decide :
        (Sum.inl (Sum.inl Field.lower) : InputField) ≠ .inl (.inl .counter))),
        Function.update_self, hz, hSpan, zero_sub, start_cast]
    · change (sequenceResult (cellCode a) v).bank (a (.inl (.inl .step))) = (2 : ℚ) ^ (M + 1) / 2
      rw [cell_other a v _ (by decide) (by decide), hSpan, pow_succ (2 : ℚ) M,
        mul_div_cancel_right₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
    · change (sequenceResult (cellCode a) v).bank (a (.inl (.inl .counter))) = ((M + 1 : ℕ) : ℚ)
      rw [cell_bank, Function.update_self, hCount, ho]
      exact (Nat.cast_succ M).symm
    · exact (cell_other a v _ (by decide) (by decide)).trans hz
    · exact (cell_other a v _ (by decide) (by decide)).trans ho
    · exact (cell_other a v _ (by decide) (by decide)).trans ht
  · exact ⟨fun f => (cell_setup_fits h).2.1 (a (.inl f)), (cell_setup_fits h).2.2⟩

/-- Workspace cells that may change when the rounding input and parameters are loaded. -/
def inputWrites : List InputField :=
  roundingWrites.map Sum.inl ++ [.inl scale, spanField]

theorem fromInput_preserves {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (h : LoadedInput a s q B p) (above : Bool) (r : R)
    (hr : ∀ f ∈ inputWrites, r ≠ a f) :
    (finished (roundingFields a) above (B + p + 1) (initialized a s B p)).bank r = s.bank r := by
  have hRound (f : RoundingField) (hf : f ∈ roundingWrites) : r ≠ a (.inl f) := by
    apply hr
    exact List.mem_append_left _ (List.mem_map_of_mem hf)
  have hScale : r ≠ a (.inl scale) := hr _ (by decide)
  have hSpan : r ≠ a spanField := hr _ (by decide)
  have hCounter : r ≠ a (.inl (.inl .counter)) := hRound _ (by decide)
  have hStep : r ≠ a (.inl (.inl .step)) := hRound _ (by decide)
  have hLower : r ≠ a (.inl (.inl .lower)) := hRound _ (by decide)
  rw [finished_preserves (initialized_seed h) above r hRound, initialized, cell_bank,
    Function.update_of_ne hCounter, Function.update_of_ne hLower]
  have hS := PowerRegisters.result_other (span_loaded h) hCounter hStep
  change (spanReady a s B p).bank r = s.bank r
  rw [show (spanReady a s B p).bank r = (exponentReady a s p).bank r from hS,
    exponent_front h, Function.update_of_ne hSpan]
  exact PowerRegisters.result_other (scale_loaded h) hCounter hScale

/-- Both endpoints leave all aimed and preserved canonical words, including
the cached operands, within the same final bank bound. -/
theorem fromInput_width {a : InputField ↪ R} {s : RegisterState R} {q : ℚ} {B p : ℕ}
    (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B p) (above : Bool) :
    Width (Function.Embedding.refl R) (2 * (B + p + 1) + 3)
      (finished (roundingFields a) above (B + p + 1) (initialized a s B p)) := by
  have hRound := finished_width hq (initialized_seed h) above
  refine ⟨fun r => ?_, hRound.2⟩
  change BernsteinRatHeight ((finished (roundingFields a) above (B + p + 1) (initialized a s B p)).bank r) _
  by_cases hr : ∃ f, r = a (.inl f)
  · obtain ⟨f, rfl⟩ := hr
    exact hRound.1 f
  · have hKeep : ∀ f ∈ roundingWrites, r ≠ roundingFields a f :=
      fun f _ he => hr ⟨f, he⟩
    rw [finished_preserves (initialized_seed h) above r hKeep]
    exact (cell_setup_fits h).2.1 r

/-- The complete rounded-endpoint program from the source rational, precision
and height words. All constructed powers come from fixed counted finite control. -/
def fromInputRoutine (solver : KhachiyanBinarySolver) (a : InputField ↪ R) (above : Bool) :
    Routine (Alphabet solver R) :=
  (initializationRoutine solver a).followedBy (roundingRoutine solver (roundingFields a) above)

def fromInputMachine (solver : KhachiyanBinarySolver) (a : InputField ↪ R) (above : Bool) : FinTM2 :=
  (fromInputRoutine solver a above).machine scratch (slot (a (.inl output)))

theorem fromInputMachine_finiteAlphabet (solver : KhachiyanBinarySolver) (a : InputField ↪ R) (above : Bool)
    (finite : ∀ k, Finite (solver.machine.tm.Γ k)) (k : (fromInputMachine solver a above).K) :
    Finite ((fromInputMachine solver a above).Γ k) :=
  sequenceMachine_finiteAlphabet solver ([] : List (Instruction R)) (a (.inl output)) finite k

def fromInputInTime (solver : KhachiyanBinarySolver) (a : InputField ↪ R) (above : Bool)
    {s : RegisterState R} {q : ℚ} {B p : ℕ} (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B p) :
    (fromInputRoutine solver a above).Runs (memory solver s)
      (memory solver (finished (roundingFields a) above (B + p + 1) (initialized a s B p)))
      (initializationBudget solver B p + roundingBudget solver (B + p + 1)) :=
  Routine.followedByInTime _ _ (initializationInTime solver a h)
    (roundingInTime solver (roundingFields a) above hq (initialized_seed h))

theorem fromInput_output (solver : KhachiyanBinarySolver) (a : InputField ↪ R) (above : Bool)
    {s : RegisterState R} {q : ℚ} {B p : ℕ} (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B p) :
    memory solver (finished (roundingFields a) above (B + p + 1) (initialized a s B p))
      (slot (a (.inl output))) = encodeRational (rounded above p q) :=
  rounded_output solver (roundingFields a) above hq (initialized_seed h)

/-- Precision zero computes the exact signed integer floor of the loaded rational. -/
def floorInTime (solver : KhachiyanBinarySolver) (a : InputField ↪ R) {s : RegisterState R}
    {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B 0) :
    (fromInputRoutine solver a false).Runs (memory solver s)
      (memory solver (finished (roundingFields a) false (B + 1) (initialized a s B 0)))
      (initializationBudget solver B 0 + roundingBudget solver (B + 1)) :=
  fromInputInTime solver a false hq h

theorem floorBank (a : InputField ↪ R) {s : RegisterState R} {q : ℚ} {B : ℕ}
    (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B 0) :
    (finished (roundingFields a) false (B + 1) (initialized a s B 0)).bank (a (.inl output)) =
      (⌊q⌋ : ℤ) := by
  change (finished (roundingFields a) false (B + 1) (initialized a s B 0)).bank (roundingFields a output) =
    (⌊q⌋ : ℤ)
  simpa only [rounded, Bool.false_eq_true, ite_false, lower, pow_zero, one_mul, div_one] using
    rounded_bank (roundingFields a) false hq (initialized_seed h)

theorem floorOutput (solver : KhachiyanBinarySolver) (a : InputField ↪ R) {s : RegisterState R}
    {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B 0) :
    memory solver (finished (roundingFields a) false (B + 1) (initialized a s B 0))
      (slot (a (.inl output))) = encodeRational (⌊q⌋ : ℤ) := by
  simpa [rounded, lower] using fromInput_output solver a false hq h

theorem floorHeld (a : InputField ↪ R) {s : RegisterState R} {q : ℚ} {B : ℕ}
    (hq : BernsteinRatHeight q B) (h : LoadedInput a s q B 0) (side : Bool) :
    ((finished (roundingFields a) false (B + 1) (initialized a s B 0)).held side).length ≤
      4 * (B + 1) + 7 :=
  finished_lower_held hq (initialized_seed h) side

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding
