import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupLayout

/-! # Build the physical entropy mass-height word from the original width and actual grid denominator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup

open BernsteinFieldBank (Persistent)
open BernsteinTerminal (terminalSlot)
open ReducerEntropyLayout (constant)

variable {k l : ℕ} {R : Type}

abbrev coreWord (e : Bank k l ↪ R) (f : Persistent) : R := e (.inl (.inl (.persistent f)))

private def seedLiterals (e : Bank k l ↪ R) : List (Instruction R) :=
  [⟨.add, coreWord e .zero, coreWord e .zero, entropyWord e 0⟩,
   ⟨.add, coreWord e .one, coreWord e .zero, entropyWord e 1⟩,
   ⟨.add, coreWord e .two, coreWord e .zero, entropyWord e 2⟩,
   ⟨.add, coreWord e .one, coreWord e .zero, entropyWord e 3⟩,
   ⟨.add, coreWord e .two, coreWord e .two, precision e .four⟩,
   ⟨.add, precision e .four, coreWord e .one, precision e .five⟩,
   ⟨.add, precision e .four, coreWord e .eight, precision e .twelve⟩,
   ⟨.mul, coreWord e .eight, coreWord e .eight, precision e .sixtyFour⟩,
   ⟨.add, coreWord e .one, coreWord e .zero, workSlot e .size⟩]

private def increaseSize (e : Bank k l ↪ R) : Instruction R :=
  ⟨.add, workSlot e .size, coreWord e .one, workSlot e .size⟩

private def heightCode (e : Bank k l ↪ R) : List (Instruction R) :=
  [⟨.add, workSlot e .size, coreWord e .one, workSlot e .factor⟩,
   ⟨.mul, coreWord e .two, coreWord e .grid, workSlot e .work⟩,
   ⟨.add, workSlot e .work, coreWord e .one, workSlot e .work⟩,
   ⟨.mul, workSlot e .work, workSlot e .factor, workSlot e .work⟩,
   ⟨.add, workSlot e .work, sourceHeight e, workSlot e .work⟩,
   ⟨.add, workSlot e .work, coreWord e .one, workSlot e .work⟩,
   ⟨.mul, workSlot e .work, workSlot e .size, workSlot e .work⟩,
   ⟨.add, workSlot e .work, sourceHeight e, workSlot e .work⟩,
   ⟨.add, workSlot e .work, coreWord e .eight, precision e .massHeight⟩]

def prepareCode (e : Bank k l ↪ R) : List (Instruction R) :=
  seedLiterals e ++ (List.replicate (k + l) (increaseSize e) ++ heightCode e)

def arithmeticWrites (e : Bank k l ↪ R) : List R :=
  [entropyWord e 0, entropyWord e 1, entropyWord e 2, entropyWord e 3,
    precision e .four, precision e .five, precision e .twelve, precision e .sixtyFour,
    workSlot e .size, workSlot e .factor, workSlot e .work, precision e .massHeight]

variable [DecidableEq R]

def prepared (e : Bank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (prepareCode e) s

omit [DecidableEq R] in
private theorem allWrites (e : Bank k l ↪ R) {i : Instruction R} (h : i ∈ prepareCode e) :
    i.destination ∈ arithmeticWrites e := by
  rcases List.mem_append.mp h with h | h
  · simp only [seedLiterals, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [arithmeticWrites]
  · rcases List.mem_append.mp h with h | h
    · rw [List.eq_of_mem_replicate h]
      simp [increaseSize, arithmeticWrites]
    · simp only [heightCode, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [arithmeticWrites]

theorem prepared_other (e : Bank k l ↪ R) (s : RegisterState R) {r : R} (h : r ∉ arithmeticWrites e) :
    (prepared e s).bank r = s.bank r := by
  apply sequenceResult_other
  intro i hi hEq
  exact h (hEq.symm ▸ allWrites e hi)

private def sizeState (e : Bank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (List.replicate (k + l) (increaseSize e)) (sequenceResult (seedLiterals e) s)

private theorem size_at (e : Bank k l ↪ R) (s : RegisterState R) (n : ℕ) :
    (sequenceResult (List.replicate n (increaseSize e)) s).bank (workSlot e .size) =
      s.bank (workSlot e .size) + (n : ℚ) * s.bank (coreWord e .one) := by
  induction n generalizing s with
  | zero => simp [sequenceResult]
  | succ n ih =>
    rw [List.replicate_succ]
    change (sequenceResult (List.replicate n (increaseSize e)) (s.next (increaseSize e))).bank _ = _
    rw [ih]
    have different : coreWord e .one ≠ workSlot e .size := by
      intro h
      have eq := e.injective h
      cases eq
    have size_eq : (s.next (increaseSize e)).bank (workSlot e .size) =
        s.bank (workSlot e .size) + s.bank (coreWord e .one) :=
      (increaseSize e).execute_destination s.bank
    have one_eq : (s.next (increaseSize e)).bank (coreWord e .one) = s.bank (coreWord e .one) :=
      (increaseSize e).execute_other s.bank different
    rw [size_eq, one_eq, Nat.cast_succ]
    ring

private theorem size_header_other (e : Bank k l ↪ R) (s : RegisterState R) (r : R)
    (h : r ≠ workSlot e .size) :
    (sizeState e s).bank r = (sequenceResult (seedLiterals e) s).bank r := by
  unfold sizeState
  apply sequenceResult_other
  intro i hi
  rw [List.eq_of_mem_replicate hi]
  exact h

private theorem seedLiterals_core (e : Bank k l ↪ R) (s : RegisterState R)
    (r : BernsteinFieldBank.Register k l) :
    (sequenceResult (seedLiterals e) s).bank (getCore e r) = s.bank (getCore e r) := by
  apply sequenceResult_other
  intro i hi
  simp only [seedLiterals, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro h <;> have eq := e.injective h <;> cases eq

private theorem size_header_core (e : Bank k l ↪ R) (s : RegisterState R)
    (r : BernsteinFieldBank.Register k l) : (sizeState e s).bank (getCore e r) = s.bank (getCore e r) :=
  (size_header_other e s (getCore e r) (by intro h; have eq := e.injective h; cases eq)).trans
    (seedLiterals_core e s r)

private theorem size_header_source (e : Bank k l ↪ R) (s : RegisterState R) :
    (sizeState e s).bank (sourceHeight e) = s.bank (sourceHeight e) := by
  rw [size_header_other e s _ (by intro h; have eq := e.injective h; cases eq)]
  apply sequenceResult_other
  intro i hi
  simp only [seedLiterals, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro h <;> have eq := e.injective h <;> cases eq

private theorem size_exact (e : Bank k l ↪ R) (s : RegisterState R)
    (hz : s.bank (coreWord e .zero) = 0) (ho : s.bank (coreWord e .one) = 1) :
    (sizeState e s).bank (workSlot e .size) = ((k + l + 1 : ℕ) : ℚ) := by
  unfold sizeState
  have oneSeed : (sequenceResult (seedLiterals e) s).bank (coreWord e .one) =
      s.bank (coreWord e .one) := seedLiterals_core e s (.persistent .one)
  rw [size_at, oneSeed]
  have sizeSeed : (sequenceResult (seedLiterals e) s).bank (workSlot e .size) = 1 := by
    simp only [coreWord] at ho hz
    simp [seedLiterals, sequenceResult_bank, Instruction.execute, Function.update, AtanhOperation.eval,
      e.apply_eq_iff_eq, ho, hz, workSlot, coreWord, entropyWord, terminalSlot, constant, precisionAddress]
  rw [sizeSeed, ho, mul_one]
  push_cast
  ring

private theorem height_fromHeader (e : Bank k l ↪ R) (s : RegisterState R) (N Q : ℕ)
    (size : s.bank (workSlot e .size) = ((k + l + 1 : ℕ) : ℚ))
    (ho : s.bank (coreWord e .one) = 1) (ht : s.bank (coreWord e .two) = 2)
    (he : s.bank (coreWord e .eight) = 8) (hG : s.bank (coreWord e .grid) = (N : ℚ))
    (hQ : s.bank (sourceHeight e) = (Q : ℚ)) :
    (sequenceResult (heightCode e) s).bank (precision e .massHeight) = (massHeight k l Q N : ℚ) := by
  simp only [coreWord] at ho ht he hG
  simp only [workSlot] at size
  simp only [sourceHeight] at hQ
  simp [heightCode, sequenceResult_bank, Instruction.execute, Function.update, AtanhOperation.eval,
    e.apply_eq_iff_eq, size, ho, ht, he, hG, hQ, workSlot, sourceHeight, coreWord, precisionAddress,
    massHeight, BernsteinTerminalEntropy.massWidth]
  ring

private theorem prepared_split (e : Bank k l ↪ R) (s : RegisterState R) :
    prepared e s = sequenceResult (heightCode e) (sizeState e s) := by
  unfold prepared prepareCode sizeState sequenceResult
  simp only [List.foldl_append]

private theorem heightCode_other (e : Bank k l ↪ R) (s : RegisterState R) (r : R)
    (hFactor : r ≠ workSlot e .factor) (hWork : r ≠ workSlot e .work)
    (hHeight : r ≠ precision e .massHeight) :
    (sequenceResult (heightCode e) s).bank r = s.bank r := by
  apply sequenceResult_other
  intro i hi
  simp only [heightCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hFactor | exact hWork | exact hHeight

structure LiteralWords (e : Bank k l ↪ R) (s : RegisterState R) : Prop where
  zero : s.bank (entropyWord e 0) = 0
  one : s.bank (entropyWord e 1) = 1
  two : s.bank (entropyWord e 2) = 2
  scale : s.bank (entropyWord e 3) = 1
  four : s.bank (precision e .four) = 4
  five : s.bank (precision e .five) = 5
  twelve : s.bank (precision e .twelve) = 12
  sixtyFour : s.bank (precision e .sixtyFour) = 64

theorem prepared_literals (e : Bank k l ↪ R) (s : RegisterState R)
    (hz : s.bank (coreWord e .zero) = 0) (ho : s.bank (coreWord e .one) = 1)
    (ht : s.bank (coreWord e .two) = 2) (he : s.bank (coreWord e .eight) = 8) :
    LiteralWords e (prepared e s) := by
  have hLit : LiteralWords e (sequenceResult (seedLiterals e) s) := by
    simp only [coreWord] at ho hz ht he
    constructor <;>
      norm_num [seedLiterals, sequenceResult_bank, Instruction.execute, Function.update, AtanhOperation.eval,
        e.apply_eq_iff_eq, ho, hz, ht, he, workSlot, coreWord, entropyWord, terminalSlot, constant, precisionAddress]
  rw [prepared_split]
  have keep (r : R) (hs : r ≠ workSlot e .size) (hf : r ≠ workSlot e .factor) (hw : r ≠ workSlot e .work)
      (hh : r ≠ precision e .massHeight) :
      (sequenceResult (heightCode e) (sizeState e s)).bank r = (sequenceResult (seedLiterals e) s).bank r :=
    (heightCode_other e (sizeState e s) r hf hw hh).trans (size_header_other e s r hs)
  refine ⟨(keep _ ?_ ?_ ?_ ?_).trans hLit.zero, (keep _ ?_ ?_ ?_ ?_).trans hLit.one,
    (keep _ ?_ ?_ ?_ ?_).trans hLit.two, (keep _ ?_ ?_ ?_ ?_).trans hLit.scale,
    (keep _ ?_ ?_ ?_ ?_).trans hLit.four, (keep _ ?_ ?_ ?_ ?_).trans hLit.five,
    (keep _ ?_ ?_ ?_ ?_).trans hLit.twelve, (keep _ ?_ ?_ ?_ ?_).trans hLit.sixtyFour⟩
  all_goals (intro h; have eq := e.injective h; cases eq)

theorem prepared_mass (e : Bank k l ↪ R) (s : RegisterState R) (N Q : ℕ)
    (hz : s.bank (coreWord e .zero) = 0) (ho : s.bank (coreWord e .one) = 1)
    (ht : s.bank (coreWord e .two) = 2) (he : s.bank (coreWord e .eight) = 8)
    (hG : s.bank (coreWord e .grid) = (N : ℚ)) (hQ : s.bank (sourceHeight e) = (Q : ℚ)) :
    (prepared e s).bank (precision e .massHeight) = (massHeight k l Q N : ℚ) := by
  rw [prepared_split]
  exact height_fromHeader e _ N Q (size_exact e s hz ho)
    ((size_header_core e s (.persistent .one)).trans ho)
    ((size_header_core e s (.persistent .two)).trans ht)
    ((size_header_core e s (.persistent .eight)).trans he)
    ((size_header_core e s (.persistent .grid)).trans hG)
    ((size_header_source e s).trans hQ)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup
