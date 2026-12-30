import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupArithmetic

/-! # Execute the terminal setup and certify the persistent exact inputs -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup

open BernsteinTerminal (distortionLeft distortionRight sourceSlot terminalSlot)

variable {k l : ℕ} {R : Type} [DecidableEq R] [Fintype R]

abbrev Probability := Fin k × Fin l → ℚ
abbrev Distortions (n : ℕ) := Fin n → Fin n → ℚ

variable {p : Probability (k := k) (l := l)} {dx : Distortions k} {dy : Distortions l}
variable {penalty : ℚ × ℚ} {ε : ℚ} {N Q : ℕ}

private def precisionWrites : List PrecisionField :=
  [.ratio, .difference, .bits, .terms, .logWidth, .part, .factor]

/-- Only enumerated arithmetic and precision fields change during setup. -/
def writes (e : Bank k l ↪ R) : List R :=
  arithmeticWrites e ++ precisionWrites.map (precision e)

def result (e : Bank k l ↪ R) (s : RegisterState R) (ε : ℚ) : RegisterState R :=
  BernsteinTerminalPrecision.result (precision e) (prepared e s) ε

omit [Fintype R] in
private theorem precision_other (e : Bank k l ↪ R) (s : RegisterState R) (ε : ℚ) {r : R}
    (h : r ∉ precisionWrites.map (precision e)) :
    (BernsteinTerminalPrecision.result (precision e) s ε).bank r = s.bank r := by
  apply BernsteinTerminalPrecision.result_preserves
  intro f hf hEq
  change f ∈ precisionWrites at hf
  exact h (hEq.symm ▸ List.mem_map_of_mem hf)

omit [Fintype R] in
theorem result_other (e : Bank k l ↪ R) (s : RegisterState R) (ε : ℚ) {r : R} (h : r ∉ writes e) :
    (result e s ε).bank r = s.bank r :=
  (precision_other e (prepared e s) ε (fun hm => h (List.mem_append_right _ hm))).trans
    (prepared_other e s (fun hm => h (List.mem_append_left _ hm)))

variable {e : Bank k l ↪ R} {s t : RegisterState R}

omit [DecidableEq R] [Fintype R] in
private theorem core_protected (e : Bank k l ↪ R) (r : BernsteinFieldBank.Register k l) :
    getCore e r ∉ writes e := by
  change e (.inl (.inl r)) ∉ writes e
  simp [writes, arithmeticWrites, precisionWrites, precision_at, precisionAddress, entropyWord,
    workSlot, terminalSlot, e.apply_eq_iff_eq]

omit [Fintype R] in
theorem result_core (e : Bank k l ↪ R) (s : RegisterState R) (ε : ℚ) (r : BernsteinFieldBank.Register k l) :
    (result e s ε).bank (getCore e r) = s.bank (getCore e r) :=
  result_other e s ε (core_protected e r)

omit [DecidableEq R] [Fintype R] in
theorem sourceHeight_outside_writes (e : Bank k l ↪ R) : sourceHeight e ∉ writes e := by
  simp [writes, arithmeticWrites, precisionWrites, precision_at, precisionAddress, entropyWord,
    workSlot, sourceHeight, e.apply_eq_iff_eq]

omit [DecidableEq R] [Fintype R] in
private theorem probability_protected (e : Bank k l ↪ R) (z : Fin k × Fin l) :
    majorant e (sourceSlot z) ∉ writes e := by
  simp [writes, arithmeticWrites, precisionWrites, precision_at, precisionAddress, entropyWord,
    workSlot, majorant, e.apply_eq_iff_eq]

omit [DecidableEq R] [Fintype R] in
private theorem left_protected (e : Bank k l ↪ R) (z : Fin k × Fin k) :
    majorant e (terminalSlot (distortionLeft z)) ∉ writes e := by
  simp [writes, arithmeticWrites, precisionWrites, precision_at, precisionAddress, entropyWord,
    workSlot, majorant, e.apply_eq_iff_eq]

omit [DecidableEq R] [Fintype R] in
private theorem right_protected (e : Bank k l ↪ R) (z : Fin l × Fin l) :
    majorant e (terminalSlot (distortionRight z)) ∉ writes e := by
  simp [writes, arithmeticWrites, precisionWrites, precision_at, precisionAddress, entropyWord,
    workSlot, majorant, e.apply_eq_iff_eq]

omit [DecidableEq R] [Fintype R] in
private theorem transport_source (h : SourceWords e s p dx dy penalty ε N Q)
    (keep : ∀ r, r ∉ writes e → t.bank r = s.bank r) : SourceWords e t p dx dy penalty ε N Q := by
  have tc (f : BernsteinFieldBank.Persistent) : t.bank (coreWord e f) = s.bank (coreWord e f) :=
    keep _ (core_protected e (.persistent f))
  exact ⟨(tc .zero).trans h.zero, (tc .one).trans h.one, (tc .two).trans h.two, (tc .three).trans h.three,
    (tc .eight).trans h.eight, (tc .tolerance).trans h.epsilon, (tc .grid).trans h.grid,
    (tc .penalty₁).trans h.penalty₁, (tc .penalty₂).trans h.penalty₂,
    (keep _ (sourceHeight_outside_writes e)).trans h.height,
    fun z => (keep _ (probability_protected e z)).trans (h.probabilities z),
    fun i j => (keep _ (left_protected e (i, j))).trans (h.left i j),
    fun i j => (keep _ (right_protected e (i, j))).trans (h.right i j)⟩

omit [Fintype R] in
theorem prepared_source (h : SourceWords e s p dx dy penalty ε N Q) :
    SourceWords e (prepared e s) p dx dy penalty ε N Q :=
  transport_source h (fun _ hr => prepared_other e s (fun hm => hr (List.mem_append_left _ hm)))

omit [Fintype R] in
theorem ready_source (h : SourceWords e s p dx dy penalty ε N Q) :
    SourceWords e (result e s ε) p dx dy penalty ε N Q :=
  transport_source h (fun _ hr => result_other e s ε hr)

omit [Fintype R] in
private theorem precisionInputs (h : SourceWords e s p dx dy penalty ε N Q) :
    BernsteinTerminalPrecision.Inputs (precision e) (prepared e s) ε (massHeight k l Q N) := by
  have hp := prepared_source h
  have literals := prepared_literals e s h.zero h.one h.two h.eight
  exact ⟨hp.epsilon, prepared_mass e s N Q h.zero h.one h.two h.eight h.grid h.height,
    hp.one, hp.two, hp.three, literals.four, literals.five, hp.eight, literals.twelve, literals.sixtyFour⟩

omit [Fintype R] in
theorem ready (h : SourceWords e s p dx dy penalty ε N Q) :
    Ready e (result e s ε) p dx dy penalty ε N Q := by
  have lits := prepared_literals e s h.zero h.one h.two h.eight
  have hPrecision := BernsteinTerminalPrecision.result_exact (precisionInputs h)
  have hMass := (BernsteinTerminalPrecision.result_inputs (precisionInputs h)).massHeight
  have safe (j : Fin 4) :
      entropyWord e (Fin.castLE (by decide : 4 ≤ 6) j) ∉ precisionWrites.map (precision e) := by
    fin_cases j <;> simp [precisionWrites, precisionAddress, entropyWord, e.apply_eq_iff_eq]
  have keep (j : Fin 4) := precision_other e (prepared e s) ε (safe j)
  exact ⟨ready_source h, hMass, (keep 0).trans lits.zero, (keep 1).trans lits.one, (keep 2).trans lits.two,
    (keep 3).trans lits.scale, hPrecision.2.1, hPrecision.2.2⟩

def width (e : Bank k l ↪ R) (B : ℕ) : ℕ := BernsteinTerminalPrecision.width (listHeight (prepareCode e).length B)

def time (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (B : ℕ) : ℕ :=
  ((prepareCode e).length * stepBudget solver (listHeight (prepareCode e).length B) + 1) +
    BernsteinTerminalPrecision.time solver (listHeight (prepareCode e).length B)

def routine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (prepareCode e)).followedBy
    (BernsteinTerminalPrecision.routine solver (precision e))

/-- Produce the canonical physical height, terms and log-width words before the streamed visits. -/
def inTime (solver : KhachiyanBinarySolver) (h : SourceWords e s p dx dy penalty ε N Q)
    (hε : 0 < ε) {B : ℕ} (fit : BankFits B s) :
    (routine solver e).Runs (memory solver s) (memory solver (result e s ε)) (time solver e B) ×
    PLift (Ready e (result e s ε) p dx dy penalty ε N Q ∧ BankFits (width e B) (result e s ε)) := by
  have thenFit := (fixedList_bounds (prepareCode e) s fit).2
  have run := Routine.followedByInTime _ _ (fixedListInTime solver (prepareCode e) s fit)
    (BernsteinTerminalPrecision.inTime solver (precision e) (precisionInputs h) hε thenFit)
  exact ⟨run, ⟨ready h, BernsteinTerminalPrecision.result_fits (precisionInputs h) hε thenFit⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup
