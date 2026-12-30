import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetupCode

/-! # Timed initialization of the loaded Bernstein field workspaces -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {k l : ℕ} {R : Type} [DecidableEq R]

private def owners : List Workspace := [.flat, .row, .simplex, .direction, .column]

private def writtenAt (e : Register k l ↪ R) (w : Workspace) : List R :=
  [workspaceHeight e w, workspacePrecision e w, workspaceZero e w, workspaceOne e w, workspaceTwo e w]

/-- Registers refreshed by the fixed initialization before starting the matrix loop. -/
def setupWrites (e : Register k l ↪ R) : List R :=
  owners.flatMap (writtenAt e) ++
    [persistent e .validationZero, persistent e .validationOne, persistent e .validationTwo]

private def copyWord (one source destination : R) : Instruction R := ⟨.mul, source, one, destination⟩

private def setupOne (e : Register k l ↪ R) (source : R) (steps : ℕ) (w : Workspace) : List (Instruction R) :=
  let zero := persistent e .zero
  let one := persistent e .one
  let two := persistent e .two
  widthProgram source one (workspaceHeight e w) (widthStages steps w) ++
    [copyWord one zero (workspacePrecision e w), copyWord one zero (workspaceZero e w),
     copyWord one one (workspaceOne e w), copyWord one two (workspaceTwo e w)]

private def setupOwners (e : Register k l ↪ R) (source : R) (steps : ℕ) (workspaces : List Workspace) :
    List (Instruction R) := workspaces.flatMap (setupOne e source steps)

private def validationCode (e : Register k l ↪ R) : List (Instruction R) :=
  let one := persistent e .one
  [copyWord one (persistent e .zero) (persistent e .validationZero),
   copyWord one one (persistent e .validationOne),
   copyWord one (persistent e .two) (persistent e .validationTwo)]

def setupCode (e : Register k l ↪ R) (source : R) (steps : ℕ) : List (Instruction R) :=
  setupOwners e source steps owners ++ validationCode e

def setupResult (e : Register k l ↪ R) (source : R) (steps : ℕ) (s : RegisterState R) : RegisterState R :=
  sequenceResult (setupCode e source steps) s

/-- The width operand and three canonical constant words are already installed.
The dimensions and radix bases remain available in their original registers. -/
structure SetupInputs (e : Register k l ↪ R) (source : R) (s : RegisterState R) (B : ℕ) : Prop where
  source_eq : s.bank source = (B : ℚ)
  source_other : source ∉ setupWrites e
  zero_eq : s.bank (persistent e .zero) = 0
  one_eq : s.bank (persistent e .one) = 1
  two_eq : s.bank (persistent e .two) = 2

structure WorkspaceWords (e : Register k l ↪ R) (w : Workspace) (s : RegisterState R) (H : ℕ) : Prop where
  height_eq : s.bank (workspaceHeight e w) = (H : ℚ)
  precision_eq : s.bank (workspacePrecision e w) = 0
  zero_eq : s.bank (workspaceZero e w) = 0
  one_eq : s.bank (workspaceOne e w) = 1
  two_eq : s.bank (workspaceTwo e w) = 2

omit [DecidableEq R] in
theorem WorkspaceWords.congr {e : Register k l ↪ R} {w : Workspace} {s t : RegisterState R} {H : ℕ}
    (h : WorkspaceWords e w s H) (keep : ∀ r ∈ writtenAt e w, t.bank r = s.bank r) :
    WorkspaceWords e w t H :=
  ⟨(keep _ (by simp [writtenAt])).trans h.height_eq,
    (keep _ (by simp [writtenAt])).trans h.precision_eq,
    (keep _ (by simp [writtenAt])).trans h.zero_eq,
    (keep _ (by simp [writtenAt])).trans h.one_eq,
    (keep _ (by simp [writtenAt])).trans h.two_eq⟩

omit [DecidableEq R] in
theorem WorkspaceWords.preserve {e : Register k l ↪ R} {w : Workspace} {s t : RegisterState R} {H : ℕ}
    (h : WorkspaceWords e w s H) (keep : ∀ f, t.bank (workspace e w f) = s.bank (workspace e w f)) :
    WorkspaceWords e w t H :=
  ⟨(keep _).trans h.height_eq, (keep _).trans h.precision_eq, (keep _).trans h.zero_eq,
    (keep _).trans h.one_eq, (keep _).trans h.two_eq⟩

omit [DecidableEq R] in
private theorem workspace_disjoint (e : Register k l ↪ R) {w z : Workspace} (h : w ≠ z)
    (f g : DyadicRounding.InputField) : workspace e w f ≠ workspace e z g := by
  intro he
  exact h (Register.workspace.inj (e.injective he)).1

omit [DecidableEq R] in
private theorem workspace_ne_persistent (e : Register k l ↪ R) (w : Workspace)
    (f : DyadicRounding.InputField) (p : Persistent) : workspace e w f ≠ persistent e p := by
  intro he
  cases e.injective he

omit [DecidableEq R] in
private theorem persistent_outside_writtenAt (e : Register k l ↪ R) (w : Workspace) (p : Persistent) :
    persistent e p ∉ writtenAt e w := by
  simp [writtenAt, Ne.symm (workspace_ne_persistent e w _ p)]

omit [DecidableEq R] in
private theorem writtenAt_disjoint (e : Register k l ↪ R) {w z : Workspace} (h : w ≠ z)
    {r : R} (hr : r ∈ writtenAt e w) : r ∉ writtenAt e z := by
  simp only [writtenAt, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl) <;>
    simp [writtenAt, workspace_disjoint e h]

private theorem setupOne_destination (e : Register k l ↪ R) (source : R) (steps : ℕ) (w : Workspace)
    {i : Instruction R} (hi : i ∈ setupOne e source steps w) : i.destination ∈ writtenAt e w := by
  simp only [setupOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hw | rfl | rfl | rfl | rfl
  · rw [widthProgram_destination _ _ _ _ hw]
    simp [writtenAt]
  all_goals simp [copyWord, writtenAt]

private theorem setupOwners_preserves (e : Register k l ↪ R) (source : R) (steps : ℕ)
    (ws : List Workspace) (s : RegisterState R) (r : R) (hr : ∀ w ∈ ws, r ∉ writtenAt e w) :
    (sequenceResult (setupOwners e source steps ws) s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi he
  obtain ⟨w, hw, hwCode⟩ := List.mem_flatMap.mp hi
  exact hr w hw (he ▸ setupOne_destination e source steps w hwCode)

private theorem setupOne_inputs {e : Register k l ↪ R} {source : R} {s : RegisterState R} {B : ℕ}
    (h : SetupInputs e source s B) (steps : ℕ) (w : Workspace) (hw : w ∈ owners) :
    SetupInputs e source (sequenceResult (setupOne e source steps w) s) B := by
  have keep (r : R) (hr : r ∉ writtenAt e w) :
      (sequenceResult (setupOne e source steps w) s).bank r = s.bank r :=
    BernsteinRowValidity.result_other _ _ _ (fun i hi he => hr (he ▸ setupOne_destination e source steps w hi))
  have hs : source ∉ writtenAt e w := fun hm => h.source_other (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨w, hw, hm⟩))
  exact ⟨(keep _ hs).trans h.source_eq, h.source_other,
    (keep _ (persistent_outside_writtenAt e w _)).trans h.zero_eq,
    (keep _ (persistent_outside_writtenAt e w _)).trans h.one_eq,
    (keep _ (persistent_outside_writtenAt e w _)).trans h.two_eq⟩

private theorem setupOne_words {e : Register k l ↪ R} {source : R} {s : RegisterState R} {B : ℕ}
    (h : SetupInputs e source s B) (steps : ℕ) (w : Workspace) :
    WorkspaceWords e w (sequenceResult (setupOne e source steps w) s) (evaluateWidth (widthStages steps w) B) := by
  let one := persistent e .one
  let width := widthProgram source one (workspaceHeight e w) (widthStages steps w)
  let t := sequenceResult width s
  have hkeep (p : Persistent) : t.bank (persistent e p) = s.bank (persistent e p) := by
    apply BernsteinRowValidity.result_other
    intro i hi
    rw [widthProgram_destination _ _ _ _ hi]
    exact (workspace_ne_persistent e w _ p).symm
  have hh : t.bank (workspaceHeight e w) = (evaluateWidth (widthStages steps w) B : ℚ) :=
    widthProgram_exact source one (workspaceHeight e w) (widthStages steps w) B s
      h.source_eq h.one_eq (workspace_ne_persistent e w _ .one).symm
  have h1 := (hkeep .one).trans h.one_eq
  have h0 := (hkeep .zero).trans h.zero_eq
  have h2 := (hkeep .two).trans h.two_eq
  rw [setupOne, result_append]
  change WorkspaceWords e w (sequenceResult _ t) _
  constructor <;>
    simp [copyWord, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
      e.injective.eq_iff, DyadicRounding.heightField, DyadicRounding.precisionField,
      hh, h1, h0, h2]

private theorem setupOwners_words {e : Register k l ↪ R} {source : R} {s : RegisterState R} {B : ℕ}
    (h : SetupInputs e source s B) (steps : ℕ) (ws : List Workspace) (w : Workspace)
    (hws : ws.Nodup) (hsub : ∀ z ∈ ws, z ∈ owners) (hw : w ∈ ws) :
    WorkspaceWords e w (sequenceResult (setupOwners e source steps ws) s)
      (evaluateWidth (widthStages steps w) B) := by
  induction ws generalizing s with
  | nil => simp at hw
  | cons first rest ih =>
    rw [setupOwners, List.flatMap_cons, result_append]
    change WorkspaceWords e w (sequenceResult (setupOwners e source steps rest)
      (sequenceResult (setupOne e source steps first) s)) _
    obtain ⟨hNot, hNoDup⟩ := List.nodup_cons.mp hws
    rcases List.mem_cons.mp hw with rfl | hm
    · exact (setupOne_words h steps w).congr (fun r hr =>
        setupOwners_preserves e source steps rest _ r
          (fun z hz => writtenAt_disjoint e (w := w) (z := z) (fun he => hNot (he.symm ▸ hz)) hr))
    · exact ih (setupOne_inputs h steps first (hsub _ (List.mem_cons_self ..))) hNoDup
        (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hm

private theorem validation_preserves (e : Register k l ↪ R) (s : RegisterState R) (r : R)
    (h : r ∉ [persistent e .validationZero, persistent e .validationOne, persistent e .validationTwo]) :
    (sequenceResult (validationCode e) s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi
  simp only [validationCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  all_goals
    intro he
    apply h
    simp [copyWord] at he
    simp [he]

theorem setup_preserves (e : Register k l ↪ R) (source : R) (steps : ℕ) (s : RegisterState R) (r : R)
    (hr : r ∉ setupWrites e) : (setupResult e source steps s).bank r = s.bank r := by
  rw [setupResult, setupCode, result_append, validation_preserves, setupOwners_preserves]
  · intro w hw hm
    exact hr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, hm⟩))
  · exact fun hm => hr (List.mem_append_right _ hm)

theorem setup_workspace_words {e : Register k l ↪ R} {source : R} {s : RegisterState R} {B : ℕ}
    (h : SetupInputs e source s B) (steps : ℕ) (w : Workspace) :
    WorkspaceWords e w (setupResult e source steps s) (evaluateWidth (widthStages steps w) B) := by
  rw [setupResult, setupCode, result_append]
  refine (setupOwners_words h steps owners w (by decide) (fun _ hmem => hmem) ?_).congr ?_
  · cases w <;> decide
  · intro r hr
    apply validation_preserves
    simp only [writtenAt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl) <;> simp

omit [DecidableEq R] in
theorem outside_core_outside_setup (e : Register k l ↪ R) {r : R} (h : r ∉ Set.range e) :
    r ∉ setupWrites e := by
  intro hm
  rcases List.mem_append.mp hm with hw | hv
  · obtain ⟨w, _, hr⟩ := List.mem_flatMap.mp hw
    simp only [writtenAt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl) <;> exact h ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl | rfl) <;> exact h ⟨_, rfl⟩

/-- Setup never writes the header counts or the Bernstein radix bases. -/
theorem persistent_outside_setup (e : Register k l ↪ R) {p : Persistent}
    (h : p ∉ [.validationZero, .validationOne, .validationTwo]) : persistent e p ∉ setupWrites e := by
  intro hm
  rcases List.mem_append.mp hm with hw | hv
  · obtain ⟨w, _, hr⟩ := List.mem_flatMap.mp hw
    exact persistent_outside_writtenAt e w p hr
  · exact h (by simpa [e.injective.eq_iff] using hv)

/-- The field setup leaves the fixed uniform evaluation point intact. -/
theorem uniform_outside_setup (e : Register k l ↪ R) (i : Fin (dimension k l)) :
    uniform e i ∉ setupWrites e := by
  intro mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    simp [writtenAt, workspaceHeight, workspacePrecision, workspaceZero, workspaceOne, workspaceTwo,
      e.injective.eq_iff] at hw
  · simp [e.injective.eq_iff] at h

theorem setup_validation {e : Register k l ↪ R} {source : R} {s : RegisterState R} {B : ℕ}
    (h : SetupInputs e source s B) (steps : ℕ) :
    let t := setupResult e source steps s
    t.bank (persistent e .validationZero) = 0 ∧ t.bank (persistent e .validationOne) = 1 ∧
      t.bank (persistent e .validationTwo) = 2 := by
  let t := sequenceResult (setupOwners e source steps owners) s
  have keep (p : Persistent) : t.bank (persistent e p) = s.bank (persistent e p) :=
    setupOwners_preserves e source steps owners s _ (fun w _ => persistent_outside_writtenAt e w p)
  have exactValues (initial : RegisterState R)
      (hzero : initial.bank (persistent e .zero) = 0) (hone : initial.bank (persistent e .one) = 1)
      (htwo : initial.bank (persistent e .two) = 2) :
      let out := sequenceResult (validationCode e) initial
      out.bank (persistent e .validationZero) = 0 ∧ out.bank (persistent e .validationOne) = 1 ∧
        out.bank (persistent e .validationTwo) = 2 := by
    simp [validationCode, copyWord, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
      e.injective.eq_iff, hzero, hone, htwo]
  rw [setupResult, setupCode, result_append]
  exact exactValues t ((keep _).trans h.zero_eq) ((keep _).trans h.one_eq) ((keep _).trans h.two_eq)

private theorem validation_held {e : Register k l ↪ R} {s : RegisterState R} {B : ℕ}
    (one : BernsteinRatHeight (s.bank (persistent e .one)) B)
    (two : BernsteinRatHeight (s.bank (persistent e .two)) B) :
    ∀ side, ((sequenceResult (validationCode e) s).held side).length ≤ 4 * B + 7 := by
  have lengthBound (p : Persistent) (hp : BernsteinRatHeight (s.bank (persistent e p)) B) :
      (encodeRational (s.bank (persistent e p))).length ≤ 4 * B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using hp.bitLength_le
  intro side
  cases side
  · simpa [validationCode, copyWord, sequenceResult, RegisterState.next, Instruction.execute,
      e.injective.eq_iff, RationalPrimitiveTemplate.operands] using lengthBound .two two
  · simpa [validationCode, copyWord, sequenceResult, RegisterState.next, Instruction.execute,
      e.injective.eq_iff, RationalPrimitiveTemplate.operands] using lengthBound .one one

omit [DecidableEq R] in
private theorem workspace_target_fits {e : Register k l ↪ R} {w : Workspace} {s : RegisterState R}
    {steps B : ℕ} (h : WorkspaceWords e w s (evaluateWidth (widthStages steps w) B))
    (minWidth : minimumSetupHeight steps ≤ B) {r : R} (hr : r ∈ writtenAt e w) :
    BernsteinRatHeight (s.bank r) B := by
  have two : BernsteinRatHeight 2 B := BernsteinRatHeight.natCast (n := 2)
    (show 2 ^ 1 ≤ 2 ^ B from Nat.pow_le_pow_right (by decide) (by unfold minimumSetupHeight at minWidth; omega))
  simp only [writtenAt, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl)
  · rw [h.height_eq]
    exact workspace_width_fits minWidth w
  · rw [h.precision_eq]; exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
  · rw [h.zero_eq]; exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
  · rw [h.one_eq]; exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  · rw [h.two_eq]; exact two

/-- The installed control words and cached operands fit the original incoming width. -/
theorem setup_fits {e : Register k l ↪ R} {source : R} {s : RegisterState R} {B : ℕ}
    (h : SetupInputs e source s B) (steps : ℕ) (minWidth : minimumSetupHeight steps ≤ B)
    (initial : BankFits B s) : BankFits B (setupResult e source steps s) := by
  constructor
  · intro r
    by_cases hw : r ∈ setupWrites e
    · rcases List.mem_append.mp hw with hw | hv
      · obtain ⟨w, _, hr⟩ := List.mem_flatMap.mp hw
        exact workspace_target_fits (setup_workspace_words h steps w) minWidth hr
      · obtain ⟨hz, ho, ht⟩ := setup_validation h steps
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with (rfl | rfl | rfl)
        · rw [hz, ← h.zero_eq]; exact initial.values _
        · rw [ho, ← h.one_eq]; exact initial.values _
        · rw [ht, ← h.two_eq]; exact initial.values _
    · rw [setup_preserves e source steps s r hw]
      exact initial.values _
  · rw [setupResult, setupCode, result_append]
    apply validation_held
    all_goals
      rw [setupOwners_preserves e source steps owners s _ (fun w _ => persistent_outside_writtenAt e w _)]
      exact initial.values _

variable [Fintype R]

def setupRoutine (solver : KhachiyanBinarySolver) (e : Register k l ↪ R) (source : R) (steps : ℕ) :
    Routine (Alphabet solver R) := routine solver (setupCode e source steps)

def setupTime (solver : KhachiyanBinarySolver) (e : Register k l ↪ R) (source : R) (steps B : ℕ) : ℕ :=
  let length := (setupCode e source steps).length
  length * stepBudget solver (listHeight length B) + 1

def setupInTime (solver : KhachiyanBinarySolver) (e : Register k l ↪ R) (source : R) (steps : ℕ)
    (s : RegisterState R) {B : ℕ} (hfit : BankFits B s) :
    (setupRoutine solver e source steps).Runs (memory solver s) (memory solver (setupResult e source steps s))
      (setupTime solver e source steps B) :=
  fixedListInTime solver (setupCode e source steps) s hfit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
