import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyProducer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshCeiling
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Exact timed initialization of one positive dual penalty axis -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyAxes

open RationalRegisters RatePenaltyProducer
open DyadicRounding (ins)

inductive Input where
  | cutoff
  | target (axis : Bool)
  | tolerance
  | distortion
  | sixteen
  deriving DecidableEq

inductive Work where
  | cap
  | residual
  | candidate
  deriving DecidableEq

/-- The traversal cells, read-only source metadata, and reusable ceiling workspace. -/
abbrev Field := RatePenaltyProducer.Field ⊕ (Input ⊕ Work)

abbrev source {R : Type} (a : Field ↪ R) (f : Input) : R := a (.inr (.inl f))

abbrev controllerFields {R : Type} (a : Field ↪ R) : RatePenaltyProducer.Field ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ h => Sum.inl.inj (a.injective h)⟩

abbrev target (I : RationalTwoWayInput) (axis : Bool) : ℚ :=
  if axis then I.interiorBudget.2 else I.interiorBudget.1

def subdivisions (I : RationalTwoWayInput) (axis : Bool) : ℕ :=
  rationalDualSubdivisions I.penaltyCutoff (target I axis) I.Dmax I.tolerance

variable {R : Type} [DecidableEq R] [Fintype R]

structure Inputs (a : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) : Prop where
  cutoff : s.bank (source a .cutoff) = I.penaltyCutoff
  targets : ∀ side, s.bank (source a (.target side)) = target I side
  tolerance : s.bank (source a .tolerance) = I.tolerance
  distortion : s.bank (source a .distortion) = I.Dmax
  sixteen : s.bank (source a .sixteen) = 16
  zero : s.bank (controllerFields a (.inl .zero)) = 0
  one : s.bank (controllerFields a (.inl .one)) = 1

structure Positive (I : RationalTwoWayInput) : Prop where
  targets : ∀ side, 0 < target I side
  tolerance : 0 < I.tolerance

theorem Positive.ofInput (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) : Positive I := by
  obtain ⟨h₁, h₂⟩ := I.interiorBudget_pos hk hl hD hγ
  exact ⟨fun side => by cases side <;> assumption, hγ⟩

def cap (I : RationalTwoWayInput) (axis : Bool) : ℚ :=
  I.penaltyCutoff / target I axis

def ceilingInput (I : RationalTwoWayInput) (axis : Bool) : ℚ :=
  cap I axis * (16 * (I.Dmax + target I axis) / I.tolerance)

theorem ceilingInput_pos {I : RationalTwoWayInput} (h : Positive I) (axis : Bool) :
    0 < ceilingInput I axis := by
  have hCutoff : 0 < I.penaltyCutoff := zero_lt_one.trans_le (le_max_left _ _)
  have hTarget := h.targets axis
  have hTol := h.tolerance
  have hD := I.Dmax_nonneg
  unfold ceilingInput cap
  positivity

theorem subdivisions_eq_ceil {I : RationalTwoWayInput} (h : Positive I) (axis : Bool) :
    subdivisions I axis = Nat.ceil (ceilingInput I axis) := by
  have hPositive := Nat.ceil_pos.mpr (ceilingInput_pos h axis)
  change max 1 (Nat.ceil (ceilingInput I axis)) = _
  exact max_eq_right hPositive

theorem subdivisions_le {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S) (axis : Bool) :
    subdivisions I axis ≤ S := by
  cases axis
  · exact (Nat.le_succ _).trans h.axis₁
  · exact (Nat.le_succ _).trans h.axis₂

private abbrev zero : Field := .inl (.inl .zero)
private abbrev one : Field := .inl (.inl .one)
private abbrev c : Field := .inr (.inr .cap)
private abbrev r : Field := .inr (.inr .residual)
private abbrev k : Field := .inr (.inr .candidate)

def prepareCode (a : Field ↪ R) (axis : Bool) : List (Instruction R) :=
  [ins a .div (.inr (.inl .cutoff)) (.inr (.inl (.target axis))) c,
    ins a .add (.inr (.inl .distortion)) (.inr (.inl (.target axis))) r,
    ins a .mul (.inr (.inl .sixteen)) r r,
    ins a .div r (.inr (.inl .tolerance)) r,
    ins a .mul c r r,
    ins a .add zero zero k]

def finishCode (a : Field ↪ R) (axis : Bool) : List (Instruction R) :=
  [ins a .div c k (.inl (.inl (.step axis))),
    ins a .add k one (.inl (.inl (.count axis)))]

def prepared (a : Field ↪ R) (axis : Bool) (s : RegisterState R) : RegisterState R :=
  sequenceResult (prepareCode a axis) s

private def cells (a : Field ↪ R) : MeshCeiling.Cells R :=
  ⟨a k, a r, a one, a.injective.ne (by decide), a.injective.ne (by decide), a.injective.ne (by decide)⟩

def rounded (a : Field ↪ R) (axis : Bool) (s : RegisterState R) : RegisterState R :=
  MeshCeiling.trajectory (cells a) (prepared a axis s) (Nat.ceil ((prepared a axis s).bank (a r)))

def axisResult (a : Field ↪ R) (axis : Bool) (s : RegisterState R) : RegisterState R :=
  sequenceResult (finishCode a axis) (rounded a axis s)

omit [Fintype R] in
private theorem prepare_values {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) (axis : Bool) :
    (prepared a axis s).bank (a c) = cap I axis ∧
      (prepared a axis s).bank (a r) = ceilingInput I axis ∧
      (prepared a axis s).bank (a k) = 0 ∧ (prepared a axis s).bank (a one) = 1 := by
  have hCutoff : s.bank (a (.inr (.inl .cutoff))) = I.penaltyCutoff := h.cutoff
  have hTarget : s.bank (a (.inr (.inl (.target axis)))) = target I axis := h.targets axis
  have hTol : s.bank (a (.inr (.inl .tolerance))) = I.tolerance := h.tolerance
  have hMax : s.bank (a (.inr (.inl .distortion))) = I.Dmax := h.distortion
  have hScale : s.bank (a (.inr (.inl .sixteen))) = 16 := h.sixteen
  have hZero : s.bank (a zero) = 0 := h.zero
  have hOne : s.bank (a one) = 1 := h.one
  simp [prepared, prepareCode, sequenceResult_bank, ins, Instruction.execute, Function.update,
    AtanhOperation.eval, a.apply_eq_iff_eq, cap, ceilingInput, hCutoff, hTarget, hTol, hMax, hScale, hZero, hOne]

omit [Fintype R] in
private theorem rounded_values {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) (hp : Positive I) (axis : Bool) :
    (rounded a axis s).bank (a c) = cap I axis ∧
      (rounded a axis s).bank (a k) = (subdivisions I axis : ℚ) ∧
      (rounded a axis s).bank (a one) = 1 := by
  have hv := prepare_values h axis
  let p := prepared a axis s
  let n := Nat.ceil (p.bank (a r))
  have hC : (MeshCeiling.trajectory (cells a) p n).bank (a c) = p.bank (a c) :=
    MeshCeiling.trajectory_preserves (cells a) p (a.injective.ne (by decide)) (a.injective.ne (by decide)) n
  have hN : n = subdivisions I axis := by
    change Nat.ceil (p.bank (a r)) = _
    rw [show p.bank (a r) = ceilingInput I axis from hv.2.1, subdivisions_eq_ceil hp]
  have h := MeshCeiling.trajectory_values (cells a) p hv.2.2.1 hv.2.2.2 n
  exact ⟨hC.trans hv.1, h.1.trans (congrArg (fun n : ℕ => (n : ℚ)) hN), h.2.2⟩

omit [Fintype R] in
theorem axis_values {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) (hp : Positive I) (axis : Bool) :
    (axisResult a axis s).bank (controllerFields a (.inl (.count axis))) = ((Grid.forInput I).count axis : ℚ) ∧
      (axisResult a axis s).bank (controllerFields a (.inl (.step axis))) = (Grid.forInput I).step axis := by
  obtain ⟨hc, hk, h1⟩ := rounded_values h hp axis
  change (axisResult a axis s).bank (a (.inl (.inl (.count axis)))) = ((Grid.forInput I).count axis : ℚ) ∧
    (axisResult a axis s).bank (a (.inl (.inl (.step axis)))) = (Grid.forInput I).step axis
  simp [axisResult, finishCode, sequenceResult_bank, ins, Instruction.execute, AtanhOperation.eval,
    Function.update, a.apply_eq_iff_eq, hc, hk, h1, Grid.forInput, subdivisions, cap, Nat.cast_add]

def axisWrites (axis : Bool) : List Field :=
  [c, r, k, .inl (.inl (.count axis)), .inl (.inl (.step axis))]

omit [Fintype R] in
theorem axis_preserves (a : Field ↪ R) (axis : Bool) (s : RegisterState R) (address : R)
    (h : ∀ f ∈ axisWrites axis, address ≠ a f) :
    (axisResult a axis s).bank address = s.bank address := by
  have hf := RatePenaltyProducer.preserves (finishCode a axis) (rounded a axis s) address ?_
  · unfold axisResult
    rw [hf]
    have hr : (rounded a axis s).bank address = (prepared a axis s).bank address :=
      MeshCeiling.trajectory_preserves (cells a) (prepared a axis s)
        (h k (by simp [axisWrites])) (h r (by simp [axisWrites])) _
    rw [hr, prepared]
    apply RatePenaltyProducer.preserves
    intro j hj
    simp only [prepareCode, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by simp [axisWrites])
  · intro j hj
    simp only [finishCode, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact h _ (by simp [axisWrites])

omit [Fintype R] in
theorem axis_inputs {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput}
    (h : Inputs a s I) (axis : Bool) : Inputs a (axisResult a axis s) I := by
  have keepSource (f : Input) : (axisResult a axis s).bank (source a f) = s.bank (source a f) := by
    apply axis_preserves
    intro p hp he
    have hEq := a.injective he
    subst p
    simp [axisWrites] at hp
  have keepZero : (axisResult a axis s).bank (a zero) = s.bank (a zero) := by
    apply axis_preserves
    intro p hp he
    have hEq := a.injective he
    subst p
    simp [axisWrites] at hp
  have keepOne : (axisResult a axis s).bank (a one) = s.bank (a one) := by
    apply axis_preserves
    intro p hp he
    have hEq := a.injective he
    subst p
    simp [axisWrites] at hp
  exact ⟨(keepSource .cutoff).trans h.cutoff, fun side => (keepSource (.target side)).trans (h.targets side),
    (keepSource .tolerance).trans h.tolerance, (keepSource .distortion).trans h.distortion,
    (keepSource .sixteen).trans h.sixteen, keepZero.trans h.zero, keepOne.trans h.one⟩

def prepareHeight (B : ℕ) : ℕ := listHeight 6 B

def ceilingHeight (B S : ℕ) : ℕ := prepareHeight B + S + 1

def axisHeight (B S : ℕ) : ℕ := listHeight 2 (ceilingHeight B S)

omit [Fintype R] in
private theorem ceiling_fits {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput} {B S : ℕ}
    (h : Inputs a s I) (hp : Positive I) (bound : I.GridMeshBound S) (hFit : BankFits B s) (axis : Bool) :
    BankFits (ceilingHeight B S) (rounded a axis s) := by
  have hPrepared : BankFits (prepareHeight B) (prepared a axis s) := (fixedList_bounds (prepareCode a axis) s hFit).2
  have hv := prepare_values h axis
  have hN : Nat.ceil ((prepared a axis s).bank (a r)) ≤ S := by
    rw [hv.2.1, ← subdivisions_eq_ceil hp]
    exact subdivisions_le bound axis
  exact ⟨MeshCeiling.trajectory_height (cells a) (prepared a axis s) hv.2.2.1 hv.2.2.2 hN hPrepared.values,
    MeshCeiling.trajectory_held_lengths (cells a) (prepared a axis s) hv.2.2.1 hv.2.2.2 hN
      (hPrepared.values (a r)) (fun side => (hPrepared.held side).trans (by omega))⟩

omit [Fintype R] in
theorem axis_fits {a : Field ↪ R} {s : RegisterState R} {I : RationalTwoWayInput} {B S : ℕ}
    (h : Inputs a s I) (hp : Positive I) (bound : I.GridMeshBound S) (hFit : BankFits B s) (axis : Bool) :
    BankFits (axisHeight B S) (axisResult a axis s) :=
  (fixedList_bounds (finishCode a axis) (rounded a axis s) (ceiling_fits h hp bound hFit axis)).2

def axisRoutine (solver : KhachiyanBinarySolver) (a : Field ↪ R) (axis : Bool) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (prepareCode a axis)).followedBy
    ((MeshCeiling.routine solver (cells a)).followedBy (RationalRegisters.routine solver (finishCode a axis)))

def axisBudget (solver : KhachiyanBinarySolver) (B S : ℕ) : ℕ :=
  (6 * stepBudget solver (prepareHeight B) + 1) +
    ((S * (2 + 2 * stepBudget solver (ceilingHeight B S)) + 2) +
      (2 * stepBudget solver (axisHeight B S) + 1))

def axisInTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) (axis : Bool)
    {s : RegisterState R} {I : RationalTwoWayInput} {B S : ℕ}
    (h : Inputs a s I) (hp : Positive I) (bound : I.GridMeshBound S) (hFit : BankFits B s) :
    (axisRoutine solver a axis).Runs (memory solver s) (memory solver (axisResult a axis s))
      (axisBudget solver B S) := by
  have hPrepare := fixedListInTime solver (prepareCode a axis) s hFit
  have hPrepared : BankFits (prepareHeight B) (prepared a axis s) := (fixedList_bounds (prepareCode a axis) s hFit).2
  have hv := prepare_values h axis
  have hN : Nat.ceil ((prepared a axis s).bank (a r)) ≤ S := by
    rw [hv.2.1, ← subdivisions_eq_ceil hp]
    exact subdivisions_le bound axis
  have hCeil := MeshCeiling.inTime solver (cells a) (prepared a axis s) hv.2.2.1 hv.2.2.2
    (hPrepared.values (a r)) hN (fun side => (hPrepared.held side).trans (by omega))
  have hFinish := fixedListInTime solver (finishCode a axis) (rounded a axis s) (ceiling_fits h hp bound hFit axis)
  have run := Routine.followedByInTime _ _ hPrepare (Routine.followedByInTime _ _ hCeil hFinish)
  simpa only [axisRoutine, axisResult, axisBudget, axisHeight, ceilingHeight, prepareHeight,
    prepareCode, finishCode, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyAxes
