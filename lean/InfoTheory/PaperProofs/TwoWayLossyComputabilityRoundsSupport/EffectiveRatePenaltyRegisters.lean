import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateRequestList
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRegisterBounds

/-! # Exact rational register updates for the ordered dual-grid penalties -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyProducer

open RationalRegisters
open DyadicRounding (Width ins next_eq next_ne width_next)

inductive Parameter where
  | count (axis : Bool)
  | step (axis : Bool)
  | zero
  | one
  deriving DecidableEq

inductive Variable where
  | remaining (axis : Bool)
  | index (axis : Bool)
  | point (axis : Bool)
  deriving DecidableEq

abbrev Field := Parameter ⊕ Variable

/-- False is the outer axis, true the inner axis. The counts include both endpoints. -/
structure Grid where
  count : Bool → ℕ
  step : Bool → ℚ

def Grid.forInput (I : RationalTwoWayInput) : Grid where
  count side := rationalDualSubdivisions I.penaltyCutoff
    (if side then I.interiorBudget.2 else I.interiorBudget.1) I.Dmax I.tolerance + 1
  step side :=
    let D := if side then I.interiorBudget.2 else I.interiorBudget.1
    (I.penaltyCutoff / D) / (rationalDualSubdivisions I.penaltyCutoff D I.Dmax I.tolerance : ℚ)

def Grid.point (g : Grid) (axis : Bool) (i : ℕ) : ℚ := (i : ℚ) * g.step axis

def Grid.row (g : Grid) (i : ℕ) : List (ℚ × ℚ) :=
  (List.range (g.count true)).map (fun j => (g.point false i, g.point true j))

def Grid.points (g : Grid) : List (ℚ × ℚ) :=
  (0, 0) :: (List.range (g.count false)).flatMap g.row

theorem Grid.seed_mem (g : Grid) : ((0, 0) : ℚ × ℚ) ∈ g.points :=
  List.mem_cons_self

theorem Grid.point_mem (g : Grid) {i j : ℕ} (hi : i < g.count false) (hj : j < g.count true) :
    (g.point false i, g.point true j) ∈ g.points :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩)

theorem Grid.forInput_point (I : RationalTwoWayInput) (axis : Bool) (i : ℕ) :
    (Grid.forInput I).point axis i =
      rationalDualPoint I.penaltyCutoff
        (if axis then I.interiorBudget.2 else I.interiorBudget.1) I.Dmax I.tolerance i := by
  unfold Grid.point Grid.forInput rationalDualPoint
  dsimp only
  ring

theorem Grid.forInput_count (I : RationalTwoWayInput) (axis : Bool) :
    (Grid.forInput I).count axis =
      rationalDualSubdivisions I.penaltyCutoff
        (if axis then I.interiorBudget.2 else I.interiorBudget.1) I.Dmax I.tolerance + 1 := rfl

theorem Grid.forInput_points (I : RationalTwoWayInput) :
    (Grid.forInput I).points = I.solverRequestPoints := by
  change (0, 0) :: (List.range ((Grid.forInput I).count false)).flatMap
    (fun i => (List.range ((Grid.forInput I).count true)).map
      (fun j => ((Grid.forInput I).point false i, (Grid.forInput I).point true j))) = _
  simp only [Grid.forInput_point, Grid.forInput_count, Bool.false_eq_true, ite_false, ite_true,
    RationalTwoWayInput.solverRequestPoints, rationalDualAxisPoints, SProd.sprod, List.product, List.flatMap_map,
    List.map_map, Function.comp_def]

def Grid.parameter (g : Grid) : Parameter → ℚ
  | .count side => g.count side
  | .step side => g.step side
  | .zero => 0
  | .one => 1

def width (B : ℕ) : ℕ := 2 * B + 1

structure GridFits (g : Grid) (B : ℕ) : Prop where
  count : ∀ side, g.count side ≤ 2 ^ B
  step : ∀ side, BernsteinRatHeight (g.step side) B

variable {R : Type} [DecidableEq R] [Fintype R]

structure Registers (a : Field ↪ R) (s : RegisterState R) (g : Grid) (B : ℕ) : Prop where
  parameter : ∀ f, s.bank (a (.inl f)) = g.parameter f
  width : Width a (width B) s

def seedCode (a : Field ↪ R) : List (Instruction R) :=
  [ins a .add (.inl .zero) (.inl .zero) (.inr (.point false)),
    ins a .add (.inl .zero) (.inl .zero) (.inr (.point true))]

def resetCode (a : Field ↪ R) (axis : Bool) : List (Instruction R) :=
  [ins a .add (.inl (.count axis)) (.inl .zero) (.inr (.remaining axis))]

def pointCode (a : Field ↪ R) (axis : Bool) : List (Instruction R) :=
  [ins a .sub (.inl (.count axis)) (.inr (.remaining axis)) (.inr (.index axis)),
    ins a .mul (.inr (.index axis)) (.inl (.step axis)) (.inr (.point axis))]

def decrementCode (a : Field ↪ R) (axis : Bool) : List (Instruction R) :=
  [ins a .sub (.inr (.remaining axis)) (.inl .one) (.inr (.remaining axis))]

omit [Fintype R] in
private theorem next_fits {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B : ℕ}
    (h : Registers a s g B) (op : AtanhOperation) (left right : Field) (destination : Variable)
    (hVal : BernsteinRatHeight (op.eval (s.bank (a left)) (s.bank (a right))) (width B)) :
    Fits (width B) (ins a op left right (.inr destination)) s ∧
      Registers a (s.next (ins a op left right (.inr destination))) g B := by
  have hw := width_next h.width op left right (.inr destination) hVal
  exact ⟨hw.1, ⟨fun f =>
    (next_ne a op left right (.inr destination) (.inl f) s Sum.inl_ne_inr).trans (h.parameter f), hw.2⟩⟩

omit [DecidableEq R] [Fintype R] in
private theorem fitsZero {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B : ℕ}
    (h : Registers a s g B) :
    BernsteinRatHeight (AtanhOperation.add.eval (s.bank (a (.inl .zero))) (s.bank (a (.inl .zero))))
      (width B) := by
  simp only [AtanhOperation.eval, h.parameter, Grid.parameter, add_zero]
  exact BernsteinRatHeight.zero.mono (Nat.zero_le _)

omit [Fintype R] in
theorem seed_fits {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B : ℕ} (h : Registers a s g B) :
    Routine.validTrace (fun i v => v.next i) (Fits (width B)) (seedCode a) s ∧
      Registers a (sequenceResult (seedCode a) s) g B := by
  have h1 := next_fits h .add (.inl .zero) (.inl .zero) (.point false) (fitsZero h)
  have h2 := next_fits h1.2 .add (.inl .zero) (.inl .zero) (.point true) (fitsZero h1.2)
  exact ⟨⟨h1.1, h2.1, trivial⟩, h2.2⟩

omit [Fintype R] in
theorem seed_zero {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B : ℕ} (h : Registers a s g B)
    (axis : Bool) : (sequenceResult (seedCode a) s).bank (a (.inr (.point axis))) = 0 := by
  have hZero : s.bank (a (.inl .zero)) = 0 := h.parameter .zero
  cases axis <;> simp [seedCode, sequenceResult_bank, ins, Instruction.execute, AtanhOperation.eval,
    Function.update, a.apply_eq_iff_eq, hZero]

omit [Fintype R] in
theorem reset_fits {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B : ℕ} (h : Registers a s g B)
    (bound : GridFits g B) (axis : Bool) :
    Routine.validTrace (fun i v => v.next i) (Fits (width B)) (resetCode a axis) s ∧
      Registers a (sequenceResult (resetCode a axis) s) g B := by
  have ho : BernsteinRatHeight (AtanhOperation.add.eval
      (s.bank (a (.inl (.count axis)))) (s.bank (a (.inl .zero)))) (width B) := by
    simp only [AtanhOperation.eval, h.parameter, Grid.parameter, add_zero]
    exact (BernsteinRatHeight.natCast (bound.count axis)).mono (by unfold width; omega)
  have hStep := next_fits h .add (.inl (.count axis)) (.inl .zero) (.remaining axis) ho
  exact ⟨⟨hStep.1, trivial⟩, hStep.2⟩

omit [Fintype R] in
theorem reset_remaining {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B : ℕ}
    (h : Registers a s g B) (axis : Bool) :
    (sequenceResult (resetCode a axis) s).bank (a (.inr (.remaining axis))) = (g.count axis : ℚ) := by
  rw [resetCode]
  change (s.next (ins a .add (.inl (.count axis)) (.inl .zero) (.inr (.remaining axis)))).bank
    (a (.inr (.remaining axis))) = _
  rw [next_eq]
  simp only [AtanhOperation.eval, h.parameter, Grid.parameter, add_zero]

omit [DecidableEq R] [Fintype R] in
private theorem point_index {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B k : ℕ}
    (h : Registers a s g B) (axis : Bool) (hk : k ≤ g.count axis)
    (hCounter : s.bank (a (.inr (.remaining axis))) = (k : ℚ)) :
    AtanhOperation.sub.eval (s.bank (a (.inl (.count axis)))) (s.bank (a (.inr (.remaining axis)))) =
      ((g.count axis - k : ℕ) : ℚ) := by
  change s.bank (a (.inl (.count axis))) - s.bank (a (.inr (.remaining axis))) = _
  rw [h.parameter, hCounter, Grid.parameter, Nat.cast_sub hk]

omit [Fintype R] in
theorem point_fits {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B k : ℕ}
    (h : Registers a s g B) (bound : GridFits g B) (axis : Bool) (hk : k ≤ g.count axis)
    (hCounter : s.bank (a (.inr (.remaining axis))) = (k : ℚ)) :
    Routine.validTrace (fun i v => v.next i) (Fits (width B)) (pointCode a axis) s ∧
      Registers a (sequenceResult (pointCode a axis) s) g B := by
  let t := s.next (ins a .sub (.inl (.count axis)) (.inr (.remaining axis)) (.inr (.index axis)))
  have hIndex := point_index h axis hk hCounter
  have hSmall : BernsteinRatHeight ((g.count axis - k : ℕ) : ℚ) B :=
    BernsteinRatHeight.natCast ((Nat.sub_le _ _).trans (bound.count axis))
  have hSub := next_fits h .sub (.inl (.count axis)) (.inr (.remaining axis)) (.index axis)
    (hIndex.symm ▸ hSmall.mono (show B ≤ width B by unfold width; omega))
  have hVal : t.bank (a (.inr (.index axis))) = ((g.count axis - k : ℕ) : ℚ) :=
    (next_eq a .sub (.inl (.count axis)) (.inr (.remaining axis)) (.inr (.index axis)) s).trans hIndex
  have ho : BernsteinRatHeight
      (AtanhOperation.mul.eval (t.bank (a (.inr (.index axis)))) (t.bank (a (.inl (.step axis)))))
      (width B) := by
    change BernsteinRatHeight (t.bank (a (.inr (.index axis))) * t.bank (a (.inl (.step axis)))) (width B)
    rw [hVal, hSub.2.parameter, Grid.parameter]
    exact (hSmall.mul (bound.step axis)).mono (by unfold width; omega)
  have hMul := next_fits hSub.2 .mul (.inr (.index axis)) (.inl (.step axis)) (.point axis) ho
  exact ⟨⟨hSub.1, hMul.1, trivial⟩, hMul.2⟩

omit [Fintype R] in
theorem point_value {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B k : ℕ}
    (h : Registers a s g B) (axis : Bool) (hk : k ≤ g.count axis)
    (hCounter : s.bank (a (.inr (.remaining axis))) = (k : ℚ)) :
    (sequenceResult (pointCode a axis) s).bank (a (.inr (.point axis))) = g.point axis (g.count axis - k) := by
  have hI := point_index h axis hk hCounter
  let t := s.next (ins a .sub (.inl (.count axis)) (.inr (.remaining axis)) (.inr (.index axis)))
  have hVal : t.bank (a (.inr (.index axis))) = ((g.count axis - k : ℕ) : ℚ) :=
    (next_eq a .sub (.inl (.count axis)) (.inr (.remaining axis)) (.inr (.index axis)) s).trans hI
  have hStep : t.bank (a (.inl (.step axis))) = g.step axis :=
    (next_ne a .sub (.inl (.count axis)) (.inr (.remaining axis)) (.inr (.index axis)) (.inl (.step axis))
      s Sum.inl_ne_inr).trans (h.parameter (.step axis))
  change (t.next (ins a .mul (.inr (.index axis)) (.inl (.step axis)) (.inr (.point axis)))).bank
    (a (.inr (.point axis))) = _
  rw [next_eq]
  change t.bank (a (.inr (.index axis))) * t.bank (a (.inl (.step axis))) = _
  rw [hVal, hStep, Grid.point]

omit [DecidableEq R] [Fintype R] in
private theorem decrement_value {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B k : ℕ}
    (h : Registers a s g B) (axis : Bool)
    (hCounter : s.bank (a (.inr (.remaining axis))) = ((k + 1 : ℕ) : ℚ)) :
    AtanhOperation.sub.eval (s.bank (a (.inr (.remaining axis)))) (s.bank (a (.inl .one))) = (k : ℚ) := by
  change s.bank (a (.inr (.remaining axis))) - s.bank (a (.inl .one)) = _
  rw [hCounter, h.parameter, Grid.parameter, Nat.cast_succ, add_sub_cancel_right]

omit [Fintype R] in
theorem decrement_fits {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B k : ℕ}
    (h : Registers a s g B) (bound : GridFits g B) (axis : Bool) (hk : k < g.count axis)
    (hCounter : s.bank (a (.inr (.remaining axis))) = ((k + 1 : ℕ) : ℚ)) :
    Routine.validTrace (fun i v => v.next i) (Fits (width B)) (decrementCode a axis) s ∧
      Registers a (sequenceResult (decrementCode a axis) s) g B := by
  have ho : BernsteinRatHeight (AtanhOperation.sub.eval
      (s.bank (a (.inr (.remaining axis)))) (s.bank (a (.inl .one)))) (width B) := by
    rw [decrement_value h axis hCounter]
    exact (BernsteinRatHeight.natCast (hk.le.trans (bound.count axis))).mono (by unfold width; omega)
  have hStep := next_fits h .sub (.inr (.remaining axis)) (.inl .one) (.remaining axis) ho
  exact ⟨⟨hStep.1, trivial⟩, hStep.2⟩

omit [Fintype R] in
theorem decrement_remaining {a : Field ↪ R} {s : RegisterState R} {g : Grid} {B k : ℕ}
    (h : Registers a s g B) (axis : Bool)
    (hCounter : s.bank (a (.inr (.remaining axis))) = ((k + 1 : ℕ) : ℚ)) :
    (sequenceResult (decrementCode a axis) s).bank (a (.inr (.remaining axis))) = (k : ℚ) := by
  change (s.next (ins a .sub (.inr (.remaining axis)) (.inl .one) (.inr (.remaining axis)))).bank
    (a (.inr (.remaining axis))) = _
  exact (next_eq a .sub (.inr (.remaining axis)) (.inl .one) (.inr (.remaining axis)) s).trans
    (decrement_value h axis hCounter)

omit [Fintype R] in
theorem preserves (code : List (Instruction R)) (s : RegisterState R) (r : R)
    (hr : ∀ i ∈ code, r ≠ i.destination) :
    (sequenceResult code s).bank r = s.bank r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    exact (ih (s.next i) (fun j hj => hr j (List.mem_cons_of_mem _ hj))).trans
      (i.execute_other s.bank (hr i List.mem_cons_self))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyProducer
