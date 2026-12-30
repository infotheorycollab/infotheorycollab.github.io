import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldBank

/-! # Column, objective, and box register aliases of the shared field bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

open BernsteinFields

variable {k l : ℕ} {R : Type}

private def columnSlot : BernsteinUnrankExecution.Field (dimension k l) → Register k l
  | .inl f => .workspace .column f
  | .inr (.inl ()) => .persistent .columnBase
  | .inr (.inr (.inl i)) => Fin.cases (.flat .column) Register.columnResidual i
  | .inr (.inr (.inr i)) => .columnDigit i

private def columnAddress : ColumnView (dimension k l) (Register k l) where
  toFun := columnSlot
  inj' := by
    rintro (w | (⟨⟩ | (i | p))) (z | (⟨⟩ | (j | q))) h
    all_goals
      (try cases i using Fin.cases) <;> (try cases j using Fin.cases) <;> simp_all [columnSlot]

def columnView (e : Register k l ↪ R) : ColumnView (dimension k l) R := columnAddress.trans e

private def scalarSlot (r : BernsteinWeight.Register) : Register k l :=
  if hd : r = .degree then .persistent .degree
  else if ho : r = .one then .persistent .one
  else .tensor ⟨r, hd, ho⟩

private theorem scalarSlot_injective : Function.Injective (scalarSlot (k := k) (l := l)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [scalarSlot]

private def tensorSlot : BernsteinTensorWeight.Register (dimension k l) → Register k l
  | .inl r => scalarSlot r
  | .inr (.inl ()) => .output
  | .inr (.inr (.inl i)) => .uniform i
  | .inr (.inr (.inr i)) => .columnDigit i

private def tensorAddress : BernsteinTensorWeight.Register (dimension k l) ↪ Register k l where
  toFun := tensorSlot
  inj' := by
    rintro (a | (⟨⟩ | (i | i))) (b | (⟨⟩ | (j | j))) h
    · exact congrArg Sum.inl (scalarSlot_injective h)
    all_goals
      first
      | simpa [tensorSlot] using h
      | cases a <;> simp_all [tensorSlot, scalarSlot]
      | cases b <;> simp_all [tensorSlot, scalarSlot]

private theorem column_ne_persistent {p : Persistent} (hp : p ≠ .columnBase)
    (f : BernsteinUnrankExecution.Field (dimension k l)) : (columnSlot f : Register k l) ≠ .persistent p := by
  rcases f with w | (⟨⟩ | (i | i))
  · simp [columnSlot]
  · simp [columnSlot, Ne.symm hp]
  · cases i using Fin.cases <;> simp [columnSlot]
  · simp [columnSlot]

private theorem column_ne_uniform (i : Fin (dimension k l)) (f : BernsteinUnrankExecution.Field (dimension k l)) :
    columnSlot f ≠ Register.uniform i := by
  rcases f with w | (⟨⟩ | (j | j))
  · simp [columnSlot]
  · simp [columnSlot]
  · cases j using Fin.cases <;> simp [columnSlot]
  · simp [columnSlot]

private theorem tensor_ne_column_rank (r : BernsteinTensorWeight.Register (dimension k l)) :
    tensorSlot r ≠ (Register.flat .column : Register k l) := by
  rcases r with r | (⟨⟩ | (i | i))
  · cases r <;> simp [tensorSlot, scalarSlot]
  · simp [tensorSlot]
  · simp [tensorSlot]
  · simp [tensorSlot]

/-- Column words feed the objective tensor without a tape transfer. -/
def objectiveView (e : Register k l ↪ R) : ObjectiveLayout (dimension k l) R where
  column := columnView e
  tensor := tensorAddress.trans e
  shared_digit := fun _ => rfl
  degree_other := by
    rintro ⟨f, h⟩
    exact column_ne_persistent (by decide : Persistent.degree ≠ .columnBase) f (e.injective h)
  one_other := by
    rintro ⟨f, h⟩
    exact column_ne_persistent (by decide : Persistent.one ≠ .columnBase) f (e.injective h)
  point_other := by
    intro i
    rintro ⟨f, h⟩
    exact column_ne_uniform i f (e.injective h)
  rank_other := by
    rintro ⟨r, h⟩
    exact tensor_ne_column_rank r (e.injective h)

private def boxSlot : BernsteinBoxFields.Register → Register k l
  | .row => .row .remainder
  | .column => .flat .column
  | .unsignedSide => .row .quotient
  | .one => .persistent .one
  | .two => .persistent .two
  | .rankDifference => .box .rankDifference
  | .output => .output
  | .upper => .persistent .rewardUpper
  | .epsilon => .persistent .tolerance
  | .eight => .persistent .eight
  | .curvatureDenom => .persistent .curvatureDenominator
  | .reward => .box .reward
  | .joint => .box .joint
  | .columnEntropy => .box .columnEntropy
  | .rowEntropy => .box .rowEntropy
  | .loss₁ => .box .loss₁
  | .loss₂ => .box .loss₂
  | .penalty₁ => .persistent .penalty₁
  | .penalty₂ => .persistent .penalty₂
  | .productWork => .box .productWork

def boxView (e : Register k l ↪ R) : BoxView R :=
  (⟨boxSlot, by intro a b h; cases a <;> cases b <;> first | rfl | cases h⟩ :
    BoxView (Register k l)).trans e

@[simp] theorem objective_output (e : Register k l ↪ R) : (objectiveView e).output = output e := rfl
@[simp] theorem box_output (e : Register k l ↪ R) : boxOutput (boxView e) = output e := rfl
@[simp] theorem box_column (e : Register k l ↪ R) : boxView e .column = (flatView e).address .column := rfl
@[simp] theorem column_rank (e : Register k l ↪ R) : columnRank (columnView e) = (flatView e).address .column := rfl
@[simp] theorem column_base (e : Register k l ↪ R) : columnBase (columnView e) = persistent e .columnBase := rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
