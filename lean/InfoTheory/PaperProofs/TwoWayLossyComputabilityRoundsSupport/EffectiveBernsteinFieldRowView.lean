import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldColumnViews
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuationLayout

/-! # Exact aliases for the padded-row continuation in the field bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

open BernsteinRowContinuation (Side GuardCell)

variable {k l : ℕ} {R : Type}

private def rowSlot : BernsteinRowRegisters.Cell → Register k l
  | .ordinal => .flat .row
  | .columns => .persistent .columnCount
  | .leftCount => .persistent .leftDirections
  | .directions => .persistent .directionsPerPoint
  | .zero => .persistent .zero
  | .one => .persistent .one
  | .two => .persistent .two
  | .three => .persistent .three
  | .offset => .row .offset
  | .dividend => .row .dividend
  | .divisor => .row .divisor
  | .quotient => .row .quotient
  | .remainder => .row .remainder
  | .tag => .row .tag
  | .directionRank => .row .directionRank
  | .leftOffset => .row .leftOffset
  | .rightOffset => .row .rightOffset

private def rowAddress : BernsteinRowRegisters.Address (R := Register k l) :=
  ⟨rowSlot, by intro a b h; cases a <;> cases b <;> first | rfl | cases h⟩

private def rowIndexSlot : BernsteinIndexExecution.IndexField → Register k l
  | .inl f => .workspace .row f
  | .inr i => .row (![RowTemp.dividend, .divisor, .quotient, .remainder] i)

private def rowIndexAddress : BernsteinIndexExecution.IndexField ↪ Register k l where
  toFun := rowIndexSlot
  inj' := by
    rintro (f | i) (g | j) h
    · exact congrArg Sum.inl ((Register.workspace.inj h).2)
    · fin_cases j <;> cases h
    · fin_cases i <;> cases h
    · fin_cases i <;> fin_cases j <;> first | rfl | cases h

private def rankView (e : Register k l ↪ R) : BernsteinRowRegisters.DecoderLayout R where
  row := rowAddress.trans e
  euclidean := rowIndexAddress.trans e
  input_eq := rfl
  divisor_eq := rfl
  quotient_eq := rfl
  remainder_eq := rfl
  workspace_other := by
    intro f c h
    have hh := e.injective h
    cases c <;> cases hh

private def simplexSlot : BernsteinUnrankExecution.Field (dimension k l) → Register k l
  | .inl f => .workspace .simplex f
  | .inr (.inl ()) => .persistent .simplexBase
  | .inr (.inr (.inl i)) => Fin.cases (.row .quotient) Register.simplexResidual i
  | .inr (.inr (.inr i)) => .simplexDigit i

private def simplexAddress : BernsteinUnrankExecution.Field (dimension k l) ↪ Register k l where
  toFun := simplexSlot
  inj' := by
    rintro (w | (⟨⟩ | (i | p))) (z | (⟨⟩ | (j | q))) h
    all_goals
      (try cases i using Fin.cases) <;> (try cases j using Fin.cases) <;> simp_all [simplexSlot]

private theorem side_le (side : Side) : side.dimension k l ≤ directionDimension k l := by
  cases side
  · exact le_max_left _ _
  · exact le_max_right _ _

private def directionSlot (side : Side) : BernsteinUnrankExecution.Field (side.dimension k l) → Register k l
  | .inl f => .workspace .direction f
  | .inr (.inl ()) => .persistent .directionBase
  | .inr (.inr (.inl i)) => Fin.cases (.row .directionRank) (fun j => .directionResidual (j.castLE (side_le side))) i
  | .inr (.inr (.inr i)) => .directionDigit (i.castLE (side_le side))

private def directionAddress (side : Side) : BernsteinUnrankExecution.Field (side.dimension k l) ↪ Register k l where
  toFun := directionSlot side
  inj' := by
    rintro (w | (⟨⟩ | (i | p))) (z | (⟨⟩ | (j | q))) h
    all_goals
      (try cases i using Fin.cases) <;> (try cases j using Fin.cases) <;> simp_all [directionSlot]

private def validitySlot : BernsteinRowValidity.Cell → Register k l
  | .zero => .persistent .validationZero
  | .one => .persistent .validationOne
  | .two => .persistent .validationTwo
  | .grid => .persistent .grid
  | .directions => .persistent .directions
  | .maxDigit => .validation .maxDigit
  | .leftTotal => .validation .leftTotal
  | .rightTotal => .validation .rightTotal
  | .factor => .validation .factor
  | .product => .validation .product
  | .leftSlack => .validation .leftSlack
  | .rightSlack => .validation .rightSlack
  | .verdict => .validation .verdict

private def validityAddress : BernsteinRowValidity.Cell ↪ Register k l :=
  ⟨validitySlot, by intro a b h; cases a <;> cases b <;> first | rfl | cases h⟩

private def routingSlot : GuardCell → Register k l
  | .plain => .rowGuard 0
  | .left => .rowGuard 1
  | .right => .rowGuard 2

private def routingAddress : GuardCell ↪ Register k l :=
  ⟨routingSlot, by intro a b h; cases a <;> cases b <;> simp_all [routingSlot]⟩

/-- Classify the aliases relevant to proving that the continuation's own views overlap only at its rank inputs. -/
private inductive Region where
  | rank | simplexRank | directionRank | simplex | direction | validity | routing | other

private def region : Register k l → Region
  | .persistent .columnCount | .persistent .leftDirections | .persistent .directionsPerPoint
  | .persistent .zero | .persistent .one | .persistent .two | .persistent .three | .flat .row
  | .workspace .row _ => .rank
  | .row .quotient => .simplexRank
  | .row .directionRank => .directionRank
  | .row _ => .rank
  | .persistent .simplexBase | .workspace .simplex _ | .simplexResidual _ | .simplexDigit _ => .simplex
  | .persistent .directionBase | .workspace .direction _ | .directionResidual _ | .directionDigit _ => .direction
  | .persistent .validationZero | .persistent .validationOne | .persistent .validationTwo | .persistent .grid
  | .persistent .directions | .validation _ => .validity
  | .rowGuard _ => .routing
  | _ => .other

private def Region.isRank : Region → Prop
  | .rank | .simplexRank | .directionRank => True
  | _ => False

private def Region.isSimplex : Region → Prop
  | .simplex | .simplexRank => True
  | _ => False

private def Region.isDirection : Region → Prop
  | .direction | .directionRank => True
  | _ => False

private theorem row_region (c : BernsteinRowRegisters.Cell) : (region (rowSlot (k := k) (l := l) c)).isRank := by
  cases c <;> trivial

private theorem rowIndex_region (f : BernsteinIndexExecution.IndexField) :
    (region (rowIndexSlot (k := k) (l := l) f)).isRank := by
  rcases f with f | i
  · trivial
  · fin_cases i <;> trivial

private theorem simplex_region (f : BernsteinUnrankExecution.Field (dimension k l)) : (region (simplexSlot f)).isSimplex := by
  rcases f with w | (⟨⟩ | (i | i))
  · trivial
  · trivial
  · cases i using Fin.cases <;> trivial
  · trivial

private theorem simplex_nonrank (f : BernsteinUnrankExecution.Field (dimension k l))
    (hf : f ≠ BernsteinUnrankExecution.rank) : region (simplexSlot f) = .simplex := by
  rcases f with w | (⟨⟩ | (i | i))
  · rfl
  · rfl
  · cases i using Fin.cases
    · exact (hf rfl).elim
    · rfl
  · rfl

private theorem direction_region (side : Side) (f : BernsteinUnrankExecution.Field (side.dimension k l)) :
    (region (directionSlot side f)).isDirection := by
  rcases f with w | (⟨⟩ | (i | i))
  · trivial
  · trivial
  · cases i using Fin.cases <;> trivial
  · trivial

private theorem direction_nonrank (side : Side) (f : BernsteinUnrankExecution.Field (side.dimension k l))
    (hf : f ≠ BernsteinUnrankExecution.rank) : region (directionSlot side f) = .direction := by
  rcases f with w | (⟨⟩ | (i | i))
  · rfl
  · rfl
  · cases i using Fin.cases
    · exact (hf rfl).elim
    · rfl
  · rfl

private theorem validity_region (c : BernsteinRowValidity.Cell) :
    region (validitySlot (k := k) (l := l) c) = .validity := by cases c <;> rfl

private theorem routing_region (c : GuardCell) : region (routingSlot (k := k) (l := l) c) = .routing := by
  cases c <;> rfl

private theorem outsideTagged {F : Type} {P : Region → Prop} (e : Register k l ↪ R) (a : F ↪ Register k l)
    {r : Register k l} (ha : ∀ f, P (region (a f))) (hr : ¬ P (region r)) : e r ∉ Set.range (a.trans e) := by
  rintro ⟨f, he⟩
  exact hr ((e.injective he) ▸ ha f)

private theorem outsideRank (e : Register k l ↪ R) {r : Register k l} (h : ¬ (region r).isRank) :
    e r ∉ BernsteinRowContinuation.rankFootprint (rankView e) := by
  rintro (hr | hi)
  · exact outsideTagged (P := Region.isRank) e rowAddress row_region h hr
  · exact outsideTagged (P := Region.isRank) e rowIndexAddress rowIndex_region h hi

private theorem direction_not_simplex (side : Side) (f : BernsteinUnrankExecution.Field (side.dimension k l)) :
    ¬ (region (directionSlot side f)).isSimplex := by
  rcases f with w | (⟨⟩ | (i | i))
  · simp [directionSlot, region, Region.isSimplex]
  · simp [directionSlot, region, Region.isSimplex]
  · cases i using Fin.cases <;> simp [directionSlot, region, Region.isSimplex]
  · simp [directionSlot, region, Region.isSimplex]

/-- Wire rank, simplex, selected direction, validity, and mode guards on the same ambient bank. -/
def rowView (e : Register k l ↪ R) : BernsteinRowContinuation.Layout k l R where
  rank := rankView e
  simplex := simplexAddress.trans e
  direction := fun side => (directionAddress side).trans e
  validity := validityAddress.trans e
  routing := routingAddress.trans e
  simplex_rank := rfl
  direction_rank := fun side => rfl
  simplex_outside_rank := fun f hf => outsideRank e (r := simplexSlot f) (by simp [simplex_nonrank f hf, Region.isRank])
  direction_outside_rank := fun side f hf => outsideRank e (r := directionSlot side f) (by simp [direction_nonrank side f hf, Region.isRank])
  direction_outside_simplex := fun side f =>
    outsideTagged (P := Region.isSimplex) e simplexAddress simplex_region (direction_not_simplex side f)
  validity_outside_rank := fun c => outsideRank e (r := validitySlot c) (by simp [validity_region, Region.isRank])
  validity_outside_simplex := fun c =>
    outsideTagged (P := Region.isSimplex) e simplexAddress (r := validitySlot c) simplex_region
      (by simp [validity_region, Region.isSimplex])
  validity_outside_direction := fun side c =>
    outsideTagged (P := Region.isDirection) e (directionAddress side) (r := validitySlot c) (direction_region side)
      (by simp [validity_region, Region.isDirection])
  routing_outside_rank := fun c => outsideRank e (r := routingSlot c) (by simp [routing_region, Region.isRank])
  routing_outside_simplex := fun c =>
    outsideTagged (P := Region.isSimplex) e simplexAddress (r := routingSlot c) simplex_region
      (by simp [routing_region, Region.isSimplex])
  routing_outside_direction := fun side c =>
    outsideTagged (P := Region.isDirection) e (directionAddress side) (r := routingSlot c) (direction_region side)
      (by simp [routing_region, Region.isDirection])
  routing_outside_validity := fun c =>
    outsideTagged (P := fun x => x = .validity) e validityAddress (r := routingSlot c) validity_region (by simp [routing_region])

@[simp] theorem row_ordinal_alias (e : Register k l ↪ R) : (rowView e).rank.row .ordinal = (flatView e).address .row := rfl
@[simp] theorem box_row_alias (e : Register k l ↪ R) : boxView e .row = (rowView e).rank.row .remainder := rfl
@[simp] theorem box_side_alias (e : Register k l ↪ R) : boxView e .unsignedSide = (rowView e).rank.row .quotient := rfl
@[simp] theorem simplex_base (e : Register k l ↪ R) : (rowView e).simplex BernsteinUnrankExecution.base = persistent e .simplexBase := rfl
@[simp] theorem direction_base (e : Register k l ↪ R) (t : Side) :
    (rowView e).direction t BernsteinUnrankExecution.base = persistent e .directionBase := by rfl

private theorem outsideRowOfOther (e : Register k l ↪ R) {r : Register k l} (h : region r = .other) :
    e r ∉ (rowView e).footprint := by
  have hr := outsideRank e (r := r) (by simp [h, Region.isRank])
  have hs := outsideTagged (P := Region.isSimplex) e simplexAddress (r := r) simplex_region (by simp [h, Region.isSimplex])
  have hd (side : Side) := outsideTagged (P := Region.isDirection) e (directionAddress side) (r := r)
    (direction_region side) (by simp [h, Region.isDirection])
  have hv := outsideTagged (P := fun x => x = .validity) e validityAddress (r := r) validity_region (by simp [h])
  have hg := outsideTagged (P := fun x => x = .routing) e routingAddress (r := r) routing_region (by simp [h])
  change e r ∉ BernsteinRowContinuation.rankFootprint (rankView e) ∪ Set.range (simplexAddress.trans e) ∪
    (⋃ t, Set.range ((directionAddress t).trans e)) ∪ Set.range (validityAddress.trans e) ∪ Set.range (routingAddress.trans e)
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists]
  exact ⟨⟨⟨⟨hr, hs⟩, hd⟩, hv⟩, hg⟩

theorem output_outside_row (e : Register k l ↪ R) : output e ∉ (rowView e).footprint := outsideRowOfOther e rfl

theorem flat_column_outside_row (e : Register k l ↪ R) : (flatView e).address .column ∉ (rowView e).footprint :=
  outsideRowOfOther e rfl

theorem flat_tag_outside_row (e : Register k l ↪ R) : (flatView e).address .tag ∉ (rowView e).footprint :=
  outsideRowOfOther e rfl

theorem dispatchGuard_outside_row (e : Register k l ↪ R) (i : Fin 4) :
    e (.dispatchGuard i) ∉ (rowView e).footprint := outsideRowOfOther e rfl

theorem counter_ordinal_outside_row (e : Register k l ↪ R) : persistent e .ordinal ∉ (rowView e).footprint :=
  outsideRowOfOther e rfl

theorem counter_remaining_outside_row (e : Register k l ↪ R) : persistent e .remaining ∉ (rowView e).footprint :=
  outsideRowOfOther e rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
