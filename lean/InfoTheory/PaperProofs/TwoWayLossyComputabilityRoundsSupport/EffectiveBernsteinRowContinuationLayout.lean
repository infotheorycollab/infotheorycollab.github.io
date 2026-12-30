import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowModeDispatch
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowRankExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowValidityCorrespondence
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinUnrankExecution

/-! # Embeddable register view for padded Bernstein rows -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

inductive Side where
  | left | right
  deriving DecidableEq

def Side.dimension (k l : ℕ) : Side → ℕ
  | .left => k - 1
  | .right => l - 1

inductive GuardCell where
  | plain | left | right
  deriving DecidableEq

def rankFootprint {R : Type} (r : BernsteinRowRegisters.DecoderLayout R) : Set R :=
  Set.range r.row ∪ Set.range r.euclidean

/-- All operations share one ambient bank. The quotient and local direction rank sit directly in their unrank input slots. -/
structure Layout (k l : ℕ) (R : Type) where
  rank : BernsteinRowRegisters.DecoderLayout R
  simplex : BernsteinUnrankExecution.Field ((k - 1) + (l - 1)) ↪ R
  direction : (side : Side) → BernsteinUnrankExecution.Field (side.dimension k l) ↪ R
  validity : BernsteinRowValidity.Cell ↪ R
  routing : GuardCell ↪ R
  simplex_rank : simplex BernsteinUnrankExecution.rank = rank.row .quotient
  direction_rank : ∀ side, direction side BernsteinUnrankExecution.rank = rank.row .directionRank
  simplex_outside_rank : ∀ f, f ≠ BernsteinUnrankExecution.rank → simplex f ∉ rankFootprint rank
  direction_outside_rank : ∀ side f, f ≠ BernsteinUnrankExecution.rank → direction side f ∉ rankFootprint rank
  direction_outside_simplex : ∀ side f, direction side f ∉ Set.range simplex
  validity_outside_rank : ∀ c, validity c ∉ rankFootprint rank
  validity_outside_simplex : ∀ c, validity c ∉ Set.range simplex
  validity_outside_direction : ∀ side c, validity c ∉ Set.range (direction side)
  routing_outside_rank : ∀ c, routing c ∉ rankFootprint rank
  routing_outside_simplex : ∀ c, routing c ∉ Set.range simplex
  routing_outside_direction : ∀ side c, routing c ∉ Set.range (direction side)
  routing_outside_validity : ∀ c, routing c ∉ Set.range validity

variable {R : Type} {k l : ℕ}

/-- An enclosing coefficient or RHS register outside this footprint is untouched. -/
def Layout.footprint (L : Layout k l R) : Set R :=
  rankFootprint L.rank ∪ Set.range L.simplex ∪ (⋃ side, Set.range (L.direction side)) ∪
    Set.range L.validity ∪ Set.range L.routing

def Layout.simplexDigit (L : Layout k l R) (i : Fin ((k - 1) + (l - 1))) : R :=
  L.simplex (BernsteinUnrankExecution.digit i)

def Layout.directionDigit (L : Layout k l R) (side : Side) (i : Fin (side.dimension k l)) : R :=
  L.direction side (BernsteinUnrankExecution.digit i)

def Layout.leftDigits (L : Layout k l R) : List R :=
  List.ofFn fun i : Fin (k - 1) => L.simplexDigit (Fin.castAdd (l - 1) i)

def Layout.rightDigits (L : Layout k l R) : List R :=
  List.ofFn fun i : Fin (l - 1) => L.simplexDigit (Fin.natAdd (k - 1) i)

def Layout.directionDigits (L : Layout k l R) : Option Side → List R
  | none => []
  | some side => List.ofFn (L.directionDigit side)

/-- The validator reads exactly the digit slots loaded by the mixed-radix routines. -/
def Layout.validation (L : Layout k l R) (side : Option Side) : BernsteinRowValidity.Layout R where
  address := L.validity
  left := L.leftDigits
  right := L.rightDigits
  direction := L.directionDigits side
  left_other := by
    intro r hr hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨c, hc⟩ := hv
    exact L.validity_outside_simplex c ⟨_, hc.symm⟩
  right_other := by
    intro r hr hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨c, hc⟩ := hv
    exact L.validity_outside_simplex c ⟨_, hc.symm⟩
  direction_other := by
    cases side with
    | none => simp [Layout.directionDigits]
    | some side =>
      intro r hr hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨c, hc⟩ := hv
      exact L.validity_outside_direction side c ⟨_, hc.symm⟩

def Layout.guard (L : Layout k l R) : Mode → R
  | .box => L.rank.row .tag
  | .plain => L.routing .plain
  | .left => L.routing .left
  | .right => L.routing .right

private theorem rankField_ne {d : ℕ} (f : DyadicRounding.InputField) :
    (Sum.inl f : BernsteinUnrankExecution.Field d) ≠ BernsteinUnrankExecution.rank := Sum.inl_ne_inr

private theorem base_ne_rank {d : ℕ} :
    (BernsteinUnrankExecution.base : BernsteinUnrankExecution.Field d) ≠ BernsteinUnrankExecution.rank := by
  intro h
  exact Sum.inl_ne_inr (Sum.inr.inj h)

/-- These parameters are loaded only once and remain in their own register views. -/
structure UnrankLiterals {d : ℕ} (a : BernsteinUnrankExecution.Field d ↪ R)
    (s : RegisterState R) (base K : ℕ) : Prop where
  base_eq : s.bank (a BernsteinUnrankExecution.base) = base
  precision_eq : s.bank (a (.inl DyadicRounding.precisionField)) = 0
  height_eq : s.bank (a (.inl DyadicRounding.heightField)) = K
  zero_eq : s.bank (a (.inl (.inl (.inl .zero)))) = 0
  one_eq : s.bank (a (.inl (.inl (.inl .one)))) = 1
  two_eq : s.bank (a (.inl (.inl (.inl .two)))) = 2

theorem UnrankLiterals.congr {d : ℕ} {a : BernsteinUnrankExecution.Field d ↪ R}
    {before after : RegisterState R} {base K : ℕ} (h : UnrankLiterals a before base K)
    (keep : ∀ f, f ≠ BernsteinUnrankExecution.rank → after.bank (a f) = before.bank (a f)) :
    UnrankLiterals a after base K :=
  ⟨(keep _ base_ne_rank).trans h.base_eq, (keep _ (rankField_ne _)).trans h.precision_eq,
    (keep _ (rankField_ne _)).trans h.height_eq, (keep _ (rankField_ne _)).trans h.zero_eq,
    (keep _ (rankField_ne _)).trans h.one_eq, (keep _ (rankField_ne _)).trans h.two_eq⟩

theorem UnrankLiterals.loaded {d : ℕ} {a : BernsteinUnrankExecution.Field d ↪ R}
    {s : RegisterState R} {base K n : ℕ} (h : UnrankLiterals a s base K) (hWidth : BankFits K s)
    (hRank : s.bank (a BernsteinUnrankExecution.rank) = (n : ℚ)) : BernsteinUnrankExecution.Loaded a s n base K :=
  ⟨⟨h.base_eq, h.precision_eq, h.height_eq, h.zero_eq, h.one_eq, h.two_eq, ⟨hWidth.values, hWidth.held⟩⟩, hRank⟩

/-- The validation mesh registers and literal words. -/
structure ValidationLiterals (L : Layout k l R) (s : RegisterState R) (N J : ℕ) : Prop where
  zero_eq : s.bank (L.validity .zero) = 0
  one_eq : s.bank (L.validity .one) = 1
  two_eq : s.bank (L.validity .two) = 2
  grid_eq : s.bank (L.validity .grid) = N
  directions_eq : s.bank (L.validity .directions) = J

theorem ValidationLiterals.congr {L : Layout k l R} {before after : RegisterState R} {N J : ℕ}
    (h : ValidationLiterals L before N J) (keep : ∀ c, after.bank (L.validity c) = before.bank (L.validity c)) :
    ValidationLiterals L after N J :=
  ⟨(keep _).trans h.zero_eq, (keep _).trans h.one_eq, (keep _).trans h.two_eq,
    (keep _).trans h.grid_eq, (keep _).trans h.directions_eq⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
