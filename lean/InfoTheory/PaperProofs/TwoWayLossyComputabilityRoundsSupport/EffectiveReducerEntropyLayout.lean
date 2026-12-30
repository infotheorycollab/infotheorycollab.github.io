import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyQueries
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyVisitReady

/-! # Finite register wiring for fixed-alphabet cut-set evaluation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

namespace ReducerEntropyQueries

instance (k l : ℕ) : Fintype (Query k l) := Fintype.ofEquiv
  ((Fin k × Fin l) ⊕ (Fin l ⊕ Fin k))
  { toFun := fun
      | .inl z => .joint z
      | .inr (.inl y) => .col y
      | .inr (.inr x) => .row x
    invFun := fun
      | .joint z => .inl z
      | .col y => .inr (.inl y)
      | .row x => .inr (.inr x)
    left_inv := fun f => by rcases f with z | (y | x) <;> rfl
    right_inv := fun q => by cases q <;> rfl }

end ReducerEntropyQueries

namespace ReducerEntropyLayout

open ReducerEntropyQueries (Query)
open ReducerEntropyMassVisit (WeightField LogField RoundField)

abbrev Local := LogField ⊕ (RoundField ⊕ Bool)

/-- The read-only source and constants precede the three sums. Each query has
its own finite log, mass, and rounding cells. -/
abbrev Register (k l : ℕ) := ((Fin k × Fin l) ⊕ Fin 6) ⊕ (Fin 3 ⊕ (Query k l × Local))

instance (k l : ℕ) : DecidableEq (Register k l) := by
  letI : DecidableEq Local := inferInstanceAs (DecidableEq (LogField ⊕ (RoundField ⊕ Bool)))
  letI : DecidableEq (Query k l × Local) := inferInstance
  exact inferInstanceAs (DecidableEq (((Fin k × Fin l) ⊕ Fin 6) ⊕ (Fin 3 ⊕ (Query k l × Local))))

instance (k l : ℕ) : Fintype (Register k l) :=
  inferInstanceAs (Fintype (((Fin k × Fin l) ⊕ Fin 6) ⊕ (Fin 3 ⊕ (Query k l × Local))))

variable {k l : ℕ}

abbrev probability : (Fin k × Fin l) ↪ Register k l :=
  Function.Embedding.inl.trans Function.Embedding.inl

abbrev constant (i : Fin 6) : Register k l := .inl (.inr i)
abbrev sum (i : Fin 3) : Register k l := .inr (.inl i)
abbrev localAt (q : Query k l) (f : Local) : Register k l := .inr (.inr (q, f))
abbrev mass (q : Query k l) : Register k l := localAt q (.inr (.inr false))
abbrev scratch (q : Query k l) : Register k l := localAt q (.inr (.inr true))

def weight (q : Query k l) (pass : Fin 3) : WeightField ↪ Register k l where
  toFun
    | .mass => mass q
    | .logarithm => localAt q (.inr (.inl (.inl DyadicRounding.output)))
    | .zero => constant 0
    | .sum => sum pass
    | .scratch => scratch q
  inj' := by intro a b h; cases a <;> cases b <;> cases h <;> rfl

def logarithm (q : Query k l) : LogField ↪ Register k l where
  toFun f := localAt q (.inl f)
  inj' := by intro a b h; cases h; rfl

def preamble (q : Query k l) : ReducerLogPreparation.InputField ↪ Register k l where
  toFun
    | .zero => constant 0
    | .one => constant 1
    | .two => constant 2
    | .mass => mass q
    | .terms => constant 4
  inj' := by intro a b h; cases a <;> cases b <;> cases h <;> rfl

def rounding (q : Query k l) (upper : Bool) : RoundField ↪ Register k l where
  toFun f :=
    if f = .inl DyadicRounding.input then logarithm q (ReducerRoundedLog.endpointField (!upper))
    else localAt q (.inr (.inl f))
  inj' := by
    intro a b h
    by_cases ha : a = .inl DyadicRounding.input <;>
      by_cases hb : b = .inl DyadicRounding.input
    · exact ha.trans hb.symm
    · simp only [ha, hb, ite_true, ite_false, logarithm] at h
      cases h
    · simp only [ha, hb, ite_true, ite_false, logarithm] at h
      cases h
    · simp only [ha, hb, ite_false] at h
      cases h
      rfl

@[simp] theorem rounding_input (q : Query k l) (upper : Bool) :
    rounding q upper (.inl DyadicRounding.input) = logarithm q (ReducerRoundedLog.endpointField (!upper)) := by
  change (if (Sum.inl DyadicRounding.input : RoundField) = .inl DyadicRounding.input
    then logarithm q (ReducerRoundedLog.endpointField (!upper))
    else localAt q (.inr (.inl (.inl DyadicRounding.input)))) = _
  exact ite_eq_left rfl

theorem rounding_other (q : Query k l) (upper : Bool) (f : RoundField)
    (hf : f ≠ .inl DyadicRounding.input) : rounding q upper f = localAt q (.inr (.inl f)) := by
  change (if f = .inl DyadicRounding.input then _ else _) = _
  exact ite_eq_right hf

def layout (q : Query k l) (pass : Fin 3) (upper : Bool)
    (sources : List (Register k l) := []) : ReducerEntropyMassVisit.Layout (Register k l) where
  source := sources
  scale := constant 3
  weight := weight q pass
  initial := preamble q
  log := logarithm q
  round := rounding q upper

theorem layout_wiring (q : Query k l) (pass : Fin 3) (upper : Bool)
    (sources : List (Register k l) := []) :
    ReducerEntropyMassVisit.Wiring (layout q pass upper sources) upper := by
  constructor
  · rfl
  · intro f hf
    cases f <;> first | exact (hf rfl).elim | rintro ⟨⟩
  · intro i f
    cases i <;> rintro ⟨⟩
  · intro f
    rintro ⟨⟩
  · exact rounding_input q upper
  · intro f hf
    change rounding q upper f ≠ mass q ∧ ∀ t, rounding q upper f ≠ logarithm q t
    rw [rounding_other q upper f hf]
    constructor
    · rintro ⟨⟩
    · intro t
      rintro ⟨⟩

/-- A fixed query reads a slice of the original source table without copying
its source fields. -/
def queryLayout (q : Query k l) (i : Fin 3) (upper : Bool) :
    ReducerEntropyMassVisit.Layout (Register k l) :=
  layout q i upper ((ReducerEntropyQueries.cells q).map probability)

open RationalRegisters

/-- A completed term only changes its own work fields and its pass's sum.
The source and all not-yet-visited work areas remain canonical. -/
theorem visit_other (q : Query k l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register k l))
    (H bits : ℕ) {r : Register k l} (hSum : r ≠ sum i) (hLocal : ∀ f, r ≠ localAt q f) :
    (ReducerEntropyMassVisit.result (queryLayout q i upper) s H bits upper).bank r = s.bank r := by
  apply ReducerEntropyMassVisit.result_other
  · exact hLocal (.inr (.inr false))
  · exact hLocal (.inr (.inr true))
  · exact hSum
  · intro f
    exact hLocal (.inl f)
  · intro f
    change r ≠ rounding q upper f
    change r ≠ (if f = .inl DyadicRounding.input then logarithm q (ReducerRoundedLog.endpointField (!upper))
      else localAt q (.inr (.inl f)))
    split
    · exact hLocal (.inl (ReducerRoundedLog.endpointField (!upper)))
    · exact hLocal (.inr (.inl f))

theorem visit_probability (q : Query k l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register k l))
    (H bits : ℕ) (z : Fin k × Fin l) :
    (ReducerEntropyMassVisit.result (queryLayout q i upper) s H bits upper).bank (probability z) = s.bank (probability z) :=
  visit_other q i upper s H bits (by rintro ⟨⟩) (by intro f; rintro ⟨⟩)

theorem visit_constant (q : Query k l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register k l))
    (H bits : ℕ) (c : Fin 6) :
    (ReducerEntropyMassVisit.result (queryLayout q i upper) s H bits upper).bank (constant c) = s.bank (constant c) :=
  visit_other q i upper s H bits (by rintro ⟨⟩) (by intro f; rintro ⟨⟩)

theorem visit_unvisited (q t : Query k l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register k l))
    (H bits : ℕ) (f : Local) (separate : t ≠ q) :
    (ReducerEntropyMassVisit.result (queryLayout q i upper) s H bits upper).bank (localAt t f) = s.bank (localAt t f) :=
  visit_other q i upper s H bits (by rintro ⟨⟩) (by intro g eq; exact separate (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))))

theorem visit_other_sum (q : Query k l) (i j : Fin 3) (upper : Bool) (s : RegisterState (Register k l))
    (H bits : ℕ) (separate : j ≠ i) :
    (ReducerEntropyMassVisit.result (queryLayout q i upper) s H bits upper).bank (sum j) = s.bank (sum j) :=
  visit_other q i upper s H bits (by intro eq; exact separate (Sum.inl.inj (Sum.inr.inj eq)))
    (by intro f; rintro ⟨⟩)

end ReducerEntropyLayout
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
