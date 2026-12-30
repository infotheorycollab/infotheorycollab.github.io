import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryComparisonWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerContext

/-! # Timed finite-stack comparison of loaded binary operands -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryComparison

open StateTransition Turing TimedTransducer

inductive Stack where
  | left | right | output
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.left, .right, .output}, by intro k; cases k <;> simp⟩

abbrev Alphabet (_ : Stack) := Bool
abbrev Local := Ordering × Option Bool × Option Bool
abbrev Code := TM2.Stmt Alphabet Unit Local

def accepts (order : Ordering) : Bool := order != .gt

private def program : Code :=
  .pop .left (fun state bit => (state.1, bit, none))
    (.pop .right (fun state bit => (state.1, state.2.1, bit))
      (.branch (fun state => state.2.1.isNone && state.2.2.isNone)
        (.push .output (fun state => accepts state.1) (.load (fun _ => (.eq, none, none)) .halt))
        (.load (fun state => (compareColumn state.1 (state.2.1.getD false) (state.2.2.getD false), none, none))
          (.goto (fun _ => ())))))

/-- The comparator operates on two loaded stacks and returns one Boolean. -/
def machine : FinTM2 where
  K := Stack
  k₀ := .left
  k₁ := .output
  Γ := Alphabet
  Λ := Unit
  main := ()
  σ := Local
  initialState := (.eq, none, none)
  m := fun _ => program

theorem finiteAlphabet (k : machine.K) : Finite (machine.Γ k) :=
  inferInstanceAs (Finite Bool)

private def tape (left right output : List Bool) : ∀ k, List (Alphabet k)
  | .left => left
  | .right => right
  | .output => output

def loaded (order : Ordering) (left right : List Bool) : machine.Cfg :=
  ⟨some (), (order, none, none), tape left right []⟩

private theorem result_eq (result : Bool) :
    haltList machine [result] = ⟨none, (.eq, none, none), tape [] [] [result]⟩ := by
  simp only [haltList, machine]
  congr 1
  funext k
  cases k <;> simp [tape]
  rfl

private theorem step_done (order : Ordering) :
    machine.step (loaded order [] []) = some (haltList machine [accepts order]) := by
  rw [result_eq]
  simp [loaded, machine, program, tape, TM2.step, TM2.stepAux, Function.update]
  congr 2
  funext k
  cases k <;> simp [Function.update, tape]

private theorem step_column (order : Ordering) (left right : List Bool)
    (h : left ≠ [] ∨ right ≠ []) :
    machine.step (loaded order left right) =
      some (loaded (compareColumn order (left.head?.getD false) (right.head?.getD false))
        left.tail right.tail) := by
  cases left <;> cases right
  · simp at h
  all_goals
    simp [loaded, machine, program, tape, TM2.step, TM2.stepAux, Function.update]
    congr 2
    funext k
    cases k <;> simp [Function.update, tape]

/-- From loaded operands, process one digit pair per transition and then emit the result. -/
def loadedWordsInTime (order : Ordering) (left right : List Bool) :
    EvalsToInTime machine.step (loaded order left right)
      (some (haltList machine [accepts (compareWords order left right).1]))
      (max left.length right.length + 1) := by
  induction left generalizing order right with
  | nil =>
    induction right generalizing order with
    | nil =>
      simpa only [compareWords, List.length_nil, Nat.max_zero] using oneStep (step_done order)
    | cons y ys ih =>
      have hStep := oneStep (step_column order [] (y :: ys) (Or.inr (by simp)))
      change EvalsToInTime machine.step (loaded order [] (y :: ys))
        (some (loaded (compareColumn order false y) [] ys)) 1 at hStep
      simpa only [compareWords, List.length_nil, List.length_cons, Nat.zero_max,
        Nat.add_comm 1 (ys.length + 1)] using thenRun hStep (ih (compareColumn order false y))
  | cons x xs ih =>
    cases right with
    | nil =>
      have hStep := oneStep (step_column order (x :: xs) [] (Or.inl (by simp)))
      change EvalsToInTime machine.step (loaded order (x :: xs) [])
        (some (loaded (compareColumn order x false) xs [])) 1 at hStep
      simpa only [compareWords, List.length_nil, List.length_cons, Nat.max_zero,
        Nat.add_comm 1 (xs.length + 1)] using thenRun hStep (ih (compareColumn order x false) [])
    | cons y ys =>
      have hStep := oneStep (step_column order (x :: xs) (y :: ys) (Or.inl (by simp)))
      change EvalsToInTime machine.step (loaded order (x :: xs) (y :: ys))
        (some (loaded (compareColumn order x y) xs ys)) 1 at hStep
      simpa only [compareWords, List.length_cons, Nat.add_max_add_right,
        Nat.add_comm 1 (max xs.length ys.length + 1)] using
        thenRun hStep (ih (compareColumn order x y) ys)

private theorem accepts_compareValues (a b : ℕ) : accepts (compareValues .eq a b) = decide (a ≤ b) := by
  by_cases h₁ : a < b
  · simp [compareValues, accepts, h₁, h₁.le]
  by_cases h₂ : b < a
  · simp [compareValues, accepts, h₁, h₂, not_le_of_gt h₂]
  have h : a = b := by omega
  simp [compareValues, accepts, h]

/-- The bit output on loaded canonical numerals is their natural-number
order, within a linear number of machine transitions. -/
def loadedNatInTime (a b : ℕ) :
    EvalsToInTime machine.step (loaded .eq (Computability.encodeNat a) (Computability.encodeNat b))
      (some (haltList machine [decide (a ≤ b)]))
      (max (Computability.encodeNat a).length (Computability.encodeNat b).length + 1) := by
  have h := loadedWordsInTime .eq (Computability.encodeNat a) (Computability.encodeNat b)
  simpa only [(compareWords_encoded a b).1, accepts_compareValues] using h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryComparison
