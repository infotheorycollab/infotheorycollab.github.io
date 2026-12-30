import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinAcceptedRow
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowField

/-! # Route an accepted constraint row to its typed field evaluator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinRowField

open BernsteinRowContinuation (Mode GuardWords typedMode activeMode dispatch dispatchBudget dispatchInTime)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

omit [DecidableEq R] [Fintype R] in
private theorem guard_in_row (a : Layout k l R) (m : Mode) : a.row.guard m ∈ a.row.footprint := by
  cases m with
  | box =>
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨.tag, rfl⟩))))
  | plain => exact Or.inr ⟨.plain, rfl⟩
  | left => exact Or.inr ⟨.left, rfl⟩
  | right => exact Or.inr ⟨.right, rfl⟩

theorem ready_guards (a : Layout k l R) (i : Fin (paddedBernsteinRowCount k l n N J))
    (s : RegisterState R) {B H K : ℕ} (load : BernsteinRowContinuation.Loaded a.row s n N J i.val B H K) :
    GuardWords a.row.guard (ready a s H K) (activeMode k l n J i.val) := by
  intro m
  have separated : a.row.guard m ≠ a.output := fun h => a.outputOutside (h ▸ guard_in_row a m)
  rw [ready_other a s H K separated, BernsteinRowContinuation.result_active load]
  exact BernsteinRowContinuation.body_guards load _ m

structure Client (solver : KhachiyanBinarySolver) (a : Layout k l R) (body : Mode → Routine (Alphabet solver R))
    (time : Mode → ℕ) (s : RegisterState R) (i : Fin (paddedBernsteinRowCount k l n N J)) (H K W : ℕ)
    (value : BernsteinLPRow k l n N J → ℚ) where
  output : BernsteinLPRow k l n N J → RegisterState R
  run : ∀ row, paddedBernsteinRow i = some row →
    BankFits (width a K) (ready a s H K) →
    (body (typedMode row)).Runs (memory solver (ready a s H K)) (memory solver (output row)) (time (typedMode row))
  fits : ∀ row, paddedBernsteinRow i = some row →
    BankFits (width a K) (ready a s H K) → BankFits W (output row)
  field : ∀ row, paddedBernsteinRow i = some row →
    BankFits (width a K) (ready a s H K) → (output row).bank a.output = value row
  guards : ∀ row, paddedBernsteinRow i = some row →
    GuardWords a.row.guard (output row) (typedMode row)

noncomputable def selected (i : Fin (paddedBernsteinRowCount k l n N J))
    (output : BernsteinLPRow k l n N J → RegisterState R) (zero : RegisterState R) : RegisterState R :=
  ((paddedBernsteinRow i).map output).getD zero

/-- The validated row first selects a single box, majorant, or left/right
curvature program. A rejected row takes the physically established zero. -/
noncomputable def dispatchRowInTime (solver : KhachiyanBinarySolver) (a : Layout k l R)
    (body : Mode → Routine (Alphabet solver R)) (cost : Mode → ℕ)
    (s : RegisterState R) (i : Fin (paddedBernsteinRowCount k l n N J)) {B H K W : ℕ}
    (load : BernsteinRowContinuation.Loaded a.row s n N J i.val B H K)
    (value : BernsteinLPRow k l n N J → ℚ) (client : Client solver a body cost s i H K W value) :
    (routine solver a (dispatch solver a.row.guard body)).Runs (memory solver s)
      (memory solver (result a i s H K (fun z => selected i client.output z)))
      (time solver a B H K (dispatchBudget cost)) ×
      PLift ((result a i s H K (fun z => selected i client.output z)).bank a.output =
        ((paddedBernsteinRow i).map value).getD 0 ∧
        BankFits (max W (width a K)) (result a i s H K (fun z => selected i client.output z))) := by
  have guards := ready_guards a i s load
  apply inTime solver a _ i s load _ value
  · intro accepted bank
    cases h : paddedBernsteinRow i with
    | none => simp [h] at accepted
    | some row =>
      have mode := BernsteinRowContinuation.accepted_mode i h
      rw [mode] at guards
      simpa only [selected, h, Option.map_some, Option.getD_some] using
        dispatchInTime solver a.row.guard body cost (typedMode row) _ _ guards (client.guards row h)
          (client.run row h bank)
  · intro row h bank
    simpa only [selected, h, Option.map_some, Option.getD_some] using
      And.intro (client.field row h bank) (client.fits row h bank)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinRowField
