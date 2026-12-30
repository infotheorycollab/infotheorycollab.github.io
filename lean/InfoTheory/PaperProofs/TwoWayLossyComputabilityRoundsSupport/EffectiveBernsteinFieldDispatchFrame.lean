import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldInputFrames
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStreamField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinDecoderScratchFrames

/-! # Outer field dispatch keeps the fixed inputs and writes only to scratch -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register Protected dimension output flatView flatWidth rowView guardedRow
  persistent dispatchGuard)
open BernsteinRowContinuation (Mode)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B : ℕ}

omit [DecidableEq R] [Fintype R] in
theorem core_mem_scratch (e : Bank k l ↪ R) {r : R} (h : r ∈ BernsteinFieldBank.scratch (core e)) :
    r ∈ scratch e := by
  unfold scratch
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

omit [DecidableEq R] [Fintype R] in
theorem outside_core_scratch (e : Bank k l ↪ R) {r : R} (h : r ∉ Set.range (core e)) :
    r ∉ BernsteinFieldBank.scratch (core e) := by
  intro mem
  unfold BernsteinFieldBank.scratch at mem
  obtain ⟨f, _, eq⟩ := List.mem_map.mp mem
  exact h ⟨f, eq⟩

omit [DecidableEq R] [Fintype R] in
theorem dispatchGuard_mem_scratch (e : Bank k l ↪ R) (m : Mode) :
    dispatchGuard (core e) m ∈ scratch e := by
  rw [BernsteinFieldBank.dispatchGuard_word]
  exact core_mem_scratch e (BernsteinFieldBank.dispatchGuard_mem_scratch _ _)

theorem encoderReady_preserves_outside_scratch (e : Bank k l ↪ R) {s : RegisterState R} {i : ℕ}
    (load : LPFlatField.Loaded (flatView (core e)) s ((n + 1) ^ dimension k l) i B (flatWidth B))
    {r : R} (outside : r ∉ scratch e) : (encoderReady e s B).bank r = s.bank r :=
  (LPFieldDispatch.guard_other (dispatch e) _ r (fun m eq => by
    apply outside
    rw [eq]
    exact dispatchGuard_mem_scratch e m)).trans
    (BernsteinFieldBank.flat_preserves_outside_scratch (core e) load (fun h => outside (core_mem_scratch e h)))

theorem encoderReady_preserves_protected (e : Bank k l ↪ R) {s : RegisterState R} {i : ℕ}
    (load : LPFlatField.Loaded (flatView (core e)) s ((n + 1) ^ dimension k l) i B (flatWidth B))
    (r : Register k l) (p : Protected r) : (encoderReady e s B).bank (core e r) = s.bank (core e r) := by
  refine (LPFieldDispatch.guard_other (dispatch e) _ _ ?_).trans
    (BernsteinFieldBank.flat_preserves_protected (core e) load p)
  intro m eq
  change core e r = dispatchGuard (core e) m at eq
  rw [BernsteinFieldBank.dispatchGuard_word] at eq
  have h := (core e).injective eq
  subst r
  exact p

theorem rowReady_preserves_outside_scratch (e : Bank k l ↪ R) {s : RegisterState R} {i C H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i C H K)
    {r : R} (outside : r ∉ scratch e) :
    (BernsteinRowField.ready (guardedRow (core e)) s H K).bank r = s.bank r := by
  refine (BernsteinRowField.ready_other _ _ _ _ ?_).trans
    (BernsteinFieldBank.row_preserves_outside_scratch (core e) load (fun h => outside (core_mem_scratch e h)))
  rintro rfl
  exact outside (core_mem_scratch e (BernsteinFieldBank.output_mem_scratch _))

theorem rowReady_preserves_outerGuard (e : Bank k l ↪ R) {s : RegisterState R} {i C H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i C H K) (m : Mode) :
    (BernsteinRowField.ready (guardedRow (core e)) s H K).bank ((dispatch e).guard m) =
      s.bank ((dispatch e).guard m) := by
  change (BernsteinRowField.ready (guardedRow (core e)) s H K).bank (dispatchGuard (core e) m) =
    s.bank (dispatchGuard (core e) m)
  rw [BernsteinFieldBank.dispatchGuard_word]
  exact (BernsteinRowField.ready_other _ _ _ _ (fun eq => by cases (core e).injective eq)).trans
    (BernsteinRowContinuation.result_preservesOutside load (BernsteinFieldBank.dispatchGuard_outside_row _ _))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
