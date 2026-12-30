import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRegisterMinimum

/-! # Exact minimum over a fixed list of stored reconstruction scores -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterMinimum

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev Candidate (best scratch : R) := {r : R // scratch ≠ r ∧ r ≠ best}

def visit {best scratch : R} (separate : scratch ≠ best) (candidate : Candidate best scratch) : Layout R :=
  ⟨candidate.val, best, scratch, candidate.prop.2, candidate.prop.1, separate⟩

def sweep {best scratch : R} (separate : scratch ≠ best) (candidates : List (Candidate best scratch))
    (s : RegisterState R) : RegisterState R := candidates.foldl (fun b c => output (visit separate c) b) s

def sweepWidth : ℕ → ℕ → ℕ
  | 0, B => B
  | n + 1, B => sweepWidth n (listHeight 1 B)

def sweepTime (solver : KhachiyanBinarySolver) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, B => time solver B + sweepTime solver n (listHeight 1 B)

structure SweepExecution (solver : KhachiyanBinarySolver) {best scratch : R} (separate : scratch ≠ best)
    (candidates : List (Candidate best scratch)) (s : RegisterState R) (B : ℕ) where
  run : (Routine.sequence (fun c => routine solver (visit separate c)) candidates).Runs (memory solver s)
    (memory solver (sweep separate candidates s)) (sweepTime solver candidates.length B)
  fits : BankFits (sweepWidth candidates.length B) (sweep separate candidates s)

/-- The candidate addresses are fixed by the alphabet size. The comparisons
operate on the current canonical rational scores. -/
def sweepInTime (solver : KhachiyanBinarySolver) {best scratch : R} (separate : scratch ≠ best)
    (candidates : List (Candidate best scratch)) (s : RegisterState R) {B : ℕ} (height : BankFits B s) :
    SweepExecution solver separate candidates s B := by
  induction candidates generalizing s B with
  | nil => exact ⟨Routine.idleInTime _, height⟩
  | cons c rest ih =>
    have first := inTime solver (visit separate c) s height
    have tail := ih _ (fits (visit separate c) s height)
    exact ⟨Routine.followedByInTime _ _ first tail.run, tail.fits⟩

omit [Fintype R] in
theorem sweep_exact {best scratch : R} (separate : scratch ≠ best) (candidates : List (Candidate best scratch))
    (s : RegisterState R) :
    (sweep separate candidates s).bank best =
      (candidates.map fun c => s.bank c.val).foldl min (s.bank best) := by
  induction candidates generalizing s with
  | nil => rfl
  | cons c rest ih =>
    let u := output (visit separate c) s
    change (sweep separate rest u).bank best = _
    rw [ih, List.map_cons, List.foldl_cons]
    have hBest : u.bank best = min (s.bank best) (s.bank c.val) := best_exact (visit separate c) s
    have others (q : Candidate best scratch) : u.bank q.val = s.bank q.val :=
      preserve (visit separate c) s q.val q.prop.1.symm q.prop.2
    simp only [hBest, others]

omit [Fintype R] in
theorem sweep_preserves {best scratch : R} (separate : scratch ≠ best)
    (candidates : List (Candidate best scratch)) (s : RegisterState R) (r : R)
    (hScratch : r ≠ scratch) (hBest : r ≠ best) : (sweep separate candidates s).bank r = s.bank r := by
  induction candidates generalizing s with
  | nil => rfl
  | cons c rest ih =>
    change (sweep separate rest (output (visit separate c) s)).bank r = _
    exact (ih _).trans (preserve (visit separate c) s r hScratch hBest)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterMinimum
