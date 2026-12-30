import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdThreshold
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalGreedy

/-! Evaluation counts for rational selection and outer decoder calls. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Count the score evaluations in the same scan as `rationalBestColumn`. -/
def rationalBestColumnCounted {q : ℕ} (hq : 0 < q) (score : Fin q → ℚ) : Fin q × ℕ :=
  let candidates := (List.finRange q).map fun j => (j, score j)
  (((candidates.argmin Prod.snd).map Prod.fst).getD ⟨0, hq⟩, candidates.length)

@[simp]
theorem rationalBestColumnCounted_eq {q : ℕ} (hq : 0 < q) (score : Fin q → ℚ) :
    rationalBestColumnCounted hq score = (rationalBestColumn hq score, q) := by
  simp [rationalBestColumnCounted, rationalBestColumn]

/-- Accumulate the score count at each step of deterministic selection. -/
def rationalGreedyExtendCounted {q : ℕ} (hq : 0 < q) (score : List (Fin q) → ℚ) :
    ℕ → List (Fin q) → List (Fin q) × ℕ
  | 0, columns => (columns, 0)
  | steps + 1, columns =>
    let selected := rationalBestColumnCounted hq (fun j => score (columns ++ [j]))
    let output := rationalGreedyExtendCounted hq score steps (columns ++ [selected.1])
    (output.1, selected.2 + output.2)

theorem rationalGreedyExtendCounted_eq {q : ℕ} (hq : 0 < q) (score : List (Fin q) → ℚ)
    (steps : ℕ) (columns : List (Fin q)) :
    rationalGreedyExtendCounted hq score steps columns =
      (rationalGreedyExtend hq score steps columns, steps * q) := by
  induction steps generalizing columns with
  | zero => simp [rationalGreedyExtendCounted, rationalGreedyExtend]
  | succ steps ih =>
    simp [rationalGreedyExtendCounted, rationalGreedyExtend, ih, Nat.succ_mul, Nat.add_comm]

/-- Return the first successful reply and the number of calls visited. -/
def countedFindSome {A B : Type*} (call : A → Option B) : List A → Option B × ℕ
  | [] => (none, 0)
  | a :: rest =>
    match call a with
    | some b => (some b, 1)
    | none => let outcome := countedFindSome call rest; (outcome.1, outcome.2 + 1)

theorem countedFindSome_spec {A B : Type*} (call : A → Option B) (candidates : List A) :
    let outcome := countedFindSome call candidates
    outcome.1 = candidates.findSome? call ∧ outcome.2 ≤ candidates.length := by
  induction candidates with
  | nil => simp [countedFindSome]
  | cons a rest ih =>
    cases h : call a with
    | none => simpa [countedFindSome, List.findSome?, h] using ih
    | some b => simp [countedFindSome, List.findSome?, h]

/-- The GMD sweep uses at most one outer decoder call per threshold. -/
theorem gmdSweep_call_bound {Message : Type*} (distance : ℕ) (decode : ℕ → Option Message)
    (accept : Message → Bool) :
    let outcome := countedFindSome (fun j => (decode j).filter accept) (List.range distance)
    outcome.1 = gmdSweep distance decode accept ∧ outcome.2 ≤ distance := by
  simpa only [gmdSweep, List.length_range] using
    countedFindSome_spec (fun j => (decode j).filter accept) (List.range distance)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``rationalGreedyExtendCounted_eq, ``gmdSweep_call_bound] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
