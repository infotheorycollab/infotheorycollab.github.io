import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.AlgorithmScanCounts
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdInnerDecision

/-! Cache the inner decisions and count the remaining outer decoder calls. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Each block is decoded once and keeps its nearest symbol and distance. -/
def scaledGmdBlockTable {F : Type*} [Field F] {k m n : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (received : Fin n × Fin m → ZMod 2) : Vector (F × ℕ) n :=
  Vector.ofFn fun i =>
    let block := fun j => received (i, j)
    let hard := gmdHardDecision iso G block
    (hard, hammingDist (innerEncode G (iso hard)) block)

@[simp]
theorem scaledGmdBlockTable_getElem {F : Type*} [Field F] {k m n : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (received : Fin n × Fin m → ZMod 2) (i : Fin n) :
    (scaledGmdBlockTable iso G received)[i.val] =
      let block := fun j => received (i, j)
      let hard := gmdHardDecision iso G block
      (hard, hammingDist (innerEncode G (iso hard)) block) := by
  simp [scaledGmdBlockTable]

/-- Return the decoded word, the number of inner candidate comparisons, and
the number of outer decoder calls. -/
def scaledGmdDecodeCounted {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) (din radius : ℕ)
    (received : Fin n × Fin m → ZMod 2) (outerDecode : (Fin n → Option F) → Option C.code) :
    Option C.code × ℕ × ℕ :=
  let table := scaledGmdBlockTable iso G received
  let hard := fun i : Fin n => table[i.val].1
  let dist := fun i : Fin n => table[i.val].2
  let decode := fun j => outerDecode (scaledGmdOuterInput α hard dist din j)
  let accept := fun f : C.code => decide (hammingDist (flatScaledEncoder iso G C α f) received ≤ radius)
  let result := countedFindSome (fun j => (decode j).filter accept) (List.range din)
  (result.1, n * (List.finRange (2 ^ k)).length, result.2)

/-- The cached decoder agrees with the proved GMD algorithm, evaluates each
field symbol once per block, and makes at most one outer decoder call per
integer reliability threshold. -/
theorem scaledGmdDecodeCounted_spec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g din radius : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (C : AbstractAGCode F n K g) (α : Fin n → F)
    (received : Fin n × Fin m → ZMod 2) (outerDecode : (Fin n → Option F) → Option C.code)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → din ≤ hammingWt (innerEncode G a)) :
    let result := scaledGmdDecodeCounted iso G C α din radius received outerDecode
    result.1 = scaledGmdDecode iso G C α din radius received outerDecode ∧
    result.2.1 = n * Fintype.card F ∧ result.2.2 ≤ m := by
  obtain ⟨hAlphabet, hCutoff⟩ := scaledGmd_search_bounds iso G hInner
  rw [List.length_range] at hCutoff
  let hard := fun i : Fin n => gmdHardDecision iso G (fun j => received (i, j))
  let dist := fun i : Fin n => hammingDist (innerEncode G (iso (hard i))) (fun j => received (i, j))
  let call := fun j => outerDecode (scaledGmdOuterInput α hard dist din j)
  let accept := fun f : C.code => decide (hammingDist (flatScaledEncoder iso G C α f) received ≤ radius)
  obtain ⟨hOutput, hCalls⟩ := gmdSweep_call_bound din call accept
  simpa only [scaledGmdDecodeCounted, scaledGmdDecode, scaledGmdBlockTable_getElem,
    hard, dist, call, accept, hAlphabet] using
      And.intro hOutput (And.intro (rfl : n * Fintype.card F = n * Fintype.card F) (hCalls.trans hCutoff))

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``scaledGmdBlockTable_getElem, ``scaledGmdDecodeCounted_spec] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
