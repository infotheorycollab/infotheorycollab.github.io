import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackParser

/-! The deterministic concatenation of the adaptive stack phrases
satisfies the incremental parsing rule. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The \`m\`th stored phrase, indexed from zero. -/
def adaptiveStackPhrase {s : ℕ} (feed : StackFeed s) (i : Fin s) (m : ℕ) : List (Fin s) :=
  let st := adaptiveStackRun feed i m
  stringPrefix (adaptiveSelectedWord feed st) (adaptiveSelectedDepth feed st)

/-- The physical string emitted by the specified number of insertions. -/
def adaptiveStackText {s : ℕ} (feed : StackFeed s) (i : Fin s) : ℕ → List (Fin s)
  | 0 => []
  | m + 1 => adaptiveStackText feed i m ++ adaptiveStackPhrase feed i m

@[simp] theorem adaptiveStackPhrase_length {s : ℕ} (feed : StackFeed s) (i : Fin s) (m : ℕ) :
    (adaptiveStackPhrase feed i m).length = adaptiveSelectedDepth feed (adaptiveStackRun feed i m) := by
  simp [adaptiveStackPhrase, stringPrefix]

/-- Elapsed time records the exact length of the emitted string. -/
theorem adaptiveStackText_length {s : ℕ} (feed : StackFeed s) (i : Fin s) (m : ℕ) :
    (adaptiveStackText feed i m).length = (adaptiveStackRun feed i m).time := by
  induction m with
  | zero => rfl
  | succ m ih => simp [adaptiveStackText, adaptiveStackRun, adaptiveStackStep, ih]

/-- Every individual emitted phrase is nonempty and absent from the
global dictionary. Every strictly shorter nonempty prefix of it was
already in the dictionary. -/
theorem adaptiveStackPhrase_shortest_new {s : ℕ} (feed : StackFeed s) (i : Fin s) (m : ℕ) :
    1 ≤ (adaptiveStackPhrase feed i m).length ∧
    adaptiveStackPhrase feed i m ∉ dstForest (adaptiveStackRun feed i m).children ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < (adaptiveStackPhrase feed i m).length →
      (adaptiveStackPhrase feed i m).take ℓ ∈ dstForest (adaptiveStackRun feed i m).children := by
  let st := adaptiveStackRun feed i m
  let D := dstForest st.children
  let x := adaptiveSelectedWord feed st
  let k := dstInsertDepth D x
  have hSpec : 1 ≤ k ∧ stringPrefix x k ∉ D := by
    unfold k dstInsertDepth
    exact Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ D) _
  refine ⟨?_, hSpec.2, ?_⟩
  · rw [adaptiveStackPhrase_length]
    exact hSpec.1
  · intro ℓ hℓ hlt
    rw [adaptiveStackPhrase_length] at hlt
    have hlt' : ℓ < k := hlt
    have hTake : (stringPrefix x k).take ℓ = stringPrefix x ℓ := by
      unfold stringPrefix
      apply List.ext_getElem
      · simp [List.length_take, min_eq_left hlt'.le]
      · intro n hn h'n
        simp only [List.getElem_take, List.getElem_ofFn]
    change (stringPrefix x k).take ℓ ∈ D
    rw [hTake]
    by_contra hMissing
    exact Nat.find_min _ hlt' ⟨hℓ, hMissing⟩

/-- The global dictionary is exactly the finite set of emitted phrases. -/
theorem adaptiveStackRun_dictionary_eq_phrases {s : ℕ} (feed : StackFeed s)
    (hFeed : ∀ i k, feed i k 0 = i) (i : Fin s) (m : ℕ) :
    dstForest (adaptiveStackRun feed i m).children =
      (Finset.range m).image (adaptiveStackPhrase feed i) := by
  induction m with
  | zero =>
    ext w
    simp [adaptiveStackRun, dstForest, Finset.mem_biUnion]
  | succ m ih =>
    rw [adaptiveStackRun, adaptiveStackStep_dictionary feed _ hFeed, dstInsert,
      Finset.range_add_one, Finset.image_insert]
    change insert (adaptiveStackPhrase feed i m) (dstForest (adaptiveStackRun feed i m).children) =
      insert (adaptiveStackPhrase feed i m) ((Finset.range m).image (adaptiveStackPhrase feed i))
    rw [ih]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
