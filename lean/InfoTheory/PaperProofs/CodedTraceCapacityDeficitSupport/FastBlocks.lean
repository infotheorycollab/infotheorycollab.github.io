import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.ReferenceBlocks

/-! Count distinct orderings by the positions of the first occurrences.
The small table is proved against List.permutations' once. A fall-back keeps
the implementation correct for unsorted columns and arbitrary lengths. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

def shapeCount : List ℕ → ℕ
  | [0,0] => 1
  | [0,1] => 2
  | [0,0,0] => 1
  | [0,0,2] => 3
  | [0,1,1] => 3
  | [0,1,2] => 6
  | [0,0,0,0] => 1
  | [0,0,0,3] => 4
  | [0,0,2,2] => 6
  | [0,0,2,3] => 12
  | [0,1,1,1] => 4
  | [0,1,1,3] => 12
  | [0,1,2,2] => 12
  | [0,1,2,3] => 24
  | xs => xs.permutations'.dedup.length

theorem shapeCount_eq (xs : List ℕ) :
    shapeCount xs = xs.permutations'.dedup.length := by
  unfold shapeCount
  split <;> rfl

private theorem map_count_le (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map f).permutations'.dedup.length ≤ xs.permutations'.dedup.length := by
  rw [← List.card_toFinset,← List.card_toFinset,← List.map_permutations']
  have he : (xs.permutations'.map (List.map f)).toFinset =
      xs.permutations'.toFinset.image (List.map f) := by
    ext z
    simp
  rw [he]
  exact Finset.card_image_le

def fastCount (T i : ℕ) :=
  let xs := readColumn T i
  shapeCount (xs.map (fun j => xs.idxOf j))

theorem fastCount_eq (T i : ℕ) : fastCount T i = permutationCount T i := by
  let xs := readColumn T i
  let f (j : ℕ) := xs.idxOf j
  let g (k : ℕ) := xs[k]?.getD 0
  have hg : (xs.map f).map g = xs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id xs]
    apply List.map_congr_left
    intro a ha
    simp [Function.comp,g,f,List.getElem?_idxOf ha]
  change shapeCount (xs.map f) = xs.permutations'.dedup.length
  rw [shapeCount_eq]
  apply le_antisymm (map_count_le f xs)
  have h := map_count_le g (xs.map f)
  rw [hg] at h
  exact h

def fastBlock (m T : ℕ) (ref : ReferenceData) (start len lo hi mass : ℕ) :=
  let xs := List.range' start len
  boundedIncreasing lo hi (xs.map (fun i => (ref i).code)) &&
  xs.all (fun i => columnTest m T (ref i).code &&
    (ref i).multiplicity == fastCount T (ref i).code &&
    decide (0 < (ref i).numerator)) &&
  (xs.map (fun i => (ref i).numerator)).sum == mass

theorem block_of_fast {m T : ℕ} {ref : ReferenceData} {start len lo hi mass : ℕ}
    (h : fastBlock m T ref start len lo hi mass = true) :
    blockTest m T ref start len lo hi mass = true := by
  simpa only [fastBlock,blockTest,fastCount_eq] using h

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``shapeCount_eq,``fastCount_eq,``block_of_fast] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
