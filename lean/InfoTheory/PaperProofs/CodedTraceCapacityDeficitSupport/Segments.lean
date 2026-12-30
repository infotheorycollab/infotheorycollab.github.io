import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.FastBlocks

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

/-- Keep the validated Boolean computation behind an inductive proposition,
so concatenating segments only compares their endpoint parameters. -/
structure Segment (m T : ℕ) (ref : ReferenceData) (start len lo hi mass : ℕ) : Prop where
  checked : blockTest m T ref start len lo hi mass = true

variable {m T : ℕ} {ref : ReferenceData}

theorem segment_leaf {start len lo hi mass : ℕ}
    (h : fastBlock m T ref start len lo hi mass = true) :
    Segment m T ref start len lo hi mass := ⟨block_of_fast h⟩

theorem segment_join {start len len' lo mid hi mass mass' : ℕ}
    (h : Segment m T ref start len lo mid mass)
    (h' : Segment m T ref (start+len) len' mid hi mass') :
    Segment m T ref start (len+len') lo hi (mass+mass') :=
  ⟨block_append h.checked h'.checked⟩

theorem segment_root {N S D hi : ℕ}
    (h : Segment m T ref 0 N 0 hi (S*D)) : referenceTest m T N S D ref = true :=
  reference_of_block h.checked

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``segment_leaf,``segment_join,``segment_root] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
