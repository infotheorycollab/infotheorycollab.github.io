import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Incidence

/-! Local reference checks with explicit endpoint and integer mass.
The append lemma lets the kernel release each reduction before the next. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

def boundedIncreasing : ℕ → ℕ → List ℕ → Bool
  | lo,hi,[] => decide (lo ≤ hi)
  | lo,hi,i :: is => decide (lo ≤ i) && boundedIncreasing (i+1) hi is

private theorem lower_bound_weaken {lo lo' hi : ℕ} {xs : List ℕ}
    (h : boundedIncreasing lo hi xs = true) (hl : lo' ≤ lo) :
    boundedIncreasing lo' hi xs = true := by
  cases xs with
  | nil =>
    simp only [boundedIncreasing,decide_eq_true_eq] at h ⊢
    exact hl.trans h
  | cons i is =>
    simp only [boundedIncreasing,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨hl.trans h.1,h.2⟩

theorem boundedIncreasing_append {lo mid hi : ℕ} {xs ys : List ℕ}
    (hx : boundedIncreasing lo mid xs = true) (hy : boundedIncreasing mid hi ys = true) :
    boundedIncreasing lo hi (xs ++ ys) = true := by
  induction xs generalizing lo with
  | nil =>
    simp only [boundedIncreasing,decide_eq_true_eq] at hx
    exact lower_bound_weaken hy hx
  | cons i is ih =>
    simp only [List.cons_append,boundedIncreasing,Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1,ih hx.2⟩

theorem boundedIncreasing_forget {lo hi : ℕ} {xs : List ℕ}
    (h : boundedIncreasing lo hi xs = true) : increasingFrom lo xs = true := by
  induction xs generalizing lo with
  | nil => rfl
  | cons i is ih =>
    simp only [boundedIncreasing,increasingFrom,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2⟩

def blockTest (m T : ℕ) (ref : ReferenceData) (start len lo hi mass : ℕ) :=
  let xs := List.range' start len
  boundedIncreasing lo hi (xs.map (fun i => (ref i).code)) &&
  xs.all (fun i => columnTest m T (ref i).code &&
    (ref i).multiplicity == permutationCount T (ref i).code &&
    decide (0 < (ref i).numerator)) &&
  (xs.map (fun i => (ref i).numerator)).sum == mass

variable {m T : ℕ} {ref : ReferenceData}

theorem block_append {start len len' lo mid hi mass mass' : ℕ}
    (h : blockTest m T ref start len lo mid mass = true)
    (h' : blockTest m T ref (start+len) len' mid hi mass' = true) :
    blockTest m T ref start (len+len') lo hi (mass+mass') = true := by
  simp only [blockTest,Bool.and_eq_true,beq_iff_eq] at h h' ⊢
  rw [← List.range'_append_1,List.map_append,List.all_append,Bool.and_eq_true,
    List.map_append,List.sum_append]
  exact ⟨⟨boundedIncreasing_append h.1.1 h'.1.1,h.1.2,h'.1.2⟩,congrArg₂ (·+·) h.2 h'.2⟩

theorem reference_of_block {N S D hi : ℕ}
    (h : blockTest m T ref 0 N 0 hi (S*D) = true) : referenceTest m T N S D ref = true := by
  simp only [referenceTest,List.range_eq_range',blockTest,Bool.and_eq_true] at h ⊢
  exact ⟨⟨boundedIncreasing_forget h.1.1,h.1.2⟩,h.2⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``boundedIncreasing_append,``boundedIncreasing_forget,
      ``block_append,``reference_of_block] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
