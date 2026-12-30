import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Column
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.RowEvaluator

/-! Sparse witnesses for a common rational reference distribution and the
reachable columns at every input. All comparisons are integer tests. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

structure ReferenceCell where
  code : ℕ
  multiplicity : ℕ
  numerator : ℕ

abbrev ReferenceData := ℕ → ReferenceCell

def ReferenceCell.mass (r : ReferenceCell) (table T : ℕ) :=
  r.multiplicity * ((readColumn T r.code).map (unpackCount table)).prod

def increasingFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | i, j :: js => decide (i ≤ j) && increasingFrom (j+1) js

theorem increasing_sound (l : List ℕ) (n : ℕ) (h : increasingFrom n l = true) :
    l.Nodup ∧ ∀ k ∈ l, n ≤ k := by
  induction l generalizing n with
  | nil => simp
  | cons i l ih =>
    simp only [increasingFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h₁,h₂⟩ := ih _ h.2
    have hi : i ∉ l := fun hmem => Nat.lt_irrefl i (h₂ i hmem)
    refine ⟨List.nodup_cons.mpr ⟨hi,h₁⟩,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h'
    · exact h.1
    · exact h.1.trans (Nat.le_trans (Nat.le_succ _) (h₂ k h'))

def referenceTest (m T N S D : ℕ) (ref : ReferenceData) :=
  increasingFrom 0 ((List.range N).map (fun i => (ref i).code)) &&
  (List.range N).all (fun i => columnTest m T (ref i).code &&
    (ref i).multiplicity == permutationCount T (ref i).code &&
    decide (0 < (ref i).numerator)) &&
  ((List.range N).map (fun i => (ref i).numerator)).sum == S*D

def expandedRow (xs : List RowTerm) :=
  xs.flatMap fun x => List.replicate x.copies (x.c,x.q)

def rowKey (c q i : ℕ) := (c * 2^60 + q) * 2^14 + i

def incidenceTest (T N table : ℕ) (ref : ReferenceData)
    (ids : List ℕ) (xs : List RowTerm) :=
  ids.all (fun i => decide (i < N)) &&
  increasingFrom 0 (ids.map fun i => rowKey ((ref i).mass table T) (ref i).numerator i) &&
  (ids.map fun i => ((ref i).mass table T, (ref i).numerator)) == expandedRow xs

theorem expanded_sum (xs : List RowTerm) (f : ℕ → ℕ → ℝ) :
    ((expandedRow xs).map (fun z => (z.1:ℝ)*f z.1 z.2)).sum =
      (xs.map fun r => (r.mass:ℝ)*f r.c r.q).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold expandedRow at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,ih,List.map_cons,List.sum_cons,RowTerm.mass,Nat.cast_mul]
    ring

theorem incidence_sound {T N table : ℕ} {ref : ReferenceData} {ids : List ℕ} {xs : List RowTerm}
    (h : incidenceTest T N table ref ids xs = true) :
    ids.Nodup ∧ (∀ i ∈ ids, i < N) ∧
    ∀ f : ℕ → ℕ → ℝ,
      (ids.map fun i => ((ref i).mass table T:ℝ) * f ((ref i).mass table T) (ref i).numerator).sum =
        (xs.map fun r => (r.mass:ℝ) * f r.c r.q).sum := by
  simp only [incidenceTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq] at h
  refine ⟨List.Nodup.of_map _ (increasing_sound _ _ h.1.2).1, h.1.1, ?_⟩
  intro f
  rw [← expanded_sum xs f,← h.2,List.map_map]
  rfl

variable {m T N S D : ℕ} {ref : ReferenceData}

theorem reference_sound (h : referenceTest m T N S D ref = true) :
    Function.Injective (fun i : Fin N => bag (colTuple m T (ref i).code)) ∧
    (∀ i < N, columnTest m T (ref i).code = true ∧
      (ref i).multiplicity = permutationCount T (ref i).code ∧ 0 < (ref i).numerator) ∧
    ∑ i : Fin N, (ref i).numerator = S*D := by
  simp only [referenceTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.mem_range,and_assoc] at h
  have ht := h.2.1
  refine ⟨?_,ht,?_⟩
  · intro i j he
    have hd := column_injective (ht _ i.isLt).1 (ht _ j.isLt).1 he
    have hinj := List.inj_on_of_nodup_map (increasing_sound _ _ h.1).1
    exact Fin.ext (hinj (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt) hd)
  · rw [Fin.sum_univ_eq_sum_range (fun i => (ref i).numerator)]
    have hu := h.2.2
    rw [← List.sum_toFinset _ List.nodup_range] at hu
    rw [show (List.range N).toFinset = Finset.range N by ext; simp] at hu
    exact hu

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``increasing_sound,``expanded_sum,``incidence_sound,``reference_sound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
