import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.FiniteTransfer

/-! Exact support cardinalities. Each reference column admits a common input
word, and the matched rows exhaust the channel mass at every input. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Classical

def containsTrace : List Bool → List Bool → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a::xs, b::ys => if a == b then containsTrace xs ys else containsTrace xs (b::ys)

theorem containsTrace_sound {xs ys : List Bool} (h : containsTrace xs ys = true) :
    0 < subseqCount xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [subseqCount,containsTrace]
  | cons a xs ih =>
    cases ys with
    | nil => simp [subseqCount]
    | cons b ys =>
      rw [subseqCount]
      by_cases he : a = b
      · simp only [containsTrace,he,beq_self_eq_true,ite_true] at h
        rw [ite_eq_left he]
        have hp := ih h
        omega
      · simp only [containsTrace,beq_iff_eq,he,ite_false] at h
        rw [ite_eq_right he,add_zero]
        exact ih h

def witnessTest (m T i x : ℕ) :=
  (readColumn T i).all fun j => containsTrace (inputBits m x) (readTrace m j)

variable {m T N S D : ℕ} {ref : ReferenceData}

theorem witness_pos {i x : ℕ} (h : witnessTest m T i x = true) :
    ∃ w, 0 < (halfBagChannel m T).trans w (bag (colTuple m T i)) := by
  have hl : (inputBits m x).length = m := by
    clear h
    induction m generalizing x with
    | zero => rfl
    | succ m ih => simp [inputBits,ih]
  let w := tupleOf (inputBits m x) hl
  have hw : List.ofFn w = inputBits m x := tupleOf_list _ _
  refine ⟨w,?_⟩
  let V := deletionDMC (1/2) (by norm_num) (by norm_num) m
  have pos (j : ℕ) (hj : j ∈ readColumn T i) : 0 < V.trans w (letter m j) := by
    have hp := containsTrace_sound ((List.all_eq_true.mp h) j hj)
    change 0 < deletionProb (1/2) (List.ofFn w) (traceList (letter m j))
    rw [letter,traceList_packTrace,deletionProb,ite_eq_left (by rw [List.length_ofFn]; exact readTrace_length m j)]
    rw [hw]
    have : (0:ℝ) < 1 - 1/2 := by norm_num
    positivity
  change 0 < ((dmcRow (halfChannel m T) w).map bag).pmf _
  rw [mass_on_fiber bag _ (trace_fibers _ _ _ _ _ _)]
  have : Nonempty {y // bag y = bag (colTuple m T i)} := ⟨⟨_,rfl⟩⟩
  apply mul_pos (by positivity)
  have he : (dmcRow (halfChannel m T) w).pmf (colTuple m T i) =
      ((List.ofFn (colTuple m T i)).map (V.trans w)).prod := by
    rw [List.map_ofFn,Fin.prod_ofFn]
    rfl
  rw [he,colTuple_list,List.map_map]
  apply List.prod_pos
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact pos j hj

noncomputable def reachableCount (m T : ℕ) :=
  Fintype.card {y : TraceBags m T // ∃ w, 0 < (halfBagChannel m T).trans w y}

theorem reachable_count (h : referenceTest m T N S D ref = true) (hS : 0 < S)
    (hD : D = 2^(m*T)) {rows : List (List RowTerm)}
    (hall : ∀ x < 2^m, MatchedInput m T N D ref rows x)
    (hwit : ∀ i < N, ∃ x, witnessTest m T (ref i).code x = true) :
    reachableCount m T = N := by
  have hd : 0 < D := by rw [hD]; positivity
  let R := {y : TraceBags m T // ∃ w, 0 < (halfBagChannel m T).trans w y}
  let f : Fin N → R := fun i =>
    ⟨cellBag m T ref i,by
      obtain ⟨x,hx⟩ := hwit i i.isLt
      exact witness_pos hx⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (reference_sound h).1 (congrArg Subtype.val hij)
    · rintro ⟨y,w,hw⟩
      obtain ⟨x,hx,he⟩ := inputBits_cover w
      obtain ⟨table,ids,xs,_,hc,hi,hm⟩ := hall x hx
      have hac := (histogram_identity h hS hD hc w he hi hm).1
      have hn : (referenceBag h hS hd).pmf y ≠ 0 := fun hz => hw.ne' (hac y hz)
      by_contra hn'
      apply hn
      unfold referenceBag
      simp only [ProbDist.map]
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right fun heq => hn' ⟨i,Subtype.ext heq⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)

/-- A packed byte per column gives a word admitting the indicated traces. -/
structure Covered (m T : ℕ) (ref : ReferenceData) (start len : ℕ) : Prop where
  hit : ∀ i ∈ List.range' start len, ∃ x, witnessTest m T (ref i).code x = true

variable {start len len' : ℕ}

theorem cover_leaf (packed : ℕ)
    (h : (List.range' start len).all (fun i =>
      witnessTest m T (ref i).code ((packed >>> (8*(i-start))) % 256)) = true) :
    Covered m T ref start len :=
  ⟨fun i hi => ⟨_,List.all_eq_true.mp h i hi⟩⟩

theorem cover_join (a : Covered m T ref start len)
    (b : Covered m T ref (start+len) len') : Covered m T ref start (len+len') := by
  constructor
  intro i hi
  rw [← List.range'_append_1,List.mem_append] at hi
  exact hi.elim (a.hit i) (b.hit i)

theorem cover_all (h : Covered m T ref 0 N) :
    ∀ i < N, ∃ x, witnessTest m T (ref i).code x = true := by
  intro i hi
  exact h.hit i (by rw [← List.range_eq_range']; exact List.mem_range.mpr hi)

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``containsTrace_sound,``witness_pos,``reachable_count,
      ``cover_leaf,``cover_join,``cover_all] do
    let axs ← collectAxioms result
    let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
