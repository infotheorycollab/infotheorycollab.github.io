import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.WordCode
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Multiset

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Classical

def readColumn : ℕ → ℕ → List ℕ
  | 0,_ => []
  | t+1,i => i % 256 :: readColumn t (i / 256)

def encodeColumn : List ℕ → ℕ
  | [] => 0
  | i :: is => i + 256 * encodeColumn is

theorem readColumn_length (T i : ℕ) : (readColumn T i).length = T := by
  induction T generalizing i with
  | zero => rfl
  | succ T ih => simp [readColumn,ih]

def tupleOf {α : Type} {T : ℕ} (l : List α) (h : l.length = T) (j : Fin T) : α :=
  l.get (Fin.cast h.symm j)

theorem tupleOf_list {α : Type} {T : ℕ} (l : List α) (h : l.length = T) :
    List.ofFn (tupleOf l h) = l := by
  subst T
  exact List.ofFn_get l

def colTuple (m T i : ℕ) : Fin T → Trace m :=
  tupleOf ((readColumn T i).map (letter m)) (by simp [readColumn_length])

theorem colTuple_list (m T i : ℕ) :
    List.ofFn (colTuple m T i) = (readColumn T i).map (letter m) :=
  tupleOf_list _ _

def columnTest (m T i : ℕ) : Bool :=
  encodeColumn (readColumn T i) == i &&
  decide ((readColumn T i).Pairwise (· ≤ ·)) &&
  (readColumn T i).all (fun j => decide (j < 2^(m+1)) && labelTrace (readTrace m j) == j)

def permutationCount (T i : ℕ) : ℕ := (readColumn T i).permutations'.dedup.length

def columnNumerator (table T i : ℕ) : ℕ :=
  permutationCount T i * ((readColumn T i).map (unpackCount table)).prod

variable {m T i j : ℕ}

theorem columnTest_sound (h : columnTest m T i = true) :
    encodeColumn (readColumn T i) = i ∧ (readColumn T i).Pairwise (· ≤ ·) ∧
    ∀ a ∈ readColumn T i, a < 2^(m+1) ∧ labelTrace (readTrace m a) = a := by
  simpa [columnTest,List.all_eq_true,and_assoc] using h

private theorem recover_labels (h : columnTest m T i = true) {l : List ℕ}
    (hl : l.Perm (readColumn T i)) :
    (l.map (letter m)).map (fun z => labelTrace (traceList z)) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro k hk
  simpa [Function.comp,letter] using ((columnTest_sound h).2.2 k (hl.subset hk)).2

theorem column_injective (hi : columnTest m T i = true) (hj : columnTest m T j = true)
    (he : bag (colTuple m T i) = bag (colTuple m T j)) : i = j := by
  have h : (List.ofFn (colTuple m T i)).Perm (List.ofFn (colTuple m T j)) :=
    Quotient.exact (congrArg Subtype.val he)
  rw [colTuple_list,colTuple_list] at h
  have hp := h.map (fun z => labelTrace (traceList z))
  rw [recover_labels hi (List.Perm.refl _),recover_labels hj (List.Perm.refl _)] at hp
  have heq := hp.eq_of_pairwise' (columnTest_sound hi).2.1 (columnTest_sound hj).2.1
  rw [← (columnTest_sound hi).1,heq,(columnTest_sound hj).1]

theorem fiber_count (h : columnTest m T i = true) :
    Fintype.card {y // bag y = bag (colTuple m T i)} = permutationCount T i := by
  let s := (readColumn T i).permutations'.toFinset
  have hs (l) : l ∈ s ↔ l.Perm (readColumn T i) := by
    simp [s,List.mem_permutations']
  let f : ↥s → {y // bag y = bag (colTuple m T i)} := fun l =>
    ⟨tupleOf (l.val.map (letter m)) (by
      rw [List.length_map,((hs _).mp l.property).length_eq,readColumn_length]), by
        apply Subtype.ext
        apply Quotient.sound
        change (List.ofFn _).Perm (List.ofFn (colTuple m T i))
        rw [tupleOf_list,colTuple_list]
        exact ((hs _).mp l.property).map _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he := congrArg (fun z => List.ofFn (Subtype.val z)) hab
      simp only [f,tupleOf_list] at he
      apply Subtype.ext
      exact (recover_labels h ((hs _).mp a.property)).symm.trans
        ((congrArg (List.map (fun z => labelTrace (traceList z))) he).trans
          (recover_labels h ((hs _).mp b.property)))
    · rintro ⟨y,hy⟩
      have hp : (List.ofFn y).Perm (List.ofFn (colTuple m T i)) :=
        Quotient.exact (congrArg Subtype.val hy)
      rw [colTuple_list] at hp
      let key := fun z : Trace m => labelTrace (traceList z)
      let l := (List.ofFn y).map key
      have hl : l.Perm (readColumn T i) := by
        exact (hp.map key).trans (List.Perm.of_eq (recover_labels h (List.Perm.refl _)))
      have he : List.ofFn y = l.map (letter m) := by
        unfold l
        rw [List.map_map]
        conv => lhs; rw [← List.map_id (List.ofFn y)]
        apply List.map_congr_left
        intro z hz
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (hp.subset hz)
        have ht := ((columnTest_sound h).2.2 k hk).2
        simp [key,letter,ht]
      refine ⟨⟨l,(hs _).mpr hl⟩,Subtype.ext (List.ofFn_injective ?_)⟩
      simp only [f,tupleOf_list]
      exact he.symm
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_coe]
  simp only [s,List.card_toFinset,permutationCount]

/-- Channel numerator of a concrete multiset. Each ordered tuple in the
fiber has the same product probability. -/
theorem column_numerator {x table : ℕ} (hc : checkCounts m x table = true)
    (hi : columnTest m T i = true) (w : Fin m → Bool) (hw : inputBits m x = List.ofFn w) :
    let W := traceDMC (1/2) (by norm_num) (by norm_num) T m
    (compress W bag).trans w (bag (colTuple m T i)) =
      (columnNumerator table T i:ℝ) / 2^(m*T) := by
  intro W
  let V := deletionDMC (1/2) (by norm_num) (by norm_num) m
  have h (l : List ℕ) (hl : ∀ z ∈ l, z < 2^(m+1)) :
      ((l.map (letter m)).map (V.trans w)).prod =
        ((l.map (unpackCount table)).prod:ℝ) / (2^m)^l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := half_transition hc w hw a (hl _ List.mem_cons_self)
      change V.trans w (letter m a) = _ at ha
      rw [List.map_cons,List.map_cons,List.prod_cons,ha,
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
        List.map_cons,List.prod_cons,Nat.cast_mul,List.length_cons,pow_succ',div_mul_div_comm]
  change ((dmcRow W w).map bag).pmf _ = _
  let J := (inferInstance : Fintype {y // bag y = bag (colTuple m T i)})
  have hc' (I : Fintype {y // bag y = bag (colTuple m T i)}) :
      @Fintype.card _ I = permutationCount T i := by
    rw [Subsingleton.elim I J]
    exact fiber_count hi
  rw [mass_on_fiber bag _ (trace_fibers _ _ _ _ _ _),hc']
  have he : (dmcRow (traceDMC (1/2) (by norm_num) (by norm_num) T m) w).pmf (colTuple m T i) =
      (((List.ofFn (colTuple m T i)).map (V.trans w)).prod) := by
    rw [List.map_ofFn, Fin.prod_ofFn]
    rfl
  rw [he,colTuple_list,h _ (fun z hz => ((columnTest_sound hi).2.2 z hz).1),
    readColumn_length,columnNumerator,Nat.cast_mul,pow_mul,mul_div_assoc]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``columnTest_sound,``column_injective,``fiber_count,``column_numerator] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
