import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.FiniteTransfer

/-! At deletion probability k/10, all masks producing the same trace
have a common integer weight. This permits reuse of the dyadic incidence
checker with the multiplicity scaled by a product of those weights. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Classical

variable {m T k i : ℕ}

def labelWeight (m k j : ℕ) :=
  let n := (readTrace m j).length
  (10-k)^n * k^(m-n)

def scaledData (m T k : ℕ) (ref : ReferenceData) : ReferenceData := fun i =>
  let r := ref i
  {r with multiplicity := r.multiplicity * ((readColumn T r.code).map (labelWeight m k)).prod}

theorem digit_le_one (hk : k ≤ 10) : (k:ℝ)/10 ≤ 1 := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<10),one_mul]
  exact_mod_cast hk

noncomputable abbrev gridChannel (m T : ℕ) (hk : k ≤ 10) :=
  traceDMC ((k:ℝ)/10) (by positivity) (digit_le_one hk) T m

theorem grid_transition (hk : k ≤ 10) {x table : ℕ} (hc : checkCounts m x table = true)
    (w : Fin m → Bool) (hw : inputBits m x = List.ofFn w)
    (j : ℕ) (hj : j < 2^(m+1)) :
    (deletionDMC ((k:ℝ)/10) (by positivity) (digit_le_one hk) m).trans w (letter m j) =
      ((unpackCount table j * labelWeight m k j : ℕ) : ℝ) / 10^m := by
  rw [unpack_correct hc j hj,hw]
  have hl := readTrace_length m j
  change deletionProb ((k:ℝ)/10) (List.ofFn w) (traceList (letter m j)) = _
  rw [letter,traceList_packTrace,deletionProb,List.length_ofFn,ite_eq_left hl]
  unfold labelWeight
  dsimp only
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hk,Nat.cast_ofNat]
  rw [show (1:ℝ)-k/10=(10-k)/10 by ring,div_pow,div_pow,mul_assoc,div_mul_div_comm,
    ← pow_add,Nat.add_sub_of_le hl]
  ring

theorem grid_column (hk : k ≤ 10) {x table : ℕ} (hc : checkCounts m x table = true)
    (hi : columnTest m T i = true) (w : Fin m → Bool) (hw : inputBits m x = List.ofFn w) :
    (compress (gridChannel m T hk) bag).trans w (bag (colTuple m T i)) =
      ((permutationCount T i * ((readColumn T i).map (labelWeight m k)).prod *
        ((readColumn T i).map (unpackCount table)).prod : ℕ):ℝ) / 10^(m*T) := by
  let W := gridChannel m T hk
  let V := deletionDMC ((k:ℝ)/10) (by positivity) (digit_le_one hk) m
  have h (l : List ℕ) (hl : ∀ z ∈ l, z < 2^(m+1)) :
      ((l.map (letter m)).map (V.trans w)).prod =
        (((l.map (labelWeight m k)).prod * (l.map (unpackCount table)).prod : ℕ):ℝ) /
          (10^m)^l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := grid_transition hk hc w hw a (hl _ List.mem_cons_self)
      change V.trans w (letter m a) = _ at ha
      rw [List.map_cons,List.map_cons,List.prod_cons,ha,
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
        List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
        List.length_cons,pow_succ',div_mul_div_comm]
      push_cast
      congr 1
      ring
  change ((dmcRow W w).map bag).pmf _ = _
  let J := (inferInstance : Fintype {y // bag y = bag (colTuple m T i)})
  have hc' (I : Fintype {y // bag y = bag (colTuple m T i)}) :
      @Fintype.card _ I = permutationCount T i := by
    rw [Subsingleton.elim I J]
    exact fiber_count hi
  rw [mass_on_fiber bag _ (trace_fibers _ _ _ _ _ _),hc']
  have he : (dmcRow (gridChannel m T hk) w).pmf (colTuple m T i) =
      (((List.ofFn (colTuple m T i)).map (V.trans w)).prod) := by
    rw [List.map_ofFn,Fin.prod_ofFn]
    rfl
  rw [he,colTuple_list,h _ (fun z hz => ((columnTest_sound hi).2.2 z hz).1),
    readColumn_length,pow_mul,← mul_div_assoc,← Nat.cast_mul,mul_assoc]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``digit_le_one,``grid_transition,``grid_column] do
    let axs ← collectAxioms result
    let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
