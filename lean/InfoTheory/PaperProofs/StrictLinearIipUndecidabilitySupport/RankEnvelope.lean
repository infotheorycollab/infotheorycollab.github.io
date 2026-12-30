import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.BoundedSeparators

/-! A uniform arity envelope over every raw candidate, irrespective of whether
it is a matroid. The proposed bound is total on input codes. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

def rankRows (a : ℕ) : List IneqCode :=
  (digitRows 3 (2^(a+1))).map fun xs => (a,xs.map fun x => (x,0))

theorem prim_rankRows : Primrec rankRows := by
  have h : Primrec₂ (fun (a : ℕ) (xs : List ℕ) => (a,xs.map fun x => (x,0))) :=
    (Primrec.fst.pair (Primrec.list_map Primrec.snd
      (Primrec.snd.pair (Primrec.const 0)).to₂)).to₂
  exact Primrec.list_map (prim_digitRows.comp (Primrec.const 3) (prim_pow2.comp Primrec.succ)) h

def allRows (n : ℕ) : List IneqCode := (List.range n).flatMap rankRows

theorem prim_allRows : Primrec allRows :=
  Primrec.list_flatMap Primrec.list_range (prim_rankRows.comp Primrec.snd).to₂

theorem table_mem {m n : ℕ} (M : Matroid (Fin m)) (ht : matroidRank M univ = 3)
    (hm : m ≤ n) : table ⟨m,M⟩ ∈ allRows n := by
  cases m with
  | zero =>
    have h : (univ : Finset (Fin 0)) = ∅ := by ext x; exact Fin.elim0 x
    rw [h,(matroidRank_polymatroid M).1] at ht
    norm_num at ht
  | succ a =>
    let f (i : ℕ) := (M.eRk (↑(maskSubset (a+1) i) : Set (Fin (a+1)))).toNat
    let xs := (List.range (2 ^ (a+1))).map f
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr hm,List.mem_map.mpr ⟨xs,?_,?_⟩⟩
    · apply (digitRows_spec _ _ _).mpr
      refine ⟨by simp [xs],fun x hx => ?_⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      have h := (matroidRank_polymatroid M).2.1 (maskSubset (a+1) i) univ (subset_univ _)
      rw [ht] at h
      unfold matroidRank at h
      unfold f
      exact_mod_cast h
    · simp [table,IneqCode.table,xs,f,Function.comp_def]

def envelope (B : IneqCode → ℕ) (n : ℕ) := ((allRows n).map B).sum

theorem computable_envelope {B : IneqCode → ℕ} (hB : Computable B) : Computable (envelope B) :=
  (Primrec.list_sum Primrec.id).to_comp.comp
    (computable_map zeroInput prim_allRows.to_comp (hB.comp Computable.snd).to₂)

theorem le_envelope {m n : ℕ} (B : IneqCode → ℕ) (M : Matroid (Fin m))
    (ht : matroidRank M univ = 3) (hm : m ≤ n) :
    B (table ⟨m,M⟩) ≤ envelope B n := by
  have h : B (table ⟨m,M⟩) ∈ (allRows n).map B := List.mem_map_of_mem (table_mem M ht hm)
  unfold envelope
  generalize (allRows n).map B = L at *
  induction L with
  | nil => simp at h
  | cons i L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with he|he
    · omega
    · have := ih he
      omega

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_rankRows,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_allRows,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.table_mem,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.computable_envelope,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.le_envelope] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
