import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RowTable

/-! Exhaustive enumeration up to alphabet and common denominator cutoffs. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff

abbrev Table := ℕ × ℕ × List ℕ

def tables (a N : ℕ) : List Table :=
  (List.range N).flatMap fun d => (List.range N).flatMap fun k =>
    (digitRows k ((d+1)*(a+1))).map fun xs => (d,k,xs)

theorem mem_tables {a N d k : ℕ} {xs : List ℕ} :
    (d,k,xs) ∈ tables a N ↔ d < N ∧ k < N ∧ xs ∈ digitRows k ((d+1)*(a+1)) := by
  simp [tables,List.mem_flatMap,List.mem_map,and_assoc]

theorem prim_tables : Primrec₂ tables := by
  let A := ((ℕ × ℕ) × ℕ) × ℕ
  have hd : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have ha : Primrec (fun p : A => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec (fun p : A => digitRows p.2 ((p.1.2+1)*(p.1.1.1+1))) :=
    prim_digitRows.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.succ.comp hd) (Primrec.succ.comp ha))
  have hr : Primrec (fun p : A => (digitRows p.2 ((p.1.2+1)*(p.1.1.1+1))).map
      fun xs => (p.1.2,p.2,xs)) :=
    Primrec.list_map hu ((hd.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd)
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hr.to₂).to₂).to₂

theorem rows_on_table {a N d k : ℕ} (hd : d < N) (hk : k < N)
    (x : Fin (d+1) → Fin (a+1) → Fin (k+1)) :
    ∃ xs, (d,k,xs) ∈ tables a N ∧ rows (a,d,k,xs) = x := by
  let f (i : Fin ((d+1)*(a+1))) := (x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).val
  let xs := List.ofFn f
  refine ⟨xs,mem_tables.mpr ⟨hd,hk,(digitRows_spec _ _ _).mpr ⟨by simp only [xs,List.length_ofFn],?_⟩⟩,?_⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.le_of_lt_succ (x _ _).isLt
  · funext i j
    apply Fin.ext
    let l : Fin ((d+1)*(a+1)) := finProdFinEquiv (i,j)
    have hv : i.val * (a+1) + j.val = l.val := by
      change i.val * (a+1) + j.val = j.val + (a+1)*i.val
      ac_rfl
    have hl : l.val < xs.length := by simpa only [xs,List.length_ofFn] using l.isLt
    change xs.getD (i.val * (a+1) + j.val) 0 % (k+1) = (x i j).val
    rw [hv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
    simp only [xs,List.getElem_ofFn]
    change f l % (k+1) = (x i j).val
    unfold f l
    rw [Equiv.symm_apply_apply]
    exact Nat.mod_eq_of_lt (x i j).isLt

theorem nodup_digits (d l : ℕ) : (digitRows d l).Nodup := by
  induction l with
  | zero => simp [digitRows]
  | succ l ih =>
    change ((List.range (d+1)).flatMap fun i => (digitRows d l).map (List.cons i)).Nodup
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => ih.map (by intro a b h; exact (List.cons.inj h).2),?_⟩
    refine List.nodup_range.imp fun {i j} hij => ?_
    apply List.disjoint_left.mpr
    intro t hi hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,he⟩ := List.mem_map.mp hj
    exact hij (List.cons.inj he.symm).1

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.mem_tables,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_tables,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.rows_on_table,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.nodup_digits] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
