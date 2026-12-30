import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RowEnumeration
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.TypeOrbits

/-! Count permutations preserving a selected row projection by finite tests. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

def allowed (p : Raw) (m : ℕ) (xs : List ℕ) : Bool :=
  (List.range (den p)).all fun i =>
    agree p m (xs.getD i 0) i && (List.range (den p)).all fun j =>
      !(xs.getD i 0 == xs.getD j 0) || i == j

def permCount (p : Raw) (m : ℕ) :=
  ((digitRows p.2.1 (den p)).filter (allowed p m)).length

def word {d : ℕ} (σ : Equiv.Perm (Fin d)) := List.ofFn fun i => (σ i).val

theorem word_get {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (word σ).getD i.val 0 = (σ i).val := by
  simp [word,List.getD_eq_getElem?_getD,i.isLt]

theorem word_inj {d : ℕ} : Function.Injective (word (d := d)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  exact Fin.ext (by rw [← word_get σ i,← word_get τ i,h])

theorem allowed_iff (p : Raw) (m : ℕ) (xs : List ℕ) :
    xs ∈ (digitRows p.2.1 (den p)).filter (allowed p m) ↔
    ∃ σ : Equiv.Perm (Fin (den p)),
      σ ∈ preserve (projection p (maskSubset (ar p) m)) ∧ word σ = xs := by
  simp only [List.mem_filter,digitRows_spec,allowed,List.all_eq_true,List.mem_range,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨hl,hb⟩,h⟩
    have hr (i : Fin (den p)) : xs.getD i.val 0 < den p := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [hl]; exact i.isLt : i.val < xs.length),
        Option.getD_some]
      exact Nat.lt_succ_of_le (hb _ (List.getElem_mem _))
    let f (i : Fin (den p)) : Fin (den p) := ⟨xs.getD i.val 0,hr i⟩
    have hf : Function.Injective f := by
      intro i j he
      have hx : xs.getD i.val 0 = xs.getD j.val 0 := congrArg Fin.val he
      exact Fin.ext (((h _ i.isLt).2 _ j.isLt).resolve_left (by rw [hx]; simp))
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    refine ⟨σ,fun i => (agree_iff p m (σ i) i).mp (h _ i.isLt).1,?_⟩
    apply List.ext_getElem (by simp [word,hl])
    intro i hi hj
    simp only [word,List.getElem_ofFn]
    change xs.getD i 0 = xs[i]
    simp [List.getD_eq_getElem?_getD,hj]
  · rintro ⟨σ,hσ,rfl⟩
    refine ⟨⟨by simp [word],?_⟩,fun i hi => ?_⟩
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact Nat.le_of_lt_succ (σ j).isLt
    · have he := word_get σ ⟨i,hi⟩
      rw [he]
      refine ⟨(agree_iff p m _ _).mpr (hσ ⟨i,hi⟩),fun j hj => ?_⟩
      rw [word_get σ ⟨j,hj⟩]
      by_cases heq : (σ ⟨i,hi⟩).val = (σ ⟨j,hj⟩).val
      · exact Or.inr (congrArg Fin.val (σ.injective (Fin.ext heq)))
      · exact Or.inl (by simp [heq])

theorem permCount_eq (p : Raw) (m : ℕ) :
    permCount p m = Nat.card (preserve (projection p (maskSubset (ar p) m))) := by
  classical
  let H := preserve (projection p (maskSubset (ar p) m))
  rw [permCount,← List.toFinset_card_of_nodup ((nodup_digits _ _).filter _),
    Nat.card_eq_fintype_card,← card_univ]
  symm
  refine card_bij (fun σ _ => word σ.val) (fun σ _ => List.mem_toFinset.mpr
      ((allowed_iff _ _ _).mpr ⟨_,σ.property,rfl⟩))
    (fun _ _ _ _ he => Subtype.ext (word_inj he)) ?_
  intro xs hx
  obtain ⟨σ,hσ,rfl⟩ := (allowed_iff p m xs).mp (List.mem_toFinset.mp hx)
  exact ⟨⟨σ,hσ⟩,mem_univ _,rfl⟩


private theorem prim_allowed : Primrec₂ (fun (p : Raw × ℕ) xs => allowed p.1 p.2 xs) := by
  let X := (Raw × ℕ) × List ℕ
  have hp : Primrec (fun x : X × ℕ => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun x : X × ℕ => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hx : Primrec (fun x : X × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv := (Primrec.list_getD 0).comp hx Primrec.snd
  have ht : Primrec₂ (fun (x : X × ℕ) j =>
      !(x.1.2.getD x.2 0 == x.1.2.getD j 0) || x.2 == j) :=
    (Primrec.or.comp (Primrec.not.comp (Primrec.beq.comp
      (hv.comp Primrec.fst) ((Primrec.list_getD 0).comp (hx.comp Primrec.fst) Primrec.snd)))
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  exact (Primrec.list_all (Primrec.list_range.comp (prim_den.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.and.comp (prim_agree hp hm hv Primrec.snd)
      (Primrec.list_all (Primrec.list_range.comp (prim_den.comp hp)) ht)).to₂).to₂

theorem prim_permCount : Primrec₂ permCount := by
  unfold permCount
  simp only [← List.filterMap_eq_filter]
  refine Primrec.list_length.comp (Primrec.listFilterMap
    (prim_digitRows.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (prim_den.comp Primrec.fst)) ?_)
  exact (Primrec.ite (Primrec.eq.comp prim_allowed (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.word_get,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.word_inj,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.allowed_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.permCount_eq,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_permCount] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
