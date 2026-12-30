import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Service

namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
open Multiset
variable {X : Type*}

def ThreeThree (m : Multiset X) := ∃ p q, p ≠ q ∧ m = copies p 3 + copies q 3

/-- Exhaustion by removing two pairs. The residual multiset has just two elements. -/
theorem classify (C : Multiset X → Prop)
    (one : ∀ p n (l : List X), n + l.length = 6 → 0 < n → (p::l).Nodup →
      C (copies p n + ↑l))
    (two : ∀ p q r s : X, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      C ↑[p,p,q,q,r,s])
    (three : ∀ p q r : X, p ≠ q → p ≠ r → q ≠ r → C ↑[p,p,q,q,r,r])
    (mixed : ∀ p q r : X, p ≠ q → p ≠ r → q ≠ r → C ({r} + copies p 3 + copies q 2))
    (four : ∀ p q : X, p ≠ q → C (copies p 4 + copies q 2))
    (m : Multiset X) (size : card m = 6) (not33 : ¬ ThreeThree m) : C m := by
  classical
  by_cases nd : m.Nodup
  · obtain ⟨p,hp⟩ := exists_mem_of_ne_zero (show m ≠ 0 by intro h; simp [h] at size)
    obtain ⟨t,rfl⟩ := exists_cons_of_mem hp
    obtain ⟨l,rfl⟩ := Quotient.exists_rep t
    simp at size
    exact one p 1 l (by omega) (by decide) nd
  rw [nodup_iff_ne_cons_cons] at nd
  push Not at nd
  obtain ⟨p,t,ht⟩ := nd
  let u := t.filter (fun x ↦ ¬x = p)
  have pu : p ∉ u := by simp [u]
  have et : replicate (count p t) p + u = t := by
    rw [← filter_eq']; exact filter_add_not _ _
  by_cases hu : u.Nodup
  · have em : m = copies p (2 + count p t) + u := by
      rw [copies, replicate_add, add_assoc, et, ht]
      simp [replicate_succ]
    rw [em] at size ⊢
    generalize u = v at pu hu size ⊢
    obtain ⟨l,rfl⟩ := Quotient.exists_rep v
    simp [copies] at size
    exact one _ _ l (by omega) (by omega) (List.nodup_cons.mpr ⟨pu,hu⟩)
  rw [nodup_iff_ne_cons_cons] at hu
  push Not at hu
  obtain ⟨q,v,hq⟩ := hu
  have pq : p ≠ q := by intro h; apply pu; simp [hq,h]
  have em : m = p ::ₘ p ::ₘ q ::ₘ q ::ₘ (replicate (count p t) p + v) := by
    conv => lhs; rw [ht, ← et, hq, add_cons,add_cons]
  rw [em] at size
  simp only [card_cons] at size
  obtain ⟨r,s,hrs⟩ := card_eq_two.mp (show card (replicate (count p t) p + v) = 2 by omega)
  rw [hrs] at em
  change m = ↑[p,p,q,q,r,s] at em
  rw [em] at not33 ⊢
  by_cases pr : p = r
  · subst r
    by_cases ps : p = s
    · subst s; convert four p q pq using 1
      simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
    by_cases qs : q = s
    · subst s; apply False.elim; apply not33; refine ⟨p,q,pq,?_⟩
      simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
    convert mixed p q s pq ps qs using 1
    simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
  by_cases qr : q = r
  · subst r
    by_cases ps : p = s
    · subst s; apply False.elim; apply not33; refine ⟨p,q,pq,?_⟩
      simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
    by_cases qs : q = s
    · subst s; convert four q p pq.symm using 1
      simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
    convert mixed q p s pq.symm qs ps using 1
    simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
  by_cases ps : p = s
  · subst s; convert mixed p q r pq pr qr using 1
    simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
  by_cases qs : q = s
  · subst s; convert mixed q p r pq.symm qr pr using 1
    simp only [←cons_coe,coe_nil,copies,replicate_succ,replicate_zero,←singleton_add,add_zero]; ac_rfl
  by_cases rs : r = s
  · subst s; exact three p q r pq pr qr
  exact two p q r s pq pr ps qr qs rs

end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
