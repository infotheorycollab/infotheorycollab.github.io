module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Twin

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q i a : ℕ} {B : Finset (ℕ × ℕ)}

structure Excluded (q a : ℕ) (B : Finset (ℕ × ℕ)) : Prop where
  ha : a ≤ q-2
  find : ∀ i ≤ 2*q-2, i ≠ a → i ≠ q+a → i ≠ q-1 → ∃ e, (i,e) ∈ B
  res : ∀ p ∈ B, p.1 ≤ q+1 → p.2%q = 0 ∨ p.2%q = q-1-a

namespace Twin
variable (h : Twin q B) (hne : ∀ p ∈ B, 0 < p.2)
include h hne

theorem pair_absent {p : ℕ × ℕ} (hp : p ∈ low q B) (hv : p.2%q ≠ 0) :
    let a := q-1-p.2%q
    a ≤ q-2 ∧ {a,q+a} ⊆ (range (2*q-1)) \ (B.image Prod.fst) := by
  intro a
  have hq := h.hq
  have hu := Nat.mod_lt p.2 (show 0 < q by omega)
  have he : (p.2+a)%q = q-1 := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show a < q by unfold a;omega),
      Nat.mod_eq_of_lt (show p.2%q + a < q by unfold a; omega)]
    unfold a
    omega
  have ha : a ≤ q-2 := by unfold a;omega
  refine ⟨ha,insert_subset (h.absent hne hp (by omega) he) (singleton_subset_iff.mpr
    (h.absent hne hp (by omega) ?_))⟩
  rwa [show p.2+(q+a) = p.2+a+q by omega,Nat.add_mod_right]

theorem exclude : ∃ a, Excluded q a B := by
  obtain ⟨p,hp,hv⟩ := h.residue_diff 0
  let a := q-1-p.2%q
  let M := range (2*q-1) \ (B.image Prod.fst)
  have hq := h.hq
  obtain ⟨ha,hp'⟩ := h.pair_absent hne hp hv
  change a ≤ q-2 at ha
  change {a,q+a} ⊆ M at hp'
  have res : ∀ r ∈ B, r.1 ≤ q+1 → r.2%q = 0 ∨ r.2%q = q-1-a := by
    intro r hr hd
    by_cases hr' : r.2%q = 0
    · exact .inl hr'
    right
    obtain ⟨hb,hs⟩ := h.pair_absent hne (show r ∈ low q B from mem_filter.mpr ⟨hr,hd⟩) hr'
    let b := q-1-r.2%q
    change b ≤ q-2 at hb
    change {b,q+b} ⊆ M at hs
    have hu := Nat.mod_lt r.2 (show 0 < q by omega)
    by_contra hn
    have hab : a ≠ b := by unfold b;omega
    have hm : ({a,q+a} ∪ ({b,q+b} : Finset ℕ)).card ≤ 3 :=
      (card_le_card (union_subset hp' hs)).trans h.missing
    have hd' : Disjoint ({a,q+a} : Finset ℕ) {b,q+b} := by simp;omega
    rw [card_union_of_disjoint hd',card_pair (by omega),card_pair (by omega)] at hm
    omega
  obtain ⟨r,hr,hv'⟩ := h.residue_diff (q-1-a)
  have hr' := (res r (mem_filter.mp hr).1 (mem_filter.mp hr).2).resolve_right hv'
  have hm : q-1 ∈ M := by
    apply h.absent hne hr (by omega)
    rw [Nat.add_mod,hr',zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have hM : insert (q-1) ({a,q+a} : Finset ℕ) = M := by
    apply eq_of_subset_of_card_le (insert_subset hm hp')
    rw [card_insert_of_notMem (by simp; omega),card_pair (by omega)]
    exact h.missing
  refine ⟨a,ha,?_,res⟩
  intro i hi h1 h2 h3
  have hi' : i ∈ B.image Prod.fst := by
    by_contra hn
    have : i ∈ M := mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩
    rw [← hM] at this
    simp [h1,h2,h3] at this
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
  exact ⟨p.2,hp⟩

end Twin
end InfoTheory.PaperProofs.MaximalHermitianHullMds
