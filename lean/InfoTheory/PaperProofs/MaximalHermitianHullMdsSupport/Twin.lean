module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Bounds

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q i j e u v a : ℕ} {B : Finset (ℕ × ℕ)}

def ceilingE (q : ℕ) := (q-2)*q

theorem ceiling_add (hq : 4 ≤ q) : ceilingE q + 2*q = q*q := by
  unfold ceilingE
  rw [Nat.sub_mul]
  exact Nat.sub_add_cancel (Nat.mul_le_mul_right q (by omega))

theorem ceiling_split (hq : 4 ≤ q) : ceilingE q = (q-3)*q+q := by
  unfold ceilingE
  rw [show q-2 = q-3+1 by omega,Nat.succ_mul]

theorem digit_shift (hq : 4 ≤ q) (h : e = u*q+v) (hv : v < q) :
    swap q e = v*q+u := by
  rw [h,swap,Nat.add_comm (u*q),Nat.add_mul_div_right _ _ (by omega : 0 < q),
    Nat.div_eq_of_lt hv,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hv,
    zero_add,Nat.mul_comm q v,Nat.add_comm]

theorem blocks (hq : 4 ≤ q) (h : e = u*q+v) (hv : v < q) (hs : swap q e ≤ e) : v ≤ u := by
  rw [digit_shift hq h hv,h] at hs
  by_contra! hn
  have he := Nat.mul_le_mul_right q hn
  rw [Nat.succ_mul] at he
  omega

structure Twin (q : ℕ) (B : Finset (ℕ × ℕ)) : Prop where
  hq : 4 ≤ q
  size : 2*q-4 ≤ B.card
  box : ∀ p ∈ B, p.1 ≤ 2*q-2 ∧ p.2 < ceilingE q
  fst : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑B
  snd : Set.InjOn (fun p : ℕ × ℕ => p.2) ↑B
  cross : ∀ p ∈ B, ∀ r ∈ B, swap q (p.2+r.1) ≤ p.1+r.2

namespace Twin
variable (h : Twin q B) (hne : ∀ p ∈ B, 0 < p.2)
include h

theorem missing : ((range (2*q-1)) \ (B.image Prod.fst)).card ≤ 3 := by
  have hs : B.image Prod.fst ⊆ range (2*q-1) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    have := h.box _ hp
    have := h.hq
    exact mem_range.mpr (by omega)
  rw [card_sdiff_of_subset hs,card_image_of_injOn h.fst,card_range]
  have := h.size
  omega

def low (q : ℕ) (B : Finset (ℕ × ℕ)) := B.filter fun p => p.1 ≤ q+1

theorem low_size : q-1 ≤ (low q B).card := by
  have hi : (B.filter fun p => ¬ p.1 ≤ q+1).card ≤ q-3 := by
    rw [← card_range (q-3)]
    apply card_le_card_of_injOn (fun p => p.1-(q+2))
    · intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      have := h.box _ hp
      apply mem_range.mpr
      change p.1-(q+2) < _
      omega
    · intro p hp r hr he
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hr,hd'⟩ := mem_filter.mp hr
      change p.1-(q+2) = r.1-(q+2) at he
      exact h.fst hp hr (show p.1 = r.1 by omega)
  have := card_filter_add_card_filter_not (s := B) (fun p => p.1 ≤ q+1)
  have := h.size
  have := h.hq
  unfold low
  omega

theorem residue_diff (v : ℕ) : ∃ p ∈ low q B, p.2%q ≠ v := by
  by_contra! hs
  have hq := h.hq
  have hi : (low q B).card ≤ q-2 := by
    rw [← card_range (q-2)]
    apply card_le_card_of_injOn (fun p => p.2/q)
    · intro p hp
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (h.box _ (mem_filter.mp hp).1).2)
    · intro p hp r hr he
      have hp' := Nat.div_add_mod' p.2 q
      have hr' := Nat.div_add_mod' r.2 q
      change p.2/q = r.2/q at he
      rw [hs p hp,he] at hp'
      rw [hs r hr] at hr'
      exact h.snd (mem_filter.mp hp).1 (mem_filter.mp hr).1 (show p.2 = r.2 by omega)
  have := h.low_size
  omega

include hne

theorem absent {p : ℕ × ℕ} (hp : p ∈ low q B) (hi : i < 2*q-1) (he : (p.2+i)%q = q-1) :
    i ∈ (range (2*q-1)) \ (B.image Prod.fst) := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr hi,?_⟩
  intro h'
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h'
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have hq := h.hq
  have hb := (h.box r hr).2
  have hx := h.cross p hp r hr
  have hu := ceiling_add hq
  rw [swap,he,Nat.mul_sub,Nat.mul_one] at hx
  have hz : (p.2+r.1)/q = 0 := Nat.eq_zero_of_le_zero (by omega)
  have hy := Nat.mod_add_div (p.2+r.1) q
  rw [hz,Nat.mul_zero,he] at hy
  have hp' := hne p hp
  have hp1 : p.1 = q+1 := by omega
  have he1 : p.2 = q-1 := by
    by_contra hn
    have hh := blocks hq (show p.2+p.1 = 1*q+(p.2+1) by omega) (by omega) (by simpa only [Nat.add_comm] using h.cross p hp p hp)
    omega
  have hr1 : r.1 = 0 := by omega
  have hr2 : r.2 = (q-3)*q+(q-1) := by have := ceiling_split hq; omega
  have hh := blocks hq (show r.2+r.1 = (q-3)*q+(q-1) by omega) (by omega) (by simpa only [Nat.add_comm] using h.cross r hr r hr)
  omega

end Twin
end InfoTheory.PaperProofs.MaximalHermitianHullMds
