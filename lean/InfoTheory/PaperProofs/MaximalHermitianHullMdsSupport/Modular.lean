module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Clique
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Capacity

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q k L U t s : ℕ} {B : Finset (ℕ × ℕ)}

theorem Clique.trim (h : Clique q k L U true B) :
    ∃ A : Finset (ℕ × ℕ), B.card - 1 ≤ A.card ∧ Clique q k L U false A := by
  let p := (k-1,k-1)
  refine ⟨B.erase p, ?_, ⟨?_, h.fst.mono (erase_subset _ _), h.snd.mono (erase_subset _ _),
    fun _ hi _ hj => h.cross _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2⟩⟩
  · by_cases hp : p ∈ B
    · rw [card_erase_of_mem hp]
    · rw [erase_eq_of_notMem hp]; omega
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact Or.inl ((h.box x hx).resolve_right fun he => hne he.2)

theorem Clique.range_of (h : Clique q k L U false B) {p : ℕ × ℕ} (hp : p ∈ B) :
    p.1 < L ∧ k ≤ p.2 ∧ p.2 < U := (h.box p hp).resolve_right (by simp)

theorem Clique.cap_bound (h : Clique q k L U false B)
    (hq : 0 < q) (hl : L ≤ k) (hm : (U-1)/q ≤ k-L+t+s) :
    ∃ u v : ℕ, u+v ≤ q ∧ B.card-t ≤ cap q L u ∧ B.card-s ≤ cap q (U-k) v := by
  let I := B.filter fun p => k+t ≤ p.2
  let J := B.filter fun p => p.1+s < L
  let A := I.image fun p => p.1%q
  let C := J.image fun p => p.2%q
  have hi : B.card-t ≤ I.card := by
    have ha : (B.filter fun p => ¬ k+t ≤ p.2).card ≤ t := by
      rw [← card_range t]
      apply card_le_card_of_injOn (fun p => p.2-k)
      · intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        apply mem_range.mpr
        change p.2-k < t
        have := h.range_of hp
        rw [card_range] at hp'
        omega
      · intro p hp r hr he
        have h1 := mem_filter.mp hp
        have h2 := mem_filter.mp hr
        have := h.range_of h1.1
        have := h.range_of h2.1
        change p.2-k = r.2-k at he
        exact h.snd h1.1 h2.1 (show p.2 = r.2 by omega)
    have he := card_filter_add_card_filter_not (s := B) (fun p => k+t ≤ p.2)
    unfold I
    omega
  have hj : B.card-s ≤ J.card := by
    have ha : (B.filter fun p => ¬ p.1+s < L).card ≤ s := by
      rw [← card_range s]
      apply card_le_card_of_injOn (fun p => L-1-p.1)
      · intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        have := h.range_of hp
        apply mem_range.mpr
        change L-1-p.1 < s
        rw [card_range] at hp'
        omega
      · intro p hp r hr he
        have h1 := mem_filter.mp hp
        have h2 := mem_filter.mp hr
        have := h.range_of h1.1
        have := h.range_of h2.1
        change L-1-p.1 = L-1-r.1 at he
        exact h.fst h1.1 h2.1 (show p.1 = r.1 by omega)
    have he := card_filter_add_card_filter_not (s := B) (fun p => p.1+s < L)
    unfold J
    omega
  have hd : Disjoint A C := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨r,hr,he⟩ := mem_image.mp hz'
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    have := h.range_of hp
    have := h.range_of hr
    have hz : q ∣ r.2-p.1 := (Nat.modEq_iff_dvd' (by omega : p.1 ≤ r.2)).mp he.symm
    have hs := h.cross p hp r hr
    rw [swap, Nat.mod_eq_zero_of_dvd hz, mul_zero, add_zero] at hs
    have hle : (r.2-p.1)/q ≤ (U-1)/q := Nat.div_le_div_right (by omega)
    omega
  refine ⟨A.card,C.card,?_,hi.trans ?_,hj.trans ?_⟩
  · rw [← card_union_of_disjoint hd, ← card_range q]
    apply card_le_card
    intro x hx
    rcases mem_union.mp hx with ha|ha <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp ha <;>
      exact mem_range.mpr (Nat.mod_lt _ hq)
  · apply occupancy (a := 0) I (fun p => p.1) (h.fst.mono (filter_subset _ _))
    intro p hp
    simpa using (h.range_of (mem_filter.mp hp).1).1
  · apply occupancy (a := k) J (fun p => p.2) (h.snd.mono (filter_subset _ _))
    intro p hp
    have := h.range_of (mem_filter.mp hp).1
    omega

theorem Clique.psi_bound (h : Clique q k L U false B)
    (hq : 0 < q) (hl : L ≤ k) (h1 : q ≤ L) (h2 : q ≤ U-k)
    (hm : (U-1)/q ≤ k-L+t+s) {x : ℕ} (hx : x ≤ B.card) :
    psi q L (x-t) + psi q (U-k) (x-s) ≤ q := by
  obtain ⟨u,v,hu,hv,hw⟩ := h.cap_bound hq hl hm
  exact (Nat.add_le_add (psi_le hq h1 ((Nat.sub_le_sub_right hx _).trans hv))
    (psi_le hq h2 ((Nat.sub_le_sub_right hx _).trans hw))).trans hu

end InfoTheory.PaperProofs.MaximalHermitianHullMds
