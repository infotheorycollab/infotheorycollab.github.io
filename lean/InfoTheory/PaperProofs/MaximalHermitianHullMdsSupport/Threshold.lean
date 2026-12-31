module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.EZero
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Constant
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Exact

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m i : ℕ}
variable {B : Finset (ℕ × ℕ)}

theorem Clique.reflection (h : Clique q (t+1) t (q*q) false B)
    (hq : 4 ≤ q) (ht : t+1 = 2*q) (hc : 2*q-4 ≤ B.card) :
    ∃ p ∈ B, p.2 = q*q-1 := by
  let f := fun p : ℕ × ℕ => (p.1,q*q-1-p.2)
  have hi : Set.InjOn f ↑B := by
    intro p hp r hr he
    exact h.fst hp hr (show (f p).1 = (f r).1 from congrArg Prod.fst he)
  have hh : Twin q (B.image f) := by
    refine ⟨hq,by rwa [card_image_of_injOn hi],?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
      have := h.range_of hp₁
      have := ceiling_add hq
      dsimp [f]
      omega
    · intro p hp r hr he
      obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
      obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
      exact congrArg f (h.fst hp₁ hr₁ he)
    · intro p hp r hr he
      obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
      obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
      have := h.range_of hp₁
      have := h.range_of hr₁
      dsimp [f] at he
      exact congrArg f (h.snd hp₁ hr₁ (show p.2 = r.2 by omega))
    · intro p hp r hr
      obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
      obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
      have := h.range_of hp₁
      have := h.range_of hr₁
      have hx := h.cross r hr₁ p hp₁
      have hy : q*q-1-p.2+r.1 < q*q := by omega
      rw [show p.2-r.1 = q*q-1-(q*q-1-p.2+r.1) by omega,swap_complement (by omega) hy] at hx
      dsimp [f]
      have := swap_lt (by omega : 0 < q) hy
      omega
  obtain ⟨p,hp,he⟩ := hh.e_zero
  obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
  dsimp [f] at he
  have := h.range_of hp₁
  exact ⟨p,hp₁,by omega⟩

namespace Data
variable (D : Data F q t)
theorem constant_threshold (hq : 4 ≤ q) (ht : t+1 = 2*q)
    {c : F} (hc : c ≠ 0) (hw : ∀ x, D.w x = c) :
    finrank F D.hull + 4 ≤ t+1 := by
  let A : Finset ℕ := {q-2,q-1,2*q-2,t}
  have ha : ∀ i ∈ A, i ≤ t := by
    intro i hi
    simp [A] at hi
    omega
  have he := ceiling_add hq
  unfold ceilingE at he
  have hq' := Nat.mul_le_mul_right q hq
  have hz : ∀ f, D.InHull f → ∀ i ∈ A, f.coeff i = 0 := by
    intro f hf i hi
    have hs : q*q-1-t < swap q t := by
      rw [digit_shift hq (show t = 1*q+(q-1) by omega) (by omega),Nat.sub_mul,one_mul]
      omega
    have ht' := D.large_swap hc hw hf le_rfl hs
    simp [A] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · have hh := D.const_coeff hw f (hf.1.trans_lt (by omega)) (by omega : q-2 < q*q)
      rw [digit_shift hq (show q-2 = 0*q+(q-2) by rw [zero_mul,zero_add]) (by omega),
        add_zero,show (q-2)*q = q*q-1-t by omega,((D.hull_iff hf.1).mp hf).2,ht',
        zero_pow D.pos.ne',mul_zero,eq_comm] at hh
      exact (pow_eq_zero_iff D.pos.ne').mp ((mul_eq_zero.mp hh).resolve_left hc)
    · apply D.large_swap hc hw hf (by omega)
      rw [digit_shift hq (show q-1 = 0*q+(q-1) by rw [zero_mul,zero_add]) (by omega),Nat.sub_mul,one_mul]
      omega
    · apply D.large_swap hc hw hf (by omega)
      rw [digit_shift hq (show 2*q-2 = 1*q+(q-2) by omega) (by omega)]
      omega
    · exact ht'
  have hA := D.forbid _ ha hz
  have hh : A.card = 4 := by
    unfold A
    rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
      card_pair (by omega)]
  rwa [hh] at hA

theorem upper_threshold (hq : 4 ≤ q) (ht : t+1 = 2*q) (hn : D.length = q*q+1) :
    finrank F D.hull + 4 ≤ t+1 := by
  by_contra! h
  obtain ⟨B,hB,hc,hf⟩ := D.core hn
  obtain ⟨p,hp₁,he⟩ := hB.reflection hq ht (by omega)
  obtain ⟨f,hf,rfl⟩ := hf p hp₁
  have hb := hB.range_of hp₁
  have := D.phi_lt f
  have := Nat.mul_le_mul_right q hq
  simp only [pair] at he hb
  obtain ⟨c,hc,hw⟩ := D.rigid (by omega) hn hf (.inr (by omega)) (by omega)
  exact h.not_ge (D.constant_threshold hq ht hc hw)
end Data

variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem threshold (hc : Fintype.card F = (p^r)*(p^r)) (hq : 4 ≤ p^r) :
    Exact F (p^r) (2*p^r-1) (p^r*p^r+1) (2*p^r-4) := by
  have he : (p^r-2)+(2*p^r-1) = peak (p^r) 2 := by unfold peak;omega
  have hh := multiplier_exists hc (by omega) he (s := 0) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*p^r),Nat.sub_zero] at hh
  exact ⟨hh,fun D _ hn => by have := D.upper_threshold hq (by omega) hn;omega⟩
end InfoTheory.PaperProofs.MaximalHermitianHullMds
