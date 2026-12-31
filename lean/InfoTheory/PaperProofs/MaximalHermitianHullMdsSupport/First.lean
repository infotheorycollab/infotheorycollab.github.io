module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Bounds

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q k t U m : ℕ} {B : Finset (ℕ × ℕ)}

theorem Clique.cut (h : Clique q (t+1) t U false B)
    (hz : ∀ p ∈ B, 0 < p.1) :
    ∃ A, Clique q t (t-1) (U-1) false A ∧ A.card = B.card := by
  let f := fun p : ℕ × ℕ => (p.1-1,p.2-1)
  have hi : Set.InjOn f ↑B := by
    intro p hp r hr he
    have := hz _ hp
    have := hz _ hr
    exact h.fst hp hr (by simp only [f,Prod.mk.injEq] at he; change p.1 = r.1; omega)
  refine ⟨B.image f,⟨?_,?_,?_,?_⟩,card_image_of_injOn hi⟩
  · intro p hp
    obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
    left
    have := hz _ hp₁
    have := h.range_of hp₁
    dsimp [f]
    omega
  · intro p hp r hr he
    obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
    obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
    have := hz _ hp₁
    have := hz _ hr₁
    exact congrArg f (h.fst hp₁ hr₁ (by dsimp [f] at he; change p.1 = r.1;omega))
  · intro p hp r hr he
    obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
    obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
    have := h.range_of hp₁
    have := h.range_of hr₁
    exact congrArg f (h.snd hp₁ hr₁ (by dsimp [f] at he; change p.2 = r.2;omega))
  · intro p hp r hr
    obtain ⟨p,hp₁,rfl⟩ := mem_image.mp hp
    obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
    have := hz _ hp₁
    have := hz _ hr₁
    dsimp [f]
    rw [show p.2-1-(r.1-1) = p.2-r.1 by omega,show r.2-1-(p.1-1) = r.2-p.1 by omega]
    exact h.cross _ hp₁ _ hr₁

theorem Clique.first (h : Clique q (t+1) t (q*q) false B)
    (hq : 4 ≤ q) (hm : 1 ≤ m) (hm' : 2*m < q)
    (ht : t+m+2 = m*q+q) (hc : t ≤ B.card + m*m) :
    ∃ p ∈ B, p.1 = 0 := by
  by_contra! he
  obtain ⟨A,hA,hcA⟩ := h.cut fun p hp₁ => Nat.pos_of_ne_zero (he p hp₁)
  have hh := Nat.mul_le_mul_right q hm
  rw [one_mul] at hh
  have hx : (q*q-1-1)/q < q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by have := Nat.mul_pos (show 0 < q by omega) (show 0 < q by omega); omega)
  have hx' : (q*q-1-1)/q ≤ t-(t-1)+0+(q-2) := by omega
  obtain ⟨u,v,hc',ha,hb⟩ := hA.cap_bound (by omega) (by omega) hx'
  have h1 := cap_le (u := u) (by omega : 0 < q) (show t-1 ≤ m*q+(q-m-3) by omega) (by omega)
  have h2 := cap_le (u := v) (by omega : 0 < q)
      (show q*q-1-t ≤ (q-m)*q+0 by rw [Nat.sub_mul]; omega) (by omega)
  by_cases hsmall : u ≤ q-m
  · have hv := Nat.mul_le_mul_left m hsmall
    rw [Nat.mul_sub] at hv
    have hv' := Nat.mul_le_mul_left m (show m ≤ q by omega)
    omega
  · have hv := Nat.mul_le_mul_left (q-m) (show v ≤ m-1 by omega)
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul q m m, Nat.mul_comm q m] at hv
    have hv' := Nat.mul_le_mul_left (q-m) hm
    rw [Nat.mul_one,Nat.sub_mul,Nat.mul_comm q] at hv'
    omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds
