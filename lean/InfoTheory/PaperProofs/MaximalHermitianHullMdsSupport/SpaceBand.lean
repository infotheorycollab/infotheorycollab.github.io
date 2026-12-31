module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Supported

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m b c r s n : ℕ}

theorem space_interval (_hq : 1 < q) (he : c*b = q)
    (hc : 2 ≤ c) (hm : 1 ≤ m) (hm' : 2*m < b)
    (hk : t+1 = m*q+r) (hr : r ≤ b-m) :
    max 1 (m-1) ≤ b-m ∧ 2*(t+1) < b*q := by
  have h1 := Nat.mul_le_mul_right b hc
  have h2 := Nat.mul_le_mul_right q hm'
  rw [Nat.succ_mul,Nat.mul_assoc] at h2
  omega

theorem Data.space_upper (D : Data F q t) (hq : 1 < q)
    (he : c*b = q) (hc : 2 ≤ c) (hm : 1 ≤ m) (hm' : 2*m < b)
    (hk : t+1 = m*q+r) (hr : max 1 (m-1) ≤ r) (hr' : r ≤ b-m)
    (hn : D.length ≤ b*q) (ht : 2*(t+1) ≤ D.length) :
    finrank F D.hull + c*(m*m) ≤ t+1 := by
  have h1 := Nat.mul_le_mul_right b hc
  have h2 := Nat.mul_le_mul_right q (show b ≤ q by omega)
  have h3 := Nat.mul_le_mul_left c (show m ≤ b by omega)
  have h4 := Nat.mul_le_mul_left c hm
  rw [Nat.mul_one] at h4
  have ht' : 0 < t+1 := by omega
  obtain ⟨B,hB,h⟩ := D.shorter (by omega) (by omega)
  have hx : (D.length-1)/q < b := (Nat.div_lt_iff_lt_mul D.pos).mpr (by omega)
  have hx' : (D.length-1)/q ≤ (t+1)-(t+1)+0+(b-1) := by omega
  obtain ⟨u,v,hc',ha,hb⟩ := h.cap_bound D.pos le_rfl hx'
  have hu := cap_le (u := u) D.pos hk.le (by omega)
  have hv := cap_le (u := v) D.pos
    (show D.length-(t+1) ≤ (b-m)*q+0 by rw [Nat.sub_mul];omega) (by omega)
  have hm1 := Nat.mul_le_mul_left m (show c*m ≤ q by omega)
  have he1 : m*(c*m) = c*(m*m) := by ring
  by_cases hsmall : u ≤ q-c*m
  · have hmul := Nat.mul_le_mul_left m hsmall
    rw [Nat.mul_sub] at hmul
    omega
  · have hmul := Nat.mul_le_mul_left (b-m) (show v ≤ c*m-1 by omega)
    have he2 : b*(c*m) = m*q := by rw [← he]; ring
    have hpos := Nat.mul_le_mul_left (b-m) (show 1 ≤ c*m by omega)
    rw [Nat.mul_one,Nat.sub_mul,he2] at hpos
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul b m (c*m),he2] at hmul
    omega

theorem space_exact [DecidableEq F] (hq : 1 < q) (hF : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q)
    {V : Finset F} (hv : Space q b V) (he : c*b = q)
    (hc : 2 ≤ c) (hm : 1 ≤ m) (hm' : 2*m < b)
    (hk : t+1 = m*q+r) (hr : max 1 (m-1) ≤ r)
    (hn : n+s = b*q) (hd : r+s ≤ b-m) (ht : 2*(t+1) ≤ n) :
    Exact F q t n (t+1-c*(m*m)) := by
  have h1 := Nat.mul_le_mul_right b hc
  obtain ⟨D,hD,hl,_,hh⟩ := space_lower (t := t) hq hF σ hp hv he hc (by omega)
    (by omega : m < b) hn (by omega)
  refine ⟨⟨D,hD,hl,by omega⟩,fun E _ hE => ?_⟩
  have := E.space_upper hq he hc hm hm' hk hr (by omega) (by omega) (by omega)
  omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds
