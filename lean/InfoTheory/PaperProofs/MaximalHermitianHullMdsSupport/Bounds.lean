module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Modular
import Mathlib.Tactic.Linarith

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q k L U u z r δ m : ℕ} {B : Finset (ℕ × ℕ)}

theorem cap_le (hq : 0 < q) (hl : L ≤ z*q+r) (hr : r < q) :
    cap q L u ≤ z*u+r := by
  have hd : L/q < z+1 := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.add_mul,one_mul]; omega)
  unfold cap
  by_cases h : L/q = z
  · have he := Nat.mod_add_div L q
    rw [h, Nat.mul_comm q] at he
    rw [h]
    omega
  · have he := Nat.mul_le_mul_right u (show L/q+1 ≤ z by omega)
    rw [Nat.add_mul, one_mul] at he
    omega

theorem Clique.quadratic (h : Clique q k L U false B) (hq : 3 ≤ q)
    (hk : q+1 ≤ k) (he : k = m*q+r) (hr : r < q) (hm : m < q)
    (hu : U ≤ q*q) (hl : L+δ = k) (hd : δ ≤ 1) :
    B.card + δ + m*m ≤ k + (m-1-r) := by
  have hm' : 1 ≤ m := by
    by_contra! e
    rw [show m = 0 by omega, zero_mul] at he
    omega
  have hx : (U-1)/q < q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by have := Nat.mul_pos (show 0 < q by omega) (show 0 < q by omega); omega)
  have hx' : (U-1)/q ≤ k-L+0+(q-1-δ) := by omega
  obtain ⟨u,v,hc,ha,hb⟩ := h.cap_bound (by omega) (by omega) hx'
  have h1 := cap_le (u := u) (by omega : 0 < q) (show L ≤ m*q+(r-δ) by omega)
      (by omega)
  have h2 := cap_le (u := v) (by omega : 0 < q)
      (show U-k ≤ (q-m)*q+0 by rw [Nat.sub_mul]; omega) (by omega)
  by_cases hsmall : u ≤ q-m
  · have hv := Nat.mul_le_mul_left m hsmall
    rw [Nat.mul_sub] at hv
    have hv' := Nat.mul_le_mul_left m hm.le
    by_cases e : r = 0
    · have : 2 ≤ m := by
        by_contra! h
        rw [show m = 1 by omega, one_mul] at he
        omega
      omega
    · omega
  · have hv := Nat.mul_le_mul_left (q-m) (show v ≤ m-1 by omega)
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul q m m, Nat.mul_comm q m] at hv
    have hm1 := Nat.mul_le_mul_left m hm.le
    have hm2 := Nat.mul_le_mul_left (q-m) hm'
    rw [Nat.mul_one, Nat.sub_mul, Nat.mul_comm q] at hm2
    omega

theorem Clique.short_bound (h : Clique q (q+1) (q+1) (2*(q+1)) false B)
    (hq : 3 ≤ q) : B.card ≤ (q+4)/2 := by
  have hx : (2*(q+1)-1)/q < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega)
  obtain ⟨u,v,hc,ha,hb⟩ := h.cap_bound (by omega) le_rfl
    (show (2*(q+1)-1)/q ≤ q+1-(q+1)+1+1 by omega)
  have h1 := cap_le (u := u) (by omega : 0 < q)
    (show q+1 ≤ 1*q+1 by omega) (by omega)
  have h2 := cap_le (u := v) (by omega : 0 < q)
    (show 2*(q+1)-(q+1) ≤ 1*q+1 by omega) (by omega)
  omega

theorem Clique.hyperbolic (h : Clique q k k U false B) (hq : 0 < q) (hk : 0 < k) :
    B.card ≤ ((k ⌈/⌉ q) * (((U-k) ⌈/⌉ q)*q + (U-1)/q)) /
      ((k ⌈/⌉ q) + ((U-k) ⌈/⌉ q)) := by
  let a := k ⌈/⌉ q
  let b := (U-k) ⌈/⌉ q
  have h1 : k ≤ a*q := by rw [Nat.mul_comm]; exact (ceilDiv_le_iff_le_mul hq).mp le_rfl
  have h2 : U-k ≤ b*q := by rw [Nat.mul_comm]; exact (ceilDiv_le_iff_le_mul hq).mp le_rfl
  have ha : 0 < a := by
    by_contra! he
    rw [show a = 0 by omega, zero_mul] at h1
    omega
  obtain ⟨u,v,hc,hu,hv⟩ := h.cap_bound hq le_rfl
    (show (U-1)/q ≤ k-k+0+(U-1)/q by omega)
  have hl := hu.trans (cap_le hq (show k ≤ a*q+0 from h1) hq)
  have hr := hv.trans (cap_le hq (show U-k ≤ b*q+0 from h2) hq)
  have hl' := Nat.mul_le_mul_left b (show B.card ≤ a*u by omega)
  have hr' := Nat.mul_le_mul_left a (show B.card ≤ b*v+(U-1)/q by omega)
  have hc' := Nat.mul_le_mul_left (a*b) hc
  change B.card ≤ a*(b*q+(U-1)/q)/(a+b)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < a+b)).mpr
  linarith only [hl',hr',hc']
end InfoTheory.PaperProofs.MaximalHermitianHullMds
