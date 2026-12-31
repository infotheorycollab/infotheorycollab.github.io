module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Projective
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset Module
variable {F : Type*} [Field F] [Fintype F] {q t : ℕ}

namespace Data
variable (D : Data F q t)

theorem max_length : D.length ≤ q*q+1 := by
  have hs := card_le_univ D.S
  rw [D.card] at hs
  unfold length
  split <;> omega

theorem modular_short (hq : 3 ≤ q) (hk : q+1 ≤ t+1) (hn : 2*(t+1) ≤ D.length)
    (hs : D.length ≤ q*q) {i j : ℕ} (he : i+j = (D.length-1)/q) :
    psi q (t+1) (finrank F D.hull-i) +
      psi q (D.length-(t+1)) (finrank F D.hull-j) ≤ q := by
  obtain ⟨B,hB,hc⟩ := D.shorter (by omega) hs
  exact hc.psi_bound (by omega) le_rfl (by omega) (by omega) (by omega) hB.ge

theorem modular_long (hq : 3 ≤ q) (hk : q+1 ≤ t+1) (hn : 2*(t+1) ≤ D.length)
    (hs : D.length = q*q+1) {i j : ℕ} (he : i+j = q-2) :
    psi q t (finrank F D.hull-1-i) +
      psi q (q*q-(t+1)) (finrank F D.hull-1-j) ≤ q := by
  obtain ⟨B,hB,hc⟩ := D.longer hs
  obtain ⟨A,hA,ha⟩ := hc.trim
  have hm : (q*q-1)/q < q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
      (by have := Nat.mul_pos D.pos D.pos; omega)
  exact ha.psi_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem quadratic (hq : 3 ≤ q) (hk : q+1 ≤ t+1) (hn : 2*(t+1) ≤ D.length) :
    let m := (t+1)/q
    let r := (t+1)%q
    finrank F D.hull + m*m ≤ t+1+(m-1-r) := by
  intro m r
  have hmax := D.max_length
  have hm : m < q := (Nat.div_lt_iff_lt_mul D.pos).mpr (by omega)
  have he : t+1 = m*q+r := (Nat.div_add_mod' (t+1) q).symm
  have hr : r < q := Nat.mod_lt _ D.pos
  by_cases hs : D.length ≤ q*q
  · obtain ⟨B,hB,hc⟩ := D.shorter (by omega) hs
    have h := hc.quadratic hq hk he hr hm hs (δ := 0) rfl (by omega)
    omega
  · obtain ⟨B,hB,hc⟩ := D.longer (by omega)
    obtain ⟨A,hA,ha⟩ := hc.trim
    have h := ha.quadratic hq hk he hr hm le_rfl (δ := 1) rfl le_rfl
    omega

theorem hyperbolic (hq : 3 ≤ q) (hk : q+1 ≤ t+1) (hn : 2*(t+1) ≤ D.length) :
    2*D.length*finrank F D.hull < 2*(t+1)*(D.length-(t+1))+3*D.length*q := by
  have hmax := D.max_length
  by_cases hs : D.length ≤ q*q
  · obtain ⟨B,hB,hc⟩ := D.shorter (by omega) hs
    obtain ⟨h1,h2⟩ := strict_error D.pos hs (by omega : 0 < t+1) hn
    rw [← hB]
    exact (Nat.mul_le_mul_left _ (hc.hyperbolic D.pos (by omega))).trans_lt (h1.trans h2)
  · have hlen : D.length = q*q+1 := by omega
    rw [hlen] at hn ⊢
    apply full_error hq hn (Nat.div_add_mod' (t+1) q).symm (Nat.mod_lt _ D.pos)
      (Nat.div_pos (by omega) D.pos)
    rw [← hlen] at hn
    exact D.quadratic hq hk hn

theorem short (hq : 3 ≤ q) (ht : t = q) (hn : D.length = 2*(q+1)) :
    finrank F D.hull ≤ (q+4)/2 := by
  subst t
  have hs : D.length ≤ q*q := by nlinarith
  obtain ⟨B,hB,hc⟩ := D.shorter (by omega) hs
  rw [hn] at hc
  rw [← hB]
  exact hc.short_bound hq

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
