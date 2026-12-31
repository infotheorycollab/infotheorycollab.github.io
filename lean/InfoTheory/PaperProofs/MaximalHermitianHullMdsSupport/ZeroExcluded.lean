module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Forbidden

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q i e a : ℕ} {B : Finset (ℕ × ℕ)}

theorem last_line (hq : 4 ≤ q) (hb : e < ceilingE q) (hl : (q-3)*q ≤ e) :
    e = (q-3)*q+e%q := by
  have := ceiling_split hq
  have he : e%q = e - (q-3)*q := by
    conv_lhs =>
      rw [show e = e - (q-3)*q + (q-3)*q by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  omega

namespace Twin
variable (h : Twin q B) (hne : ∀ p ∈ B, 0 < p.2)
include h

theorem loc (hi : (i,e) ∈ B) : e < ceilingE q := (h.box _ hi).2

theorem sum_cross {j f : ℕ} (hi : (i,e) ∈ B) (hj : (j,f) ∈ B) :
    swap q (e+j) ≤ i+f := h.cross _ hi _ hj

theorem origin (hi : (0,e) ∈ B) {j f : ℕ} (hj : (j,f) ∈ B) : (e+j)%q < q-2 := by
  have hs := h.sum_cross hi hj
  have hf := h.loc hj
  unfold swap at hs
  unfold ceilingE at hf
  by_contra! hn
  have hh := Nat.mul_le_mul_right q hn
  rw [Nat.mul_comm ((e+j)%q)] at hh
  have := Nat.zero_le ((e+j)/q)
  omega

include hne

theorem excluded_zero (g : Excluded q a B) : a = 0 := by
  by_contra hn
  have hq := h.hq
  have ha := g.ha
  obtain ⟨e,hp⟩ := g.find 0 (by omega) (Ne.symm hn) (by omega) (by omega)
  have he : e%q = 0 := by
    rcases g.res _ hp (by simp) with he|he
    · exact he
    change e%q = q-1-a at he
    obtain ⟨f,hf⟩ := g.find (a-1) (by omega) (by omega) (by omega) (by omega)
    have hh := h.origin hp hf
    rw [Nat.add_mod,he,Nat.mod_eq_of_lt (show a-1 < q by omega),
      Nat.mod_eq_of_lt (by omega)] at hh
    omega
  have ha' : a = q-2 := by
    by_contra h'
    obtain ⟨f,hf⟩ := g.find (q-2) (by omega) (Ne.symm h') (by omega) (by omega)
    have hh := h.origin hp hf
    rw [Nat.add_mod,he,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)] at hh
    omega
  obtain ⟨f,hf⟩ := g.find (q-3) (by omega) (by omega) (by omega) (by omega)
  have hr := g.res _ hf (by dsimp; omega)
  change f%q = 0 ∨ f%q = q-1-a at hr
  have hs := h.sum_cross hp hf
  have hp' : 0 < e := hne _ hp
  have hu := Nat.div_add_mod' e q
  rw [he,Nat.add_zero] at hu
  have hpos : 0 < e/q := by
    by_contra! hn'
    rw [show e/q = 0 from Nat.eq_zero_of_le_zero hn',Nat.zero_mul] at hu
    omega
  rw [digit_shift hq (show e+(q-3) = (e/q)*q+(q-3) by omega) (by omega)] at hs
  have ht := last_line hq (h.loc hf) (by omega)
  have hh := blocks hq (show f+(q-3) = (q-3)*q+(q-2) by omega) (by omega) (by simpa only [Nat.add_comm] using h.sum_cross hf hf)
  omega

end Twin
end InfoTheory.PaperProofs.MaximalHermitianHullMds
