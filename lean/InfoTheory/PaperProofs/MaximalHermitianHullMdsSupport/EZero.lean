module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.ZeroExcluded

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset
variable {q i e a : ℕ} {B : Finset (ℕ × ℕ)}

namespace Twin
variable (h : Twin q B)
include h

theorem unique {j f : ℕ} (hi : (i,e) ∈ B) (hj : (j,f) ∈ B) (he : e = f) : i = j :=
  congrArg Prod.fst (h.snd hi hj he)

theorem high_pair (g : Excluded q 0 B) (hp : (1,e) ∈ B) (he : e%q = q-1) {f : ℕ}
    (hf : (q-2,f) ∈ B) : f = ceilingE q - 1 := by
  have hq := h.hq
  have hs := h.sum_cross hp hf
  have hnonneg := Nat.zero_le (e/q)
  have hu := Nat.div_add_mod' e q
  rw [he] at hu
  rw [digit_shift hq (show e+(q-2) = (e/q+1)*q+(q-3) by rw [Nat.succ_mul];omega) (by omega)] at hs
  have hl := last_line hq (h.loc hf) (by omega)
  have hr := g.res _ hf (by dsimp;omega)
  change f%q = 0 ∨ f%q = q-1-0 at hr
  have hh := ceiling_split hq
  by_contra hn
  have hv := blocks hq (show f+(q-2) = (q-3)*q+(q-2) by omega) (by omega) (by simpa only [Nat.add_comm] using h.sum_cross hf hf)
  omega

theorem top_pair (g : Excluded q 0 B) (hp : (1,e) ∈ B) (he : e%q = q-1) {f y : ℕ}
    (hf : (q-2,f) ∈ B) (hy : (2*q-2,y) ∈ B) : False := by
  have hq := h.hq
  have hs := h.sum_cross hp hy
  have hnonneg := Nat.zero_le (e/q)
  have hu := Nat.div_add_mod' e q
  rw [he] at hu
  rw [digit_shift hq (show e+(2*q-2) = (e/q+2)*q+(q-3) by rw [Nat.add_mul];omega) (by omega)] at hs
  have hl := last_line hq (h.loc hy) (by omega)
  have hh := ceiling_split hq
  have hh' := h.high_pair g hp he hf
  have hu' : y ≠ f := fun he' => (show 2*q-2 ≠ q-2 by omega) (h.unique hy hf he')
  have hy' := h.loc hy
  have hl' : 2 ≤ y%q := by
    by_contra! hn
    have hv := blocks hq (show y+(2*q-2) = (q-2)*q+(q-1) by
      rw [show q-2 = q-3+1 by omega,Nat.succ_mul (q-3) q]
      omega) (by omega) (by simpa only [Nat.add_comm] using h.sum_cross hy hy)
    omega
  obtain ⟨w,hw⟩ := g.find (q-1-y%q) (by omega) (by omega) (by omega) (by omega)
  have hc := h.sum_cross hy hw
  rw [digit_shift hq (show y+(q-1-y%q) = (q-3)*q+(q-1) by omega) (by omega),
    Nat.sub_mul,one_mul] at hc
  have := ceiling_add hq
  have := h.loc hw
  have hu'' := h.unique hw hf (by omega)
  omega

theorem e_zero : ∃ p ∈ B, p.2 = 0 := by
  by_contra! hn
  have hne : ∀ p ∈ B, 0 < p.2 := fun _ hp => Nat.pos_of_ne_zero (hn _ hp)
  have hq := h.hq
  obtain ⟨a,g⟩ := h.exclude hne
  obtain rfl := h.excluded_zero hne g
  obtain ⟨e,hp⟩ := g.find 1 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f,hf⟩ := g.find (q-2) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨y,hy⟩ := g.find (2*q-2) (by omega) (by omega) (by omega) (by omega)
  rcases g.res _ hp (by dsimp;omega) with he|he
  · change e%q = 0 at he
    have hp' : 0 < e := hne _ hp
    have hu := Nat.div_add_mod' e q
    rw [he,Nat.add_zero] at hu
    have hpos : 0 < e/q := by
      by_contra! hn'
      rw [show e/q = 0 from Nat.eq_zero_of_le_zero hn',Nat.zero_mul] at hu
      omega
    have hs := h.sum_cross hp hf
    rw [digit_shift hq (show e+(q-2) = (e/q)*q+(q-2) by omega) (by omega)] at hs
    have := h.loc hf
    unfold ceilingE at this
    omega
  · exact h.top_pair g hp he hf hy

end Twin
end InfoTheory.PaperProofs.MaximalHermitianHullMds
