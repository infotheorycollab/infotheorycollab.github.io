import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Lengths

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



structure Params (q n r s d k g a b c : ℕ) : Prop where
  q6 : 6 ≤ q
  n3 : 3 ≤ n
  pr : 1 ≤ r
  lt : r < s
  sn : s ≤ n
  lr : L q n r = 0
  ls : L q n s = 0
  gap : s = r + d
  dd : d ∣ q^(n-1)
  rs : r*s ∣ 2*q^n
  pk : 1 ≤ k
  len : (k:ℤ)*q^2 = 4*(n-2:ℤ)
  square : (d:ℤ)^2 = (k:ℤ)*(q-1:ℤ)+1
  left : 4*(r:ℤ) = (k:ℤ)*q*(q-1:ℤ)+6-2*d
  right : 4*(s:ℤ) = (k:ℤ)*q*(q-1:ℤ)+6+2*d
  gcd : g = Nat.gcd r s
  ga : r = g*a
  gb : d = g*b
  gc : s = g*c

theorem Perfect.parameters {q n : ℕ} {C : Finset (Word q n)} (h : Perfect C)
    (hq : 6 ≤ q) (hc : 2 ≤ C.card) :
    ∃ r s d k g a b c, Params q n r s d k g a b c := by
  obtain ⟨r,s,hr,hrs,hs,lr,ls,hd⟩ := h.roots hq hc
  have e : s = r + (s-r) := by omega
  obtain ⟨k,hk,len,sq,left,right⟩ := length_params hq (h.length hc) hrs lr ls e
  have hdv : r*s ∣ 2*q^n := by
    have h' := h.packing
    rw [← root_product hq hrs lr ls] at h'
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [← h']
    exact ⟨(q:ℤ)^2*C.card, by ring⟩
  let g := Nat.gcd r s
  have g₁ : g ∣ r := Nat.gcd_dvd_left _ _
  have g₂ : g ∣ s := Nat.gcd_dvd_right _ _
  have g₃ : g ∣ s-r := Nat.dvd_sub g₂ g₁
  obtain ⟨a,ha⟩ := g₁
  obtain ⟨b,hb⟩ := g₃
  obtain ⟨c,hc'⟩ := g₂
  exact ⟨r,s,s-r,k,g,a,b,c,hq,h.length hc,hr,hrs,hs,lr,ls,e,hd,hdv,hk,len,sq,
    left,right,rfl,ha,hb,hc'⟩

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H

theorem Params.positive : 0 < g ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  have h := H.pr
  have i := H.lt
  have j := H.gap
  have hg := H.ga
  have hb := H.gb
  have hc := H.gc
  refine ⟨?_,?_,?_,?_,by omega⟩ <;> by_contra! he <;>
    simp [Nat.eq_zero_of_le_zero he] at * <;> omega

theorem Params.primitive : a + b = c ∧ Nat.Coprime a c ∧ Nat.Coprime a b ∧ Nat.Coprime b c := by
  have hg := H.positive.1
  have e : a + b = c := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_add, ← H.ga, ← H.gb, ← H.gc, H.gap]
  have h : Nat.Coprime a c := by
    change Nat.gcd a c = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left, ← H.ga, ← H.gc, ← H.gcd, mul_one]
  refine ⟨e,h,?_⟩
  subst c
  rw [Nat.coprime_self_add_right] at h
  exact ⟨h, Nat.coprime_add_self_right.mpr h.symm⟩

open Lean in
run_cmd do
  for n in #[``Perfect.parameters, ``Params.positive, ``Params.primitive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
