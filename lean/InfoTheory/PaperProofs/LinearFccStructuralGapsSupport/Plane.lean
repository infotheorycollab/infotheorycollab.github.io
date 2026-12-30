module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Dyadic

/-! Two projective lines suffice for a small saturating set over large
fields. This elementary alternative to alteration avoids logarithmic
estimates for real-valued probabilities. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {l m : ℕ}

omit [DecidableEq K] in
theorem plane_from_complement {A B : Finset K} (hA : 0 ∈ A) (hB : 0 ∈ B)
    (hc : A.card + B.card + 1 ≤ Fintype.card K-1)
    (hh : ∀ c : K, c ≠ 0 → ∀ y : K, ∃ a ∈ A, ∃ b ∈ B, a+c*b = y) :
    ∃ n ≤ Fintype.card K-1, ∃ z : Fin n → V K 3, Saturating K z := by
  classical
  let f : K → V K 3 := fun a => ![1,a,0]
  let g : K → V K 3 := fun b => ![0,b,1]
  let v : V K 3 := ![0,1,0]
  let S := insert v (A.image f ∪ B.image g)
  have hs : S.card ≤ Fintype.card K-1 := by
    apply (card_insert_le _ _).trans
    apply le_trans _ hc
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) _
  let e := S.equivFin.symm
  let z (i) := (e i).val
  have hf (a) (ha : a ∈ A) : f a ∈ S :=
    mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_image_of_mem _ ha))))
  have hg (b) (hb : b ∈ B) : g b ∈ S :=
    mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image_of_mem _ hb))))
  refine ⟨S.card,hs,z,fun x => ?_⟩
  suffices ∃ u ∈ S, ∃ w ∈ S, ∃ a b : K, a • u + b • w = x by
    obtain ⟨u,hu,w,hw,a,b,h⟩ := this
    obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨w,hw⟩
    exact ⟨i,j,a,b,by simpa only [z,hi,hj] using h⟩
  by_cases h0 : x 0 = 0
  · refine ⟨_,hg _ hB,_,mem_insert_self _ _,x 2,x 1,?_⟩
    ext i;fin_cases i <;> simp [g,v,h0]
  by_cases h2 : x 2 = 0
  · refine ⟨_,hf _ hA,_,mem_insert_self _ _,x 0,x 1,?_⟩
    ext i;fin_cases i <;> simp [f,v,h2]
  obtain ⟨a,ha,b,hb,he⟩ := hh _ (div_ne_zero h2 h0) (x 1 / x 0)
  have he' : x 0*a + x 2*b = x 1 := by
    field_simp at he
    linear_combination he
  refine ⟨_,hf a ha,_,hg b hb,x 0,x 2,?_⟩
  ext i;fin_cases i <;> simp [f,g,he']

omit [DecidableEq K] in
theorem large_plane (hq : 41 ≤ Fintype.card K) :
    ∃ n ≤ Fintype.card K-1, ∃ z : Fin n → V K 3, Saturating K z := by
  let p := ringChar K
  let _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ := ZMod.algebra K p
  obtain ⟨f,hf⟩ := Nat.exists_eq_succ_of_ne_zero
    (show finrank (ZMod p) K ≠ 0 from finrank_pos.ne')
  obtain ⟨A,B,ha,hb,hc,h⟩ := thin_complement hf
  have he : Fintype.card K = p^(f+1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K),hf,ZMod.card]
  exact plane_from_complement ha hb
    (hc.trans (plane_budget (p := p) (Fact.out : p.Prime).two_le hq he)) h

theorem large_nonbinary_maximum (hq : 7 ≤ Fintype.card K)
    (small : Fintype.card K < 41 →
      ∃ n ≤ Fintype.card K-1, ∃ z : Fin n → V K 3, Saturating K z)
    (hl : 0 < l) : MaximumOne K l ((l+1)/2-1) := by
  by_cases ht : l ≤ 2
  · rw [show (l+1)/2-1 = 0 by omega]; exact tiny_dimensions K hl ht
  by_cases ht' : l = 3
  · subst l;exact three_any K
  rcases Nat.even_or_odd l with ⟨m,hm⟩|⟨m,hm⟩
  · rw [←two_mul] at hm
    subst l
    rw [show (2*m+1)/2 = m by omega]
    exact nonbinary_even (by omega) (by omega)
  subst l
  rw [show (2*m+1+1)/2-1 = m by omega]
  obtain ⟨n,hn,z,hz⟩ := (lt_or_ge (Fintype.card K) 41).elim small large_plane
  exact lift_large_odd hq (by omega) hz hn

theorem small_nonbinary_maximum (hq : 3 ≤ Fintype.card K)
    (sat : ∃ n ≤ Fintype.card K^2 + Fintype.card K, ∃ z : Fin n → V K 5, Saturating K z)
    (hl : 0 < l) (hc : l ≤ 3 ∨ Even l ∨ 11 ≤ l) :
    MaximumOne K l ((l+1)/2-1) := by
  by_cases ht : l ≤ 2
  · rw [show (l+1)/2-1 = 0 by omega]; exact tiny_dimensions K hl ht
  by_cases ht' : l = 3
  · subst l;exact three_any K
  rcases Nat.even_or_odd l with ⟨m,hm⟩|⟨m,hm⟩
  · rw [←two_mul] at hm
    subst l
    rw [show (2*m+1)/2 = m by omega]
    exact nonbinary_even hq (by omega)
  subst l
  rw [show (2*m+1+1)/2-1 = m by omega]
  obtain ⟨n,hn,z,hz⟩ := sat
  exact lift_small_odd hq (by rcases hc with h|⟨j,h⟩|h <;> omega) hz hn

end InfoTheory.PaperProofs.LinearFccStructuralGaps
