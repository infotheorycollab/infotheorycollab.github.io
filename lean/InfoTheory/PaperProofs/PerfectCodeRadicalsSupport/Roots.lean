import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Weights

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset

variable {q n : ℕ}

theorem shift (D : Finset (Fin n) → ℤ) (h₀ : (∑ S, D S) = 0)
    (h₁ : (∑ S, A q n S.card * D S) = (q:ℤ)^n) (s : ℕ) :
    ∑ S, (A q n S.card - A q n s) * D S = (q:ℤ)^n := by
  simp_rw [sub_mul, sum_sub_distrib, h₁, ← mul_sum, h₀, mul_zero, sub_zero]

theorem levels (hq : 6 ≤ q) (D : Finset (Fin n) → ℤ) (h₀ : (∑ S, D S) = 0)
    (h₁ : (∑ S, A q n S.card * D S) = (q:ℤ)^n) (s : ℕ) :
    ∃ S, D S ≠ 0 ∧ S.card ≠ s := by
  by_contra! h
  have hq' : 0 < (q:ℤ)^n := pow_pos (by omega) _
  apply hq'.ne'
  rw [← shift D h₀ h₁ s]
  exact sum_eq_zero fun S _ => by
    by_cases he : D S = 0
    · rw [he, mul_zero]
    · rw [h S he, sub_self, zero_mul]

theorem root_sum {r s : ℕ} (hq : 6 ≤ q) (hrs : r ≠ s)
    (hr : L q n r = 0) (hs : L q n s = 0) :
    (q:ℤ)*(r+s-3:ℤ) = 2*(q-1:ℤ)*(n-2:ℤ) := by
  have hn : (q:ℤ)*((r:ℤ)-s) ≠ 0 := mul_ne_zero (by omega) (by omega)
  apply mul_left_cancel₀ hn
  unfold L A at hr hs
  linear_combination hr - hs

theorem only_roots {r s i : ℕ} (hq : 6 ≤ q) (hrs : r ≠ s)
    (hr : L q n r = 0) (hs : L q n s = 0) (hi : L q n i = 0) :
    i = r ∨ i = s := by
  by_cases hir : i = r
  · exact Or.inl hir
  have e := root_sum hq hir hi hr
  have e' := root_sum hq hrs hr hs
  right
  have : (q:ℤ) * (i-s:ℤ) = 0 := by linear_combination e - e'
  have := (mul_eq_zero.mp this).resolve_left (by omega)
  omega

theorem Perfect.roots {C : Finset (Word q n)} (h : Perfect C) (hq : 6 ≤ q)
    (hc : 2 ≤ C.card) :
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ s ≤ n ∧ L q n r = 0 ∧ L q n s = 0 ∧
      (s-r) ∣ q^(n-1) := by
  obtain ⟨D,h₀,h₁,ha⟩ := h.weights hq hc
  obtain ⟨U,hU,_⟩ := levels hq D h₀ h₁ 0
  obtain ⟨V,hV,hne⟩ := levels hq D h₀ h₁ U.card
  obtain ⟨r,s,hr,hrs,hs,lr,ls⟩ :
      ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ s ≤ n ∧ L q n r = 0 ∧ L q n s = 0 := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨V.card,U.card,(ha V hV).1,hlt,by simpa using card_le_univ U,(ha V hV).2,(ha U hU).2⟩
    · exact ⟨U.card,V.card,(ha U hU).1,hlt,by simpa using card_le_univ V,(ha U hU).2,(ha V hV).2⟩
  refine ⟨r,s,hr,hrs,hs,lr,ls,?_⟩
  have hd : (q:ℤ)*((s:ℤ)-r) ∣ (q:ℤ)^n := by
    rw [← shift D h₀ h₁ s]
    apply Finset.dvd_sum
    intro S _
    by_cases he : D S = 0
    · simp [he]
    apply dvd_mul_of_dvd_left
    rcases only_roots hq hrs.ne lr ls (ha S he).2 with h'|h'
    · rw [h']
      exact dvd_of_eq (by unfold A; ring)
    · simp [h']
  have hd' : q*(s-r) ∣ q^n := by
    rw [← Int.natCast_dvd_natCast]
    push_cast [Nat.cast_sub hrs.le]
    exact hd
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < q by omega)
  rwa [← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]

open Lean in
run_cmd do
  for n in #[``shift, ``levels, ``root_sum, ``only_roots, ``Perfect.roots] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
