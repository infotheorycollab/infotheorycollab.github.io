import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.AppendPlan

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

lemma eventual_product (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ)*δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a/δ)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (div_le_iff₀ hd).mp (hn.le.trans (Nat.cast_le.mpr hm))

lemma share_size {m n : ℕ} {α a b δ ε x y : ℝ}
    (hm : m ≤ n) (h₁ : (m:ℝ) ≤ n*α) (h₂ : n*α ≤ m+1)
    (h₃ : |b-a| ≤ n*(ε-δ)) (hx : 0 ≤ x)
    (ha : x ≤ 2 ^ ((m:ℝ)*(a+δ))) (hb : y ≤ 2 ^ (((n-m:ℕ):ℝ)*(b+δ))) :
    x*y ≤ 2 ^ (n*(α*a+(1-α)*b+ε)) := by
  apply (mul_le_mul_of_nonneg_left hb hx).trans
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans
  rw [← Real.rpow_add zero_lt_two,Nat.cast_sub hm]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have hr := mul_le_mul_of_nonneg_left (le_abs_self (b-a)) (sub_nonneg.mpr h₁)
  have hh := mul_le_of_le_one_left (abs_nonneg (b-a))
    (show n*α-m ≤ 1 by linarith)
  linarith only [hr,hh,h₃]

theorem share {ν : ProbDist G} {a b x y α : ℝ}
    (h : Achieves ν a b) (g : Achieves ν x y)
    (hα : 0 < α) (hα' : α < 1) :
    Achieves ν (α*a+(1-α)*x) (α*b+(1-α)*y) := by
  intro ε he
  let δ := min (1/2) (ε/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hm : δ ≤ 1/2 := min_le_left _ _
  have hs : δ ≤ ε/2 := min_le_right _ _
  have hh : 0 < ε-δ := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h δ hd)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (g δ hd)
  filter_upwards [eventual_product k hα,eventual_product l (sub_pos.mpr hα'),
    eventual_product |x-a| hh,eventual_product |y-b| hh] with n h1 h2 h3 h4
  let m := ⌊n*α⌋₊
  have h₁ : (m:ℝ) ≤ n*α := Nat.floor_le (by positivity)
  have h₂ : n*α ≤ m+1 := (Nat.lt_floor_add_one _).le
  have ht : m+l ≤ n := by
    have : (m:ℝ) + l ≤ n := by linarith
    exact_mod_cast this
  have hmn : m ≤ n := by omega
  obtain ⟨C,hc,hc1,hc2⟩ := hk m (Nat.le_floor h1)
  obtain ⟨D,hg,hg1,hg2⟩ := hl (n-m) (by omega)
  have hv : 1-ε ≤ (1-δ)*(1-δ) := by nlinarith [sq_nonneg δ]
  let J := join C D
  have jt : ∃ E : Scheme (Word G (m+(n-m))), E.code.success (iidDist ν (m+(n-m))) ≥ 1-ε ∧
      (Fintype.card E.K:ℝ) ≤ 2 ^ (n*(α*a+(1-α)*x+ε)) ∧
      (Fintype.card E.L:ℝ) ≤ 2 ^ (n*(α*b+(1-α)*y+ε)) := by
    refine ⟨J,?_,?_,?_⟩
    · unfold J
      rw [join_success]
      exact hv.trans (mul_le_mul hc hg (by linarith) (by linarith))
    · change (Fintype.card (C.K × D.K):ℝ) ≤ _
      rw [Fintype.card_prod,Nat.cast_mul]
      exact share_size hmn h₁ h₂ h3 (by positivity) hc1 hg1
    change (Fintype.card (C.L × D.L):ℝ) ≤ _
    rw [Fintype.card_prod,Nat.cast_mul]
    exact share_size hmn h₁ h₂ h4 (by positivity) hc2 hg2
  rw [show m+(n-m)=n by omega] at jt
  exact jt

theorem convex (ν : ProbDist G) :
    Convex ℝ {z : ℝ × ℝ | Achieves ν z.1 z.2} := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h|h
  · subst a
    simp at hab
    simpa [hab] using hy
  rcases hb.eq_or_lt with h'|h'
  · subst b
    simp at hab
    simpa [hab] using hx
  rw [show b = 1-a by linarith]
  exact share hx hy h (by linarith)

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.share, ``Nested.convex] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
