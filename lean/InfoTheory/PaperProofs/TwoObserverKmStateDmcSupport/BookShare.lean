import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BookJoin
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.TimeShare

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

lemma share_lower {m n : ℕ} {α a b δ ε x y : ℝ}
    (hm : m ≤ n) (h₁ : (m:ℝ) ≤ n*α) (h₂ : n*α ≤ m+1)
    (h₃ : |a-b| ≤ n*(ε-δ)) (hx : 0 ≤ x)
    (ha : 2 ^ ((m:ℝ)*(a-δ)) ≤ x) (hb : 2 ^ (((n-m:ℕ):ℝ)*(b-δ)) ≤ y) :
    2 ^ (n*(α*a+(1-α)*b-ε)) ≤ x*y := by
  refine le_trans ?_ (mul_le_mul ha hb (by positivity) hx)
  rw [← Real.rpow_add zero_lt_two,Nat.cast_sub hm]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have hr := mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (sub_nonneg.mpr h₁)
  have hh := mul_le_of_le_one_left (abs_nonneg (a-b))
    (show n*α-m ≤ 1 by linarith)
  linarith only [hr,hh,h₃]

theorem Region.share {ν : ProbDist G} {a b x y p q α : ℝ}
    (h : Region ν a b p) (g : Region ν x y q)
    (hα : 0 < α) (hα' : α < 1) :
    Region ν (α*a+(1-α)*x) (α*b+(1-α)*y) (α*p+(1-α)*q) := by
  intro ε he
  let δ := min (1/2) (ε/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hm : δ ≤ 1/2 := min_le_left _ _
  have hs : δ ≤ ε/2 := min_le_right _ _
  have hh : 0 < ε-δ := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h δ hd)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (g δ hd)
  filter_upwards [eventual_product k hα,eventual_product l (sub_pos.mpr hα'),
    eventual_product |x-a| hh,eventual_product |y-b| hh,eventual_product |p-q| hh] with n h1 h2 h3 h4 h5
  let m := ⌊n*α⌋₊
  have h₁ : (m:ℝ) ≤ n*α := Nat.floor_le (by positivity)
  have h₂ : n*α ≤ m+1 := (Nat.lt_floor_add_one _).le
  have ht : m+l ≤ n := by
    have : (m:ℝ) + l ≤ n := by linarith
    exact_mod_cast this
  have hmn : m ≤ n := by omega
  obtain ⟨C,hc,hc1,hc2,hc3⟩ := hk m (Nat.le_floor h1)
  obtain ⟨D,hg,hg1,hg2,hg3⟩ := hl (n-m) (by omega)
  have hv : 1-ε ≤ (1-δ)*(1-δ) := by nlinarith [sq_nonneg δ]
  let J := C.joined D
  have jt : ∃ E : Book (Word G (m+(n-m))), E.D.code.success (iidDist ν (m+(n-m))) ≥ 1-ε ∧
      (Fintype.card E.K:ℝ) ≤ 2 ^ (n*(α*a+(1-α)*x+ε)) ∧
      (Fintype.card E.L:ℝ) ≤ 2 ^ (n*(α*b+(1-α)*y+ε)) ∧
      2 ^ (n*(α*p+(1-α)*q-ε)) ≤ (Fintype.card E.X:ℝ) := by
    refine ⟨J,?_,?_,?_,?_⟩
    · change (join C.D D.D).code.success (iidDist ν (m+(n-m))) ≥ _
      rw [join_success]
      exact hv.trans (mul_le_mul hc hg (by linarith) (by linarith))
    · change (Fintype.card (C.K × D.K):ℝ) ≤ _
      rw [Fintype.card_prod,Nat.cast_mul]
      exact share_size hmn h₁ h₂ h3 (by positivity) hc1 hg1
    · change (Fintype.card (C.L × D.L):ℝ) ≤ _
      rw [Fintype.card_prod,Nat.cast_mul]
      exact share_size hmn h₁ h₂ h4 (by positivity) hc2 hg2
    change _ ≤ (Fintype.card (C.X × D.X):ℝ)
    rw [Fintype.card_prod,Nat.cast_mul]
    exact share_lower hmn h₁ h₂ h5 (by positivity) hc3 hg3
  rw [show m+(n-m)=n by omega] at jt
  exact jt


theorem Region.mix {ν : ProbDist G} {a b x y p q α : ℝ}
    (h : Region ν a b p) (g : Region ν x y q)
    (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Region ν (α*a+(1-α)*x) (α*b+(1-α)*y) (α*p+(1-α)*q) := by
  obtain h₀|h₀ := hα.eq_or_lt
  · subst α
    simpa using g
  obtain h₁|h₁ := hα'.eq_or_lt
  · subst α
    simpa using h
  exact h.share g h₀ h₁
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.Region.share, ``Nested.Region.mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
