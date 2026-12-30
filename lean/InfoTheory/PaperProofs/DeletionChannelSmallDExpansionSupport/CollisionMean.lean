import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PartialForest

/-! The expectation of each collision indicator is bounded by its path weight. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem cost_nonneg (l k : List ℕ) : 0 ≤ cost l k := by
  induction l generalizing k with
  | nil => cases k <;> simp [cost]
  | cons a l ih =>
    cases k with
    | nil => simp [cost]
    | cons b k =>
      rw [cost]
      exact mul_nonneg (by unfold factor; split <;> norm_num) (ih k)

theorem collision_mean (s t : Finset (Fin n)) :
    (∑ x : Word n, if s.sort.map x = t.sort.map x then (1:ℝ) else 0) ≤
      2^n * cost (code s) (code t) := by
  by_cases h : t.card = s.card
  · let i := s.orderEmbOfFin rfl
    let j := t.orderEmbOfFin h
    have hh : (univ.filter fun x : Word n => s.sort.map x = t.sort.map x) = collisions i j := by
      ext x
      rw [collisions,mem_filter,mem_filter,← listMap_orderEmbOfFin_finRange s rfl,
        ← listMap_orderEmbOfFin_finRange t h,List.map_map,List.map_map,
        ← List.ofFn_eq_map,← List.ofFn_eq_map,List.ofFn_injective.eq_iff,funext_iff]
      rfl
    rw [← sum_filter,hh,sum_const,nsmul_eq_mul,mul_one,cost_sites s t rfl h]
    have hm : (mismatches i j).card ≤ n :=
      (card_filter_le _ _).trans (by simpa using s.card_le_univ)
    have hc : ((collisions i j).card:ℝ) ≤ 2^(n-(mismatches i j).card) := by
      exact_mod_cast collision_card i j
    refine hc.trans ?_
    change (2:ℝ)^(n-(mismatches i j).card) ≤ 2^n * (1/2:ℝ)^(mismatches i j).card
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel hm]
  have hn (x : Word n) : s.sort.map x ≠ t.sort.map x := by
    intro he
    exact h (by simpa using (congrArg List.length he).symm)
  simp only [hn,ite_false,sum_const_zero]
  exact mul_nonneg (by positivity) (cost_nonneg _ _)

open Lean in
run_cmd do
  for nm in #[``cost_nonneg,``collision_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
