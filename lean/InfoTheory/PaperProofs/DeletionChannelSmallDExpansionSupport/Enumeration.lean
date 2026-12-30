import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SiteCost

/-! The recursion enumerates all possible retained sets, including the empty trace. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem cost_sum (l : List ℕ) (m : ℕ) (h : m ≤ n) :
    ∑ s ∈ (tailSites n m).powerset, cost l (code s) = paths l m := by
  induction m generalizing l with
  | zero =>
    have ht : tailSites n 0 = ∅ := by ext; simp [tailSites]
    cases l <;> simp [ht,code,cost,paths]
  | succ m ih =>
    obtain ⟨i,hn,he,hs⟩ := add_site h
    rw [he,sum_powerset_insert hn,ih l (by omega)]
    have ht : (∑ s ∈ (tailSites n m).powerset, cost l (code (insert i s))) =
        ∑ s ∈ (tailSites n m).powerset, cost l (m :: code s) :=
      sum_congr rfl fun s h => by rw [hs s h]
    rw [ht]
    cases l with
    | nil => simp [paths,cost]
    | cons a l =>
      simp only [cost,← mul_sum,ih l (by omega),paths,add_comm]

theorem all_costs (s : Finset (Fin n)) :
    ∑ t : Finset (Fin n), cost (code s) (code t) ≤ 2 * 16^(n-s.card) := by
  have ht : (tailSites n n).powerset = univ := by
    ext t
    rw [mem_powerset]
    simp [tailSites,fromEnd_lt]
  rw [← ht,cost_sum _ n le_rfl]
  have hn : ∀ i ∈ code s, i < n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact fromEnd_lt j
  have ha := paths_bound _ n n (code_decreasing s) hn
  rw [show (code s).length = s.card by simp [code]] at ha
  obtain ⟨hp,hu⟩ := discount_bounds (code s) n
  have hh := (barrier_bounds n n hp hu).2
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 16^s.card)
  refine ha.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  have hs : s.card ≤ n := by simpa using s.card_le_univ
  rw [← mul_pow, mul_comm _ (2:ℝ),mul_assoc 2,← pow_add,Nat.sub_add_cancel hs]
  norm_num

open Lean in
run_cmd do
  for nm in #[``cost_sum,``all_costs] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
