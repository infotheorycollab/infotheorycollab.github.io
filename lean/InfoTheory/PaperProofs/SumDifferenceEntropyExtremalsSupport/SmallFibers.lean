import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CrossEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def crowded (A : Finset α) (f : α → G) (x : α) : Prop :=
  2 < (A.filter fun y => f y = f x).card

theorem small_fibers {A : Finset α} (ha : A.Nonempty) (f : α → G) :
    log A.card - log 2 - ((A.filter (crowded A f)).card:ℝ)/A.card * log A.card ≤
    ((flat A ha).map f).entropy := by
  have h₁ : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  let P := (flat A ha).map f
  have he (x : α) (hx : x ∈ A) :
      log A.card - log 2 - (if crowded A f x then log A.card else 0) ≤ -log (P.pmf (f x)) := by
    have hp : 0 < P.pmf (f x) := by
      unfold P
      rw [flat_fiber]
      have hh : (A.filter fun y => f y = f x).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      exact div_pos (by exact_mod_cast hh.card_pos) h₁
    by_cases h : crowded A f x
    · rw [if_pos h]
      linarith [log_nonpos hp.le (P.le_one (f x))]
    rw [if_neg h,sub_zero]
    have hs : P.pmf (f x) ≤ 2/A.card := by
      unfold P
      rw [flat_fiber]
      unfold crowded at h
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h) h₁.le
    have hu := log_le_log hp hs
    rw [log_div (by norm_num) h₁.ne'] at hu
    linarith
  rw [flat_log]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (inv_nonneg.mpr h₁.le))
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by field_simp <;> ring)

open Lean in
run_cmd do
  for n in #[``crowded, ``small_fibers] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
