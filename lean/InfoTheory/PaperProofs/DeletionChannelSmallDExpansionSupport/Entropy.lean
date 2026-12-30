import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Blocks
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Divergence
import Mathlib.Analysis.Subadditive

/-! Block entropy and its limit in nats for stationary cylinder laws. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem atom_bound {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < p → 0 < a ∧ 0 < b) (z : ℝ) :
    -(p * log p) ≤ -(p * log a) - p * log b - z*p + exp z*(a*b) - p := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
    exact mul_nonneg (exp_pos _).le (mul_nonneg ha hb)
  obtain ⟨ha',hb'⟩ := hs h
  have hh := tilted_atom hp (mul_pos ha' hb') z
  rw [log_div h.ne' (mul_pos ha' hb').ne', log_mul ha'.ne' hb'.ne'] at hh
  linarith

namespace StationaryLaw
variable (X : StationaryLaw)

def H (n : ℕ) := ∑ x : Word n, -(X.prob (List.ofFn x) * log (X.prob (List.ofFn x)))

theorem H_nonneg (n : ℕ) : 0 ≤ X.H n :=
  sum_nonneg fun _ _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (X.nonneg _) (log_nonpos (X.nonneg _) (X.atom_le _)))

theorem H_subadd : Subadditive X.H := by
  intro m n
  unfold H
  rw [sum_join (fun w => -(X.prob w * log (X.prob w)))]
  let P := fun x : Word m => X.prob (List.ofFn x)
  let Q := fun y : Word n => X.prob (List.ofFn y)
  let J := fun (x : Word m) (y : Word n) => X.prob (List.ofFn x ++ List.ofFn y)
  have row (x) : ∑ y, J x y = P x := X.marginal_right n _
  have col (y) : ∑ x, J x y = Q y := X.marginal_left m _
  have point (x y) : -(J x y * log (J x y)) ≤
      -(J x y * log (P x)) - J x y * log (Q y) + P x * Q y - J x y := by
    have hx : J x y ≤ P x := (single_le_sum (f := J x) (fun _ _ => X.nonneg _)
      (mem_univ y)).trans_eq (row x)
    have hy : J x y ≤ Q y := (single_le_sum (f := fun x => J x y)
      (fun _ _ => X.nonneg _) (mem_univ x)).trans_eq (col y)
    simpa using atom_bound (show 0 ≤ J x y from X.nonneg _)
      (show 0 ≤ P x from X.nonneg _) (show 0 ≤ Q y from X.nonneg _)
      (fun h => ⟨h.trans_le hx,h.trans_le hy⟩) 0
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => point x y))) ?_
  have hq : ∑ y, Q y = 1 := X.total n
  have hcross : (∑ x, ∑ y, J x y * log (Q y)) = ∑ y, Q y * log (Q y) := by
    rw [sum_comm]
    simp_rw [← sum_mul, col]
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← sum_mul, row,
    ← mul_sum, hq, mul_one, hcross]
  unfold P Q
  exact le_of_eq (by ring)

def rate := X.H_subadd.lim

theorem rate_limit : Tendsto (fun n => X.H n / n) atTop (𝓝 X.rate) := by
  apply X.H_subadd.tendsto_lim
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (X.H_nonneg n) (by positivity)

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``atom_bound, ``StationaryLaw.H_nonneg, ``StationaryLaw.H_subadd,
      ``StationaryLaw.rate_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
