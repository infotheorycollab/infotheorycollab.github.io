import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OffsetCost
import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {α : Type} [Fintype α]

noncomputable def affinity (p q : ProbDist α) := ∑ i, √(p.pmf i) * √(q.pmf i)
noncomputable def cost (p q : ProbDist α) := ∑ i, p.pmf i * log (p.pmf i / q.pmf i)

theorem sq_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (√x - √y)^2 ≤ x * log (x/y) + y - x := by
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hy) (sqrt_pos.mpr hx))) hx.le
  rw [log_div (by positivity) (by positivity),log_sqrt hy.le,log_sqrt hx.le,mul_sub x (√y / √x),
    ← mul_div_assoc x (√y),show x*√y / √x = √x*√y by
      rw [div_eq_iff (by positivity)]
      nlinarith [sq_sqrt hx.le,congrArg (fun z => z * √y) (sq_sqrt hx.le)]] at h
  rw [log_div hx.ne' hy.ne']
  nlinarith [sq_sqrt hx.le,sq_sqrt hy.le]

theorem sq_cost (p q : ProbDist α) (hp : ∀ i, 0 < p.pmf i) (hq : ∀ i, 0 < q.pmf i) :
    ∑ i, (√(p.pmf i) - √(q.pmf i))^2 ≤ cost p q := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sq_bound (hp i) (hq i))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_one,q.sum_one,add_sub_cancel_right] at h
  exact h

theorem affinity_cost (p q s : ProbDist α) (hp : ∀ i, 0 < p.pmf i)
    (hq : ∀ i, 0 < q.pmf i) (hs : ∀ i, 0 < s.pmf i) :
    1 - affinity p q ≤ cost p s + cost q s := by
  apply le_trans _ (add_le_add (sq_cost p s hp hs) (sq_cost q s hq hs))
  have h (i : α) : p.pmf i + q.pmf i - 2*(√(p.pmf i)*√(q.pmf i)) ≤
      2*((√(p.pmf i)-√(s.pmf i))^2 + (√(q.pmf i)-√(s.pmf i))^2) := by
    nlinarith [sq_nonneg (√(p.pmf i)+√(q.pmf i)-2*√(s.pmf i)),sq_sqrt (hp i).le,sq_sqrt (hq i).le]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,p.sum_one,q.sum_one,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_add_distrib] at hh
  unfold affinity
  linarith

theorem offset_affinity (n j : ℕ) (hj : 2*(j:ℝ) ≤ √((n:ℝ)+1))
    (p : ℕ → ProbDist α) (s : ProbDist α)
    (hp : ∀ k i, 0 < (p k).pmf i) (hs : ∀ i, 0 < s.pmf i)
    {δ : ℝ} (hd : 0 ≤ δ) (ha : ∀ i, i+j ≤ n → affinity (p i) (p (i+j)) ≤ 1-δ) :
    δ/4 ≤ ∑ i ∈ Finset.range (n+1), mass n i * cost (p i) s := by
  refine offset_cost n j hj _ (fun i => ?_) hd (fun i hi => ?_)
  · exact le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_cost _ _ (hp i) hs)
  apply le_trans _ (affinity_cost _ _ s (hp i) (hp (i+j)) hs)
  linarith [ha i hi]

run_cmd do
  for result in #[``sq_bound, ``sq_cost, ``affinity_cost, ``offset_affinity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
