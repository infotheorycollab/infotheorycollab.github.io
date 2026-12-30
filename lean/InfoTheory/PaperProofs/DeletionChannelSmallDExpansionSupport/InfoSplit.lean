import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PairBound

/-! Revealing one boundary increases information by comparison with a
product reference, averaged over the input words. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

variable {p : Law} {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) (hp : Process p)
include hd hu hp

theorem correction_bound (m n : ℕ) :
    (∑ u : Word (m+n), p (List.ofFn u) * correction p d m n (List.ofFn u)) ≤ 1 := by
  let a := fun y : Out m => mixture p d m (wordOf y)
  let b := fun w : Out n => mixture (advance p m) d n (wordOf w)
  have ha : ∑ y, a y = 1 := mix_total hd hu (hp.good m)
  have hb : ∑ w, b w = 1 := mix_total hd hu ((hp.move m).good n)
  have hnorm : (∑ y, ∑ w, a y * b w) = 1 := by simp only [← mul_sum,hb,mul_one,ha]
  refine le_trans ?_ hnorm.le
  simp only [correction,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  have hn : 0 ≤ a y * b w := mul_nonneg (mix_nonneg hd hu (hp.good m) _)
    (mix_nonneg hd hu ((hp.move m).good n) _)
  refine le_trans ?_ (mul_le_of_le_one_right hn
    (mix_ratio p (m+n) (d := d) (wordOf y ++ wordOf w)))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro u _
  exact mul_left_comm _ _ _

theorem info_split (m n : ℕ) :
    info p d (m+n) ≤ info p d m + info (advance p m) d n := by
  have h (x : Word m) (z : Word n) :
      let u := List.ofFn x ++ List.ofFn z
      p u * cost d (mixture p d (m+n)) u ≤
        p u * cost d (mixture p d m) (List.ofFn x) +
        p u * cost d (mixture (advance p m) d n) (List.ofFn z) +
        p u * correction p d m n u - p u := by
    rcases (hp.nn (List.ofFn x ++ List.ofFn z)).eq_or_lt with h|h
    · simp [← h]
    · simpa only [mul_sub,mul_add,mul_one] using mul_le_mul_of_nonneg_left
        (cost_join hd hu hp x z h) h.le
  have hh := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun z _ => h x z))
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,hp.marginal] at hh
  have hz :
      (∑ x : Word m, ∑ z : Word n, p (List.ofFn x ++ List.ofFn z) *
        cost d (mixture (advance p m) d n) (List.ofFn z)) = info (advance p m) d n := by
    rw [sum_comm]
    simp only [← sum_mul,info,advance]
  rw [hz,← sum_join (fun u => p u * correction p d m n u),
    ← sum_join (fun u => p u * cost d (mixture p d (m+n)) u),(hp.good m).2] at hh
  change info p d (m+n) ≤ info p d m + info (advance p m) d n + _ - 1 at hh
  linarith [correction_bound hd hu hp m n]

open Lean in
run_cmd do
  for nm in #[``correction_bound,``info_split] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
