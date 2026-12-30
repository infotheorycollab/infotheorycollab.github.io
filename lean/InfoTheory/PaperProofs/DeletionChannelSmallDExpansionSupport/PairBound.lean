import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Process
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockPair

/-! The output reference for the two blocks is the product of their
unconditional output marginals. No independence of input blocks is assumed. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

def correction (p : Law) (d : ℝ) (m n : ℕ) (u : List Bool) :=
  ∑ y : Out m, ∑ w : Out n,
    mixture p d m (wordOf y) * mixture (advance p m) d n (wordOf w) *
      (deletionProb d u (wordOf y ++ wordOf w) / mixture p d (m+n) (wordOf y ++ wordOf w))

variable {m n : ℕ} {p : Law} {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) (hp : Process p)

include hd hu hp

theorem cost_join (x : Word m) (z : Word n) (hxz : 0 < p (List.ofFn x ++ List.ofFn z)) :
    cost d (mixture p d (m+n)) (List.ofFn x ++ List.ofFn z) ≤
      cost d (mixture p d m) (List.ofFn x) +
      cost d (mixture (advance p m) d n) (List.ofFn z) +
      correction p d m n (List.ofFn x ++ List.ofFn z) - 1 := by
  obtain ⟨hx,hz⟩ := hp.split_pos x z hxz
  have ha := hp.good m
  have hb := (hp.move m).good n
  have hg := hp.good (m+n)
  have hnorm : (∑ y : Out m, ∑ w : Out n,
      deletionProb d (List.ofFn x) (wordOf y) * deletionProb d (List.ofFn z) (wordOf w)) = 1 := by
    simp only [← mul_sum,kernel_total hd hu _ (List.length_ofFn (f := z)).le,
      mul_one,kernel_total hd hu _ (List.length_ofFn (f := x)).le]
  rw [pair_cost hd hu _ _ (List.length_ofFn (f := x)) (List.length_ofFn (f := z)),
    pair_separated hd hu _ _ (List.length_ofFn (f := x)) (List.length_ofFn (f := z)),
    correction,← hnorm,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  apply score_atom (kernel_nonneg hd hu _ _) (kernel_nonneg hd hu _ _)
    (mix_nonneg hd hu ha _) (mix_nonneg hd hu hb _)
    (kernel_nonneg hd hu _ _) (mix_nonneg hd hu hg _)
  intro h
  have ht := h.trans_le (prod_kernel hd hu _ _ _ _
    (by simp [wordOf]; omega) (by simp [wordOf]; omega))
  refine ⟨mix_pos hd hu ha x hx _ (pos_of_mul_pos_left h (kernel_nonneg hd hu _ _)),
    mix_pos hd hu hb z hz _ (pos_of_mul_pos_right h (kernel_nonneg hd hu _ _)),ht,?_⟩
  have hxx : 0 < p (List.ofFn (Fin.append x z)) := by simpa [List.ofFn_fin_append] using hxz
  apply mix_pos hd hu hg _ hxx
  simpa [List.ofFn_fin_append] using ht

open Lean in
run_cmd do
  for ax in ← collectAxioms ``cost_join do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
