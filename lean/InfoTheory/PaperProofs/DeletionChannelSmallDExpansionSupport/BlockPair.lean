import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockProduct

/-! Compute a block information score using two independent deletion masks. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

variable {m n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)

theorem pair_sum {α β : Type*} [Fintype α] [Fintype β] {a : α → ℝ} {b : β → ℝ}
    (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) (f : α → ℝ) (g : β → ℝ) :
    (∑ i, ∑ j, a i * b j * (f i + g j)) =
      ∑ i, a i * f i + ∑ j, b j * g j := by
  simp only [mul_add,sum_add_distrib,← sum_mul,← mul_sum,hb,mul_one]
  congr 1
  simp only [mul_assoc,← mul_sum,← sum_mul,ha,one_mul]

include hd hu

theorem pair_cost (x z : List Bool) (hx : x.length = m) (hz : z.length = n) (q : Law) :
    cost d q (x ++ z) =
      ∑ y : Out m, ∑ w : Out n,
        deletionProb d x (wordOf y) * deletionProb d z (wordOf w) *
          (log (deletionProb d (x ++ z) (wordOf y ++ wordOf w)) - log (q (wordOf y ++ wordOf w))) := by
  rw [cost,traces_join,trace_eq_sum hd hu.le _ hx.le]
  apply sum_congr rfl
  intro y _
  rw [trace_eq_sum hd hu.le _ hz.le,mul_sum]
  simp only [mul_assoc]

theorem pair_separated (x z : List Bool) (hx : x.length = m) (hz : z.length = n)
    (q r : Law) :
    cost d q x + cost d r z =
      ∑ y : Out m, ∑ w : Out n,
        deletionProb d x (wordOf y) * deletionProb d z (wordOf w) *
          ((log (deletionProb d x (wordOf y)) - log (q (wordOf y))) +
           (log (deletionProb d z (wordOf w)) - log (r (wordOf w)))) := by
  rw [cost,cost,trace_eq_sum hd hu.le _ hx.le,trace_eq_sum hd hu.le _ hz.le]
  exact (pair_sum (kernel_total hd hu x hx.le) (kernel_total hd hu z hz.le)
    (fun y => log (deletionProb d x (wordOf y)) - log (q (wordOf y)))
    (fun w => log (deletionProb d z (wordOf w)) - log (r (wordOf w)))).symm

open Lean in
run_cmd do
  for nm in #[``pair_sum,``pair_cost,``pair_separated] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
