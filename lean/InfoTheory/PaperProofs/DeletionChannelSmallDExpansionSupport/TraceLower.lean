import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PrefixCost

/-! The trace determines its first m symbols whenever it has that length. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem trace_le_prefix (n m : ℕ) (y : Out n) :
    X.traceLaw d n y ≤ (X.thinned hd hu).prob ((wordOf y).take m) := by
  have hp (z : Out n) : 0 ≤ X.traceLaw d n z * starts ((wordOf y).take m) (wordOf z) := by
    apply mul_nonneg (X.trace_nonneg hd hu n z)
    unfold starts
    split <;> norm_num
  refine le_trans ?_ (X.trace_prefix hd hu n _)
  simpa [starts,List.take_prefix] using single_le_sum (fun z _ => hp z) (mem_univ y)

theorem trace_lower (n m : ℕ) :
    (X.thinned hd hu).H m ≤ X.traceH d n + (X.shortMass d n m * (m * log 2) + 1) := by
  refine (X.prefix_cost_bounds hd hu n m).2.trans (add_le_add ?_ le_rfl)
  let Y := X.thinned hd hu
  rw [prefixCost,X.prefix_expect d m n (fun z => -log (Y.prob z)),traceH,sum_mul]
  apply sum_le_sum
  intro y _
  have hp := X.trace_nonneg hd hu n y
  have hq := X.trace_le_prefix hd hu n m y
  rw [nats hp,neg_mul,← mul_neg]
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  apply mul_le_mul_of_nonneg_left _ h.le
  split
  · exact neg_le_neg (log_le_log h hq)
  · exact neg_nonneg.mpr (log_nonpos h.le (hq.trans (Y.atom_le _)))

open Lean in
run_cmd do
  for nm in #[``trace_le_prefix,``trace_lower] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
