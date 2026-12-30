import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BoundaryCount
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockInfo

/-! The exponential moment of the surplus log count from hiding one cut
is bounded by one plus the length of the first input. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def surplus (x z y w : List Bool) :=
  log (subseqCount (x ++ z) (y ++ w) : ℝ) -
    log (subseqCount x y : ℝ) - log (subseqCount z w : ℝ)

variable {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem surplus_atom (x z y w : List Bool)
    (hy : y.length ≤ x.length) (hw : w.length ≤ z.length) :
    deletionProb d x y * deletionProb d z w * exp (surplus x z y w) ≤
      deletionProb d (x ++ z) (y ++ w) := by
  by_cases h : subseqCount x y * subseqCount z w = 0
  · have hq := Block.kernel_nonneg hd hu (x ++ z) (y ++ w)
    rw [kernel_raw,kernel_raw]
    rcases Nat.mul_eq_zero.mp h with h|h <;> simpa [h] using hq
  have ht := (Nat.pos_of_ne_zero h).trans_le (count_join x y z w)
  obtain ⟨ha,hb⟩ := Nat.mul_ne_zero_iff.mp h
  rw [surplus,exp_sub,exp_sub,exp_log (by positivity),exp_log (by positivity),
    exp_log (by positivity),kernel_raw,kernel_raw,kernel_raw,List.length_append,List.length_append,
    show x.length + z.length - (y.length + w.length) =
      x.length - y.length + (z.length - w.length) by omega,pow_add,pow_add]
  apply le_of_eq
  field_simp

theorem surplus_moment (x z : List Bool) :
    traces d x (fun y => traces d z (fun w => exp (surplus x z y w))) ≤ x.length + 1 := by
  rw [trace_eq_sum hd hu.le x le_rfl]
  refine le_trans ?_ (combined_mass hd hu x z)
  apply sum_le_sum
  intro y _
  rw [trace_eq_sum hd hu.le z le_rfl,mul_sum]
  apply sum_le_sum
  intro w _
  rw [← mul_assoc]
  exact surplus_atom hd hu x z _ _ (by simp [wordOf]; omega) (by simp [wordOf]; omega)

open Lean in
run_cmd do
  for nm in #[``surplus_atom,``surplus_moment] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
