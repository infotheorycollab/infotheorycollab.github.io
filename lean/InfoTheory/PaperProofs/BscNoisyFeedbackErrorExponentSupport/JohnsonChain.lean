import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonLazy
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonMonotone

/-! Instantiate the positive lazy chain and its truncated eigenrelations. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i k : ℕ} {a : ℝ} (hn : 2*w ≤ n)

theorem step_chain (ha : 0 ≤ a) (hw : a*w ≤ 1/2) (x : Slice n w) :
    Chain (step hn a) (multiplicity n) (w+1) where
  pos := by omega
  unit := by simp [multiplicity]
  mult i hi := mult_pos (by omega)
  prob i hi j hj := step_nonneg hn ha hw (by omega) (by omega)
  lazy i hi := step_lazy hn ha hw (by omega)
  rows i hi := step_sum hn a (by omega) x
  rev i hi j hj := step_reversible hn a (by omega) (by omega)
  near i hi j hj := step_far hn a (by omega) (by omega)

theorem kernel_restricted (a : ℝ) (hk : k ≤ w) (x y : Slice n w) (hi : i < k) :
    test a x y*kernel hn x y i =
      ∑ j ∈ range (k+1), step hn a i j*kernel hn x y j := by
  rw [kernel_step hn a (by omega)]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hk)) ?_
  intro j hj hj'
  rw [mem_range] at hj hj'
  rw [step_far hn a (by omega) (by omega) (by omega),zero_mul]

theorem slice_minorant (ha : 0 ≤ a) (hw : a*w ≤ 1/2)
    (hk' : 0 < k) (hk : k ≤ w) (x y : Slice n w) (t : ℕ) :
    minorant (step hn a) k t (kernel hn x y) ≤ test a x y ^ t := by
  exact stop_twice hk' (kernel_zero hn x y) (test_nonneg ha hw x y)
    (fun i hi j hj => step_nonneg hn ha hw (by omega) (by omega))
    (fun _ hi => kernel_restricted hn a hk x y hi) t

end
open Lean Elab Command in
run_cmd do
  for result in #[``step_chain,``kernel_restricted,``slice_minorant] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
