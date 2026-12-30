import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CutMean

/-! A cut following m input symbols has at most m+1 possible locations in the output. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

variable (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem logEmb_nonneg (n : ℕ) : 0 ≤ X.logEmb d n := by
  have h := X.avg_le (f := fun _ _ => 0)
    (g := fun x D => F (source 1 x) (observed 1 x D) 0 n) hd hu n
      (fun x D => (valid_blocks x D 1 0 n).bounds.1)
  rwa [X.avg_const,X.avg_F d n 1 0 n (by simp),mul_one] at h

theorem logEmb_cut (m n : ℕ) :
    X.logEmb d (m+n) ≤ X.logEmb d m + X.logEmb d n + log ((m:ℝ)+1) := by
  let N := m+n
  let c := (m:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  let f (i j : ℕ) (x D : Stream) := F (source 1 x) (observed 1 x D) i j
  let g (x D : Stream) := gap (source 1 x) (observed 1 x D) 0 m n
  have ht : X.avg d N (fun x D => exp (g x D)) ≤ c := by
    simpa only [mul_one] using X.avg_gap hd hu N 1 0 m n (by simp [N])
  have hp (x D : Stream) : g x D ≤ log c - 1 + c⁻¹ * exp (g x D) := by
    have hh := add_one_le_exp (g x D - log c)
    rw [exp_sub,exp_log hc,div_eq_inv_mul] at hh
    linarith
  have hh := X.avg_le hd hu N hp
  rw [X.avg_add d N (fun _ _ => log c - 1) (fun x D => c⁻¹ * exp (g x D)),
    X.avg_const,X.avg_mul d N _ (fun x D => exp (g x D))] at hh
  have hi := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hc.le)
  rw [inv_mul_cancel₀ hc.ne'] at hi
  have hj : X.avg d N g ≤ log c := by linarith
  unfold g gap at hj
  rw [zero_add,X.avg_sub d N (fun x D => f 0 (m+n) x D - f 0 m x D) (f m n),
    X.avg_sub d N (f 0 (m+n)) (f 0 m)] at hj
  unfold f at hj
  rw [X.avg_F d N 1 0 (m+n) (by simp [N]),X.avg_F d N 1 0 m (by simp [N]),
    X.avg_F d N 1 m n (by simp [N]),mul_one,mul_one,mul_one] at hj
  unfold c at hj
  linarith

open Lean in
run_cmd do
  for nm in #[``logEmb_nonneg,``logEmb_cut] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
