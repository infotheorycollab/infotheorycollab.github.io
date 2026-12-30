import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ChainMean

/-! Error estimate before choosing an exponential horizon. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem finite_chain (hd : 0 ≤ d) (hu : d ≤ 1/4000) {L q : ℕ} (hl : 1000 ≤ L) (hq : 1 ≤ q) :
    |X.logEmb d (q*L) - (q * X.logEmb d L + ((q:ℝ)-1) *
        (X.logEmb d (2*L) - X.logEmb d L - X.logEmb d L))| ≤
    16 * L * (q * (exp (-(L:ℝ)/2000) + 3 * X.badMass L * (L*d))) +
      2 * q * exp (-8 * L) * ((q+1:ℝ)^3 * (q*L+1:ℝ)) := by
  let N := (3*q)*L
  let f (x D : Stream) := F (source L x) (observed L x D) 0 q
  let g (x D : Stream) := chain (source L x) (observed L x D) 0 q
  let a (x D : Stream) := flags (source L x) (observed L x D) L 0 q
  let b (x D : Stream) := potentialCuts (source L x) (observed L x D) q
  have hh : d < 1 := by linarith
  have ha := X.avg_abs_le N (fun x D => f x D - g x D) hd hh
  rw [X.avg_sub d N f g] at ha
  have hf : X.avg d N f = X.logEmb d (q*L) :=
    X.avg_F d N L 0 q (by rw [zero_mul,zero_add]; exact Nat.mul_le_mul_right _ (by omega))
  rw [hf,show X.avg d N g = _ from X.avg_chain d L q N hq le_rfl] at ha
  refine ha.trans ((X.avg_le (g := fun x D => 16 * L * a x D +
    2 * q * exp (-8 * L) * b x D) hd hh N
    (fun x D => pointwise_cost _ _ q L hl (valid_blocks x D L 0 q))).trans ?_)
  rw [X.avg_add d N (fun x D => 16 * L * a x D)
      (fun x D => 2 * q * exp (-8 * L) * b x D),
    X.avg_mul d N _ a,X.avg_mul d N _ b]
  exact add_le_add (mul_le_mul_of_nonneg_left (X.avg_flags hd hu L q N le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (X.avg_cuts hd hh N L q le_rfl) (by positivity))

open Lean in
run_cmd do
  for nm in #[``finite_chain] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
