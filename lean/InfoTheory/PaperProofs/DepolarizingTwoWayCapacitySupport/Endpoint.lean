import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Extrema
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary

def right (k : ℝ) := (1+2*k)^4*(1-k)^2*(1-2*k)^3
def rightD (k : ℝ) := -6*k*(5-6*k)*(1+2*k)^3*(1-k)*(1-2*k)^2

theorem right_deriv (k : ℝ) : HasDerivAt right (rightD k) k := by
  have ht := hasDerivAt_id' k
  have h := ht.const_mul 2
  refine ((((h.const_add 1).pow 4).mul ((ht.const_sub 1).pow 2)).mul
    ((h.const_sub 1).pow 3)).congr_deriv ?_
  norm_num [rightD]
  ring

theorem small {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1/6) :
    alg k (width k) ≤ 1 := by
  have he : alg k (width k) = (right k)^2 := by
    unfold alg width right
    rw [show (1-4*k)^2+3*(4*k*(1-k)) = (1+2*k)^2 by ring,
      show 1-4*k*(1-k) = (1-2*k)^2 by ring]
    ring
  have h := decreasing right_deriv hk (by
    intro x hx
    have hl := hx.1
    have ht := hx.2
    have hp : 0 ≤ 1-x := by linarith
    have hq : 0 ≤ 5-6*x := by linarith
    unfold rightD
    rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity))
  rw [show right 0 = 1 by norm_num [right]] at h
  have hp : 0 ≤ 1-k := by linarith
  have hq : 0 ≤ 1-2*k := by linarith
  have hl : 0 ≤ right k := by unfold right; positivity
  rw [he]
  nlinarith

theorem large {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1) :
    alg k 0 ≤ 1 := by
  simp only [alg,mul_zero,add_zero,sub_zero,one_pow,mul_one]
  apply pow_le_one₀ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu))
  nlinarith only [mul_nonneg hk (sq_nonneg (3-4*k))]

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.right_deriv, ``Boundary.small, ``Boundary.large] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
