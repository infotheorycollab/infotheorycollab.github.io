import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Endpoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary

def base (k : ℝ) := 1 - 2*k + 4*k^2

def middle (k : ℝ) := 4^11/7^7 * ((1-k)^4 * (base k)^7)

def midD (k : ℝ) :=
  4^11/7^7 * (-6*(3*k-1)*(4*k-3)*(1-k)^3*(base k)^6)

set_option maxHeartbeats 1000000 in
theorem middle_deriv (k : ℝ) : HasDerivAt middle (midD k) k := by
  have ht := hasDerivAt_id' k
  have hb : HasDerivAt base (-2+4*(2*k)) k := by
    refine (((ht.const_mul 2).const_sub 1).add ((ht.pow 2).const_mul 4)).congr_deriv ?_
    norm_num
  refine (((((ht.const_sub 1).pow 4).mul (hb.pow 7)).const_mul (4^11/7^7))).congr_deriv ?_
  norm_num [midD,base]
  ring

theorem interior_bound {k : ℝ} (hl : 1/6 ≤ k) (hh : k ≤ 3/4) :
    middle k ≤ 1 := by
  rcases le_total k (1/3) with h|h
  · apply (decreasing middle_deriv hl ?_).trans (by norm_num [middle,base])
    intro t ht
    have hu := ht.2.trans h
    have he : 0 ≤ 1-t := by linarith
    have hn : 0 ≤ 1-3*t := by linarith
    have hm : 0 ≤ 3-4*t := by linarith
    have hp : -6*(3*t-1)*(4*t-3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by linarith)) (by linarith)
    unfold midD
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp
        (by positivity)) (by positivity))
  apply (increasing middle_deriv hh ?_).trans (by norm_num [middle,base])
  intro t ht
  have hu := ht.2
  have hl' := h.trans ht.1
  have he : 0 ≤ 1-t := by linarith
  have hn : 0 ≤ 3*t-1 := by linarith
  have hm : 0 ≤ 3-4*t := by linarith
  rw [midD,show 4*t-3 = -(3-4*t) by ring,neg_mul,neg_mul_neg]
  positivity

theorem at_crest (k : ℝ) : alg k (crest k) = middle k := by
  unfold alg middle
  rw [show (1-4*k)^2+3*crest k = 16/7*base k by unfold crest base; ring,
    show 1-crest k = 4/7*base k by unfold crest base; ring]
  ring

theorem algebraic_bound {k x : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1)
    (hx : 0 ≤ x) (hw : x ≤ width k) : alg k x ≤ 1 := by
  rcases le_total k (1/6) with h|h
  · have he : width k ≤ crest k := by
      unfold width crest
      nlinarith [mul_nonneg (show 0 ≤ 3-2*k by linarith) (show 0 ≤ 1-6*k by linarith)]
    exact (rise hu hx hw he).trans (small hk h)
  rcases le_total (3/4) k with hh|hh
  · have he : crest k ≤ 0 := by unfold crest; nlinarith
    exact (fall hu le_rfl hx he).trans (large hk hu)
  have he : alg k (crest k) ≤ 1 := (at_crest k).trans_le (interior_bound h hh)
  rcases le_total x (crest k) with hz|hz
  · exact (rise hu hx hz le_rfl).trans he
  have hp : 0 ≤ crest k := by
    unfold crest
    nlinarith [mul_nonneg (show 0 ≤ 3-4*k by linarith) (show 0 ≤ 1+4*k by linarith)]
  exact (fall hu hp hz le_rfl).trans he

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.middle_deriv, ``Boundary.interior_bound, ``Boundary.at_crest, ``Boundary.algebraic_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
