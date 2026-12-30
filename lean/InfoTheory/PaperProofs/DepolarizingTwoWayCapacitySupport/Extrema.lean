import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FixedRoot
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
open Set

def alg (k x : ℝ) := (((1-4*k)^2 + 3*x)*(1-k))^4 * (1-x)^3

def crest (k : ℝ) := (3+8*k-16*k^2)/7
def width (k : ℝ) := 4*k*(1-k)

theorem increasing {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 ≤ g x) : f a ≤ f b := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc a b)
    hc.continuousOn (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem decreasing {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, g x ≤ 0) : f b ≤ f a := by
  have he := increasing (f := fun t => -f t) (g := fun t => -g t)
    (fun x => (h x).neg) hab (fun x hx => neg_nonneg.mpr (hp x hx))
  exact neg_le_neg_iff.mp he

def gradient (k x : ℝ) :=
  21 * (((1-4*k)^2 + 3*x)*(1-k))^3 * (1-x)^2 * (1-k) * (crest k-x)

theorem gradient_at (k x : ℝ) : HasDerivAt (alg k) (gradient k x) x := by
  have t := hasDerivAt_id' x
  have a := ((((t.const_mul 3).const_add ((1-4*k)^2)).mul_const (1-k)).pow 4)
  have b := (t.const_sub 1).pow 3
  refine (a.mul b).congr_deriv ?_
  norm_num [gradient,crest]
  ring

theorem rise {k a b : ℝ} (hk : k ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ crest k) :
    alg k a ≤ alg k b := by
  apply increasing (gradient_at k) hab
  intro x hx
  have hp := sub_nonneg.mpr hk
  have hq := sub_nonneg.mpr (hx.2.trans hb)
  have hr := ha.trans hx.1
  unfold gradient
  positivity

theorem fall {k a b : ℝ} (hk : k ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : crest k ≤ a) :
    alg k b ≤ alg k a := by
  apply decreasing (gradient_at k) hab
  intro x hx
  have hp := sub_nonneg.mpr hk
  have hr := ha.trans hx.1
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hb.trans hx.1))

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.increasing, ``Boundary.decreasing, ``Boundary.gradient_at, ``Boundary.rise, ``Boundary.fall] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
