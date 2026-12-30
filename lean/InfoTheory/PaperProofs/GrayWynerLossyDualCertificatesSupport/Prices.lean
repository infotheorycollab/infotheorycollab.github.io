import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Layers
import Mathlib.Analysis.Convex.Topology
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open RateLP Finset Set
variable {X : Type} [Fintype X] {q : X → ℝ}

/-- Nonnegative weights of the three links and the two distortions. -/
structure Prices where
  c : ℝ
  u : ℝ
  v : ℝ
  μ : ℝ
  ν : ℝ
  hc : 0 ≤ c
  hu : 0 ≤ u
  hv : 0 ≤ v
  hμ : 0 ≤ μ
  hν : 0 ≤ ν

namespace Prices
variable (P : Prices)
def β := overlap P.c P.u P.v
def a (w : ℝ) := left P.c P.u P.v + w * P.β
def b (w : ℝ) := right P.c P.u P.v + (1-w) * P.β
def u' := min P.u P.c
def v' := min P.v P.c

theorem beta_nonneg : 0 ≤ P.β := (multipliers P.hc P.hu P.hv).2.2

theorem first (w : ℝ) : P.u' - P.a w = P.β*(1-w) := by
  unfold u' a β left overlap
  ring

theorem second (w : ℝ) : P.v' - P.b w = P.β*w := by
  unfold v' b β right overlap
  ring

def price (x y z d e : ℝ) := P.c*x + P.u*y + P.v*z + P.μ*d + P.ν*e

def branch (w A B C D d e : ℝ) :=
  P.a w*A + P.u'*C + P.μ*d + (P.b w*B + P.v'*D + P.ν*e)

theorem branch_mix (w A B C D d e : ℝ) :
    P.branch w A B C D d e =
    w*P.branch 1 A B C D d e + (1-w)*P.branch 0 A B C D d e := by
  unfold branch a b
  ring

theorem branch_max (A B C D d e : ℝ) :
    max (P.branch 1 A B C D d e) (P.branch 0 A B C D d e) =
    value P.c P.u P.v (A+C) (B+D) (max A B + C + D) + P.μ*d + P.ν*e := by
  rcases le_total A B with h|h
  · have hle : P.branch 1 A B C D d e ≤ P.branch 0 A B C D d e := by
      unfold branch a b
      linarith [mul_le_mul_of_nonneg_left h P.beta_nonneg]
    rw [max_eq_right hle,max_eq_right h]
    unfold branch a b u' v' β value left right overlap
    ring
  · have hle : P.branch 0 A B C D d e ≤ P.branch 1 A B C D d e := by
      unfold branch a b
      linarith [mul_le_mul_of_nonneg_left h P.beta_nonneg]
    rw [max_eq_left hle,max_eq_left h]
    unfold branch a b u' v' β value left right overlap
    ring

theorem branch_bound {w A B C D d e x y z F G : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hf : feasible (A+C) (B+D) (max A B+C+D) x y z) (hd : d ≤ F) (he : e ≤ G) :
    P.branch w A B C D d e ≤ P.price x y z F G := by
  have h := P.branch_max A B C D d e
  have h₁ := (le_max_left _ _).trans h.le
  have h₂ := (le_max_right _ _).trans h.le
  have h₃ := mul_le_mul_of_nonneg_left h₁ hw.1
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hw.2)
  rw [P.branch_mix]
  unfold price
  linarith only [h₃,h₄,lower P.hc P.hu P.hv hf,
    mul_le_mul_of_nonneg_left hd P.hμ, mul_le_mul_of_nonneg_left he P.hν]

end Prices

open Lean in
run_cmd do
  for n in #[``Prices.beta_nonneg, ``Prices.first, ``Prices.second, ``Prices.branch_mix, ``Prices.branch_max, ``Prices.branch_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
