import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Nested
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Bayes
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateLP
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset
variable {X : Type} [Fintype X] {q : X → ℝ}

/-- One decoder, described by the conditional entropy and optimal one-symbol
decision cost for every source posterior. -/
structure Layer (X : Type) [Fintype X] where
  H : Functional X
  e : Functional X
  concave : ConcaveOn ℝ (simplex X) H
  contH : Continuous H
  conte : Continuous e

namespace Layer
def ofChannel {Z A : Type} [Fintype Z] [Fintype A] [Nonempty A]
    (W : X → ProbDist Z) (d : X → A → ℝ) : Layer X where
  H := Posterior.entropy W
  e := Posterior.bayes W d
  concave := Posterior.entropy_concave W
  contH := Posterior.entropy_continuous W
  conte := Posterior.bayes_continuous W d

variable (L : Layer X) (s : Split q) (p : ∀ i, Split (s.r i))

def common := L.H q - s.avg L.H
def priv := ∑ i, s.w i * (L.H (s.r i) - (p i).avg L.H)
def distortion := ∑ i, s.w i * (p i).avg L.e

theorem entropy_bound : s.avg L.H ≤ L.H q := by
  have h := L.concave.le_map_sum (t := univ) (w := s.w) (p := s.r)
    (fun i _ => s.weights.1 i) s.weights.2 (fun i _ => s.rows i)
  rw [s.mean] at h
  exact h

theorem common_nonneg : 0 ≤ L.common s := sub_nonneg.mpr (L.entropy_bound s)

theorem priv_nonneg : 0 ≤ L.priv s p :=
  sum_nonneg fun i _ => mul_nonneg (s.weights.1 i) (L.common_nonneg (p i))

def G (u μ : ℝ) : Functional X := fun r => -u * L.H r + μ * L.e r

theorem rearrange (a u μ : ℝ) :
    a * L.common s + u * L.priv s p + μ * L.distortion s p =
    a * L.H q + ∑ i, s.w i * ((u-a) * L.H (s.r i) + (p i).avg (L.G u μ)) := by
  have eq (i : Fin s.n) : (p i).avg (L.G u μ) =
      -u * (p i).avg L.H + μ * (p i).avg L.e := by
    unfold Split.avg G
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  unfold common priv distortion
  rw [mul_sub,show s.avg L.H = ∑ i, s.w i * L.H (s.r i) from rfl,
    mul_sum,mul_sum,mul_sum,sub_eq_add_neg,add_assoc,add_assoc,
    ← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eq]
  ring

end Layer

open Lean in
run_cmd do
  for n in #[``Layer.entropy_bound, ``Layer.common_nonneg, ``Layer.priv_nonneg, ``Layer.rearrange] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
