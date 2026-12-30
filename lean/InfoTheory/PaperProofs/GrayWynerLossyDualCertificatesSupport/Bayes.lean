import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Posterior
import Mathlib.Topology.Order.Lattice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

namespace Posterior
open Finset
variable {X Z A : Type} [Fintype X] [Fintype Z] [Fintype A] [Nonempty A]
    (W : X → ProbDist Z) (d : X → A → ℝ)

/-- Unnormalized contribution for a side-information symbol z. -/
def loss (r : X → ℝ) (z : Z) (a : A) :=
  ∑ x, r x * (W x).pmf z * d x a

def bayes (r : X → ℝ) :=
  ∑ z, univ.inf' univ_nonempty (loss W d r z)

def risk (r : X → ℝ) (g : Z → A) :=
  ∑ z, loss W d r z (g z)

theorem bayes_le (r : X → ℝ) (g : Z → A) : bayes W d r ≤ risk W d r g :=
  sum_le_sum fun z _ => inf'_le _ (mem_univ (g z))

theorem attained (r : X → ℝ) : ∃ g : Z → A, bayes W d r = risk W d r g := by
  choose g _ hg using fun z => exists_mem_eq_inf' univ_nonempty (loss W d r z)
  exact ⟨g,sum_congr rfl fun z _ => hg z⟩

theorem bayes_continuous : Continuous (bayes W d) := by
  apply continuous_finsetSum
  intro z _
  apply Continuous.finset_inf'_apply (f := fun a r => loss W d r z a)
  intro a _
  exact continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).mul continuous_const).mul continuous_const

theorem risk_linear (p q : X → ℝ) (a b : ℝ) (g : Z → A) :
    risk W d (a • p + b • q) g = a * risk W d p g + b * risk W d q g := by
  unfold risk loss
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,mul_sum]

theorem bayes_concave : ConcaveOn ℝ (simplex X) (bayes W d) := by
  refine ⟨convex_stdSimplex ℝ X,?_⟩
  intro p _ q _ a b ha hb _
  obtain ⟨g,hg⟩ := attained W d (a • p + b • q)
  rw [hg,risk_linear,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (bayes_le W d p g) ha)
    (mul_le_mul_of_nonneg_left (bayes_le W d q g) hb)

theorem risk_avg {p : X → ℝ} (s : Split p) (g : Z → A) :
    s.avg (fun r => risk W d r g) = risk W d p g := by
  unfold Split.avg risk loss
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_assoc,← sum_mul,s.coordinate]

end Posterior

open Lean in
run_cmd do
  for n in #[``Posterior.bayes_le, ``Posterior.attained, ``Posterior.bayes_continuous, ``Posterior.risk_linear, ``Posterior.bayes_concave, ``Posterior.risk_avg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
