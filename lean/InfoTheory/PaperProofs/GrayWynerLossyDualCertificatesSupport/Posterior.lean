import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Splitting
import InfoTheory.Bridge.ContinuityAndShearer
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Bridge
namespace Posterior
variable {X Z : Type} [Fintype X] [Fintype Z] (W : X → ProbDist Z)

/-- Posterior law followed by the fixed side-information channel. -/
def joint {r : X → ℝ} (h : r ∈ simplex X) : ProbDist (X × Z) where
  pmf p := r p.1 * (W p.1).pmf p.2
  nonneg p := mul_nonneg (h.1 p.1) ((W p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ProbDist.sum_one,mul_one]
    exact h.2

def entropy (r : X → ℝ) :=
  (∑ p : X × Z, negPLogP (r p.1 * (W p.1).pmf p.2)) -
  ∑ z, negPLogP (∑ x, r x * (W x).pmf z)

theorem entropy_joint {r : X → ℝ} (hr : r ∈ simplex X) :
    entropy W r = condEntropy (joint W hr) := rfl

private theorem cont : Continuous negPLogP := by
  have h : Continuous (fun p : ℝ => -p * InfoTheory.log2 p) := by
    refine (Real.continuous_mul_log.neg.div_const (Real.log 2)).congr ?_
    intro p
    simp only [Pi.neg_apply,InfoTheory.log2]
    ring
  unfold negPLogP
  exact Continuous.if_le continuous_const h continuous_id continuous_const
    (fun p hp => by simp [hp])

theorem entropy_continuous : Continuous (entropy W) := by
  unfold entropy
  apply Continuous.sub
  · exact continuous_finsetSum _ fun p _ => cont.comp ((continuous_apply p.1).mul continuous_const)
  · exact continuous_finsetSum _ fun z _ => cont.comp (continuous_finsetSum _ fun x _ =>
      (continuous_apply x).mul continuous_const)

theorem entropy_concave : ConcaveOn ℝ (simplex X) (entropy W) := by
  refine ⟨convex_stdSimplex ℝ X,?_⟩
  intro p hp q hq a b ha hb hab
  have ht : a ≤ 1 := by linarith
  have hm := (convex_stdSimplex ℝ X) hp hq ha hb hab
  have he : joint W hm = probMix a ha ht (joint W hp) (joint W hq) := by
    suffices h : (joint W hm).pmf = (probMix a ha ht (joint W hp) (joint W hq)).pmf by
      exact (by
        have ext (P Q : ProbDist (X × Z)) (e : P.pmf = Q.pmf) : P = Q := by
          cases P; cases Q; cases e; rfl
        exact ext _ _ h)
    funext z
    simp only [joint,probMix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show b = 1-a by linarith]
    ring
  rw [entropy_joint W hm,he,entropy_joint W hp,entropy_joint W hq,smul_eq_mul,smul_eq_mul,
    show b = 1-a by linarith]
  exact condEntropy_concave a ha ht _ _

end Posterior

open Lean in
run_cmd do
  for n in #[``Posterior.entropy_joint, ``Posterior.entropy_continuous, ``Posterior.entropy_concave] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
