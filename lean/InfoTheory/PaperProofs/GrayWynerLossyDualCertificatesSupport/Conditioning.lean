import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Posterior
import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Bridge
namespace Posterior
variable {X Z I : Type} [Fintype X] [Fintype Z] [Fintype I]

theorem scale {a : ℝ} (ha : 0 ≤ a) (P : ProbDist X) :
    ∑ x, negPLogP (a * P.pmf x) = a * shannonEntropy P + negPLogP a := by
  simp only [negPLogP_mul ha (P.nonneg _),sum_add_distrib,← mul_sum,← sum_mul,
    P.sum_one,one_mul,shannonEntropy]

/-- Conditional entropy is the posterior average. The expression covers
both the common label I and a pair of common and private labels. -/
theorem given (P : ProbDist (X × I × Z)) (W : X → ProbDist Z)
    (w : I → ℝ) (r : I → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ∈ simplex X)
    (h : ∀ x i z, P.pmf (x,i,z) = w i * (r i x * (W x).pmf z)) :
    condEntropy P = ∑ i, w i * entropy W (r i) := by
  have h₁ : shannonEntropy P =
      ∑ i, (w i * shannonEntropy (joint W (hr i)) + negPLogP (w i)) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have ht := scale (hw i) (joint W (hr i))
    simpa only [shannonEntropy,Fintype.sum_prod_type,h,joint] using ht
  have h₂ : shannonEntropy P.snd =
      ∑ i, (w i * shannonEntropy (joint W (hr i)).snd + negPLogP (w i)) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have ht := scale (hw i) (joint W (hr i)).snd
    simpa only [shannonEntropy,ProbDist.snd,h,joint,mul_sum] using ht
  unfold condEntropy
  rw [h₁,h₂,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [entropy_joint W (hr i),condEntropy,mul_sub,add_sub_add_right_eq_sub]

end Posterior

open Lean in
run_cmd do
  for n in #[``Posterior.scale, ``Posterior.given] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
