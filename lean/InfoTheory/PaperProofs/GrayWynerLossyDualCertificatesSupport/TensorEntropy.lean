import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tensor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset Bridge
namespace Product
variable {X Z : Type} [Fintype X] [Fintype Z] {n : ℕ} (W : X → ProbDist Z)
    {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X)

include hr in
theorem joint_pmf (x : Fin n → X) (z : Fin n → Z) :
    (Posterior.joint (Block.channel n W) (mem hr)).pmf (x,z) =
      (piProdDist (fun i => Posterior.joint W (hr i))).pmf (zipEquiv X Z n (x,z)) := by
  change (∏ i, r i (x i)) * (∏ i, (W (x i)).pmf (z i)) =
    ∏ i, r i (x i) * (W (x i)).pmf (z i)
  rw [prod_mul_distrib]

include hr in
theorem output_pmf (z : Fin n → Z) :
    (Posterior.joint (Block.channel n W) (mem hr)).snd.pmf z =
      (piProdDist (fun i => (Posterior.joint W (hr i)).snd)).pmf z := by
  change (∑ x, (Posterior.joint (Block.channel n W) (mem hr)).pmf (x,z)) =
    ∏ i, ∑ x, r i x * (W x).pmf (z i)
  simp_rw [joint_pmf W hr]
  exact (Fintype.prod_sum (fun i x => r i x * (W x).pmf (z i))).symm

include hr in
theorem entropy :
    Posterior.entropy (Block.channel n W) (tensor r) = ∑ i, Posterior.entropy W (r i) := by
  have hJ : shannonEntropy (Posterior.joint (Block.channel n W) (mem hr)) =
      shannonEntropy (piProdDist (fun i => Posterior.joint W (hr i))) := by
    unfold shannonEntropy
    apply Fintype.sum_equiv (zipEquiv X Z n)
    rintro ⟨x,z⟩
    exact congrArg negPLogP (joint_pmf W hr x z)
  have hZ : shannonEntropy (Posterior.joint (Block.channel n W) (mem hr)).snd =
      shannonEntropy (piProdDist (fun i => (Posterior.joint W (hr i)).snd)) := by
    unfold shannonEntropy
    simp_rw [output_pmf W hr]
  rw [Posterior.entropy_joint _ (mem hr),condEntropy,hJ,hZ,
    shannonEntropy_piProdDist,shannonEntropy_piProdDist,← sum_sub_distrib]
  rfl

end Product

open Lean in
run_cmd do
  for n in #[``Product.joint_pmf, ``Product.output_pmf, ``Product.entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
