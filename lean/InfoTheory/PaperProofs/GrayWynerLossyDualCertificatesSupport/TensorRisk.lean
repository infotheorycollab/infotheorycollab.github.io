import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tensor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Set Bridge
namespace Product
variable {X Z Y : Type} [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y]
    {n : ℕ} (W : X → ProbDist Z) (d : X → Y → ℝ)
    {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X)

include hr in
theorem risk (f : Fin n → Z → Y) :
    Posterior.risk (Block.channel n W) (Block.total n d) (tensor r)
      (fun z i => f i (z i)) = ∑ i, Posterior.risk W d (r i) (f i) := by
  have h (x : Fin n → X) :
      ∑ z, (Block.channel n W x).pmf z * Block.total n d x (fun i => f i (z i)) =
        ∑ i, ∑ z, (W (x i)).pmf z * d (x i) (f i z) :=
    additive (r := fun i => (W (x i)).pmf) (fun i => ⟨(W _).nonneg,(W _).sum_one⟩)
      (fun i z => d (x i) (f i z))
  unfold Posterior.risk Posterior.loss
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum]
  simp_rw [h]
  rw [additive hr (fun i x => ∑ z, (W x).pmf z * d x (f i z))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_sum]

include hr in
theorem bayes :
    Posterior.bayes (Block.channel n W) (Block.total n d) (tensor r) ≤
      ∑ i, Posterior.bayes W d (r i) := by
  choose f hf using fun i => Posterior.attained W d (r i)
  simp_rw [hf]
  rw [← risk W d hr f]
  exact Posterior.bayes_le _ _ _ _

end Product

open Lean in
run_cmd do
  for n in #[``Product.risk, ``Product.bayes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
