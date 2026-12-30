import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BlockLower
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y : Type} [Fintype X] [Fintype Z]
    (W : X → ProbDist Z) (d : X → Y → ℝ) {n : ℕ}

variable [Fintype Y] [Nonempty Y] {μ : ℝ}

theorem superadditive (hμ : 0 ≤ μ) {q : Vec X n → ℝ} (hq : q ∈ simplex _) :
    ∑ i, lowerConvexEnvelope ((Layer.ofChannel W d).G 1 μ) (marginal q i) ≤
      lowerConvexEnvelope ((Block.layer n W d).G 1 μ) q := by
  apply (Tree.glb (Product.bounded_G _ _ _) hq).2
  rintro _ ⟨s,rfl⟩
  let C := Block.channel n W
  let D := Block.total n d
  choose g hg using fun i => Posterior.attained C D (s.r i)
  apply le_trans (block_lower W d hμ (marginal_mem hq)
    (fun l v => s.w l*s.r l v) (fun l v => mul_nonneg (s.weights.1 l) ((s.rows l).1 v))
    (marginal_split s) g)
  apply sum_le_sum
  intro i _
  change cost C D μ _ _ ≤ s.w i * (-1*Posterior.entropy C (s.r i)+μ*Posterior.bayes C D (s.r i))
  rw [cost,homogeneous C (s.weights.1 i) (s.rows i),hg i]
  have h : Posterior.risk C D (fun x => s.w i*s.r i x) (g i) =
      s.w i * Posterior.risk C D (s.r i) (g i) := by
    simp only [Posterior.risk,Posterior.loss,mul_sum,mul_assoc]
  rw [h]
  exact le_of_eq (by ring)

theorem product_eq (hμ : 0 ≤ μ) {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X) :
    lowerConvexEnvelope ((Block.layer n W d).G 1 μ) (Product.tensor r) =
      ∑ i, lowerConvexEnvelope ((Layer.ofChannel W d).G 1 μ) (r i) := by
  apply le_antisymm (Product.private_le W d hr 1 hμ)
  simpa only [marginal_tensor hr] using superadditive W d hμ (Product.mem hr)

end Raw
open Lean in
run_cmd do
  for n in #[``Raw.superadditive, ``Raw.product_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
