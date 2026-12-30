import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductEnvelope
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y I : Type} [Fintype X] [Fintype Z] [Fintype I]
    (W : X → ProbDist Z) (d : X → Y → ℝ)

def cost (μ : ℝ) (q : X → ℝ) (g : Z → Y) :=
  -Posterior.entropy W q + μ * Posterior.risk W d q g

theorem homogeneous {a : ℝ} (ha : 0 ≤ a) {q : X → ℝ} (hq : q ∈ simplex X) :
    Posterior.entropy W (fun x => a*q x) = a*Posterior.entropy W q := by
  have hj := Posterior.scale ha (Posterior.joint W hq)
  have hz := Posterior.scale ha (Posterior.joint W hq).snd
  rw [Posterior.entropy_joint W hq,condEntropy,mul_sub]
  unfold Posterior.entropy
  simp only [mul_assoc,← mul_sum]
  exact (congrArg₂ (fun s t : ℝ => s-t) hj hz).trans (add_sub_add_right_eq_sub _ _ _)

variable [Fintype Y] [Nonempty Y]

theorem raw_lower {μ : ℝ} (hμ : 0 ≤ μ) {q : X → ℝ} (hq : q ∈ simplex X)
    (p : I → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ x, ∑ i, p i x = q x)
    (g : I → Z → Y) :
    lowerConvexEnvelope ((Layer.ofChannel W d).G 1 μ) q ≤ ∑ i, cost W d μ (p i) (g i) := by
  let j := (Fintype.equivFin I).symm
  obtain ⟨w,r,hw,hr,he,ht⟩ := Split.disintegrate hq (fun i => p (j i))
    (fun i => hp _) (fun x => (j.sum_comp (fun i => p i x)).trans (hm x))
  let s : Split q := ⟨_,w,r,hw,hr,he⟩
  apply le_trans ((Tree.glb (Product.bounded_G _ _ _) hq).1 ⟨s,rfl⟩)
  rw [← j.sum_comp (fun i => cost W d μ (p i) (g i))]
  apply sum_le_sum
  intro i _
  have h : p (j i) = fun x => w i*r i x := funext fun x => (ht i x).symm
  have hk := Posterior.bayes_le W d (r i) (g (j i))
  change w i * (-1*Posterior.entropy W (r i)+μ*Posterior.bayes W d (r i)) ≤ _
  rw [h,cost,homogeneous W (hw.1 i) (hr i)]
  have hu : Posterior.risk W d (fun x => w i*r i x) (g (j i)) =
      w i * Posterior.risk W d (r i) (g (j i)) := by
    simp only [Posterior.risk,Posterior.loss,mul_sum,mul_assoc]
  rw [hu]
  linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg (hw.1 i) hμ)]

end Raw

open Lean in
run_cmd do
  for n in #[``Raw.homogeneous, ``Raw.raw_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
