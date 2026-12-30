import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductAverage
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TensorRisk
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TensorEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset Bridge
namespace Product
variable {X : Type} [Fintype X] {n : ℕ} {p : Fin n → X → ℝ}

theorem envelope (hp : ∀ i, p i ∈ simplex X) (f : Functional (Fin n → X))
    (g : Fin n → Functional X) (hf : BddBelow (f '' simplex _))
    (h : ∀ r : Fin n → X → ℝ, (∀ i, r i ∈ simplex X) → f (tensor r) ≤ ∑ i, g i (r i)) :
    lowerConvexEnvelope f (tensor p) ≤ ∑ i, lowerConvexEnvelope (g i) (p i) := by
  by_contra! ht
  let δ := lowerConvexEnvelope f (tensor p) - ∑ i, lowerConvexEnvelope (g i) (p i)
  have hd : 0 < δ := sub_pos.mpr ht
  let ε := δ/(n+1)
  have he : 0 < ε := by unfold ε; positivity
  choose s hs using fun i => Tree.near (f := g i) (hp i) he
  obtain ⟨t,ht'⟩ := compare s f g h
  have hl := ((Tree.glb hf (mem hp)).1 (mem_range_self t)).trans ht'
  have hu := sum_le_sum (s := univ) fun i _ => (hs i).le
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have hh : ε*((n:ℝ)+1) = δ := div_mul_cancel₀ _ (by positivity)
  change lowerConvexEnvelope f (tensor p) ≤ _ at hl
  unfold δ at hh
  linarith only [he,hh,hl,hu]

theorem bounded_G (L : Layer X) (a b : ℝ) : BddBelow (L.G a b '' simplex X) :=
  ((isCompact_stdSimplex ℝ X).image
    (show Continuous (L.G a b) from
      (continuous_const.mul L.contH).add (continuous_const.mul L.conte))).bddBelow

theorem private_le {Z Y : Type} [Fintype Z] [Fintype Y] [Nonempty Y]
    (W : X → ProbDist Z) (d : X → Y → ℝ) (hp : ∀ i, p i ∈ simplex X)
    (u : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    lowerConvexEnvelope ((Block.layer n W d).G u b) (tensor p) ≤
      ∑ i, lowerConvexEnvelope ((Layer.ofChannel W d).G u b) (p i) := by
  apply envelope hp _ (fun _ => (Layer.ofChannel W d).G u b) (bounded_G _ _ _)
  intro r hr
  unfold Layer.G
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (congrArg (fun t => -u*t) (entropy W hr)).le
    (mul_le_mul_of_nonneg_left (bayes W d hr) hb)

end Product

open Lean in
run_cmd do
  for n in #[``Product.envelope, ``Product.bounded_G, ``Product.private_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
