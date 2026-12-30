import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductEnvelope
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset Bridge
namespace Product
variable {X : Type} [Fintype X] (P : Prices)

theorem outer_bounded (A B : Layer X) (w : ℝ) :
    BddBelow (Tree.outer (P.commonCost A B w) (A.G P.u' P.μ) (B.G P.v' P.ν) '' simplex X) := by
  have hc : Continuous (P.commonCost A B w) :=
    (continuous_const.mul A.contH).add (continuous_const.mul B.contH)
  obtain ⟨x,hx⟩ := ((isCompact_stdSimplex ℝ X).image hc).bddBelow
  obtain ⟨y,hy⟩ := bounded_G A P.u' P.μ
  obtain ⟨z,hz⟩ := bounded_G B P.v' P.ν
  refine ⟨x+y+z,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  refine add_le_add (add_le_add (hx ⟨r,hr,rfl⟩) ?_) ?_
  · apply (Tree.glb (bounded_G A P.u' P.μ) hr).2
    rintro _ ⟨s,rfl⟩
    exact Tree.bounded (fun q hq => hy ⟨q,hq,rfl⟩) s
  · apply (Tree.glb (bounded_G B P.v' P.ν) hr).2
    rintro _ ⟨s,rfl⟩
    exact Tree.bounded (fun q hq => hz ⟨q,hq,rfl⟩) s

variable {Z T Y U : Type} [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

theorem dual_le {n : ℕ} {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X) (w : ℝ) :
    P.dual (Block.layer n W d) (Block.layer n V e) w (tensor r) ≤
      ∑ i, P.dual (Layer.ofChannel W d) (Layer.ofChannel V e) w (r i) := by
  unfold Prices.dual
  rw [sum_add_distrib]
  apply add_le_add
  · unfold Prices.base
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact (congrArg₂ (fun a b => P.a w*a+P.b w*b) (entropy W hr) (entropy V hr)).le
  · apply envelope hr _ (fun _ => _) (outer_bounded _ _ _ _)
    intro s hs
    unfold Tree.outer
    rw [sum_add_distrib,sum_add_distrib]
    refine add_le_add (add_le_add ?_ (private_le W d hs P.u' P.hμ)) (private_le V e hs P.v' P.hν)
    unfold Prices.commonCost
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact (congrArg₂ (fun a b => P.β*(1-w)*a+P.β*w*b) (entropy W hs) (entropy V hs)).le

theorem iid_dual (p : ProbDist X) (n : ℕ) (w : ℝ) :
    P.dual (Block.layer n W d) (Block.layer n V e) w (iidDist p n).pmf ≤
      n * P.dual (Layer.ofChannel W d) (Layer.ofChannel V e) w p.pmf := by
  have h := dual_le P W V d e (n := n) (r := fun _ => p.pmf) (fun _ => ⟨p.nonneg,p.sum_one⟩) w
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

end Product

open Lean in
run_cmd do
  for n in #[``Product.outer_bounded, ``Product.dual_le, ``Product.iid_dual] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
