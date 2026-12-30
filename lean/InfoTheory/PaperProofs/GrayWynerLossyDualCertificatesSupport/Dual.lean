import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Prices
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set RateLP Finset
variable {X : Type} [Fintype X] {q : X → ℝ}

namespace Prices
variable (P : Prices) (A B : Layer X)

def base (w : ℝ) (p : X → ℝ) := P.a w * A.H p + P.b w * B.H p
def commonCost (w : ℝ) : Functional X :=
  fun p => P.β * (1-w) * A.H p + P.β * w * B.H p
def score (w : ℝ) (s : Tree q) :=
  P.branch w (A.common s.root) (B.common s.root)
    (A.priv s.root s.first) (B.priv s.root s.second)
    (A.distortion s.root s.first) (B.distortion s.root s.second)
def dual (w : ℝ) (p : X → ℝ) :=
  P.base A B w p + lowerConvexEnvelope
    (Tree.outer (P.commonCost A B w) (A.G P.u' P.μ) (B.G P.v' P.ν)) p

theorem posterior_identity (w : ℝ) (s : Tree q) :
    P.score A B w s = P.base A B w q +
      s.objective (P.commonCost A B w) (A.G P.u' P.μ) (B.G P.v' P.ν) := by
  unfold score branch base Tree.objective commonCost
  rw [A.rearrange,B.rearrange,P.first,P.second,add_add_add_comm,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem weak (w : ℝ) (s : Tree q) {L M m : Functional X}
    (hl : ConvexOn ℝ (simplex X) L) (hm : ConvexOn ℝ (simplex X) M)
    (ha : ConvexOn ℝ (simplex X) m)
    (h₁ : ∀ r ∈ simplex X, L r ≤ A.G P.u' P.μ r)
    (h₂ : ∀ r ∈ simplex X, M r ≤ B.G P.v' P.ν r)
    (h₃ : ∀ r ∈ simplex X, m r ≤ P.commonCost A B w r + L r + M r) :
    P.base A B w q + m q ≤ P.score A B w s := by
  rw [posterior_identity]
  exact add_le_add le_rfl (s.certificate hl hm ha h₁ h₂ h₃)

theorem infimum (hq : q ∈ simplex X) (w : ℝ) :
    IsGLB (range (P.score A B w (q := q))) (P.dual A B w q) := by
  have compact : IsCompact (simplex X) := isCompact_stdSimplex ℝ X
  have cont (D : Layer X) (a b : ℝ) : Continuous (D.G a b) :=
    (continuous_const.mul D.contH).add (continuous_const.mul D.conte)
  have hc : Continuous (P.commonCost A B w) :=
    (continuous_const.mul A.contH).add (continuous_const.mul B.contH)
  have h := Tree.nested_glb hq (compact.image hc).bddBelow
    (compact.image (cont A P.u' P.μ)).bddBelow (compact.image (cont B P.v' P.ν)).bddBelow
  constructor
  · rintro _ ⟨s,rfl⟩
    rw [P.posterior_identity]
    exact add_le_add le_rfl (h.1 ⟨s,rfl⟩)
  · intro t ht
    unfold dual
    rw [add_comm,← sub_le_iff_le_add]
    apply h.2
    rintro _ ⟨s,rfl⟩
    have hs : t ≤ P.score A B w s := ht ⟨s,rfl⟩
    rw [P.posterior_identity] at hs
    exact sub_le_iff_le_add'.mpr hs

end Prices

open Lean in
run_cmd do
  for n in #[``Prices.posterior_identity, ``Prices.weak, ``Prices.infimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
