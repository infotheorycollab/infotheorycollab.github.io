import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Region
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Dual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Set RateLP
namespace Moments
variable {X : Type} [Fintype X] (A B : Layer X) {q : X → ℝ}

def admits (t : Tree q) (p : Point) :=
  (∀ i, 0 ≤ p i) ∧
  feasible (A.common t.root + A.priv t.root t.first)
    (B.common t.root + B.priv t.root t.second)
    (max (A.common t.root) (B.common t.root) + A.priv t.root t.first + B.priv t.root t.second)
    (p 0) (p 1) (p 2) ∧
  A.distortion t.root t.first ≤ p 3 ∧ B.distortion t.root t.second ≤ p 4

theorem meets_iff (t : Tree q) (p : Point) :
    meets A B q p (profile A B t) ↔ admits A B t p := by
  have ea : A.priv t.root t.first =
      profile A B t (true,none) - profile A B t (true,some true) := by
    unfold Layer.priv
    simp only [mul_sub,sum_sub_distrib]
    rfl
  have eb : B.priv t.root t.second =
      profile A B t (false,none) - profile A B t (false,some true) := by
    unfold Layer.priv
    simp only [mul_sub,sum_sub_distrib]
    rfl
  have ca : A.common t.root = A.H q - profile A B t (true,none) := rfl
  have cb : B.common t.root = B.H q - profile A B t (false,none) := rfl
  unfold admits feasible meets
  rw [ea,eb,ca,cb]
  constructor
  · rintro ⟨hp,h₁,h₂,h₃,h₄,hd,he⟩
    refine ⟨hp,⟨hp 0,hp 1,hp 2,by linarith,by linarith,?_⟩,hd,he⟩
    rw [← le_sub_iff_add_le,← le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith
  · rintro ⟨hp,⟨_,_,_,h₁,h₂,h₃⟩,hd,he⟩
    rw [← le_sub_iff_add_le,← le_sub_iff_add_le,max_le_iff] at h₃
    exact ⟨hp,by linarith,by linarith,by linarith [h₃.1],by linarith [h₃.2],hd,he⟩

theorem region_iff (p : Point) :
    p ∈ region A B q ↔ ∃ t : Tree q, t.root.n ≤ Fintype.card X + 6 ∧ admits A B t p := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨t,hn,rfl⟩ := body_small A B hs
    exact ⟨t,hn,(meets_iff A B t p).mp h⟩
  · rintro ⟨t,_,h⟩
    exact ⟨profile A B t,(body_iff A B).mpr ⟨t,rfl⟩,(meets_iff A B t p).mpr h⟩

def cost (P : Prices) (p : Point) := P.price (p 0) (p 1) (p 2) (p 3) (p 4)

theorem weak_duality (P : Prices) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    {L M m : Functional X} (hl : ConvexOn ℝ (simplex X) L)
    (hm : ConvexOn ℝ (simplex X) M) (ha : ConvexOn ℝ (simplex X) m)
    (h₁ : ∀ r ∈ simplex X, L r ≤ A.G P.u' P.μ r)
    (h₂ : ∀ r ∈ simplex X, M r ≤ B.G P.v' P.ν r)
    (h₃ : ∀ r ∈ simplex X, m r ≤ P.commonCost A B w r + L r + M r)
    (p : Point) (hp : p ∈ region A B q) : P.base A B w q + m q ≤ cost P p := by
  obtain ⟨t,_,_,hf,hd,he⟩ := (region_iff A B p).mp hp
  exact (P.weak A B w t hl hm ha h₁ h₂ h₃).trans (P.branch_bound hw hf hd he)

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.meets_iff, ``Moments.region_iff, ``Moments.weak_duality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
