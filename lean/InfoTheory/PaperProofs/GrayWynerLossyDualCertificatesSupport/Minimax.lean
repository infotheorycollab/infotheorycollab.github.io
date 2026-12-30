import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Quadrant
import Mathlib.Topology.Order.Compact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
variable {J : Type} [Fintype J]

/-- Two continuous affine payoffs on a compact convex domain.
A pure minimizer and a supporting mixture exist simultaneously. -/
theorem two_payoffs {S : Set (J → ℝ)} (hs : IsCompact S) (hne : S.Nonempty)
    (hc : Convex ℝ S) (f g : (J → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (ef : ∀ x y : J → ℝ, ∀ a b : ℝ, a+b = 1 →
      f (a • x + b • y) = a*f x + b*f y)
    (eg : ∀ x y : J → ℝ, ∀ a b : ℝ, a+b = 1 →
      g (a • x + b • y) = a*g x + b*g y) :
    ∃ x ∈ S, ∃ w ∈ Icc (0:ℝ) 1,
      ∀ y ∈ S, max (f x) (g x) ≤ w*f y + (1-w)*g y := by
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn hne (hf.max hg).continuousOn
  let T : Set (ℝ × ℝ) := {z | ∃ y ∈ S, f y ≤ z.1 ∧ g y ≤ z.2}
  let t := max (f x) (g x)
  have ht : (t,t) ∈ T := ⟨x,hx,le_max_left _ _,le_max_right _ _⟩
  have hcv : Convex ℝ T := by
    rintro p ⟨u,hu,hu₁,hu₂⟩ q ⟨v,hv,hv₁,hv₂⟩ a b ha hb he
    refine ⟨a • u + b • v,hc hu hv ha hb he,?_,?_⟩
    · rw [ef _ _ _ _ he]
      exact add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hv₁ hb)
    · rw [eg _ _ _ _ he]
      exact add_le_add (mul_le_mul_of_nonneg_left hu₂ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
  have hl : ∀ z ∈ T, t ≤ max z.1 z.2 := by
    rintro z ⟨y,hy,h₁,h₂⟩
    exact (show t ≤ max (f y) (g y) from hmin hy).trans (max_le_max h₁ h₂)
  obtain ⟨w,hw,h⟩ := supporting_mixture hcv ht hl
  exact ⟨x,hx,w,hw,fun y hy => h (f y,g y) ⟨y,hy,le_rfl,le_rfl⟩⟩

open Lean in
run_cmd do
  for n in #[``two_payoffs] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
