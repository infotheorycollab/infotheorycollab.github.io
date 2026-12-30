import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMinimum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Boundary

/-- At a strictly feasible distortion pair, near-optimal supporting
slopes remain in a common compact box. -/
theorem support {E : Set (ℝ × ℝ × ℝ)} {R D F T δ : ℝ}
    (hc : Convex ℝ E) (hcl : IsClosed E) (hu : IsUpperSet E)
    (hp : (R,D,F) ∈ E) (hm : ∀ r, (r,D,F) ∈ E → R ≤ r)
    (hδ : 0 < δ) (ht : (T,D-δ,F-δ) ∈ E) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ p ∈ E, R+a*D+b*F ≤ p.1+a*p.2.1+b*p.2.2 := by
  let M := (T-R+1)/δ
  let B := Icc ((0,0) : ℝ × ℝ) (M,M)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
  let C := {z : ℝ × B | ∀ p ∈ E, z.1+z.2.val.1*D+z.2.val.2*F ≤
    p.1+z.2.val.1*p.2.1+z.2.val.2*p.2.2}
  have closed : IsClosed (Prod.fst '' C) := by
    apply isClosedMap_fst_of_compactSpace
    unfold C
    simp only [setOf_forall]
    apply isClosed_iInter
    intro p
    apply isClosed_iInter
    intro _
    apply isClosed_le <;> fun_prop
  have near : Ioo (R-1) R ⊆ Prod.fst '' C := by
    intro r hr
    obtain ⟨a,b,t,ha,hb,hl,h⟩ := separate hc hcl hu hp
      (fun h => hr.2.not_ge (hm _ h)) hr.2
    have h₀ := h _ ht
    change t+a*D+b*F ≤ T+a*(D-δ)+b*(F-δ) at h₀
    have hx : a+b ≤ M := (le_div_iff₀ hδ).mpr (by linarith [hr.1])
    have hi : (a,b) ∈ B := ⟨⟨ha,hb⟩,⟨by change a ≤ M; linarith,by change b ≤ M; linarith⟩⟩
    refine ⟨(r,⟨(a,b),hi⟩),?_,rfl⟩
    intro p hP
    exact le_trans (show r+a*D+b*F ≤ t+a*D+b*F by linarith) (h _ hP)
  have hR : R ∈ closure (Ioo (R-1) R) := by
    rw [closure_Ioo (by linarith : R-1 ≠ R)]
    exact ⟨by linarith,le_rfl⟩
  obtain ⟨⟨r,s⟩,hs,he⟩ := closure_minimal near closed hR
  change r = R at he
  subst r
  exact ⟨s.val.1,s.val.2,s.property.1.1,s.property.1.2,hs⟩

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.support] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
