import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SliceDual
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Cuts
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Moments
namespace Broadcast
variable {X : Type} [Fintype X] (A B : Layer X) (q : X → ℝ)
  (hq : q ∈ simplex X) (ha : ∀ r ∈ simplex X, 0 ≤ A.e r)
  (hb : ∀ r ∈ simplex X, 0 ≤ B.e r)

def rates (D F : ℝ) := {r | (r,D,F) ∈ slice A B q}

theorem attained {D F : ℝ} (h : (rates A B q D F).Nonempty) :
    IsLeast (rates A B q D F) (sInf (rates A B q D F)) := by
  have hc : IsClosed (rates A B q D F) :=
    (closed A B q).preimage (continuous_id.prodMk (continuous_const (y := (D,F))))
  have hl : BddBelow (rates A B q D F) := by
    refine ⟨0,?_⟩
    intro r hr
    obtain ⟨s,_,h₀,_⟩ := (show lift (r,D,F) ∈ region A B q from hr)
    exact h₀ 0
  exact ⟨hc.csInf_mem h hl,fun _ hx => csInf_le hl hx⟩

def V (D F a b w : ℝ) := (unitPrice a b).dual A B w q - a*D - b*F

include hq ha hb in
theorem maximum (D F a b : ℝ) (h : 0 ≤ a) (k : 0 ≤ b) :
    IsGreatest (V A B q D F a b '' Icc (0:ℝ) 1) (peak A B q a b - a*D - b*F) := by
  obtain ⟨⟨w,hw,he⟩,hub⟩ := (penalty A B q hq ha hb a b h k).2
  constructor
  · exact ⟨w,hw,by exact congrArg (fun x : ℝ => x - a*D - b*F) he⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact sub_le_sub (sub_le_sub (hub ⟨z,hz,rfl⟩) le_rfl) le_rfl

include hq ha hb in
theorem formula {D F : ℝ} (h : (rates A B q D F).Nonempty) :
    IsLUB {t | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ t = peak A B q a b - a*D - b*F}
      (sInf (rates A B q D F)) := by
  have hp := attained A B q h
  exact duality A B q hq ha hb hp.1 (fun _ hr => hp.2 hr)

theorem certificate {D F a b w : ℝ} (h : (rates A B q D F).Nonempty)
    (hx : 0 ≤ a) (hy : 0 ≤ b) (hw : w ∈ Icc (0:ℝ) 1)
    {L M m : Functional X} (hl : ConvexOn ℝ (simplex X) L)
    (hm : ConvexOn ℝ (simplex X) M) (hc : ConvexOn ℝ (simplex X) m)
    (h₁ : ∀ r ∈ simplex X, L r ≤ A.G (unitPrice a b).u' (unitPrice a b).μ r)
    (h₂ : ∀ r ∈ simplex X, M r ≤ B.G (unitPrice a b).v' (unitPrice a b).ν r)
    (h₃ : ∀ r ∈ simplex X, m r ≤ (unitPrice a b).commonCost A B w r + L r + M r) :
    (unitPrice a b).base A B w q + m q - a*D - b*F ≤ sInf (rates A B q D F) := by
  let R := sInf (rates A B q D F)
  have ht := weak_duality A B (q := q) (unitPrice a b) hw hl hm hc h₁ h₂ h₃
    (lift (R,D,F)) (attained A B q h).1
  change _ ≤ 1*R + 1*0 + 1*0 + max 0 a*D + max 0 b*F at ht
  rw [max_eq_right hx,max_eq_right hy] at ht
  change _ ≤ R
  linarith only [ht]

end Broadcast

open Lean in
run_cmd do
  for n in #[``Broadcast.attained, ``Broadcast.maximum, ``Broadcast.formula, ``Broadcast.certificate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
