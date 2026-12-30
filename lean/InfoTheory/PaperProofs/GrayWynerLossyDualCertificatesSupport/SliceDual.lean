import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Broadcast
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Moments
namespace Broadcast
variable {X : Type} [Fintype X] (A B : Layer X) (q : X → ℝ)
  (hq : q ∈ simplex X) (ha : ∀ r ∈ simplex X, 0 ≤ A.e r)
  (hb : ∀ r ∈ simplex X, 0 ≤ B.e r)

def unitPrice (a b : ℝ) : Prices :=
  ⟨1,1,1,max 0 a,max 0 b,zero_le_one,zero_le_one,zero_le_one,
    le_max_left _ _,le_max_left _ _⟩

def peak (a b : ℝ) :=
  sSup ((fun w => (unitPrice a b).dual A B w q) '' Icc (0:ℝ) 1)

include hq ha hb in
theorem penalty (a b : ℝ) (h : 0 ≤ a) (k : 0 ≤ b) :
    IsLeast ((fun t : Triple => t.1 + a*t.2.1 + b*t.2.2) '' slice A B q)
      (peak A B q a b) ∧
    IsGreatest ((fun w => (unitPrice a b).dual A B w q) '' Icc (0:ℝ) 1)
      (peak A B q a b) := by
  obtain ⟨v,⟨⟨p,hp,he⟩,hmin⟩,hmax⟩ := strong_duality A B (unitPrice a b) hq ha hb
  unfold peak
  rw [hmax.csSup_eq]
  refine ⟨⟨⟨project p,move A B q hp,?_⟩,?_⟩,hmax⟩
  · simpa [project,cost,Prices.price,unitPrice,max_eq_right h,max_eq_right k] using he
  · rintro _ ⟨t,ht,rfl⟩
    have hm : v ≤ cost (unitPrice a b) (lift t) := hmin ⟨lift t,ht,rfl⟩
    change v ≤ t.1 + a*t.2.1 + b*t.2.2
    change v ≤ 1*t.1 + 1*0 + 1*0 + max 0 a*t.2.1 + max 0 b*t.2.2 at hm
    simpa [max_eq_right h,max_eq_right k] using hm

include hq ha hb in
theorem duality {D F R : ℝ} (hp : (R,D,F) ∈ slice A B q)
    (hm : ∀ r, (r,D,F) ∈ slice A B q → R ≤ r) :
    IsLUB {t | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ t = peak A B q a b - a*D - b*F} R :=
  Boundary.rate_lub (convex A B q) (closed A B q) (upper A B q) hp hm
    (fun a b h k => (penalty A B q hq ha hb a b h k).1.isGLB)

end Broadcast

open Lean in
run_cmd do
  for n in #[``Broadcast.penalty, ``Broadcast.duality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
