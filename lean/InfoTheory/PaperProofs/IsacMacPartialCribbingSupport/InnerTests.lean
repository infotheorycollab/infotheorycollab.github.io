import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Activation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Set
namespace Xor

/-- Six net information terms in (11a)-(11d), including all
compression subtractions, and the two expected distortions. -/
structure Tests where
  crib₁ : ℝ
  crib₂ : ℝ
  own₁ : ℝ
  own₂ : ℝ
  both : ℝ
  outputRoom : ℝ
  loss₁ : ℝ
  loss₂ : ℝ

def Tests.admits (T : Tests) (x : Point) :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧
  x.1 ≤ T.crib₁ + min T.own₁ T.both ∧
  x.2.1 ≤ T.crib₂ + min T.own₂ T.both ∧
  total x ≤ T.crib₁ + T.crib₂ + T.both ∧
  total x ≤ T.outputRoom ∧
  0 ≤ T.crib₁ ∧ 0 ≤ T.crib₂ ∧ 0 ≤ T.own₁ ∧ 0 ≤ T.own₂ ∧
  0 ≤ T.both ∧ 0 ≤ T.outputRoom ∧ T.loss₁ ≤ x.2.2.1 ∧ T.loss₂ ≤ x.2.2.2

/-- Constant common and private auxiliaries leave two individual
information terms and two identical joint information terms. -/
theorem constant_aux {r s m a b D E : ℝ} {x : Point}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : x.1 = a) (hs : x.2.1 = b)
    (hu : a ≤ r) (hv : b ≤ s) (hw : a+b ≤ m)
    (hd : D ≤ x.2.2.1) (he : E ≤ x.2.2.2) :
    Tests.admits ⟨0,0,r,s,m,m,D,E⟩ x := by
  simp only [Tests.admits,total,hr,hs,zero_add,le_min_iff]
  exact ⟨ha,hb,⟨hu,by linarith⟩,⟨hv,by linarith⟩,hw,hw,le_rfl,le_rfl,
    ha.trans hu,hb.trans hv,(add_nonneg ha hb).trans hw,(add_nonneg ha hb).trans hw,hd,he⟩

theorem first_branch {T : Tests} {x : Point} (h : T.admits x) :
    x.1 ≤ T.crib₁ + T.own₁ ∧ x.2.1 ≤ T.crib₂ + T.own₂ ∧ total x ≤ T.outputRoom := by
  obtain ⟨_,_,hr,hs,_,ht,_⟩ := h
  exact ⟨hr.trans (add_le_add le_rfl (min_le_left _ _)),
    hs.trans (add_le_add le_rfl (min_le_left _ _)),ht⟩
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.Tests.admits, ``Xor.constant_aux, ``Xor.first_branch] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
