import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tiny
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem gain_localizes {q : Weight} (H : Tiny q) {R : GroupPMF G}
    (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) (hg : 0 ≤ gain q R) :
    R.entropy < 20*q.val*(ell q)^2 := by
  have hp := H.pos
  have hl := H.lp
  have he := bin_square hp H.quarter
  have hx : hidden q R ≤ 3*q.val^2*ell q :=
    (sub_le_self _ (error_bounds q hr hr).1).trans he
  have hy : errorTerm q R (reflect R) ≤ 3*q.val^2*ell q :=
    (error_bounds q hr (reflect_finite hr)).2.trans he
  have hu := hg.trans (gain_bounds q hp H.quarter hr hz H.slope_bounds.2.2).1
  have ha : slope q*(1-q.val)*ell q - q.val*ell q ≥ 1/2 := by
    have h₁ := mul_le_mul_of_nonneg_right H.slope_bounds.1
      (sub_nonneg.mpr q.property.2)
    have h₂ : q.val*ell q ≤ 1/4 := by
      linarith only [H.small,mul_le_mul_of_nonneg_left H.large (mul_nonneg hp.le hl.le),
        mul_nonneg hp.le hl.le]
    linarith only [h₁,h₂,H.quarter]
  have hb : (slope q*(1-q.val)-q.val)*R.entropy ≤ 6*q.val*ell q := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hu,hx,hy]
  linarith only [mul_le_mul_of_nonneg_right ha R.entropy_nonneg,
    mul_le_mul_of_nonneg_right hb hl.le,show 0 < q.val*(ell q)^2 by positivity]

open Lean in
run_cmd do
  for n in #[``gain_localizes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
