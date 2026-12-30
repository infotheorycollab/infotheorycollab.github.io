import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SingleView
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EchoTests
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ConstantTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Set Strategy
namespace Xor

theorem SingleView.loss_nonneg (V : SingleView) : 0 ≤ V.loss := by
  unfold SingleView.loss activeRisk
  refine sum_nonneg fun i _ => mul_nonneg (V.w.nonneg _) (sum_nonneg fun j _ =>
    mul_nonneg ((V.s i).w.nonneg _) ?_)
  unfold risk
  refine sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (fair.nonneg _) (((V.s i).row j).nonneg _)) ?_
  unfold andLoss
  split <;> norm_num

def Tests.single (T : Tests) := ∃ V W : SingleView,
  T.crib₁ = V.crib ∧ T.own₁ = V.own ∧ T.loss₂ = V.loss ∧
  T.crib₂ = W.crib ∧ T.own₂ = W.own ∧ T.loss₁ = W.loss

variable (T : ℕ → Set Tests)

theorem single_subset (h : ∀ t ∈ T 1, t.single) :
    regionFrom T 1 ⊆ oneUse := by
  rintro x ⟨hr,hs,t,ht,hx⟩
  obtain ⟨V,W,hv,hi,hd,hw,hj,he⟩ := h t ht
  obtain ⟨hu,hz,_⟩ := first_branch hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hl,hk⟩ := hx
  simp only [rawPoint,Nat.cast_one,one_mul,hv,hi,hd,hw,hj,he] at hu hz hl hk
  exact ⟨V.bound hr (V.loss_nonneg.trans hk) hu hk,
    W.bound hs (W.loss_nonneg.trans hl) hz hl⟩

theorem single_fano (h : ∀ t ∈ T 1, t.single) {x : Point} (hx : x ∈ level (regionFrom T) 1) :
    x.1 ≤ fano x.2.2.2 ∧ x.2.1 ≤ fano x.2.2.1 :=
  one_use_bound (closure_mono (convexHull_mono (single_subset T h)) hx)

theorem single_max (h : ∀ t ∈ T 1, t.single)
    (he : echoTests exposeBit exposeBit readBit readBit ∈ T 1) :
    IsGreatest {s : ℝ | ∃ r t, (r,t,0,0) ∈ level (regionFrom T) 1 ∧ s = r+t} 0 := by
  have ho : (0,0,0,0) ∈ regionFrom T 1 := by
    refine ⟨le_rfl,le_rfl,_,he,?_⟩
    simpa only [rawPoint,mul_zero] using echo_origin
  refine ⟨⟨0,0,subset_closure (subset_convexHull ℝ _ ho),by norm_num⟩,?_⟩
  rintro _ ⟨r,t,ht,rfl⟩
  exact one_use_max.2 ⟨r,t,closure_mono (convexHull_mono (single_subset T h)) ht,rfl⟩
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.SingleView.loss_nonneg, ``Xor.Tests.single, ``Xor.single_subset, ``Xor.single_fano, ``Xor.single_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
