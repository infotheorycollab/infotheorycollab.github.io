import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.GapDerivative
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Binary

def numerator (e p x : ℝ) := e*(1-2*p)^2*(x*(1-x)) - (1-e)*p*(1-p)

theorem factored (e : ℝ) {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv^[2] (gap e p) x = numerator e p x / (mix p x*(1-mix p x)*(x*(1-x))) := by
  have hm := mix_mem hp hx
  have h₁ := hm.1.ne'
  have h₂ := (sub_pos.mpr hm.2).ne'
  have h₃ := hx.1.ne'
  have h₄ := (sub_pos.mpr hx.2).ne'
  rw [curvature e hp hx]
  field_simp
  unfold numerator mix
  ring

theorem gap_positive {e p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (he : 4*p*(1-p) < e) (h₁ : e < 1) (hb : e*log 2 < binEntropy p) :
    ∀ x ∈ Ioo (0:ℝ) 1, 0 < gap e p x := by
  have h₂ : 0 < 1-p := by linarith [hp.2]
  have h₃ : 0 < e := (mul_pos (mul_pos (by norm_num) hp.1) h₂).trans he
  have h₄ : 0 < 1-2*p := by linarith [hp.2]
  have hk := mul_pos h₃ (pow_pos h₄ 2)
  have hz : numerator e p 0 < 0 := by
    simpa [numerator] using mul_pos (mul_pos (sub_pos.mpr h₁) hp.1) h₂
  have hm : 0 < numerator e p (1/2) := by
    unfold numerator
    linarith only [he]
  obtain ⟨c,hc,hr⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1/2 by norm_num)
    (show ContinuousOn (numerator e p) _ by unfold numerator; fun_prop)
    (show (0:ℝ) ∈ Ioo _ _ from ⟨hz,hm⟩)
  have diff (x : ℝ) : numerator e p x = e*(1-2*p)^2*((x-c)*(1-c-x)) := by
    unfold numerator at hr ⊢
    linarith only [hr]
  have den (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      0 < mix p x*(1-mix p x)*(x*(1-x)) := by
    have hy := mix_mem hp hx
    exact mul_pos (mul_pos hy.1 (sub_pos.mpr hy.2)) (mul_pos hx.1 (sub_pos.mpr hx.2))
  apply sign_change hc.1 hc.2
  · unfold gap mix
    fun_prop
  · intro x
    unfold gap
    rw [show mix p (1-x) = 1-mix p x by unfold mix; ring,binEntropy_one_sub,binEntropy_one_sub]
  · simp [gap,mix]
  · unfold gap
    rw [show mix p (1/2) = 1/2 by unfold mix; ring,one_div,binEntropy_two_inv]
    linarith
  · intro x hx
    have ht : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2,hc.2]⟩
    rw [factored e hp ht,diff]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk
      (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (by linarith [hc.2,hx.2]))) (den x ht)
  · intro x hx
    have ht : x ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans hx.1,by linarith [hx.2,hc.1]⟩
    rw [factored e hp ht,diff]
    exact div_pos (mul_pos hk (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))) (den x ht)

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.factored, ``Binary.gap_positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
