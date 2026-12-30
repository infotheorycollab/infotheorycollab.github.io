import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BinaryLayers
import InfoTheory.Bridge.MrsGerber
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Known Bridge
namespace Binary

def transitionWeight (e p c : ℝ) := (e/2-p)/(e/2-p+c*(1-e))
def threshold (e p c : ℝ) := transitionWeight e p c*c + (1-transitionWeight e p c)*p

theorem thresholds {p c e : ℝ} (hc : c ∈ Ioo 0 p) (h : p < e/2) (h₁ : e < 1) :
    transitionWeight e p c ∈ Ioo (0:ℝ) 1 ∧ threshold e p c ∈ Ioo c p ∧
    transitionWeight e p c*c*(1-e) = (1-transitionWeight e p c)*(e/2-p) := by
  have hx := sub_pos.mpr h
  have hy := mul_pos hc.1 (sub_pos.mpr h₁)
  have hd := add_pos hx hy
  have hw : transitionWeight e p c ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hx hd,(div_lt_one hd).mpr (lt_add_of_pos_right _ hy)⟩
  refine ⟨hw,?_,?_⟩
  · unfold threshold
    exact ⟨by nlinarith [mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr hc.2)],
      by nlinarith [mul_pos hw.1 (sub_pos.mpr hc.2)]⟩
  · have hv : transitionWeight e p c * (e/2-p+c*(1-e)) = e/2-p :=
      (eq_div_iff hd.ne').mp rfl
    linarith only [hv]

theorem interpolate {p c e D : ℝ} (hc : c ∈ Ioo 0 p) (h : p < e/2) (h₁ : e < 1)
    (hD : D ∈ Icc c (threshold e p c)) :
    let t := (p-D)/(p-c)
    t ∈ Icc (0:ℝ) 1 ∧ e*(t*c+(1-t)/2) ≤ D ∧ t*c+(1-t)*p = D := by
  obtain ⟨hw,hs,he⟩ := thresholds hc h h₁
  have hd := sub_pos.mpr hc.2
  let t := (p-D)/(p-c)
  have ht : transitionWeight e p c ≤ t := (le_div_iff₀ hd).mpr (by
    have hu := hD.2
    unfold threshold at hu
    linarith)
  have hx : t*c + (1-t)*p = D := by unfold t; field_simp; ring
  refine ⟨⟨hw.1.le.trans ht,(div_le_one hd).mpr (by linarith [hD.1])⟩,?_,hx⟩
  change e*(t*c+(1-t)/2) ≤ D
  have hh := mul_le_mul_of_nonneg_right ht
    (add_pos (sub_pos.mpr h) (mul_pos hc.1 (sub_pos.mpr h₁))).le
  linarith only [hh,he,hx]

theorem dominance {p c e x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h₁ : e ≤ 1)
    (hc : c ∈ Ioo 0 p) (hx : x ∈ Icc 0 c)
    (h : 1-binaryEntropy p ≤ (1-e)*(1-binaryEntropy c)) :
    e*(1-binaryEntropy x) ≤ binaryEntropy (mix p x)-binaryEntropy x := by
  have hu : x ≤ 1/2 := hx.2.trans (hc.2.trans hp.2).le
  have ha : 0 < 1-2*p := by linarith [hp.2]
  have hm : p ≤ mix p x := le_add_of_nonneg_right (mul_nonneg ha.le hx.1)
  have hw : mix p x ≤ 1/2 := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left hu ha.le]
  have hs := binaryEntropy_strictMonoOn.monotoneOn ⟨hx.1,hu⟩
    ⟨hc.1.le,(hc.2.trans hp.2).le⟩ hx.2
  have ht := binaryEntropy_strictMonoOn.monotoneOn ⟨hp.1.le,hp.2.le⟩
    ⟨hp.1.le.trans hm,hw⟩ hm
  linarith only [ht,h,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₁)]

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.thresholds, ``Binary.interpolate, ``Binary.dominance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
