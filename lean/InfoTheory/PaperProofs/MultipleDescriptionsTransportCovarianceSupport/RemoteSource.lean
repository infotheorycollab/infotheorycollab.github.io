import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.RemoteSourceSign
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.RemoteSource
open Real Set Filter Topology


def star (D q : ℝ) := q*(1-D)+(1-q)*D
def value (D q : ℝ) := 2-2*binaryEntropy (star D q)+binaryEntropy q
def bound (D : ℝ) := sSup (value D '' Icc 0 (1/2))

variable {D q : ℝ}

lemma bias (h : D ∈ Icc (0:ℝ) (1/2)) : 1-2*D ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [h.2],by linarith [h.1]⟩

lemma scaled (hD : D ∈ Icc (0:ℝ) (1/2)) (hq : q ∈ Icc (0:ℝ) (1/2)) :
    (value D q - 1) * log 2 = gain (1-2*D) (1-2*q) := by
  have hn : 0 ≤ star D q := by
    unfold star
    have := hq.1
    have := hD.1
    exact add_nonneg (mul_nonneg hq.1 (by linarith [hD.2]))
      (mul_nonneg (by linarith [hq.2]) hD.1)
  have hp : star D q ≤ 1 := by unfold star;nlinarith [hq.1,hq.2,hD.1,hD.2]
  have hl : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [value,Known.binaryEntropy_eq_binEntropy hn hp,
    Known.binaryEntropy_eq_binEntropy hq.1 (by linarith [hq.2]),gain,
    show shift (1-2*D) (1-2*q) = star D q by unfold shift star;ring,
    show shift 1 (1-2*q) = q by unfold shift;ring]
  field_simp
  ring

theorem attained (hD : D ∈ Icc (0:ℝ) (1/2)) :
    IsGreatest (value D '' Icc 0 (1/2)) (bound D) := by
  let f := fun q => 1 + gain (1-2*D) (1-2*q) / log 2
  have hc : Continuous f := by unfold f gain shift;fun_prop
  have he : EqOn (value D) f (Icc 0 (1/2)) := by
    intro q hq
    unfold f
    rw [← scaled hD hq,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2))
    (hc.continuousOn.congr he)
  have hg : IsGreatest (value D '' Icc 0 (1/2)) (value D x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hm hq
  rw [bound,hg.csSup_eq]
  exact hg

theorem threshold (hD : D ∈ Icc (0:ℝ) (1/2)) :
    1 < bound D ↔ D < (2-sqrt 2)/4 := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hr := bias hD
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht := sqrt_nonneg (2:ℝ)
  have hm := attained hD
  constructor
  · intro hb
    by_contra! hd
    obtain ⟨q,hq,he⟩ := hm.1
    have hc : 2*(1-2*D)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ sqrt 2 - 2*(1-2*D) by linarith)
        (show 0 ≤ sqrt 2 + 2*(1-2*D) by linarith [hr.1])]
    have g := gain_nonpos hr hc (bias hq)
    rw [← scaled hD hq,he] at g
    exact (mul_pos (sub_pos.mpr hb) hl).not_ge g
  · intro hd
    have hc : 1 < 2*(1-2*D)^2 := by
      nlinarith [mul_pos (show 0 < 2*(1-2*D)-sqrt 2 by linarith)
        (show 0 < 2*(1-2*D)+sqrt 2 by linarith)]
    obtain ⟨x,hx,hg⟩ := gain_pos hr hc
    have hq : (1-x)/2 ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have he := scaled hD hq
    rw [show (1:ℝ)-2*((1-x)/2) = x by ring] at he
    rw [← he] at hg
    exact (sub_pos.mp (pos_of_mul_pos_left hg hl.le)).trans_le (hm.2 ⟨_,hq,rfl⟩)

open Lean in
run_cmd do
  for n in #[``attained, ``threshold] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.RemoteSource
end
