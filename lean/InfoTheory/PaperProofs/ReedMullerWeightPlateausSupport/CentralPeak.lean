import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumProfile
import Mathlib.Topology.Order.Compact

/-! The unique maximizing weight for a central tilt. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology

private theorem binary_entropy_tilt_strict {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (hne : q ≠ p) :
    Real.binEntropy q / Real.log 2 + q * binaryLog (p/(1-p)) <
      binaryLog (1 + p/(1-p)) := by
  have hp' : 0 < 1-p := sub_pos.2 hp.2
  have hq' : 0 < 1-q := sub_pos.2 hq.2
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hp.1 hq.1) (fun h => hne
    (((div_eq_iff hq.1.ne').1 h).trans (one_mul q)).symm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  have h1' := mul_lt_mul_of_pos_left h1 hq.1
  have h2' := mul_le_mul_of_nonneg_left h2 hq'.le
  have hlin : q * (p/q-1)+(1-q)*((1-p)/(1-q)-1) = 0 := by
    field_simp [hq.1.ne',hq'.ne'] <;> ring
  have hsum := add_lt_add_of_lt_of_le h1' h2'
  rw [hlin, Real.log_div hp.1.ne' hq.1.ne', Real.log_div hp'.ne' hq'.ne'] at hsum
  unfold Real.binEntropy binaryLog
  rw [show 1 + p/(1-p) = 1/(1-p) by field_simp [hp'.ne'] <;> ring,
    one_div, Real.log_inv, Real.log_div hp.1.ne' hp'.ne', Real.log_inv, Real.log_inv]
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hlog]
  nlinarith

theorem central_tilt_strict_peak {R p q : ℝ} (hR : R ∈ Ioo 0 1)
    (hp : p ∈ Ioo (contactWeight R) (1/2)) (hne : q ≠ p) :
    spectrumProfile R q + q * binaryLog (p/(1-p)) <
      spectrumProfile R p + p * binaryLog (p/(1-p)) := by
  let a := contactWeight R
  let z := p/(1-p)
  have ha := contactWeight_range hR
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans hp.1, by linarith [hp.2]⟩
  have hz : 0 < z := div_pos hp'.1 (sub_pos.2 hp'.2)
  have hz1 : z ≤ 1 := (div_le_one (sub_pos.2 hp'.2)).2 (by linarith [hp.2])
  have hzp : criticalTilt R < z := by
    rw [← contact_tilt hR]
    apply (div_lt_div_iff₀ (by linarith [ha.2]) (sub_pos.2 hp'.2)).2
    nlinarith [hp.1]
  have hlog : binaryLog (criticalTilt R) < binaryLog z :=
    div_lt_div_of_pos_right
      (Real.log_lt_log (criticalTilt_range hR).1 hzp) (Real.log_pos (by norm_num))
  have hplus : 0 < lowerSpectrumSlope R + binaryLog z := by unfold lowerSpectrumSlope; linarith
  have hminus : binaryLog z - lowerSpectrumSlope R < 0 := by
    have hb : 0 < lowerSpectrumSlope R := neg_pos.2 (div_neg_of_neg_of_pos
      (Real.log_neg (criticalTilt_range hR).1 (criticalTilt_range hR).2) (Real.log_pos (by norm_num)))
    have hzlog : binaryLog z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hz.le hz1) (Real.log_nonneg (by norm_num))
    linarith
  have hpMid : p ∈ Icc a (1-a) := ⟨hp.1.le, by dsimp [a]; linarith [hp.2,ha.2]⟩
  have hpot : spectrumProfile R p + p * binaryLog z = R-1+binaryLog (1+z) := by
    have he := entropy_tilt_identity hp'
    rw [spectrumProfile_eq_mid hpMid]
    dsimp [z]
    linarith
  have hmid {u : ℝ} (hu : u ∈ Icc a (1-a)) (hn : u ≠ p) :
      spectrumProfile R u + u * binaryLog z <
        spectrumProfile R p + p * binaryLog z := by
    rw [hpot, spectrumProfile_eq_mid hu]
    have hup : u ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_le hu.1, by dsimp [a] at hu; linarith [hu.2,ha.1]⟩
    have h := binary_entropy_tilt_strict hp' hup hn
    dsimp [z]
    linarith
  change spectrumProfile R q + q * binaryLog z < _
  rcases lt_or_ge q a with hq | hq
  · have he : spectrumProfile R q + q * binaryLog z ≤ spectrumProfile R a + a * binaryLog z := by
      rw [spectrumProfile_eq_left hR hq.le, spectrumProfile_eq_left hR le_rfl]
      nlinarith [mul_nonneg (sub_nonneg.2 hq.le) hplus.le]
    exact he.trans_lt (hmid ⟨le_rfl,by dsimp [a]; linarith [ha.2]⟩ hp.1.ne)
  rcases lt_or_ge (1-a) q with hq' | hq'
  · have he : spectrumProfile R q + q * binaryLog z ≤
        spectrumProfile R (1-a) + (1-a) * binaryLog z := by
      rw [spectrumProfile_eq_right hR hq'.le, spectrumProfile_eq_right hR le_rfl]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq'.le) hminus.le]
    exact he.trans_lt (hmid ⟨by dsimp [a]; linarith [ha.2],le_rfl⟩
      (show 1-a ≠ p by dsimp [a]; linarith [ha.2,hp.2]))
  · exact hmid ⟨hq,hq'⟩ hne

theorem central_tilt_concentrates {R p : ℝ} (hR : R ∈ Ioo 0 1)
    (hp : p ∈ Ioo (contactWeight R) (1/2)) {u : ℕ → ℝ}
    (hu : ∀ᶠ m in atTop, u m ∈ Icc 0 1)
    (hnear : ∀ ε > 0, ∀ᶠ m in atTop,
      spectrumProfile R p + p * binaryLog (p/(1-p)) - ε ≤
        spectrumProfile R (u m) + u m * binaryLog (p/(1-p))) :
    Tendsto u atTop (𝓝 p) := by
  let g := fun x => spectrumProfile R x + x * binaryLog (p/(1-p))
  have hg : Continuous g := (spectrumProfile_continuous R).add (continuous_id.mul continuous_const)
  apply Metric.tendsto_nhds.2
  intro δ hδ
  let K := Icc (0:ℝ) 1 ∩ (Metric.ball p δ)ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl
  rcases K.eq_empty_or_nonempty with he | hne
  · filter_upwards [hu] with m hm
    by_contra! h
    have hk : u m ∈ K := ⟨hm,by simpa [Metric.mem_ball] using h⟩
    rw [he] at hk
    exact hk
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hne hg.continuousOn
  have hbp : b ≠ p := by
    intro h
    exact hb.2 (by rw [h]; exact Metric.mem_ball_self hδ)
  have hgap : 0 < g p - g b := sub_pos.2 (central_tilt_strict_peak hR hp hbp)
  filter_upwards [hu, hnear ((g p - g b)/2) (half_pos hgap)] with m hm hnm
  by_contra! h
  have hk : u m ∈ K := ⟨hm,by simpa [Metric.mem_ball] using h⟩
  have hm' := hmax hk
  change g (u m) ≤ g b at hm'
  change g p - (g p - g b)/2 ≤ g (u m) at hnm
  linarith

open Lean in
run_cmd do
  for name in #[``central_tilt_strict_peak, ``central_tilt_concentrates] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
