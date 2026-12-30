import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.UniformSpectrum
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionLimit
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The piecewise spectrum exponent and the tilt attaining its value. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Set

noncomputable def contactWeight (R : ℝ) : ℝ := 1 - (2:ℝ)^(R-1)

noncomputable def clippedWeight (R x : ℝ) : ℝ :=
  max (contactWeight R) (min (1-contactWeight R) x)

noncomputable def spectrumProfile (R x : ℝ) : ℝ :=
  Real.binEntropy (clippedWeight R x) / Real.log 2 + R-1
    + lowerSpectrumSlope R * (min (1-contactWeight R) x - max (contactWeight R) x)

noncomputable def profileTilt (R x : ℝ) : ℝ :=
  clippedWeight R x / (1-clippedWeight R x)

theorem spectrumProfile_continuous (R : ℝ) : Continuous (spectrumProfile R) := by
  unfold spectrumProfile clippedWeight
  fun_prop

theorem contactWeight_eq (R : ℝ) : contactWeight R = criticalTilt R / (1+criticalTilt R) := by
  have h : (2:ℝ)^(R-1) * (2:ℝ)^(1-R) = 1 := by
    rw [← Real.rpow_add (by norm_num), show R-1+(1-R) = 0 by ring, Real.rpow_zero]
  unfold contactWeight criticalTilt
  rw [show 1 + ((2:ℝ)^(1-R) - 1) = (2:ℝ)^(1-R) by ring]
  apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))).2
  linarith

theorem contactWeight_range {R : ℝ} (hR : R ∈ Ioo 0 1) : contactWeight R ∈ Ioo 0 (1/2) := by
  have hz := criticalTilt_range hR
  have hpos : 0 < 1 + criticalTilt R := by linarith [hz.1]
  rw [contactWeight_eq]
  exact ⟨div_pos hz.1 hpos, (div_lt_iff₀ hpos).2 (by linarith [hz.2])⟩

theorem contact_tilt {R : ℝ} (hR : R ∈ Ioo 0 1) :
    contactWeight R / (1-contactWeight R) = criticalTilt R := by
  have hd : (1 - contactWeight R) ≠ 0 := by linarith [(contactWeight_range hR).2]
  apply (div_eq_iff hd).2
  rw [contactWeight_eq]
  field_simp [show 1 + criticalTilt R ≠ 0 by linarith [(criticalTilt_range hR).1]]
  <;> ring

theorem complement_contact_tilt {R : ℝ} (hR : R ∈ Ioo 0 1) :
    (1-contactWeight R) / (1-(1-contactWeight R)) = (criticalTilt R)⁻¹ := by
  have ha := (contactWeight_range hR).1
  have ha' : 0 < 1-contactWeight R := by linarith [(contactWeight_range hR).2]
  rw [← contact_tilt hR, inv_div]
  congr 1
  ring

theorem clippedWeight_bounds {R : ℝ} (hR : R ∈ Ioo 0 1) (x : ℝ) :
    clippedWeight R x ∈ Icc (contactWeight R) (1-contactWeight R) := by
  exact ⟨le_max_left _ _, max_le (by linarith [(contactWeight_range hR).2]) (min_le_left _ _)⟩

private theorem odds_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    x / (1-x) ≤ y / (1-y) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem profileTilt_bounds {R : ℝ} (hR : R ∈ Ioo 0 1) (x : ℝ) :
    profileTilt R x ∈ Icc (criticalTilt R) ((criticalTilt R)⁻¹) := by
  have ha := (contactWeight_range hR).1
  have hq := clippedWeight_bounds hR x
  constructor
  · rw [← contact_tilt hR]
    exact odds_mono hq.1 (by linarith [hq.2])
  · rw [← complement_contact_tilt hR]
    exact odds_mono hq.2 (by linarith)

theorem profileTilt_le_one {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ≤ 1/2) :
    profileTilt R x ≤ 1 := by
  have hq : clippedWeight R x ≤ 1/2 :=
    max_le (contactWeight_range hR).2.le ((min_le_right _ _).trans hx)
  exact (div_le_one (by linarith : 0 < 1-clippedWeight R x)).2 (by linarith)

theorem entropy_tilt_identity {q : ℝ} (hq : q ∈ Ioo 0 1) :
    binaryLog (1 + q/(1-q)) - q * binaryLog (q/(1-q)) = Real.binEntropy q / Real.log 2 := by
  have hp : 0 < 1-q := sub_pos.2 hq.2
  have he : 1 + q/(1-q) = 1/(1-q) := by field_simp [hp.ne'] <;> ring
  unfold binaryLog Real.binEntropy
  rw [he, one_div, Real.log_div hq.1.ne' hp.ne']
  simp only [Real.log_inv]
  ring

theorem contact_entropy_identity {R : ℝ} (hR : R ∈ Ioo 0 1) :
    Real.binEntropy (contactWeight R) / Real.log 2 + R-1 =
      contactWeight R * lowerSpectrumSlope R := by
  have ha := contactWeight_range hR
  have he := entropy_tilt_identity (show contactWeight R ∈ Ioo (0:ℝ) 1 from
    ⟨ha.1, ha.2.trans (by norm_num)⟩)
  rw [contact_tilt hR, binaryLog_one_add_criticalTilt] at he
  unfold lowerSpectrumSlope
  linarith

theorem spectrumProfile_eq_left {R x : ℝ} (hR : R ∈ Ioo 0 1)
    (hx : x ≤ contactWeight R) : spectrumProfile R x = lowerSpectrumSlope R * x := by
  have hab : contactWeight R ≤ 1-contactWeight R := by linarith [(contactWeight_range hR).2]
  unfold spectrumProfile clippedWeight
  rw [min_eq_right (hx.trans hab), max_eq_left hx, contact_entropy_identity hR]
  ring

theorem spectrumProfile_eq_mid {R x : ℝ}
    (hx : x ∈ Icc (contactWeight R) (1-contactWeight R)) :
    spectrumProfile R x = Real.binEntropy x / Real.log 2 + R-1 := by
  unfold spectrumProfile clippedWeight
  rw [min_eq_right hx.2, max_eq_right hx.1, sub_self, mul_zero, add_zero]

theorem spectrumProfile_eq_right {R x : ℝ} (hR : R ∈ Ioo 0 1)
    (hx : 1-contactWeight R ≤ x) :
    spectrumProfile R x = lowerSpectrumSlope R * (1-x) := by
  have hab : contactWeight R ≤ 1-contactWeight R := by linarith [(contactWeight_range hR).2]
  unfold spectrumProfile clippedWeight
  rw [min_eq_left hx, max_eq_right hab, max_eq_right (hab.trans hx), Real.binEntropy_one_sub,
    contact_entropy_identity hR]
  ring

theorem profileTilt_attains {R : ℝ} (hR : R ∈ Ioo 0 1) (x : ℝ) :
    tiltAffine (limitingFreeEnergy R (profileTilt R x)) (profileTilt R x) x = spectrumProfile R x := by
  have ht := profileTilt_bounds hR x
  have hq := clippedWeight_bounds hR x
  have ha := contactWeight_range hR
  have hq' : clippedWeight R x ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.1.trans_le hq.1, hq.2.trans_lt (by linarith [ha.1])⟩
  have hlog := binaryLog_mono (x := 1+criticalTilt R)
    (by linarith [(criticalTilt_range hR).1])
    (show 1+criticalTilt R ≤ 1+profileTilt R x by linarith [ht.1])
  rw [binaryLog_one_add_criticalTilt] at hlog
  have hm : 0 ≤ R-1 + binaryLog (1+profileTilt R x) := by linarith
  rw [tiltAffine, limitingFreeEnergy, max_eq_right hm]
  have he := entropy_tilt_identity hq'
  change binaryLog (1 + profileTilt R x) - clippedWeight R x * binaryLog (profileTilt R x) =
    Real.binEntropy (clippedWeight R x) / Real.log 2 at he
  have hmain : R-1 + binaryLog (1+profileTilt R x) - x * binaryLog (profileTilt R x) =
    Real.binEntropy (clippedWeight R x) / Real.log 2 + R-1 +
      (clippedWeight R x - x) * binaryLog (profileTilt R x) := by nlinarith [he]
  rw [hmain]
  unfold spectrumProfile
  congr 1
  have hab : contactWeight R ≤ 1-contactWeight R := by linarith [ha.2]
  by_cases hleft : x ≤ contactWeight R
  · simp only [clippedWeight, min_eq_right (hleft.trans hab), max_eq_left hleft]
    unfold profileTilt
    rw [show clippedWeight R x = contactWeight R by
      unfold clippedWeight; rw [min_eq_right (hleft.trans hab), max_eq_left hleft], contact_tilt hR]
    unfold lowerSpectrumSlope
    ring
  · by_cases hright : 1-contactWeight R ≤ x
    · have hqeq : clippedWeight R x = 1-contactWeight R := by
        unfold clippedWeight
        rw [min_eq_left hright, max_eq_right hab]
      have hlog' : binaryLog (profileTilt R x) = lowerSpectrumSlope R := by
        unfold profileTilt lowerSpectrumSlope binaryLog
        rw [hqeq, complement_contact_tilt hR, Real.log_inv, neg_div]
      rw [hqeq, hlog', min_eq_left hright, max_eq_right (hab.trans hright)]
      ring
    · have hqeq : clippedWeight R x = x := by
        unfold clippedWeight
        rw [min_eq_right (le_of_lt (lt_of_not_ge hright)), max_eq_right (le_of_lt (lt_of_not_ge hleft))]
      rw [hqeq, min_eq_right (le_of_lt (lt_of_not_ge hright)),
        max_eq_right (le_of_lt (lt_of_not_ge hleft)), sub_self, zero_mul, mul_zero]

open Lean in
run_cmd do
  for name in #[``spectrumProfile_continuous, ``contactWeight_eq, ``contactWeight_range,
      ``contact_tilt, ``complement_contact_tilt, ``clippedWeight_bounds, ``profileTilt_bounds,
      ``profileTilt_le_one, ``entropy_tilt_identity, ``contact_entropy_identity,
      ``spectrumProfile_eq_left, ``spectrumProfile_eq_mid, ``spectrumProfile_eq_right,
      ``profileTilt_attains] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
