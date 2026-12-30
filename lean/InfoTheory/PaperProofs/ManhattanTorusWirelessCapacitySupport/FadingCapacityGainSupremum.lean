import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityBounds
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIFullEnvelope
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIRelativeSeam
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingRatioSupremum
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingRatioNonmonotonic

/-! Supremum bounds for the ratio of the actual finite-torus capacities. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open Set

variable {m : ℕ} [NeZero m]

private theorem capacityGain_supremum_of_baseline (hm : 6 ≤ m) {c : ℝ} (hc : 0 < c)
    (hbaseline : ∀ p ∈ Ioo (0 : ℝ) 1, c * fadingNoLsiEnvelope p ≤
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m)
    (hSturm : ∀ p ∈ Ioo (0 : ℝ) 1, fadingUpperBound p / fadingNoLsiEnvelope p ≤
      (5655227667161737 : ℝ) / 2196172075676256) :
    sSup ((fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p /
      fadingNoLsiUniformCapacity m p) '' Ioo (0 : ℝ) 1) ≤
      c⁻¹ * sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) ∧
    c⁻¹ * sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) <
      c⁻¹ * (257504 : ℝ) / 100000 := by
  have hd := (fadingMeanDistance_pos (show 3 ≤ m by omega)).ne'
  let throughput := fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m
  have hnum : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ throughput p ∧ throughput p ≤ fadingUpperBound p := by
    intro p hp
    refine ⟨?_, fadingLSI_upper hm hp.1.le hp.2.le⟩
    dsimp only [throughput]
    rw [fadingLSIUniformCapacity_eq_expected (show 3 ≤ m by omega) _ hp.1.le hp.2.le]
    unfold fadingExpectedMatching fadingExpectation
    exact div_nonneg (Finset.sum_nonneg fun ω _ =>
      mul_nonneg (fadingBondMass_nonneg hp.1.le hp.2.le ω) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h := fadingRatio_supremum_le throughput
    (fun p => fadingNoLsiUniformCapacity m p * twoHopMeanDistance m) hc hnum hbaseline hSturm
  simpa only [throughput, mul_div_mul_right _ _ hd] using h

/-- The four star periods fit without a seam when the side is a multiple of sixty. -/
theorem fadingCapacityGain_supremum_periodic (hm : 6 ≤ m) (hperiod : 60 ∣ m)
    (hSturm : ∀ p ∈ Ioo (0 : ℝ) 1, fadingUpperBound p / fadingNoLsiEnvelope p ≤
      (5655227667161737 : ℝ) / 2196172075676256) :
    sSup ((fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p /
      fadingNoLsiUniformCapacity m p) '' Ioo (0 : ℝ) 1) ≤
      sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) ∧
    sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) <
      (257504 : ℝ) / 100000 := by
  have hb : ∀ p ∈ Ioo (0 : ℝ) 1, 1 * fadingNoLsiEnvelope p ≤
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m := by
    intro p hp
    rw [one_mul, fadingNoLsiUniformCapacity_transport_eq_of_sixty_dvd
      (show 3 ≤ m by omega) hperiod hp.1 hp.2]
  simpa only [inv_one, one_mul] using capacityGain_supremum_of_baseline hm zero_lt_one hb hSturm

/-- At other side lengths the reciprocal of the one-cell seam factor multiplies
both upper bounds. -/
theorem fadingCapacityGain_supremum_finiteSide (hm : 6 ≤ m)
    (hSturm : ∀ p ∈ Ioo (0 : ℝ) 1, fadingUpperBound p / fadingNoLsiEnvelope p ≤
      (5655227667161737 : ℝ) / 2196172075676256) :
    sSup ((fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p /
      fadingNoLsiUniformCapacity m p) '' Ioo (0 : ℝ) 1) ≤
      ((m : ℝ)^2 / (((m : ℝ)-1)*((m : ℝ)-2))) *
        sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) ∧
    ((m : ℝ)^2 / (((m : ℝ)-1)*((m : ℝ)-2))) *
      sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) <
      ((m : ℝ)^2 / (((m : ℝ)-1)*((m : ℝ)-2))) * ((257504 : ℝ) / 100000) := by
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ)-1 := by linarith
  have hm2 : 0 < (m : ℝ)-2 := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hc : 0 < compassSeamFactor m := by
    rw [compassSeamFactor_real (show 2 ≤ m by omega)]
    positivity
  have h := capacityGain_supremum_of_baseline hm hc (fun p hp =>
    (fadingNoLsiUniformCapacity_transport_full_bracket (show 3 ≤ m by omega) hp.1 hp.2).1) hSturm
  rw [compassSeamFactor_real (show 2 ≤ m by omega), inv_div] at h
  simpa only [mul_div_assoc] using h

/-- The exact benchmark at one sixteenth is a lower bound on the supremum
for every side length at least five. The elementary bound of two active
links per unit of link probability also covers the side of length five. -/
theorem fadingCapacityGain_supremum_lower (hm : 5 ≤ m) :
    fadingLeafSquareBound (1/16) / fadingNoLsiEnvelope (1/16) ≤
      sSup ((fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p /
        fadingNoLsiUniformCapacity m p) '' Ioo (0 : ℝ) 1) := by
  let g := fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p
  let b := fun p => fadingNoLsiUniformCapacity m p
  let d := twoHopMeanDistance m
  let c := compassSeamFactor m
  have hm₃ : 3 ≤ m := by omega
  have hd : d ≠ 0 := (fadingMeanDistance_pos hm₃).ne'
  have hc : 0 < c := by
    change 0 < compassSeamFactor m
    rw [compassSeamFactor_real (show 2 ≤ m by omega)]
    have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
  have hbounded : BddAbove ((fun p => g p / b p) '' Ioo (0 : ℝ) 1) := by
    refine ⟨4/c, ?_⟩
    rintro z ⟨p, hp, rfl⟩
    have hhalf : p/2 ≤ fadingNoLsiEnvelope p := by
      rw [show p/2 = (1/2 : ℝ)*p by ring]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hlo : c * (p/2) ≤ b p * d :=
      (mul_le_mul_of_nonneg_left hhalf hc.le).trans
        (fadingNoLsiUniformCapacity_transport_full_bracket hm₃ hp.1 hp.2).1
    have hpos : 0 < c * (p/2) := mul_pos hc (half_pos hp.1)
    calc
      g p / b p = (g p * d) / (b p * d) := (mul_div_mul_right _ _ hd).symm
      _ ≤ (2 * p) / (b p * d) :=
        div_le_div_of_nonneg_right (fadingLSI_transport_le_two_p hm hp.1.le hp.2.le)
          (hpos.trans_le hlo).le
      _ ≤ (2 * p) / (c * (p/2)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hp.1.le) hpos hlo
      _ = 4/c := by
        field_simp [hc.ne', hp.1.ne']
        ring
  refine (fadingCapacityGain_at_sixteenth_ge hm).trans (le_csSup hbounded ?_)
  exact ⟨1/16, ⟨by norm_num, by norm_num⟩, rfl⟩

open Lean Elab Command in
run_cmd do
  for n in [``fadingCapacityGain_supremum_periodic, ``fadingCapacityGain_supremum_finiteSide,
      ``fadingCapacityGain_supremum_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
