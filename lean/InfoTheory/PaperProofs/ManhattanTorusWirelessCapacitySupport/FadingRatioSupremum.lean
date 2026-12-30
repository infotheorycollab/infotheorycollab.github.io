import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingRatioComparison

/-! The exact symbolic certificate for the fading envelope and its transfer to
the finite-side capacity ratio. The certificate supplies the pointwise bound,
with equality at `p = 1/9`. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open Set

private theorem envelope_pos {p : ℝ} (hp : 0 < p) :
    0 < fadingNoLsiEnvelope p := by
  refine lt_of_lt_of_le (show 0 < (1/2 : ℝ)*p by positivity) ?_
  exact (le_max_left _ _).trans (le_max_left _ _)

private theorem envelope_at_ninth :
    fadingUpperBound (1/9) / fadingNoLsiEnvelope (1/9) =
      (5655227667161737 : ℝ) / 2196172075676256 := by
  rw [((fadingNoLsiEnvelope_maximizer_intervals (p := 1/9)
    (by norm_num) (by norm_num)).2.1).2 (by norm_num)]
  norm_num [fadingUpperBound, fadingLeafProbability]

/-- The exact Sturm certificate is a pointwise premise, independently verified
by the accompanying rational-polynomial script. Equality at one interior
point identifies the true supremum of the envelope. -/
theorem fadingEnvelope_supremum
    (hSturm : ∀ p ∈ Ioo (0 : ℝ) 1, fadingUpperBound p / fadingNoLsiEnvelope p ≤
      (5655227667161737 : ℝ) / 2196172075676256) :
    sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) =
      (5655227667161737 : ℝ) / 2196172075676256 := by
  let values := (fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1
  have ninth : (1/9 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have peak_mem : (5655227667161737 : ℝ) / 2196172075676256 ∈ values :=
    ⟨1/9, ninth, envelope_at_ninth⟩
  have peak_upper : ∀ z ∈ values, z ≤ (5655227667161737 : ℝ) / 2196172075676256 := by
    rintro z ⟨p, hp, rfl⟩
    exact hSturm p hp
  exact le_antisymm (csSup_le ⟨_, peak_mem⟩ peak_upper) (le_csSup ⟨_, peak_upper⟩ peak_mem)

/-- If the actual denominator is at least a positive fraction of its
limiting envelope, both supremum bounds scale by the reciprocal fraction.
The periodic equality case specializes to the fraction one. -/
theorem fadingRatio_supremum_le (throughput baseline : ℝ → ℝ) {c : ℝ}
    (hc : 0 < c)
    (hthroughput : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ throughput p ∧ throughput p ≤ fadingUpperBound p)
    (hbaseline : ∀ p ∈ Ioo (0 : ℝ) 1, c * fadingNoLsiEnvelope p ≤ baseline p)
    (hSturm : ∀ p ∈ Ioo (0 : ℝ) 1, fadingUpperBound p / fadingNoLsiEnvelope p ≤
      (5655227667161737 : ℝ) / 2196172075676256) :
    sSup ((fun p => throughput p / baseline p) '' Ioo (0 : ℝ) 1) ≤
      c⁻¹ * sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) ∧
    c⁻¹ * sSup ((fun p => fadingUpperBound p / fadingNoLsiEnvelope p) '' Ioo (0 : ℝ) 1) <
      c⁻¹ * (257504 : ℝ) / 100000 := by
  rw [fadingEnvelope_supremum hSturm]
  constructor
  · apply csSup_le
    · exact ⟨_, 1/9, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro z ⟨p, hp, rfl⟩
      have he := envelope_pos hp.1
      obtain ⟨ht₀, ht⟩ := hthroughput p hp
      calc
        throughput p / baseline p ≤ throughput p / (c * fadingNoLsiEnvelope p) :=
          div_le_div_of_nonneg_left ht₀ (mul_pos hc he) (hbaseline p hp)
        _ ≤ fadingUpperBound p / (c * fadingNoLsiEnvelope p) :=
          div_le_div_of_nonneg_right ht (mul_pos hc he).le
        _ = c⁻¹ * (fadingUpperBound p / fadingNoLsiEnvelope p) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ c⁻¹ * ((5655227667161737 : ℝ) / 2196172075676256) :=
          mul_le_mul_of_nonneg_left (hSturm p hp) (inv_nonneg.mpr hc.le)
  · rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (by norm_num) (inv_pos.mpr hc)

open Lean Elab Command in
run_cmd do
  for n in [``fadingEnvelope_supremum, ``fadingRatio_supremum_le] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
