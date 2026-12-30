import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionRate

/-! Full-range partition-function limit for the doubly transitive family. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology
open CssStabilizerGvBarriers

private theorem dual_tilt_subcritical {R z : ℝ} (hR : R ∈ Ioo 0 1)
    (hz : z ∈ Ioo (criticalTilt R) 1) : cssT z ∈ Ioo 0 (criticalTilt (1-R)) := by
  have hzc := (criticalTilt_range hR).1.trans hz.1
  have hpos : 0 < 1+z := by positivity
  refine ⟨div_pos (sub_pos.mpr hz.2) hpos, ?_⟩
  have he : 1 + cssT z = 2/(1+z) := by unfold cssT; field_simp <;> ring
  have hlim : (2:ℝ)^(1-R) < 1+z := by
    have hz' := hz.1
    change (2:ℝ)^(1-R)-1 < z at hz'
    linarith
  have hdiv := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<2)
    hpos (by positivity : (0:ℝ)<2^(1-R))).mpr hlim
  have hid : (2:ℝ) / 2^(1-R) = 2^R := by
    calc
      _ = (2:ℝ)^(1-(1-R)) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub (by norm_num : (0:ℝ)<2) 1 (1-R)).symm
      _ = _ := by rw [show 1-(1-R) = R by ring]
  rw [hid, ← he] at hdiv
  unfold criticalTilt
  rw [show 1-(1-R) = R by ring]
  linarith

private theorem freeEnergy_positive {R z : ℝ} (hR : R ∈ Ioo 0 1)
    (hz : criticalTilt R < z) : 0 < R-1+binaryLog (1+z) := by
  have hlog : (1-R) < binaryLog (1+z) := by
    rw [← binaryLog_one_add_criticalTilt R]
    apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
    exact Real.log_lt_log (by linarith [(criticalTilt_range hR).1]) (by linarith)
  linarith

private theorem freeEnergy_nonpos {R z : ℝ} (hz : 0 ≤ z)
    (hz' : z ≤ criticalTilt R) : R-1+binaryLog (1+z) ≤ 0 := by
  have hlog := binaryLog_mono (show 0 < 1+z by positivity)
    (show 1+z ≤ 1+criticalTilt R by linarith)
  rw [binaryLog_one_add_criticalTilt R] at hlog
  linarith

theorem partition_limit_of_subcritical {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)}
    {R : ℝ} (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hrate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hsmall : ∀ z ∈ Ioo 0 (criticalTilt R),
      Tendsto (fun m => normalizedLogPartition (C m) z) atTop (𝓝 0))
    (hdual : ∀ z ∈ Ioo 0 (criticalTilt (1-R)),
      Tendsto (fun m => normalizedLogPartition (bitDual (C m)) z) atTop (𝓝 0))
    {z : ℝ} (hz : z ∈ Ioc 0 1) :
    Tendsto (fun m => normalizedLogPartition (C m) z) atTop (𝓝 (limitingFreeEnergy R z)) := by
  have hlarge (z' : ℝ) (hz' : z' ∈ Ioo (criticalTilt R) 1) :
      Tendsto (fun m => normalizedLogPartition (C m) z') atTop
        (𝓝 (R-1+binaryLog (1+z'))) := by
    have h := (((hrate.sub_const 1).add_const (binaryLog (1+z'))).add
      (hdual _ (dual_tilt_subcritical hR hz')))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    exact (normalized_macwilliams hm (C m) ((criticalTilt_range hR).1.trans hz'.1) hz'.2.le).symm
  rcases lt_trichotomy z (criticalTilt R) with hzlt | hze | hzgt
  · rw [limitingFreeEnergy, max_eq_left (freeEnergy_nonpos hz.1.le hzlt.le)]
    exact hsmall z ⟨hz.1,hzlt⟩
  · subst z
    rw [limitingFreeEnergy, binaryLog_one_add_criticalTilt, show R-1+(1-R) = 0 by ring, max_self]
    have hc := criticalTilt_range hR
    apply Metric.tendsto_nhds.2
    intro ε hε
    let u := min ((2:ℝ)^(1-R+ε/2)-1) ((1+criticalTilt R)/2)
    have hu : u ∈ Ioo (criticalTilt R) 1 := by
      constructor
      · apply lt_min
        · unfold criticalTilt
          linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
            (show 1-R < 1-R+ε/2 by linarith)]
        · linarith [hc.2]
      · exact (min_le_right _ _).trans_lt (by linarith [hc.2])
    have hcont : R-1 + binaryLog (1+u) < ε := by
      have huMax : u ≤ (2:ℝ)^(1-R+ε/2)-1 := min_le_left _ _
      have hmono := binaryLog_mono (show 0 < 1+u by linarith [hc.1,hu.1])
        (show 1+u ≤ 1+((2:ℝ)^(1-R+ε/2)-1) by linarith)
      rw [show 1 + ((2:ℝ)^(1-R+ε/2)-1) = (2:ℝ)^(1-R+ε/2) by ring,
        binaryLog_rpow_two] at hmono
      linarith
    filter_upwards [(hlarge u hu).eventually (eventually_lt_nhds hcont)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (normalized_partition_nonneg _ hc.1.le)]
    exact (normalized_partition_mono _ hc.1.le hu.1.le).trans_lt hm
  · rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · have hlog : binaryLog (1+1) = 1 := by
        norm_num [binaryLog, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
      rw [limitingFreeEnergy, hlog, show R-1+1 = R by ring, max_eq_right hR.1.le]
      simpa only [partition_at_one] using hrate
    · rw [limitingFreeEnergy, max_eq_right (freeEnergy_positive hR hzgt).le]
      exact hlarge z ⟨hzgt,hlt⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``partition_limit_of_subcritical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
