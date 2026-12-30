import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingWeightScale

/-! Eventual upper bounds for the normalized maximal Reed–Muller list size. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set Asymptotics ReedMullerGeneralDmc
open scoped Topology Asymptotics

/-- The sublinear list bound holds eventually with every strict
upper bound for the outer-rate slope, also along diverging dimensions. -/
theorem reedMuller_shrinking_list_upper
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {d r w : ℕ → ℕ} {R c : ℝ} (hR : R ∈ Ioo 0 1)
    (hd : Tendsto d atTop atTop) (hr : Tendsto (fun i => binomialRate (d i) (r i)) atTop (𝓝 R))
    (hw : ∀ i, 0 < w i)
    (hscale : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c))
    {b : ℝ} (hb : lowerSpectrumSlope R < b) :
    ∀ᶠ i in atTop, sublinearListExponent (indexedReedMuller (d i) (r i)) (w i) < b := by
  let N (i : ℕ) := (2:ℕ)^(d i)
  let C (i : ℕ) := indexedReedMuller (d i) (r i)
  have hN : Tendsto N atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp hd
  have hRate : Tendsto (fun i => codeRate (C i)) atTop (𝓝 R) := by
    simpa only [C,indexedReedMuller_rate] using hr
  let t := (b + lowerSpectrumSlope R)/2
  let z := (2:ℝ)^(-t)
  have ht : lowerSpectrumSlope R < t := by dsimp [t]; linarith
  have hbT : t < b := by dsimp [t]; linarith
  have hcrit := criticalTilt_range hR
  have hz₀ : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hz : z < criticalTilt R := by
    rw [← two_rpow_binaryLog hcrit.1]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    unfold lowerSpectrumSlope at ht
    linarith
  let p := binaryLog (1+z)
  have hp : p ∈ Ioo (0:ℝ) (1-R) := by
    constructor
    · exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
    · rw [← binaryLog_one_add_criticalTilt R]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (by linarith) (show 1+z < 1+criticalTilt R by linarith))
        (Real.log_pos (by norm_num))
  have hzp : (2:ℝ)^p-1 = z := by
    rw [two_rpow_binaryLog (by linarith)]
    ring
  obtain ⟨δ,hδ,hdec⟩ := hPublished N C R hR hN hRate
    (fun i => indexedReedMuller_doublyTransitive (d i) (r i)) p hp
  have he := relative_radius_power_tendsto hN hw (log_radius_sublinear_of_sqrt_scale hd hscale) hδ
  filter_upwards [hdec,he.eventually (eventually_le_nhds (half_pos (sub_pos.2 hbT)))] with i hi hErr
  have hn : 0 < N i := by dsimp [N]; positivity
  have hpart := (normalized_partition_le_bitMap hQ2 hn (C i)
    (show p ∈ Icc (0:ℝ) 1 from ⟨hp.1.le,by linarith [hp.2,hR.1]⟩)).trans hi
  rw [hzp] at hpart
  have hlist := sublinear_list_le_partition hn (hw i) (C i) hz₀ (hz.trans hcrit.2).le
  have hmul := mul_le_mul_of_nonneg_left hpart (by positivity : (0:ℝ) ≤ (N i:ℝ)/w i)
  rw [show -binaryLog z = t by dsimp [z]; rw [binaryLog_rpow_two,neg_neg]] at hlist
  linarith

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reedMuller_shrinking_list_upper do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in shrinking list upper bound"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
