import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmCumulative

/-! Counting words in the annuli used by the exact-weight reserve construction. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

private theorem spectrumProfile_strictMonoOn_lower_half {R : ℝ} (hR : R ∈ Ioo 0 1) :
    StrictMonoOn (spectrumProfile R) (Icc 0 (1/2)) := by
  intro q _ p hp hqp
  let a := contactWeight R
  have ha : a ∈ Ioo (0:ℝ) (1/2) := contactWeight_range hR
  have hs : 0 < lowerSpectrumSlope R := by
    unfold lowerSpectrumSlope binaryLog
    exact neg_pos.2 (div_neg_of_neg_of_pos
      (Real.log_neg (criticalTilt_range hR).1 (criticalTilt_range hR).2)
      (Real.log_pos (by norm_num)))
  have hleft {u v : ℝ} (huv : u < v) (hv : v ≤ a) :
      spectrumProfile R u < spectrumProfile R v := by
    rw [spectrumProfile_eq_left hR (huv.le.trans hv), spectrumProfile_eq_left hR hv]
    exact mul_lt_mul_of_pos_left huv hs
  have hmid {u v : ℝ} (hu : a ≤ u) (hv : v ≤ 1/2) (huv : u < v) :
      spectrumProfile R u < spectrumProfile R v := by
    have hv' : v ≤ 1-a := by linarith [ha.2]
    rw [spectrumProfile_eq_mid ⟨hu,huv.le.trans hv'⟩,
      spectrumProfile_eq_mid ⟨hu.trans huv.le,hv'⟩]
    have hv₁ : v ≤ (2:ℝ)⁻¹ := hv.trans (by norm_num)
    have hu₀ := ha.1.le.trans hu
    have h := Real.binEntropy_strictMonoOn
      ⟨hu₀,huv.le.trans hv₁⟩ ⟨hu₀.trans huv.le,hv₁⟩ huv
    linarith [div_lt_div_of_pos_right h (Real.log_pos (by norm_num : (1:ℝ)<2))]
  by_cases hpa : p ≤ a
  · exact hleft hqp hpa
  by_cases haq : a ≤ q
  · exact hmid haq hp.2 hqp
  · exact (hleft (lt_of_not_ge haq) le_rfl).trans (hmid le_rfl hp.2 (lt_of_not_ge hpa))

private theorem binaryLog_half {s : ℝ} (hs : 0 < s) : binaryLog (s/2) = binaryLog s - 1 := by
  unfold binaryLog
  rw [Real.log_div hs.ne' (by norm_num), sub_div,
    div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- The count between two fixed positive radii has the exponent of the
outer ball, as required on the main blocks of the exact-weight construction. -/
theorem reedMuller_annular_count_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r : ℕ → ℕ} {R x y : ℝ} (hR : R ∈ Ioo 0 1)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1/2) :
    Tendsto (fun m => binaryLog (↑(rmLowWeightCount m (r m) ⌊y*(2:ℝ)^m⌋₊ -
      rmLowWeightCount m (r m) ⌊x*(2:ℝ)^m⌋₊ : ℕ) : ℝ) / (2:ℝ)^m)
      atTop (𝓝 (spectrumProfile R y)) := by
  let N (m : ℕ) := (2:ℝ)^m
  let A (m : ℕ) := rmLowWeightCount m (r m) ⌊y*N m⌋₊
  let B (m : ℕ) := rmLowWeightCount m (r m) ⌊x*N m⌋₊
  let G (m : ℕ) := binaryLog (A m)/N m
  let H (m : ℕ) := binaryLog (B m)/N m
  let δ := (spectrumProfile R y - spectrumProfile R x)/2
  have hstrict : spectrumProfile R x < spectrumProfile R y :=
    spectrumProfile_strictMonoOn_lower_half hR ⟨hx.le,hxy.le.trans hy⟩
      ⟨(hx.trans hxy).le,hy⟩ hxy
  have hδ : 0 < δ := half_pos (sub_pos.2 hstrict)
  have hgap : δ < spectrumProfile R y - spectrumProfile R x := half_lt_self (sub_pos.2 hstrict)
  have hG : Tendsto G atTop (𝓝 (spectrumProfile R y)) :=
    (reedMuller_full_cumulative_and_list_limit hQ2 hPublished hR hr ⟨hx.trans hxy,hy⟩).1
  have hH : Tendsto H atTop (𝓝 (spectrumProfile R x)) :=
    (reedMuller_full_cumulative_and_list_limit hQ2 hPublished hR hr ⟨hx,hxy.le.trans hy⟩).1
  have hN : Tendsto N atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hN₀ (m : ℕ) : 0 < N m := by dsimp [N]; positivity
  have hA₀ (m : ℕ) : 0 < (A m:ℝ) := by exact_mod_cast rmLowWeightCount_pos _ _ _
  have hB₀ (m : ℕ) : 0 < (B m:ℝ) := by exact_mod_cast rmLowWeightCount_pos _ _ _
  have hsize : ∀ᶠ m in atTop, (A m:ℝ)/2 ≤ (↑(A m-B m) : ℝ) := by
    filter_upwards [(hG.sub hH).eventually (eventually_gt_nhds hgap),hN.eventually_ge_atTop (1/δ)]
      with m hGH hNm
    have hmul : 1 ≤ N m * δ := (div_le_iff₀ hδ).1 hNm
    have hlog : 1 ≤ binaryLog (A m) - binaryLog (B m) := by
      have h : δ < G m - H m := hGH
      dsimp only [G,H] at h
      rw [← sub_div] at h
      have hlt := (lt_div_iff₀ (hN₀ m)).1 h
      linarith
    have hhalf : (B m:ℝ) ≤ (A m:ℝ)/2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show binaryLog (B m) ≤ binaryLog ((A m:ℝ)/2) by
          linarith [binaryLog_half (hA₀ m)])
      simpa only [two_rpow_binaryLog (hB₀ m), two_rpow_binaryLog (half_pos (hA₀ m))] using h
    have hBA : B m ≤ A m := by exact_mod_cast (show (B m:ℝ) ≤ A m by linarith)
    rw [Nat.cast_sub hBA]
    linarith
  have hNzero : Tendsto (fun m => 1/N m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  have hlow : Tendsto (fun m => G m - 1/N m) atTop (𝓝 (spectrumProfile R y)) := by
    simpa only [sub_zero] using hG.sub hNzero
  change Tendsto (fun m => binaryLog (↑(A m-B m) : ℝ)/N m) atTop (𝓝 (spectrumProfile R y))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hG
  · filter_upwards [hsize] with m hm
    have h := binaryLog_mono (half_pos (hA₀ m)) hm
    rw [binaryLog_half (hA₀ m)] at h
    simpa only [G, sub_div] using div_le_div_of_nonneg_right h (hN₀ m).le
  · filter_upwards [hsize] with m hm
    apply div_le_div_of_nonneg_right _ (hN₀ m).le
    exact binaryLog_mono ((half_pos (hA₀ m)).trans_le hm)
      (by exact_mod_cast Nat.sub_le (A m) (B m))

/-- An annulus on each fixed-codimension prefix block retains the
limiting profile after shifting both the dimension and the order. -/
theorem reedMuller_prefix_annular_count_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r : ℕ → ℕ} {R x y : ℝ} (hR : R ∈ Ioo 0 1)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1/2) (t : ℕ) :
    Tendsto (fun m => binaryLog (↑(
      rmLowWeightCount (m-t) (r m-t) ⌊y*(2:ℝ)^(m-t)⌋₊ -
      rmLowWeightCount (m-t) (r m-t) ⌊x*(2:ℝ)^(m-t)⌋₊ : ℕ) : ℝ) / (2:ℝ)^(m-t))
      atTop (𝓝 (spectrumProfile R y)) := by
  have hadd : Tendsto (fun n : ℕ => n+t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hsub : Tendsto (fun m : ℕ => m-t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+t)] with m hm
    omega
  have hr' : Tendsto (fun n => binomialRate n (r (n+t)-t)) atTop (𝓝 R) := by
    have ht := (binomialRate_fixed_shifts_tendsto hr t t).comp hadd
    change Tendsto (fun n => binomialRate (n+t-t) (r (n+t)-t)) atTop (𝓝 R) at ht
    simpa only [Nat.add_sub_cancel] using ht
  have h := (reedMuller_annular_count_limit hQ2 hPublished hR hr' hx hxy hy).comp hsub
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with m hm
  simp only [Function.comp_apply,Nat.sub_add_cancel hm]

open Lean in
run_cmd do
  for name in #[``reedMuller_annular_count_limit, ``reedMuller_prefix_annular_count_limit] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
