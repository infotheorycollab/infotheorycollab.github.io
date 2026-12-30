import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.ExcessAsymptotics

/-! The recovery threshold in the signal degree for a large number of communities. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q d : ℕ}

/-- Signal degrees `s > 0` at which weak recovery is possible at `a = b + q^{d-1} s`. -/
def recoverySet (d q : ℕ) (b : ℝ) : Set ℝ := {s | 0 < s ∧ WeakRecovery d q (withinDegree d q b s) b}

/-- The recovery threshold `s^*(d, q, b)`. -/
noncomputable def recoveryThreshold (d q : ℕ) (b : ℝ) : ℝ := sInf (recoverySet d q b)

theorem recoverySet_upward (hq : 0 < q) (hd : 2 ≤ d) {b s s' : ℝ} (hb : 0 ≤ b)
    (hs : s ∈ recoverySet d q b) (hss : s ≤ s') : s' ∈ recoverySet d q b := by
  have hp := (monoFrac_mem hq d).1
  refine ⟨hs.1.trans_le hss, weakRecovery_mono hd hb ?_ ?_ hs.2⟩
  · unfold withinDegree
    have : 0 < s / monoFrac q d := div_pos hs.1 hp
    linarith
  · unfold withinDegree
    have : s / monoFrac q d ≤ s' / monoFrac q d := div_le_div_of_nonneg_right hss hp.le
    linarith

theorem lt_of_mem_recoverySet (hC : PoissonHypertreeLimit d) (hq : 2 ≤ q) (hd : 2 ≤ d) {b s : ℝ}
    (hb : 0 ≤ b) (hs : s ∈ recoverySet d q b) : 1 / ((d - 1 : ℕ) : ℝ) < s := by
  have hq0 : 0 < q := by omega
  have hp := (monoFrac_mem hq0 d).1
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  by_contra h
  push Not at h
  refine not_weakRecovery_of_subcritical hC hq hd hb ?_ ?_ hs.2
  · unfold withinDegree
    have : 0 < s / monoFrac q d := div_pos hs.1 hp
    linarith
  · have h1 : monoFrac q d * (withinDegree d q b s - b) = s := signalDegree_withinDegree hq0 d b s
    rw [h1]
    calc _ ≤ ((d - 1 : ℕ) : ℝ) * (1 / ((d - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h hk.le
      _ = 1 := by field_simp

/-- For every `q ≥ 2` weak recovery is possible once the signal degree is large. -/
theorem recoverySet_nonempty (hq : 2 ≤ q) (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) :
    (recoverySet d q b).Nonempty := by
  have hq0 : 0 < q := by omega
  have hp := (monoFrac_mem hq0 d).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  have hlog2 := Real.log_two_gt_d9
  have hlogq : 0.69 < Real.log q := by
    have : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set s := (d * Real.log q + b * (5 / 4 + Real.log 4) + 1) / 0.4 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  refine ⟨s, hs0, weakRecovery_of_likelihoodRate hq hd ?_ hb ?_⟩
  · unfold withinDegree; positivity
  refine lt_of_lt_of_le ?_ (likelihoodRate_ge hq0 (by omega) hb hs0)
  have hc : 0 < b + s := by positivity
  have h1 := mul_binEntropy hb hs0
  have h2 : -(s * Real.log (s / (b + s))) ≤ b := by
    have h3 := Real.log_le_sub_one_of_pos (div_pos hc hs0)
    have h4 : Real.log (s / (b + s)) = -Real.log ((b + s) / s) := by
      rw [← Real.log_inv, inv_div]
    rw [h4, mul_neg, neg_neg]
    calc _ ≤ s * ((b + s) / s - 1) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = b := by field_simp; ring
  have h5 : -(b * Real.log (b / (b + s))) ≤ (b + s) / 4 - b + b * Real.log 4 := by
    have h3 := Real.log_le_sub_one_of_pos (show 0 < (b + s) / b / 4 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h3
    have h4 : Real.log (b / (b + s)) = -Real.log ((b + s) / b) := by rw [← Real.log_inv, inv_div]
    rw [h4, mul_neg, neg_neg]
    calc _ ≤ b * ((b + s) / b / 4 - 1 + Real.log 4) := mul_le_mul_of_nonneg_left (by linarith) hb.le
      _ = _ := by field_simp
  have h6 : ((d - 1 : ℕ) : ℝ) * s / d * Real.log q - (b + s) / d *
      Real.binEntropy (s / (b + s)) = (((d - 1 : ℕ) : ℝ) * s * Real.log q - (b + s) *
        Real.binEntropy (s / (b + s))) / d := by ring
  rw [h6, lt_div_iff₀ hd', h1]
  have h7 : s * 0.69 ≤ ((d - 1 : ℕ) : ℝ) * s * Real.log q := by
    have h8 : s * 0.69 ≤ s * Real.log q := mul_le_mul_of_nonneg_left hlogq.le hs0.le
    have h9 : 1 * (s * Real.log q) ≤ ((d - 1 : ℕ) : ℝ) * (s * Real.log q) :=
      mul_le_mul_of_nonneg_right hk (mul_nonneg hs0.le (by linarith))
    linarith
  have h10 : s * 0.4 = d * Real.log q + b * (5 / 4 + Real.log 4) + 1 := by rw [hs]; field_simp
  linarith

/-- The constant `C_{d,b}` of the upper bound. -/
noncomputable def thresholdConst (d : ℕ) (b : ℝ) : ℝ :=
  (3 * (b + 1 / ((d - 1 : ℕ) : ℝ)) / (2 * d * ((d - 1 : ℕ) : ℝ)) *
    Real.binEntropy (1 / (((d - 1 : ℕ) : ℝ) * b + 1))) ^ (1 / 3 : ℝ)

/-- Recovery slightly above the percolation boundary when `q` is large. -/
theorem mem_recoverySet_large_q (hC : PoissonHypertreeLimit d) (hd : 2 ≤ d) {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, 1 / ((d - 1 : ℕ) : ℝ) + (thresholdConst d b + η) / Real.log q ^ (1 / 3 : ℝ) ∈
      recoverySet d q b := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hasym := percolationExcess_asymptotic hd
  set k : ℝ := ((d - 1 : ℕ) : ℝ) with hkdef
  have hθ1 : 1 / (k * b + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [mul_pos hk hb]
  have hh : 0 ≤ Real.binEntropy (1 / (k * b + 1)) :=
    Real.binEntropy_nonneg (by positivity) hθ1.le
  set X := 3 * (b + 1 / k) / (2 * d * k) * Real.binEntropy (1 / (k * b + 1)) with hX
  have hX0 : 0 ≤ X := by positivity
  set C := thresholdConst d b with hCdef
  have hC0 : 0 ≤ C := Real.rpow_nonneg hX0 _
  have hC3 : C ^ 3 = X := by
    have : C = X ^ (1 / 3 : ℝ) := rfl
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hX0]; norm_num
  have hlog : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun q : ℕ => Real.log q ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  let e (q : ℕ) : ℝ := k * (C + η) / Real.log q ^ (1 / 3 : ℝ)
  have he0 : ∀ᶠ q : ℕ in atTop, 0 < e q := by
    filter_upwards [hroot.eventually_gt_atTop 0] with q hq
    simp only [e]; positivity
  have he : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hroot, he0⟩
  have hexc := (hasym.comp he).mul_const (k ^ 3 * (C + η) ^ 3)
  let s (q : ℕ) : ℝ := (1 + e q) / k
  have hs : Tendsto s atTop (𝓝 (1 / k)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add (he.mono_right nhdsWithin_le_nhds)).div_const k
    simpa using this
  have hcost : Tendsto (fun q => (b + s q) / d * Real.binEntropy (s q / (b + s q))) atTop
      (𝓝 ((b + 1 / k) / d * Real.binEntropy (1 / k / (b + 1 / k)))) := by
    have h1 := (tendsto_const_nhds (x := b)).add hs
    have hne : b + 1 / k ≠ 0 := by positivity
    exact (h1.div_const (d : ℝ)).mul
      ((Real.binEntropy_continuous.tendsto _).comp (hs.div h1 hne))
  have hlt : (b + 1 / k) / d * Real.binEntropy (1 / k / (b + 1 / k)) <
      2 / (3 * k ^ 2) * (k ^ 3 * (C + η) ^ 3) := by
    have h1 : 1 / k / (b + 1 / k) = 1 / (k * b + 1) := by field_simp
    have h2 : (b + 1 / k) / d * Real.binEntropy (1 / (k * b + 1)) = 2 / (3 * k ^ 2) * (k ^ 3 * C ^ 3) := by
      rw [hC3, hX]; field_simp
    rw [h1, h2]
    have h3 : C ^ 3 < (C + η) ^ 3 := pow_lt_pow_left₀ (by linarith) hC0 (by norm_num)
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 (by positivity)) (by positivity)
  obtain ⟨M, hM1, hM2⟩ := exists_between hlt
  filter_upwards [hcost.eventually_lt_const hM1, hexc.eventually_const_lt hM2, he0,
    hlog.eventually_gt_atTop 0, eventually_ge_atTop 2] with q h1 h2 h3 h4 h5
  have hs0 : 0 < s q := by simp only [s]; positivity
  have hsq : 1 / k + (C + η) / Real.log q ^ (1 / 3 : ℝ) = s q := by
    simp only [s, e]; field_simp
  rw [hsq]
  refine ⟨hs0, weakRecovery_of_excess hC h5 hd hb hs0 (h1.trans (h2.trans_le (le_of_eq ?_)))⟩
  simp only [Function.comp_apply]
  have hr0 : 0 < Real.log q ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h4 _
  have hr3 : (Real.log q ^ (1 / 3 : ℝ)) ^ 3 = Real.log q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4.le]; norm_num
  have he3 : k ^ 3 * (C + η) ^ 3 = e q ^ 3 * Real.log q := by
    simp only [e]
    rw [div_pow, hr3]; field_simp
  rw [he3]
  change percolationExcess d (s q) / e q ^ 3 * _ = _
  field_simp

/-- **Large-`q` recovery threshold.** -/
theorem recoveryThreshold_bounds (hC : PoissonHypertreeLimit d) (hd : 2 ≤ d) {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) :
    (∀ q : ℕ, 2 ≤ q → 1 / ((d - 1 : ℕ) : ℝ) ≤ recoveryThreshold d q b) ∧
    ∀ᶠ q : ℕ in atTop, recoveryThreshold d q b ≤
      1 / ((d - 1 : ℕ) : ℝ) + (thresholdConst d b + η) / Real.log q ^ (1 / 3 : ℝ) := by
  refine ⟨fun q hq => le_csInf (recoverySet_nonempty hq hd hb) fun s hs =>
    (lt_of_mem_recoverySet hC hq hd hb.le hs).le, ?_⟩
  filter_upwards [mem_recoverySet_large_q hC hd hb hη] with q hq
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ hq

/-- **Recovery below the Kesten--Stigum bound for many communities.** At every fixed signal degree
`s > 1/(d-1)` and every `b > (d-1) s² - s` the ratio is below one and weak recovery holds for all
large `q`. -/
theorem weakRecovery_subKS_large_q (hC : PoissonHypertreeLimit d) (hd : 2 ≤ d) {b s : ℝ}
    (hs : 1 / ((d - 1 : ℕ) : ℝ) < s) (hb : ((d - 1 : ℕ) : ℝ) * s ^ 2 - s < b) :
    ∀ᶠ q : ℕ in atTop, ksRatio d q (withinDegree d q b s) b < 1 ∧
      WeakRecovery d q (withinDegree d q b s) b := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have h1 : 1 < ((d - 1 : ℕ) : ℝ) * s := by rwa [div_lt_iff₀ hk, mul_comm] at hs
  have hb0 : 0 < b := by nlinarith
  have hlog : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun q : ℕ => Real.log q ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  have hlim : Tendsto (fun q : ℕ => 1 / ((d - 1 : ℕ) : ℝ) +
      (thresholdConst d b + 1) / Real.log q ^ (1 / 3 : ℝ)) atTop (𝓝 (1 / ((d - 1 : ℕ) : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hroot)
  rw [add_zero] at hlim
  filter_upwards [mem_recoverySet_large_q hC hd hb0 one_pos, hlim.eventually_lt_const hs,
    eventually_ge_atTop 2] with q h2 h3 h4
  refine ⟨?_, (recoverySet_upward (by omega) hd hb0.le h2 h3.le).2⟩
  rw [ksRatio_withinDegree (by omega), div_lt_one (by linarith)]
  linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
