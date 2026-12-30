import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.RealizableSpectrum
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyPrimal

/-! # Transfer of the Delsarte energy bound to indexed codes -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

/-- The exact ceiling size at a smaller rate eventually fits inside the
half-mass normalization for indexed codes. The comparison keeps the case
where repeated words alone contribute energy at least one half. -/
theorem F_plus_le_of_smaller_rate_SD_limsup {z r R L : ℝ}
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hFeasible : ∀ᶠ n : ℕ in atTop, ∃ A, DelsarteFeasible n (Mn n R : ℝ) A)
    (hSDUpper : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n r : ℝ) z)))
    (hLim : FD_plus z r ≤ L) :
    F_plus z R ≤ max 0 L := by
  let u (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))
  let v (n : ℕ) := -(1 / (n : ℝ)) * log2 (SD n (Mn n r : ℝ) z)
  have hR : 0 < R := hr.trans hrR
  have hCompare : ∀ᶠ n : ℕ in atTop, u n ≤ max (1 / (n : ℝ)) (v n) := by
    filter_upwards [hFeasible, eventually_Mn_le_pruned_size hr hrR,
      eventually_gt_atTop (0 : ℕ)] with n hFeasible hSize hn
    obtain ⟨A, hA⟩ := hFeasible
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hMr : (2 : ℝ) ≤ Mn n r := by exact_mod_cast Mn_ge_two hn hr
    have hMR : (2 : ℝ) ≤ Mn n R := by exact_mod_cast Mn_ge_two hn hR
    have hSize' : (Mn n r : ℝ) ≤ (Mn n R : ℝ) / 2 := hSize.trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith))
    obtain ⟨B, hB, _, _⟩ := delsarteFeasible_mix_singleton hA
      (show 1 ≤ (Mn n R : ℝ) / 2 by linarith) (by linarith : (Mn n R : ℝ) / 2 ≤ Mn n R)
    obtain ⟨D, hD, _, _⟩ := delsarteFeasible_mix_singleton hA
      (show 1 ≤ (Mn n r : ℝ) by linarith) (by linarith : (Mn n r : ℝ) ≤ Mn n R)
    have hSD : 0 < SD n (Mn n r : ℝ) z := by
      apply lt_of_lt_of_le _ (SD_ge_mass_mul_pow hz0 hz1 ⟨D, hD⟩)
      exact div_pos (mul_pos (by linarith) (pow_pos hz0 _)) (by norm_num)
    have hMono := SD_mono_M hz0.le (show 1 ≤ (Mn n r : ℝ) by linarith) hSize' ⟨B, hB⟩
    obtain ⟨C, hC⟩ := SzStar_attained z n (Mn n R)
    have hFinite : min (1 / 2 : ℝ) (SD n (Mn n r : ℝ) z) ≤ SzStar z n (Mn n R) := by
      rw [hC]
      exact (min_le_min le_rfl hMono).trans (min_half_SD_le_code_energy C (Mn_ge_two hn hR) hz0.le)
    have hSign : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one hn'.le)
    rcases le_total (SD n (Mn n r : ℝ) z) (1 / 2) with hSmall | hLarge
    · rw [min_eq_right hSmall] at hFinite
      have hLog := log2_le_log2 hSD hFinite
      exact (mul_le_mul_of_nonpos_left hLog hSign).trans (le_max_right _ _)
    · rw [min_eq_left hLarge] at hFinite
      have hLog := log2_le_log2 (by norm_num : (0 : ℝ) < 1 / 2) hFinite
      rw [log2_div (by norm_num) (by norm_num), log2_one, log2_two, zero_sub] at hLog
      have hBound := mul_le_mul_of_nonpos_left hLog hSign
      simp only [mul_neg_one, neg_neg] at hBound
      exact hBound.trans (le_max_left _ _)
  have hLower : IsBoundedUnder (· ≥ ·) atTop u := by
    apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SzStar_bounds hz0 hz1 hR hn).1
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  change limsup u atTop ≤ t
  apply limsup_le_of_le hLower.isCoboundedUnder_le
  have hZero : 0 < t := (le_max_left 0 L).trans_lt ht
  have hL : limsup v atTop < t := hLim.trans_lt ((le_max_right 0 L).trans_lt ht)
  have hInv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (Iio_mem_nhds hZero)
  have hSD := eventually_lt_of_limsup_lt hL hSDUpper
  filter_upwards [hCompare, hInv, hSD] with n hn hnInv hnSD
  exact hn.trans (max_le hnInv.le hnSD.le)

/-- The smaller-rate comparison when the LP exponent converges. -/
theorem F_plus_le_of_smaller_rate_SD_limit {z r R L : ℝ}
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hFeasible : ∀ᶠ n : ℕ in atTop, ∃ A, DelsarteFeasible n (Mn n R : ℝ) A)
    (hLim : Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n r : ℝ) z)) atTop (𝓝 L)) :
    F_plus z R ≤ max 0 L :=
  F_plus_le_of_smaller_rate_SD_limsup hz0 hz1 hr hrR hFeasible hLim.isBoundedUnder_le hLim.limsup_eq.le

/-- The conditional Delsarte limit bounds the actual code energy exponents.
Above `aParam z` the Walsh bound applies directly. -/
theorem code_energy_le_of_Delsarte_limits (H : SalmonHypothesisH1) {z R : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hLimits : ∀ r : ℝ, 0 < r → r < 1 → Tendsto
      (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n r : ℝ) z)) atTop
      (𝓝 (Gz z (max (qParam z) (H.dInv r)) - r))) :
    let U := Gz z (max (qParam z) (H.dInv R)) - R
    F_minus z R ≤ F_plus z R ∧ F_plus z R ≤ U := by
  let U (r : ℝ) := Gz z (max (qParam z) (H.dInv r)) - r
  have hBaseLe (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : aParam z - r ≤ U r := by
    have hd := H.dInv_mem r hr0 hr1
    exact sub_le_sub_right (Gz_ge_aParam hz0 hz1
      (hd.1.le.trans (le_max_right _ _))
      (max_le_iff.mpr ⟨(qParam_lt_half hz0 hz1).le, hd.2.le⟩)) r
  have hBounds : ∀ᶠ n : ℕ in atTop,
      -(R + 1) ≤ -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) ∧
      -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) ≤ bParam z + R + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact normalized_SzStar_bounds hz0 hz1.le hR0 hn
  refine ⟨Filter.liminf_le_limsup
    (isBoundedUnder_of_eventually_le (hBounds.mono fun _ h => h.2))
    (isBoundedUnder_of_eventually_ge (hBounds.mono fun _ h => h.1)), ?_⟩
  by_cases hHigh : aParam z < R
  · exact (F_plus_le_above_aParam hz0 hz1 hHigh).trans (hBaseLe R hR0 hR1)
  have hFeasible : ∀ᶠ n : ℕ in atTop, ∃ A, DelsarteFeasible n (Mn n R : ℝ) A := by
    have hd := (H.dInv_mem R hR0 hR1).1
    filter_upwards [box_capped_spectra H.boxConcentration hR0 hR1
        (d := H.dInv R / 2) (by positivity) (by linarith)] with n h
    obtain ⟨A, hA, _, _⟩ := h
    exact ⟨A, hA⟩
  have hG : Continuous (Gz z) := by
    unfold Gz
    exact ((continuous_const.mul continuous_id).add continuous_const).sub continuous_h2
  have hConst : ContinuousOn (fun _ : ℝ => qParam z) (Ioo 0 1) := continuousOn_const
  have hMax : ContinuousOn (fun r : ℝ => max (qParam z) (H.dInv r)) (Ioo 0 1) :=
    continuous_max.comp_continuousOn (hConst.prodMk H.dInv_continuous)
  have hCont : ContinuousOn U (Ioo 0 1) :=
    (hG.comp_continuousOn hMax).sub continuousOn_id
  have hClosure : R ∈ closure (Ioo (0 : ℝ) R) := by
    rw [closure_Ioo hR0.ne]
    exact ⟨hR0.le, le_rfl⟩
  haveI : (𝓝[Ioo (0 : ℝ) R] R).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  change F_plus z R ≤ U R
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have hAt : ContinuousWithinAt U (Ioo (0 : ℝ) 1) R := hCont R ⟨hR0, hR1⟩
  have hSubset : Ioo (0 : ℝ) R ⊆ Ioo 0 1 := fun _ hr => ⟨hr.1, hr.2.trans hR1⟩
  have hEventually : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) R] R, U r < t :=
    (hAt.tendsto.eventually (Iio_mem_nhds ht)).filter_mono (nhdsWithin_mono R hSubset)
  have hSmaller : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) R] R, r ∈ Ioo (0 : ℝ) R := self_mem_nhdsWithin
  obtain ⟨r, hr, ht'⟩ := (hSmaller.and hEventually).exists
  have hr1 := hr.2.trans hR1
  have hNonneg : 0 ≤ U r := (sub_nonneg.mpr (hr.2.le.trans (le_of_not_gt hHigh))).trans
    (hBaseLe r hr.1 hr1)
  have h := F_plus_le_of_smaller_rate_SD_limit hz0 hz1.le hr.1 hr.2 hFeasible (hLimits r hr.1 hr1)
  rw [show Gz z (max (qParam z) (H.dInv r)) - r = U r from rfl, max_eq_right hNonneg] at h
  exact h.trans ht'.le

/-- On the range from `J(q)` to rate one, the conditional LP limit and the
uniform-codebook lower bound give the exact line for actual code energies. -/
theorem code_energy_eq_above_Jq_of_Delsarte_limits (H : SalmonHypothesisH1) {z R : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hThreshold : H.J (qParam z) ≤ R)
    (hLimits : ∀ r : ℝ, 0 < r → r < 1 → Tendsto
      (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n r : ℝ) z)) atTop
      (𝓝 (Gz z (max (qParam z) (H.dInv r)) - r))) :
    F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R := by
  have hInv : H.dInv R ≤ qParam z := by
    by_contra! h
    have hD := H.dInv_mem R hR0 hR1
    have hAnti := H.J_strictAnti
      ⟨(qParam_pos hz0).le, (qParam_lt_half hz0 hz1).le⟩ ⟨hD.1.le, hD.2.le⟩ h
    rw [H.J_dInv R hR0 hR1] at hAnti
    exact hAnti.not_ge hThreshold
  obtain ⟨hOrder, hUpper⟩ := code_energy_le_of_Delsarte_limits H hz0 hz1 hR0 hR1 hLimits
  rw [max_eq_left hInv, Gz_at_q hz0] at hUpper
  have hLower := aParam_sub_rate_le_F_minus hz0 hz1.le hR0
  exact ⟨le_antisymm (hOrder.trans hUpper) hLower, le_antisymm hUpper (hLower.trans hOrder)⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``F_plus_le_of_smaller_rate_SD_limsup, ``F_plus_le_of_smaller_rate_SD_limit, ``code_energy_le_of_Delsarte_limits,
      ``code_energy_eq_above_Jq_of_Delsarte_limits] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
