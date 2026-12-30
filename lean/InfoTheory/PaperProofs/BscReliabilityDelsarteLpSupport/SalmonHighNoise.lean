import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoHighNoise
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EllipticEntropyComposition
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EllipticDistanceInverse
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonStrictComparison

/-! # High-noise transfer and the fourth-order threshold gain -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Asymptotics Filter Set
open scoped Topology

private theorem zBSC_tendsto_one_from_below :
    Tendsto zBSC (𝓝[<] (1 / 2)) (𝓝[<] 1) := by
  have hCont : Continuous zBSC := by unfold zBSC; fun_prop
  have hAt : zBSC (1 / 2) = 1 := by
    unfold zBSC
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hLimit : Tendsto zBSC (𝓝[<] (1 / 2 : ℝ)) (𝓝 (zBSC (1 / 2))) :=
      hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hAt] using hLimit
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    exact zBSC_lt_one hp.1 hp.2

private theorem bsc_tilt_tendsto_half :
    Tendsto (fun p => qParam (zBSC p)) (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) := by
  have hQ : ContinuousAt qParam 1 := by
    unfold qParam
    have hId : ContinuousAt (fun x : ℝ => x) 1 := continuousAt_id
    have hDen : (1 + (1 : ℝ)) ≠ 0 := by norm_num
    exact hId.div (continuousAt_const.add hId) hDen
  have hOne : qParam 1 = 1 / 2 := by norm_num [qParam]
  simpa only [hOne, Function.comp_def] using
    hQ.tendsto.comp (zBSC_tendsto_one_from_below.mono_right nhdsWithin_le_nhds)

/-- Once the lower elliptic branch is parametrized by the actual BSC
crossover, the two high-noise comparisons hold in that crossover variable. -/
theorem salmon_high_noise_limits (H : EllipticExpansionDLMF) (J R₂ κ : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → x < 1 →
      J (1 / 2 - ellipticEta H x) =
        1 / 2 - ((1 / 4) * Real.log x +
          (1 - x ^ 2) * H.K x * H.K' x / (2 * Real.pi)) / Real.log 2)
    (hκ : Tendsto κ (𝓝[<] (1 / 2)) (𝓝[>] 0))
    (hParam : ∀ᶠ p : ℝ in 𝓝[<] (1 / 2), qParam (zBSC p) = 1 / 2 - ellipticEta H (κ p))
    (hMRRW : ∀ᶠ p : ℝ in 𝓝[<] (1 / 2), R₂ p = MRRW1 (qParam (zBSC p))) :
    (fun p => J (qParam (zBSC p))) =o[𝓝[<] (1 / 2)] (fun p => aParam (zBSC p)) ∧
      Tendsto (fun p => 1 - kappaBSC (zBSC p)) (𝓝[<] (1 / 2)) (𝓝 (1 / 3)) ∧
      (∀ᶠ p : ℝ in 𝓝[<] (1 / 2), J (qParam (zBSC p)) < (1 - kappaBSC (zBSC p)) * aParam (zBSC p)) ∧
      Tendsto (fun p => (R₂ p - J (qParam (zBSC p))) / (1 / 2 - qParam (zBSC p)) ^ 4)
        (𝓝[<] (1 / 2)) (𝓝 (1 / Real.log 2)) := by
  let l : Filter ℝ := 𝓝[<] (1 / 2)
  have hInterior : ∀ᶠ p : ℝ in l, p ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsLT (by norm_num)
  have hCutoff : ∀ᶠ p : ℝ in l, 0 < aParam (zBSC p) :=
    hInterior.mono fun p hp =>
      aParam_pos (zBSC_pos hp.1 (hp.2.trans (by norm_num))) (zBSC_lt_one hp.1 hp.2)
  have hSalmonRatio : Tendsto (fun p => J (qParam (zBSC p)) / aParam (zBSC p)) l (𝓝 0) := by
    refine ((elliptic_rate_div_cutoff_tendsto_zero H J hJ).comp hκ).congr' ?_
    filter_upwards [hParam, hInterior] with p hp hP
    have hz₀ := zBSC_pos hP.1 (hP.2.trans (by norm_num))
    change J (1 / 2 - ellipticEta H (κ p)) /
      aParam ((1 - 2 * ellipticEta H (κ p)) / (1 + 2 * ellipticEta H (κ p))) = _
    rw [← hp]
    have he : ellipticEta H (κ p) = 1 / 2 - qParam (zBSC p) := by linarith only [hp]
    have hDen : 0 < 1 + 2 * ellipticEta H (κ p) := by
      rw [he]
      linarith [qParam_lt_half hz₀ (zBSC_lt_one hP.1 hP.2)]
    have hParamEq : (1 - 2 * ellipticEta H (κ p)) / (1 + 2 * ellipticEta H (κ p)) = zBSC p := by
      apply (div_eq_iff hDen.ne').mpr
      rw [he]
      unfold qParam
      field_simp [show 1 + zBSC p ≠ 0 by linarith]
      ring
    rw [hParamEq]
  have hK : Tendsto (fun p => 1 - kappaBSC (zBSC p)) l (𝓝 (1 / 3)) := by
    have h := (kappaBSC_tendsto_one.comp zBSC_tendsto_one_from_below).const_sub (1 : ℝ)
    norm_num at h
    exact h
  have hRate := isLittleO_of_tendsto' (hCutoff.mono fun _ ha h => False.elim (ha.ne' h)) hSalmonRatio
  refine ⟨hRate, hK, ?_, ?_⟩
  · filter_upwards [hSalmonRatio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      hK.eventually (Ioi_mem_nhds (by norm_num : (1 / 6 : ℝ) < 1 / 3)), hCutoff] with p hJp hKp ha
    exact (div_lt_iff₀ ha).mp (hJp.trans hKp)
  · refine ((elliptic_rate_gap_offset_ratio H J hJ).comp hκ).congr' ?_
    filter_upwards [hMRRW, hParam] with p hp hpq
    have he : ellipticEta H (κ p) = 1 / 2 - qParam (zBSC p) := by linarith only [hpq]
    have hArg : tauFromEta (ellipticEta H (κ p)) =
        1 / 2 - Real.sqrt (qParam (zBSC p) * (1 - qParam (zBSC p))) := by
      rw [he]
      unfold tauFromEta
      rw [show 1 / 4 - (1 / 2 - qParam (zBSC p)) ^ 2 =
        qParam (zBSC p) * (1 - qParam (zBSC p)) by ring]
    simp only [Function.comp_apply]
    rw [hArg, ← hpq, he, hp, MRRW1]

/-- The cited lower elliptic branch determines an inverse modulus near half.
The integral lower bound proves that this modulus tends to zero. -/
theorem salmon_elliptic_parameter_near_half (H : EllipticExpansionDLMF)
    (hCover : ∀ q ∈ Ioo (1 / 2 - 1 / Real.pi) (1 / 2), ∃ x ∈ Ioo (0 : ℝ) 1,
      q = 1 / 2 - ellipticEta H x)
    (hK : ∀ x ∈ Ioo (0 : ℝ) 1, H.K x = ∫ t : ℝ in 0..(Real.pi / 2),
      (Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2))⁻¹)
    (hE : ∀ x ∈ Ioo (0 : ℝ) 1, H.E x = ∫ t : ℝ in 0..(Real.pi / 2),
      Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2)) :
    ∃ κ : ℝ → ℝ, Tendsto κ (𝓝[<] (1 / 2)) (𝓝[>] 0) ∧
      ∀ᶠ p : ℝ in 𝓝[<] (1 / 2), qParam (zBSC p) = 1 / 2 - ellipticEta H (κ p) := by
  classical
  let l : Filter ℝ := 𝓝[<] (1 / 2)
  let q (p : ℝ) := qParam (zBSC p)
  let I := Ioo (1 / 2 - 1 / Real.pi) (1 / 2)
  let κ (p : ℝ) := if h : q p ∈ I then Classical.choose (hCover (q p) h) else 0
  have hq : Tendsto q l (𝓝 (1 / 2)) := bsc_tilt_tendsto_half
  have hqIn : ∀ᶠ p : ℝ in l, q p ∈ I := by
    have hLeft : 1 / 2 - 1 / Real.pi < 1 / 2 :=
      sub_lt_self _ (one_div_pos.mpr Real.pi_pos)
    filter_upwards [hq.eventually (Ioi_mem_nhds hLeft), Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)]
      with p hL hP
    exact ⟨hL, qParam_lt_half (zBSC_pos hP.1 (hP.2.trans (by norm_num))) (zBSC_lt_one hP.1 hP.2)⟩
  have hBranch : ∀ᶠ p : ℝ in l, κ p ∈ Ioo (0 : ℝ) 1 ∧ q p = 1 / 2 - ellipticEta H (κ p) := by
    filter_upwards [hqIn] with p hp
    simpa only [κ, dite_eq_left hp] using Classical.choose_spec (hCover (q p) hp)
  have hBounds : ∀ᶠ p : ℝ in l, 0 ≤ κ p ∧ κ p ≤ 4 * (1 / 2 - q p) := by
    filter_upwards [hBranch] with p ⟨hκ, hEq⟩
    have h := ellipticEta_ge_quarter H hκ.1 hκ.2 (hK (κ p) hκ) (hE (κ p) hκ)
    exact ⟨hκ.1.le, by linarith only [hEq, h]⟩
  have hUpper := (hq.const_sub (1 / 2 : ℝ)).const_mul (4 : ℝ)
  simp only [sub_self, mul_zero] at hUpper
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)
  exact ⟨κ, tendsto_nhdsWithin_iff.mpr ⟨h0, hBranch.mono fun _ h => h.1.1⟩,
    hBranch.mono fun _ h => h.2⟩

/-- Specialization to the actual published threshold using the high-distance
equality of MRRW (1977), p. 157, between (1.4) and (1.5). -/
theorem salmon_high_noise_for_burnashev_threshold (H : EllipticExpansionDLMF) (J : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → x < 1 →
      J (1 / 2 - ellipticEta H x) =
        1 / 2 - ((1 / 4) * Real.log x +
          (1 - x ^ 2) * H.K x * H.K' x / (2 * Real.pi)) / Real.log 2)
    (hCover : ∀ q ∈ Ioo (1 / 2 - 1 / Real.pi) (1 / 2), ∃ x ∈ Ioo (0 : ℝ) 1,
      q = 1 / 2 - ellipticEta H x)
    (hK : ∀ x ∈ Ioo (0 : ℝ) 1, H.K x = ∫ t : ℝ in 0..(Real.pi / 2),
      (Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2))⁻¹)
    (hE : ∀ x ∈ Ioo (0 : ℝ) 1, H.E x = ∫ t : ℝ in 0..(Real.pi / 2),
      Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2))
    (hMRRW : ∀ δ ∈ Icc (0.273 : ℝ) (1 / 2), MRRW2 δ = MRRW1 δ) :
    (fun p => J (qParam (zBSC p))) =o[𝓝[<] (1 / 2)] (fun p => aParam (zBSC p)) ∧
      Tendsto (fun p => 1 - kappaBSC (zBSC p)) (𝓝[<] (1 / 2)) (𝓝 (1 / 3)) ∧
      (∀ᶠ p : ℝ in 𝓝[<] (1 / 2), J (qParam (zBSC p)) < (1 - kappaBSC (zBSC p)) * aParam (zBSC p)) ∧
      Tendsto (fun p => (burnashevThreshold p - J (qParam (zBSC p))) / (1 / 2 - qParam (zBSC p)) ^ 4)
        (𝓝[<] (1 / 2)) (𝓝 (1 / Real.log 2)) := by
  obtain ⟨κ, hκ, hParam⟩ := salmon_elliptic_parameter_near_half H hCover hK hE
  refine salmon_high_noise_limits H J burnashevThreshold κ hJ hκ hParam ?_
  filter_upwards [bsc_tilt_tendsto_half.eventually (Ioi_mem_nhds (by norm_num : (0.273 : ℝ) < 1 / 2)),
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with p hLo hp
  have hHi := qParam_lt_half (zBSC_pos hp.1 (hp.2.trans (by norm_num))) (zBSC_lt_one hp.1 hp.2)
  change min (MRRW1 (qParam (zBSC p))) (MRRW2 (qParam (zBSC p))) = _
  rw [hMRRW _ ⟨hLo.le, hHi.le⟩, min_self]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``salmon_high_noise_limits, ``salmon_elliptic_parameter_near_half,
      ``salmon_high_noise_for_burnashev_threshold] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
