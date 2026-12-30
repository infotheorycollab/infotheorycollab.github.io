import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SamorodnitskyWeightedEnergy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteDeletionLimit
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteBinomialEnergy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.NearZeroEntropy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ExpurgatedNearZero
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BscOperationalSandwich
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Theta

/-! # The near-zero LP energy corridor with the published distance inputs -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Asymptotics Filter Set
open scoped Topology

/-- Published bounds on the hard-distance Delsarte program, with the
weighted-energy implications supplied by this formalization. -/
structure MRRWHardDistanceInput : Prop where
  upper {δ : ℝ} : 0 < δ → δ < 1 / 2 →
    limsup (fun n : ℕ => (1 / (n : ℝ)) * log2 (D_LP n (Nat.ceil (δ * n)))) atTop ≤ MRRW1 δ
  strict_gv {δ : ℝ} : 0 < δ → δ < 1 / 2 → 1 - h2 δ < MRRW1 δ

private theorem rate_lt_one_of_samorodnitsky {δ R : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hR : R < rSamorodnitsky δ) : R < 1 := by
  have hEntropy := h2_nonneg hδ₀.le (hδ₁.le.trans (by norm_num))
  have hMRRW := h2_le_one (1 / 2 - Real.sqrt (δ * (1 - δ)))
  unfold rSamorodnitsky MRRW1 at hR
  linarith only [hR, hEntropy, hMRRW]

private def barrierInput (spectrum : SamorodnitskySpectrumInput) (mrrw : MRRWHardDistanceInput)
    {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) : SamorodnitskyMRRWInput z where
  hz0 := hz₀
  hz1 := hz₁
  samorodnitsky_energy_lower := fun _ _ hδ₀ hδ₁ hq hR₀ hRδ =>
    samorodnitsky_weighted_energy_lower spectrum hz₀ hz₁ ⟨hδ₀, hδ₁⟩
      hR₀ (rate_lt_one_of_samorodnitsky hδ₀ hδ₁ hRδ).le hRδ hq
  samorodnitsky_hard_lower := fun _ _ hδ₀ hδ₁ hR₀ hRδ =>
    samorodnitsky_hard_energy_lower spectrum hz₀ hz₁.le ⟨hδ₀, hδ₁⟩
      hR₀ (rate_lt_one_of_samorodnitsky hδ₀ hδ₁ hRδ).le hRδ
  -- The older record infers ℕ for this unused field. The real bound is used below.
  mrrw1_upper := by
    intro δ _ hδ
    exact (Nat.not_lt_zero δ hδ).elim
  mrrw1_gt_gv := fun δ hδ₀ hδ₁ => mrrw.strict_gv (δ := δ) hδ₀ hδ₁
  deletion_asymptotic := fun δ R hδ₀ hδ₁ hR₀ hR₁ hGap =>
    FD_plus_le_of_hard_distance_rate (δ := δ) (R := R) (U := MRRW1 δ)
      hz₀ hz₁ hR₀ hR₁ hδ₀ (hδ₁.le.trans (by norm_num)) hGap (mrrw.upper (δ := δ) hδ₀ hδ₁)
  FD_le := fun _ hR₀ hR₁ => (binomial_lower_Delsarte_exponents hz₀ hz₁.le hR₀ hR₁.le).2

/-- The strict barrier at the actual optimal Delsarte energy uses only the
published primal spectrum and MRRW/Gilbert–Varshamov comparison. -/
theorem samorodnitsky_barrier_from_primal (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput) {z R dGV : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR₀ : 0 < R) (hR : R < rSamorodnitsky (qParam z))
    (hd₀ : 0 < dGV) (hd₁ : dGV < 1 / 2) (hd : 1 - h2 dGV = R) :
    Gz z (max (qParam z) dGV) - R < FD_minus z R :=
  samorodnitsky_barrier (barrierInput spectrum mrrw hz₀ hz₁) hR₀ hR hd₀ hd₁ hd

/-- The stated barrier interval has the equivalent inverse-distance premise;
on either side of the expurgated transition the gap uses the printed branch. -/
theorem samorodnitsky_barrier_rate_branches (mrrw : MRRWHardDistanceInput)
    {z R dGV : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hGV : dGV ∈ Ioo (0 : ℝ) (1 / 2)) (hRate : 1 - h2 dGV = R) :
    (R < rSamorodnitsky (qParam z) ↔ R < rSamorodnitsky (max (qParam z) dGV)) ∧
    (R ≤ Rx z → Gz z (max (qParam z) dGV) - R = bParam z * dGV) ∧
    (Rx z ≤ R → Gz z (max (qParam z) dGV) - R = aParam z - R) := by
  have hq₀ := qParam_pos hz₀
  have hq₁ := qParam_lt_half hz₀ hz₁
  have hq : qParam z ∈ Icc (0 : ℝ) (1 / 2) := ⟨hq₀.le, hq₁.le⟩
  have hd := Ioo_subset_Icc_self hGV
  have hRx : Rx z < rSamorodnitsky (qParam z) := by
    have h := mrrw.strict_gv hq₀ hq₁
    unfold Rx rSamorodnitsky
    linarith only [h]
  have hGVStrict : R < rSamorodnitsky dGV := by
    have h := mrrw.strict_gv hGV.1 hGV.2
    unfold rSamorodnitsky
    linarith only [h, hRate]
  have hLo : R ≤ Rx z → qParam z ≤ dGV := by
    intro h
    by_contra! hgt
    have hEnt := h2_strictMonoOn hd hq hgt
    unfold Rx at h
    linarith only [hEnt, h, hRate]
  have hHi : Rx z ≤ R → dGV ≤ qParam z := by
    intro h
    by_contra! hgt
    have hEnt := h2_strictMonoOn hq hd hgt
    unfold Rx at h
    linarith only [hEnt, h, hRate]
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : qParam z ≤ dGV
    · rw [max_eq_right h]
      have hR : R ≤ Rx z := by
        have hEnt := h2_strictMonoOn.monotoneOn hq hd h
        unfold Rx
        linarith only [hRate, hEnt]
      exact ⟨fun _ => hGVStrict, fun _ => hR.trans_lt hRx⟩
    · rw [max_eq_left (le_of_not_ge h)]
  · intro h
    rw [max_eq_right (hLo h)]
    unfold Gz
    linarith only [hRate]
  · intro h
    rw [max_eq_left (hHi h), Gz_at_q hz₀]

/-- The primal barrier at the actual BSC crossover and GV distance,
including its equivalent rate criterion and both reference exponents. -/
theorem bsc_samorodnitsky_primal_barrier (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput) {p R : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hR : R ∈ Ioo (0 : ℝ) 1) :
    let z := zBSC p
    let d₀ := max (qParam z) (gvDistance R)
    (R < rSamorodnitsky (qParam z) ↔ R < rSamorodnitsky d₀) ∧
    (R < rSamorodnitsky (qParam z) → Gz z d₀ - R < FD_minus z R) ∧
    (R ≤ Rx z → bParam z * gvDistance R < FD_minus z R) ∧
    (Rx z ≤ R → R < rSamorodnitsky (qParam z) → aParam z - R < FD_minus z R) := by
  intro z d₀
  have hz₀ : 0 < z := zBSC_pos hp.1 (hp.2.trans (by norm_num))
  have hz₁ : z < 1 := zBSC_lt_one hp.1 hp.2
  obtain ⟨hd, hRate⟩ := gvDistance_spec hR
  obtain ⟨hIff, hLow, hHigh⟩ := samorodnitsky_barrier_rate_branches mrrw hz₀ hz₁ hd hRate
  have hRx : Rx z < rSamorodnitsky (qParam z) := by
    have h := mrrw.strict_gv (qParam_pos hz₀) (qParam_lt_half hz₀ hz₁)
    unfold Rx rSamorodnitsky
    linarith only [h]
  have hGap (h : R < rSamorodnitsky (qParam z)) : Gz z d₀ - R < FD_minus z R :=
    samorodnitsky_barrier_from_primal spectrum mrrw hz₀ hz₁ hR.1 h hd.1 hd.2 hRate
  exact ⟨hIff, hGap, fun h => (hLow h).symm.trans_lt (hGap (h.trans_lt hRx)),
    fun h hLimit => (hHigh h).symm.trans_lt (hGap hLimit)⟩

private def nearZeroDeficit (z : ℝ) (F : ℝ → ℝ) (R : ℝ) : ℝ :=
  (bParam z / 2 - F R) / sNearZero R

private theorem samorodnitsky_rate_pos (mrrw : MRRWHardDistanceInput)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < rSamorodnitsky δ := by
  have hEntropy := h2_strictMonoOn (Ioo_subset_Icc_self hδ)
    (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) hδ.2
  rw [h2_half] at hEntropy
  have hStrict := mrrw.strict_gv hδ.1 hδ.2
  unfold rSamorodnitsky
  linarith only [hEntropy, hStrict]

private theorem continuous_samorodnitsky_rate : Continuous rSamorodnitsky := by
  unfold rSamorodnitsky MRRW1
  exact ((continuous_const.sub continuous_h2).add
    (continuous_h2.comp (continuous_const.sub
      (Real.continuous_sqrt.comp (continuous_id.mul
        (continuous_const.sub continuous_id)))))).div_const 2

/-- A published upper bound for the hard-distance LP also bounds the
Samorodnitsky primal rate at the same relative distance. -/
theorem samorodnitsky_rate_le_hard_dual (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput) {δ U : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hUpper : limsup (fun n : ℕ => (1 / (n : ℝ)) *
      log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ U) :
    rSamorodnitsky δ ≤ U := by
  by_contra! hGap
  obtain ⟨r, hrG, hrS⟩ := exists_between (max_lt (samorodnitsky_rate_pos mrrw hδ) hGap)
  have hr₀ := (le_max_left _ _).trans_lt hrG
  have hrU := (le_max_right _ _).trans_lt hrG
  have hRates : ∀ᶠ η : ℝ in 𝓝[>] δ, η ∈ Ioo δ (1 / 2) ∧ r < rSamorodnitsky η := by
    have hC := continuous_samorodnitsky_rate.continuousAt (x := δ)
    filter_upwards [Ioo_mem_nhdsGT hδ.2, nhdsWithin_le_nhds (hC.eventually (Ioi_mem_nhds hrS))]
      with η hη hrη
    exact ⟨hη, hrη⟩
  obtain ⟨η, hη, hrη⟩ := hRates.exists
  obtain ⟨d, hD, hSpecs⟩ := spectrum.spectrum ⟨hδ.1.trans hη.1, hη.2⟩ hr₀ hrη
  have hWitness : ∀ᶠ n : ℕ in atTop, ∃ C : Fin (n + 1) → ℝ,
      DelsarteFeasible n (Mn n r : ℝ) C ∧ ∀ i : Fin (n + 1), 0 < i.val →
        i.val < ⌈δ * (n : ℝ)⌉₊ → C i = 0 := by
    filter_upwards [hSpecs, hD.eventually (Ioi_mem_nhds hη.1),
      eventually_gt_atTop (0 : ℕ)] with n ⟨_, _, M, c, A, hMass, _, hA, hShape⟩ hDist hn
    have hTwo : (2 : ℝ) ≤ Mn n r := by exact_mod_cast Mn_ge_two hn hr₀
    obtain ⟨C, hC, hCA, _⟩ := delsarteFeasible_mix_singleton hA (by linarith) hMass
    have hDist' : δ * (n : ℝ) < (d n : ℝ) := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hDist
    refine ⟨C, hC, fun i hi₀ hi => ?_⟩
    have hCeil : ⌈δ * (n : ℝ)⌉₊ ≤ d n := Nat.ceil_le.mpr hDist'.le
    have hiD := hi.trans_le hCeil
    exact le_antisymm ((hCA i hi₀).trans_eq (by simp [hShape i hi₀, samorodnitskyShell, hiD])) (hC.nonneg i)
  exact hrU.not_ge ((rate_le_hard_distance_limsup hr₀ _ hWitness).trans hUpper)

/-- The half-segment blockage uses the actual minimum of both MRRW bounds.
The second bound applies to the Hamming LP by Rodemich's lift, as stated in
Samorodnitsky (2001), equation (11) and the following paragraph. -/
theorem bsc_samorodnitsky_barrier_fraction (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput)
    (rod : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW2 δ)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    let z := zBSC p
    Rx z < rSamorodnitsky (qParam z) ∧
      rSamorodnitsky (qParam z) ≤ burnashevThreshold p ∧
      (1 / 2 : ℝ) ≤ (rSamorodnitsky (qParam z) - Rx z) / (burnashevThreshold p - Rx z) := by
  let z := zBSC p
  have hz₀ : 0 < z := zBSC_pos hp₀ (hp₁.trans (by norm_num))
  have hq : qParam z ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨qParam_pos hz₀, qParam_lt_half hz₀ (zBSC_lt_one hp₀ hp₁)⟩
  have hRx : Rx z < rSamorodnitsky (qParam z) := by
    unfold Rx rSamorodnitsky
    linarith only [mrrw.strict_gv hq.1 hq.2]
  have hR2 : rSamorodnitsky (qParam z) ≤ burnashevThreshold p :=
    le_min (samorodnitsky_rate_le_hard_dual spectrum mrrw hq (mrrw.upper hq.1 hq.2))
      (samorodnitsky_rate_le_hard_dual spectrum mrrw hq (rod _ hq))
  have hR1 : burnashevThreshold p ≤ R1 z := by
    rw [R1_eq_MRRW1_q hz₀]
    exact min_le_left _ _
  exact ⟨hRx, hR2, (rS_blocks_half_open_segment hz₀ (hRx.trans_le hR2) hR1).2⟩

private theorem nearZero_corridor {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ)
    (hLower : ∀ α : ℝ, 0 < α → α < 1 → ∀ᶠ R : ℝ in 𝓝[>] 0, α * b ≤ f R)
    (hUpper : ∀ c : ℝ, Real.sqrt 2 < c →
      ∀ᶠ R : ℝ in 𝓝[>] 0, f R ≤ c * b + R / sNearZero R) :
    b ≤ liminf f (𝓝[>] 0) ∧ liminf f (𝓝[>] 0) ≤ limsup f (𝓝[>] 0) ∧
      limsup f (𝓝[>] 0) ≤ Real.sqrt 2 * b := by
  have hLow := isBoundedUnder_of_eventually_ge (hLower (1 / 2) (by norm_num) (by norm_num))
  have hHigh : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f := by
    apply isBoundedUnder_of_eventually_le (a := 2 * b + 1)
    have hTwo : Real.sqrt 2 < 2 := by
      exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    filter_upwards [hUpper 2 hTwo, rate_div_sNearZero_tendsto_zero.eventually (Iio_mem_nhds zero_lt_one)]
      with R hR hSmall
    exact hR.trans (add_le_add le_rfl hSmall.le)
  refine ⟨?_, liminf_le_limsup hHigh hLow, ?_⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro t ht
    obtain ⟨a, ha, ha₁⟩ := exists_between
      (max_lt zero_lt_one ((div_lt_one hb).mpr ht))
    apply le_liminf_of_le hHigh.isCoboundedUnder_ge
    have ha₀ := (le_max_left _ _).trans_lt ha
    have hta := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt ha)
    exact (hLower a ha₀ ha₁).mono fun _ h => hta.le.trans h
  · apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    obtain ⟨c, hc, hct⟩ := exists_between ((lt_div_iff₀ hb).mpr ht)
    have hδ : 0 < t - c * b := sub_pos.mpr ((lt_div_iff₀ hb).mp hct)
    apply limsup_le_of_le hLow.isCoboundedUnder_le
    filter_upwards [hUpper c hc, rate_div_sNearZero_tendsto_zero.eventually (Iio_mem_nhds hδ)] with R hR hSmall
    exact hR.trans (by linarith)

private theorem nearZeroDeficit_order {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    ∀ᶠ R : ℝ in 𝓝[>] 0,
      nearZeroDeficit z (FD_plus z) R ≤ nearZeroDeficit z (FD_minus z) R := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with R hR₀ hR₁
  change 0 < R at hR₀
  change R < 1 at hR₁
  have h := log2_lt_log2 zero_lt_one ((one_lt_div hR₀).mpr hR₁)
  rw [log2_one] at h
  have hScale : 0 < sNearZero R := Real.sqrt_pos.mpr (div_pos hR₀ h)
  have hFD := (binomial_lower_Delsarte_exponents hz₀ hz₁.le hR₀ hR₁.le).2
  exact div_le_div_of_nonneg_right (sub_le_sub_left hFD _) hScale.le

/-- The exact near-zero liminf and limsup corridor for both LP exponents. -/
theorem samorodnitsky_mrrw_near_zero_corridor (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput) {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    let deficitMinus := nearZeroDeficit z (FD_minus z)
    let deficitPlus := nearZeroDeficit z (FD_plus z)
    (bParam z ≤ liminf deficitMinus (𝓝[>] 0) ∧
      liminf deficitMinus (𝓝[>] 0) ≤ limsup deficitMinus (𝓝[>] 0) ∧
      limsup deficitMinus (𝓝[>] 0) ≤ Real.sqrt 2 * bParam z) ∧
    (bParam z ≤ liminf deficitPlus (𝓝[>] 0) ∧
      liminf deficitPlus (𝓝[>] 0) ≤ limsup deficitPlus (𝓝[>] 0) ∧
      limsup deficitPlus (𝓝[>] 0) ≤ Real.sqrt 2 * bParam z) := by
  let input := barrierInput spectrum mrrw hz₀ hz₁
  have hb := bParam_pos hz₀ hz₁
  obtain ⟨hLower, hUpper⟩ := near_zero_lp_scaling_from_asymp input
    (fun _ h₀ h₁ => MRRW1_eventually_lt_nearZero_rate h₀ h₁)
    (fun _ hc => rSamorodnitsky_eventually_gt_nearZero_rate hc)
    rate_div_sNearZero_tendsto_zero
  have hOrder := nearZeroDeficit_order hz₀ hz₁
  refine ⟨nearZero_corridor hb (nearZeroDeficit z (FD_minus z)) ?_ hUpper,
    nearZero_corridor hb (nearZeroDeficit z (FD_plus z)) hLower ?_⟩
  · intro a ha₀ ha₁
    filter_upwards [hLower a ha₀ ha₁, hOrder] with _ h hFD
    exact h.trans hFD
  · intro c hc
    filter_upwards [hUpper c hc, hOrder] with _ h hFD
    exact hFD.trans h

private theorem nearZeroDeficit_div_sqrt {z : ℝ} (F : ℝ → ℝ)
    (hBound : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 ≤ nearZeroDeficit z F R ∧ nearZeroDeficit z F R ≤ 2 * bParam z + 1) :
    Tendsto (fun R : ℝ => (bParam z / 2 - F R) / Real.sqrt R) (𝓝[>] 0) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hD : nearZeroDeficit z F =O[l] (fun _ : ℝ => (1 : ℝ)) := by
    apply IsBigO.of_bound (2 * bParam z + 1)
    filter_upwards [hBound] with R hR
    simpa only [norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hR.1] using hR.2
  have hRatio := hD.mul (isBigO_refl (fun R : ℝ => sNearZero R / Real.sqrt R) l)
  have hProduct := (hRatio.congr_right (fun R => one_mul (sNearZero R / Real.sqrt R))).trans_tendsto
    sNearZero_div_sqrt_tendsto_zero
  refine hProduct.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with R hR₀ hR₁
  change 0 < R at hR₀
  change R < 1 at hR₁
  have hLog := log2_lt_log2 zero_lt_one ((one_lt_div hR₀).mpr hR₁)
  rw [log2_one] at hLog
  have hS : 0 < sNearZero R := Real.sqrt_pos.mpr (div_pos hR₀ hLog)
  change ((bParam z / 2 - F R) / sNearZero R) * (sNearZero R / Real.sqrt R) = _
  field_simp [hS.ne', (Real.sqrt_pos.mpr hR₀).ne']

/-- The normalized expurgated gap of both LP exponents converges
to the same positive square-root coefficient. -/
theorem delsarte_expurgated_gap_ratio (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput) {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) (dGV : ℝ → ℝ)
    (hGV : ∀ R : ℝ, 0 < R → R < 1 → dGV R ∈ Ioo (0 : ℝ) (1 / 2) ∧ 1 - h2 (dGV R) = R) :
    Tendsto (fun R : ℝ => (FD_minus z R - bParam z * dGV R) / Real.sqrt R)
      (𝓝[>] 0) (𝓝 (bParam z * Real.sqrt (Real.log 2 / 2))) ∧
    Tendsto (fun R : ℝ => (FD_plus z R - bParam z * dGV R) / Real.sqrt R)
      (𝓝[>] 0) (𝓝 (bParam z * Real.sqrt (Real.log 2 / 2))) := by
  let input := barrierInput spectrum mrrw hz₀ hz₁
  have hb := bParam_pos hz₀ hz₁
  obtain ⟨hLower, hUpper⟩ := near_zero_lp_scaling_from_asymp input
    (fun _ h₀ h₁ => MRRW1_eventually_lt_nearZero_rate h₀ h₁)
    (fun _ hc => rSamorodnitsky_eventually_gt_nearZero_rate hc)
    rate_div_sNearZero_tendsto_zero
  have h₂ : Real.sqrt 2 < 2 := by
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hBoth : ∀ᶠ R : ℝ in 𝓝[>] 0,
      0 ≤ nearZeroDeficit z (FD_plus z) R ∧
      nearZeroDeficit z (FD_plus z) R ≤ nearZeroDeficit z (FD_minus z) R ∧
      nearZeroDeficit z (FD_minus z) R ≤ 2 * bParam z + 1 := by
    filter_upwards [hLower (1 / 2) (by norm_num) (by norm_num), nearZeroDeficit_order hz₀ hz₁,
      hUpper 2 h₂, rate_div_sNearZero_tendsto_zero.eventually (Iio_mem_nhds zero_lt_one)]
      with R hlo hOrder hhi hSmall
    exact ⟨(mul_pos (by norm_num) hb).le.trans hlo, hOrder, hhi.trans (add_le_add le_rfl hSmall.le)⟩
  have hMinus := nearZeroDeficit_div_sqrt (FD_minus z) (hBoth.mono fun _ h => ⟨h.1.trans h.2.1, h.2.2⟩)
  have hPlus := nearZeroDeficit_div_sqrt (FD_plus z) (hBoth.mono fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩)
  have hEx := expurgated_near_zero_ratio z dGV hGV
  refine ⟨?_, ?_⟩
  · have h := (hEx.sub hMinus).congr fun R => show _ = (FD_minus z R - bParam z * dGV R) / Real.sqrt R from by
      simp only [← sub_div]
      congr 1
      ring
    simpa only [sub_zero] using h
  · have h := (hEx.sub hPlus).congr fun R => show _ = (FD_plus z R - bParam z * dGV R) / Real.sqrt R from by
      simp only [← sub_div]
      congr 1
      ring
    simpa only [sub_zero] using h

/-- At the printed BSC crossover, the expurgated deficit has its stated
leading term and both Delsarte gaps have square-root order. -/
theorem bsc_expurgated_gap_order (spectrum : SamorodnitskySpectrumInput) (mrrw : MRRWHardDistanceInput)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    let z := zBSC p
    let Eex (R : ℝ) := bParam z * gvDistance R
    (fun R => bParam z / 2 - Eex R) ~[𝓝[>] 0]
      (fun R => bParam z * Real.sqrt (Real.log 2 / 2) * Real.sqrt R) ∧
    (fun R => FD_minus z R - Eex R) =Θ[𝓝[>] 0] Real.sqrt ∧
    (fun R => FD_plus z R - Eex R) =Θ[𝓝[>] 0] Real.sqrt := by
  intro z Eex
  have hz₀ : 0 < z := zBSC_pos hp.1 (hp.2.trans (by norm_num))
  have hz₁ : z < 1 := zBSC_lt_one hp.1 hp.2
  let c := bParam z * Real.sqrt (Real.log 2 / 2)
  have hc : c ≠ 0 := (mul_pos (bParam_pos hz₀ hz₁)
    (Real.sqrt_pos.mpr (div_pos (Real.log_pos one_lt_two) (by norm_num)))).ne'
  have hGV (R : ℝ) (h₀ : 0 < R) (h₁ : R < 1) := gvDistance_spec ⟨h₀, h₁⟩
  have hEx := (expurgated_near_zero_ratio z gvDistance hGV).div_const c
  change Tendsto (fun R => ((bParam z / 2 - Eex R) / Real.sqrt R) / c) (𝓝[>] 0) (𝓝 (c / c)) at hEx
  rw [div_self hc] at hEx
  obtain ⟨hMinus, hPlus⟩ := delsarte_expurgated_gap_ratio spectrum mrrw hz₀ hz₁ gvDistance hGV
  refine ⟨isEquivalent_of_tendsto_one (hEx.congr ?_),
    (isTheta_of_div_tendsto_nhds_ne_zero hMinus hc).symm,
    (isTheta_of_div_tendsto_nhds_ne_zero hPlus hc).symm⟩
  intro R
  change (bParam z / 2 - Eex R) / Real.sqrt R / c =
    (bParam z / 2 - Eex R) / (c * Real.sqrt R)
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``samorodnitsky_barrier_from_primal, ``samorodnitsky_barrier_rate_branches,
      ``bsc_samorodnitsky_primal_barrier,
      ``samorodnitsky_mrrw_near_zero_corridor, ``samorodnitsky_rate_le_hard_dual,
      ``bsc_samorodnitsky_barrier_fraction, ``delsarte_expurgated_gap_ratio, ``bsc_expurgated_gap_order] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
