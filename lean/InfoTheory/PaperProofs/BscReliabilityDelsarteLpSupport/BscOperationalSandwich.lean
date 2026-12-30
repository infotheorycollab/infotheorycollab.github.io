import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoOptimalCodes
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.MrrwSecondBound
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DistinctCodeReliability
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Sandwich

/-! # Proposition 1 for the actual optimal-error exponents of the BSC -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

private theorem gv_distance_inverse {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∃ d ∈ Ioo (0 : ℝ) (1 / 2), 1 - h2 d = R := by
  have hContinuous : Continuous (fun d : ℝ => 1 - h2 d) := continuous_const.sub continuous_h2
  have hEndpoint : R ∈ Ioo (1 - h2 (1 / 2)) (1 - h2 0) := by
    simpa only [h2_half, h2_zero, sub_self, sub_zero] using hR
  exact intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    hContinuous.continuousOn hEndpoint

/-- The Gilbert–Varshamov inverse at interior rates. -/
def gvDistance (R : ℝ) : ℝ :=
  if h : R ∈ Ioo (0 : ℝ) 1 then Classical.choose (gv_distance_inverse h) else 0

/-- The inverse of the minimum of the two MRRW bounds at interior rates. -/
def bscLpDistance (R : ℝ) : ℝ :=
  if h : R ∈ Ioo (0 : ℝ) 1 then Classical.choose (bscLpRate_distance_inverse h).exists else 0

theorem gvDistance_spec {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    gvDistance R ∈ Ioo (0 : ℝ) (1 / 2) ∧ 1 - h2 (gvDistance R) = R := by
  simpa only [gvDistance, dite_eq_left hR] using Classical.choose_spec (gv_distance_inverse hR)

theorem bscLpDistance_spec {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    bscLpDistance R ∈ Ioo (0 : ℝ) (1 / 2) ∧ bscLpRate (bscLpDistance R) = R := by
  simpa only [bscLpDistance, dite_eq_left hR] using
    Classical.choose_spec (bscLpRate_distance_inverse hR).exists

/-- The published Gallager and Burnashev bounds at the actual optimal BSC
exponents, with the literal GV and MRRW inverse distances. -/
structure PublishedBscSandwichInput (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) where
  gv_le_omega : ∀ R, 0 < R → R < 1 → gvDistance R ≤ bscLpDistance R
  threshold_mem : burnashevThreshold p ∈ Ioo 0 (RcritBSC p)
  gallager : ∀ R, 0 < R → R ≤ RcritBSC p →
    Gz (zBSC p) (max (qParam (zBSC p)) (gvDistance R)) - R ≤
      E_minus_distinct (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le) R
  burnashev_low : ∀ R, 0 < R → R ≤ burnashevThreshold p →
    E_plus_distinct (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le) R ≤
      bParam (zBSC p) * bscLpDistance R + 1 - burnashevL (bscLpDistance R) - R
  burnashev_high : ∀ R, burnashevThreshold p ≤ R → R ≤ RcritBSC p →
    E_plus_distinct (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le) R ≤ aParam (zBSC p) - R

private theorem rcritBSC_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    RcritBSC p < 1 := by
  let x := Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))
  have hx₀ : 0 < x := by dsimp [x]; positivity
  have hDen : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
  have hx₁ : x ≤ 1 / 2 := by
    apply (div_le_iff₀ hDen).mpr
    linarith only [Real.sqrt_le_sqrt (show p ≤ 1 - p by linarith)]
  have h := h2_strictMonoOn (show (0 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) ⟨hx₀.le, hx₁⟩ hx₀
  rw [h2_zero] at h
  exact sub_lt_self 1 h

private def PublishedBscSandwichInput.toGallagerBurnashev {p : ℝ} {hp₀ : 0 < p} {hp₁ : p < 1 / 2}
    (data : PublishedBscSandwichInput p hp₀ hp₁) : GallagerBurnashevInput p where
  hp0 := hp₀
  hp1 := hp₁
  dGV := gvDistance
  dGV_mem := fun R hR₀ hR₁ => (gvDistance_spec ⟨hR₀, hR₁⟩).1
  dGV_spec := fun R hR₀ hR₁ => (gvDistance_spec ⟨hR₀, hR₁⟩).2
  omegaR := bscLpDistance
  omegaR_mem := fun R hR₀ hR₁ => (bscLpDistance_spec ⟨hR₀, hR₁⟩).1
  omegaR_ge_dGV := data.gv_le_omega
  R2 := burnashevThreshold p
  omegaR_ge_q_iff := by
    intro R hR₀ hR
    have hz₀ := zBSC_pos hp₀ (hp₁.trans (by norm_num))
    have hq : qParam (zBSC p) ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨(qParam_pos hz₀).le, (qParam_lt_half hz₀ (zBSC_lt_one hp₀ hp₁)).le⟩
    obtain ⟨hω, hωEq⟩ := bscLpDistance_spec ⟨hR₀, hR.trans_lt (rcritBSC_lt_one hp₀ hp₁)⟩
    change qParam (zBSC p) ≤ bscLpDistance R ↔ R ≤ bscLpRate (qParam (zBSC p))
    simpa only [hωEq] using (bscLpRate_strictAnti.le_iff_ge (Ioo_subset_Icc_self hω) hq).symm
  E_minus_bsc := E_minus (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le)
  E_plus_bsc := E_plus (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le)
  E_le := by
    intro R hR₀ _
    apply reliability_exponents_order _ hR₀
    · rw [bscDMC_zCoeff]; exact zBSC_pos hp₀ (hp₁.trans (by norm_num))
    · rw [bscDMC_zCoeff]; exact zBSC_lt_one hp₀ hp₁
  gallager_lower := by
    intro R hR₀ hR
    have hEq := (reliability_eq_distinct (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le)
      hR₀ (hR.trans (rcritBSC_lt_one hp₀ hp₁).le)).1
    simpa only [← hEq] using data.gallager R hR₀ hR
  burnashev_upper_low := by
    intro R hR₀ hR
    have hEq := (reliability_eq_distinct (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le)
      hR₀ (hR.trans (data.threshold_mem.2.trans (rcritBSC_lt_one hp₀ hp₁)).le)).2
    simpa only [← hEq] using data.burnashev_low R hR₀ hR
  burnashev_upper_high := by
    intro R hR₂ hR
    have hEq := (reliability_eq_distinct (bscDMC p hp₀.le (hp₁.trans (by norm_num)).le)
      (data.threshold_mem.1.trans_le hR₂) (hR.trans (rcritBSC_lt_one hp₀ hp₁).le)).2
    simpa only [← hEq] using data.burnashev_high R hR₂ hR

/-- The printed sandwich and width for the actual indexed-code ML exponents,
with the exact critical rate and both exact inverse distances. -/
theorem bsc_operational_sandwich {p R : ℝ} {hp₀ : 0 < p} {hp₁ : p < 1 / 2}
    (data : PublishedBscSandwichInput p hp₀ hp₁) (hR₀ : 0 < R) (hR : R ≤ RcritBSC p) :
    let z := zBSC p
    let W := bscDMC p hp₀.le (hp₁.trans (by norm_num)).le
    let lower := Gz z (max (qParam z) (gvDistance R)) - R
    let upper := Gz z (max (qParam z) (bscLpDistance R)) - R
    (lower ≤ E_minus W R ∧ E_minus W R ≤ E_plus W R ∧ E_plus W R ≤ upper) ∧
    (0 ≤ upper - lower ∧
      upper - lower ≤ max 0 (bscLpDistance R - max (qParam z) (gvDistance R)) *
        (bParam z - log2 ((1 - bscLpDistance R) / bscLpDistance R))) := by
  have hR₁ := hR.trans_lt (rcritBSC_lt_one hp₀ hp₁)
  exact ⟨unified_burnashev_sandwich data.toGallagerBurnashev hR₀ hR hR₁,
    sandwich_width_bound data.toGallagerBurnashev hR₀ hR₁⟩

/-- Within the linear random-coding region, the two cited bounds leave a
strict gap exactly below the published threshold. -/
theorem bsc_sandwich_open_random_coding_interval {p R : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    (hRx : Rx (zBSC p) ≤ R)
    (hR₀ : 0 < R) (hR : R ≤ RcritBSC p) :
    let z := zBSC p
    (Gz z (max (qParam z) (gvDistance R)) - R = aParam z - R) ∧
      (aParam z - R < Gz z (max (qParam z) (bscLpDistance R)) - R ↔ R < burnashevThreshold p) := by
  let z := zBSC p
  let q := qParam z
  have hz₀ : 0 < z := zBSC_pos hp₀ (hp₁.trans (by norm_num))
  have hz₁ : z < 1 := zBSC_lt_one hp₀ hp₁
  have hq : q ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨(qParam_pos hz₀).le, (qParam_lt_half hz₀ hz₁).le⟩
  have hR₁ := hR.trans_lt (rcritBSC_lt_one hp₀ hp₁)
  obtain ⟨hd, hdEq⟩ := gvDistance_spec ⟨hR₀, hR₁⟩
  have hdq : gvDistance R ≤ q := by
    apply (h2_strictMonoOn.le_iff_le (Ioo_subset_Icc_self hd) hq).mp
    change 1 - h2 q ≤ R at hRx
    linarith only [hdEq, hRx]
  obtain ⟨hω, hωEq⟩ := bscLpDistance_spec ⟨hR₀, hR₁⟩
  have hThresh : q < bscLpDistance R ↔ R < burnashevThreshold p := by
    change q < bscLpDistance R ↔ R < bscLpRate q
    simpa only [hωEq] using (bscLpRate_strictAnti.lt_iff_gt (Ioo_subset_Icc_self hω) hq).symm
  change (Gz z (max q (gvDistance R)) - R = aParam z - R) ∧
    (aParam z - R < Gz z (max q (bscLpDistance R)) - R ↔ R < burnashevThreshold p)
  refine ⟨by rw [max_eq_left hdq, Gz_at_q hz₀], ?_⟩
  rw [← hThresh]
  constructor
  · intro h
    by_contra! hωq
    rw [max_eq_left hωq, Gz_at_q hz₀] at h
    exact (lt_irrefl _) h
  · intro h
    rw [max_eq_right h.le]
    exact sub_lt_sub_right (Gz_gt_aParam_of_ne hz₀ hz₁ hω.1.le hω.2.le h.ne') R

/-- Burnashev's cited strict separation from the critical rate gives the
full half-open interval in Proposition 1(2). -/
theorem bsc_sandwich_gap_interval {p : ℝ} {hp₀ : 0 < p} {hp₁ : p < 1 / 2}
    (data : PublishedBscSandwichInput p hp₀ hp₁) :
    let z := zBSC p
    {R : ℝ | 0 < R ∧ Rx z ≤ R ∧ R ≤ RcritBSC p ∧
        aParam z - R < Gz z (max (qParam z) (bscLpDistance R)) - R} =
      Ico (Rx z) (burnashevThreshold p) := by
  let z := zBSC p
  have hz₀ : 0 < z := zBSC_pos hp₀ (hp₁.trans (by norm_num))
  have hq₁ := qParam_lt_half hz₀ (zBSC_lt_one hp₀ hp₁)
  have hRx₀ : 0 < Rx z := by
    have h := h2_strictMonoOn ⟨(qParam_pos hz₀).le, hq₁.le⟩
      (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) hq₁
    rw [h2_half] at h
    exact sub_pos.mpr h
  ext R
  constructor
  · rintro ⟨hR₀, hRx, hR, hGap⟩
    exact ⟨hRx, (bsc_sandwich_open_random_coding_interval hp₀ hp₁ hRx hR₀ hR).2.mp hGap⟩
  · intro h
    have hR₀ := hRx₀.trans_le h.1
    have hR := (h.2.trans data.threshold_mem.2).le
    exact ⟨hR₀, h.1, hR, (bsc_sandwich_open_random_coding_interval hp₀ hp₁ h.1 hR₀ hR).2.mpr h.2⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``gvDistance_spec, ``bscLpDistance_spec, ``bsc_operational_sandwich, ``bsc_sandwich_open_random_coding_interval,
      ``bsc_sandwich_gap_interval] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
