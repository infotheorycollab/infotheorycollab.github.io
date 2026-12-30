import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonThresholdTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonDistanceComparison
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonStrictComparison
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoThresholdTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BecThreshold

/-! # From the dyadic endpoint checks to the full conditional transfer range -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set

/-- The compact interval covers verified by checks E2 and E3 of the paper's
directed dyadic arithmetic certificate. The implication across each box
and the continuation beyond its last endpoint are formalized separately. -/
structure SalmonThresholdCertificate (J : ℝ → ℝ) : Prop where
  biso : ∀ z ∈ Icc (zBSC 0.125543) (2 / 3), ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ z ∈ Icc a b ∧
    J (qParam a) < (1 - kappaBSC a) * aParam b
  bec : ∀ z ∈ Icc (0.441223 : ℝ) (9 / 20), ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ z ∈ Icc a b ∧
    J (qParam a) < aParam b / 2

private theorem zBSC_monotone_lower_half : MonotoneOn zBSC (Icc (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  have hGrow : a * (1 - a) ≤ b * (1 - b) := by
    have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 - a - b by linarith [ha.2, hb.2])
    nlinarith only [h]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGrow) (by norm_num)

private theorem salmon_J_at_q_continuous (H : SalmonHypothesisH1) :
    ContinuousOn (fun z => H.J (qParam z)) (Ioo (0 : ℝ) 1) := by
  have hQ : ContinuousOn qParam (Ioo (0 : ℝ) 1) := by
    intro z hz
    have hDen : 1 + z ≠ 0 := by linarith [hz.1]
    exact (continuousAt_id.div (continuousAt_const.add continuousAt_id) hDen).continuousWithinAt
  exact H.J_continuous.comp' hQ fun _ hz =>
    ⟨(qParam_pos hz.1).le, (qParam_lt_half hz.1 hz.2).le⟩

/-- The opposite signs in check E1 bracket a BSC crossover simultaneously
in the crossover probability and the Bhattacharyya coefficient. -/
theorem salmon_biso_crossover (H : SalmonHypothesisH1)
    (hLo : let z := zBSC 0.1255420
      (1 - kappaBSC z) * aParam z - H.J (qParam z) < 0)
    (hHi : let z := zBSC 0.1255422
      0 < (1 - kappaBSC z) * aParam z - H.J (qParam z)) :
    ∃ p ∈ Ioo (0.1255420 : ℝ) 0.1255422,
      zBSC p ∈ Ioo (0.6626649 : ℝ) 0.6626654 ∧
      H.J (qParam (zBSC p)) = (1 - kappaBSC (zBSC p)) * aParam (zBSC p) := by
  let a : ℝ := 0.1255420
  let b : ℝ := 0.1255422
  let gap (z : ℝ) := (1 - kappaBSC z) * aParam z - H.J (qParam z)
  have hK : ContinuousOn kappaBSC (Ioo (0 : ℝ) 1) :=
    fun _ hz => (continuousAt_kappaBSC hz).continuousWithinAt
  have hA : ContinuousOn aParam (Ioo (0 : ℝ) 1) :=
    fun _ hz => (continuousAt_aParam hz.1).continuousWithinAt
  have hGap : ContinuousOn gap (Ioo (0 : ℝ) 1) :=
    ((continuous_const.continuousOn.sub hK).mul hA).sub (salmon_J_at_q_continuous H)
  have hz : Continuous zBSC := by unfold zBSC; fun_prop
  have hMaps : MapsTo zBSC (Icc a b) (Ioo (0 : ℝ) 1) := by
    intro p hp
    have hp₀ := (show 0 < a by norm_num [a]).trans_le hp.1
    have hp₁ := hp.2.trans_lt (show b < 1 / 2 by norm_num [b])
    exact ⟨zBSC_pos hp₀ (hp₁.trans (by norm_num)), zBSC_lt_one hp₀ hp₁⟩
  obtain ⟨p, hp, hRoot⟩ := intermediate_value_Ioo (show a ≤ b by norm_num [a, b])
    (hGap.comp' hz.continuousOn hMaps) (show (0 : ℝ) ∈ Ioo (gap (zBSC a)) (gap (zBSC b)) from
      ⟨hLo, hHi⟩)
  have hLoZ : 0.6626649 < zBSC a := by
    have hS : (0.6626649 : ℝ) / 2 < Real.sqrt (a * (1 - a)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num [a])
    unfold zBSC
    linarith only [hS]
  have hHiZ : zBSC b < 0.6626654 := by
    have hS : Real.sqrt (b * (1 - b)) < (0.6626654 : ℝ) / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [b])
    unfold zBSC
    linarith only [hS]
  have haMem : a ∈ Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num [a]
  have hbMem : b ∈ Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num [b]
  have hpMem : p ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨haMem.1.trans hp.1.le, hp.2.le.trans hbMem.2⟩
  exact ⟨p, hp, ⟨hLoZ.trans_le (zBSC_monotone_lower_half haMem hpMem hp.1.le),
    (zBSC_monotone_lower_half hpMem hbMem hp.2.le).trans_lt hHiZ⟩,
    (sub_eq_zero.mp (show gap (zBSC p) = 0 from hRoot)).symm⟩

/-- The opposite signs in check E3 bracket an erasure crossover. -/
theorem salmon_bec_crossover (H : SalmonHypothesisH1)
    (hLo : aParam 0.4412222 / 2 - H.J (qParam 0.4412222) < 0)
    (hHi : 0 < aParam 0.4412224 / 2 - H.J (qParam 0.4412224)) :
    ∃ z ∈ Ioo (0.4412222 : ℝ) 0.4412224, H.J (qParam z) = aParam z / 2 := by
  let gap (z : ℝ) := aParam z / 2 - H.J (qParam z)
  have hA : ContinuousOn aParam (Ioo (0 : ℝ) 1) :=
    fun _ hz => (continuousAt_aParam hz.1).continuousWithinAt
  have hGap : ContinuousOn gap (Ioo (0 : ℝ) 1) :=
    (hA.div_const 2).sub (salmon_J_at_q_continuous H)
  have hSub : Icc (0.4412222 : ℝ) 0.4412224 ⊆ Ioo 0 1 := fun _ hz =>
    ⟨(by norm_num : (0 : ℝ) < 0.4412222).trans_le hz.1,
      hz.2.trans_lt (by norm_num)⟩
  obtain ⟨z, hz, hRoot⟩ := intermediate_value_Ioo
    (show (0.4412222 : ℝ) ≤ 0.4412224 by norm_num) (hGap.mono hSub)
    (show (0 : ℝ) ∈ Ioo (gap 0.4412222) (gap 0.4412224) from ⟨hLo, hHi⟩)
  exact ⟨z, hz, (sub_eq_zero.mp (show gap z = 0 from hRoot)).symm⟩

private theorem salmon_q_le_R1 (H : SalmonHypothesisH1)
    (hMRRW : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ)
    {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) : H.J (qParam z) ≤ R1 z := by
  have hq := (show qParam z ∈ Ioo (0 : ℝ) (1 / 2) from ⟨qParam_pos hz₀, qParam_lt_half hz₀ hz₁⟩)
  rw [R1_eq_MRRW1_q hz₀]
  exact salmon_J_le_MRRW1 H hq.1 hq.2 (hMRRW _ hq)

/-- Gap-free conditional BISO transfer criterion for every matched channel
from the printed BSC crossover threshold upward. -/
theorem salmon_biso_certified_range {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hBiso : W.IsBISO) (H : SalmonHypothesisH1) (cert : SalmonThresholdCertificate H.J)
    (hMRRW : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ)
    (hC1 : R1 (2 / 3) ≤ (1 - kappaBSC (2 / 3)) * aParam (2 / 3))
    {p : ℝ} (hp₀ : 0.125543 ≤ p) (hp₁ : p < 1 / 2) (hMatched : W.zCoeff = zBSC p) :
    H.J (qParam W.zCoeff) ≤ (1 - W.kappaW) * aParam W.zCoeff := by
  have hpPos : 0 < p := (by norm_num : (0 : ℝ) < 0.125543).trans_le hp₀
  have hZ : W.zCoeff ∈ Ioo (0 : ℝ) 1 := by
    rw [hMatched]
    exact ⟨zBSC_pos hpPos (hp₁.trans (by norm_num)), zBSC_lt_one hpPos hp₁⟩
  by_cases hzHigh : 2 / 3 ≤ W.zCoeff
  · exact (salmon_q_le_R1 H hMRRW hZ.1 hZ.2).trans
      (biso_threshold_anchor W hBiso hzHigh hZ.2 hC1)
  · have hpMem : p ∈ Icc (0 : ℝ) (1 / 2) := ⟨(by norm_num : (0 : ℝ) ≤ 0.125543).trans hp₀, hp₁.le⟩
    have hLow : zBSC 0.125543 ≤ W.zCoeff := by
      rw [hMatched]
      exact zBSC_monotone_lower_half (by constructor <;> norm_num) hpMem hp₀
    obtain ⟨a, b, ha, hb, hab, hGap⟩ := cert.biso W.zCoeff ⟨hLow, le_of_not_ge hzHigh⟩
    have haZ : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, (hab.1.trans hab.2).trans_lt hb⟩
    have hκ := kappaW_le_kappaBSC W hBiso hZ.1 hZ.2
    have hκ' := kappa_bsc_strict_anti.antitoneOn haZ hZ hab.1
    exact (salmon_threshold_endpoint_test H ha hb hab (sub_le_sub_left (hκ.trans hκ') 1) hGap).le

/-- The literal two-output BSC satisfies the conditional threshold
criterion on the entire certified crossover interval. -/
theorem salmon_bsc_certified_range (H : SalmonHypothesisH1) (cert : SalmonThresholdCertificate H.J)
    (hMRRW : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ)
    (hC1 : R1 (2 / 3) ≤ (1 - kappaBSC (2 / 3)) * aParam (2 / 3))
    {p : ℝ} (hp₀ : 0.125543 ≤ p) (hp₁ : p < 1 / 2) :
    H.J (qParam (zBSC p)) ≤ (1 - kappaBSC (zBSC p)) * aParam (zBSC p) := by
  have hpPos : 0 < p := (by norm_num : (0 : ℝ) < 0.125543).trans_le hp₀
  have hpOne : p ≤ 1 := hp₁.le.trans (by norm_num)
  let W := bscDMC p hpPos.le hpOne
  have hBiso : W.IsBISO := by
    refine ⟨Equiv.swap false true, Equiv.swap_apply_self _ _, ?_⟩
    intro y
    cases y <;> simp [W, bscDMC]
  have h := salmon_biso_certified_range W hBiso H cert hMRRW hC1 hp₀ hp₁
    (bscDMC_zCoeff hpPos.le hpOne)
  simpa only [W, bscDMC_zCoeff, bscDMC_kappaW_eq_kappaBSC hpPos hp₁] using h

/-- The certified conditional erasure range extends analytically beyond 9/20. -/
theorem salmon_bec_certified_range (H : SalmonHypothesisH1) (cert : SalmonThresholdCertificate H.J)
    (hMRRW : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ)
    {z : ℝ} (hz₀ : 0.441223 ≤ z) (hz₁ : z < 1) : H.J (qParam z) ≤ aParam z / 2 := by
  by_cases hzHigh : 9 / 20 ≤ z
  · have hzPos := (by norm_num : (0 : ℝ) < 0.441223).trans_le hz₀
    exact (salmon_q_le_R1 H hMRRW hzPos hz₁).trans (bec_R1_le_half_cutoff hzHigh hz₁)
  · obtain ⟨a, b, ha, hb, hab, hGap⟩ := cert.bec z ⟨hz₀, le_of_not_ge hzHigh⟩
    have h := salmon_threshold_endpoint_test H ha hb hab (kLeft := 1 / 2) (k := 1 / 2) le_rfl
      (by linarith only [hGap])
    linarith only [h]

/-- The conditional BISO range gives the exact line and a strict improvement
over Burnashev's BSC threshold. -/
theorem salmon_biso_transfer_certified {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (alsan : AlsanExtremalityInput W) (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r))
    (cert : SalmonThresholdCertificate H.J) (cq : SalmonCqComparisonInput H.J)
    (hMRRW : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ)
    (hC1 : R1 (2 / 3) ≤ (1 - kappaBSC (2 / 3)) * aParam (2 / 3))
    {p : ℝ} (hp₀ : 0.125543 ≤ p) (hp₁ : p < 1 / 2) (hMatched : W.zCoeff = zBSC p) :
    H.J (qParam W.zCoeff) < burnashevThreshold p ∧
      ∀ R, H.J (qParam W.zCoeff) ≤ R → R ≤ W.tW →
        E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R := by
  have hCut := salmon_biso_certified_range W alsan.biso H cert hMRRW hC1 hp₀ hp₁ hMatched
  have hp : p ∈ Ioo (0 : ℝ) (1 / 2) := ⟨(by norm_num : (0 : ℝ) < 0.125543).trans_le hp₀, hp₁⟩
  refine ⟨?_, (biso_transfer_at_salmon_threshold W alsan H H₂ potential hCut).2.2⟩
  rw [hMatched]
  exact salmon_J_lt_burnashev_threshold H.J cq hp

/-- The conditional erasure range gives the exact line up to the printed
erasure critical rate. -/
theorem salmon_bec_transfer_certified (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r))
    (cert : SalmonThresholdCertificate H.J)
    (hMRRW : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), limsup (fun n : ℕ =>
      (1 / (n : ℝ)) * log2 (D_LP n ⌈δ * (n : ℝ)⌉₊)) atTop ≤ MRRW1 δ)
    {z : ℝ} (hz₀ : 0.441223 ≤ z) (hz₁ : z < 1) :
    let W := paperBEC z ((by norm_num : (0 : ℝ) ≤ 0.441223).trans hz₀) hz₁.le
    ∀ R, H.J (qParam z) ≤ R → R ≤ (1 - z) / (1 + z) →
      E_minus W R = aParam z - R ∧ E_plus W R = aParam z - R := by
  have hzPos := (by norm_num : (0 : ℝ) < 0.441223).trans_le hz₀
  exact bec_transfer_at_salmon_threshold H H₂ potential hzPos hz₁
    (salmon_bec_certified_range H cert hMRRW hz₀ hz₁)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``salmon_biso_crossover, ``salmon_bec_crossover,
      ``salmon_biso_certified_range, ``salmon_bsc_certified_range, ``salmon_bec_certified_range,
      ``salmon_biso_transfer_certified, ``salmon_bec_transfer_certified] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
