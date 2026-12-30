import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoGeneralTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BecThreshold
import Lean.Util.CollectAxioms

/-! # Propagation of the certified BISO threshold -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set
open scoped Topology

/-- The normalized form of the gap tested by the dyadic certificate C2. -/
def bisoThresholdGap (z : ℝ) : ℝ := 1 - kappaBSC z - R1 z / aParam z

private theorem bisoThresholdGap_strictMono : StrictMonoOn bisoThresholdGap (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hK := kappa_bsc_strict_anti hx hy hxy
  have hR := R1_div_az_strict_anti hx hy hxy
  unfold bisoThresholdGap
  linarith only [hK, hR]

private theorem continuousAt_kappaBSC_v {v : ℝ} (hv : 0 < v) :
    ContinuousAt kappaBSC_v v := by
  let N (x : ℝ) := Real.log (Real.cosh (x / 3))
  let D (x : ℝ) := Real.log (Real.cosh x)
  have hLin : HasDerivAt (fun x : ℝ => x / 3) (1 / 3) v := by
    simpa using (hasDerivAt_id v).div_const 3
  have hN : ContinuousAt N v := (hLin.cosh.log (Real.cosh_pos (v / 3)).ne').continuousAt
  have hD : ContinuousAt D v := ((Real.hasDerivAt_cosh v).log (Real.cosh_pos v).ne').continuousAt
  have hCosh : 1 < Real.cosh v := by
    have hSq := Real.cosh_sq_sub_sinh_sq v
    have hSinh := sinh_pos_of_pos hv
    have hPos := Real.cosh_pos v
    nlinarith
  have hDen : D v ≠ 0 := (Real.log_pos hCosh).ne'
  change ContinuousAt (fun x : ℝ => 1 / 2 + (3 / 2) * (N x / D x)) v
  exact continuousAt_const.add ((hN.div hD hDen).const_mul (3 / 2 : ℝ))

/-- The BSC overlap coefficient is continuous at each interior coefficient. -/
theorem continuousAt_kappaBSC {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt kappaBSC z := by
  let inv (x : ℝ) := 1 / x
  have hinv : 1 < inv z := (one_lt_div hz.1).mpr hz.2
  have hInv : ContinuousAt inv z := continuousAt_const.div continuousAt_id hz.1.ne'
  have hWithin : ContinuousWithinAt Real.arcosh (Ici (1 : ℝ)) (inv z) :=
    Real.continuousOn_arcosh (inv z) hinv.le
  have hMem : Ici (1 : ℝ) ∈ 𝓝 (inv z) := Ici_mem_nhds hinv
  have hArcosh : ContinuousAt Real.arcosh (inv z) := hWithin.continuousAt hMem
  have hV : ContinuousAt (arcosh ∘ inv) z := by
    change ContinuousAt (Real.arcosh ∘ inv) z
    exact ContinuousAt.comp (f := inv) (g := Real.arcosh) (x := z) hArcosh hInv
  have hPos : 0 < (arcosh ∘ inv) z := arcosh_pos hinv
  have hK : ContinuousAt kappaBSC_v ((arcosh ∘ inv) z) := continuousAt_kappaBSC_v hPos
  change ContinuousAt (kappaBSC_v ∘ (arcosh ∘ inv)) z
  exact ContinuousAt.comp (f := arcosh ∘ inv) (g := kappaBSC_v) (x := z) hK hV

/-- The cutoff rate is continuous throughout the physical coefficient range. -/
theorem continuousAt_aParam {z : ℝ} (hz : 0 < z) : ContinuousAt aParam z := by
  have hOneZ : 0 < 1 + z := by linarith
  have hL : ContinuousAt (fun x : ℝ => Real.log (1 + x)) z :=
    (Real.continuousAt_log hOneZ.ne').comp (continuousAt_const.add continuousAt_id)
  exact continuousAt_const.sub (hL.div_const (Real.log 2))

private theorem bisoThresholdGap_continuous : ContinuousOn bisoThresholdGap (Ioo (0 : ℝ) 1) := by
  intro z hz
  have hK := continuousAt_kappaBSC hz
  have hA := continuousAt_aParam hz.1
  have hR : ContinuousAt R1 z := by
    have hDenPositive : 0 < 2 * (1 + z) := by linarith [hz.1]
    unfold R1 tau1
    apply continuous_h2.continuousAt.comp
    exact ((continuousAt_const.sub (Real.continuous_sqrt.continuousAt)).pow 2).div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hDenPositive.ne'
  exact ((continuousAt_const.sub hK).sub (hR.div hA (aParam_pos hz.1 hz.2).ne')).continuousWithinAt

/-- The signs from certificate C2 and analytic monotonicity
identify a unique root on the full coefficient interval. -/
theorem biso_threshold_unique
    (hLo : (1 - kappaBSC 0.6632671) * aParam 0.6632671 - R1 0.6632671 < 0)
    (hHi : 0 < (1 - kappaBSC 0.6632672) * aParam 0.6632672 - R1 0.6632672) :
    ∃ x ∈ Ioo (0.6632671 : ℝ) 0.6632672, bisoThresholdGap x = 0 ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, bisoThresholdGap y = 0 → y = x := by
  have hSub : Icc (0.6632671 : ℝ) 0.6632672 ⊆ Ioo 0 1 := by
    intro x hx
    exact ⟨(by norm_num : (0 : ℝ) < 0.6632671).trans_le hx.1,
      hx.2.trans_lt (by norm_num)⟩
  have hLo' : bisoThresholdGap 0.6632671 < 0 := by
    have hA := aParam_pos (z := 0.6632671) (by norm_num) (by norm_num)
    have h := (lt_div_iff₀ hA).mpr (by linarith only [hLo] :
      (1 - kappaBSC 0.6632671) * aParam 0.6632671 < R1 0.6632671)
    exact sub_neg.mpr h
  have hHi' : 0 < bisoThresholdGap 0.6632672 := by
    have hA := aParam_pos (z := 0.6632672) (by norm_num) (by norm_num)
    have h := (div_lt_iff₀ hA).mpr (by linarith only [hHi] :
      R1 0.6632672 < (1 - kappaBSC 0.6632672) * aParam 0.6632672)
    exact sub_pos.mpr h
  obtain ⟨x, hx, hRoot⟩ := intermediate_value_Ioo
    (show (0.6632671 : ℝ) ≤ 0.6632672 by norm_num) (bisoThresholdGap_continuous.mono hSub)
    (show (0 : ℝ) ∈ Ioo (bisoThresholdGap 0.6632671) (bisoThresholdGap 0.6632672) from ⟨hLo', hHi'⟩)
  refine ⟨x, hx, hRoot, fun y hy hyRoot => ?_⟩
  exact bisoThresholdGap_strictMono.injOn hy (hSub (Ioo_subset_Icc_self hx)) (hyRoot.trans hRoot.symm)

/-- The dyadic strict inequality at 2/3 (paper certificate C1) extends
to all larger Bhattacharyya coefficients and all matched BISO channels. -/
theorem biso_threshold_anchor {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (hW : W.IsBISO)
    (hz₂₃ : 2 / 3 ≤ W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hCertified : R1 (2 / 3) ≤ (1 - kappaBSC (2 / 3)) * aParam (2 / 3)) :
    R1 W.zCoeff ≤ (1 - W.kappaW) * aParam W.zCoeff := by
  have hz₀ : 0 < W.zCoeff := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 3) hz₂₃
  have hBound := (biso_transfer_monotone_propagation (by norm_num) (by norm_num) hz₁ hz₂₃).1 hCertified
  have hκ := kappaW_le_kappaBSC W hW hz₀ hz₁
  exact hBound.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hκ 1) (aParam_pos hz₀ hz₁).le)

/-- The coefficient cutoff 2/3 is equivalent to the printed BSC crossover cutoff
on the lower half of the crossover interval. -/
theorem bsc_two_thirds_crossover_iff {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    2 / 3 ≤ zBSC p ↔ (1 - Real.sqrt 5 / 3) / 2 ≤ p := by
  have hpBar : 0 < 1 - p := by linarith
  have hz : 0 ≤ zBSC p := by unfold zBSC; positivity
  have hComplement : zBSC p ^ 2 + (1 - 2 * p) ^ 2 = 1 := by
    unfold zBSC
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp₀.le hpBar.le)]
    ring
  have hRoot : (Real.sqrt 5 / 3) ^ 2 = 5 / 9 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hq : 0 ≤ 1 - 2 * p := by linarith
  constructor
  · intro hZ
    by_contra! hP
    have hZSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hZ 2
    have hQSq := pow_lt_pow_left₀ (show Real.sqrt 5 / 3 < 1 - 2 * p by linarith)
      (by positivity) (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [hZSq, hQSq, hRoot, hComplement]
  · intro hP
    by_contra! hZ
    have hZSq := pow_lt_pow_left₀ hZ hz (by decide : (2 : ℕ) ≠ 0)
    have hQSq := pow_le_pow_left₀ hq (show 1 - 2 * p ≤ Real.sqrt 5 / 3 by linarith) 2
    nlinarith only [hZSq, hQSq, hRoot, hComplement]

/-- Applying the exact energy-saturation anchor gives both error exponents
on the entire printed interval for each matched BISO channel above 2/3. -/
theorem biso_transfer_above_two_thirds {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (alsan : AlsanExtremalityInput W) (hz₂₃ : 2 / 3 ≤ W.zCoeff)
    (hCertified : R1 (2 / 3) ≤ (1 - kappaBSC (2 / 3)) * aParam (2 / 3))
    (hSat : ∀ R, R1 W.zCoeff ≤ R → R < 1 →
      F_minus W.zCoeff R = aParam W.zCoeff - R ∧ F_plus W.zCoeff R = aParam W.zCoeff - R) :
    ∀ R, R1 W.zCoeff ≤ R → R ≤ W.tW →
      E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R := by
  have hAnchor := biso_threshold_anchor W alsan.biso hz₂₃ alsan.hz1 hCertified
  exact (biso_transfer_from_energy_anchor W alsan.biso alsan
    (R1_mem_Ioo alsan.hz0 alsan.hz1) hSat hAnchor).2.2.1

/-- The exact root gives the full region plotted for the unconditional
BISO transfer, including coefficients below the convenient 2/3 cutoff. -/
theorem biso_transfer_above_root {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (alsan : AlsanExtremalityInput W) {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hRoot : bisoThresholdGap ζ = 0) (hz : ζ ≤ W.zCoeff)
    (hSat : ∀ R, R1 W.zCoeff ≤ R → R < 1 →
      F_minus W.zCoeff R = aParam W.zCoeff - R ∧ F_plus W.zCoeff R = aParam W.zCoeff - R) :
    ∀ R, R1 W.zCoeff ≤ R → R ≤ W.tW →
      E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R := by
  have hGap : 0 ≤ bisoThresholdGap W.zCoeff :=
    hRoot ▸ bisoThresholdGap_strictMono.monotoneOn hζ ⟨alsan.hz0, alsan.hz1⟩ hz
  have hCutoff := aParam_pos alsan.hz0 alsan.hz1
  have hK := kappaW_le_kappaBSC W alsan.biso alsan.hz0 alsan.hz1
  have hR : R1 W.zCoeff ≤ (1 - W.kappaW) * aParam W.zCoeff := by
    unfold bisoThresholdGap at hGap
    apply (div_le_iff₀ hCutoff).mp
    linarith only [hGap, hK]
  exact (biso_transfer_from_energy_anchor W alsan.biso alsan
    (R1_mem_Ioo alsan.hz0 alsan.hz1) hSat hR).2.2.1

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``continuousAt_kappaBSC, ``continuousAt_aParam, ``biso_threshold_unique,
      ``biso_threshold_anchor, ``bsc_two_thirds_crossover_iff,
      ``biso_transfer_above_two_thirds, ``biso_transfer_above_root] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
