import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonOperationalConverse
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoGeneralTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoBecTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SamorodnitskyNearZero

/-! # Operational transfer at the conditional Salmon threshold -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

private theorem salmon_threshold_mem (H : SalmonHypothesisH1) {z : ℝ}
    (hz₀ : 0 < z) (hz₁ : z < 1) : H.J (qParam z) ∈ Ioo (0 : ℝ) 1 := by
  have hq₀ := qParam_pos hz₀
  have hq₁ := qParam_lt_half hz₀ hz₁
  have hq : qParam z ∈ Icc (0 : ℝ) (1 / 2) := ⟨hq₀.le, hq₁.le⟩
  have hlo := H.J_strictAnti hq (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) hq₁
  have hhi := H.J_strictAnti (show (0 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) hq hq₀
  exact ⟨H.J_half ▸ hlo, H.J_zero ▸ hhi⟩

/-- The strict Samorodnitsky barrier lies below the conditional saturation
threshold, as stated in the introduction. -/
theorem samorodnitsky_tilt_le_salmon_threshold (spectrum : SamorodnitskySpectrumInput)
    (mrrw : MRRWHardDistanceInput) {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r)) :
    rSamorodnitsky (qParam z) ≤ H.J (qParam z) := by
  by_contra! hGap
  have hq₀ := qParam_pos hz₀
  have hq₁ := qParam_lt_half hz₀ hz₁
  have hq : qParam z ∈ Icc (0 : ℝ) (1 / 2) := ⟨hq₀.le, hq₁.le⟩
  have hRx : Rx z < rSamorodnitsky (qParam z) := by
    unfold Rx rSamorodnitsky
    linarith only [mrrw.strict_gv hq₀ hq₁]
  have hBound : rSamorodnitsky (qParam z) ≤ 1 := by
    unfold rSamorodnitsky MRRW1
    have hEntropy := h2_nonneg hq₀.le (hq₁.le.trans (by norm_num))
    linarith only [hEntropy, h2_le_one (1 / 2 - Real.sqrt (qParam z * (1 - qParam z)))]
  obtain ⟨R, hLo, hHi⟩ := exists_between (max_lt hRx hGap)
  have hR₀ := (salmon_threshold_mem H hz₀ hz₁).1.trans
    ((le_max_right _ _).trans_lt hLo)
  have hR₁ := hHi.trans_le hBound
  obtain ⟨hd, hEnt⟩ := gvDistance_spec ⟨hR₀, hR₁⟩
  have hdq : gvDistance R ≤ qParam z := by
    by_contra! h
    have hMon := h2_strictMonoOn hq (Ioo_subset_Icc_self hd) h
    have hRate := (le_max_left _ _).trans_lt hLo
    unfold Rx at hRate
    linarith only [hMon, hEnt, hRate]
  have hInv : H.dInv R ≤ qParam z := by
    by_contra! h
    have hAnti := H.J_strictAnti hq (Ioo_subset_Icc_self (H.dInv_mem R hR₀ hR₁)) h
    rw [H.J_dInv R hR₀ hR₁] at hAnti
    exact (not_lt_of_ge ((le_max_right _ _).trans hLo.le)) hAnti
  have hEnergy := (exact_delsarte_energy_limit H H₂ potential hz₀ hz₁ hR₀ hR₁).2.1
  rw [max_eq_left hInv, Gz_at_q hz₀] at hEnergy
  have hBarrier := samorodnitsky_barrier_from_primal spectrum mrrw hz₀ hz₁ hR₀ hHi hd.1 hd.2 hEnt
  rw [max_eq_left hdq, Gz_at_q hz₀, hEnergy] at hBarrier
  exact (lt_irrefl _) hBarrier

/-- The exact conditional saturation anchors the BISO transfer at J(q). -/
theorem biso_transfer_at_salmon_threshold {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (alsan : AlsanExtremalityInput W) (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r))
    (hCond : H.J (qParam W.zCoeff) ≤ (1 - W.kappaW) * aParam W.zCoeff) :
    let s := H.J (qParam W.zCoeff)
    s < W.tW ∧
      (∀ R, 0 < R → R ≤ W.tW →
        E_minus W R = F_minus W.zCoeff R ∧ E_plus W R = F_plus W.zCoeff R) ∧
      (∀ R, s ≤ R → R ≤ W.tW →
        E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R) := by
  have hs := salmon_threshold_mem H alsan.hz0 alsan.hz1
  have hSat R (hR : H.J (qParam W.zCoeff) ≤ R) (hR₁ : R < 1) :=
    code_energy_eq_above_Jq_of_Delsarte_limits H alsan.hz0 alsan.hz1 (hs.1.trans_le hR) hR₁ hR
      (fun _ hr₀ hr₁ => (exact_delsarte_energy_limit H H₂ potential alsan.hz0 alsan.hz1 hr₀ hr₁).1)
  obtain ⟨hStrict, hEq, hLine, _⟩ := biso_transfer_from_energy_anchor W alsan.biso alsan hs hSat hCond
  exact ⟨hStrict, hEq, hLine⟩

/-- The conditional BEC specialization reaches the exact erasure critical rate. -/
theorem bec_transfer_at_salmon_threshold (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r))
    {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hCond : H.J (qParam z) ≤ aParam z / 2) :
    let W := paperBEC z hz₀.le hz₁.le
    ∀ R, H.J (qParam z) ≤ R → R ≤ (1 - z) / (1 + z) →
      E_minus W R = aParam z - R ∧ E_plus W R = aParam z - R := by
  have hs := salmon_threshold_mem H hz₀ hz₁
  have hSat R (hR : H.J (qParam z) ≤ R) (hR₁ : R < 1) :=
    code_energy_eq_above_Jq_of_Delsarte_limits H hz₀ hz₁ (hs.1.trans_le hR) hR₁ hR
      (fun _ hr₀ hr₁ => (exact_delsarte_energy_limit H H₂ potential hz₀ hz₁ hr₀ hr₁).1)
  exact (bec_transfer_from_energy_anchor hz₀ hz₁ hs hSat hCond).2.2.1

/-- A certified left distance bound and right cutoff bound give the
whole-subinterval test used for the two operational threshold certificates. -/
theorem salmon_threshold_endpoint_test (H : SalmonHypothesisH1)
    {a b z kLeft k : ℝ} (ha : 0 < a) (hb : b < 1) (hz : z ∈ Icc a b)
    (hk : kLeft ≤ k) (hGap : H.J (qParam a) < kLeft * aParam b) :
    H.J (qParam z) < k * aParam z := by
  have ha₁ := (hz.1.trans hz.2).trans_lt hb
  have hz₀ := ha.trans_le hz.1
  have hz₁ := hz.2.trans_lt hb
  have hb₀ := hz₀.trans_le hz.2
  have hq : qParam a ≤ qParam z := by
    unfold qParam
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [hz.1]
  have hJa : H.J (qParam z) ≤ H.J (qParam a) :=
    H.J_strictAnti.antitoneOn
      ⟨(qParam_pos ha).le, (qParam_lt_half ha ha₁).le⟩
      ⟨(qParam_pos hz₀).le, (qParam_lt_half hz₀ hz₁).le⟩ hq
  have haCut : aParam b ≤ aParam z :=
    sub_le_sub_left (log2_le_log2 (by linarith) (add_le_add le_rfl hz.2)) 1
  have hK₀ : 0 ≤ kLeft :=
    ((mul_pos_iff_of_pos_right (aParam_pos hb₀ hb)).mp
      ((salmon_threshold_mem H ha ha₁).1.trans hGap)).le
  exact (hJa.trans_lt hGap).trans_le ((mul_le_mul_of_nonneg_left haCut hK₀).trans
    (mul_le_mul_of_nonneg_right hk (aParam_pos hz₀ hz₁).le))

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``samorodnitsky_tilt_le_salmon_threshold, ``biso_transfer_at_salmon_threshold,
      ``bec_transfer_at_salmon_threshold, ``salmon_threshold_endpoint_test] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``biso_transfer_at_salmon_threshold, ``bec_transfer_at_salmon_threshold,
      ``salmon_threshold_endpoint_test, ``samorodnitsky_tilt_le_salmon_threshold] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
