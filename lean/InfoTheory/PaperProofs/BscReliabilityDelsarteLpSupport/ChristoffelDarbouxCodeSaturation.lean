import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyRealizable
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxSaturation
import Lean.Util.CollectAxioms

/-! # Unconditional Christoffel–Darboux saturation for indexed codebooks -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

/-- The first MRRW bound vanishes at relative distance one half. -/
theorem mrrw1_half : MRRW1 (1 / 2) = 0 := by
  unfold MRRW1
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by ring,
    Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ)), sub_self, h2_zero]

/-- The first MRRW bound strictly decreases on the binary distance interval. -/
theorem mrrw1_strictAnti : StrictAntiOn MRRW1 (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hArg (d : ℝ) : 1 / 2 - Real.sqrt (d * (1 - d)) ∈ Icc (0 : ℝ) (1 / 2) := by
    have hSqrt : Real.sqrt (d * (1 - d)) ≤ 1 / 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [sq_nonneg (d - 1 / 2)])
    exact ⟨sub_nonneg.mpr hSqrt, sub_le_self _ (Real.sqrt_nonneg _)⟩
  have hProd : x * (1 - x) < y * (1 - y) := by
    have hGap := mul_pos (sub_pos.mpr hxy) (show 0 < 1 - x - y by linarith [hy.2])
    nlinarith only [hGap]
  have hSqrt := Real.sqrt_lt_sqrt (mul_nonneg hx.1 (show 0 ≤ 1 - x by linarith [hx.2])) hProd
  exact h2_strictMonoOn (hArg y) (hArg x) (sub_lt_sub_left hSqrt _)

private theorem rate_one_pos {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) : 0 < R1 z := by
  rw [R1_eq_MRRW1_q hz₀, ← mrrw1_half]
  have hq := qParam_lt_half hz₀ hz₁
  exact mrrw1_strictAnti ⟨(qParam_pos hz₀).le, hq.le⟩ ⟨by norm_num, le_rfl⟩ hq

/-- Pass to the target rate from strictly smaller rates, taking the distance
parameter down to the inverse MRRW cutoff. This includes the threshold itself. -/
private theorem F_plus_le_cd_line {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR₁ : R1 z ≤ R) (hRlt : R < 1) : F_plus z R ≤ aParam z - R := by
  by_cases hHigh : aParam z < R
  · exact F_plus_le_above_aParam hz₀ hz₁ hHigh
  have hR₀ := (rate_one_pos hz₀ hz₁).trans_le hR₁
  obtain ⟨d, hd, hdR⟩ := exists_mrrw_inverse_le_q hz₀ hR₁ hRlt
  have hdHalf : d < 1 / 2 := hd.2.trans_lt (qParam_lt_half hz₀ hz₁)
  let U (e : ℝ) := Gz z (max (qParam z) e) - MRRW1 e
  have hU : U d = aParam z - R := by
    dsimp only [U]
    rw [max_eq_left hd.2, Gz_at_q hz₀, hdR]
  have hG : Continuous (Gz z) := by
    unfold Gz
    exact ((continuous_const.mul continuous_id).add continuous_const).sub continuous_h2
  have hMRRW : Continuous MRRW1 := by
    unfold MRRW1
    exact continuous_h2.comp (by fun_prop)
  have hContinuous : Continuous U := (hG.comp (continuous_const.max continuous_id)).sub hMRRW
  have hClosure : d ∈ closure (Ioo d (1 / 2)) := by
    rw [closure_Ioo hdHalf.ne]
    exact ⟨le_rfl, hdHalf.le⟩
  haveI : (𝓝[Ioo d (1 / 2)] d).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  have hFeasible : ∀ᶠ n : ℕ in atTop, ∃ A, DelsarteFeasible n (Mn n R : ℝ) A :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => delsarteFeasible_ceil hn hR₀ hRlt.le
  apply le_of_forall_gt_imp_ge_of_dense
  intro L hL
  have hULimit : U d < L := by rw [hU]; exact hL
  have hNear : ∀ᶠ e in 𝓝[Ioo d (1 / 2)] d, U e < L :=
    hContinuous.continuousWithinAt.tendsto.eventually (Iio_mem_nhds hULimit)
  have hLarger : ∀ᶠ e in 𝓝[Ioo d (1 / 2)] d, e ∈ Ioo d (1 / 2) := self_mem_nhdsWithin
  obtain ⟨e, he, hUL⟩ := (hLarger.and hNear).exists
  have hdMem : d ∈ Icc (0 : ℝ) (1 / 2) := ⟨hd.1, hdHalf.le⟩
  have heMem : e ∈ Icc (0 : ℝ) (1 / 2) := ⟨hd.1.trans he.1.le, he.2.le⟩
  have hr₀ : 0 < MRRW1 e := by
    rw [← mrrw1_half]
    exact mrrw1_strictAnti heMem ⟨by norm_num, le_rfl⟩ he.2
  have hrR : MRRW1 e < R := by
    rw [← hdR]
    exact mrrw1_strictAnti hdMem heMem he.1
  have hSDBound := isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0 : ℕ)).mono
    fun _ hn => normalized_SD_upper hn hz₀ hz₁.le hr₀ (hrR.trans hRlt).le)
  have hCD : FD_plus z (MRRW1 e) ≤ U e :=
    FD_plus_christoffelDarboux_bound hz₀ hz₁ ⟨hr₀, hrR.trans hRlt⟩ heMem rfl
  have hCode := F_plus_le_of_smaller_rate_SD_limsup hz₀ hz₁.le hr₀ hrR hFeasible hSDBound hCD
  have hL₀ : 0 ≤ L := (sub_nonneg.mpr (le_of_not_gt hHigh)).trans hL.le
  exact hCode.trans (max_le hL₀ hUL.le)

/-- The exact indexed-code energy line holds throughout `[R₁, 1)`. -/
theorem F_christoffelDarboux_saturation {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR₁ : R1 z ≤ R) (hRlt : R < 1) :
    F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R := by
  have hR₀ := (rate_one_pos hz₀ hz₁).trans_le hR₁
  have hBounds := (eventually_gt_atTop (0 : ℕ)).mono fun _ hn =>
    normalized_SzStar_bounds hz₀ hz₁.le hR₀ hn
  have hOrder : F_minus z R ≤ F_plus z R :=
    liminf_le_limsup (isBoundedUnder_of_eventually_le (hBounds.mono fun _ h => h.2))
      (isBoundedUnder_of_eventually_ge (hBounds.mono fun _ h => h.1))
  have hLower := aParam_sub_rate_le_F_minus hz₀ hz₁.le hR₀
  have hUpper := F_plus_le_cd_line hz₀ hz₁ hR₁ hRlt
  exact ⟨le_antisymm (hOrder.trans hUpper) hLower, le_antisymm hUpper (hLower.trans hOrder)⟩

/-- The Delsarte and indexed-code limits all agree on the unconditional line. -/
theorem christoffelDarboux_energy_saturation {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR₁ : R1 z ≤ R) (hRlt : R < 1) : FD_minus z R = aParam z - R ∧
    FD_plus z R = aParam z - R ∧ F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R := by
  have hR₀ := (rate_one_pos hz₀ hz₁).trans_le hR₁
  obtain ⟨hFDm, hFDp⟩ := FD_christoffelDarboux_saturation hz₀ hz₁ ⟨hR₀, hRlt⟩ hR₁
  exact ⟨hFDm, hFDp, F_christoffelDarboux_saturation hz₀ hz₁ hR₁ hRlt⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``mrrw1_half, ``mrrw1_strictAnti, ``F_christoffelDarboux_saturation,
      ``christoffelDarboux_energy_saturation] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
