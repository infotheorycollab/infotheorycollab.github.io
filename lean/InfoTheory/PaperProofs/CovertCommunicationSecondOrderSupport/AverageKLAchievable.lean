import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AveragePadding
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AveragePaddedUniform
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageRateLimit
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKLOperational
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExistence

/-! Achievability at any strict point of the Gaussian-mixture KL budget. -/

open InfoTheory InfoTheory.Bridge Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v

variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z] [DecidableEq Y]

/-- A rounded, permutation-key shell padded with the all-innocent word
achieves every first-order rate below its active information coefficient. -/
theorem average_kl_achievable_target
    (hBEY : PetrovBerryEsseenFiniteIID.{u}) (hBEZ : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∀ y, 0 < B.trans false y) (hW : ∀ z, 0 < W.trans false z)
    {D χ a μ ε ε' δ L : ℝ}
    (hD_eq : D = klNats (dmcRow B true) (dmcRow B false)) (hD : 0 < D)
    (hχ_eq : χ = chiSqDivergence (dmcRow W true) (dmcRow W false)) (hχ : 0 < χ)
    (ha : 0 < a) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1)
    (he : 1-μ*(1-ε') ≤ ε) (hε : ε < 1)
    (hcover : phiMu μ a < δ) (hL : L < a/Real.sqrt χ * D) :
    ∀ᶠ n : ℕ in atTop, L * Real.sqrt n ≤
      Real.log (averageCovertMax B W n ε (averageKLCover W n δ)) := by
  let scale := a / Real.sqrt χ
  let limit := scale * D
  let T := max L (limit/2)
  let T' := (T+limit)/2
  let w := averageRoundedWeight a χ
  have hs : 0 < scale := div_pos ha (Real.sqrt_pos.mpr hχ)
  have hl : 0 < limit := mul_pos hs hD
  have ht₀ : 0 < T := (half_pos hl).trans_le (le_max_right _ _)
  have ht : T < limit := max_lt hL (by linarith)
  have ht₁ : T < T' := by dsimp [T']; linarith
  have ht₂ : T' < limit := by dsimp [T']; linarith
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let r := fun n : ℕ => μ*Real.exp (-(T*Real.sqrt (n : ℝ)))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => T*Real.sqrt (n : ℝ)) atTop atTop :=
      hroot.const_mul_atTop ht₀
    have hn : Tendsto (fun n : ℕ => -(T*Real.sqrt (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hg
    simpa only [r, Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hn).const_mul μ
  have hr₀ (n : ℕ) : 0 ≤ r n := mul_nonneg hμ.1.le (Real.exp_nonneg _)
  have hcover' := average_rounded_shell_uniform hBEZ W hW ha hμ hχ_eq hχ hcover r hr₀ hr
  obtain ⟨C,hC,N,hN⟩ := shellML_exists hBEY B hB (hD_eq ▸ hD) hε'₀ hε'₁ hs
  have hw_atTop : Tendsto w atTop atTop := averageRoundedWeight_atTop ha hχ
  have hlead := binary_rate_sqrt_limit D (binaryVariance B) ε' scale w
    (hw_atTop.eventually (eventually_ge_atTop 1)) (averageRoundedWeight_scale ha hχ)
  have hlead' : ∀ᶠ n : ℕ in atTop, T' <
      binaryRate D (binaryVariance B) ε' (w n : ℝ) / Real.sqrt (n : ℝ) :=
    hlead.eventually (lt_mem_nhds ht₂)
  have hloss : Tendsto (fun n : ℕ => C/Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hroot).const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℕ), hw_atTop.eventually (eventually_ge_atTop N),
    averageRoundedWeight_spec ha hχ, hlead', hloss.eventually_lt_const (sub_pos.mpr ht₁),
    hcover'] with n hn hwN hwBound hnLead hnLoss hnCover
  have hwLe : w n ≤ n := min_le_left _ _
  obtain ⟨M,X,hX,hsize⟩ := hN (w n) hwN n hwLe hwBound.2.1
  obtain ⟨m,p,K,enc,dec,hm,hK,hmlo,hmhi,_,hμlo,hμhi,herr,hwarden⟩ :=
    padded_shell_code B W hwLe hX hε'₁.le hμ.1 hμ.2.le
  have hnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlog : T*Real.sqrt (n : ℝ) ≤ Real.log m := by
    have ha₁ := (lt_div_iff₀ hnpos).mp hnLead
    have ha₂ := (div_lt_iff₀ hnpos).mp hnLoss
    have ha₃ := (abs_le.mp (hsize m hmlo hmhi)).1
    rw [← hD_eq] at ha₃
    linarith only [ha₁,ha₂,ha₃]
  let ν := (m : ℝ)/(m+p : ℕ)
  have hν : ν ∈ Icc (0 : ℝ) 1 := by
    have ht' : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast (show 0 < m+p by omega)
    refine ⟨div_nonneg (Nat.cast_nonneg _) ht'.le, (div_le_one ht').mpr ?_⟩
    exact_mod_cast Nat.le_add_right m p
  have heM : Real.exp (T*Real.sqrt (n : ℝ)) ≤ (m+p : ℕ) := by
    have hp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Nat.cast_pos.mpr hm)] at hp
    exact hp.trans (by exact_mod_cast Nat.le_add_right m p)
  have hclose : |ν-μ| ≤ r n := by
    rw [abs_of_nonneg (sub_nonneg.mpr hμlo)]
    refine hμhi.le.trans ?_
    change μ/(m+p : ℕ) ≤ μ*Real.exp (-(T*Real.sqrt (n : ℝ)))
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hμ.1.le (Real.exp_pos _) heM
  let R := paddedLaw (iidDist (dmcRow W false) n)
    (binaryShell (dmcRow W false) (dmcRow W true) hwLe) hν
  have hR : R.pmf = keyedWardenLaw W enc := by
    funext z
    rw [hwarden z]
    change (1-ν) * innocentWardenLaw W n z +
      ν*(binaryShell (dmcRow W false) (dmcRow W true) hwLe).pmf z = _
    ring
  have hcov : averageKLCover W n δ (keyedWardenLaw W enc) := by
    rw [← hR]
    exact (averageKLCover_iff W n δ R hW).mpr (hnCover ν hν hclose)
  have hmem : ((m+p : ℕ) : ℝ) ∈ averageCovertSizes B W n ε (averageKLCover W n δ) :=
    ⟨m+p,K,enc,dec,by omega,hK,rfl,herr.trans he,hcov⟩
  calc
    _ ≤ T * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnpos.le
    _ ≤ Real.log m := hlog
    _ ≤ Real.log (m+p : ℕ) := Real.log_le_log (Nat.cast_pos.mpr hm)
      (by exact_mod_cast Nat.le_add_right m p)
    _ ≤ _ := Real.log_le_log (by exact_mod_cast (show 0 < m+p by omega))
      (le_csSup (averageCovertSizes_bddAbove B W n hε _) hmem)

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``average_kl_achievable_target
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "average_kl_achievable_target depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
