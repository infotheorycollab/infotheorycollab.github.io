import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Lean.Util.CollectAxioms

/-! # Exact BEC threshold and rational certificates for its bracket -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

private theorem tau1_eq_half_sub {z : ℝ} (hz : 0 ≤ z) :
    tau1 z = 1 / 2 - Real.sqrt z / (1 + z) := by
  have hden : 1 + z ≠ 0 := by positivity
  unfold tau1
  field_simp [hden]
  nlinarith only [Real.sq_sqrt hz]

private theorem tau1_mem_Ioo {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    tau1 z ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hs : Real.sqrt z < 1 := by rw [Real.sqrt_lt' zero_lt_one]; nlinarith
  constructor
  · unfold tau1
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by positivity)
  · rw [tau1_eq_half_sub hz₀.le]
    exact sub_lt_self _ (div_pos (Real.sqrt_pos.mpr hz₀) (by positivity))

/-- The actual MRRW anchor lies in the interior of the rate interval. -/
theorem R1_mem_Ioo {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) : R1 z ∈ Ioo (0 : ℝ) 1 := by
  have hp := tau1_mem_Ioo hz₀ hz₁
  have hp₁ : tau1 z < 1 := hp.2.trans (by norm_num)
  unfold R1 h2
  exact ⟨div_pos (Real.binEntropy_pos hp.1 hp₁) log2_pos_log2,
    (div_lt_one log2_pos_log2).mpr
      (Real.binEntropy_lt_log_two.mpr (by
        intro h
        have hl := hp.2
        rw [h] at hl
        norm_num at hl))⟩

private theorem lower_tau1_of_square {z p : ℝ} (hz : 0 ≤ z) (hp : p ≤ 1 / 2)
    (h : z ≤ ((1 / 2 - p) * (1 + z)) ^ 2) : p ≤ tau1 z := by
  have hden : 0 < 1 + z := by positivity
  rw [tau1_eq_half_sub hz, le_sub_comm, div_le_iff₀ hden]
  apply (sq_le_sq₀ (Real.sqrt_nonneg z) (mul_nonneg (sub_nonneg.mpr hp) hden.le)).mp
  rwa [Real.sq_sqrt hz]

private theorem upper_tau1_of_square {z p : ℝ} (hz : 0 ≤ z) (hp : p ≤ 1 / 2)
    (h : ((1 / 2 - p) * (1 + z)) ^ 2 ≤ z) : tau1 z ≤ p := by
  have hden : 0 < 1 + z := by positivity
  rw [tau1_eq_half_sub hz, sub_le_comm, le_div_iff₀ hden]
  apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hp) hden.le) (Real.sqrt_nonneg z)).mp
  rwa [Real.sq_sqrt hz]

private theorem log_interval (y : ℝ) (n : ℕ) (hy : |1 - y| < 1) :
    let p := -(∑ i ∈ Finset.range n, (1 - y) ^ (i + 1) / (i + 1))
    let e := |1 - y| ^ (n + 1) / (1 - |1 - y|)
    p - e ≤ Real.log y ∧ Real.log y ≤ p + e := by
  have h := Real.abs_log_sub_add_sum_range_le hy n
  rw [sub_sub_cancel] at h
  dsimp only
  exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩

private def scaledBecGap (z p : ℝ) : ℝ :=
  (1 / 2 - 5 * p) * Real.log 2 - Real.log (1 + z) / 2 +
    p * Real.log (32 * p) + (1 - p) * Real.log (1 - p)

private theorem scaledBecGap_eq {z p : ℝ} (hp : 0 < p) :
    (aParam z / 2 - h2 p) * Real.log 2 = scaledBecGap z p := by
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h2_eq, aParam, scaledBecGap, Real.log_mul (by norm_num) hp.ne', h32]
  unfold log2
  field_simp [log2_pos_log2.ne']
  ring

private theorem h2_le_R1_of_lower {z p : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) (hp₀ : 0 ≤ p)
    (hp : p ≤ tau1 z) : h2 p ≤ R1 z := by
  have hτ := tau1_mem_Ioo hz₀ hz₁
  exact h2_strictMonoOn.monotoneOn ⟨hp₀, hp.trans hτ.2.le⟩ ⟨hτ.1.le, hτ.2.le⟩ hp

private theorem R1_le_h2_of_upper {z p : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) (hp₁ : p ≤ 1 / 2)
    (hp : tau1 z ≤ p) : R1 z ≤ h2 p := by
  have hτ := tau1_mem_Ioo hz₀ hz₁
  exact h2_strictMonoOn.monotoneOn ⟨hτ.1.le, hτ.2.le⟩ ⟨hτ.1.le.trans hp, hp₁⟩ hp

private theorem bec_gap_at_root_lower : aParam 0.44550029 / 2 - R1 0.44550029 < 0 := by
  let z : ℝ := 0.44550029
  let p : ℝ := 0.038251160723
  change aParam z / 2 - R1 z < 0
  have hA : 0.368455483092 ≤ Real.log (1 + z) := by
    refine le_trans ?_ (log_interval (1 + z) 32 (by norm_num [z, p])).1
    norm_num [z, p, Finset.sum_range_succ]
  have hB : Real.log (32 * p) ≤ 0.202154529330 := by
    refine le_trans (log_interval (32 * p) 20 (by norm_num [z, p])).2 ?_
    norm_num [z, p, Finset.sum_range_succ]
  have hC : Real.log (1 - p) ≤ (-0.039001944236 : ℝ) := by
    refine le_trans (log_interval (1 - p) 12 (by norm_num [z, p])).2 ?_
    norm_num [z, p, Finset.sum_range_succ]
  have hGap : scaledBecGap z p < 0 * Real.log 2 := by
    norm_num only [scaledBecGap, z, p] at hA hB hC ⊢
    linarith only [hA, hB, hC, Real.log_two_lt_d9]
  rw [← scaledBecGap_eq (by norm_num [p] : 0 < p)] at hGap
  have hBound : aParam z / 2 - h2 p < 0 := lt_of_mul_lt_mul_right hGap log2_pos_log2.le
  have hτ : p ≤ tau1 z := lower_tau1_of_square (by norm_num [z]) (by norm_num [p]) (by norm_num [z, p])
  have hR := h2_le_R1_of_lower (by norm_num [z] : 0 < z) (by norm_num [z]) (by norm_num [p]) hτ
  exact (sub_le_sub_left hR (aParam z / 2)).trans_lt hBound

private theorem bec_gap_at_root_upper : 0 < aParam 0.44550030 / 2 - R1 0.44550030 := by
  let z : ℝ := 0.44550030
  let p : ℝ := 0.038251158736
  change 0 < aParam z / 2 - R1 z
  have hA : Real.log (1 + z) ≤ 0.368455490020 := by
    refine le_trans (log_interval (1 + z) 32 (by norm_num [z, p])).2 ?_
    norm_num [z, p, Finset.sum_range_succ]
  have hB : 0.202154477382 ≤ Real.log (32 * p) := by
    refine le_trans ?_ (log_interval (32 * p) 20 (by norm_num [z, p])).1
    norm_num [z, p, Finset.sum_range_succ]
  have hC : (-0.039001942171 : ℝ) ≤ Real.log (1 - p) := by
    refine le_trans ?_ (log_interval (1 - p) 12 (by norm_num [z, p])).1
    norm_num [z, p, Finset.sum_range_succ]
  have hGap : 0 * Real.log 2 < scaledBecGap z p := by
    norm_num only [scaledBecGap, z, p] at hA hB hC ⊢
    linarith only [hA, hB, hC, Real.log_two_gt_d9]
  rw [← scaledBecGap_eq (by norm_num [p] : 0 < p)] at hGap
  have hBound : 0 < aParam z / 2 - h2 p := lt_of_mul_lt_mul_right hGap log2_pos_log2.le
  have hτ : tau1 z ≤ p := upper_tau1_of_square (by norm_num [z]) (by norm_num [p]) (by norm_num [z, p])
  have hR := R1_le_h2_of_upper (by norm_num [z] : 0 < z) (by norm_num [z]) (by norm_num [p]) hτ
  exact hBound.trans_le (sub_le_sub_left hR (aParam z / 2))

private theorem bec_gap_at_nine_twenty_lower : 0.0018948 ≤ aParam (9 / 20) / 2 - R1 (9 / 20) := by
  let z : ℝ := (9 / 20)
  let p : ℝ := 0.037365246035
  change 0.0018948 ≤ aParam z / 2 - R1 z
  have hA : Real.log (1 + z) ≤ 0.371563556439 := by
    refine le_trans (log_interval (1 + z) 32 (by norm_num [z, p])).2 ?_
    norm_num [z, p, Finset.sum_range_succ]
  have hB : 0.178721645816 ≤ Real.log (32 * p) := by
    refine le_trans ?_ (log_interval (32 * p) 20 (by norm_num [z, p])).1
    norm_num [z, p, Finset.sum_range_succ]
  have hC : (-0.038081218501 : ℝ) ≤ Real.log (1 - p) := by
    refine le_trans ?_ (log_interval (1 - p) 12 (by norm_num [z, p])).1
    norm_num [z, p, Finset.sum_range_succ]
  have hGap : 0.0018948 * Real.log 2 ≤ scaledBecGap z p := by
    norm_num only [scaledBecGap, z, p] at hA hB hC ⊢
    linarith only [hA, hB, hC, Real.log_two_gt_d9]
  rw [← scaledBecGap_eq (by norm_num [p] : 0 < p)] at hGap
  have hBound : 0.0018948 ≤ aParam z / 2 - h2 p := le_of_mul_le_mul_right hGap log2_pos_log2
  have hτ : tau1 z ≤ p := upper_tau1_of_square (by norm_num [z]) (by norm_num [p]) (by norm_num [z, p])
  have hR := R1_le_h2_of_upper (by norm_num [z] : 0 < z) (by norm_num [z]) (by norm_num [p]) hτ
  exact hBound.trans (sub_le_sub_left hR (aParam z / 2))

private theorem bec_gap_at_nine_twenty_upper : aParam (9 / 20) / 2 - R1 (9 / 20) ≤ 0.0018949 := by
  let z : ℝ := (9 / 20)
  let p : ℝ := 0.037365246034
  change aParam z / 2 - R1 z ≤ 0.0018949
  have hA : 0.371563556425 ≤ Real.log (1 + z) := by
    refine le_trans ?_ (log_interval (1 + z) 32 (by norm_num [z, p])).1
    norm_num [z, p, Finset.sum_range_succ]
  have hB : Real.log (32 * p) ≤ 0.178721645790 := by
    refine le_trans (log_interval (32 * p) 20 (by norm_num [z, p])).2 ?_
    norm_num [z, p, Finset.sum_range_succ]
  have hC : Real.log (1 - p) ≤ (-0.038081218499 : ℝ) := by
    refine le_trans (log_interval (1 - p) 12 (by norm_num [z, p])).2 ?_
    norm_num [z, p, Finset.sum_range_succ]
  have hGap : scaledBecGap z p ≤ 0.0018949 * Real.log 2 := by
    norm_num only [scaledBecGap, z, p] at hA hB hC ⊢
    linarith only [hA, hB, hC, Real.log_two_lt_d9]
  rw [← scaledBecGap_eq (by norm_num [p] : 0 < p)] at hGap
  have hBound : aParam z / 2 - h2 p ≤ 0.0018949 := le_of_mul_le_mul_right hGap log2_pos_log2
  have hτ : p ≤ tau1 z := lower_tau1_of_square (by norm_num [z]) (by norm_num [p]) (by norm_num [z, p])
  have hR := h2_le_R1_of_lower (by norm_num [z] : 0 < z) (by norm_num [z]) (by norm_num [p]) hτ
  exact (sub_le_sub_left hR (aParam z / 2)).trans hBound

/-- An outward rational enclosure of the printed positive gap at `z = 9/20`. -/
theorem bec_gap_at_nine_twenty :
    aParam (9 / 20) / 2 - R1 (9 / 20) ∈ Icc (0.0018948 : ℝ) 0.0018949 :=
  ⟨bec_gap_at_nine_twenty_lower, bec_gap_at_nine_twenty_upper⟩

/-- The BEC threshold is the unique interior solution of the printed equation,
with the same strict rational bracket as the paper. -/
theorem bec_transfer_threshold_root :
    ∃ ζ ∈ Ioo (0.44550029 : ℝ) 0.44550030, R1 ζ = aParam ζ / 2 ∧
      ∀ z ∈ Ioo (0 : ℝ) 1, R1 z = aParam z / 2 ↔ z = ζ := by
  let f (z : ℝ) := aParam z / 2 - R1 z
  let a : ℝ := 0.44550029
  let b : ℝ := 0.44550030
  have hInv : ∀ z ∈ Icc a b, 1 + z ≠ 0 := by
    intro z hz
    have hz₀ : 0 < z := (show 0 < a by norm_num [a]).trans_le hz.1
    positivity
  have hOneZ : ContinuousOn (fun z : ℝ => 1 + z) (Icc a b) := by fun_prop
  have hAz : ContinuousOn aParam (Icc a b) := by
    unfold aParam log2
    exact continuousOn_const.sub ((hOneZ.log hInv).div_const (Real.log 2))
  have hTau : ContinuousOn tau1 (Icc a b) := by
    unfold tau1
    refine (show ContinuousOn (fun z : ℝ => (1 - Real.sqrt z) ^ 2) (Icc a b) by fun_prop).div
      (by fun_prop) ?_
    exact fun z hz => mul_ne_zero (by norm_num) (hInv z hz)
  have hF : ContinuousOn f (Icc a b) := (hAz.div_const 2).sub (continuous_h2.comp_continuousOn hTau)
  have hSigns : (0 : ℝ) ∈ Ioo (f a) (f b) := ⟨bec_gap_at_root_lower, bec_gap_at_root_upper⟩
  obtain ⟨ζ, hζ, hZero⟩ := intermediate_value_Ioo (show a ≤ b by norm_num [a, b]) hF hSigns
  have hRoot : R1 ζ = aParam ζ / 2 := by change aParam ζ / 2 - R1 ζ = 0 at hZero; linarith
  have hζDomain : ζ ∈ Ioo (0 : ℝ) 1 := ⟨(show 0 < a by norm_num [a]).trans hζ.1,
    hζ.2.trans (show b < 1 by norm_num [b])⟩
  refine ⟨ζ, hζ, hRoot, fun z hz => ⟨?_, fun h => h ▸ hRoot⟩⟩
  intro h
  apply R1_div_az_strict_anti.injOn hz hζDomain
  have hRatio {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hEq : R1 x = aParam x / 2) :
      R1 x / aParam x = 1 / 2 := by
    apply (div_eq_iff (aParam_pos hx.1 hx.2).ne').mpr
    linarith
  exact (hRatio hz h).trans (hRatio hζDomain hRoot).symm

/-- The point certificate and monotonicity give the BEC anchor condition at
all real erasure probabilities in the printed interval. -/
theorem bec_R1_le_half_cutoff {z : ℝ} (hz₀ : 9 / 20 ≤ z) (hz₁ : z < 1) :
    R1 z ≤ aParam z / 2 := by
  apply (biso_transfer_monotone_propagation (by norm_num) (by norm_num) hz₁ hz₀).2
  linarith only [bec_gap_at_nine_twenty.1]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``R1_mem_Ioo, ``bec_gap_at_nine_twenty, ``bec_transfer_threshold_root,
      ``bec_R1_le_half_cutoff] do
    let extra := (← collectAxioms decl).filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
