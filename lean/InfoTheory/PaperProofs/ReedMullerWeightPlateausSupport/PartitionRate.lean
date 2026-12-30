import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ErasureSpectrum

/-! Logarithmic normalization and the below/above critical tilt identities. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology BigOperators Classical
open CssStabilizerGvBarriers

noncomputable def binaryLog (x : ℝ) := Real.log x / Real.log 2

noncomputable def criticalTilt (R : ℝ) : ℝ := (2:ℝ)^(1-R)-1

noncomputable def limitingFreeEnergy (R z : ℝ) : ℝ :=
  max 0 (R-1 + binaryLog (1+z))

theorem binaryLog_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    binaryLog x ≤ binaryLog y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

theorem binaryLog_rpow_two (x : ℝ) : binaryLog ((2:ℝ)^x) = x := by
  unfold binaryLog
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
  exact mul_div_cancel_right₀ x (Real.log_pos (by norm_num)).ne'

theorem two_rpow_binaryLog {x : ℝ} (hx : 0 < x) : (2:ℝ)^(binaryLog x) = x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), binaryLog, mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne', Real.exp_log hx]

theorem criticalTilt_range {R : ℝ} (hR : R ∈ Ioo 0 1) : criticalTilt R ∈ Ioo 0 1 := by
  have hlow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (show (0:ℝ) < 1-R by linarith [hR.2])
  have hhigh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (show 1-R < (1:ℝ) by linarith [hR.1])
  rw [Real.rpow_zero] at hlow
  rw [Real.rpow_one] at hhigh
  exact ⟨by unfold criticalTilt; linarith, by unfold criticalTilt; linarith⟩

theorem binaryLog_one_add_criticalTilt (R : ℝ) :
    binaryLog (1 + criticalTilt R) = 1-R := by
  rw [criticalTilt, show 1 + ((2:ℝ)^(1-R)-1) = (2:ℝ)^(1-R) by ring,
    binaryLog_rpow_two]

theorem codeRate_dual {n : ℕ} (hn : 0 < n) (C : BitSubspace n) :
    codeRate (bitDual C) = 1 - codeRate C := by
  have hf : Module.finrank (ZMod 2) C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using (Submodule.finrank_le C)
  unfold codeRate
  rw [bitDual_dim, Nat.cast_sub hf]
  field_simp [(show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')]

theorem normalized_partition_nonneg {n : ℕ} (C : BitSubspace n) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ normalizedLogPartition C z :=
  div_nonneg (div_nonneg (Real.log_nonneg (binWeightEnum_ge_one C hz))
    (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _)

theorem normalized_partition_mono {n : ℕ} (C : BitSubspace n)
    {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') :
    normalizedLogPartition C z ≤ normalizedLogPartition C z' :=
  div_le_div_of_nonneg_right
    (binaryLog_mono (zero_lt_one.trans_le (binWeightEnum_ge_one C hz))
      (binWeightEnum_mono_z C hz hzz)) (Nat.cast_nonneg _)

theorem partition_at_one {n : ℕ} {C : BitSubspace n} :
    normalizedLogPartition C 1 = codeRate C := by
  classical
  have hcard : (Fintype.card C : ℝ) = (2:ℝ)^Module.finrank (ZMod 2) C := by
    exact_mod_cast ((Nat.card_eq_fintype_card (α := C)).symm.trans (bitSubspace_card C))
  unfold normalizedLogPartition codeRate binWeightEnum
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hcard, ← Real.rpow_natCast]
  change binaryLog ((2:ℝ)^((Module.finrank (ZMod 2) C : ℕ):ℝ)) / n = _
  rw [binaryLog_rpow_two]

theorem normalized_macwilliams {n : ℕ} (hn : 0 < n) (C : BitSubspace n)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    normalizedLogPartition C z =
      codeRate C - 1 + binaryLog (1+z) + normalizedLogPartition (bitDual C) (cssT z) := by
  have hzT : 0 ≤ cssT z := div_nonneg (sub_nonneg.mpr hz1) (by positivity)
  have henum : 0 < binWeightEnum (bitDual C) (cssT z) :=
    zero_lt_one.trans_le (binWeightEnum_ge_one _ hzT)
  have hd := macwilliams_bin (bitDual C) hz
  rw [bitDual_bitDual] at hd
  unfold normalizedLogPartition binaryLog codeRate
  rw [hd, Real.log_mul (by positivity) henum.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_pow,
    bitDual_dim]
  have hf : Module.finrank (ZMod 2) C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using (Submodule.finrank_le C)
  rw [Nat.cast_sub hf]
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne', (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  <;> ring

theorem subcritical_tilt_from_erasure (hQ2 : Q2ErasureBound)
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} {R : ℝ} (hR : R ∈ Ioo 0 1)
    (hN : Tendsto N atTop atTop)
    (hdec : ∀ p ∈ Ioo (0:ℝ) (1-R), ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      bitMapErasure (C m) p ≤ (N m : ℝ) ^ (-δ))
    {z : ℝ} (hz : z ∈ Ioo 0 (criticalTilt R)) :
    Tendsto (fun m => normalizedLogPartition (C m) z) atTop (𝓝 0) := by
  let p := binaryLog (1+z)
  have hp₀ : 0 < p := div_pos (Real.log_pos (by linarith [hz.1])) (Real.log_pos (by norm_num))
  have hpR : p < 1-R := by
    rw [← binaryLog_one_add_criticalTilt R]
    apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
    exact Real.log_lt_log (by linarith [hz.1]) (by linarith [hz.2])
  have hp₁ : p < 1 := by linarith [hR.1]
  obtain ⟨δ,hδ,hd⟩ := hdec p ⟨hp₀,hpR⟩
  have h := subcritical_partition_tendsto hQ2 hN ⟨hp₀,hp₁⟩ hδ hd
  have he : (2:ℝ)^p-1 = z := by
    rw [two_rpow_binaryLog (by linarith [hz.1])]
    ring
  simpa only [he] using h

open Lean in
run_cmd do
  for name in #[``binaryLog_mono, ``binaryLog_rpow_two, ``two_rpow_binaryLog,
      ``criticalTilt_range, ``binaryLog_one_add_criticalTilt, ``codeRate_dual,
      ``normalized_partition_nonneg, ``normalized_partition_mono, ``partition_at_one,
      ``normalized_macwilliams, ``subcritical_tilt_from_erasure] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
