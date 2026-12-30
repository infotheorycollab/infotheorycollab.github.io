import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyRateShift
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.PrunedRateBound

/-! # Removing the rate loss in the sampled pair-sum converse -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter
open scoped Topology

private theorem remove_strict_rate_gap {κ b R u v : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (f : ℝ → ℝ) (h : ∀ r, 0 < r → r < R →
      u ≤ max (f r) (κ * (f r + r)) ∧ (R / r) * f r - b * (R / r - 1) ≤ v) :
    u ≤ max v (κ * (v + R)) := by
  let B (r : ℝ) := (r / R) * v + b * (1 - r / R)
  let H (r : ℝ) := max (B r) (κ * (B r + r))
  have hH (r : ℝ) (hr : 0 < r) (hL : r < R) : u ≤ H r := by
    obtain ⟨hu, hv⟩ := h r hr hL
    have hEq : (R / r) * B r = v + b * (R / r - 1) := by
      unfold B
      field_simp [hR.ne', hr.ne']
    have hB : f r ≤ B r := by
      apply le_of_mul_le_mul_left (a := R / r) _ (div_pos hR hr)
      rw [hEq]
      linarith
    exact hu.trans (max_le_max hB (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) hκ))
  have hCont : Continuous H := by unfold H B; fun_prop
  let rseq (n : ℕ) := R * (1 - ((n : ℝ) + 2)⁻¹)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv := (tendsto_atTop_add_const_right atTop 2 hNat).inv_tendsto_atTop
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hSeq : Tendsto rseq atTop (𝓝 R) := by
    simpa only [rseq, sub_zero, mul_one, Pi.inv_apply] using (hOne.sub hInv).const_mul R
  have hLimit : Tendsto (H ∘ rseq) atTop (𝓝 (H R)) := hCont.continuousAt.tendsto.comp hSeq
  have hResult : u ≤ H R := le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hTwo : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv := inv_lt_one_of_one_lt₀ hTwo
    have hr₀ : 0 < rseq n := mul_pos hR (sub_pos.mpr hinv)
    have hlt : rseq n < R := by
      have h := mul_lt_mul_of_pos_left (show 1 - ((n : ℝ) + 2)⁻¹ < 1 by linarith [inv_pos.mpr hpos]) hR
      simpa only [rseq, mul_one] using h
    exact hH _ hr₀ hlt
  simpa only [H, B, div_self hR.ne', sub_self, one_mul, mul_zero, add_zero] using hResult

/-- Exact asymptotic comparison in Theorem 3(2), for liminf and limsup. -/
theorem sampled_pair_sum_asymptotic {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {R : ℝ}
    (hR : 0 < R) (_hR₁ : R < 1) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    (F_minus W.zCoeff R ≤ E_minus W R ∧
      E_minus W R ≤ max (F_minus W.zCoeff R) (W.kappaW * (F_minus W.zCoeff R + R))) ∧
    (F_plus W.zCoeff R ≤ E_plus W R ∧
      E_plus W R ≤ max (F_plus W.zCoeff R) (W.kappaW * (F_plus W.zCoeff R + R))) := by
  have hLower := pair_energy_exponents_le_reliability W hR hz hz₁ hκ₀ hκ₁
  have hκ : 0 ≤ W.kappaW := by linarith
  refine ⟨⟨hLower.1, remove_strict_rate_gap (b := bParam W.zCoeff) hR hκ (F_minus W.zCoeff) ?_⟩,
    ⟨hLower.2, remove_strict_rate_gap (b := bParam W.zCoeff) hR hκ (F_plus W.zCoeff) ?_⟩⟩
  · exact fun r hr hRate => ⟨(pruned_rate_asymptotic W hr hRate hz hz₁ hκ₀ hκ₁).1,
      (energy_exponents_rate_comparison hz hz₁.le hr hRate).1⟩
  · exact fun r hr hRate => ⟨(pruned_rate_asymptotic W hr hRate hz hz₁ hκ₀ hκ₁).2,
      (energy_exponents_rate_comparison hz hz₁.le hr hRate).2⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
