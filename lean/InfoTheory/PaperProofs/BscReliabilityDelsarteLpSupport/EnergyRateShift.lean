import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyExponentBounds
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergySubcode
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Puncturing at two rates and two blocklengths -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter
open scoped Topology

private def energyExponent (z R : ℝ) (n : ℕ) : ℝ :=
  -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))

private theorem energyExponent_puncture {z r R : ℝ} {n m : ℕ}
    (hz : 0 < z) (hz₁ : z ≤ 1) (hr : 0 < r) (hR : 0 < R)
    (hn : 0 < n) (hnm : n ≤ m) (hRate : (n : ℝ) * R ≤ (m : ℝ) * r) :
    ((m : ℝ) / (n : ℝ)) * energyExponent z r m -
        bParam z * ((m : ℝ) / (n : ℝ) - 1) ≤ energyExponent z R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hm : 0 < n + k := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < ((n + k : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have hL := Mn_ge_two hn hR
  have hM := Mn_ge_two hm hr
  have hSize : Mn n R ≤ Mn (n + k) r :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hRate)
  have hShort : 0 < SzStar z n (Mn n R) :=
    (div_pos (pow_pos hz n) (Nat.cast_pos.mpr (by omega))).trans_le (SzStar_lower hz hz₁ hL)
  have hLong : 0 < SzStar z (n + k) (Mn (n + k) r) :=
    (div_pos (pow_pos hz (n + k)) (Nat.cast_pos.mpr (by omega))).trans_le (SzStar_lower hz hz₁ hM)
  have hLog := log2_le_log2 hShort (SzStar_puncture_and_shrink hz hz₁ hL hSize (k := k))
  rw [log2_div hLong.ne' (pow_pos hz k).ne', log2_pow] at hLog
  have hCancel : ((n + k : ℕ) : ℝ) / (n : ℝ) * (-(1 / ((n + k : ℕ) : ℝ))) = -(1 / (n : ℝ)) := by
    field_simp [hn'.ne', hm'.ne']
  have hOffset : ((n + k : ℕ) : ℝ) / (n : ℝ) - 1 = (k : ℝ) / (n : ℝ) := by
    push_cast
    rw [add_div, div_self hn'.ne', add_sub_cancel_left]
  unfold energyExponent bParam
  rw [← mul_assoc, hCancel, hOffset]
  have hScaled := mul_le_mul_of_nonneg_left hLog (one_div_pos.mpr hn').le
  simp only [div_eq_mul_inv, one_mul] at hScaled ⊢
  nlinarith only [hScaled]

private theorem energyExponent_puncture_rounded {z r R : ℝ} {n m : ℕ}
    (hz : 0 < z) (hz₁ : z ≤ 1) (hr : 0 < r) (hR : r < R) (hn : 0 < n)
    (hLo : (R / r) * (n : ℝ) ≤ (m : ℝ))
    (hHi : (m : ℝ) ≤ (R / r) * ((n : ℝ) + 1)) :
    (R / r) * energyExponent z r m - bParam z * (R / r - 1) -
        ((R / r) * (bParam z + r + 1)) / (n : ℝ) ≤ energyExponent z R n := by
  let a := R / r
  let D := bParam z + r + 1
  have ha : 1 ≤ a := (le_div_iff₀ hr).mpr (by linarith)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_right ha hn'.le
    rw [one_mul] at h
    exact h.trans hLo
  have hnm : n ≤ m := by exact_mod_cast hnm'
  have hRate : (n : ℝ) * R ≤ (m : ℝ) * r := by
    have h := mul_le_mul_of_nonneg_right hLo hr.le
    have hMul : (R / r) * (n : ℝ) * r = (n : ℝ) * R := by field_simp
    rwa [hMul] at h
  have hBound := energyExponent_puncture hz hz₁ hr (hr.trans hR) hn hnm hRate
  have hD : 0 ≤ D := by
    have hlog : log2 z ≤ 0 := by simpa only [log2_one] using log2_le_log2 hz hz₁
    unfold D bParam
    linarith
  let x := energyExponent z r m
  have hx : -(r + 1) ≤ x := (normalized_SzStar_bounds hz hz₁ hr (hn.trans_le hnm)).1
  have hδ₀ : 0 ≤ (m : ℝ) / (n : ℝ) - a := sub_nonneg.mpr ((le_div_iff₀ hn').mpr hLo)
  have hδ₁ : (m : ℝ) / (n : ℝ) - a ≤ a / (n : ℝ) := by
    have h := (div_le_div_of_nonneg_right hHi hn'.le)
    rw [mul_add, add_div, mul_one, mul_div_cancel_right₀ _ hn'.ne'] at h
    linarith
  have hProd := mul_le_mul_of_nonneg_left (show -D ≤ x - bParam z by dsimp [D]; linarith) hδ₀
  have hCap := mul_le_mul_of_nonneg_right hδ₁ hD
  change ((m : ℝ) / (n : ℝ)) * x - bParam z * ((m : ℝ) / (n : ℝ) - 1) ≤ _ at hBound
  change a * x - bParam z * (a - 1) - (a * D) / (n : ℝ) ≤ _
  simp only [div_eq_mul_inv] at hProd hCap hBound ⊢
  nlinarith only [hProd, hCap, hBound]

private theorem energyExponent_eventual_bounds {z R : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, -(R + 1) ≤ energyExponent z R n ∧ energyExponent z R n ≤ bParam z + R + 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using normalized_SzStar_bounds hz hz₁ hR hn

private theorem energy_rate_rounding_ceil {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    a * (n : ℝ) ≤ (Nat.ceil (a * (n : ℝ)) : ℝ) ∧
      (Nat.ceil (a * (n : ℝ)) : ℝ) ≤ a * ((n : ℝ) + 1) := by
  have hNonneg : 0 ≤ a * (n : ℝ) := mul_nonneg (zero_le_one.trans ha) (Nat.cast_nonneg _)
  exact ⟨Nat.le_ceil _, by nlinarith [Nat.ceil_lt_add_one hNonneg]⟩

private theorem energy_rate_rounding_floor {a : ℝ} (ha : 0 < a) (m : ℕ) :
    a * (Nat.floor ((m : ℝ) / a) : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ a * ((Nat.floor ((m : ℝ) / a) : ℝ) + 1) := by
  have hNonneg : 0 ≤ (m : ℝ) / a := div_nonneg (Nat.cast_nonneg _) ha.le
  exact ⟨by simpa [mul_comm] using (le_div_iff₀ ha).mp (Nat.floor_le hNonneg),
    by simpa [mul_comm] using ((div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)).le⟩

private theorem tendsto_const_div_blocklength (K : ℝ) :
    Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using hNat.inv_tendsto_atTop.const_mul K

/-- Comparing two rates by rounded punctures for both limit conventions. -/
theorem energy_exponents_rate_comparison {z r R : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1)
    (hr : 0 < r) (hR : r < R) :
    (R / r) * F_minus z r - bParam z * (R / r - 1) ≤ F_minus z R ∧
      (R / r) * F_plus z r - bParam z * (R / r - 1) ≤ F_plus z R := by
  let a := R / r
  let b := bParam z
  let K := a * (b + r + 1)
  let u := energyExponent z r
  let v := energyExponent z R
  have ha : 0 < a := div_pos (hr.trans hR) hr
  have ha₁ : 1 ≤ a := (le_div_iff₀ hr).mpr (by linarith)
  have huBoth := energyExponent_eventual_bounds hz hz₁ hr
  have hvBoth := energyExponent_eventual_bounds hz hz₁ (hr.trans hR)
  have huLo := isBoundedUnder_of_eventually_ge (huBoth.mono (fun _ h => h.1))
  have hvLo := isBoundedUnder_of_eventually_ge (hvBoth.mono (fun _ h => h.1))
  have hvHi := isBoundedUnder_of_eventually_le (hvBoth.mono (fun _ h => h.2))
  constructor
  · change a * liminf u atTop - b * (a - 1) ≤ liminf v atTop
    refine (le_liminf_iff' hvHi.isCobounded_flip hvLo).mpr fun y hy => ?_
    let q := (y + b * (a - 1)) / a
    have hq : q < liminf u atTop := (div_lt_iff₀ ha).mpr (by linarith)
    obtain ⟨s, hqs, hs⟩ := exists_between hq
    have hGap : 0 < a * s - b * (a - 1) - y := by
      have hqs' : y + b * (a - 1) < s * a := (div_lt_iff₀ ha).mp hqs
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hs huLo)
    have hErr := (tendsto_const_div_blocklength K).eventually (Iio_mem_nhds hGap)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ), hErr] with n hnN hn hErrn
    let m := Nat.ceil (a * (n : ℝ))
    obtain ⟨hl, hh⟩ := energy_rate_rounding_ceil ha₁ n
    have hnm' : (n : ℝ) ≤ m := by
      calc
        _ ≤ a * (n : ℝ) := by simpa using mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg n)
        _ ≤ _ := hl
    have hnm : n ≤ m := by exact_mod_cast hnm'
    have hu := hN m (hnN.trans hnm)
    have hp := energyExponent_puncture_rounded hz hz₁ hr hR hn hl hh
    change a * u m - b * (a - 1) - K / (n : ℝ) ≤ v n at hp
    change K / (n : ℝ) < a * s - b * (a - 1) - y at hErrn
    have hy' : y ≤ a * u m - b * (a - 1) - K / (n : ℝ) := by
      linarith only [hErrn, mul_le_mul_of_nonneg_left hu.le ha.le]
    exact hy'.trans hp
  · change a * limsup u atTop - b * (a - 1) ≤ limsup v atTop
    refine (le_limsup_iff' hvLo.isCobounded_flip hvHi).mpr fun y hy => ?_
    let q := (y + b * (a - 1)) / a
    have hq : q < limsup u atTop := (div_lt_iff₀ ha).mpr (by linarith)
    obtain ⟨s, hqs, hs⟩ := exists_between hq
    have hGap : 0 < a * s - b * (a - 1) - y := by
      have hqs' : y + b * (a - 1) < s * a := (div_lt_iff₀ ha).mp hqs
      linarith
    have hFreq := frequently_atTop.mp (frequently_lt_of_lt_limsup huLo.isCobounded_flip hs)
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_const_div_blocklength K).eventually (Iio_mem_nhds hGap))
    refine frequently_atTop.mpr fun N => ?_
    let L := max N (max 1 T)
    obtain ⟨m, hm, hu⟩ := hFreq (Nat.ceil (a * (L : ℝ)))
    let n := Nat.floor ((m : ℝ) / a)
    have hLm : a * (L : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have hLn : L ≤ n := Nat.le_floor ((le_div_iff₀ ha).mpr (by simpa [mul_comm] using hLm))
    have hn : 0 < n := by have : 1 ≤ L := (le_max_left 1 _).trans (le_max_right N _); omega
    have hnT : T ≤ n := ((le_max_right 1 _).trans (le_max_right N _)).trans hLn
    obtain ⟨hl, hh⟩ := energy_rate_rounding_floor ha m
    have hp := energyExponent_puncture_rounded hz hz₁ hr hR hn hl hh
    change a * u m - b * (a - 1) - K / (n : ℝ) ≤ v n at hp
    have hErr := hT n hnT
    change K / (n : ℝ) < a * s - b * (a - 1) - y at hErr
    have hy' : y ≤ a * u m - b * (a - 1) - K / (n : ℝ) := by
      linarith only [hErr, mul_le_mul_of_nonneg_left hu.le ha.le]
    exact ⟨n, (le_max_left _ _).trans hLn, hy'.trans hp⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
