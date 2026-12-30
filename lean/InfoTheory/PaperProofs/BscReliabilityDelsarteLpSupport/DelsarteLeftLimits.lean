import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteBinomialEnergy
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.RealizableSpectrum
import Mathlib.Topology.Order.Monotone

/-! # The indexed-code comparison with both left limits of the Delsarte program -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

private def normalizedDelsarte (z R : ℝ) (n : ℕ) : ℝ :=
  -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)

private theorem normalizedDelsarte_bounds {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    IsBoundedUnder (· ≥ ·) atTop (normalizedDelsarte z R) ∧
      IsBoundedUnder (· ≤ ·) atTop (normalizedDelsarte z R) := by
  constructor
  · apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SD_lower hn hz₀ hz₁ hR₀ hR₁).2
  · apply isBoundedUnder_of_eventually_le (a := bParam z + 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact normalized_SD_upper hn hz₀ hz₁ hR₀ hR₁

private theorem delsarte_exponents_antitone {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hR₁ : R ≤ 1) :
    AntitoneOn (FD_minus z) (Ioo 0 R) ∧ AntitoneOn (FD_plus z) (Ioo 0 R) := by
  suffices hBoth : ∀ a ∈ Ioo (0 : ℝ) R, ∀ b ∈ Ioo (0 : ℝ) R, a ≤ b →
      FD_minus z b ≤ FD_minus z a ∧ FD_plus z b ≤ FD_plus z a from
    ⟨fun a ha b hb hab => (hBoth a ha b hb hab).1,
      fun a ha b hb hab => (hBoth a ha b hb hab).2⟩
  intro a ha b hb hab
  have ha₁ := ha.2.le.trans hR₁
  have hb₁ := hb.2.le.trans hR₁
  have hFinite : ∀ᶠ n : ℕ in atTop, normalizedDelsarte z b n ≤ normalizedDelsarte z a n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hMass : (Mn n a : ℝ) ≤ Mn n b := by
      have hCeil : Mn n a ≤ Mn n b := Nat.ceil_mono
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hab (by positivity)))
      exact_mod_cast hCeil
    have hMa : (1 : ℝ) ≤ Mn n a := by
      exact_mod_cast (show 1 ≤ Mn n a from (by decide : 1 ≤ 2).trans (Mn_ge_two hn ha.1))
    have hMono := SD_mono_M hz₀.le hMa hMass (delsarteFeasible_ceil hn hb.1 hb₁)
    have hLog := log2_le_log2 (normalized_SD_lower hn hz₀ hz₁ ha.1 ha₁).1 hMono
    exact mul_le_mul_of_nonpos_left hLog (neg_nonpos.mpr (by positivity))
  obtain ⟨_, haUpper⟩ := normalizedDelsarte_bounds hz₀ hz₁ ha.1 ha₁
  obtain ⟨hbLower, _⟩ := normalizedDelsarte_bounds hz₀ hz₁ hb.1 hb₁
  exact ⟨liminf_le_liminf hFinite hbLower haUpper.isCobounded_flip,
    limsup_le_limsup hFinite hbLower.isCobounded_flip haUpper⟩

private theorem code_exponents_le_smaller_rate {z r R : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hr₀ : 0 < r) (hrR : r < R) (hCut : R ≤ aParam z) (hR₁ : R ≤ 1) :
    F_minus z R ≤ FD_minus z r ∧ F_plus z R ≤ FD_plus z r := by
  let u (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))
  have hR₀ := hr₀.trans hrR
  have hr₁ := hrR.le.trans hR₁
  obtain ⟨hLower, hUpper⟩ := normalizedDelsarte_bounds hz₀ hz₁.le hr₀ hr₁
  let gap := (aParam z - r) / 2
  have hGap : 0 < gap := half_pos (sub_pos.mpr (hrR.trans_le hCut))
  have hLarge : ∀ᶠ n : ℕ in atTop, gap < normalizedDelsarte z r n := by
    apply eventually_lt_of_lt_liminf _ hLower
    exact (half_lt_self (sub_pos.mpr (hrR.trans_le hCut))).trans_le
      (binomial_lower_Delsarte_exponents hz₀ hz₁.le hr₀ hr₁).1
  have hSmall := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (Iio_mem_nhds hGap)
  have hCompare : ∀ᶠ n : ℕ in atTop, u n ≤ normalizedDelsarte z r n := by
    filter_upwards [hLarge, hSmall, eventually_Mn_le_pruned_size hr₀ hrR,
      eventually_gt_atTop (0 : ℕ)] with n hnLarge hnSmall hSize hn
    have hMr : (2 : ℝ) ≤ Mn n r := by exact_mod_cast Mn_ge_two hn hr₀
    have hMR : (2 : ℝ) ≤ Mn n R := by exact_mod_cast Mn_ge_two hn hR₀
    have hSize' : (Mn n r : ℝ) ≤ (Mn n R : ℝ) / 2 := hSize.trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith))
    obtain ⟨A, hA⟩ := delsarteFeasible_ceil hn hR₀ hR₁
    obtain ⟨B, hB, _, _⟩ := delsarteFeasible_mix_singleton hA
      (show 1 ≤ (Mn n R : ℝ) / 2 by linarith) (by linarith : (Mn n R : ℝ) / 2 ≤ Mn n R)
    have hMono := SD_mono_M hz₀.le (show 1 ≤ (Mn n r : ℝ) by linarith) hSize' ⟨B, hB⟩
    have hSign : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hSD : SD n (Mn n r : ℝ) z ≤ 1 / 2 := by
      by_contra! hHalf
      have hLog := log2_le_log2 (by norm_num : (0 : ℝ) < 1 / 2) hHalf.le
      rw [log2_div (by norm_num) (by norm_num), log2_one, log2_two, zero_sub] at hLog
      have h := mul_le_mul_of_nonpos_left hLog hSign
      simp only [mul_neg_one, neg_neg] at h
      exact ((hnSmall.trans hnLarge).not_ge h)
    obtain ⟨C, hC⟩ := SzStar_attained z n (Mn n R)
    have hFinite : SD n (Mn n r : ℝ) z ≤ SzStar z n (Mn n R) := by
      rw [hC, ← min_eq_right hSD]
      exact (min_le_min le_rfl hMono).trans (min_half_SD_le_code_energy C (Mn_ge_two hn hR₀) hz₀.le)
    exact mul_le_mul_of_nonpos_left
      (log2_le_log2 (normalized_SD_lower hn hz₀ hz₁.le hr₀ hr₁).1 hFinite) hSign
  have huLower : IsBoundedUnder (· ≥ ·) atTop u := by
    apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SzStar_bounds hz₀ hz₁.le hR₀ hn).1
  exact ⟨liminf_le_liminf hCompare huLower hUpper.isCobounded_flip,
    limsup_le_limsup hCompare huLower.isCobounded_flip hUpper⟩

/-- Below the cutoff, the lower and upper indexed-code exponents are bounded by
the matching left limits of the actual ceiling-mass Delsarte exponents. -/
theorem code_energy_le_delsarte_left_limits {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hR₀ : 0 < R) (hCut : R ≤ aParam z) :
    ∃ Lminus Lplus : ℝ,
      Tendsto (FD_minus z) (𝓝[<] R) (𝓝 Lminus) ∧ F_minus z R ≤ Lminus ∧
      Tendsto (FD_plus z) (𝓝[<] R) (𝓝 Lplus) ∧ F_plus z R ≤ Lplus := by
  have hCutOne : aParam z ≤ 1 := by
    unfold aParam log2
    exact sub_le_self _ (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg one_le_two))
  have hR₁ := hCut.trans hCutOne
  have hNonempty := nonempty_Ioo.mpr hR₀
  have hMinusBound : ∀ r ∈ Ioo (0 : ℝ) R, F_minus z R ≤ FD_minus z r :=
    fun _ hr => (code_exponents_le_smaller_rate hz₀ hz₁ hr.1 hr.2 hCut hR₁).1
  have hPlusBound : ∀ r ∈ Ioo (0 : ℝ) R, F_plus z R ≤ FD_plus z r :=
    fun _ hr => (code_exponents_le_smaller_rate hz₀ hz₁ hr.1 hr.2 hCut hR₁).2
  have hMinusImage : ∀ y ∈ FD_minus z '' Ioo (0 : ℝ) R, F_minus z R ≤ y := by
    rintro _ ⟨r, hr, rfl⟩
    exact hMinusBound r hr
  have hPlusImage : ∀ y ∈ FD_plus z '' Ioo (0 : ℝ) R, F_plus z R ≤ y := by
    rintro _ ⟨r, hr, rfl⟩
    exact hPlusBound r hr
  obtain ⟨hMinusAnti, hPlusAnti⟩ := delsarte_exponents_antitone hz₀ hz₁.le hR₁
  exact ⟨_, _, AntitoneOn.tendsto_nhdsWithin_Ioo_left hNonempty hMinusAnti ⟨_, hMinusImage⟩,
    le_csInf (hNonempty.image _) hMinusImage,
    AntitoneOn.tendsto_nhdsWithin_Ioo_left hNonempty hPlusAnti ⟨_, hPlusImage⟩,
    le_csInf (hNonempty.image _) hPlusImage⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let decl := ``code_energy_le_delsarte_left_limits
  let extra := (← collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"
