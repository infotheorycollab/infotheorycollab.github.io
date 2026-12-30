import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedListChangeMeasure
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoConcavity
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.PrunedRateBound
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-!
# The asymptotic tilted prefix-list converse

The suffix uses the exact ceiling at the anchor rate. The floor in
the block split changes the effective prefix rate by a bounded number
of bits, so the list success term vanishes before taking logarithms.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

variable {Y : Type*} [Fintype Y]

private def reliabilitySequence (W : BinaryDMC Y) (R : ℝ) (n : ℕ) : ℝ :=
  -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))

private lemma reliability_eventually_positive (W : BinaryDMC Y) {R : ℝ}
    (hR : 0 < R) (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < PeStar W n (Mn n R) := by
  obtain ⟨hκ₀, hκ₁⟩ := kappaW_bounds W hz₀ hz₁
  exact eventual_PeStar_positive W (by linarith : 0 < R / 2)
    (by linarith : R / 2 < R) hz₀ hz₁ hκ₀ hκ₁

private lemma reliability_bounded_below (W : BinaryDMC Y) {R : ℝ}
    (hR : 0 < R) (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    IsBoundedUnder (· ≥ ·) atTop (reliabilitySequence W R) := by
  apply isBoundedUnder_of_eventually_ge (a := 0)
  filter_upwards [reliability_eventually_positive W hR hz₀ hz₁] with n hP
  obtain ⟨C, hC⟩ := PeStar_attained W n (Mn n R)
  have hle : PeStar W n (Mn n R) ≤ 1 := hC ▸ Pe_le_one W C
  have hLog : log2 (PeStar W n (Mn n R)) ≤ 0 := by
    simpa only [log2_one] using log2_le_log2 hP hle
  unfold reliabilitySequence
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hLog

private lemma reliability_bounded_above (W : BinaryDMC Y) {R : ℝ}
    (hR : 0 < R) (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    IsBoundedUnder (· ≤ ·) atTop (reliabilitySequence W R) := by
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  let c := bParam W.zCoeff + r + 1
  obtain ⟨hκ₀, hκ₁⟩ := kappaW_bounds W hz₀ hz₁
  have hErr := (tendsto_pruning_penalty (Fintype.card Y)).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  apply isBoundedUnder_of_eventually_le (a := max c (W.kappaW * (c + r)) + 1)
  filter_upwards [eventually_pruned_log_bound W hr hrR hz₀ hz₁ hκ₀ hκ₁, hErr,
    eventually_gt_atTop (0 : ℕ)] with n hn he hn₀
  have hF : -(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n r)) ≤ c :=
    (normalized_SzStar_bounds hz₀ hz₁.le hr hn₀).2
  exact hn.trans (add_le_add (max_le_max hF
    (mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) (by linarith))) he.le)

private lemma rpow_suffix_le_error (W : BinaryDMC Y) {s τ δ : ℝ}
    (hs : 0 < s) (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hAnchor : E_plus W s ≤ τ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (-(m : ℝ) * (τ + δ)) ≤ PeStar W m (Mn m s) := by
  have hStrict : limsup (reliabilitySequence W s) atTop < τ + δ :=
    hAnchor.trans_lt (by linarith)
  have hUpper := eventually_lt_of_limsup_lt hStrict (reliability_bounded_above W hs hz₀ hz₁)
  filter_upwards [hUpper, reliability_eventually_positive W hs hz₀ hz₁,
    eventually_gt_atTop (0 : ℕ)] with m h hP hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have h' : -log2 (PeStar W m (Mn m s)) / (m : ℝ) ≤ τ + δ := by
    calc
      _ = reliabilitySequence W s m := by unfold reliabilitySequence; ring
      _ ≤ _ := h.le
  have hLogBound := (div_le_iff₀ hmR).mp h'
  have hLog : -(m : ℝ) * (τ + δ) ≤ log2 (PeStar W m (Mn m s)) := by
    rw [mul_comm (τ + δ)] at hLogBound
    linarith
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hP).mp hLog

private def tiltedSuffixLength (fraction : ℝ) (n : ℕ) : ℕ := ⌊fraction * (n : ℝ)⌋₊

private def tiltedPrefixLength (fraction : ℝ) (n : ℕ) : ℕ := n - tiltedSuffixLength fraction n

private lemma tiltedSuffixLength_le {fraction : ℝ} (hFraction₁ : fraction ≤ 1) (n : ℕ) :
    tiltedSuffixLength fraction n ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg n) hFraction₁)

private lemma tiltedPrefixLength_add_suffix {fraction : ℝ} (hFraction₁ : fraction ≤ 1) (n : ℕ) :
    tiltedPrefixLength fraction n + tiltedSuffixLength fraction n = n :=
  Nat.sub_add_cancel (tiltedSuffixLength_le hFraction₁ n)

private lemma tiltedPrefixLength_tendsto {fraction : ℝ} (hFraction₀ : 0 ≤ fraction) (hFraction₁ : fraction < 1) :
    Tendsto (tiltedPrefixLength fraction) atTop atTop := by
  have hLin : Tendsto (fun n : ℕ => (1 - fraction) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hFraction₁) tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [tendsto_atTop.1 hLin (k : ℝ)] with n hn
  have hfloor : (tiltedSuffixLength fraction n : ℝ) ≤ fraction * n :=
    Nat.floor_le (mul_nonneg hFraction₀ (Nat.cast_nonneg n))
  have hcast : (tiltedPrefixLength fraction n : ℝ) = (n : ℝ) - tiltedSuffixLength fraction n :=
    Nat.cast_sub (tiltedSuffixLength_le hFraction₁.le n)
  exact_mod_cast (show (k : ℝ) ≤ tiltedPrefixLength fraction n by rw [hcast]; linarith)

private lemma tiltedPrefixLength_ratio {fraction : ℝ} (hFraction₀ : 0 ≤ fraction) (hFraction₁ : fraction ≤ 1) :
    Tendsto (fun n : ℕ => (tiltedPrefixLength fraction n : ℝ) / n) atTop (𝓝 (1 - fraction)) := by
  have hm : Tendsto (fun n : ℕ => (tiltedSuffixLength fraction n : ℝ) / n) atTop (𝓝 fraction) :=
    (tendsto_nat_floor_mul_div_atTop hFraction₀).comp tendsto_natCast_atTop_atTop
  apply (tendsto_const_nhds.sub hm).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change 1 - (tiltedSuffixLength fraction n : ℝ) / n = ((n - tiltedSuffixLength fraction n : ℕ) : ℝ) / n
  rw [Nat.cast_sub (tiltedSuffixLength_le hFraction₁ n), sub_div, div_self hnR.ne']

private lemma tilted_list_size_lt {s R fraction : ℝ} (hs : 0 < s) (hsR : s < R) (hFraction₁ : fraction ≤ 1)
    (n : ℕ) : Mn (tiltedSuffixLength fraction n) s - 1 < Mn n R := by
  have hc : Mn (tiltedSuffixLength fraction n) s ≤ Mn n R := by
    unfold Mn
    apply Nat.ceil_mono
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hm : (tiltedSuffixLength fraction n : ℝ) ≤ n := by exact_mod_cast tiltedSuffixLength_le hFraction₁ n
    exact (mul_le_mul_of_nonneg_right hm hs.le).trans
      (mul_le_mul_of_nonneg_left hsR.le (Nat.cast_nonneg n))
  have hpos : 0 < Mn (tiltedSuffixLength fraction n) s := Nat.ceil_pos.mpr (by positivity)
  omega

private lemma tilted_list_success_le {s R u fraction t η : ℝ} (hsR : s < R) (hRu : R < u)
    (hFraction₁ : fraction ≤ 1) (hFraction : fraction * (u - s) = u - R) (n : ℕ) :
    (2 : ℝ) ^ ((tiltedPrefixLength fraction n : ℝ) * (t + η)) *
        ((Mn (tiltedSuffixLength fraction n) s - 1 : ℕ) : ℝ) / Mn n R ≤
      (2 : ℝ) ^ (u - s) * ((2 : ℝ) ^ (t + η - u)) ^ tiltedPrefixLength fraction n := by
  let m := tiltedSuffixLength fraction n
  let h := tiltedPrefixLength fraction n
  have hsPow : 0 < (2 : ℝ) ^ ((m : ℝ) * s) := by positivity
  have hMPow : 0 < (2 : ℝ) ^ ((n : ℝ) * R) := by positivity
  have hMUpper : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (Mn n R : ℝ) := Nat.le_ceil _
  have hLUpper : ((Mn m s - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * s) := by
    have hmPos : 1 ≤ Mn m s := Nat.ceil_pos.mpr hsPow
    rw [Nat.cast_sub hmPos, Nat.cast_one]
    have := Nat.ceil_lt_add_one hsPow.le
    exact (sub_le_iff_le_add).mpr this.le
  have hH : (h : ℝ) = (n : ℝ) - m := Nat.cast_sub (tiltedSuffixLength_le hFraction₁ n)
  have hu : 0 < u - s := sub_pos.mpr (hsR.trans hRu)
  have hFloor : (fraction * n : ℝ) - m < 1 := by
    have hx := Nat.lt_floor_add_one (fraction * (n : ℝ))
    change fraction * (n : ℝ) < (m : ℝ) + 1 at hx
    linarith
  have hOffset : (h : ℝ) * u + (m : ℝ) * s - (n : ℝ) * R =
      (fraction * (n : ℝ) - m) * (u - s) := by
    rw [hH]
    linear_combination -(n : ℝ) * hFraction
  have hExp : (h : ℝ) * (t + η) + (m : ℝ) * s - (n : ℝ) * R ≤
      (u - s) + (h : ℝ) * (t + η - u) := by
    have hOffsetBound := mul_le_mul_of_nonneg_right hFloor.le hu.le
    nlinarith only [hOffset, hOffsetBound]
  calc
    _ ≤ (2 : ℝ) ^ ((h : ℝ) * (t + η)) * (2 : ℝ) ^ ((m : ℝ) * s) / (Mn n R : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLUpper (by positivity))
        (hMPow.trans_le hMUpper).le
    _ ≤ (2 : ℝ) ^ ((h : ℝ) * (t + η)) * (2 : ℝ) ^ ((m : ℝ) * s) / (2 : ℝ) ^ ((n : ℝ) * R) :=
      div_le_div_of_nonneg_left (by positivity) hMPow hMUpper
    _ = (2 : ℝ) ^ ((h : ℝ) * (t + η) + (m : ℝ) * s - (n : ℝ) * R) := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_add zero_lt_two]
    _ ≤ (2 : ℝ) ^ ((u - s) + (h : ℝ) * (t + η - u)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
    _ = _ := by
      rw [Real.rpow_add zero_lt_two, mul_comm (h : ℝ) (t + η - u),
        Real.rpow_mul_natCast zero_le_two]

private lemma reliability_le_of_error_rpow (W : BinaryDMC Y) (R : ℝ) {n : ℕ} {a : ℝ}
    (h : (2 : ℝ) ^ (-a) ≤ PeStar W n (Mn n R)) :
    reliabilitySequence W R n ≤ a / n := by
  have hLog := log2_le_log2 (Real.rpow_pos_of_pos zero_lt_two _) h
  rw [log2_rpow zero_lt_two, log2_two, mul_one] at hLog
  unfold reliabilitySequence
  calc
    _ ≤ -(1 / (n : ℝ)) * (-a) :=
      mul_le_mul_of_nonpos_left hLog (neg_nonpos.mpr (by positivity))
    _ = _ := by ring

private lemma tilted_bound_at_effective_rate (W : BinaryDMC Y) (hW : W.IsBISO)
    {s R u η δ : ℝ} (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hs : 0 < s) (hsR : s < R) (hRt : R ≤ W.tW) (hu : W.tW < u)
    (hη : 0 < η) (hηu : W.tW + η < u) (hδ : 0 < δ)
    (hAnchor : E_plus W s ≤ aParam W.zCoeff - s) :
    let fraction := (u - R) / (u - s)
    E_plus W R ≤ fraction * (aParam W.zCoeff - s + δ) +
      (1 - fraction) * (aParam W.zCoeff - W.tW + η) := by
  intro fraction
  have hRu : R < u := hRt.trans_lt hu
  have hD : 0 < u - s := sub_pos.mpr (hsR.trans hRu)
  have hFraction₀ : 0 < fraction := div_pos (sub_pos.mpr hRu) hD
  have hFraction₁ : fraction < 1 := (div_lt_one hD).mpr (by linarith)
  have hFraction : fraction * (u - s) = u - R := div_mul_cancel₀ _ hD.ne'
  let m := tiltedSuffixLength fraction
  let h := tiltedPrefixLength fraction
  let L (n : ℕ) := Mn (m n) s - 1
  let S := aParam W.zCoeff - s + δ
  let H := aParam W.zCoeff - W.tW + η
  let A (n : ℕ) : ℝ := (2 : ℝ) ^ ((h n : ℝ) * (W.tW + η))
  let B (n : ℕ) : ℝ := (2 : ℝ) ^ ((h n : ℝ) * H)
  let C := tiltedLogSecondMoment W (fun _ => tiltedQ W) W.tW +
    tiltedLogSecondMoment W W.trans (aParam W.zCoeff - W.tW)
  have hmTop : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop fraction hFraction₀
  have hhTop : Tendsto h atTop atTop := tiltedPrefixLength_tendsto hFraction₀.le hFraction₁
  have hL (n : ℕ) : L n < Mn n R := tilted_list_size_lt hs hsR hFraction₁.le n
  have hLsucc (n : ℕ) : L n + 1 = Mn (m n) s :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
  have hSplit (n : ℕ) : h n + m n = n := tiltedPrefixLength_add_suffix hFraction₁.le n
  have hmRatio : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 fraction) :=
    (tendsto_nat_floor_mul_div_atTop hFraction₀.le).comp tendsto_natCast_atTop_atTop
  have hhRatio : Tendsto (fun n : ℕ => (h n : ℝ) / n) atTop (𝓝 (1 - fraction)) :=
    tiltedPrefixLength_ratio hFraction₀.le hFraction₁.le
  let c := (2 : ℝ) ^ (W.tW + η - u)
  have hc₀ : 0 ≤ c := Real.rpow_nonneg zero_le_two _
  have hc₁ : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hηu)
  have hUpper : Tendsto (fun n => (2 : ℝ) ^ (u - s) * c ^ h n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).comp hhTop).const_mul ((2 : ℝ) ^ (u - s))
  have hSuccess : Tendsto (fun n => A n * L n / Mn n R) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n => by dsimp [A]; positivity)
      (Eventually.of_forall fun n => tilted_list_success_le hsR hRu hFraction₁.le hFraction n)
  have hhReal : Tendsto (fun n => (h n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hhTop
  have hErrC : Tendsto (fun n => C / ((h n : ℝ) * η ^ 2)) atTop (𝓝 0) := by
    have hDen := hhReal.atTop_mul_const (sq_pos_of_pos hη)
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul C
  have hSmall : ∀ᶠ n : ℕ in atTop, C / ((h n : ℝ) * η ^ 2) + A n * L n / Mn n R < 1 / 2 := by
    have hBoth := hErrC.add hSuccess
    rw [add_zero] at hBoth
    exact hBoth.eventually (Iio_mem_nhds (by norm_num))
  have hSuffix : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(m n : ℝ) * S) ≤ PeStar W (m n) (Mn (m n) s) :=
    hmTop.eventually (rpow_suffix_le_error W hs hz₀ hz₁ hAnchor hδ)
  let v (n : ℕ) := (m n : ℝ) / n * S + (h n : ℝ) / n * H + 1 / n
  have hPoint : ∀ᶠ n : ℕ in atTop, reliabilitySequence W R n ≤ v n := by
    filter_upwards [hSmall, hSuffix, tendsto_atTop.1 hhTop 1] with n hSmallN hSuffixN hhN
    have hhPos : 0 < h n := by omega
    have hMPos : 0 < Mn n R := Nat.ceil_pos.mpr (by positivity)
    have hBPos : 0 < B n := by dsimp [B]; positivity
    have hCheb := PeListStar_ge_tilted_chebyshev W hW (L := L n) hhPos hMPos hη
    change (1 - C / ((h n : ℝ) * η ^ 2) - A n * L n / Mn n R) / B n ≤
      PeListStar W (h n) (Mn n R) (L n) at hCheb
    have hPrefix : (1 / 2 : ℝ) / B n ≤ PeListStar W (h n) (Mn n R) (L n) :=
      (div_le_div_of_nonneg_right (by linarith only [hSmallN]) hBPos.le).trans hCheb
    have hPrefixNonneg : 0 ≤ PeListStar W (h n) (Mn n R) (L n) :=
      (div_nonneg (by norm_num) hBPos.le).trans hPrefix
    have hPartition := prefix_list_partition W (h := h n) (m := m n) (hL n)
    rw [hLsucc n, hSplit n] at hPartition
    have hP := (mul_le_mul hPrefix hSuffixN (by positivity) hPrefixNonneg).trans hPartition
    have hPow : (2 : ℝ) ^ (-((m n : ℝ) * S + (h n : ℝ) * H + 1)) =
        (1 / 2 : ℝ) / B n * (2 : ℝ) ^ (-(m n : ℝ) * S) := by
      rw [show -((m n : ℝ) * S + (h n : ℝ) * H + 1) =
          (-1 - (h n : ℝ) * H) + (-(m n : ℝ) * S) by ring,
        Real.rpow_add zero_lt_two, Real.rpow_sub zero_lt_two, Real.rpow_neg zero_le_two,
        Real.rpow_one] <;> simp [B, one_div]
    rw [← hPow] at hP
    calc
      _ ≤ ((m n : ℝ) * S + (h n : ℝ) * H + 1) / n := reliability_le_of_error_rpow W R hP
      _ = _ := by dsimp [v]; ring
  have hInv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hv : Tendsto v atTop (𝓝 (fraction * S + (1 - fraction) * H)) := by
    simpa only [v, add_zero] using ((hmRatio.mul_const S).add (hhRatio.mul_const H)).add hInv
  have hLim := limsup_le_limsup hPoint
    (reliability_bounded_below W (hs.trans hsR) hz₀ hz₁).isCobounded_flip hv.isBoundedUnder_le
  rw [hv.limsup_eq] at hLim
  exact hLim

/-- The printed tilted prefix-list straight-line converse for the actual
optimal ML error exponents, including the anchor case `R = s`. -/
theorem tilted_straight_line_from_printed (W : BinaryDMC Y) (hW : W.IsBISO)
    (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hRt : R ≤ W.tW) (hAnchor : E_plus W s ≤ aParam W.zCoeff - s) :
    E_plus W R ≤ aParam W.zCoeff - R := by
  rcases hsR.eq_or_lt with rfl | hsR
  · exact hAnchor
  apply tilted_sl_limit hsR hRt
  intro u hu
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η := min ε ((u - W.tW) / 2)
  have hη : 0 < η := lt_min hε (by linarith)
  have hηu : W.tW + η < u := by
    have hηle : η ≤ (u - W.tW) / 2 := min_le_right _ _
    linarith
  let fraction := (u - R) / (u - s)
  have hBound := tilted_bound_at_effective_rate W hW hz₀ hz₁ hs hsR hRt hu hη hηu hη hAnchor
  calc
    E_plus W R ≤ fraction * (aParam W.zCoeff - s + η) +
        (1 - fraction) * (aParam W.zCoeff - W.tW + η) := hBound
    _ = (fraction * (aParam W.zCoeff - s) + (1 - fraction) * (aParam W.zCoeff - W.tW)) + η := by ring
    _ ≤ _ := add_le_add_right (min_le_left _ _) _

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let axioms ← collectAxioms ``tilted_straight_line_from_printed
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "tilted_straight_line_from_printed depends on disallowed axioms: {extra}"
