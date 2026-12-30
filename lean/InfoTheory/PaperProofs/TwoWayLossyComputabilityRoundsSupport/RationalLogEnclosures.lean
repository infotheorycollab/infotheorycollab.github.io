import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalAtanhSeries
import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor

/-! # Range-reduced logarithm intervals with dyadic endpoints -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- The fractional remainder after division by the exact binary power. -/
def binaryMantissa (q : ℚ) : ℚ :=
  q / (2 : ℚ) ^ Int.log 2 q

theorem binaryMantissa_bounds {q : ℚ} (hq : 0 < q) :
    1 ≤ binaryMantissa q ∧ binaryMantissa q < 2 := by
  have hpow : 0 < (2 : ℚ) ^ Int.log 2 q := by positivity
  have hmin := Int.zpow_log_le_self (b := 2) (by decide) hq
  have hmax := Int.lt_zpow_succ_log_self (b := 2) (by decide) q
  norm_num at hmin hmax
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one] at hmax
  exact ⟨(le_div_iff₀ hpow).2 (by simpa using hmin),
    (div_lt_iff₀ hpow).2 (by simpa [mul_comm] using hmax)⟩

private theorem binaryMantissa_log {q : ℚ} (hq : 0 < q) :
    Real.log (q : ℝ) / Real.log 2 =
      (Int.log 2 q : ℝ) + Real.log (binaryMantissa q : ℝ) / Real.log 2 := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow : (2 : ℝ) ^ Int.log 2 q ≠ 0 := by positivity
  have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold binaryMantissa
  push_cast
  rw [Real.log_div hqr.ne' hpow, Real.log_zpow]
  field_simp
  ring

private def atanhLogUpper (terms : ℕ) (q : ℚ) : ℚ :=
  atanhLogLower terms q + atanhLogTail terms q

private theorem atanhLogLower_nonneg (terms : ℕ) {q : ℚ} (hq : 1 ≤ q) :
    0 ≤ atanhLogLower terms q := by
  have hu : 0 ≤ atanhArgument q :=
    div_nonneg (sub_nonneg.mpr hq) (by linarith)
  unfold atanhLogLower
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => by positivity)

private theorem two_thirds_le_atanhLogLower_two {terms : ℕ} (ht : 0 < terms) :
    (2 : ℚ) / 3 ≤ atanhLogLower terms 2 := by
  have hu : 0 ≤ atanhArgument (2 : ℚ) := by norm_num [atanhArgument]
  have hterm : (1 : ℚ) / 3 ≤
      ∑ j ∈ Finset.range terms, atanhArgument (2 : ℚ) ^ (2 * j + 1) / (2 * (j : ℚ) + 1) := by
    have hfirst := Finset.single_le_sum
      (f := fun j : ℕ => atanhArgument (2 : ℚ) ^ (2 * j + 1) / (2 * (j : ℚ) + 1))
      (fun _ _ => by positivity) (Finset.mem_range.mpr ht)
    norm_num [atanhArgument] at hfirst ⊢
    exact hfirst
  unfold atanhLogLower
  linarith

private def rawLog2Lower (terms : ℕ) (q : ℚ) : ℚ :=
  (Int.log 2 q : ℚ) + atanhLogLower terms (binaryMantissa q) / atanhLogUpper terms 2

private def rawLog2Upper (terms : ℕ) (q : ℚ) : ℚ :=
  (Int.log 2 q : ℚ) + atanhLogUpper terms (binaryMantissa q) / atanhLogLower terms 2

private theorem rawLog2_bounds {terms : ℕ} (hm : 0 < terms) {q : ℚ} (hq : 0 < q) :
    (rawLog2Lower terms q : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 ∧
      Real.log (q : ℝ) / Real.log 2 ≤ (rawLog2Upper terms q : ℝ) := by
  have hr := binaryMantissa_bounds hq
  have hbase := atanhLog_bounds terms (q := 2) (by norm_num) (by norm_num)
  have hmantissa := atanhLog_bounds terms hr.1 hr.2.le
  change (_ ≤ _) ∧ (_ ≤ _) at hbase
  simp only [Rat.cast_ofNat] at hbase
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlower : (0 : ℝ) < (atanhLogLower terms 2 : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < atanhLogLower terms 2 from
      (by norm_num : (0 : ℚ) < 2 / 3).trans_le (two_thirds_le_atanhLogLower_two hm))
  have hnonneg : (0 : ℝ) ≤ (atanhLogLower terms (binaryMantissa q) : ℝ) := by
    exact_mod_cast atanhLogLower_nonneg terms hr.1
  have hmantissaNonneg : 0 ≤ Real.log (binaryMantissa q : ℝ) :=
    hnonneg.trans hmantissa.1
  rw [binaryMantissa_log hq]
  unfold rawLog2Lower rawLog2Upper atanhLogUpper
  push_cast
  constructor
  · apply add_le_add_right
    exact div_le_div₀ hmantissaNonneg hmantissa.1 hlog hbase.2
  · apply add_le_add_right
    exact div_le_div₀ (hmantissaNonneg.trans hmantissa.2) hmantissa.2 hlower hbase.1

private def dyadicBelow (precision : ℕ) (q : ℚ) : ℚ :=
  ((⌊(2 : ℚ) ^ precision * q⌋ : ℤ) : ℚ) / (2 : ℚ) ^ precision

private def dyadicAbove (precision : ℕ) (q : ℚ) : ℚ :=
  ((⌈(2 : ℚ) ^ precision * q⌉ : ℤ) : ℚ) / (2 : ℚ) ^ precision

private theorem dyadicBelow_bounds (precision : ℕ) (q : ℚ) :
    dyadicBelow precision q ≤ q ∧ q - dyadicBelow precision q < 1 / (2 : ℚ) ^ precision := by
  let D : ℚ := 2 ^ precision
  have hD : 0 < D := by positivity
  change (⌊D * q⌋ : ℚ) / D ≤ q ∧ q - (⌊D * q⌋ : ℚ) / D < 1 / D
  constructor
  · rw [div_le_iff₀ hD, mul_comm q D]
    exact Int.floor_le _
  · rw [lt_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith [Int.lt_floor_add_one (D * q)]

private theorem dyadicAbove_bounds (precision : ℕ) (q : ℚ) :
    q ≤ dyadicAbove precision q ∧ dyadicAbove precision q - q < 1 / (2 : ℚ) ^ precision := by
  let D : ℚ := 2 ^ precision
  have hD : 0 < D := by positivity
  change q ≤ (⌈D * q⌉ : ℚ) / D ∧ (⌈D * q⌉ : ℚ) / D - q < 1 / D
  constructor
  · rw [le_div_iff₀ hD, mul_comm q D]
    exact Int.le_ceil _
  · rw [lt_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith [Int.ceil_lt_add_one (D * q)]

/-- Dyadic lower endpoint of the executable base-two logarithm enclosure. -/
def log2Lower (bits : ℕ) (q : ℚ) : ℚ :=
  dyadicBelow (bits + 2) (rawLog2Lower (bits + 2) q)

/-- Dyadic upper endpoint with the same target precision. -/
def log2Upper (bits : ℕ) (q : ℚ) : ℚ :=
  dyadicAbove (bits + 2) (rawLog2Upper (bits + 2) q)

theorem log2Enclosure_bounds (bits : ℕ) {q : ℚ} (hq : 0 < q) :
    (log2Lower bits q : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 ∧
      Real.log (q : ℝ) / Real.log 2 ≤ (log2Upper bits q : ℝ) := by
  have hb := rawLog2_bounds (terms := bits + 2) (by omega) hq
  constructor
  · apply le_trans _ hb.1
    exact_mod_cast (dyadicBelow_bounds (bits + 2) (rawLog2Lower (bits + 2) q)).1
  · apply le_trans hb.2
    exact_mod_cast (dyadicAbove_bounds (bits + 2) (rawLog2Upper (bits + 2) q)).1


private theorem atanhLogTail_small (terms : ℕ) {q : ℚ} (hq : 1 ≤ q) (hq₂ : q ≤ 2) :
    0 ≤ atanhLogTail terms q ∧ atanhLogTail terms q ≤ (1 / 4 : ℚ) ^ terms := by
  let u := atanhArgument q
  have hqden : 0 < q + 1 := by linarith
  have hu₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq) hqden.le
  have hu₃ : u ≤ 1 / 3 := by
    change (q - 1) / (q + 1) ≤ 1 / 3
    rw [div_le_iff₀ hqden]
    linarith
  have hu₂ : u ^ 2 ≤ 1 / 9 := by
    nlinarith only [hu₀, hu₃, mul_nonneg hu₀ (sub_nonneg.mpr hu₃)]
  have hd : 0 < 1 - u ^ 2 := by linarith
  have hnum : 0 ≤ 2 * u ^ (2 * terms + 1) := by positivity
  change 0 ≤ 2 * u ^ (2 * terms + 1) / ((2 * (terms : ℚ) + 1) * (1 - u ^ 2)) ∧
    2 * u ^ (2 * terms + 1) / ((2 * (terms : ℚ) + 1) * (1 - u ^ 2)) ≤ (1 / 4 : ℚ) ^ terms
  constructor
  · positivity
  · calc
      _ ≤ 2 * u ^ (2 * terms + 1) / (1 - u ^ 2) := by
        apply div_le_div_of_nonneg_left hnum hd
        apply le_mul_of_one_le_left hd.le
        linarith [Nat.cast_nonneg (α := ℚ) terms]
      _ ≤ 2 * (1 / 3 : ℚ) ^ (2 * terms + 1) / (8 / 9) := by
        apply div_le_div₀ (by positivity)
        · gcongr
        · norm_num
        · linarith
      _ = (3 / 4 : ℚ) * (1 / 9 : ℚ) ^ terms := by
        rw [pow_add, pow_mul]
        norm_num
        ring
      _ ≤ (1 / 4 : ℚ) ^ terms :=
        (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

private theorem rawLog2_width {terms : ℕ} (hm : 0 < terms) {q : ℚ} (hq : 0 < q) :
    rawLog2Upper terms q - rawLog2Lower terms q ≤ 4 * (1 / 4 : ℚ) ^ terms := by
  let r := binaryMantissa q
  let a := atanhLogLower terms r
  let b := atanhLogLower terms 2
  let ea := atanhLogTail terms r
  let eb := atanhLogTail terms 2
  let δ : ℚ := (1 / 4 : ℚ) ^ terms
  have hr := binaryMantissa_bounds hq
  have ha₀ : 0 ≤ a := atanhLogLower_nonneg terms hr.1
  have ha₁ : a ≤ 1 := by
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr.1)
    have hr₂ : (r : ℝ) ≤ 2 := by exact_mod_cast hr.2.le
    have ha : (a : ℝ) ≤ 1 :=
      (atanhLog_bounds terms hr.1 hr.2.le).1.trans
        ((Real.log_le_log hrp hr₂).trans (by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
    exact_mod_cast ha
  have hb : (2 : ℚ) / 3 ≤ b := two_thirds_le_atanhLogLower_two hm
  have hb₀ : 0 < b := (by norm_num : (0 : ℚ) < 2 / 3).trans_le hb
  have hea : 0 ≤ ea ∧ ea ≤ δ := atanhLogTail_small terms hr.1 hr.2.le
  have heb : 0 ≤ eb ∧ eb ≤ δ := atanhLogTail_small terms (by norm_num) (by norm_num)
  have hbb : 0 < b + eb := add_pos_of_pos_of_nonneg hb₀ heb.1
  have hδ : 0 ≤ δ := by positivity
  have habb : (2 / 3 : ℚ) * (2 / 3) ≤ b * (b + eb) := by
    gcongr
    linarith [heb.1]
  have hpart₁ : ea / b ≤ (3 / 2) * δ := by
    calc
      ea / b ≤ δ / (2 / 3) := div_le_div₀ hδ hea.2 (by norm_num) hb
      _ = (3 / 2) * δ := by ring
  have hpart₂ : a * eb / (b * (b + eb)) ≤ (9 / 4) * δ := by
    have hanum : a * eb ≤ δ :=
      (mul_le_of_le_one_left heb.1 ha₁).trans heb.2
    calc
      a * eb / (b * (b + eb)) ≤ δ / ((2 / 3) * (2 / 3)) :=
        div_le_div₀ hδ hanum (by norm_num) habb
      _ = (9 / 4) * δ := by ring
  change ((Int.log 2 q : ℚ) + (a + ea) / b) -
    ((Int.log 2 q : ℚ) + a / (b + eb)) ≤ 4 * δ
  have heq : (a + ea) / b - a / (b + eb) =
      ea / b + a * eb / (b * (b + eb)) := by
    field_simp [hb₀.ne', hbb.ne']
    ring
  rw [add_sub_add_left_eq_sub, heq]
  linarith

/-- Each enclosure has width at most one unit of the requested binary precision. -/
theorem log2Enclosure_width (bits : ℕ) {q : ℚ} (hq : 0 < q) :
    log2Upper bits q - log2Lower bits q ≤ (1 / 2 : ℚ) ^ bits := by
  let m := bits + 2
  have hm : 0 < m := by omega
  have hraw := rawLog2_width hm hq
  have hlo := (dyadicBelow_bounds m (rawLog2Lower m q)).2
  have hhi := (dyadicAbove_bounds m (rawLog2Upper m q)).2
  have hp : (1 / 4 : ℚ) ^ bits ≤ (1 / 2 : ℚ) ^ bits :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpow₁ : 4 * (1 / 4 : ℚ) ^ m ≤ (1 / 2 : ℚ) ^ bits / 4 := by
    dsimp [m]
    rw [pow_add]
    norm_num
    linarith
  have hpow₂ : 1 / (2 : ℚ) ^ m = (1 / 2 : ℚ) ^ bits / 4 := by
    dsimp [m]
    rw [pow_add, div_mul_eq_div_div, ← one_div_pow]
    norm_num
  change dyadicAbove m (rawLog2Upper m q) - dyadicBelow m (rawLog2Lower m q) ≤ (1 / 2 : ℚ) ^ bits
  rw [hpow₂] at hlo hhi
  linarith [hraw.trans hpow₁, pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) bits]


theorem log2Lower_dyadic (bits : ℕ) (q : ℚ) :
    ∃ n : ℤ, log2Lower bits q = (n : ℚ) / (2 : ℚ) ^ (bits + 2) :=
  ⟨⌊(2 : ℚ) ^ (bits + 2) * rawLog2Lower (bits + 2) q⌋, rfl⟩

theorem log2Upper_dyadic (bits : ℕ) (q : ℚ) :
    ∃ n : ℤ, log2Upper bits q = (n : ℚ) / (2 : ℚ) ^ (bits + 2) :=
  ⟨⌈(2 : ℚ) ^ (bits + 2) * rawLog2Upper (bits + 2) q⌉, rfl⟩

theorem log2Enclosure_magnitude (bits : ℕ) {q : ℚ} (hq : 0 < q) :
    |(log2Lower bits q : ℝ)| ≤ ((Int.log 2 q).natAbs : ℝ) + 2 ∧
      |(log2Upper bits q : ℝ)| ≤ ((Int.log 2 q).natAbs : ℝ) + 2 := by
  have hr := binaryMantissa_bounds hq
  have hr₁ : (1 : ℝ) ≤ (binaryMantissa q : ℝ) := by exact_mod_cast hr.1
  have hr₂ : (binaryMantissa q : ℝ) ≤ 2 := by exact_mod_cast hr.2.le
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hmantissa₀ := Real.log_nonneg hr₁
  have hmantissa₂ := Real.log_le_log (zero_lt_one.trans_le hr₁) hr₂
  let k : ℝ := (Int.log 2 q : ℝ)
  have hv₀ : k ≤ Real.log (q : ℝ) / Real.log 2 := by
    rw [binaryMantissa_log hq]
    exact le_add_of_nonneg_right (div_nonneg hmantissa₀ hlog.le)
  have hv₁ : Real.log (q : ℝ) / Real.log 2 ≤ k + 1 := by
    rw [binaryMantissa_log hq]
    apply add_le_add_right
    exact (div_le_one hlog).2 hmantissa₂
  have hw : (log2Upper bits q : ℝ) - (log2Lower bits q : ℝ) ≤ (1 / 2 : ℝ) ^ bits := by
    have hx : (log2Upper bits q : ℝ) - (log2Lower bits q : ℝ) ≤ (((1 / 2 : ℚ) ^ bits : ℚ) : ℝ) := by
      exact_mod_cast log2Enclosure_width bits hq
    norm_num at hx
    linarith
  have hw₁ := hw.trans (pow_le_one₀ (by norm_num) (by norm_num) : (1 / 2 : ℝ) ^ bits ≤ 1)
  have hbounds := log2Enclosure_bounds bits hq
  have hk : ((Int.log 2 q).natAbs : ℝ) = |k| := by simp [k, Nat.cast_natAbs]
  rw [hk, abs_le, abs_le]
  exact ⟨⟨by linarith [neg_abs_le k, hbounds.2], by linarith [le_abs_self k, hbounds.1]⟩,
    ⟨by linarith [neg_abs_le k, hbounds.2], by linarith [le_abs_self k, hbounds.1]⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
