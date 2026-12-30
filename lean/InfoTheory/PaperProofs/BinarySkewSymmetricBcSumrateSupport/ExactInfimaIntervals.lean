import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogEnclosures

/-! # Certified rational intervals for the optimizer residuals and derivatives -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds (log2Lower log2Upper log2Enclosure_bounds)

/-- Closed intervals with computable rational endpoints. -/
structure RootInterval where
  lower : ℚ
  upper : ℚ

namespace RootInterval

def Contains (I : RootInterval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ x ∧ x ≤ (I.upper : ℝ)

def point (q : ℚ) : RootInterval := ⟨q, q⟩

theorem point_contains (q : ℚ) : (point q).Contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

def add (I J : RootInterval) : RootInterval := ⟨I.lower + J.lower, I.upper + J.upper⟩

def neg (I : RootInterval) : RootInterval := ⟨-I.upper, -I.lower⟩

def sub (I J : RootInterval) : RootInterval := I.add J.neg

private def rounded (l u : ℚ) : RootInterval :=
  let D : ℚ := 2 ^ 100
  ⟨(⌊l * D⌋ : ℚ) / D, (⌈u * D⌉ : ℚ) / D⟩

private theorem rounded_contains {l u : ℚ} {x : ℝ}
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) : (rounded l u).Contains x := by
  let D : ℚ := 2 ^ 100
  have hD : 0 < D := by positivity
  change ((↑((⌊l * D⌋ : ℚ) / D) : ℝ) ≤ x) ∧ x ≤ ((↑((⌈u * D⌉ : ℚ) / D) : ℝ))
  have hL : (⌊l * D⌋ : ℚ) / D ≤ l := (div_le_iff₀ hD).mpr (Int.floor_le _)
  have hU : u ≤ (⌈u * D⌉ : ℚ) / D := (le_div_iff₀ hD).mpr (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr hL).trans hl, hu.trans (Rat.cast_le.mpr hU)⟩

def mul (I J : RootInterval) : RootInterval :=
  let a := I.lower * J.lower
  let b := I.lower * J.upper
  let c := I.upper * J.lower
  let d := I.upper * J.upper
  rounded (min (min a b) (min c d)) (max (max a b) (max c d))

def inv (I : RootInterval) : RootInterval :=
  rounded I.upper⁻¹ I.lower⁻¹

def div (I J : RootInterval) : RootInterval := I.mul J.inv

def log₂ (I : RootInterval) : RootInterval := ⟨log2Lower 96 I.lower, log2Upper 96 I.upper⟩

def entropy (I : RootInterval) : RootInterval :=
  let J := (point 1).sub I
  (I.mul I.log₂).add (J.mul J.log₂) |>.neg

def slopeRatio (I : RootInterval) : RootInterval := ((point 1).sub I).div I

def entropySlope (I : RootInterval) : RootInterval := I.slopeRatio.log₂

private def lnTwo : RootInterval := ⟨693147180559945309417232121458 / 10 ^ 30,
  693147180559945309417232121459 / 10 ^ 30⟩

private theorem lnTwo_contains : lnTwo.Contains (Real.log 2) := by
  have h := InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.atanhLog_bounds 48 (q := 2) (by norm_num) (by norm_num)
  norm_num only [Rat.cast_ofNat] at h
  have hL : (693147180559945309417232121458 : ℚ) / 10 ^ 30 ≤
      InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.atanhLogLower 48 2 := by
    decide +kernel
  have hU : InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.atanhLogLower 48 2 +
      InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.atanhLogTail 48 2 ≤
        (693147180559945309417232121459 : ℚ) / 10 ^ 30 := by
    decide +kernel
  exact ⟨(Rat.cast_le.mpr hL).trans h.1, h.2.trans (by exact_mod_cast hU)⟩

def curvatureDenominator (I : RootInterval) : RootInterval :=
  (lnTwo.mul I).mul ((point 1).sub I)

def entropyCurvature (I : RootInterval) : RootInterval :=
  (point (-1)).div I.curvatureDenominator

theorem add_contains {I J : RootInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x + y) := by
  unfold Contains add
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_contains {I : RootInterval} {x : ℝ} (hx : I.Contains x) : I.neg.Contains (-x) := by
  unfold Contains neg
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem sub_contains {I J : RootInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x - y) := by
  simpa only [sub, sub_eq_add_neg] using add_contains hx (neg_contains hy)

private theorem mul_between {a b x y : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hy),
      (mul_le_mul_of_nonneg_right hb hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hy),
      (mul_le_mul_of_nonpos_right ha hy).trans (le_max_left _ _)⟩

theorem mul_contains {I J : RootInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x * y) := by
  have hL := mul_between hy.1 hy.2 (y := (I.lower : ℝ))
  have hU := mul_between hy.1 hy.2 (y := (I.upper : ℝ))
  rw [mul_comm (J.lower : ℝ) (I.lower : ℝ), mul_comm (J.upper : ℝ) (I.lower : ℝ),
    mul_comm y (I.lower : ℝ)] at hL
  rw [mul_comm (J.lower : ℝ) (I.upper : ℝ), mul_comm (J.upper : ℝ) (I.upper : ℝ),
    mul_comm y (I.upper : ℝ)] at hU
  unfold mul
  apply rounded_contains
  all_goals push_cast
  · apply le_trans _ (mul_between hx.1 hx.2 (y := y)).1
    exact le_min ((min_le_left _ _).trans hL.1) ((min_le_right _ _).trans hU.1)
  · apply (mul_between hx.1 hx.2 (y := y)).2.trans
    exact max_le (hL.2.trans (le_max_left _ _)) (hU.2.trans (le_max_right _ _))

theorem inv_contains {I : RootInterval} {x : ℝ} (h : I.Contains x) (hp : 0 < I.lower) :
    I.inv.Contains x⁻¹ := by
  have hL : 0 < (I.lower : ℝ) := Rat.cast_pos.mpr hp
  have hx := hL.trans_le h.1
  have hU := hx.trans_le h.2
  unfold inv
  apply rounded_contains
  · push_cast
    exact (inv_le_inv₀ hU hx).mpr h.2
  · push_cast
    exact (inv_le_inv₀ hx hL).mpr h.1

theorem div_contains {I J : RootInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (hJ : 0 < J.lower) :
    (I.div J).Contains (x / y) := by
  simpa only [div, div_eq_mul_inv] using mul_contains hx (inv_contains hy hJ)

theorem log₂_contains {I : RootInterval} {x : ℝ} (hx : I.Contains x) (hp : 0 < I.lower) :
    I.log₂.Contains (log2 x) := by
  have hL : 0 < (I.lower : ℝ) := Rat.cast_pos.mpr hp
  have hP := hL.trans_le hx.1
  have hU : 0 < I.upper := Rat.cast_pos.mp (hP.trans_le hx.2)
  unfold log₂ Contains log2
  exact ⟨(log2Enclosure_bounds 96 hp).1.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hL hx.1) (Real.log_nonneg one_le_two)),
    (div_le_div_of_nonneg_right (Real.log_le_log hP hx.2) (Real.log_nonneg one_le_two)).trans
      (log2Enclosure_bounds 96 hU).2⟩

theorem entropy_contains {I : RootInterval} {x : ℝ} (hx : I.Contains x)
    (hp : 0 < I.lower) (hU : I.upper < 1) : I.entropy.Contains (binaryEntropy x) := by
  have hL : 0 < x := (Rat.cast_pos.mpr hp).trans_le hx.1
  have hR : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt (by exact_mod_cast hU))
  have hJ := sub_contains (point_contains 1) hx
  simp only [Rat.cast_one] at hJ
  have hJp : 0 < ((point 1).sub I).lower := by
    change 0 < 1 + -I.upper
    linarith
  have h := neg_contains (add_contains (mul_contains hx (log₂_contains hx hp))
    (mul_contains hJ (log₂_contains hJ hJp)))
  unfold binaryEntropy negPLogP
  rw [ite_eq_right hL.not_ge, ite_eq_right hR.not_ge]
  convert h using 1 <;> first | rfl | ring

theorem entropySlope_contains {I : RootInterval} {x : ℝ} (hx : I.Contains x)
    (hp : 0 < I.lower) (hRatio : 0 < I.slopeRatio.lower) :
    I.entropySlope.Contains (log2 ((1 - x) / x)) := by
  have h := sub_contains (point_contains 1) hx
  simp only [Rat.cast_one] at h
  exact log₂_contains (div_contains h hx hp) hRatio

theorem entropyCurvature_contains {I : RootInterval} {x : ℝ} (hx : I.Contains x)
    (hDen : 0 < I.curvatureDenominator.lower) :
    I.entropyCurvature.Contains (-1 / (Real.log 2 * x * (1 - x))) := by
  have h := sub_contains (point_contains 1) hx
  simp only [Rat.cast_one] at h
  simpa only [Rat.cast_neg, Rat.cast_one, entropyCurvature, curvatureDenominator] using
    div_contains (point_contains (-1)) (mul_contains (mul_contains lnTwo_contains hx) h) hDen

/-- The interval mean-value form retains first-derivative cancellations in
the scalar positivity checks. -/
theorem meanValue_contains (X F D : RootInterval) (f : ℝ → ℝ) (m : ℚ)
    (hm : X.Contains (m : ℝ)) (hF : F.Contains (f (m : ℝ)))
    (hC : ContinuousOn f (Set.Icc (X.lower : ℝ) (X.upper : ℝ)))
    (hD : DifferentiableOn ℝ f (Set.Ioo (X.lower : ℝ) (X.upper : ℝ)))
    (hDeriv : ∀ y, X.Contains y → D.Contains (deriv f y)) {x : ℝ} (hx : X.Contains x) :
    (F.add (D.mul (X.sub (point m)))).Contains (f x) := by
  have hM : ∃ y, X.Contains y ∧ f x = f (m : ℝ) + deriv f y * (x - (m : ℝ)) := by
    rcases lt_trichotomy x (m : ℝ) with h | rfl | h
    · obtain ⟨y, hy, hSlope⟩ := exists_deriv_eq_slope f h
        (hC.mono fun _ ht => ⟨hx.1.trans ht.1, ht.2.trans hm.2⟩)
        (hD.mono fun _ ht => ⟨hx.1.trans_lt ht.1, ht.2.trans_le hm.2⟩)
      refine ⟨y, ⟨hx.1.trans hy.1.le, hy.2.le.trans hm.2⟩, ?_⟩
      have hMul := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hSlope
      nlinarith only [hMul]
    · exact ⟨m, hm, by simp⟩
    · obtain ⟨y, hy, hSlope⟩ := exists_deriv_eq_slope f h
        (hC.mono fun _ ht => ⟨hm.1.trans ht.1, ht.2.trans hx.2⟩)
        (hD.mono fun _ ht => ⟨hm.1.trans_lt ht.1, ht.2.trans_le hx.2⟩)
      refine ⟨y, ⟨hm.1.trans hy.1.le, hy.2.le.trans hx.2⟩, ?_⟩
      have hMul := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hSlope
      linarith only [hMul]
  obtain ⟨y, hy, hValue⟩ := hM
  rw [hValue]
  exact add_contains hF (mul_contains (hDeriv y hy) (sub_contains hx (point_contains m)))

end RootInterval

/-- A finite rational bisection checks strict positivity with any sound
interval enclosure. The left and right children share their exact midpoint. -/
def positiveByBisection (bounds : ℚ → ℚ → Option RootInterval) : ℕ → ℚ → ℚ → Bool
  | 0, l, u => ((bounds l u).map (fun I => decide (0 < I.lower))).getD false
  | fuel + 1, l, u =>
    let m := (l + u) / 2
    ((bounds l u).map (fun I => decide (0 < I.lower))).getD false ||
      (positiveByBisection bounds fuel l m && positiveByBisection bounds fuel m u)

/-- The computed bisection check covers the whole real interval, including
its endpoints and every subdivision midpoint. -/
theorem positiveByBisection_sound (bounds : ℚ → ℚ → Option RootInterval) (f : ℝ → ℝ)
    (hSound : ∀ l u I, bounds l u = some I →
      ∀ x ∈ Set.Icc (l : ℝ) (u : ℝ), I.Contains (f x))
    {fuel : ℕ} {l u : ℚ} (hCheck : positiveByBisection bounds fuel l u = true) :
    ∀ x ∈ Set.Icc (l : ℝ) (u : ℝ), 0 < f x := by
  have hDirect {l u : ℚ}
      (h : ((bounds l u).map (fun I => decide (0 < I.lower))).getD false = true) :
      ∀ x ∈ Set.Icc (l : ℝ) (u : ℝ), 0 < f x := by
    cases hB : bounds l u with
    | none => simp [hB] at h
    | some I =>
      intro x hx
      have hp : 0 < I.lower := by simpa [hB] using h
      exact (Rat.cast_pos.mpr hp).trans_le (hSound l u I hB x hx).1
  induction fuel generalizing l u with
  | zero => exact hDirect hCheck
  | succ fuel ih =>
    rw [positiveByBisection, Bool.or_eq_true, Bool.and_eq_true] at hCheck
    rcases hCheck with h | ⟨hL, hR⟩
    · exact hDirect h
    · intro x hx
      rcases le_total x (((l + u) / 2 : ℚ) : ℝ) with h | h
      · exact ih hL x ⟨hx.1, h⟩
      · exact ih hR x ⟨h, hx.2⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.positiveByBisection_sound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.mul_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.div_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.entropy_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.entropySlope_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.entropyCurvature_contains,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootInterval.meanValue_contains] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
