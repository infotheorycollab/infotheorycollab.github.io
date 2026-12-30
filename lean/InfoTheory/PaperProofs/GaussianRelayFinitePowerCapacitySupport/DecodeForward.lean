import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar Gaussian decode-and-forward and weighted-cut optimizations. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The Gaussian channel rate in bits per channel use. -/
def gaussianRate (q : ℝ) : ℝ := Real.log (1 + q) / (2 * Real.log 2)

/-- The source-to-relay SNR coefficient. -/
def relaySnr (a ρ : ℝ) : ℝ := a ^ 2 * (1 - ρ ^ 2)

/-- The multiple-access SNR coefficient. -/
def destinationSnr (s ρ : ℝ) : ℝ := 1 + s ^ 2 + 2 * s * ρ

/-- The Gaussian decode-and-forward rate in the manuscript's channel model. -/
def decodeForwardRate (a s P : ℝ) : ℝ :=
  sSup ((fun ρ ↦ min (gaussianRate (relaySnr a ρ * P))
    (gaussianRate (destinationSnr s ρ * P))) '' Set.Icc 0 1)

/-- The expression optimized in the weighted Gaussian cut. -/
def weightedGaussianRate (a s P μ ρ : ℝ) : ℝ :=
  (1 - μ) * gaussianRate (destinationSnr s ρ * P) + μ * gaussianRate (relaySnr a ρ * P)

/-- The maximum in the weighted cut of Theorem 1(a). -/
def weightedCutRate (a s P μ : ℝ) : ℝ :=
  sSup (weightedGaussianRate a s P μ '' Set.Icc 0 1)

/-- The DF crossing in the unsaturated regime. -/
def crossingCorrelation (a s : ℝ) : ℝ :=
  (Real.sqrt ((a ^ 2 - 1) * (a ^ 2 - s ^ 2)) - s) / a ^ 2

/-- The squared relay-strength threshold in Theorem 1(b). -/
def thresholdSq (a : ℝ) : ℝ :=
  a ^ 2 * (a ^ 2 - 1) ^ 3 / (a ^ 4 + (a ^ 2 - 1) ^ 3)

/-- The weight that supports DF at its correlation crossing. -/
def crossingWeight (a s : ℝ) : ℝ :=
  s / (s + a ^ 2 * crossingCorrelation a s)

theorem gaussianRate_mono {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    gaussianRate q₁ ≤ gaussianRate q₂ := by
  unfold gaussianRate
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

theorem relaySnr_nonneg (a : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ relaySnr a ρ :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hρ.1 hρ.2))

theorem destinationSnr_nonneg {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    0 ≤ destinationSnr s ρ := by
  unfold destinationSnr
  positivity

theorem relaySnr_antitone (a : ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    relaySnr a ρ₂ ≤ relaySnr a ρ₁ :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ hρ₁ hρ 2) 1) (sq_nonneg _)

theorem destinationSnr_monotone {s ρ₁ ρ₂ : ℝ} (hs : 0 ≤ s) (hρ : ρ₁ ≤ ρ₂) :
    destinationSnr s ρ₁ ≤ destinationSnr s ρ₂ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ (by positivity))

theorem weighted_gaussian_le_weighted_cut {a s P μ ρ : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    weightedGaussianRate a s P μ ρ ≤ weightedCutRate a s P μ := by
  unfold weightedCutRate
  refine le_csSup ?_ (Set.mem_image_of_mem (weightedGaussianRate a s P μ) hρ)
  refine ⟨(1 - μ) * gaussianRate (destinationSnr s 1 * P) +
    μ * gaussianRate (relaySnr a 0 * P), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  unfold weightedGaussianRate
  have hd := gaussianRate_mono (mul_nonneg (destinationSnr_nonneg hs hτ.1) hP)
    (mul_le_mul_of_nonneg_right (destinationSnr_monotone hs hτ.2) hP)
  have hr := gaussianRate_mono (mul_nonneg (relaySnr_nonneg a hτ) hP)
    (mul_le_mul_of_nonneg_right (relaySnr_antitone a le_rfl hτ.1) hP)
  exact add_le_add (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hμ.2))
    (mul_le_mul_of_nonneg_left hr hμ.1)

theorem crossingCorrelation_spec {a s : ℝ} (ha : 1 < a) (hs : 0 ≤ s)
    (hSat : s ^ 2 ≤ a ^ 2 - 1) :
    crossingCorrelation a s ∈ Set.Ico (0 : ℝ) 1 ∧
      relaySnr a (crossingCorrelation a s) = destinationSnr s (crossingCorrelation a s) ∧
      (s ^ 2 < a ^ 2 - 1 → 0 < crossingCorrelation a s) := by
  let A := a ^ 2
  let D := Real.sqrt ((A - 1) * (A - s ^ 2))
  let ρ := crossingCorrelation a s
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hD₂ : D ^ 2 = (A - 1) * (A - s ^ 2) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hA.le) (by linarith))
  have hdifference : D ^ 2 - s ^ 2 = A * (A - 1 - s ^ 2) := by rw [hD₂]; ring
  have hD : s ≤ D := by
    apply (sq_le_sq₀ hs hD₀).mp
    exact sub_nonneg.mp (hdifference ▸ mul_nonneg hA₀.le (by linarith))
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hD) hA₀.le
  have hρ_mul : ρ * A = D - s := by
    change ((D - s) / A) * A = D - s
    exact div_mul_cancel₀ _ hA₀.ne'
  have hzero : A * (A * ρ ^ 2 + 2 * s * ρ + (1 + s ^ 2 - A)) = 0 := calc
    _ = (ρ * A + s) ^ 2 - D ^ 2 := by rw [hD₂]; ring
    _ = 0 := by rw [hρ_mul]; ring
  have hquad := (mul_eq_zero.mp hzero).resolve_left hA₀.ne'
  have hρ_lt : ρ < 1 := by
    by_contra! h
    have hρsq : 1 ≤ ρ ^ 2 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) h 2
    have hf := mul_nonneg hA₀.le (sub_nonneg.mpr hρsq)
    have hsρ := mul_nonneg hs hρ
    nlinarith only [hquad, hf, hsρ, sq_nonneg s]
  refine ⟨⟨hρ, hρ_lt⟩, ?_, ?_⟩
  · change A * (1 - ρ ^ 2) = 1 + s ^ 2 + 2 * s * ρ
    linarith only [hquad]
  · intro hSat'
    have hD' : s < D := by
      have hPositive := mul_pos hA₀ (show 0 < A - 1 - s ^ 2 by linarith)
      exact (sq_lt_sq₀ hs hD₀).mp (sub_pos.mp (hdifference ▸ hPositive))
    exact div_pos (sub_pos.mpr hD') hA₀

theorem decode_forward_at_crossing {a s P : ℝ} (ha : 1 < a) (hs : 0 ≤ s)
    (hSat : s ^ 2 ≤ a ^ 2 - 1) (hP : 0 ≤ P) :
    decodeForwardRate a s P = gaussianRate (relaySnr a (crossingCorrelation a s) * P) := by
  let ρ₀ := crossingCorrelation a s
  obtain ⟨hρ₀', hCross, _⟩ := crossingCorrelation_spec ha hs hSat
  have hρ₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ₀'.1, hρ₀'.2.le⟩
  have hGreatest : IsGreatest
      ((fun ρ ↦ min (gaussianRate (relaySnr a ρ * P))
        (gaussianRate (destinationSnr s ρ * P))) '' Set.Icc 0 1)
      (gaussianRate (relaySnr a ρ₀ * P)) := by
    constructor
    · refine ⟨ρ₀, hρ₀, ?_⟩
      change min (gaussianRate (relaySnr a ρ₀ * P)) (gaussianRate (destinationSnr s ρ₀ * P)) = _
      rw [← hCross, min_self]
    · rintro _ ⟨ρ, hρ, rfl⟩
      rcases le_total ρ ρ₀ with h | h
      · rw [hCross]
        exact (min_le_right _ _).trans
          (gaussianRate_mono (mul_nonneg (destinationSnr_nonneg hs hρ.1) hP)
            (mul_le_mul_of_nonneg_right (destinationSnr_monotone hs h) hP))
      · exact (min_le_left _ _).trans
          (gaussianRate_mono (mul_nonneg (relaySnr_nonneg a hρ) hP)
            (mul_le_mul_of_nonneg_right (relaySnr_antitone a hρ₀.1 h) hP))
  exact hGreatest.csSup_eq

theorem decode_forward_at_zero {a s P : ℝ} (hP : 0 ≤ P) (h : a ^ 2 ≤ 1 + s ^ 2) :
    decodeForwardRate a s P = gaussianRate (a ^ 2 * P) := by
  have hGreatest : IsGreatest
      ((fun ρ ↦ min (gaussianRate (relaySnr a ρ * P))
        (gaussianRate (destinationSnr s ρ * P))) '' Set.Icc 0 1)
      (gaussianRate (a ^ 2 * P)) := by
    constructor
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hRate := gaussianRate_mono (mul_nonneg (sq_nonneg a) hP)
        (mul_le_mul_of_nonneg_right h hP)
      simpa only [relaySnr, destinationSnr, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        sub_zero, mul_one, mul_zero, add_zero] using min_eq_left hRate
    · rintro _ ⟨ρ, hρ, rfl⟩
      have hBound : relaySnr a ρ ≤ a ^ 2 := by
        simpa only [relaySnr, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, mul_one] using
          relaySnr_antitone a le_rfl hρ.1
      exact (min_le_left _ _).trans (gaussianRate_mono (mul_nonneg (relaySnr_nonneg a hρ) hP)
        (mul_le_mul_of_nonneg_right hBound hP))
  exact hGreatest.csSup_eq

theorem thresholdSq_lt_saturation {a : ℝ} (ha : 1 < a) :
    thresholdSq a < a ^ 2 - 1 := by
  have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
  have hDen : 0 < a ^ 4 + (a ^ 2 - 1) ^ 3 :=
    add_pos_of_nonneg_of_pos (pow_nonneg (by linarith) _) (pow_pos (sub_pos.mpr hA) _)
  have hGap : 0 < (a ^ 2 - 1) * (2 * a ^ 2 - 1) :=
    mul_pos (by linarith) (by linarith)
  unfold thresholdSq
  apply (div_lt_iff₀ hDen).mpr
  nlinarith only [hGap]

theorem thresholdSq_iff_crossingWeight {a s : ℝ} (ha : 1 < a) (hs : 0 ≤ s)
    (hSat : s ^ 2 ≤ a ^ 2 - 1) :
    s ^ 2 ≤ thresholdSq a ↔ crossingWeight a s ≤ 1 - 1 / a ^ 2 := by
  let A := a ^ 2
  let D := Real.sqrt ((A - 1) * (A - s ^ 2))
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hDen : 0 < a ^ 4 + (A - 1) ^ 3 :=
    add_pos_of_nonneg_of_pos (pow_nonneg (by linarith) _) (pow_pos (sub_pos.mpr hA) _)
  have hDsquare : D ^ 2 = (A - 1) * (A - s ^ 2) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hA.le) (by linarith))
  have hDpos : 0 < D := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hA) (by linarith))
  have hAs : 0 ≤ s * A := mul_nonneg hs hA₀.le
  have hAD : 0 ≤ (A - 1) * D := mul_nonneg (sub_nonneg.mpr hA.le) hDpos.le
  have hWeight : crossingWeight a s = s / D := by
    unfold crossingWeight crossingCorrelation
    change s / (s + A * ((D - s) / A)) = s / D
    rw [mul_div_cancel₀ _ (by linarith : A ≠ 0)]
    ring
  have hCutoff : 1 - 1 / A = (A - 1) / A := by
    rw [sub_div, div_self (by linarith : A ≠ 0)]
  change s ^ 2 ≤ A * (A - 1) ^ 3 / (a ^ 4 + (A - 1) ^ 3) ↔ crossingWeight a s ≤ 1 - 1 / A
  rw [hWeight, hCutoff, div_le_div_iff₀ hDpos hA₀, ← sq_le_sq₀ hAs hAD, le_div_iff₀ hDen,
    mul_pow (A - 1), hDsquare, show a ^ 4 = A ^ 2 by dsimp [A]; ring]
  constructor <;> intro h <;> nlinarith only [h]

private theorem gaussianRate_le_tangent {q q₀ : ℝ} (hq : 0 ≤ q) (hq₀ : 0 ≤ q₀) :
    gaussianRate q ≤ gaussianRate q₀ + (q - q₀) / (1 + q₀) / (2 * Real.log 2) := by
  have h₁ : 0 < 1 + q := by linarith
  have h₀ : 0 < 1 + q₀ := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [Real.log_div h₁.ne' h₀.ne', div_sub_one h₀.ne'] at h
  unfold gaussianRate
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  rw [show 1 + q - (1 + q₀) = q - q₀ by ring] at h
  linarith only [h]

/-- The weight that supports the crossing gives the same maximum as DF. -/
theorem weighted_cut_at_crossing {a s P : ℝ} (ha : 1 < a) (hs : 0 ≤ s)
    (hSat : s ^ 2 ≤ a ^ 2 - 1) (hP : 0 ≤ P) :
    weightedCutRate a s P (crossingWeight a s) = decodeForwardRate a s P := by
  let ρ₀ := crossingCorrelation a s
  let μ := crossingWeight a s
  let q₀ := relaySnr a ρ₀ * P
  obtain ⟨hρ₀', hCross, hρ₀pos⟩ := crossingCorrelation_spec ha hs hSat
  have hρ₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ₀'.1, hρ₀'.2.le⟩
  have hq₀ : 0 ≤ q₀ := mul_nonneg (relaySnr_nonneg a hρ₀) hP
  have hA : 0 < a ^ 2 := pow_pos (by linarith) 2
  have hZ : 0 < s + a ^ 2 * ρ₀ := by
    rcases hs.eq_or_lt with hs₀ | hs₀
    · have hs' : s ^ 2 < a ^ 2 - 1 := by
        rw [← hs₀]
        nlinarith only [ha, sq_nonneg (a - 1)]
      exact add_pos_of_nonneg_of_pos hs (mul_pos hA (hρ₀pos hs'))
    · exact add_pos_of_pos_of_nonneg hs₀ (mul_nonneg hA.le hρ₀.1)
  have hμ₀ : 0 ≤ μ := div_nonneg hs hZ.le
  have hμ₁ : μ ≤ 1 := (div_le_one hZ).mpr (le_add_of_nonneg_right (mul_nonneg hA.le hρ₀.1))
  have hStationarity : (1 - μ) * s = μ * a ^ 2 * ρ₀ := by
    change (1 - s / (s + a ^ 2 * ρ₀)) * s = s / (s + a ^ 2 * ρ₀) * a ^ 2 * ρ₀
    field_simp [hZ.ne']
    ring
  let f := fun ρ ↦ (1 - μ) * gaussianRate (destinationSnr s ρ * P) +
    μ * gaussianRate (relaySnr a ρ * P)
  have hCrossP : destinationSnr s ρ₀ * P = q₀ := by rw [← hCross]
  have hf₀ : f ρ₀ = gaussianRate q₀ := by dsimp only [f]; rw [hCrossP]; ring
  have hGreatest : IsGreatest (f '' Set.Icc (0 : ℝ) 1) (gaussianRate q₀) := by
    constructor
    · exact ⟨ρ₀, hρ₀, hf₀⟩
    · rintro _ ⟨ρ, hρ, rfl⟩
      let q₁ := relaySnr a ρ * P
      let q₂ := destinationSnr s ρ * P
      have hq₁ : 0 ≤ q₁ := mul_nonneg (relaySnr_nonneg a hρ) hP
      have hq₂ : 0 ≤ q₂ := mul_nonneg (destinationSnr_nonneg hs hρ.1) hP
      have h₁ := gaussianRate_le_tangent hq₁ hq₀
      have h₂ := gaussianRate_le_tangent hq₂ hq₀
      have hSnr₁ : q₁ - q₀ = -a ^ 2 * (ρ ^ 2 - ρ₀ ^ 2) * P := by
        dsimp only [q₁, q₀, relaySnr]
        ring
      have hSnr₂ : q₂ - q₀ = 2 * s * (ρ - ρ₀) * P := by
        rw [← hCrossP]
        dsimp only [q₂, destinationSnr]
        ring
      have hSnr : (1 - μ) * (q₂ - q₀) + μ * (q₁ - q₀) =
          -(μ * a ^ 2 * P * (ρ - ρ₀) ^ 2) := by
        rw [hSnr₁, hSnr₂]
        calc
          _ = ((1 - μ) * s) * (2 * (ρ - ρ₀) * P) +
              μ * (-a ^ 2 * (ρ ^ 2 - ρ₀ ^ 2) * P) := by ring
          _ = _ := by rw [hStationarity]; ring
      have hError : ((1 - μ) * (q₂ - q₀) + μ * (q₁ - q₀)) /
          (1 + q₀) / (2 * Real.log 2) ≤ 0 := by
        rw [hSnr]
        have hd₀ : 0 ≤ 1 + q₀ := by positivity
        have hd₁ : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
        exact div_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg hμ₀ hA.le) hP) (sq_nonneg _))) hd₀) hd₁
      calc
        f ρ ≤ (1 - μ) * (gaussianRate q₀ + (q₂ - q₀) / (1 + q₀) / (2 * Real.log 2)) +
            μ * (gaussianRate q₀ + (q₁ - q₀) / (1 + q₀) / (2 * Real.log 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hμ₁))
            (mul_le_mul_of_nonneg_left h₁ hμ₀)
        _ = gaussianRate q₀ + ((1 - μ) * (q₂ - q₀) + μ * (q₁ - q₀)) /
            (1 + q₀) / (2 * Real.log 2) := by ring
        _ ≤ gaussianRate q₀ := add_le_of_nonpos_right hError
  exact hGreatest.csSup_eq.trans (decode_forward_at_crossing ha hs hSat hP).symm

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
