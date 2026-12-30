import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EgnSharpness
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The scalar finite-power bounds for the exterior capacity gap. -/

noncomputable section

open Filter
open scoped Asymptotics

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The correction to the DF crossing SNR in the transition strip. -/
def transitionGap (a s : ℝ) : ℝ :=
  (s - a ^ 2 * (a ^ 2 - 1) * crossingCorrelation a s) ^ 2 / (a ^ 4 * (a ^ 2 - 1))

/-- The excess Jensen SNR over DF saturation in the high relay power regime. -/
def saturationGap (a s : ℝ) : ℝ :=
  (s ^ 2 - (a ^ 2 - 1)) / a ^ 2 + s ^ 2 / (a ^ 4 * (a ^ 2 - 1))

/-- Gaussian compress-and-forward with the paper's normalized SNRs. -/
def compressForwardRate (a s P : ℝ) : ℝ :=
  gaussianRate (P + a ^ 2 * s ^ 2 * P ^ 2 / ((1 + a ^ 2 + s ^ 2) * P + 1))

/-- The weighted average SNR at the largest admissible Lagrange weight. -/
def jensenSnr (a s ρ : ℝ) : ℝ :=
  destinationSnr s ρ / a ^ 2 + (a ^ 2 - 1) * (1 - ρ ^ 2)

/-- A general weighted Gaussian rate is bounded by the rate at its average SNR. -/
theorem gaussian_rate_weighted_le {q₁ q₂ μ : ℝ}
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - μ) * gaussianRate q₂ + μ * gaussianRate q₁ ≤
      gaussianRate ((1 - μ) * q₂ + μ * q₁) := by
  have hμ₀ : 0 ≤ μ := hμ.1
  have hμ₁ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 + q₂ ∈ Set.Ioi (0 : ℝ) by exact add_pos_of_pos_of_nonneg zero_lt_one h₂)
    (show 1 + q₁ ∈ Set.Ioi (0 : ℝ) by exact add_pos_of_pos_of_nonneg zero_lt_one h₁)
    hμ₁ hμ₀ (sub_add_cancel 1 μ)
  simp only [smul_eq_mul] at hlog
  have hden : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  unfold gaussianRate
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hden
  convert hlog using 2
  ring

/-- A rate difference equals the Gaussian rate at the relative SNR increment. -/
theorem gaussian_rate_sub {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    gaussianRate (q + δ) - gaussianRate q = gaussianRate (δ / (1 + q)) := by
  have hq₁ : 0 < 1 + q := by linarith
  have hqδ : 0 < 1 + (q + δ) := by linarith
  unfold gaussianRate
  rw [← sub_div, ← Real.log_div hqδ.ne' hq₁.ne']
  congr 2
  rw [show 1 + (q + δ) = (1 + q) + δ by ring, add_div, div_self hq₁.ne']

theorem gaussian_rate_lt {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ < q₂) :
    gaussianRate q₁ < gaussianRate q₂ := by
  unfold gaussianRate
  exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith))
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- The Jensen estimate for the maximal admissible weight. -/
theorem weighted_cut_le_of_jensen {a s P K : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hK : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, jensenSnr a s ρ ≤ K) :
    weightedCutRate a s P (1 - 1 / a ^ 2) ≤ gaussianRate (K * P) := by
  have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < a ^ 2 := by linarith
  have hμ : 1 - 1 / a ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hA₀).mpr hA.le),
      sub_le_self _ (div_nonneg zero_le_one hA₀.le)⟩
  unfold weightedCutRate
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    have hLeft : 0 ≤ relaySnr a ρ * P := mul_nonneg (relaySnr_nonneg a hρ) hP
    have hRight : 0 ≤ destinationSnr s ρ * P := mul_nonneg (destinationSnr_nonneg hs hρ.1) hP
    have hSnr : (1 - (1 - 1 / a ^ 2)) * (destinationSnr s ρ * P) +
        (1 - 1 / a ^ 2) * (relaySnr a ρ * P) = jensenSnr a s ρ * P := by
      unfold jensenSnr relaySnr
      field_simp [hA₀.ne']
      ring
    have hJ := gaussian_rate_weighted_le hLeft hRight hμ
    unfold weightedGaussianRate
    refine hJ.trans ?_
    rw [hSnr]
    apply gaussianRate_mono _ (mul_le_mul_of_nonneg_right (hK ρ hρ) hP)
    rw [← hSnr]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hμ.2) hRight) (mul_nonneg hμ.1 hLeft)

private theorem complete_square_upper {c x d : ℝ} (hd : 0 < d) :
    -d * x ^ 2 + 2 * c * x ≤ c ^ 2 / d := by
  apply (le_div_iff₀ hd).mpr
  nlinarith only [sq_nonneg (d * x - c)]

/-- The quadratic transition-strip bound before applying the operational converse. -/
theorem weighted_cut_transition_gap {a s P : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (hP : 0 < P)
    (hSat : s ^ 2 ≤ a ^ 2 - 1) :
    weightedCutRate a s P (1 - 1 / a ^ 2) - decodeForwardRate a s P ≤
      gaussianRate (transitionGap a s * P / (1 + relaySnr a (crossingCorrelation a s) * P)) := by
  let ρ₀ := crossingCorrelation a s
  let A := a ^ 2
  let d := A - 1
  let q := relaySnr a ρ₀
  let c := s / A - d * ρ₀
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hd : 0 < d := sub_pos.mpr hA
  obtain ⟨hρ, hCross, _⟩ := crossingCorrelation_spec ha hs hSat
  have hq : 0 ≤ q := relaySnr_nonneg a ⟨hρ.1, hρ.2.le⟩
  have hδ : c ^ 2 / d = transitionGap a s := by
    unfold transitionGap
    change (s / A - d * ρ₀) ^ 2 / d = (s - A * d * ρ₀) ^ 2 / (a ^ 4 * d)
    rw [show a ^ 4 = A ^ 2 by dsimp [A]; ring]
    field_simp [hA₀.ne', hd.ne']
  have hAtCross : jensenSnr a s ρ₀ = q := by
    change destinationSnr s ρ₀ / A + d * (1 - ρ₀ ^ 2) = relaySnr a ρ₀
    rw [← hCross]
    change (A * (1 - ρ₀ ^ 2)) / A + d * (1 - ρ₀ ^ 2) = A * (1 - ρ₀ ^ 2)
    rw [mul_comm A, mul_div_cancel_right₀ _ hA₀.ne']
    dsimp only [d]
    ring
  have hBound (ρ : ℝ) : jensenSnr a s ρ ≤ q + transitionGap a s := by
    rw [← hAtCross, ← hδ]
    have hDiff : jensenSnr a s ρ - jensenSnr a s ρ₀ = -d * (ρ - ρ₀) ^ 2 + 2 * c * (ρ - ρ₀) := by
      unfold jensenSnr destinationSnr
      dsimp only [c, d, A]
      field_simp [hA₀.ne']
      ring
    linarith only [hDiff, complete_square_upper (c := c) (x := ρ - ρ₀) hd]
  have hUpper := weighted_cut_le_of_jensen ha hs hP.le (fun ρ _ ↦ hBound ρ)
  rw [decode_forward_at_crossing ha hs hSat hP.le]
  change weightedCutRate a s P (1 - 1 / a ^ 2) - gaussianRate (q * P) ≤ _
  refine (sub_le_sub_right hUpper _).trans ?_
  rw [add_mul, gaussian_rate_sub (mul_nonneg hq hP.le) (mul_nonneg ?_ hP.le)]
  rw [← hδ]
  exact div_nonneg (sq_nonneg _) hd.le

/-- The transition-strip logarithmic correction is uniformly at most the rate at SNR `a⁻⁶`. -/
theorem transition_gap_uniform {a s P : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (hP : 0 < P)
    (hOutside : thresholdSq a < s ^ 2) (hSat : s ^ 2 ≤ a ^ 2 - 1) :
    gaussianRate (transitionGap a s * P / (1 + relaySnr a (crossingCorrelation a s) * P)) ≤
      gaussianRate (1 / a ^ 6) := by
  let A := a ^ 2
  let d := A - 1
  let ρ := crossingCorrelation a s
  let q := relaySnr a ρ
  let v := s - A * d * ρ
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hd : 0 < d := sub_pos.mpr hA
  have hA₆ : 0 < a ^ 6 := pow_pos (by linarith) _
  have hThreshold₀ : 0 ≤ thresholdSq a := by
    unfold thresholdSq
    exact div_nonneg (mul_nonneg hA₀.le (pow_nonneg hd.le _))
      (add_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hd.le _))
  have hs₀ : 0 < s := lt_of_le_of_ne hs (fun h ↦ by rw [← h] at hOutside; nlinarith)
  obtain ⟨hρ, hCross, _⟩ := crossingCorrelation_spec ha hs hSat
  have hZ : 0 < s + A * ρ := add_pos_of_pos_of_nonneg hs₀ (mul_nonneg hA₀.le hρ.1)
  have hLarge : 1 - 1 / A < crossingWeight a s := by
    exact lt_of_not_ge (fun h ↦ (not_le.mpr hOutside) ((thresholdSq_iff_crossingWeight ha hs hSat).mpr h))
  have hV : 0 < v := by
    change 1 - 1 / A < s / (s + A * ρ) at hLarge
    rw [show 1 - 1 / A = d / A by dsimp only [d]; rw [sub_div, div_self hA₀.ne']] at hLarge
    have h := (div_lt_div_iff₀ hA₀ hZ).mp hLarge
    dsimp only [v, d]
    nlinarith only [h]
  have hVSq : v ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hV.le (sub_le_self _
    (mul_nonneg (mul_nonneg hA₀.le hd.le) hρ.1)) 2
  have hQ : q = A * (1 - ρ ^ 2) := rfl
  have hS : s ^ 2 ≤ d * (1 - ρ ^ 2) := by
    change A * (1 - ρ ^ 2) = 1 + s ^ 2 + 2 * s * ρ at hCross
    dsimp only [d]
    nlinarith only [hCross, mul_nonneg hs hρ.1, sq_nonneg ρ]
  have hδ : transitionGap a s * a ^ 6 = v ^ 2 * A / d := by
    unfold transitionGap
    change v ^ 2 / (a ^ 4 * d) * a ^ 6 = v ^ 2 * A / d
    have ha₀ : a ≠ 0 := by linarith
    field_simp [hd.ne', ha₀]
    dsimp only [A]
  have hBound : transitionGap a s * a ^ 6 ≤ q := by
    rw [hδ, hQ]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (hVSq.trans hS) hA₀.le]
  have hq : 0 ≤ q := relaySnr_nonneg a ⟨hρ.1, hρ.2.le⟩
  have hDen : 0 < 1 + q * P := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq hP.le)
  apply gaussianRate_mono
  · exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (by linarith) _) hd.le)) hP.le) hDen.le
  · change transitionGap a s * P / (1 + q * P) ≤ 1 / a ^ 6
    apply (div_le_div_iff₀ hDen hA₆).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hBound hP.le]

/-- Quadratic vanishing of the transition-strip correction at the exact threshold. -/
theorem transition_gap_quadratic {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, Real.sqrt (thresholdSq a) ≤ s → s ^ 2 ≤ a ^ 2 - 1 →
      transitionGap a s ≤ K * (s - Real.sqrt (thresholdSq a)) ^ 2 := by
  let A := a ^ 2
  let d := A - 1
  let s₀ := Real.sqrt (thresholdSq a)
  let L := fun s : ℝ ↦ Real.sqrt (d * (A - s ^ 2))
  let c := A + 2 * d ^ 2 * Real.sqrt d / L s₀
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hd : 0 < d := sub_pos.mpr hA
  have hA4 : 0 < a ^ 4 := pow_pos (by linarith) _
  have hDen : 0 < A ^ 2 + d ^ 3 := add_pos (pow_pos hA₀ _) (pow_pos hd _)
  have hDef : thresholdSq a = A * d ^ 3 / (A ^ 2 + d ^ 3) := by
    unfold thresholdSq
    rw [show a ^ 4 = A ^ 2 by dsimp [A]; ring]
  have hThresh : 0 ≤ thresholdSq a := by rw [hDef]; positivity
  have hs₀ : 0 ≤ s₀ := Real.sqrt_nonneg _
  have hs₀sq : s₀ ^ 2 = thresholdSq a := Real.sq_sqrt hThresh
  have hs₀small : s₀ ^ 2 < d := hs₀sq ▸ thresholdSq_lt_saturation ha
  have hL₀ : 0 < L s₀ := Real.sqrt_pos.mpr (mul_pos hd (by dsimp [d] at *; linarith))
  have hLsq (s : ℝ) (hs : s ^ 2 ≤ d) : (L s) ^ 2 = d * (A - s ^ 2) :=
    Real.sq_sqrt (mul_nonneg hd.le (by dsimp [d] at hs; linarith))
  have hBalance : A * s₀ = d * L s₀ := by
    have h₁ := (eq_div_iff hDen.ne').mp (hs₀sq.trans hDef)
    have hSq : (A * s₀) ^ 2 = (d * L s₀) ^ 2 := by
      rw [mul_pow, mul_pow, hLsq s₀ hs₀small.le]
      nlinarith only [h₁]
    have hLeft := mul_nonneg hA₀.le hs₀
    have hRight := mul_nonneg hd.le hL₀.le
    exact le_antisymm ((sq_le_sq₀ hLeft hRight).mp hSq.le) ((sq_le_sq₀ hRight hLeft).mp hSq.ge)
  have hc : 0 ≤ c := add_nonneg hA₀.le
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.sqrt_nonneg _)) hL₀.le)
  refine ⟨c ^ 2 / (a ^ 4 * d), div_nonneg (sq_nonneg _) (mul_nonneg hA4.le hd.le), ?_⟩
  intro s hs hSat
  have hs₁ := hs₀.trans hs
  have hLs : 0 ≤ L s := Real.sqrt_nonneg _
  have hSum : 0 < L s₀ + L s := add_pos_of_pos_of_nonneg hL₀ hLs
  have hDiff : L s₀ - L s = d * (s ^ 2 - s₀ ^ 2) / (L s₀ + L s) := by
    apply (eq_div_iff hSum.ne').mpr
    nlinarith only [hLsq s₀ hs₀small.le, hLsq s hSat]
  have hSqdiff : 0 ≤ s ^ 2 - s₀ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hs₀ hs 2)
  have hD0 : 0 ≤ L s₀ - L s := by rw [hDiff]; exact div_nonneg (mul_nonneg hd.le hSqdiff) hSum.le
  have hsBound : s ≤ Real.sqrt d := (Real.le_sqrt hs₁ hd.le).mpr hSat
  have hLin : L s₀ - L s ≤ d * (2 * Real.sqrt d) * (s - s₀) / L s₀ := by
    rw [hDiff]
    refine (div_le_div_of_nonneg_left (mul_nonneg hd.le hSqdiff) hL₀
      (le_add_of_nonneg_right hLs)).trans ?_
    apply div_le_div_of_nonneg_right _ hL₀.le
    have h := mul_le_mul_of_nonneg_right
      (show s + s₀ ≤ 2 * Real.sqrt d by linarith only [hsBound, hs]) (sub_nonneg.mpr hs)
    nlinarith only [mul_le_mul_of_nonneg_left h hd.le]
  have hNum : s - A * d * crossingCorrelation a s = A * (s - s₀) + d * (L s₀ - L s) := by
    change s - A * d * ((L s - s) / A) = _
    have hCancel : A * d * ((L s - s) / A) = d * (L s - s) := by
      rw [mul_comm A d, mul_assoc, mul_div_cancel₀ _ hA₀.ne']
    rw [hCancel]
    have hAd : d + 1 = A := by dsimp [d]; ring
    nlinarith only [hBalance, congrArg (· * s) hAd]
  have hNumPos : 0 ≤ s - A * d * crossingCorrelation a s := by
    rw [hNum]
    exact add_nonneg (mul_nonneg hA₀.le (sub_nonneg.mpr hs)) (mul_nonneg hd.le hD0)
  have hNumBound : s - A * d * crossingCorrelation a s ≤ c * (s - s₀) := by
    rw [hNum]
    have h := mul_le_mul_of_nonneg_left hLin hd.le
    dsimp only [c]
    linarith only [h, show d * (d * (2 * Real.sqrt d) * (s - s₀) / L s₀) =
      (2 * d ^ 2 * Real.sqrt d / L s₀) * (s - s₀) by ring]
  unfold transitionGap
  change (s - A * d * crossingCorrelation a s) ^ 2 / (a ^ 4 * d) ≤ _
  calc
    _ ≤ (c * (s - s₀)) ^ 2 / (a ^ 4 * d) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hNumPos hNumBound 2) (mul_nonneg hA4.le hd.le)
    _ = _ := by rw [mul_pow, div_mul_eq_mul_div]

/-- The weighted-cut branch of the high-relay-power capacity-gap bound. -/
theorem weighted_cut_saturation_gap {a s P : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (hP : 0 < P)
    (hSat : a ^ 2 - 1 ≤ s ^ 2) :
    weightedCutRate a s P (1 - 1 / a ^ 2) - decodeForwardRate a s P ≤
      gaussianRate (saturationGap a s * P / (1 + a ^ 2 * P)) := by
  let A := a ^ 2
  let d := A - 1
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hd : 0 < d := sub_pos.mpr hA
  have he : 0 ≤ saturationGap a s := by
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hSat) hA₀.le)
      (div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) hd.le))
  have hBound (ρ : ℝ) : jensenSnr a s ρ ≤ A + saturationGap a s := by
    have hDiff : jensenSnr a s ρ = A + (s ^ 2 - d) / A + (-d * ρ ^ 2 + 2 * (s / A) * ρ) := by
      unfold jensenSnr destinationSnr
      dsimp only [A, d]
      field_simp [hA₀.ne']
      ring
    have hDiv : (s / A) ^ 2 / d = s ^ 2 / (a ^ 4 * d) := by
      rw [show a ^ 4 = A ^ 2 by dsimp [A]; ring, div_pow, div_div]
    rw [hDiff]
    unfold saturationGap
    have hSq := complete_square_upper (c := s / A) (x := ρ) hd
    rw [hDiv] at hSq
    linarith only [hSq]
  have hUpper := weighted_cut_le_of_jensen ha hs hP.le (fun ρ _ ↦ hBound ρ)
  rw [decode_forward_at_zero hP.le (by linarith)]
  refine (sub_le_sub_right hUpper _).trans ?_
  rw [add_mul, gaussian_rate_sub (mul_nonneg hA₀.le hP.le) (mul_nonneg he hP.le)]

/-- Exact CF factorization for the broadcast-cut branch of the high-power gap. -/
theorem broadcast_cut_sub_cf {a s P : ℝ} (hP : 0 ≤ P) :
    gaussianRate ((1 + a ^ 2) * P) - compressForwardRate a s P =
      gaussianRate (a ^ 2 * P / (1 + (1 + s ^ 2) * P)) := by
  let X := 1 + (1 + a ^ 2) * P
  let Y := 1 + (1 + s ^ 2) * P
  let D := (1 + a ^ 2 + s ^ 2) * P + 1
  let Z := 1 + (P + a ^ 2 * s ^ 2 * P ^ 2 / D)
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hFactor : Z = X * Y / D := by
    dsimp only [Z, X, Y, D]
    field_simp [hD.ne']
    ring
  have hZ : 0 < Z := hFactor ▸ div_pos (mul_pos hX hY) hD
  have hRatio : X / Z = 1 + a ^ 2 * P / Y := by
    have hDiff : D = Y + a ^ 2 * P := by dsimp [D, Y]; ring
    rw [hFactor, div_div_eq_mul_div, mul_div_mul_left _ _ hX.ne', hDiff, add_div, div_self hY.ne']
  unfold compressForwardRate gaussianRate
  change Real.log X / (2 * Real.log 2) - Real.log Z / (2 * Real.log 2) = _
  rw [← sub_div, ← Real.log_div hX.ne' hZ.ne', hRatio]

/-- The three transition and broadcast bounds combine with the same minimum inside the logarithm. -/
theorem high_relay_gap_of_rate_bounds {a s P C : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (hP : 0 < P)
    (hSat : a ^ 2 - 1 < s ^ 2) (hDf : decodeForwardRate a s P ≤ C)
    (hCf : compressForwardRate a s P ≤ C)
    (hWeighted : C ≤ weightedCutRate a s P (1 - 1 / a ^ 2))
    (hBroadcast : C ≤ gaussianRate ((1 + a ^ 2) * P)) :
    0 ≤ C - max (decodeForwardRate a s P) (compressForwardRate a s P) ∧
      C - max (decodeForwardRate a s P) (compressForwardRate a s P) ≤
        gaussianRate (min (saturationGap a s * P / (1 + a ^ 2 * P))
          (min (P / (1 + a ^ 2 * P)) (a ^ 2 * P / (1 + (1 + s ^ 2) * P)))) := by
  let G := C - max (decodeForwardRate a s P) (compressForwardRate a s P)
  let x := saturationGap a s * P / (1 + a ^ 2 * P)
  let y := P / (1 + a ^ 2 * P)
  let z := a ^ 2 * P / (1 + (1 + s ^ 2) * P)
  have hFromDf : G ≤ C - decodeForwardRate a s P := sub_le_sub_left (le_max_left _ _) _
  have hFromCf : G ≤ C - compressForwardRate a s P := sub_le_sub_left (le_max_right _ _) _
  have hX : G ≤ gaussianRate x := hFromDf.trans
    ((sub_le_sub_right hWeighted _).trans (weighted_cut_saturation_gap ha hs hP hSat.le))
  have hY : G ≤ gaussianRate y := by
    refine hFromDf.trans ((sub_le_sub_right hBroadcast _).trans_eq ?_)
    rw [decode_forward_at_zero hP.le (by linarith)]
    rw [show (1 + a ^ 2) * P = a ^ 2 * P + P by ring,
      gaussian_rate_sub (mul_nonneg (sq_nonneg _) hP.le) hP.le]
  have hZ : G ≤ gaussianRate z := hFromCf.trans
    ((sub_le_sub_right hBroadcast _).trans_eq (broadcast_cut_sub_cf hP.le))
  refine ⟨sub_nonneg.mpr (max_le hDf hCf), ?_⟩
  change G ≤ gaussianRate (min x (min y z))
  rcases le_total y z with h | h
  · rw [min_eq_left h]
    rcases le_total x y with hxy | hyx
    · simpa only [min_eq_left hxy] using hX
    · simpa only [min_eq_right hyx] using hY
  · rw [min_eq_right h]
    rcases le_total x z with hxz | hzx
    · simpa only [min_eq_left hxz] using hX
    · simpa only [min_eq_right hzx] using hZ

/-- The uniform large-relay-power envelope has the stated order-`s⁻⁴` error. -/
theorem large_relay_envelope_asymptotic (a : ℝ) :
    (fun s : ℝ ↦ gaussianRate (a ^ 2 / (1 + s ^ 2)) - a ^ 2 / (2 * Real.log 2 * s ^ 2))
      =O[atTop] (fun s : ℝ ↦ 1 / s ^ 4) := by
  let A := a ^ 2
  let L := 2 * Real.log 2
  have hA : 0 ≤ A := sq_nonneg _
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine Asymptotics.IsBigO.of_bound ((A + A ^ 2) / L) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  let u := A / (1 + s ^ 2)
  let v := A / s ^ 2
  have hs₂ : 0 < s ^ 2 := pow_pos (by linarith) _
  have hs₄ : 0 < s ^ 4 := pow_pos (by linarith) _
  have hDs : 0 < 1 + s ^ 2 := by positivity
  have hu : 0 ≤ u := div_nonneg hA hDs.le
  have huv : u ≤ v := div_le_div_of_nonneg_left hA hs₂ (le_add_of_nonneg_left zero_le_one)
  have hu₁ : 0 < 1 + u := by linarith
  have hLogHi : Real.log (1 + u) ≤ u := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hu₁
  have hLogLo : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu₁)
    rw [Real.log_inv] at h
    have hAlg : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
      field_simp [hu₁.ne']
      ring
    linarith only [h, hAlg]
  have hErr₁ : u - Real.log (1 + u) ≤ v ^ 2 := calc
    _ ≤ u - u / (1 + u) := sub_le_sub_left hLogLo _
    _ = u ^ 2 / (1 + u) := by field_simp [hu₁.ne']; ring
    _ ≤ u ^ 2 := div_le_self (sq_nonneg _) (by linarith)
    _ ≤ _ := pow_le_pow_left₀ hu huv 2
  have hErr₂ : v - u ≤ A / s ^ 4 := calc
    _ = A / (s ^ 2 * (1 + s ^ 2)) := by
      dsimp only [v, u]
      field_simp [hs₂.ne', hDs.ne']
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hA hs₄
      nlinarith only [hs₂]
  have hTotal : v - Real.log (1 + u) ≤ (A + A ^ 2) / s ^ 4 := by
    have hv₂ : v ^ 2 = A ^ 2 / s ^ 4 := by
      dsimp only [v]
      rw [div_pow, show (s ^ 2) ^ 2 = s ^ 4 by ring]
    rw [hv₂] at hErr₁
    rw [add_div]
    linarith only [hErr₁, hErr₂]
  have hSign : 0 ≤ v - Real.log (1 + u) := sub_nonneg.mpr (hLogHi.trans huv)
  change ‖Real.log (1 + u) / L - A / (L * s ^ 2)‖ ≤ (A + A ^ 2) / L * ‖(1 : ℝ) / s ^ 4‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one hs₄.le)]
  rw [show A / (L * s ^ 2) = v / L by dsimp only [v]; rw [div_div, mul_comm L]]
  rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hLogHi.trans huv)) hL.le)]
  rw [← neg_div, neg_sub]
  exact (div_le_div_of_nonneg_right hTotal hL.le).trans_eq (by ring)

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
