import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ZeroRepairRate
import Mathlib.Tactic

/-!
# Rational relaxation of zero-distortion constraints

The repair bound gives a rational choice of the positive replacement threshold in Theorem 5(b).
The reciprocal estimate keeps the distortion dependence scale invariant.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

private theorem log2_le_twice {x : ℝ} (hx : 1 ≤ x) : log2 x ≤ 2 * x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  unfold log2
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have h := mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ 2 * x by positivity)
  linarith [Real.log_le_sub_one_of_pos hxpos]

private theorem entropy_le_six_sqrt {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    binaryEntropy x ≤ 6 * Real.sqrt x := by
  by_cases hz : x = 0
  · subst x
    simp [binaryEntropy, negPLogP, log2]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have h1p : 0 < 1 - x := by linarith
  have hs := Real.sqrt_pos.mpr hxp
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hx] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * x by positivity)
  have hr : 2 * x * (Real.sqrt x)⁻¹ = 2 * Real.sqrt x := by
    calc 2 * x * (Real.sqrt x)⁻¹ = 2 * ((Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹) := by
          rw [hsq, mul_assoc]
      _ = 2 * Real.sqrt x := by rw [mul_assoc (Real.sqrt x), mul_inv_cancel₀ hs.ne', mul_one]
  have hterm₁ : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    linarith [show 2 * x * ((Real.sqrt x)⁻¹ - 1) = 2 * Real.sqrt x - 2 * x by rw [mul_sub, hr, mul_one]]
  have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
  rw [Real.log_inv] at hlog'
  have hm' := mul_le_mul_of_nonneg_left hlog' h1p.le
  have hr' : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
    rw [mul_sub, mul_inv_cancel₀ h1p.ne', mul_one]
    ring
  have hx_sqrt : x ≤ Real.sqrt x := by
    rw [← hsq]
    simpa using mul_le_mul_of_nonneg_left hs1 hs.le
  have hterm₂ : -((1 - x) * Real.log (1 - x)) ≤ Real.sqrt x := by
    linarith
  unfold binaryEntropy negPLogP log2
  rw [ite_eq_right hxp.not_ge, ite_eq_right h1p.not_ge]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ (Real.log_pos (by norm_num))]
  have h := mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ 6 * Real.sqrt x by positivity)
  linarith

/-- A polynomial rational bound on the entropy and message-cost coefficients in the repair. -/
def zeroFaceRepairFactor (K : ℚ) : ℚ := 6 + 2 * (3 + K)

/-- Sufficiently small rational relaxation for a hard-zero face of cardinality `J`. -/
def zeroFaceRelaxation (K pmin dminPos Dplus γ : ℚ) (J : ℕ) : ℚ :=
  min Dplus (pmin * dminPos / ((J : ℚ) * K ^ 2) *
    (γ / (4 * zeroFaceRepairFactor K)) ^ 4)

theorem zeroFaceRelaxation_pos {K pmin dminPos Dplus γ : ℚ} {J : ℕ}
    (hK : 1 ≤ K) (hp : 0 < pmin) (hd : 0 < dminPos) (hD : 0 < Dplus) (hγ : 0 < γ)
    (hJ : 0 < J) :
    0 < zeroFaceRelaxation K pmin dminPos Dplus γ J := by
  unfold zeroFaceRelaxation zeroFaceRepairFactor
  exact lt_min hD (by positivity)

theorem zeroFaceRelaxation_le {K pmin dminPos Dplus γ : ℚ} {J : ℕ} :
    zeroFaceRelaxation K pmin dminPos Dplus γ J ≤ Dplus :=
  min_le_left _ _

set_option maxHeartbeats 500000 in
theorem zeroFaceRelaxation_repair {K pmin dminPos Dplus γ : ℚ} {J : ℕ}
    (hK : 1 ≤ K) (hp : 0 < pmin) (hd : 0 < dminPos) (hD : 0 < Dplus)
    (hγ : 0 < γ) (hγone : γ ≤ 1) (hJ : 0 < J) :
    psiRepair (K : ℝ) (pmin : ℝ) (dminPos : ℝ)
      ((J : ℝ) * (zeroFaceRelaxation K pmin dminPos Dplus γ J : ℝ)) ≤ (γ : ℝ) / 4 := by
  let B : ℝ := 6 + 2 * (3 + (K : ℝ))
  let u : ℝ := (γ : ℝ) / (4 * B)
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpr : (0 : ℝ) < (pmin : ℝ) := by exact_mod_cast hp
  have hdr : (0 : ℝ) < (dminPos : ℝ) := by exact_mod_cast hd
  have hγr : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hγoneR : (γ : ℝ) ≤ 1 := by exact_mod_cast hγone
  have hJr : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hB : 0 < B := by dsimp [B]; linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have huone : u ≤ 1 := by dsimp [u]; rw [div_le_one (by positivity)]; dsimp [B]; linarith
  let t : ℝ := (zeroFaceRelaxation K pmin dminPos Dplus γ J : ℝ)
  have ht : 0 < t := Rat.cast_pos.mpr (zeroFaceRelaxation_pos hK hp hd hD hγ hJ)
  have htmax : t ≤ (pmin : ℝ) * (dminPos : ℝ) / ((J : ℝ) * (K : ℝ) ^ 2) * u ^ 4 := by
    dsimp only [t, zeroFaceRelaxation, zeroFaceRepairFactor, u, B]
    push_cast
    exact min_le_right _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hsmall : (J : ℝ) * t / ((pmin : ℝ) * (dminPos : ℝ)) ≤
      (u ^ 2 / (K : ℝ)) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc (J : ℝ) * t ≤ (J : ℝ) *
          ((pmin : ℝ) * (dminPos : ℝ) / ((J : ℝ) * (K : ℝ) ^ 2) * u ^ 4) :=
        mul_le_mul_of_nonneg_left htmax hJr.le
      _ = (u ^ 2 / (K : ℝ)) ^ 2 * ((pmin : ℝ) * (dminPos : ℝ)) := by
        field_simp
  let θ := thetaRepair (K : ℝ) (pmin : ℝ) (dminPos : ℝ) ((J : ℝ) * t)
  have hθ0 : 0 ≤ θ := thetaRepair_nonneg hKpos.le
  have hθ : θ ≤ u ^ 2 := by
    unfold θ thetaRepair
    refine (min_le_right _ _).trans ?_
    calc (K : ℝ) * Real.sqrt ((J : ℝ) * t / ((pmin : ℝ) * (dminPos : ℝ))) ≤
        (K : ℝ) * Real.sqrt ((u ^ 2 / (K : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hKpos.le
      _ = u ^ 2 := by
        rw [Real.sqrt_sq (by positivity)]
        field_simp
  have hm : min θ (1 / 2) ≤ u ^ 2 := (min_le_left _ _).trans hθ
  have hbin : binaryEntropy (min θ (1 / 2)) ≤ 6 * u := by
    apply (entropy_le_six_sqrt (le_min hθ0 (by norm_num)) (min_le_right _ _)).trans
    rw [← Real.sqrt_sq hu.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)
  have hθu : θ ≤ u := hθ.trans (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr huone)])
  have hfactor : log2 3 + log2 (K : ℝ) ≤ 2 * (3 + (K : ℝ)) := by
    linarith [log2_le_twice (by norm_num : (1 : ℝ) ≤ 3), log2_le_twice hKr]
  have hmul : θ * (log2 3 + log2 (K : ℝ)) ≤ u * (2 * (3 + (K : ℝ))) :=
    (mul_le_mul_of_nonneg_left hfactor hθ0).trans
      (mul_le_mul_of_nonneg_right hθu (by positivity))
  have hub : 6 * u + u * (2 * (3 + (K : ℝ))) = (γ : ℝ) / 4 := by
    calc 6 * u + u * (2 * (3 + (K : ℝ))) = u * B := by dsimp [B]; ring
    _ = (γ : ℝ) / 4 := by dsimp [u]; field_simp
  unfold psiRepair
  exact (min_le_right _ _).trans (by linarith)

theorem zeroFaceRelaxation_ratio {K pmin dminPos Dplus γ Dmax : ℚ} {J : ℕ}
    (hK : 1 ≤ K) (hp : 0 < pmin) (hd : 0 < dminPos) (hD : 0 < Dplus) (hγ : 0 < γ)
    (hJ : 0 < J) (hmax : 0 ≤ Dmax) :
    Dmax / zeroFaceRelaxation K pmin dminPos Dplus γ J ≤
      Dmax / Dplus + (Dmax / dminPos) *
        ((J : ℚ) * K ^ 2 / pmin) * (4 * zeroFaceRepairFactor K / γ) ^ 4 := by
  let B := zeroFaceRepairFactor K
  have hB : 0 < B := by dsimp [B, zeroFaceRepairFactor]; positivity
  let a := pmin * dminPos / ((J : ℚ) * K ^ 2) * (γ / (4 * B)) ^ 4
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : Dmax / a =
      (Dmax / dminPos) * ((J : ℚ) * K ^ 2 / pmin) * (4 * B / γ) ^ 4 := by
    dsimp [a]
    field_simp
  change Dmax / min Dplus a ≤ Dmax / Dplus + _
  rw [← heq]
  rcases le_total Dplus a with hle | hle
  · rw [min_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right hle]; exact le_add_of_nonneg_left (by positivity)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
