module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CompactTransfer

/-! # Zero-frequency normalization of the continuous Hankel pair -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open MeasureTheory

private lemma besselJ0_zero : besselJ0 0 = 1 := by
  unfold besselJ0
  simp [intervalIntegral.integral_const, Real.pi_ne_zero]

private lemma besselJ1_zero : besselJ1 0 = 0 := by
  simp [besselJ1]

private lemma rho0_pos : 0 < rho0 := by norm_num [rho0]
private lemma rho0_le_one : rho0 ≤ 1 := by norm_num [rho0]

private lemma profile_base_nonneg {r R : ℝ} (hR : 0 < R) (hr : r ∈ Set.Icc 0 R) :
    0 ≤ 1 - (r / R) ^ 2 := by
  have h0 : 0 ≤ r / R := div_nonneg hr.1 hR.le
  have h1 : r / R ≤ 1 := (div_le_one hR).mpr hr.2
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

private lemma alphaProfile_eq_poly {r : ℝ} (hr : r ∈ Set.Icc 0 rho0) :
    alphaProfile r = (1 - (r / rho0) ^ 2) ^ 2 *
      (a2Param + a3Param * (1 - (r / rho0) ^ 2)) := by
  simp [alphaProfile, max_eq_right (profile_base_nonneg rho0_pos hr)]

private lemma alphaProfile_eq_zero {r : ℝ} (hr : rho0 ≤ r) : alphaProfile r = 0 := by
  have h1 : 1 ≤ r / rho0 := (le_div_iff₀ rho0_pos).mpr (by simpa using hr)
  have hbase : 1 - (r / rho0) ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ r / rho0 from le_trans (by norm_num) h1)]
  simp [alphaProfile, max_eq_left hbase]

/-- The weighted moments of the polynomial radial cutoff. -/
private lemma integral_cutoff_pow (R : ℝ) (hR : 0 < R) (k : ℕ) :
    (∫ r in (0 : ℝ)..R, 2 * r * (1 - (r / R) ^ 2) ^ k) = R ^ 2 / (k + 1 : ℕ) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hderiv (r : ℝ) : HasDerivAt
      (fun x : ℝ => -(R ^ 2 / (k + 1 : ℕ)) * (1 - (x / R) ^ 2) ^ (k + 1))
      (2 * r * (1 - (r / R) ^ 2) ^ k) r := by
    have hbase : HasDerivAt (fun x : ℝ => 1 - (x / R) ^ 2) (-2 * r / R ^ 2) r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id r).div_const R).pow 2)
      convert h using 1
      · rfl
      · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_sub]
        field_simp
    have h := (hbase.fun_pow (k + 1)).const_mul (-(R ^ 2 / (k + 1 : ℕ)))
    convert h using 1
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [hR.ne', zero_pow (Nat.succ_ne_zero k)]

theorem G0Cont_zero : G0Cont 0 = G0_zero_val := by
  simp only [G0Cont, mul_zero, besselJ0_zero, mul_one]
  have hc : Continuous (fun r : ℝ => 2 * r * alphaProfile r) :=
    (by fun_prop : Continuous fun r : ℝ => 2 * r).mul continuous_alphaProfile
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 rho0) (hc.intervalIntegrable rho0 1)]
  have ht : (∫ r in rho0..1, 2 * r * alphaProfile r) = 0 := by
    rw [← intervalIntegral.integral_zero (a := rho0) (b := (1 : ℝ))]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le rho0_le_one] at hr
    simp [alphaProfile_eq_zero hr.1]
  rw [ht, add_zero]
  calc
    _ = ∫ r in (0 : ℝ)..rho0, a2Param * (2 * r * (1 - (r / rho0) ^ 2) ^ 2) +
          a3Param * (2 * r * (1 - (r / rho0) ^ 2) ^ 3) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le rho0_pos.le] at hr
        rw [alphaProfile_eq_poly hr]
        ring
    _ = G0_zero_val := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [intervalIntegral.integral_const_mul, integral_cutoff_pow rho0 rho0_pos]
        norm_num [G0_zero_val]
        ring

theorem G1Cont_zero : G1Cont 0 = 0 := by simp [G1Cont, besselJ1_zero]

theorem HCont_zero : HCont 0 = H0_val := by
  simp [HCont, H0_val, G0Cont_zero, G1Cont_zero]

/-- The zero-frequency Hankel integral is the weighted energy of the transformed profiles. -/
theorem hCont_zero_eq_energy :
    hCont 0 = ∫ v in Set.Ioi (0 : ℝ), 2 * v * (G0Cont v ^ 2 + G1Cont v ^ 2) := by
  simp [hCont, besselJ0_zero, HCont]

/-- The spatial energy appearing on the other side of Hankel Parseval. -/
theorem profile_energy_eq_h0_val :
    (∫ r in (0 : ℝ)..rho0, 2 * r * alphaProfile r ^ 2) +
      (∫ r in (0 : ℝ)..1, 2 * r ^ 3 * betaProfile r ^ 2) = h0_val := by
  have ha : (∫ r in (0 : ℝ)..rho0, 2 * r * alphaProfile r ^ 2) =
      ∫ r in (0 : ℝ)..rho0,
        (a2Param ^ 2 * (2 * r * (1 - (r / rho0) ^ 2) ^ 4) +
        (2 * a2Param * a3Param) * (2 * r * (1 - (r / rho0) ^ 2) ^ 5)) +
        a3Param ^ 2 * (2 * r * (1 - (r / rho0) ^ 2) ^ 6) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le rho0_pos.le] at hr
    rw [alphaProfile_eq_poly hr]
    ring
  have hb : (∫ r in (0 : ℝ)..1, 2 * r ^ 3 * betaProfile r ^ 2) =
      ∫ r in (0 : ℝ)..1, b2Param ^ 2 *
        (2 * r * (1 - (r / 1) ^ 2) ^ 4 - 2 * r * (1 - (r / 1) ^ 2) ^ 5) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    have hr' := profile_base_nonneg (by norm_num : (0 : ℝ) < 1) hr
    simp only [div_one] at hr' ⊢
    rw [betaProfile, max_eq_right hr']
    ring
  rw [ha, hb]
  repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [integral_cutoff_pow rho0 rho0_pos, integral_cutoff_pow 1 (by norm_num : (0 : ℝ) < 1)]
  norm_num [h0_val]
  ring

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
