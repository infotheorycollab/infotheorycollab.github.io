import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.RadialReduction

/-!
# Automatic `L²(D_sec dμ)` Integrability, General `L²` Monomial Tail, and Diagonal Symmetry Identity

This module closes three Lean 4 Handover items:
1. **Automatic integrability** (`integrableOn_radialDiagWeight_mul_sq`) and `hDf2_int`-free
   Theorem 2 radial inequality (`analytic_radial_quadratic_le_one_fifth_of_bounded`).
2. **General `L²(D_sec dμ)` Proposition 3** (`monomial_tail_bound_L2`), dropping both `hf_bdd`
   and `htau_nn` from `monomial_tail_bound`.
3. **Diagonal symmetry identity** (`radial_diag_symmetry_identity`) and full 2D radial
   reduction (`radial_quadratic_2d_le_zero`) for Proposition 2.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators

/-- Pointwise exponential upper bound `D_tilde(z) ≤ 4 (1 + √π z) e^{z²}` for all `z ≥ 0`. -/
theorem radialDiagKernel_le_bound {z : ℝ} (hz : 0 ≤ z) :
    radialDiagKernel z ≤ 4 * (1 + sqrt π * z) * exp (z ^ 2) := by
  unfold radialDiagKernel
  have h1 : Integrable (fun u : ℝ => |u| * exp (-u ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ => u * exp (-u ^ 2)) volume := by
      simpa [neg_mul] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have heq : (fun u : ℝ => |u| * exp (-u ^ 2)) = fun u => ‖u * exp (-u ^ 2)‖ := by
      ext u; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    rw [heq]; exact h0.norm
  have h2 : Integrable (fun u : ℝ => exp (-u ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hdom_all : Integrable (fun y : ℝ => exp (z ^ 2) * (|y - z| * exp (-(y - z) ^ 2) + z * exp (-(y - z) ^ 2))) volume :=
    ((h1.comp_sub_right z).add ((h2.comp_sub_right z).const_mul z)).const_mul (exp (z ^ 2))
  have hint_z := integrableOn_radialDiagKernel z
  have hle1 : ∫ y in Ioi (0 : ℝ), y * exp (-y ^ 2) * diagCoefficient (2 * z * y) ≤
      ∫ y in Ioi (0 : ℝ), exp (z ^ 2) * (|y - z| * exp (-(y - z) ^ 2) + z * exp (-(y - z) ^ 2)) := by
    apply setIntegral_mono_on hint_z hdom_all.integrableOn measurableSet_Ioi
    intro y hy
    have hy0 : 0 < y := hy
    have hW : diagCoefficient (2 * z * y) ≤ exp (2 * z * y) := by
      have h := abs_diagCoefficient_le (2 * z * y)
      rw [abs_of_nonneg (show 0 ≤ 2 * z * y by positivity)] at h
      exact (le_abs_self _).trans h
    have hexp : exp (-y ^ 2) * exp (2 * z * y) = exp (z ^ 2) * exp (-(y - z) ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have hy_le : y ≤ |y - z| + z := by linarith [le_abs_self (y - z)]
    calc y * exp (-y ^ 2) * diagCoefficient (2 * z * y)
        ≤ y * exp (-y ^ 2) * exp (2 * z * y) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = exp (z ^ 2) * (y * exp (-(y - z) ^ 2)) := by
          rw [mul_assoc, hexp]; ring
      _ ≤ exp (z ^ 2) * ((|y - z| + z) * exp (-(y - z) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy_le (exp_pos _).le) (exp_pos _).le
      _ = exp (z ^ 2) * (|y - z| * exp (-(y - z) ^ 2) + z * exp (-(y - z) ^ 2)) := by ring
  have hle2 : ∫ y in Ioi (0 : ℝ), exp (z ^ 2) * (|y - z| * exp (-(y - z) ^ 2) + z * exp (-(y - z) ^ 2)) ≤
      ∫ y : ℝ, exp (z ^ 2) * (|y - z| * exp (-(y - z) ^ 2) + z * exp (-(y - z) ^ 2)) :=
    setIntegral_le_integral hdom_all (Eventually.of_forall fun y => by positivity)
  have heval1 : ∫ u : ℝ, |u| * exp (-u ^ 2) = 1 := by
    have hpos : ∫ u in Ioi (0 : ℝ), |u| * exp (-u ^ 2) = 1 / 2 := by
      have hcongr : ∫ u in Ioi (0 : ℝ), |u| * exp (-u ^ 2) = ∫ u in Ioi (0 : ℝ), u * exp (-u ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos hu]
      rw [hcongr]
      have h := integral_mul_exp_neg_mul_sq_Ioi zero_lt_one
      simpa [neg_mul] using h
    have hneg : ∫ u in Iic (0 : ℝ), |u| * exp (-u ^ 2) = 1 / 2 := by
      have hIic : ∫ u in Iic (0 : ℝ), |u| * exp (-u ^ 2) = ∫ u in Ici (0 : ℝ), |u| * exp (-u ^ 2) := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
        have hcomp := integral_neg_eq_self (fun u : ℝ => (Iic (0 : ℝ)).indicator (fun v : ℝ => |v| * exp (-v ^ 2)) u) volume
        rw [← hcomp]
        congr 1; ext u
        by_cases hu : 0 ≤ u
        · have hneg_u : -u ≤ 0 := by linarith
          simp [Set.indicator_of_mem (Set.mem_Ici.mpr hu), Set.indicator_of_mem (Set.mem_Iic.mpr hneg_u)]
        · push Not at hu
          have hneg_u : ¬ (-u ≤ 0) := by linarith
          simp [Set.indicator_of_notMem (show u ∉ Ici (0 : ℝ) from not_le.mpr hu),
            Set.indicator_of_notMem (show -u ∉ Iic (0 : ℝ) from hneg_u)]
      rw [hIic, integral_Ici_eq_integral_Ioi, hpos]
    have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h1
    rw [compl_Iic, hneg, hpos] at hsplit
    linarith
  have heval2 : ∫ u : ℝ, exp (-u ^ 2) = sqrt π := by
    simpa using integral_gaussian (1 : ℝ)
  have heval_all : ∫ y : ℝ, exp (z ^ 2) * (|y - z| * exp (-(y - z) ^ 2) + z * exp (-(y - z) ^ 2)) =
      (1 + sqrt π * z) * exp (z ^ 2) := by
    rw [integral_const_mul, integral_add (h1.comp_sub_right z) ((h2.comp_sub_right z).const_mul z),
      integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => |u| * exp (-u ^ 2)) z,
      integral_sub_right_eq_self (fun u : ℝ => exp (-u ^ 2)) z, heval1, heval2]
    ring
  linarith

/-- Measurability of `x ↦ radialDiagWeight ρ x` on `(0, ∞)` (via strict monotonicity). -/
theorem aestronglyMeasurable_radialDiagWeight {ρ : ℝ} (hρ0 : 0 < ρ) :
    AEStronglyMeasurable (radialDiagWeight ρ) (volume.restrict (Ioi (0 : ℝ))) := by
  have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
  let g : ℝ → ℝ := fun x => if 0 < x then radialDiagWeight ρ x else 0
  have hg_mono : Monotone g := by
    intro x y hxy
    dsimp only [g]
    split_ifs with hx hy hy
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_refl _
      · have h1 := radialDiagKernel_div_strictMono
          (Set.mem_Ioi.mpr (mul_pos hρ0 hx)) (Set.mem_Ioi.mpr (mul_pos hρ0 hy))
          (mul_lt_mul_of_pos_left hlt hρ0)
        have hD_y_nn : 0 ≤ radialDiagKernel (ρ * y) :=
          (by positivity : 0 ≤ 2 * sqrt π * wCoeff 1 * (ρ * y)).trans
            (radialDiagKernel_ge_linear (by positivity))
        have hmul := (div_le_iff₀ (mul_pos hρ0 hx)).mp h1.le
        have hrat : ρ * x / (ρ * y) ≤ 1 :=
          (div_le_one (mul_pos hρ0 hy)).mpr (mul_le_mul_of_nonneg_left hxy hρ0.le)
        change radialDiagKernel (ρ * x) ≤ radialDiagKernel (ρ * y)
        calc radialDiagKernel (ρ * x)
            ≤ radialDiagKernel (ρ * y) / (ρ * y) * (ρ * x) := hmul
          _ = (ρ * x / (ρ * y)) * radialDiagKernel (ρ * y) := by ring
          _ ≤ 1 * radialDiagKernel (ρ * y) := mul_le_mul_of_nonneg_right hrat hD_y_nn
          _ = radialDiagKernel (ρ * y) := one_mul _
    · exfalso; exact hy (hx.trans_le hxy)
    · exact (by positivity : 0 ≤ 2 * sqrt π * wCoeff 1 * (ρ * y)).trans
        (radialDiagKernel_ge_linear (by positivity))
    · exact le_refl 0
  refine hg_mono.measurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  dsimp only [g]; rw [if_pos hx']

/-- **Automatic `L²(D_sec dμ)` integrability for bounded measurable `f`:**
for any `ρ ∈ (0, 1)` and bounded measurable `f` on `(0, ∞)`,
`x ↦ D_sec(ρ, x) f(x)² (2 x e^{-x²})` is integrable on `(0, ∞)`. -/
theorem integrableOn_radialDiagWeight_mul_sq
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M) :
    IntegrableOn (fun x => radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
  have h1mr : 0 < 1 - ρ ^ 2 := by nlinarith
  have hM0 : 0 ≤ M := (abs_nonneg (f 1)).trans (hf_bdd 1 (mem_Ioi.mpr one_pos))
  have hdom : IntegrableOn
      (fun x : ℝ => 8 * M ^ 2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2) +
        sqrt π * ρ * (x ^ 2 * exp (-(1 - ρ ^ 2) * x ^ 2)))) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => x * exp (-(1 - ρ ^ 2) * x ^ 2)) (Ioi 0) volume :=
      (integrable_mul_exp_neg_mul_sq h1mr).integrableOn
    have h2 : IntegrableOn (fun x : ℝ => x ^ 2 * exp (-(1 - ρ ^ 2) * x ^ 2)) (Ioi 0) volume :=
      integrableOn_pow_mul_exp_neg_mul_sq h1mr 2
    exact (h1.add (h2.const_mul (sqrt π * ρ))).const_mul (8 * M ^ 2)
  refine hdom.mono' ?_ ?_
  · exact (((aestronglyMeasurable_radialDiagWeight hρ0).mul (hf_meas.pow 2)).mul
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    have hD_nn : 0 ≤ radialDiagWeight ρ x :=
      (by positivity : 0 ≤ 2 * sqrt π * wCoeff 1 * (ρ * x)).trans
        (radialDiagKernel_ge_linear (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hD_le := radialDiagKernel_le_bound (z := ρ * x) (by positivity)
    have hfsq : (f x) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x hx) 2
    have hexp : exp ((ρ * x) ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
      rw [← exp_add]; congr 1; ring
    calc radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
        ≤ (4 * (1 + sqrt π * (ρ * x)) * exp ((ρ * x) ^ 2)) * M ^ 2 * (2 * x * exp (-x ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hD_le hfsq (sq_nonneg _) (by positivity)
      _ = 8 * M ^ 2 * (x * (exp ((ρ * x) ^ 2) * exp (-x ^ 2)) +
            sqrt π * ρ * (x ^ 2 * (exp ((ρ * x) ^ 2) * exp (-x ^ 2)))) := by ring
      _ = 8 * M ^ 2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2) +
            sqrt π * ρ * (x ^ 2 * exp (-(1 - ρ ^ 2) * x ^ 2))) := by rw [hexp]

/-- **Handover Item 2 — `hDf2_int`-free Theorem 2 Radial Inequality on `(0, 1/5]`:**
automatically discharges the `hDf2_int` hypothesis of `analytic_radial_quadratic_le_one_fifth`. -/
theorem analytic_radial_quadratic_le_one_fifth_of_bounded
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 5)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M)
    (hf_orth : ∫ x in Ioi (0 : ℝ), f x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) = 0) :
    Summable (fun k : ℕ =>
      max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
    ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) :=
  analytic_radial_quadratic_le_one_fifth hρ0 hρ1 hf_meas hf_bdd hf_orth
    (integrableOn_radialDiagWeight_mul_sq hρ0 (by linarith) hf_meas hf_bdd)

/-- Nonnegativity of `tauCoeff N` for every even `N`. -/
theorem tauCoeff_nonneg_of_even {N : ℕ} (hN : Even N) : 0 ≤ tauCoeff N := by
  unfold tauCoeff aCoeff bCoeff
  have hc1 := one_third_sub_two_secantConstant_pos
  have hc2 := secantConstant_pos
  have hpow_nn : ∀ x : ℝ, 0 ≤ x ^ N := fun x => hN.pow_nonneg x
  have hI1 : 0 ≤ ∫ w in (0 : ℝ)..(2 / 3), w * (cosineKernel w) ^ N :=
    intervalIntegral.integral_nonneg (by norm_num) fun w hw =>
      mul_nonneg hw.1 (hpow_nn _)
  have hI2 : 0 ≤ ∫ w in (0 : ℝ)..(1 : ℝ), (1 - w) * (cosineKernel w) ^ N :=
    intervalIntegral.integral_nonneg (by norm_num) fun w hw =>
      mul_nonneg (by linarith [hw.2]) (hpow_nn _)
  have hm1 : 0 ≤ (-1 : ℝ) ^ N := hpow_nn (-1)
  have hm2 : 0 ≤ (-1 / 2 : ℝ) ^ N := hpow_nn (-1 / 2)
  nlinarith

/-- **Handover Item 3 — Proposition 3 (`prop:tail`) for general `f ∈ L²(D_sec dμ)`:**
removes both the boundedness hypothesis `hf_bdd` and the redundant `htau_nn` hypothesis from
`monomial_tail_bound`. -/
theorem monomial_tail_bound_L2
    {ρ_L ρ ρ_U tau_N_hi : ℝ} {N : ℕ}
    (hρL0 : 0 < ρ_L) (hρL : ρ_L ≤ ρ) (hρU : ρ ≤ ρ_U) (hρU1 : ρ_U < 1)
    (hN_even : Even N) (hN2 : 2 ≤ N)
    (hratio : 2 / (ρ_L * (N + 1 : ℝ)) < 1)
    (htau_hi : tauCoeff N ≤ tau_N_hi)
    (hD_exp : ∀ z : ℝ, 1 ≤ z → (1 / 2 : ℝ) * exp (z ^ 2) ≤ radialDiagKernel z)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hDf2_int : IntegrableOn (fun x => radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume) :
    Summable (fun j : ℕ =>
      max (tauCoeff (j + N)) 0 * ((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
    ∑' j : ℕ, max (tauCoeff (j + N)) 0 * ((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      epsTail ρ_L ρ_U N tau_N_hi *
        ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) := by
  have htau_nn : 0 ≤ tau_N_hi := (tauCoeff_nonneg_of_even hN_even).trans htau_hi
  have hρ0 : 0 < ρ := hρL0.trans_le hρL
  have hρ1 : ρ < 1 := hρU.trans_lt hρU1
  set ID := ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  have hD_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < radialDiagWeight ρ x := fun x hx => by
    have hx' : 0 < x := hx
    have hW1 : 0 < wCoeff 1 := by linarith [wCoeff_one_gt]
    exact (by positivity : 0 < 2 * sqrt π * wCoeff 1 * (ρ * x)).trans_le
      (radialDiagKernel_ge_linear (by positivity))
  let D_lo : ℝ → ℝ := fun x => if x ≤ 1 / ρ then (49 / 100 : ℝ) * ρ * x else (1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)
  have hDlo_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < D_lo x := fun x hx => by
    have hx' : 0 < x := hx; dsimp only [D_lo]; split_ifs <;> positivity
  have hDlo_le : ∀ x ∈ Ioi (0 : ℝ), D_lo x ≤ radialDiagWeight ρ x := fun x hx => by
    have hx' : 0 < x := hx
    dsimp only [D_lo]; split_ifs with hle
    · have h1 := radialDiagKernel_ge_linear (z := ρ * x) (by positivity)
      have h2 := two_sqrt_pi_wCoeff_one_gt
      have hmul := mul_le_mul_of_nonneg_right h2.le (show 0 ≤ ρ * x by positivity)
      change (49 / 100 : ℝ) * ρ * x ≤ radialDiagKernel (ρ * x)
      linarith
    · push Not at hle
      have h1 : 1 ≤ ρ * x := by have := (div_lt_iff₀ hρ0).mp hle; linarith
      have h2 := hD_exp (ρ * x) h1
      rw [mul_pow] at h2; exact h2
  have hDlo_meas : Measurable D_lo :=
    Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))))
  have hDlo_f2_int : IntegrableOn (fun x => D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
    refine hDf2_int.mono' ?_ ?_
    · exact ((hDlo_meas.aestronglyMeasurable.mul (hf_meas.pow 2)).mul
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have h2x : 0 ≤ 2 * x * exp (-x ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hDlo_pos x hx).le (sq_nonneg _)) h2x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDlo_le x hx) (sq_nonneg _)) h2x
  set IDlo := ∫ x in Ioi (0 : ℝ), D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))
  have hIDlo_le_ID : IDlo ≤ ID := setIntegral_mono_on hDlo_f2_int hDf2_int measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDlo_le x hx) (sq_nonneg _)) (by positivity)
  have hIDlo_nn : 0 ≤ IDlo := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have hx' : 0 < x := hx
    exact mul_nonneg (mul_nonneg (hDlo_pos x hx).le (sq_nonneg _)) (by positivity)
  have hmode : ∀ k : ℕ, N ≤ k →
      ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
      ((200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ k / (k.factorial : ℝ)) +
        (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ k) * IDlo := by
    intro k hk
    have hu_int : IntegrableOn (fun x : ℝ => (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have hdom : IntegrableOn (fun x : ℝ => (200 / (49 * ρ) + 4) * (x ^ (2 * k) * exp (-x ^ 2) + x ^ (2 * k + 1) * exp (-x ^ 2))) (Ioi 0) volume := by
        have hi1 : IntegrableOn (fun x : ℝ => x ^ (2 * k) * exp (-x ^ 2)) (Ioi 0) volume := by
          simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * k)
        have hi2 : IntegrableOn (fun x : ℝ => x ^ (2 * k + 1) * exp (-x ^ 2)) (Ioi 0) volume := by
          simpa using integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (2 * k + 1)
        exact (hi1.add hi2).const_mul _
      refine hdom.mono' ?_ ?_
      · exact (((((continuous_id.pow k).pow 2).measurable.div hDlo_meas).aestronglyMeasurable).mul
          ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (hDlo_pos x hx).le) (by positivity))]
        have hsq : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq]; dsimp only [D_lo]; split_ifs
        · have heq : x ^ (2 * k) / ((49 / 100 : ℝ) * ρ * x) * (2 * x * exp (-x ^ 2)) =
              (200 / (49 * ρ)) * (x ^ (2 * k) * exp (-x ^ 2)) := by field_simp [hρ0.ne', hx'.ne']; ring
          rw [heq]; nlinarith [show 0 ≤ x ^ (2 * k) * exp (-x ^ 2) by positivity,
            show 0 ≤ x ^ (2 * k + 1) * exp (-x ^ 2) by positivity, show 0 ≤ 200 / (49 * ρ) by positivity]
        · have hexp_ge1 : (1 : ℝ) ≤ exp (ρ ^ 2 * x ^ 2) := one_le_exp (by positivity)
          have hle : x ^ (2 * k) / ((1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)) * (2 * x * exp (-x ^ 2)) ≤
              4 * (x ^ (2 * k + 1) * exp (-x ^ 2)) := by
            have h1 : x ^ (2 * k) / ((1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)) * (2 * x * exp (-x ^ 2)) =
                4 * (x ^ (2 * k + 1) * exp (-x ^ 2)) / exp (ρ ^ 2 * x ^ 2) := by
              rw [pow_succ]; field_simp [(exp_pos _).ne']; ring
            rw [h1]; exact div_le_self (by positivity) hexp_ge1
          nlinarith [show 0 ≤ x ^ (2 * k) * exp (-x ^ 2) by positivity,
            show 0 ≤ x ^ (2 * k + 1) * exp (-x ^ 2) by positivity, show 0 ≤ 200 / (49 * ρ) by positivity]
    -- Key L² integrability by AM-GM: `|x^k f(x)| ≤ (1/2) (D_lo f² + (x^k)² / D_lo)`!
    have hxf_int : IntegrableOn (fun x : ℝ => x ^ k * f x * (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
      have hdom := (hDlo_f2_int.add hu_int).const_mul (1 / 2 : ℝ)
      refine hdom.mono' ?_ ?_
      · exact (((continuous_id.pow k).aestronglyMeasurable.mul hf_meas).mul
          ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        have hDx := hDlo_pos x hx
        have h2x : 0 ≤ 2 * x * exp (-x ^ 2) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx'.le k), abs_of_nonneg h2x]
        have hamgm : x ^ k * |f x| ≤ (1 / 2 : ℝ) * (D_lo x * (f x) ^ 2 + (x ^ k) ^ 2 / D_lo x) := by
          have hsq : 0 ≤ (D_lo x * |f x| - x ^ k) ^ 2 / (2 * D_lo x) := div_nonneg (sq_nonneg _) (by positivity)
          have hid : (D_lo x * |f x| - x ^ k) ^ 2 / (2 * D_lo x) =
              (1 / 2 : ℝ) * (D_lo x * (f x) ^ 2 + (x ^ k) ^ 2 / D_lo x) - x ^ k * |f x| := by
            have hfsq : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
            field_simp [hDx.ne']
            nlinarith [hfsq]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hamgm h2x
        change x ^ k * |f x| * (2 * x * exp (-x ^ 2)) ≤
          (1 / 2 : ℝ) * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2)) +
            (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)))
        linarith
    -- Cauchy-Schwarz `(∫ x^k f (2 x e^{-x²}))² ≤ (∫ (x^k)² / D_lo (2 x e^{-x²})) * IDlo`:
    have hcs : (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        (∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) * IDlo := by
      set B := ∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))
      set C := ∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * IDlo - 2 * t * B + C := by
        intro t
        have h0 : 0 ≤ ∫ x in Ioi (0 : ℝ),
            (t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
             2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))) +
             (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) :=
          setIntegral_nonneg measurableSet_Ioi fun x hx => by
            have hDx := hDlo_pos x hx; have hx' : 0 < x := hx
            have hid : t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
                2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))) +
                (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) =
                (t * D_lo x * f x - x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) := by
              field_simp [hDx.ne']; ring
            rw [hid]; positivity
        have hadd := integral_add (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x => t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) -
            2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))))
          (g := fun x => (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)))
          ((hDlo_f2_int.const_mul _).sub (hxf_int.const_mul _)) hu_int
        have hsub := integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x => t ^ 2 * (D_lo x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))))
          (g := fun x => 2 * t * (x ^ k * f x * (2 * x * exp (-x ^ 2))))
          (hDlo_f2_int.const_mul _) (hxf_int.const_mul _)
        rw [hadd, hsub, integral_const_mul, integral_const_mul] at h0
        exact h0
      by_cases hA0 : IDlo = 0
      · have hB0 : B = 0 := by
          by_contra hBne
          have h1 := hquad ((C + 1) / (2 * B))
          rw [hA0] at h1
          have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
          linarith
        rw [hB0, hA0]; norm_num
      · have hA_pos : 0 < IDlo := lt_of_le_of_ne hIDlo_nn (Ne.symm hA0)
        have h1 := hquad (B / IDlo)
        have hid : (B / IDlo) ^ 2 * IDlo - 2 * (B / IDlo) * B + C = C - B ^ 2 / IDlo := by
          field_simp [hA_pos.ne']; ring
        rw [hid] at h1
        have := (div_le_iff₀ hA_pos).mp (by linarith : B ^ 2 / IDlo ≤ C)
        linarith
    -- Split `∫_0^∞ (x^k)² / D_lo (2 x e^{-x²})` at `1 / ρ`:
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / ρ)) (Ioi (1 / ρ)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2
    have hunion : Ioc (0 : ℝ) (1 / ρ) ∪ Ioi (1 / ρ) = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by positivity)
    have hsub_hi : Ioi (1 / ρ) ⊆ Ioi (0 : ℝ) := fun _ hx => (by positivity : (0 : ℝ) < 1 / ρ).trans hx
    have hsub_lo : Ioc (0 : ℝ) (1 / ρ) ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
    have hsplit_u : ∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) =
        (∫ x in Ioc (0 : ℝ) (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) +
        (∫ x in Ioi (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi (hu_int.mono_set hsub_lo) (hu_int.mono_set hsub_hi)]
    have hpart1 : ∫ x in Ioc (0 : ℝ) (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
        200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2)) := by
      have hdom1 : IntegrableOn (fun x : ℝ => (200 / (49 * ρ)) * x ^ (2 * k)) (Ioc 0 (1 / ρ)) volume :=
        ((continuous_const.mul (continuous_id.pow (2 * k))).intervalIntegrable 0 (1 / ρ)).1
      have hle : ∫ x in Ioc (0 : ℝ) (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
          ∫ x in Ioc (0 : ℝ) (1 / ρ), (200 / (49 * ρ)) * x ^ (2 * k) := by
        apply setIntegral_mono_on (hu_int.mono_set hsub_lo) hdom1 measurableSet_Ioc
        intro x hx; have hx' : 0 < x := hx.1
        dsimp only [D_lo]; rw [if_pos hx.2]
        have hsq : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hsq]
        have heq : x ^ (2 * k) / ((49 / 100 : ℝ) * ρ * x) * (2 * x * exp (-x ^ 2)) =
            ((200 / (49 * ρ)) * x ^ (2 * k)) * exp (-x ^ 2) := by field_simp [hρ0.ne', hx'.ne']; ring
        rw [heq]
        nlinarith [exp_le_one_iff.mpr (show -x ^ 2 ≤ 0 by nlinarith),
          show 0 ≤ (200 / (49 * ρ)) * x ^ (2 * k) by positivity]
      have heval1 : ∫ x in Ioc (0 : ℝ) (1 / ρ), (200 / (49 * ρ)) * x ^ (2 * k) =
          200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2)) := by
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / ρ),
          intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, one_div, inv_pow,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have h2k : ρ ^ (2 * k + 2) = ρ * ρ ^ (2 * k + 1) := by rw [pow_succ, mul_comm]
        rw [h2k]
        field_simp [hρ0.ne', (by positivity : (2 * k + 1 : ℝ) ≠ 0), (by positivity : ρ ^ (2 * k + 1) ≠ 0)]
      linarith
    have hpart2 : ∫ x in Ioi (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
        2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1) := by
      have hdom2 : IntegrableOn (fun x : ℝ => 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2))) (Ioi 0) volume :=
        (integrableOn_pow_mul_exp_neg_mul_sq (by positivity : 0 < 1 + ρ ^ 2) (2 * k + 1)).const_mul 4
      have hle1 : ∫ x in Ioi (1 / ρ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)) ≤
          ∫ x in Ioi (1 / ρ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) := by
        apply setIntegral_mono_on (hu_int.mono_set hsub_hi) (hdom2.mono_set hsub_hi) measurableSet_Ioi
        intro x hx
        dsimp only [D_lo]; rw [if_neg (not_le_of_gt hx)]
        have hsq : (x ^ k) ^ 2 * x = x ^ (2 * k + 1) := by rw [← pow_mul, mul_comm k 2, pow_succ]
        have hexp : exp (-x ^ 2) / exp (ρ ^ 2 * x ^ 2) = exp (-(1 + ρ ^ 2) * x ^ 2) := by
          rw [← exp_sub]; congr 1; ring
        have heq : (x ^ k) ^ 2 / ((1 / 2 : ℝ) * exp (ρ ^ 2 * x ^ 2)) * (2 * x * exp (-x ^ 2)) =
            4 * (((x ^ k) ^ 2 * x) * (exp (-x ^ 2) / exp (ρ ^ 2 * x ^ 2))) := by
          field_simp [(exp_pos _).ne']; ring
        rw [heq, hsq, hexp]
      have hle2 : ∫ x in Ioi (1 / ρ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) ≤
          ∫ x in Ioi (0 : ℝ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) :=
        setIntegral_mono_set hdom2
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; have hx' : 0 < x := hx; positivity)
          (Eventually.of_forall hsub_hi)
      have heval2 : ∫ x in Ioi (0 : ℝ), 4 * (x ^ (2 * k + 1) * exp (-(1 + ρ ^ 2) * x ^ 2)) =
          2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1) := by
        rw [MeasureTheory.integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) 4,
          integral_pow_odd_mul_exp_neg_mul_sq_Ioi (by positivity) k]
        field_simp [(by positivity : (1 + ρ ^ 2) ^ (k + 1) ≠ 0)]; ring
      linarith
    have hcoeff1 : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2))) ≤
        (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ k / (k.factorial : ℝ)) := by
      have hid : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (200 / (49 * (2 * k + 1 : ℝ) * ρ ^ (2 * k + 2))) =
          (200 / (49 * (2 * k + 1 : ℝ) * ρ ^ 2)) * ((2 / ρ) ^ k / (k.factorial : ℝ)) := by
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hρp : ρ ^ (2 * k + 2) = ρ ^ 2 * ρ ^ k * ρ ^ k := by
          rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]
        rw [hρp, mul_pow, div_pow]
        field_simp [hρ0.ne', hfac, (by positivity : (2 * k + 1 : ℝ) ≠ 0)]
      rw [hid]
      have h1 : 200 / (49 * (2 * k + 1 : ℝ) * ρ ^ 2) ≤ 200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hkN : (2 * N + 1 : ℝ) ≤ (2 * k + 1 : ℝ) := by exact_mod_cast (by omega : 2 * N + 1 ≤ 2 * k + 1)
        have hρsq : ρ_L ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith) hρL
        have := mul_le_mul hkN hρsq (sq_nonneg ρ_L) (by positivity)
        linarith
      have h2 : (2 / ρ) ^ k / (k.factorial : ℝ) ≤ (2 / ρ_L) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hρL0 hρL) k) (by positivity)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hcoeff2 : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1)) ≤
        (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ k := by
      have hid : ((2 * ρ) ^ k / (k.factorial : ℝ)) * (2 * (k.factorial : ℝ) / (1 + ρ ^ 2) ^ (k + 1)) =
          (2 / (1 + ρ ^ 2)) * tailRatio ρ ^ k := by
        unfold tailRatio
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [div_pow, pow_succ]
        field_simp [hfac, (by positivity : (1 + ρ ^ 2) ≠ 0), (by positivity : (1 + ρ ^ 2) ^ k ≠ 0)]
      rw [hid]
      exact mul_le_mul
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
        (pow_le_pow_left₀ (tailRatio_pos hρ0).le (tailRatio_mono hρ0.le hρU hρU1.le) k)
        (pow_nonneg (tailRatio_pos hρ0).le k) (by positivity)
    have hmul_cs : ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        (((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2)))) * IDlo := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hcomb_c : ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), (x ^ k) ^ 2 / D_lo x * (2 * x * exp (-x ^ 2))) ≤
        (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ k / (k.factorial : ℝ)) +
          (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ k := by
      rw [hsplit_u, mul_add]
      have hp_nn : 0 ≤ (2 * ρ) ^ k / (k.factorial : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hpart1 hp_nn, mul_le_mul_of_nonneg_left hpart2 hp_nn]
    exact hmul_cs.trans (mul_le_mul_of_nonneg_right hcomb_c hIDlo_nn)
  set a : ℕ → ℝ := fun j =>
    max (tauCoeff (j + N)) 0 * ((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
      (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2
  set b1 : ℕ → ℝ := fun j =>
    (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) * ((2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ))
  set b2 : ℕ → ℝ := fun j =>
    (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * tailRatio ρ_U ^ j
  have hle_b : ∀ j : ℕ, a j ≤ b1 j + b2 j := fun j => by
    dsimp only [a, b1, b2]
    have htau_le : max (tauCoeff (j + N)) 0 ≤ tau_N_hi :=
      max_le ((tauCoeff_le_of_even hN_even (by omega)).trans htau_hi) htau_nn
    have hm := hmode (j + N) (by omega)
    have hpow_q : tailRatio ρ_U ^ (j + N) = tailRatio ρ_U ^ N * tailRatio ρ_U ^ j := by rw [add_comm, pow_add]
    rw [mul_assoc]
    calc max (tauCoeff (j + N)) 0 * (((2 * ρ) ^ (j + N) / ((j + N).factorial : ℝ)) *
            (∫ x in Ioi (0 : ℝ), x ^ (j + N) * f x * (2 * x * exp (-x ^ 2))) ^ 2)
        ≤ tau_N_hi * (((200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * ((2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ)) +
            (2 / (1 + ρ_L ^ 2)) * tailRatio ρ_U ^ (j + N)) * IDlo) :=
          mul_le_mul htau_le hm (by positivity) htau_nn
      _ = (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) * ((2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ)) +
          (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * tailRatio ρ_U ^ j := by
        rw [hpow_q]; ring
  have hfact := tsum_pow_div_factorial_tail_le (c := 2 / ρ_L) (by positivity) (N := N) (by rw [div_div]; exact hratio)
  have hb1_sum : Summable b1 := hfact.1.mul_left _
  have hq0 : 0 ≤ tailRatio ρ_U := (tailRatio_pos (hρL0.trans_le (hρL.trans hρU))).le
  have hq1 : tailRatio ρ_U < 1 := tailRatio_lt_one hρU1
  have hb2_sum : Summable b2 := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have ha_sum : Summable a := Summable.of_nonneg_of_le (fun j => by dsimp only [a]; positivity) hle_b (hb1_sum.add hb2_sum)
  refine ⟨ha_sum, ?_⟩
  calc ∑' j : ℕ, a j
      ≤ ∑' j : ℕ, (b1 j + b2 j) := Summable.tsum_le_tsum hle_b ha_sum (hb1_sum.add hb2_sum)
    _ = (∑' j : ℕ, b1 j) + (∑' j : ℕ, b2 j) := hb1_sum.tsum_add hb2_sum
    _ = (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) *
          (∑' j : ℕ, (2 / ρ_L) ^ (j + N) / ((j + N).factorial : ℝ)) +
        (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * (1 - tailRatio ρ_U)⁻¹ := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ (tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo) *
          (((2 / ρ_L) ^ N / (N.factorial : ℝ)) / (1 - (2 / ρ_L) / (N + 1 : ℝ))) +
        (tau_N_hi * (2 / (1 + ρ_L ^ 2)) * IDlo * tailRatio ρ_U ^ N) * (1 - tailRatio ρ_U)⁻¹ := by
        have hc1 : 0 ≤ tau_N_hi * (200 / (49 * (2 * N + 1 : ℝ) * ρ_L ^ 2)) * IDlo := by positivity
        linarith [mul_le_mul_of_nonneg_left hfact.2 hc1]
    _ = epsTail ρ_L ρ_U N tau_N_hi * IDlo := by
        unfold epsTail
        have h1 : (2 / ρ_L) / (N + 1 : ℝ) = 2 / (ρ_L * (N + 1 : ℝ)) := div_div _ _ _
        rw [h1, ← div_eq_mul_inv]; ring
    _ ≤ epsTail ρ_L ρ_U N tau_N_hi * ID := by
        have heps_nn : 0 ≤ epsTail ρ_L ρ_U N tau_N_hi := by
          unfold epsTail
          have h1 : 0 < 1 - 2 / (ρ_L * (N + 1 : ℝ)) := by linarith
          have h2 : 0 < 1 - tailRatio ρ_U := by linarith
          positivity
        exact mul_le_mul_of_nonneg_left hIDlo_le_ID heps_nn

/-- **Diagonal Symmetry Identity (Proposition 2):**
for `ρ ∈ (0, 1)` and any bounded measurable `f` on `(0, ∞)`,
`∫_0^∞ ∫_0^∞ W_sec(2 ρ x y) (f(x)² + f(y)²) dμ(x) dμ(y) = ∫_0^∞ D_sec(ρ, x) f(x)² dμ(x)`. -/
theorem radial_diag_symmetry_identity
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M) :
    let dμ : ℝ → ℝ := fun x => 2 * x * exp (-x ^ 2)
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      diagCoefficient (2 * ρ * x * y) * ((f x) ^ 2 + (f y) ^ 2) * dμ x * dμ y) =
    ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * dμ x := by
  intro dμ
  set μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hM0 : 0 ≤ M := (abs_nonneg (f 1)).trans (hf_bdd 1 (mem_Ioi.mpr one_pos))
  have hdom_1d : Integrable (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) μ0 := by
    have h1mρ : 0 < 1 - ρ := by linarith
    have heq : (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) = fun x => 2 * (x * exp (-(1 - ρ) * x ^ 2)) := by
      ext x; dsimp only [dμ]
      have : exp (ρ * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ) * x ^ 2) := by rw [← exp_add]; congr 1; ring
      linear_combination 2 * x * this
    rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
  have hdom_2d : Integrable (fun p : ℝ × ℝ => M ^ 2 * ((exp (ρ * p.1 ^ 2) * dμ p.1) * (exp (ρ * p.2 ^ 2) * dμ p.2)))
      (μ0.prod μ0) := (hdom_1d.mul_prod hdom_1d).const_mul (M ^ 2)
  have hcont_W : Continuous (fun p : ℝ × ℝ => diagCoefficient (2 * ρ * p.1 * p.2)) := by
    have h1 : Continuous diagCoefficient :=
      continuous_iff_continuousAt.mpr fun a => (hasDerivAt_diagCoefficient a).continuousAt
    exact h1.comp (by fun_prop)
  have hint_left : Integrable (fun p : ℝ × ℝ =>
      diagCoefficient (2 * ρ * p.1 * p.2) * (f p.1) ^ 2 * dμ p.1 * dμ p.2) (μ0.prod μ0) := by
    refine hdom_2d.mono' ?_ ?_
    · have hc : Continuous (fun p : ℝ × ℝ => diagCoefficient (2 * ρ * p.1 * p.2) * dμ p.1 * dμ p.2) :=
        (hcont_W.mul (by dsimp only [dμ]; fun_prop)).mul (by dsimp only [dμ]; fun_prop)
      have heq : (fun p : ℝ × ℝ => diagCoefficient (2 * ρ * p.1 * p.2) * (f p.1) ^ 2 * dμ p.1 * dμ p.2) =
          fun p => (diagCoefficient (2 * ρ * p.1 * p.2) * dμ p.1 * dμ p.2) * (f p.1) ^ 2 := by ext p; ring
      rw [heq]; exact hc.aestronglyMeasurable.mul (hf_meas.comp_fst.pow 2)
    · have hae : ∀ᵐ p : ℝ × ℝ ∂(μ0.prod μ0), p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hae] with p hp
      have hx : 0 < p.1 := hp.1; have hy : 0 < p.2 := hp.2
      have hd1 : 0 ≤ dμ p.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ p.2 := by dsimp only [dμ]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (f p.1)),
        abs_of_nonneg hd1, abs_of_nonneg hd2]
      have hW := abs_diagCoefficient_le (2 * ρ * p.1 * p.2)
      rw [abs_of_nonneg (show 0 ≤ 2 * ρ * p.1 * p.2 by positivity)] at hW
      have hexp : exp (2 * ρ * p.1 * p.2) ≤ exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (p.1 - p.2)]
      have hfsq : (f p.1) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (f p.1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd p.1 hp.1) 2
      have hmul := mul_le_mul (hW.trans hexp) hfsq (sq_nonneg _) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (mul_nonneg hd1 hd2)
      linarith
  have hint_right : Integrable (fun p : ℝ × ℝ =>
      diagCoefficient (2 * ρ * p.1 * p.2) * (f p.2) ^ 2 * dμ p.1 * dμ p.2) (μ0.prod μ0) := by
    have hswap := hint_left.swap
    refine hswap.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    have : 2 * ρ * p.2 * p.1 = 2 * ρ * p.1 * p.2 := by ring
    rw [this]; ring
  -- Evaluate the sum of the two terms via `integral_prod` and `integral_prod_symm`:
  have h1 : ∫ p : ℝ × ℝ, (diagCoefficient (2 * ρ * p.1 * p.2) * ((f p.1) ^ 2 + (f p.2) ^ 2) * dμ p.1 * dμ p.2) ∂(μ0.prod μ0) =
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        diagCoefficient (2 * ρ * x * y) * ((f x) ^ 2 + (f y) ^ 2) * dμ x * dμ y := by
    have heq : (fun p : ℝ × ℝ => diagCoefficient (2 * ρ * p.1 * p.2) * ((f p.1) ^ 2 + (f p.2) ^ 2) * dμ p.1 * dμ p.2) =
        fun p => diagCoefficient (2 * ρ * p.1 * p.2) * (f p.1) ^ 2 * dμ p.1 * dμ p.2 +
          diagCoefficient (2 * ρ * p.1 * p.2) * (f p.2) ^ 2 * dμ p.1 * dμ p.2 := by ext p; ring
    have hint_sum : Integrable (fun p : ℝ × ℝ =>
        diagCoefficient (2 * ρ * p.1 * p.2) * ((f p.1) ^ 2 + (f p.2) ^ 2) * dμ p.1 * dμ p.2) (μ0.prod μ0) := by
      rw [heq]; exact hint_left.add hint_right
    exact MeasureTheory.integral_prod _ hint_sum
  have h2 : ∫ p : ℝ × ℝ, (diagCoefficient (2 * ρ * p.1 * p.2) * (f p.1) ^ 2 * dμ p.1 * dμ p.2) ∂(μ0.prod μ0) =
      (1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * dμ x := by
    rw [MeasureTheory.integral_prod _ hint_left, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hpull : (fun y : ℝ => diagCoefficient (2 * ρ * x * y) * (f x) ^ 2 * dμ x * dμ y) =
        fun y => ((f x) ^ 2 * dμ x * 2) * (y * exp (-y ^ 2) * diagCoefficient (2 * (ρ * x) * y)) := by
      ext y; dsimp only [dμ]
      have : 2 * ρ * x * y = 2 * (ρ * x) * y := by ring
      rw [this]; ring
    rw [hpull, integral_const_mul]
    unfold radialDiagWeight radialDiagKernel; ring
  have h3 : ∫ p : ℝ × ℝ, (diagCoefficient (2 * ρ * p.1 * p.2) * (f p.2) ^ 2 * dμ p.1 * dμ p.2) ∂(μ0.prod μ0) =
      (1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * dμ x := by
    rw [MeasureTheory.integral_prod_symm _ hint_right, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have hpull : (fun x : ℝ => diagCoefficient (2 * ρ * x * y) * (f y) ^ 2 * dμ x * dμ y) =
        fun x => ((f y) ^ 2 * dμ y * 2) * (x * exp (-x ^ 2) * diagCoefficient (2 * (ρ * y) * x)) := by
      ext x; dsimp only [dμ]
      have : 2 * ρ * x * y = 2 * (ρ * y) * x := by ring
      rw [this]; ring
    rw [hpull, integral_const_mul]
    unfold radialDiagWeight radialDiagKernel; ring
  have hsplit : ∫ p : ℝ × ℝ, (diagCoefficient (2 * ρ * p.1 * p.2) * ((f p.1) ^ 2 + (f p.2) ^ 2) * dμ p.1 * dμ p.2) ∂(μ0.prod μ0) =
      (∫ p : ℝ × ℝ, diagCoefficient (2 * ρ * p.1 * p.2) * (f p.1) ^ 2 * dμ p.1 * dμ p.2 ∂(μ0.prod μ0)) +
      (∫ p : ℝ × ℝ, diagCoefficient (2 * ρ * p.1 * p.2) * (f p.2) ^ 2 * dμ p.1 * dμ p.2 ∂(μ0.prod μ0)) := by
    have heq : (fun p : ℝ × ℝ => diagCoefficient (2 * ρ * p.1 * p.2) * ((f p.1) ^ 2 + (f p.2) ^ 2) * dμ p.1 * dμ p.2) =
        fun p => diagCoefficient (2 * ρ * p.1 * p.2) * (f p.1) ^ 2 * dμ p.1 * dμ p.2 +
          diagCoefficient (2 * ρ * p.1 * p.2) * (f p.2) ^ 2 * dμ p.1 * dμ p.2 := by ext p; ring
    rw [heq, integral_add hint_left hint_right]
  linarith

/-- **Combined 2D Radial Quadratic Reduction:**
if `(eq:radial-goal)` holds for bounded measurable `f`, then the 2D decoupled secant quadratic
integral is `≤ 0`. -/
theorem radial_quadratic_2d_le_zero
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M)
    (hgoal :
      Summable (fun k : ℕ =>
        max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
      ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) :
    let dμ : ℝ → ℝ := fun x => 2 * x * exp (-x ^ 2)
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      crossCoefficient (2 * ρ * x * y) * f x * f y * dμ x * dμ y) -
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      diagCoefficient (2 * ρ * x * y) * ((f x) ^ 2 + (f y) ^ 2) * dμ x * dμ y) ≤ 0 := by
  intro dμ
  have hcross := radial_quadratic_reduction hρ0 hρ1 hf_meas hf_bdd hgoal
  have hdiag := radial_diag_symmetry_identity hρ0 hρ1 hf_meas hf_bdd
  linarith

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
