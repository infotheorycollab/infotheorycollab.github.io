import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Analytical Core for Theorem 2 (Transport-Free EPI High-SNR Scaling & `[1, 2]` Strictness)

Pure real analysis and algebra proving:
- `log_one_add_ge_pade`: `2x / (2 + x) ≤ ln(1 + x)` for `x ≥ 0`.
- `BEPI_inv_eq`: closed-form identity for `B_EPI(P, 1/P)` (eq. (10)).
- `Cap_sub_BEPI_inv_ge`: non-asymptotic gap for all `P > 2` (eq. (11)).
- `Cap_sub_BEPI_inv_asymp` & `BEPI_inv_high_snr`: exact `1/(8P) - 7/(32P²) + O(P⁻³)` expansion (eq. (12)).
- `Cap_sub_BEPI_three_eighths`: cubic concavity on `[1, 2]` and `493/320324` lower bound (eq. (13)),
  plus `BEPI(1, 3/8) / ln 2 < 0.497715`.
- `exists_BEPI_lt_Cap`: strictness of Theorem 1 for every `P ≥ 1`.
-/

open Real Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-- Point-to-point Gaussian capacity in nats (local alias matching `ModelDefs.Cap`). -/
noncomputable def CapR (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + x)

/-- Transport-free smoothed-EPI upper bound `B_EPI(P, t)` in nats (eq. (2) of the paper). -/
noncomputable def BEPI (P t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log ((1 + 2 * P) * (2 + 2 * t ^ 2 + (1 - t) ^ 2 * P) / (2 + 2 * t ^ 2)) +
    P * t ^ 2 / (4 * (1 + t ^ 2))

/-! ### Elementary Padé and Taylor bounds on `log` -/

/-- For all `x ≥ 0`, `2x / (2 + x) ≤ ln(1 + x)`. -/
theorem log_one_add_ge_pade {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - 2 * u / (2 + u)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := fun u hu => by
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 2 + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + u)) u := by
      have := ((hasDerivAt_id u).const_add 1).log h1.ne'
      simpa using this
    have hd2 : HasDerivAt (fun t => 2 * t / (2 + t)) (4 / (2 + u) ^ 2) u := by
      have ha : HasDerivAt (fun t => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      have hb : HasDerivAt (fun t => 2 + t) 1 u := by simpa using (hasDerivAt_id u).const_add 2
      have hq := ha.div hb h2.ne'
      refine hq.congr_deriv ?_
      field_simp [h2.ne']; ring
    have hsub := hd1.sub hd2
    refine hsub.congr_deriv ?_
    field_simp [h1.ne', h2.ne']; ring
  have hmono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' := interior_subset hu
        rw [(hderiv u hu').deriv]
        have h1 : 0 < 1 + u := by linarith [hu'.1]
        have h2 : 0 < 2 + u := by linarith [hu'.1]
        positivity)
  have h0x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [g, add_zero, Real.log_one, mul_zero, zero_div, sub_self] at h0x
  linarith

/-- For all `x ≥ 0`, `x - x² / 2 ≤ ln(1 + x) ≤ x - x² / 2 + x³ / 3`. -/
lemma log_one_add_cubic_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  constructor
  · let g : ℝ → ℝ := fun u => Real.log (1 + u) - (u - u ^ 2 / 2)
    have hd : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (u ^ 2 / (1 + u)) u := fun u hu => by
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id u).const_add 1).log h1.ne'
      have hd2 : HasDerivAt (fun t => t - t ^ 2 / 2) (1 - u) u := by
        have hsq : HasDerivAt (fun t => t ^ 2 / 2) u u := by
          simpa using (hasDerivAt_pow 2 u).div_const 2
        exact (hasDerivAt_id u).sub hsq
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp [h1.ne']; ring
    have hmono : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hd u hu').deriv]
          have : 0 < 1 + u := by linarith [hu'.1]
          positivity)
    have h0x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simp only [g, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self] at h0x
    linarith
  · let g : ℝ → ℝ := fun u => (u - u ^ 2 / 2 + u ^ 3 / 3) - Real.log (1 + u)
    have hd : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (u ^ 3 / (1 + u)) u := fun u hu => by
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id u).const_add 1).log h1.ne'
      have hd2 : HasDerivAt (fun t => t - t ^ 2 / 2 + t ^ 3 / 3) (1 - u + u ^ 2) u := by
        have hsq : HasDerivAt (fun t => t ^ 2 / 2) u u := by
          simpa using (hasDerivAt_pow 2 u).div_const 2
        have hcb : HasDerivAt (fun t => t ^ 3 / 3) (u ^ 2) u := by
          have := (hasDerivAt_pow 3 u).div_const 3
          refine this.congr_deriv ?_; ring
        exact ((hasDerivAt_id u).sub hsq).add hcb
      refine (hd2.sub hd1).congr_deriv ?_
      field_simp [h1.ne']; ring
    have hmono : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hd u hu').deriv]
          have : 0 < 1 + u := by linarith [hu'.1]
          have : 0 ≤ u := hu'.1
          positivity)
    have h0x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simp only [g, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self] at h0x
    linarith

/-- For `x ≥ 0`, `|ln(1 + x) - (x - x² / 2)| ≤ x³ / 3`. -/
lemma abs_log_one_add_sub_quad_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ x ^ 3 / 3 := by
  have ⟨h1, h2⟩ := log_one_add_cubic_bounds hx
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ x ^ 3 / 3 by positivity]

/-! ### Theorem 2(a): Identity, Non-Asymptotic `P > 2` Gap, and High-SNR Scaling -/

/-- Exact identity for `B_EPI(P, 1/P)` (eq. (10)). -/
theorem BEPI_inv_eq {P : ℝ} (hP : 0 < P) :
    BEPI P (1 / P) =
      (1 / 4 : ℝ) * Real.log ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1))) + P / (4 * (P ^ 2 + 1)) := by
  unfold BEPI
  have hP0 : P ≠ 0 := hP.ne'
  have hP2 : P ^ 2 + 1 ≠ 0 := by positivity
  have h1 : (1 + 2 * P) * (2 + 2 * (1 / P) ^ 2 + (1 - 1 / P) ^ 2 * P) / (2 + 2 * (1 / P) ^ 2) =
      (P + 1 / 2) * (P + 2 / (P ^ 2 + 1)) := by
    field_simp [hP0, hP2]; ring
  have h2 : P * (1 / P) ^ 2 / (4 * (1 + (1 / P) ^ 2)) = P / (4 * (P ^ 2 + 1)) := by
    field_simp [hP0, hP2]
  rw [h1, h2]

/-- Non-asymptotic strict gap for all `P > 2` (eq. (11)). -/
theorem Cap_sub_BEPI_inv_ge {P : ℝ} (hP : 2 < P) :
    P * (P - 2) * (P - 1 / 2) / (4 * (P ^ 2 + 1) * (2 * P ^ 2 + 5 / 2 * P + 2)) ≤
      CapR P - BEPI P (1 / P) ∧
    0 < P * (P - 2) * (P - 1 / 2) / (4 * (P ^ 2 + 1) * (2 * P ^ 2 + 5 / 2 * P + 2)) := by
  have hP0 : 0 < P := by linarith
  have hP2_pos : 0 < P ^ 2 + 1 := by positivity
  have hprod_pos : 0 < (P + 1 / 2) * (P + 2 / (P ^ 2 + 1)) := by positivity
  have hquad_pos : 0 < P ^ 2 + 1 / 2 * P + 1 := by positivity
  have hden_pos : 0 < 2 * P ^ 2 + 5 / 2 * P + 2 := by positivity
  -- (P + 1/2)(P + 2/(P²+1)) ≤ P² + (1/2)P + 1 for P > 2
  have hprod_le : (P + 1 / 2) * (P + 2 / (P ^ 2 + 1)) ≤ P ^ 2 + 1 / 2 * P + 1 := by
    have hdiff : (P ^ 2 + 1 / 2 * P + 1) - (P + 1 / 2) * (P + 2 / (P ^ 2 + 1)) =
        P * (P - 2) / (P ^ 2 + 1) := by field_simp [hP2_pos.ne']; ring
    have hnn : 0 ≤ P * (P - 2) / (P ^ 2 + 1) := by positivity
    linarith
  have hratio : 1 + (3 / 2 * P) / (P ^ 2 + 1 / 2 * P + 1) ≤
      (1 + P) ^ 2 / ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1))) := by
    have heq : 1 + (3 / 2 * P) / (P ^ 2 + 1 / 2 * P + 1) =
        (1 + P) ^ 2 / (P ^ 2 + 1 / 2 * P + 1) := by field_simp [hquad_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hprod_pos hprod_le
  have hpade := log_one_add_ge_pade (x := (3 / 2 * P) / (P ^ 2 + 1 / 2 * P + 1)) (by positivity)
  have hpade_eq : 2 * ((3 / 2 * P) / (P ^ 2 + 1 / 2 * P + 1)) /
      (2 + (3 / 2 * P) / (P ^ 2 + 1 / 2 * P + 1)) =
      3 * P / (2 * P ^ 2 + 5 / 2 * P + 2) := by
    field_simp [hquad_pos.ne', hden_pos.ne']; ring
  rw [hpade_eq] at hpade
  have hlog_ge : 3 * P / (2 * P ^ 2 + 5 / 2 * P + 2) ≤
      Real.log ((1 + P) ^ 2 / ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1)))) :=
    hpade.trans (Real.log_le_log (by positivity) hratio)
  have hlog_split : Real.log ((1 + P) ^ 2 / ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1)))) =
      2 * Real.log (1 + P) - Real.log ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1))) := by
    rw [Real.log_div (by positivity) hprod_pos.ne', Real.log_pow]; norm_num
  rw [hlog_split] at hlog_ge
  have halg : (1 / 4 : ℝ) * (3 * P / (2 * P ^ 2 + 5 / 2 * P + 2) - P / (P ^ 2 + 1)) =
      P * (P - 2) * (P - 1 / 2) / (4 * (P ^ 2 + 1) * (2 * P ^ 2 + 5 / 2 * P + 2)) := by
    field_simp [hP2_pos.ne', hden_pos.ne']; ring
  constructor
  · rw [BEPI_inv_eq hP0, CapR]
    have hsplit : (1 / 2 : ℝ) * Real.log (1 + P) -
        ((1 / 4 : ℝ) * Real.log ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1))) + P / (4 * (P ^ 2 + 1))) =
        (1 / 4 : ℝ) * ((2 * Real.log (1 + P) - Real.log ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1)))) -
          P / (P ^ 2 + 1)) := by field_simp [hP2_pos.ne']; ring
    rw [hsplit]
    linarith
  · have h1 : 0 < P - 2 := by linarith
    have h2 : 0 < P - 1 / 2 := by linarith
    positivity

/-- Exact high-SNR expansion of `C(P) - B_EPI(P, 1/P) = 1/(8P) - 7/(32P²) + O(P⁻³)`. -/
theorem Cap_sub_BEPI_inv_asymp :
    (fun P : ℝ => (CapR P - BEPI P (1 / P)) - (1 / (8 * P) - 7 / (32 * P ^ 2))) =O[atTop]
      (fun P : ℝ => P ^ (-3 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun P hP => ?_⟩⟩
  have hP0 : 0 < P := by linarith
  have hP2 : 0 < P ^ 2 + 1 := by positivity
  rw [BEPI_inv_eq hP0, CapR]
  -- Rewrite log(1+P) - (1/2) log((P+1/2)(P+2/(P²+1))) via log(1 + u)
  have hl1 : Real.log (1 + P) = Real.log P + Real.log (1 + 1 / P) := by
    rw [← Real.log_mul hP0.ne' (by positivity)]; congr 1; field_simp [hP0.ne']; ring
  have hl2 : Real.log ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1))) =
      2 * Real.log P + Real.log (1 + 1 / (2 * P)) + Real.log (1 + 2 / (P * (P ^ 2 + 1))) := by
    have h1 : (P + 1 / 2) * (P + 2 / (P ^ 2 + 1)) =
        P ^ 2 * (1 + 1 / (2 * P)) * (1 + 2 / (P * (P ^ 2 + 1))) := by
      field_simp [hP0.ne', hP2.ne']
    rw [h1, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [hl1, hl2]
  have e1 := abs_log_one_add_sub_quad_le (x := 1 / P) (by positivity)
  have e2 := abs_log_one_add_sub_quad_le (x := 1 / (2 * P)) (by positivity)
  have e3 := abs_log_one_add_sub_quad_le (x := 2 / (P * (P ^ 2 + 1))) (by positivity)
  -- Bound the remainder using |P / (4(P²+1)) - 1/(4P)| = 1 / (4 P (P²+1)) ≤ 1/(4 P³)
  have hrem : (1 / 2 * (Real.log P + Real.log (1 + 1 / P)) -
      (1 / 4 * (2 * Real.log P + Real.log (1 + 1 / (2 * P)) +
        Real.log (1 + 2 / (P * (P ^ 2 + 1)))) + P / (4 * (P ^ 2 + 1)))) -
      (1 / (8 * P) - 7 / (32 * P ^ 2)) =
      (1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 2 / (P * (P ^ 2 + 1))) -
        (2 / (P * (P ^ 2 + 1)) - (2 / (P * (P ^ 2 + 1))) ^ 2 / 2)) -
      1 / (4 * P * (P ^ 2 + 1)) + 1 / (2 * P ^ 2 * (P ^ 2 + 1) ^ 2) := by
    field_simp [hP0.ne', hP2.ne']; ring
  rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs, zpow_neg, zpow_ofNat,
    abs_of_pos (inv_pos.mpr (pow_pos hP0 3))]
  have hP3 : 0 < P ^ 3 := pow_pos hP0 3
  -- Bound each of the 5 terms in terms of P⁻³
  have hb1 : |(1 / 2 : ℝ) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2))| ≤
      (1 / 6) * (P ^ 3)⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    calc (1 / 2) * |Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)|
        ≤ (1 / 2) * ((1 / P) ^ 3 / 3) := mul_le_mul_of_nonneg_left e1 (by norm_num)
      _ = (1 / 6) * (P ^ 3)⁻¹ := by field_simp [hP0.ne']; ring
  have hb2 : |(1 / 4 : ℝ) * (Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2))| ≤
      (1 / 96) * (P ^ 3)⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    calc (1 / 4) * |Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2)|
        ≤ (1 / 4) * ((1 / (2 * P)) ^ 3 / 3) := mul_le_mul_of_nonneg_left e2 (by norm_num)
      _ = (1 / 96) * (P ^ 3)⁻¹ := by field_simp [hP0.ne']; ring
  have hb3 : |(1 / 4 : ℝ) * (Real.log (1 + 2 / (P * (P ^ 2 + 1))) -
      (2 / (P * (P ^ 2 + 1)) - (2 / (P * (P ^ 2 + 1))) ^ 2 / 2))| ≤ (1 / 2) * (P ^ 3)⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have hle : 2 / (P * (P ^ 2 + 1)) ≤ 1 / P := by
      rw [div_le_div_iff₀ (by positivity) hP0]
      nlinarith
    have hcb : (2 / (P * (P ^ 2 + 1))) ^ 3 ≤ (1 / P) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hle 3
    calc (1 / 4) * |Real.log (1 + 2 / (P * (P ^ 2 + 1))) -
            (2 / (P * (P ^ 2 + 1)) - (2 / (P * (P ^ 2 + 1))) ^ 2 / 2)|
        ≤ (1 / 4) * ((2 / (P * (P ^ 2 + 1))) ^ 3 / 3) := mul_le_mul_of_nonneg_left e3 (by norm_num)
      _ ≤ (1 / 4) * ((1 / P) ^ 3 / 3) := by linarith
      _ ≤ (1 / 2) * (P ^ 3)⁻¹ := by
          have : (1 / 4 : ℝ) * ((1 / P) ^ 3 / 3) = (1 / 12) * (P ^ 3)⁻¹ := by
            field_simp [hP0.ne']; ring
          rw [this]
          have : 0 ≤ (P ^ 3)⁻¹ := by positivity
          linarith
  have hb4 : |1 / (4 * P * (P ^ 2 + 1))| ≤ (1 / 4) * (P ^ 3)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    have : 4 * P ^ 3 ≤ 4 * P * (P ^ 2 + 1) := by nlinarith
    calc 1 / (4 * P * (P ^ 2 + 1)) ≤ 1 / (4 * P ^ 3) :=
          one_div_le_one_div_of_le (by positivity) this
      _ = (1 / 4) * (P ^ 3)⁻¹ := by field_simp [hP0.ne']
  have hb5 : |1 / (2 * P ^ 2 * (P ^ 2 + 1) ^ 2)| ≤ (1 / 2) * (P ^ 3)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    have : 2 * P ^ 3 ≤ 2 * P ^ 2 * (P ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg P]
    calc 1 / (2 * P ^ 2 * (P ^ 2 + 1) ^ 2) ≤ 1 / (2 * P ^ 3) :=
          one_div_le_one_div_of_le (by positivity) this
      _ = (1 / 2) * (P ^ 3)⁻¹ := by field_simp [hP0.ne']
  have htri := abs_add_le
    ((1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 2 / (P * (P ^ 2 + 1))) -
        (2 / (P * (P ^ 2 + 1)) - (2 / (P * (P ^ 2 + 1))) ^ 2 / 2)) -
      1 / (4 * P * (P ^ 2 + 1)))
    (1 / (2 * P ^ 2 * (P ^ 2 + 1) ^ 2))
  have htri2 := abs_sub
    ((1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 2 / (P * (P ^ 2 + 1))) -
        (2 / (P * (P ^ 2 + 1)) - (2 / (P * (P ^ 2 + 1))) ^ 2 / 2)))
    (1 / (4 * P * (P ^ 2 + 1)))
  have htri3 := abs_sub
    ((1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)) -
      (1 / 4) * (Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2)))
    ((1 / 4) * (Real.log (1 + 2 / (P * (P ^ 2 + 1))) -
      (2 / (P * (P ^ 2 + 1)) - (2 / (P * (P ^ 2 + 1))) ^ 2 / 2)))
  have htri4 := abs_sub
    ((1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)))
    ((1 / 4) * (Real.log (1 + 1 / (2 * P)) - (1 / (2 * P) - (1 / (2 * P)) ^ 2 / 2)))
  linarith [show 0 ≤ (P ^ 3)⁻¹ by positivity]

/-- Equivalent form (eq. (12)): `B_EPI(P, 1/P) / ln 2 = ½ log₂(3/4 + P) + 7/(64 P² ln 2) + O(P⁻³)`. -/
theorem BEPI_inv_high_snr_bits :
    (fun P : ℝ => BEPI P (1 / P) / Real.log 2 -
      ((1 / 2 : ℝ) * Real.logb 2 (3 / 4 + P) + 7 / (64 * P ^ 2 * Real.log 2))) =O[atTop]
      (fun P : ℝ => P ^ (-3 : ℤ)) := by
  have h1 := Cap_sub_BEPI_inv_asymp
  have h2 : (fun P : ℝ => (CapR P - (1 / 2 : ℝ) * Real.log (3 / 4 + P)) -
      (1 / (8 * P) - 7 / (64 * P ^ 2))) =O[atTop] (fun P : ℝ => P ^ (-3 : ℤ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun P hP => ?_⟩⟩
    have hP0 : 0 < P := by linarith
    unfold CapR
    have hl1 : Real.log (1 + P) = Real.log P + Real.log (1 + 1 / P) := by
      rw [← Real.log_mul hP0.ne' (by positivity)]; congr 1; field_simp [hP0.ne']; ring
    have hl2 : Real.log (3 / 4 + P) = Real.log P + Real.log (1 + 3 / (4 * P)) := by
      rw [← Real.log_mul hP0.ne' (by positivity)]; congr 1; field_simp [hP0.ne']; ring
    rw [hl1, hl2]
    have e1 := abs_log_one_add_sub_quad_le (x := 1 / P) (by positivity)
    have e2 := abs_log_one_add_sub_quad_le (x := 3 / (4 * P)) (by positivity)
    have hrew : (1 / 2 * (Real.log P + Real.log (1 + 1 / P)) -
        1 / 2 * (Real.log P + Real.log (1 + 3 / (4 * P)))) -
        (1 / (8 * P) - 7 / (64 * P ^ 2)) =
        (1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)) -
        (1 / 2) * (Real.log (1 + 3 / (4 * P)) - (3 / (4 * P) - (3 / (4 * P)) ^ 2 / 2)) := by
      field_simp [hP0.ne']; ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, zpow_neg, zpow_ofNat,
      abs_of_pos (inv_pos.mpr (pow_pos hP0 3))]
    have htri := abs_sub
      ((1 / 2) * (Real.log (1 + 1 / P) - (1 / P - (1 / P) ^ 2 / 2)))
      ((1 / 2) * (Real.log (1 + 3 / (4 * P)) - (3 / (4 * P) - (3 / (4 * P)) ^ 2 / 2)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    have hb1 : (1 / 2 : ℝ) * ((1 / P) ^ 3 / 3) = (1 / 6) * (P ^ 3)⁻¹ := by
      field_simp [hP0.ne']; ring
    have hb2 : (1 / 2 : ℝ) * ((3 / (4 * P)) ^ 3 / 3) = (9 / 128) * (P ^ 3)⁻¹ := by
      field_simp [hP0.ne']; ring
    linarith [show 0 ≤ (P ^ 3)⁻¹ by positivity]
  have hdiff := (h2.sub h1).const_mul_left (Real.log 2)⁻¹
  refine hdiff.congr' (Filter.eventually_atTop.mpr ⟨1, fun P _ => ?_⟩) (Filter.EventuallyEq.refl _ _)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold Real.logb
  field_simp [hlog2]
  ring

/-! ### Theorem 2(b): Cubic Concavity on `[1, 2]` and Exact `493/320324` Bound -/

/-- Exact rational evaluation of `BEPI(1, 3/8) = ¼ ln(513/146) + 9/292`. -/
theorem BEPI_one_three_eighths_eq :
    BEPI 1 (3 / 8) = (1 / 4 : ℝ) * Real.log (513 / 146) + 9 / 292 := by
  unfold BEPI
  norm_num

/-- **Theorem 2(b) (eq. (13))**: For every `P ∈ [1, 2]`,
`C(P) - B_EPI(P, 3/8) ≥ C(1) - B_EPI(1, 3/8) ≥ 493 / 320324 > 0`. -/
theorem Cap_sub_BEPI_three_eighths {P : ℝ} (hP1 : 1 ≤ P) (hP2 : P ≤ 2) :
    (493 / 320324 : ℝ) ≤ CapR 1 - BEPI 1 (3 / 8) ∧
      CapR 1 - BEPI 1 (3 / 8) ≤ CapR P - BEPI P (3 / 8) := by
  set k : ℝ := 25 / 146
  set c : ℝ := 9 / 73
  let D : ℝ → ℝ := fun x => 2 * Real.log (1 + x) - Real.log (1 + 2 * x) - Real.log (1 + k * x) - c * x
  let N : ℝ → ℝ := fun x =>
    -2 * c * k * x ^ 3 - c * (2 + 3 * k) * x ^ 2 + (2 - 3 * k - c * (3 + k)) * x - (k + c)
  have hD_eq : ∀ x, 0 ≤ x → D x = 4 * (CapR x - BEPI x (3 / 8)) := fun x _ => by
    unfold CapR BEPI
    dsimp only [D, k, c]
    have h1 : (1 + 2 * x) * (2 + 2 * (3 / 8 : ℝ) ^ 2 + (1 - 3 / 8) ^ 2 * x) /
        (2 + 2 * (3 / 8 : ℝ) ^ 2) = (1 + 2 * x) * (1 + 25 / 146 * x) := by ring
    have h2 : x * (3 / 8 : ℝ) ^ 2 / (4 * (1 + (3 / 8 : ℝ) ^ 2)) = 9 / 292 * x := by ring
    rw [h1, h2, Real.log_mul (by linarith) (by linarith)]
    ring
  have hD_deriv : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      HasDerivAt D (N x / ((1 + x) * (1 + 2 * x) * (1 + k * x))) x := fun x hx => by
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 + 2 * x := by linarith [hx.1]
    have h3 : 0 < 1 + k * x := by dsimp only [k]; linarith [hx.1]
    have hd1 : HasDerivAt (fun t => 2 * Real.log (1 + t)) (2 / (1 + x)) x := by
      have := (((hasDerivAt_id x).const_add 1).log h1.ne').const_mul 2
      refine this.congr_deriv ?_; simp [div_eq_mul_inv]
    have hd2 : HasDerivAt (fun t => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x := by
      have hlin : HasDerivAt (fun t => 1 + 2 * t) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
      exact hlin.log h2.ne'
    have hd3 : HasDerivAt (fun t => Real.log (1 + k * t)) (k / (1 + k * x)) x := by
      have hlin : HasDerivAt (fun t => 1 + k * t) k x := by
        simpa using ((hasDerivAt_id x).const_mul k).const_add 1
      exact hlin.log h3.ne'
    have hd4 : HasDerivAt (fun t => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    refine (((hd1.sub hd2).sub hd3).sub hd4).congr_deriv ?_
    dsimp only [N]
    have hden : (1 + x) * (1 + 2 * x) * (1 + k * x) ≠ 0 := by positivity
    have h3' : 1 + x * k ≠ 0 := by linarith
    rw [eq_div_iff hden]
    field_simp [h1.ne', h2.ne', h3.ne', h3']; ring
  -- N(x) > 0 on [1, 2] by concavity: N''(x) < 0 on [0, ∞), N(1) = 2391/5329 > 0, N(2) = 3397/10658 > 0
  have hN_pos : ∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < N x := fun x hx => by
    have hN1 : N 1 = 2391 / 5329 := by dsimp only [N, k, c]; norm_num
    have hN2 : N 2 = 3397 / 10658 := by dsimp only [N, k, c]; norm_num
    set t := x - 1
    have ht0 : 0 ≤ t := by linarith [hx.1]
    have ht1 : t ≤ 1 := by linarith [hx.2]
    have hconc : N x - ((1 - t) * N 1 + t * N 2) =
        t * (1 - t) * (2 * c * k * t + 8 * c * k + c * (2 + 3 * k)) := by
      dsimp only [N, t]; ring
    have hnn : 0 ≤ t * (1 - t) * (2 * c * k * t + 8 * c * k + c * (2 + 3 * k)) := by
      have hk0 : 0 ≤ k := by dsimp only [k]; norm_num
      have hc0 : 0 ≤ c := by dsimp only [c]; norm_num
      have h1mt : 0 ≤ 1 - t := by linarith
      positivity
    rw [hN1, hN2] at hconc
    nlinarith
  have hD_mono : MonotoneOn D (Set.Icc 1 2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
      (fun x hx => (hD_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hD_deriv x hx').deriv]
        have hNx := hN_pos x hx'
        have h1 : 0 < 1 + x := by linarith [hx'.1]
        have h2 : 0 < 1 + 2 * x := by linarith [hx'.1]
        have h3 : 0 < 1 + k * x := by dsimp only [k]; linarith [hx'.1]
        exact (div_pos hNx (by positivity)).le)
  have hD1_le_DP : D 1 ≤ D P := hD_mono ⟨le_rfl, by norm_num⟩ ⟨hP1, hP2⟩ hP1
  have hD1_eq : D 1 = Real.log (1 + 71 / 513) - 9 / 73 := by
    rw [hD_eq 1 (by norm_num), BEPI_one_three_eighths_eq, CapR]
    have hlog4 : Real.log (1 + 71 / 513 : ℝ) = 2 * Real.log 2 - Real.log (513 / 146) := by
      have heq : (1 + 71 / 513 : ℝ) = 2 ^ 2 / (513 / 146) := by norm_num
      rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [hlog4, show (1 : ℝ) + 1 = 2 by norm_num]
    ring
  have hD1_ge : (493 / 80081 : ℝ) ≤ D 1 := by
    rw [hD1_eq]
    have hp := log_one_add_ge_pade (x := 71 / 513) (by norm_num)
    norm_num at hp
    linarith
  rw [hD_eq 1 (by norm_num), hD_eq P (by linarith)] at hD1_le_DP
  rw [hD_eq 1 (by norm_num)] at hD1_ge
  constructor <;> linarith

/-- **Strictness of Theorem 1 for every `P ≥ 1`**: there exists `t ∈ [0, 1]` with `B_EPI(P, t) < C(P)`. -/
theorem exists_BEPI_lt_Cap {P : ℝ} (hP : 1 ≤ P) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, BEPI P t < CapR P := by
  by_cases hle : P ≤ 2
  · refine ⟨3 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
    have ⟨h1, h2⟩ := Cap_sub_BEPI_three_eighths hP hle
    linarith
  · push_neg at hle
    refine ⟨1 / P, ⟨by positivity, (div_le_one (by linarith)).mpr hP⟩, ?_⟩
    have ⟨h1, h2⟩ := Cap_sub_BEPI_inv_ge hle
    linarith

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
