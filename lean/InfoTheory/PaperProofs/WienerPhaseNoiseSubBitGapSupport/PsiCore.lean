import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.AnalyticCore

/-!
# Concrete `Ψ(r)` Definition and First-Principles Proofs (Theorem 1(b) & Corollary 1)

Defines the unaveraged-endpoint Toric Riccati–De Bruijn penalty `Psi_fun r` explicitly
as the double-exponential integral (Eq. (12) of `main.tex`) and proves from first principles:
1. `psiAvg_le_inv_sqrt`: `psiAvg u ≤ 1 / √(u² + 2u)` via the three-term Cauchy–Schwarz affine
   upper bound (conditional Jensen without needing abstract bivariate Jensen).
2. `Psi_fun_le_phiRic`: `Psi_fun r ≤ phiRic r` for all `r > 0`.
3. `Psi_fun_sub_half_log_strictAnti`: `r ↦ Psi_fun r - ½ ln r` is strictly decreasing on `(0, ∞)`.
4. `Psi_fun_sub_half_log_bddBelow`: `r ↦ Psi_fun r - ½ ln r` is bounded below on `[1, ∞)` via
   the `L¹([1, ∞))` bound `1/u - psiAvg u ≤ (ln(1 + 2u) + e⁻¹) / u²`.
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-- Inner double-exponential expectation `E_{X₁, X₂ ~ Exp(1)}[psiIntegrand u X₁ X₂]`. -/
def psiAvg (u : ℝ) : ℝ :=
  ∫ x1 in Set.Ioi (0 : ℝ), ∫ x2 in Set.Ioi (0 : ℝ),
    Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2

/-- Concrete unaveraged-endpoint Toric Riccati–De Bruijn penalty `Ψ(r)` (Eq. (12)). -/
def Psi_fun (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in Set.Ioc (0 : ℝ) r, psiAvg u

lemma alphaRic_pos {u : ℝ} (hu : 0 < u) : 0 < alphaRic u := by
  unfold alphaRic
  have h1 : (1 : ℝ) < 1 + 2 / u := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hu]
  have h2 : (1 : ℝ) < Real.sqrt (1 + 2 / u) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 2 / u) := Real.sqrt_lt_sqrt zero_le_one h1
  linarith

lemma psiIntegrand_pos {u x1 x2 : ℝ} (hu : 0 < u) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    0 < psiIntegrand u x1 x2 := by
  unfold psiIntegrand
  have ha := alphaRic_pos hu
  have h1 : 0 < 2 * x1 + alphaRic u := by linarith
  have h2 : 0 < 2 * x2 + alphaRic u := by linarith
  positivity

lemma psiIntegrand_lt_inv {u x1 x2 : ℝ} (hu : 0 < u) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    psiIntegrand u x1 x2 < 1 / u := by
  unfold psiIntegrand
  have ha := alphaRic_pos hu
  have h1 : 0 < (2 * x1 + alphaRic u)⁻¹ := inv_pos.mpr (by linarith)
  have h2 : 0 < (2 * x2 + alphaRic u)⁻¹ := inv_pos.mpr (by linarith)
  rw [one_div]
  exact inv_strictAnti₀ hu (by linarith)

lemma psiIntegrand_le_inv_sqrt_two_u {u x1 x2 : ℝ} (hu : 0 < u) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    psiIntegrand u x1 x2 ≤ 1 / u := (psiIntegrand_lt_inv hu hx1 hx2).le

/-- Exact algebraic identity: `u + 2 / (2 + α(u)) = √(u² + 2u)` for `u > 0`. -/
lemma add_two_div_two_add_alphaRic {u : ℝ} (hu : 0 < u) :
    u + 2 / (2 + alphaRic u) = Real.sqrt (u ^ 2 + 2 * u) := by
  unfold alphaRic
  have h1 : 0 < 1 + 2 / u := by positivity
  set s := Real.sqrt (1 + 2 / u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1
  have hs_sq : s ^ 2 = 1 + 2 / u := Real.sq_sqrt h1.le
  have h2 : 2 + (s - 1) = s + 1 := by ring
  rw [h2]
  have hden : 0 < s + 1 := by linarith
  have hmul : (s + 1) * (s - 1) = 2 / u := by nlinarith [hs_sq]
  have hdiv : 2 / (s + 1) = u * (s - 1) := by
    rw [div_eq_iff (ne_of_gt hden)]
    have : u * (s - 1) * (s + 1) = u * (2 / u) := by linear_combination u * hmul
    rw [mul_div_cancel₀ _ (ne_of_gt hu)] at this
    linarith
  rw [hdiv]
  have hsu : u * s = Real.sqrt (u ^ 2 + 2 * u) := by
    calc u * s = Real.sqrt (u ^ 2) * Real.sqrt (1 + 2 / u) := by rw [Real.sqrt_sq hu.le]
      _ = Real.sqrt (u ^ 2 * (1 + 2 / u)) := (Real.sqrt_mul (sq_nonneg u) _).symm
      _ = Real.sqrt (u ^ 2 + 2 * u) := by congr 1; field_simp [ne_of_gt hu]
  linarith

/-- Three-term Cauchy–Schwarz affine upper bound on `psiIntegrand u x1 x2`:
    for all `u > 0` and `x1, x2 ≥ 0`,
    `psiIntegrand u x1 x2 ≤ u / M² + (2 x1 + α(u)) / (a M)² + (2 x2 + α(u)) / (a M)²`
    where `a = 2 + α(u)` and `M = √(u² + 2u)`. -/
lemma psiIntegrand_le_affine {u x1 x2 : ℝ} (hu : 0 < u) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    let a := 2 + alphaRic u
    let M := Real.sqrt (u ^ 2 + 2 * u)
    psiIntegrand u x1 x2 ≤
      u / M ^ 2 + (2 * x1 + alphaRic u) / (a * M) ^ 2 + (2 * x2 + alphaRic u) / (a * M) ^ 2 := by
  intro a M
  have ha_pos : 0 < alphaRic u := alphaRic_pos hu
  have ha2_pos : 0 < a := by simp only [a]; linarith
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_eq : u + 2 / a = M := add_two_div_two_add_alphaRic hu
  set s1 := 2 * x1 + alphaRic u
  set s2 := 2 * x2 + alphaRic u
  have hs1 : 0 < s1 := by positivity
  have hs2 : 0 < s2 := by positivity
  set β1 := u / M
  set β2 := 1 / (a * M)
  have hsum : β1 + β2 + β2 = 1 := by
    simp only [β1, β2]
    have : u / M + 1 / (a * M) + 1 / (a * M) = (u + 2 / a) / M := by
      field_simp [ne_of_gt ha2_pos, ne_of_gt hM_pos]; ring
    rw [this, hM_eq, div_self (ne_of_gt hM_pos)]
  set A := u
  set B := s1⁻¹
  set C := s2⁻¹
  have hA : 0 < A := hu
  have hB : 0 < B := inv_pos.mpr hs1
  have hC : 0 < C := inv_pos.mpr hs2
  have hcs : (β1 + β2 + β2) ^ 2 ≤ (A + B + C) * (β1 ^ 2 / A + β2 ^ 2 / B + β2 ^ 2 / C) := by
    have hid : (A + B + C) * (β1 ^ 2 / A + β2 ^ 2 / B + β2 ^ 2 / C) - (β1 + β2 + β2) ^ 2 =
        (B * β1 - A * β2) ^ 2 / (A * B) + (C * β1 - A * β2) ^ 2 / (A * C) +
          (C * β2 - B * β2) ^ 2 / (B * C) := by
      field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]
      ring
    have hnn : 0 ≤ (B * β1 - A * β2) ^ 2 / (A * B) + (C * β1 - A * β2) ^ 2 / (A * C) +
        (C * β2 - B * β2) ^ 2 / (B * C) := by positivity
    linarith
  rw [hsum, one_pow] at hcs
  have hABC : 0 < A + B + C := by positivity
  have hinv := (inv_le_iff_one_le_mul₀' hABC).mpr hcs
  have hrhs : β1 ^ 2 / A + β2 ^ 2 / B + β2 ^ 2 / C =
      u / M ^ 2 + s1 / (a * M) ^ 2 + s2 / (a * M) ^ 2 := by
    simp only [β1, β2, A, B, C]
    field_simp [ne_of_gt hu, ne_of_gt ha2_pos, ne_of_gt hM_pos, ne_of_gt hs1, ne_of_gt hs2]
  unfold psiIntegrand
  rw [← hrhs]
  exact hinv

lemma integrableOn_psiIntegrand_inner {u x1 : ℝ} (hu : 0 < u) (hx1 : 0 ≤ x1) :
    IntegrableOn (fun x2 : ℝ => Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2)
      (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp (-x1) / u)).mono' ?_ ?_
  · unfold psiIntegrand
    refine (measurable_const.mul (Real.continuous_exp.measurable.comp measurable_neg) |>.mul ?_).aestronglyMeasurable
    exact (measurable_const.add ((measurable_const.mul measurable_id).add measurable_const).inv).inv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x2 hx2
    have hpos := psiIntegrand_pos hu hx1 (Set.mem_Ioi.mp hx2).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle := psiIntegrand_le_inv_sqrt_two_u hu hx1 (Set.mem_Ioi.mp hx2).le
    calc Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2
        ≤ Real.exp (-x1) * Real.exp (-x2) * (1 / u) := by gcongr
      _ = (Real.exp (-x1) / u) * Real.exp (-x2) := by ring

lemma integrableOn_psiIntegrand_outer {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x1 : ℝ => ∫ x2 in Set.Ioi (0 : ℝ),
        Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2)
      (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_neg_Ioi 0).div_const u).mono' ?_ ?_
  · have hmeas : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1) * Real.exp (-p.2) * psiIntegrand u p.1 p.2) := by
      unfold psiIntegrand
      have h1 : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1)) :=
        Real.continuous_exp.measurable.comp measurable_fst.neg
      have h2 : Measurable (fun p : ℝ × ℝ => Real.exp (-p.2)) :=
        Real.continuous_exp.measurable.comp measurable_snd.neg
      have h3 : Measurable (fun p : ℝ × ℝ => (2 * p.1 + alphaRic u)⁻¹) :=
        ((measurable_const.mul measurable_fst).add measurable_const).inv
      have h4 : Measurable (fun p : ℝ × ℝ => (2 * p.2 + alphaRic u)⁻¹) :=
        ((measurable_const.mul measurable_snd).add measurable_const).inv
      exact (h1.mul h2).mul ((measurable_const.add h3).add h4).inv
    exact hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x1 hx1
    have hx1_nn : 0 ≤ x1 := (Set.mem_Ioi.mp hx1).le
    have hnn : 0 ≤ ∫ x2 in Set.Ioi (0 : ℝ), Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2 := by
      refine setIntegral_nonneg measurableSet_Ioi fun x2 hx2 => ?_
      have := psiIntegrand_pos hu hx1_nn (Set.mem_Ioi.mp hx2).le
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : (∫ x2 in Set.Ioi (0 : ℝ), Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2) ≤
        ∫ x2 in Set.Ioi (0 : ℝ), (Real.exp (-x1) / u) * Real.exp (-x2) := by
      refine setIntegral_mono_on (integrableOn_psiIntegrand_inner hu hx1_nn)
        ((integrableOn_exp_neg_Ioi 0).const_mul _) measurableSet_Ioi fun x2 hx2 => ?_
      have := psiIntegrand_le_inv_sqrt_two_u hu hx1_nn (Set.mem_Ioi.mp hx2).le
      calc Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2
          ≤ Real.exp (-x1) * Real.exp (-x2) * (1 / u) := by gcongr
        _ = (Real.exp (-x1) / u) * Real.exp (-x2) := by ring
    rw [integral_const_mul, integral_exp_neg_Ioi 0, neg_zero, Real.exp_zero, mul_one] at hle
    exact hle

/-- Pointwise conditional-Jensen bound: `psiAvg u ≤ 1 / √(u² + 2u)` for all `u > 0`. -/
theorem psiAvg_le_inv_sqrt {u : ℝ} (hu : 0 < u) :
    psiAvg u ≤ 1 / Real.sqrt (u ^ 2 + 2 * u) := by
  set a := 2 + alphaRic u
  set M := Real.sqrt (u ^ 2 + 2 * u)
  have ha_pos : 0 < alphaRic u := alphaRic_pos hu
  have ha2_pos : 0 < a := by simp only [a]; linarith
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_eq : u + 2 / a = M := add_two_div_two_add_alphaRic hu
  have h0 := integral_exp_neg_Ioi 0
  simp only [neg_zero, Real.exp_zero] at h0
  have h1 := integral_exp_neg_mul_id_Ioi
  have h_inner : ∀ x1 ∈ Set.Ioi (0 : ℝ),
      (∫ x2 in Set.Ioi (0 : ℝ), Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2) ≤
      Real.exp (-x1) * (u / M ^ 2 + (2 * x1 + alphaRic u) / (a * M) ^ 2 + a / (a * M) ^ 2) := by
    intro x1 hx1
    have hx1_nn : 0 ≤ x1 := (Set.mem_Ioi.mp hx1).le
    let f2 : ℝ → ℝ := fun x2 =>
      Real.exp (-x1) * ((u / M ^ 2 + (2 * x1 + alphaRic u) / (a * M) ^ 2 + alphaRic u / (a * M) ^ 2) * Real.exp (-x2) +
        (2 / (a * M) ^ 2) * (x2 * Real.exp (-x2)))
    have hf2_int : IntegrableOn f2 (Set.Ioi (0 : ℝ)) volume :=
      (((integrableOn_exp_neg_Ioi 0).const_mul _).add
        (integrableOn_exp_neg_mul_id_Ioi.const_mul _)).const_mul _
    have hmono := setIntegral_mono_on (integrableOn_psiIntegrand_inner hu hx1_nn) hf2_int
      measurableSet_Ioi fun x2 hx2 => by
        have haff := psiIntegrand_le_affine hu hx1_nn (Set.mem_Ioi.mp hx2).le
        dsimp only at haff
        calc Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2
            ≤ Real.exp (-x1) * Real.exp (-x2) *
                (u / M ^ 2 + (2 * x1 + alphaRic u) / (a * M) ^ 2 + (2 * x2 + alphaRic u) / (a * M) ^ 2) := by
              gcongr
          _ = f2 x2 := by simp only [f2]; ring
    have hf2_eval : ∫ x2 in Set.Ioi (0 : ℝ), f2 x2 =
        Real.exp (-x1) * (u / M ^ 2 + (2 * x1 + alphaRic u) / (a * M) ^ 2 + a / (a * M) ^ 2) := by
      simp only [f2]
      rw [integral_const_mul,
          integral_add ((integrableOn_exp_neg_Ioi 0).const_mul _)
            (integrableOn_exp_neg_mul_id_Ioi.const_mul _),
          integral_const_mul, integral_const_mul, h0, h1]
      simp only [a]; ring
    linarith
  let f1 : ℝ → ℝ := fun x1 =>
    (u / M ^ 2 + alphaRic u / (a * M) ^ 2 + a / (a * M) ^ 2) * Real.exp (-x1) +
      (2 / (a * M) ^ 2) * (x1 * Real.exp (-x1))
  have hf1_int : IntegrableOn f1 (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_neg_Ioi 0).const_mul _).add (integrableOn_exp_neg_mul_id_Ioi.const_mul _)
  have houter := setIntegral_mono_on (integrableOn_psiIntegrand_outer hu) hf1_int
    measurableSet_Ioi fun x1 hx1 => by
      have hi := h_inner x1 hx1
      have heq : Real.exp (-x1) * (u / M ^ 2 + (2 * x1 + alphaRic u) / (a * M) ^ 2 + a / (a * M) ^ 2) =
          f1 x1 := by simp only [f1]; ring
      linarith
  have hf1_eval : ∫ x1 in Set.Ioi (0 : ℝ), f1 x1 = 1 / M := by
    simp only [f1]
    rw [integral_add ((integrableOn_exp_neg_Ioi 0).const_mul _)
          (integrableOn_exp_neg_mul_id_Ioi.const_mul _),
        integral_const_mul, integral_const_mul, h0, h1]
    have halg : (u / M ^ 2 + alphaRic u / (a * M) ^ 2 + a / (a * M) ^ 2) * 1 +
        2 / (a * M) ^ 2 * 1 = (u + 2 / a) / M ^ 2 := by
      simp only [a]
      field_simp [ne_of_gt ha2_pos, ne_of_gt hM_pos]
      ring
    rw [halg, hM_eq]
    field_simp [ne_of_gt hM_pos]
  unfold psiAvg
  linarith

lemma psiAvg_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ psiAvg u := by
  unfold psiAvg
  refine setIntegral_nonneg measurableSet_Ioi fun x1 hx1 => ?_
  refine setIntegral_nonneg measurableSet_Ioi fun x2 hx2 => ?_
  have := psiIntegrand_pos hu (Set.mem_Ioi.mp hx1).le (Set.mem_Ioi.mp hx2).le
  positivity

/-- Strict inequality `psiAvg u < 1 / u` for all `u > 0`. -/
theorem psiAvg_lt_inv {u : ℝ} (hu : 0 < u) : psiAvg u < 1 / u := by
  have h1 := psiAvg_le_inv_sqrt hu
  have h2 : 1 / Real.sqrt (u ^ 2 + 2 * u) < 1 / u := by
    rw [one_div_lt_one_div (Real.sqrt_pos.mpr (by positivity)) hu]
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.le).symm
      _ < Real.sqrt (u ^ 2 + 2 * u) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  exact lt_of_le_of_lt h1 h2

lemma integrableOn_inv_sqrt_Ioc {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 2 * u)) (Set.Ioc (0 : ℝ) r) volume := by
  have hdom : IntegrableOn (fun u : ℝ => (Real.sqrt 2)⁻¹ * u ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (0 : ℝ) r) volume := by
    have hpow : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) r) volume :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)) |>.1
        |> fun h => by simpa [Set.uIoc_of_le hr.le] using h
    exact hpow.const_mul _
  refine hdom.mono' ?_ ?_
  · exact (measurable_const.div (Real.continuous_sqrt.measurable.comp
      ((measurable_id.pow_const 2).add (measurable_const.mul measurable_id)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hge : Real.sqrt (2 * u) ≤ Real.sqrt (u ^ 2 + 2 * u) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h1 : 1 / Real.sqrt (u ^ 2 + 2 * u) ≤ 1 / Real.sqrt (2 * u) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hge
    have h2 : 1 / Real.sqrt (2 * u) = (Real.sqrt 2)⁻¹ * u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
                  ne_of_gt (Real.sqrt_pos.mpr hu_pos)]
    linarith

lemma measurable_psiAvg : Measurable psiAvg := by
  unfold psiAvg
  have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      Real.exp (-p.1.2) * Real.exp (-p.2) * psiIntegrand p.1.1 p.1.2 p.2) := by
    unfold psiIntegrand alphaRic
    have hm_u : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
    have hm_x1 : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := measurable_snd.comp measurable_fst
    have hm_x2 : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2) := measurable_snd
    have hm_alpha : Measurable (fun p : (ℝ × ℝ) × ℝ => Real.sqrt (1 + 2 / p.1.1) - 1) :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_const.div hm_u))).sub
        measurable_const
    exact ((Real.continuous_exp.measurable.comp hm_x1.neg).mul
      (Real.continuous_exp.measurable.comp hm_x2.neg)).mul
      ((hm_u.add ((measurable_const.mul hm_x1).add hm_alpha).inv).add
        ((measurable_const.mul hm_x2).add hm_alpha).inv).inv
  have h2 : Measurable (fun q : ℝ × ℝ => ∫ x2 in Set.Ioi (0 : ℝ),
      Real.exp (-q.2) * Real.exp (-x2) * psiIntegrand q.1 q.2 x2) :=
    h1.stronglyMeasurable.integral_prod_right'.measurable
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

lemma integrableOn_psiAvg_Ioc {r : ℝ} (hr : 0 < r) :
    IntegrableOn psiAvg (Set.Ioc (0 : ℝ) r) volume := by
  refine (integrableOn_inv_sqrt_Ioc hr).mono' measurable_psiAvg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (psiAvg_nonneg hu.1)]
  exact psiAvg_le_inv_sqrt hu.1

/-- Closed-form integral `(1/2) * ∫_{u ∈ (0, r]} 1 / √(u² + 2u) du = phiRic r` for `r > 0`. -/
lemma half_integral_inv_sqrt_eq_phiRic {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * ∫ u in Set.Ioc (0 : ℝ) r, 1 / Real.sqrt (u ^ 2 + 2 * u) = phiRic r := by
  have hF : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt phiRic (1 / (2 * Real.sqrt (u ^ 2 + 2 * u))) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    unfold phiRic
    have hrad : 0 < u ^ 2 + 2 * u := by positivity
    have hsqrt_pos : 0 < Real.sqrt (u ^ 2 + 2 * u) := Real.sqrt_pos.mpr hrad
    have harg_pos : 0 < 1 + u + Real.sqrt (u ^ 2 + 2 * u) := by positivity
    have h1 : HasDerivAt (fun x => x ^ 2 + 2 * x) (2 * u + 2) u := by
      have ha := hasDerivAt_pow 2 u
      have hb := (hasDerivAt_id' u).const_mul (2 : ℝ)
      convert ha.fun_add hb using 1; ring
    have h2 : HasDerivAt (fun x => Real.sqrt (x ^ 2 + 2 * x))
        ((2 * u + 2) / (2 * Real.sqrt (u ^ 2 + 2 * u))) u := h1.sqrt (ne_of_gt hrad)
    have h3 : HasDerivAt (fun x => 1 + x + Real.sqrt (x ^ 2 + 2 * x))
        (1 + (2 * u + 2) / (2 * Real.sqrt (u ^ 2 + 2 * u))) u := by
      have ha := (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
      convert ha.fun_add h2 using 1; ring
    have h4 := (h3.log (ne_of_gt harg_pos)).const_mul (1 / 2 : ℝ)
    convert h4 using 1
    have hsq : Real.sqrt (u ^ 2 + 2 * u) ^ 2 = u ^ 2 + 2 * u := Real.sq_sqrt hrad.le
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt harg_pos]
    nlinarith [hsq]
  have hcont : ContinuousOn phiRic (Set.Icc 0 r) := by
    unfold phiRic
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.add (continuousOn_const.add continuousOn_id) ?_
      exact (Real.continuous_sqrt.comp ((continuous_pow 2).add (continuous_const.mul continuous_id))).continuousOn
    · intro x hx; have := hx.1; positivity
  have hint_half : IntervalIntegrable (fun u : ℝ => 1 / (2 * Real.sqrt (u ^ 2 + 2 * u))) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact ((integrableOn_inv_sqrt_Ioc hr).const_mul (1 / 2 : ℝ)).congr
      (ae_of_all _ fun u => by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hcont
    (fun u hu => hF u hu.1) hint_half
  rw [intervalIntegral.integral_of_le hr.le] at hFTC
  have hphi0 : phiRic 0 = 0 := by unfold phiRic; norm_num
  rw [hphi0, sub_zero] at hFTC
  rw [← integral_const_mul]
  convert hFTC using 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring

/-- **Theorem 1(b)**: `Psi_fun r ≤ phiRic r` for all `r > 0`. -/
theorem Psi_fun_le_phiRic {r : ℝ} (hr : 0 < r) : Psi_fun r ≤ phiRic r := by
  unfold Psi_fun
  rw [← half_integral_inv_sqrt_eq_phiRic hr]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (integrableOn_psiAvg_Ioc hr) (integrableOn_inv_sqrt_Ioc hr)
      measurableSet_Ioc fun u hu => psiAvg_le_inv_sqrt hu.1)
    (by norm_num)

/-- **Theorem 1(b)**: `r ↦ Psi_fun r - ½ ln r` is strictly decreasing on `(0, ∞)`. -/
theorem Psi_fun_sub_half_log_strictAnti :
    StrictAntiOn (fun r => Psi_fun r - (1 / 2 : ℝ) * Real.log r) (Set.Ioi 0) := by
  intro r1 hr1 r2 hr2 hr12
  have hr1_pos : 0 < r1 := hr1
  have hr2_pos : 0 < r2 := hr2
  have hsplit : (∫ u in Set.Ioc (0 : ℝ) r2, psiAvg u) =
      (∫ u in Set.Ioc (0 : ℝ) r1, psiAvg u) + (∫ u in Set.Ioc r1 r2, psiAvg u) := by
    have hunion : Set.Ioc (0 : ℝ) r1 ∪ Set.Ioc r1 r2 = Set.Ioc (0 : ℝ) r2 :=
      Set.Ioc_union_Ioc_eq_Ioc hr1_pos.le hr12.le
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r1) (Set.Ioc r1 r2) :=
      Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ => not_lt_of_ge h1.2 h2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc (integrableOn_psiAvg_Ioc hr1_pos)
      ((integrableOn_psiAvg_Ioc hr2_pos).mono_set (Set.Ioc_subset_Ioc_left hr1_pos.le))]
  have hlog : Real.log r2 - Real.log r1 = ∫ u in Set.Ioc r1 r2, (1 / u : ℝ) := by
    rw [← intervalIntegral.integral_of_le hr12.le]
    have hF : ∀ u ∈ Set.uIcc r1 r2, HasDerivAt Real.log (1 / u) u := by
      intro u hu
      rw [Set.uIcc_of_le hr12.le] at hu
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hr1_pos hu.1))
    have hint : IntervalIntegrable (fun u : ℝ => 1 / u) volume r1 r2 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hr12.le]
      exact continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le hr1_pos hu.1))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint).symm
  have hint_inv : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc r1 r2) volume := by
    have hcont : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc r1 r2) :=
      continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le hr1_pos hu.1))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_psi : IntegrableOn psiAvg (Set.Ioc r1 r2) volume :=
    (integrableOn_psiAvg_Ioc hr2_pos).mono_set (Set.Ioc_subset_Ioc_left hr1_pos.le)
  have hint_diff : IntegrableOn (fun u : ℝ => 1 / u - psiAvg u) (Set.Ioc r1 r2) volume :=
    hint_inv.sub hint_psi
  have hdiff_pos : 0 < ∫ u in Set.Ioc r1 r2, (1 / u - psiAvg u) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact sub_nonneg.mpr (psiAvg_lt_inv (lt_trans hr1_pos hu.1)).le)
      hint_diff]
    have hsub : Set.Ioc r1 r2 ⊆ Function.support (fun u => 1 / u - psiAvg u) ∩ Set.Ioc r1 r2 := by
      intro u hu
      exact ⟨ne_of_gt (sub_pos.mpr (psiAvg_lt_inv (lt_trans hr1_pos hu.1))), hu⟩
    have hlt : (0 : ENNReal) < volume (Set.Ioc r1 r2) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr12)
    exact lt_of_lt_of_le hlt (measure_mono hsub)
  rw [integral_sub hint_inv hint_psi] at hdiff_pos
  unfold Psi_fun
  linarith

/-- Pointwise integrability bound on `1/u - psiAvg u` for `u ≥ 1`:
    `1/u - psiAvg u ≤ (ln(1 + 2u) + 1) / u² ≤ 5 u^{-3/2}`. -/
lemma inv_sub_psiAvg_le {u : ℝ} (hu : 1 ≤ u) :
    1 / u - psiAvg u ≤ 5 * u ^ (-(3 / 2 : ℝ)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have ha_pos : 0 < alphaRic u := alphaRic_pos hu_pos
  have h0 := integral_exp_neg_Ioi 0
  simp only [neg_zero, Real.exp_zero] at h0
  -- Express `1/u - psiAvg u = ∫_{x1 > 0} ∫_{x2 > 0} e^{-x1} e^{-x2} (1/u - psiIntegrand u x1 x2)`
  have hpt : ∀ x1 x2 : ℝ, 0 < x1 → 0 < x2 →
      1 / u - psiIntegrand u x1 x2 ≤
        (1 / u) * (1 / (2 * u * x1 + 1) + 1 / (2 * u * x2 + 1)) := by
    intro x1 x2 hx1 hx2
    set c1 := (2 * x1 + alphaRic u)⁻¹
    set c2 := (2 * x2 + alphaRic u)⁻¹
    have hc1 : 0 < c1 := inv_pos.mpr (by linarith)
    have hc2 : 0 < c2 := inv_pos.mpr (by linarith)
    have hdiff : 1 / u - psiIntegrand u x1 x2 = (1 / u) * ((c1 + c2) / (u + c1 + c2)) := by
      unfold psiIntegrand
      change 1 / u - (u + c1 + c2)⁻¹ = (1 / u) * ((c1 + c2) / (u + c1 + c2))
      field_simp [ne_of_gt hu_pos, ne_of_gt (by linarith : 0 < u + c1 + c2)]
      ring
    have hsubadd : (c1 + c2) / (u + c1 + c2) ≤ c1 / (u + c1) + c2 / (u + c2) := by
      have h1 : c1 / (u + c1 + c2) ≤ c1 / (u + c1) :=
        div_le_div_of_nonneg_left hc1.le (by linarith) (by linarith)
      have h2 : c2 / (u + c1 + c2) ≤ c2 / (u + c2) :=
        div_le_div_of_nonneg_left hc2.le (by linarith) (by linarith)
      rw [add_div]; linarith
    have hb1 : c1 / (u + c1) ≤ 1 / (2 * u * x1 + 1) := by
      have h_eq : c1 / (u + c1) = 1 / (u * (2 * x1 + alphaRic u) + 1) := by
        simp only [c1]
        field_simp [ne_of_gt (by linarith : 0 < 2 * x1 + alphaRic u),
                    ne_of_gt (by positivity : 0 < u + (2 * x1 + alphaRic u)⁻¹)]
      rw [h_eq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hb2 : c2 / (u + c2) ≤ 1 / (2 * u * x2 + 1) := by
      have h_eq : c2 / (u + c2) = 1 / (u * (2 * x2 + alphaRic u) + 1) := by
        simp only [c2]
        field_simp [ne_of_gt (by linarith : 0 < 2 * x2 + alphaRic u),
                    ne_of_gt (by positivity : 0 < u + (2 * x2 + alphaRic u)⁻¹)]
      rw [h_eq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [hdiff]
    gcongr
    linarith
  -- Bound the 1D integral `∫_{x > 0} e^{-x} / (2 u x + 1) dx ≤ (ln(1 + 2u) + 1) / (2 u)`
  have hint_1d : IntegrableOn (fun x : ℝ => Real.exp (-x) / (2 * u * x + 1)) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp measurable_neg).div
        ((measurable_const.mul measurable_id).add measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (Real.exp_pos _).le (by nlinarith)
  have h1d_bound : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / (2 * u * x + 1) ≤
      (Real.log (1 + 2 * u) + 1) / (2 * u) := by
    have hsplit : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / (2 * u * x + 1)) =
        (∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) / (2 * u * x + 1)) +
        (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) / (2 * u * x + 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_1d.mono_set Set.Ioc_subset_Ioi_self)
            (hint_1d.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    have hpart1 : (∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) / (2 * u * x + 1)) ≤
        Real.log (1 + 2 * u) / (2 * u) := by
      have hint_r : IntegrableOn (fun x : ℝ => 1 / (2 * u * x + 1)) (Set.Ioc (0 : ℝ) 1) volume := by
        have hcont : ContinuousOn (fun x : ℝ => 1 / (2 * u * x + 1)) (Set.Icc 0 1) := by
          refine ContinuousOn.div continuousOn_const
            ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_
          intro x hx
          change 2 * u * x + 1 ≠ 0
          have hx0 : 0 ≤ x := hx.1
          positivity
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on (hint_1d.mono_set Set.Ioc_subset_Ioi_self) hint_r
        measurableSet_Ioc fun x hx => by
          exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [hx.1])) (by nlinarith [hx.1])
      have heval : ∫ x in Set.Ioc (0 : ℝ) 1, (1 / (2 * u * x + 1)) = Real.log (1 + 2 * u) / (2 * u) := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t => Real.log (2 * u * t + 1) / (2 * u)) (1 / (2 * u * x + 1)) x := by
          intro x hx
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
          have h1 : HasDerivAt (fun t => 2 * u * t + 1) (2 * u) x := by
            have := ((hasDerivAt_id' x).const_mul (2 * u)).fun_add (hasDerivAt_const x (1 : ℝ))
            convert this using 1; ring
          have h2 := (h1.log (ne_of_gt (by have : 0 ≤ x := hx.1; positivity))).div_const (2 * u)
          convert h2 using 1
          field_simp [ne_of_gt hu_pos, ne_of_gt (by have : 0 ≤ x := hx.1; positivity : 0 < 2 * u * x + 1)]
        have hint' : IntervalIntegrable (fun x : ℝ => 1 / (2 * u * x + 1)) volume 0 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_r
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint']
        simp [add_comm]
      linarith
    have hpart2 : (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) / (2 * u * x + 1)) ≤ 1 / (2 * u) := by
      have hmono := setIntegral_mono_on (hint_1d.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        ((integrableOn_exp_neg_Ioi 1).div_const (2 * u)) measurableSet_Ioi fun x hx => by
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith [Set.mem_Ioi.mp hx])
      rw [integral_div, integral_exp_neg_Ioi 1] at hmono
      have hexp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact le_trans hmono (div_le_div_of_nonneg_right hexp1 (by positivity))
    rw [hsplit, add_div]
    linarith
  -- Now integrate `hpt` over `(x1, x2) ∈ (0, ∞)^2`
  set I1 := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / (2 * u * x + 1)
  have hinner_ge : ∀ x1 ∈ Set.Ioi (0 : ℝ),
      Real.exp (-x1) * (1 / u - (1 / u) * (1 / (2 * u * x1 + 1) + I1)) ≤
        ∫ x2 in Set.Ioi (0 : ℝ), Real.exp (-x1) * Real.exp (-x2) * psiIntegrand u x1 x2 := by
    intro x1 hx1
    have hx1_pos : 0 < x1 := hx1
    let g2 : ℝ → ℝ := fun x2 =>
      Real.exp (-x1) * ((1 / u - (1 / u) * (1 / (2 * u * x1 + 1))) * Real.exp (-x2) -
        (1 / u) * (Real.exp (-x2) / (2 * u * x2 + 1)))
    have hg2_int : IntegrableOn g2 (Set.Ioi (0 : ℝ)) volume :=
      (((integrableOn_exp_neg_Ioi 0).const_mul _).sub (hint_1d.const_mul _)).const_mul _
    have hmono := setIntegral_mono_on hg2_int (integrableOn_psiIntegrand_inner hu_pos hx1_pos.le)
      measurableSet_Ioi fun x2 hx2 => by
        have hp := hpt x1 x2 hx1_pos hx2
        have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg (Real.exp_pos (-x1)).le (Real.exp_pos (-x2)).le)
        have hrew : g2 x2 = Real.exp (-x1) * Real.exp (-x2) *
            (1 / u - 1 / u * (1 / (2 * u * x1 + 1) + 1 / (2 * u * x2 + 1))) := by
          simp only [g2]; ring
        linarith
    have hg2_eval : ∫ x2 in Set.Ioi (0 : ℝ), g2 x2 =
        Real.exp (-x1) * (1 / u - (1 / u) * (1 / (2 * u * x1 + 1) + I1)) := by
      simp only [g2]
      rw [integral_const_mul,
          integral_sub ((integrableOn_exp_neg_Ioi 0).const_mul _) (hint_1d.const_mul _),
          integral_const_mul, integral_const_mul, h0]
      simp only [I1]; ring
    linarith
  let g1 : ℝ → ℝ := fun x1 =>
    (1 / u - (1 / u) * I1) * Real.exp (-x1) - (1 / u) * (Real.exp (-x1) / (2 * u * x1 + 1))
  have hg1_int : IntegrableOn g1 (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_neg_Ioi 0).const_mul _).sub (hint_1d.const_mul _)
  have houter := setIntegral_mono_on hg1_int (integrableOn_psiIntegrand_outer hu_pos)
    measurableSet_Ioi fun x1 hx1 => by
      have hi := hinner_ge x1 hx1
      have heq : g1 x1 = Real.exp (-x1) * (1 / u - (1 / u) * (1 / (2 * u * x1 + 1) + I1)) := by
        simp only [g1]; ring
      linarith
  have hg1_eval : ∫ x1 in Set.Ioi (0 : ℝ), g1 x1 = 1 / u - 2 / u * I1 := by
    simp only [g1]
    rw [integral_sub ((integrableOn_exp_neg_Ioi 0).const_mul _) (hint_1d.const_mul _),
        integral_const_mul, integral_const_mul, h0]
    simp only [I1]; ring
  have hmain : 1 / u - psiAvg u ≤ (Real.log (1 + 2 * u) + 1) / u ^ 2 := by
    have h1 : 1 / u - psiAvg u ≤ (2 / u) * I1 := by unfold psiAvg; linarith
    have h2 : (2 / u) * I1 ≤ (2 / u) * ((Real.log (1 + 2 * u) + 1) / (2 * u)) :=
      mul_le_mul_of_nonneg_left h1d_bound (by positivity)
    have h3 : (2 / u) * ((Real.log (1 + 2 * u) + 1) / (2 * u)) = (Real.log (1 + 2 * u) + 1) / u ^ 2 := by
      field_simp [ne_of_gt hu_pos]
    linarith
  -- Finally `(ln(1 + 2u) + 1) / u² ≤ 5 u^{-3/2}` for `u ≥ 1`
  have hlog_le : Real.log (1 + 2 * u) ≤ 4 * Real.sqrt u := by
    have hsq : Real.sqrt (1 + 2 * u) ≤ 2 * Real.sqrt u := by
      calc Real.sqrt (1 + 2 * u) ≤ Real.sqrt (4 * u) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt u := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have h1 : Real.log (1 + 2 * u) = 2 * Real.log (Real.sqrt (1 + 2 * u)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + 2 * u))
    linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt u := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
  have hnum : Real.log (1 + 2 * u) + 1 ≤ 5 * Real.sqrt u := by linarith
  have hrpow : 5 * Real.sqrt u / u ^ 2 = 5 * u ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, mul_div_assoc]
    congr 1
    rw [show u ^ (2 : ℕ) = u ^ (2 : ℝ) from (Real.rpow_natCast u 2).symm,
        ← Real.rpow_sub hu_pos]
    norm_num
  have hfinal : (Real.log (1 + 2 * u) + 1) / u ^ 2 ≤ 5 * Real.sqrt u / u ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg u)
  linarith

/-- **Corollary 1**: `r ↦ Psi_fun r - ½ ln r` is bounded below on `[1, ∞)`. -/
theorem Psi_fun_sub_half_log_bddBelow :
    BddBelow ((fun r => Psi_fun r - (1 / 2 : ℝ) * Real.log r) '' Set.Ici 1) := by
  refine ⟨Psi_fun 1 - 5, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hr1 : 1 ≤ r := hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hsplit : (∫ u in Set.Ioc (0 : ℝ) r, psiAvg u) =
      (∫ u in Set.Ioc (0 : ℝ) 1, psiAvg u) + (∫ u in Set.Ioc (1 : ℝ) r, psiAvg u) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hr1,
        setIntegral_union (Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ => not_lt_of_ge h1.2 h2.1)
          measurableSet_Ioc
          (integrableOn_psiAvg_Ioc one_pos)
          ((integrableOn_psiAvg_Ioc hr_pos).mono_set (Set.Ioc_subset_Ioc_left zero_le_one))]
  have hlog : Real.log r = ∫ u in Set.Ioc (1 : ℝ) r, (1 / u : ℝ) := by
    rw [← intervalIntegral.integral_of_le hr1]
    have hF : ∀ u ∈ Set.uIcc (1 : ℝ) r, HasDerivAt Real.log (1 / u) u := by
      intro u hu
      rw [Set.uIcc_of_le hr1] at hu
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le one_pos hu.1))
    have hint : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 r := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hr1]
      exact continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le one_pos hu.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, Real.log_one, sub_zero]
  have hint_inv : IntegrableOn (fun u : ℝ => 1 / u) (Set.Ioc (1 : ℝ) r) volume := by
    have hcont : ContinuousOn (fun u : ℝ => 1 / u) (Set.Icc 1 r) :=
      continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le one_pos hu.1))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_psi : IntegrableOn psiAvg (Set.Ioc (1 : ℝ) r) volume :=
    (integrableOn_psiAvg_Ioc hr_pos).mono_set (Set.Ioc_subset_Ioc_left zero_le_one)
  have hint_pow : IntegrableOn (fun u : ℝ => 5 * u ^ (-(3 / 2 : ℝ))) (Set.Ioc (1 : ℝ) r) volume := by
    have hcont : ContinuousOn (fun u : ℝ => 5 * u ^ (-(3 / 2 : ℝ))) (Set.Icc 1 r) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hu.1))))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_diff : IntegrableOn (fun u : ℝ => 1 / u - psiAvg u) (Set.Ioc (1 : ℝ) r) volume :=
    hint_inv.sub hint_psi
  have hmono := setIntegral_mono_on hint_diff hint_pow measurableSet_Ioc
    fun u hu => inv_sub_psiAvg_le hu.1.le
  have hpow_eval : ∫ u in Set.Ioc (1 : ℝ) r, (5 * u ^ (-(3 / 2 : ℝ))) ≤ 10 := by
    rw [← intervalIntegral.integral_of_le hr1, intervalIntegral.integral_const_mul]
    have hF : ∀ u ∈ Set.uIcc (1 : ℝ) r,
        HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2 : ℝ))) (u ^ (-(3 / 2 : ℝ))) u := by
      intro u hu
      rw [Set.uIcc_of_le hr1] at hu
      have h1 := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hu.1)))
        (p := -(1 / 2 : ℝ))).const_mul (-2 : ℝ)
      convert h1 using 1
      have : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
      rw [this]; ring
    have hint' : IntervalIntegrable (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) volume 1 r := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hr1]
      exact ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hu.1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint']
    have hr_nn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr_pos.le _
    rw [Real.one_rpow]
    linarith
  rw [integral_sub hint_inv hint_psi] at hmono
  unfold Psi_fun
  linarith

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
