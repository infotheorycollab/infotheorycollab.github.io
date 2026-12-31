import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ceiling of Two-Point Genie Bounds (Proposition 1)

Formalization of **Proposition 1 (`prop:ceiling`)**:
At `k = 0.2 = 1/5`, the optimal two-point cost satisfies `V^{(2)}(ξ) ≤ 0.1156 = 289 / 2500`
for every `ξ ≥ 0`. Consequently, every lower bound on `J*` built by averaging `V^{(2)}` over
symmetric two-point priors (Wu–Verdú (41)–(42), including Witsenhausen's Theorem 3) is at most
`0.1156` for every `σ > 0`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Real Filter
open scoped Topology

/-- Two-point Gaussian MMSE `η(a) = a² exp(-a² / 2) ∫ φ(y) / cosh(a y) dy` from eq. (14). -/
def eta (a : ℝ) : ℝ :=
  a ^ 2 * Real.exp (-a ^ 2 / 2) * ∫ y : ℝ, phi y / Real.cosh (a * y)

/-- Optimal cost `V^{(2)}(ξ)` of Witsenhausen's problem on the equiprobable prior `{-ξ, ξ}`. -/
def V2 (k xi : ℝ) : ℝ :=
  ⨅ a : {a : ℝ // 0 ≤ a}, (k ^ 2 * (a.1 - xi) ^ 2 + eta a.1)

lemma eta_zero : eta 0 = 0 := by simp [eta]

lemma eta_nonneg (a : ℝ) : 0 ≤ eta a := by
  unfold eta
  refine mul_nonneg (mul_nonneg (sq_nonneg a) (Real.exp_nonneg _)) ?_
  exact integral_nonneg fun y => div_nonneg (phi_nonneg y) (Real.cosh_pos _).le

lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp x - Real.exp (-x)), Real.exp_pos x, Real.exp_pos (-x)]

lemma integrable_inv_cosh : Integrable (fun u : ℝ => (Real.cosh u)⁻¹) := by
  have hcont : Continuous (fun u : ℝ => (Real.cosh u)⁻¹) :=
    Real.continuous_cosh.inv₀ (fun u => (Real.cosh_pos u).ne')
  -- Bounded by 2 * exp(-|u|)
  have hdom : Integrable (fun u : ℝ => 2 * Real.exp (-|u|)) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
      have hpos : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) :=
        integrableOn_exp_neg_Ioi 0
      have hneg : IntegrableOn (fun u : ℝ => Real.exp u) (Set.Iio 0) := by
        simpa using (integrableOn_exp_neg_Ioi 0).comp_neg
      have hneg' : IntegrableOn (fun u : ℝ => Real.exp u) (Set.Iic 0) := by
        rwa [integrableOn_Iic_iff_integrableOn_Iio]
      have hcomb : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Set.Iic 0 ∪ Set.Ioi 0) := by
        refine IntegrableOn.union ?_ ?_
        · refine hneg'.congr_fun (fun u hu => ?_) measurableSet_Iic
          rw [abs_of_nonpos hu, neg_neg]
        · refine hpos.congr_fun (fun u hu => ?_) measurableSet_Ioi
          rw [abs_of_pos hu]
      rw [Set.Iic_union_Ioi, integrableOn_univ] at hcomb
      exact hcomb
    exact h1.const_mul 2
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos u).le)]
  rw [inv_le_iff_one_le_mul₀' (Real.cosh_pos u)]
  rw [Real.cosh_eq]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : 0 ≤ Real.exp (-u) * Real.exp (-u) := by positivity
    linarith
  · rw [abs_of_nonpos hu, neg_neg]
    have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : 0 ≤ Real.exp u * Real.exp u := by positivity
    linarith

lemma integral_inv_cosh : ∫ u : ℝ, (Real.cosh u)⁻¹ = Real.pi := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x => 2 * Real.arctan (Real.exp x)) (Real.cosh u)⁻¹ u := by
    intro u
    have h1 : HasDerivAt (fun x => Real.arctan (Real.exp x))
        (1 / (1 + (Real.exp u) ^ 2) * Real.exp u) u :=
      (Real.hasDerivAt_arctan (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    convert h1.const_mul 2 using 1
    rw [Real.cosh_eq]
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [Real.exp_neg]
    field_simp
    ring
  have htend_top : Tendsto (fun x : ℝ => 2 * Real.arctan (Real.exp x)) atTop (nhds Real.pi) := by
    have h1 : Tendsto (fun x : ℝ => Real.arctan (Real.exp x)) atTop (nhds (Real.pi / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
    have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    simpa [h2] using h1.const_mul 2
  have htend_bot : Tendsto (fun x : ℝ => 2 * Real.arctan (Real.exp x)) atBot (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.arctan (Real.exp x)) atBot (nhds (Real.arctan 0)) :=
      (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
    simpa [Real.arctan_zero] using h1.const_mul 2
  have H := integral_of_hasDerivAt_of_tendsto hderiv integrable_inv_cosh htend_bot htend_top
  linarith

lemma integral_inv_cosh_mul {a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, (Real.cosh (a * y))⁻¹ = Real.pi / a := by
  have h := Measure.integral_comp_mul_left (fun u : ℝ => (Real.cosh u)⁻¹) a
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul, integral_inv_cosh] at h
  rw [h, div_eq_inv_mul]

lemma eta_le_bound {a : ℝ} (ha : 0 < a) :
    eta a ≤ a * Real.sqrt (Real.pi / 2) * Real.exp (-a ^ 2 / 2) := by
  unfold eta
  have hint1 : Integrable (fun y : ℝ => phi y / Real.cosh (a * y)) := by
    refine integrable_phi.mono' ?_ ?_
    · exact (continuous_phi.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        (fun y => (Real.cosh_pos _).ne')).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (div_nonneg (phi_nonneg y) (Real.cosh_pos _).le)]
      exact div_le_self (phi_nonneg y) (one_le_cosh_real _)
  have hint2 : Integrable (fun y : ℝ => phi 0 * (Real.cosh (a * y))⁻¹) :=
    (integrable_inv_cosh.comp_mul_left' ha.ne').const_mul (phi 0)
  have hle : ∫ y : ℝ, phi y / Real.cosh (a * y) ≤ ∫ y : ℝ, phi 0 * (Real.cosh (a * y))⁻¹ := by
    refine integral_mono hint1 hint2 fun y => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (phi_le_phi_zero y) (inv_nonneg.mpr (Real.cosh_pos _).le)
  rw [integral_const_mul, integral_inv_cosh_mul ha, phi_zero] at hle
  calc a ^ 2 * Real.exp (-a ^ 2 / 2) * ∫ y : ℝ, phi y / Real.cosh (a * y)
      ≤ a ^ 2 * Real.exp (-a ^ 2 / 2) * (1 / Real.sqrt (2 * Real.pi) * (Real.pi / a)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = a * Real.sqrt (Real.pi / 2) * Real.exp (-a ^ 2 / 2) := by
        have hsq : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
          rw [div_eq_iff sqrt_two_pi_pos.ne', ← Real.sqrt_mul (by positivity),
            show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
        have ha' : a ≠ 0 := ha.ne'
        calc a ^ 2 * Real.exp (-a ^ 2 / 2) * (1 / Real.sqrt (2 * Real.pi) * (Real.pi / a))
            = a * (Real.pi / Real.sqrt (2 * Real.pi)) * Real.exp (-a ^ 2 / 2) := by field_simp
          _ = a * Real.sqrt (Real.pi / 2) * Real.exp (-a ^ 2 / 2) := by rw [hsq]

lemma exp_four_point_five_gt : (89 : ℝ) < Real.exp (9 / 2) := by
  -- Use Real.exp_one_gt_d9 : 2.7182818283 < Real.exp 1
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.718 : ℝ) ^ 9 < Real.exp 9 := by
    have : Real.exp 9 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h3 : (89 : ℝ) ^ 2 < (2.718 : ℝ) ^ 9 := by norm_num
  have h4 : (89 : ℝ) ^ 2 < (Real.exp (9 / 2)) ^ 2 := by
    have : (Real.exp (9 / 2)) ^ 2 = Real.exp 9 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [this]; linarith
  nlinarith [Real.exp_pos (9 / 2)]

lemma sqrt_pi_div_two_le : Real.sqrt (Real.pi / 2) ≤ 1.2534 := by
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [Real.pi_lt_d4]

lemma mul_exp_neg_sq_div_two_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-b ^ 2 / 2) ≤ a * Real.exp (-a ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t => t * Real.exp (-t ^ 2 / 2)) ((1 - x ^ 2) * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
    have h2 : HasDerivAt (fun t => t * Real.exp (-t ^ 2 / 2))
        (1 * Real.exp (-x ^ 2 / 2) + x * (Real.exp (-x ^ 2 / 2) * (-x))) x :=
      (hasDerivAt_id x).mul h1.exp
    convert h2 using 1
    ring
  have hanti : AntitoneOn (fun t => t * Real.exp (-t ^ 2 / 2)) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp
        ((continuous_pow 2).neg.div_const 2))).continuousOn
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx1 : 1 ≤ x := ha.trans hx'.1
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_nonneg _)
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Proposition 1 (`prop:ceiling`)**: At `k = 0.2 = 1/5`, `V^{(2)}(ξ) ≤ 0.1156 = 289/2500`
for every `ξ ≥ 0`. -/
theorem two_point_ceiling {xi : ℝ} (hxi : 0 ≤ xi) :
    V2 (1 / 5) xi ≤ 289 / 2500 := by
  have hbdd : BddBelow (Set.range fun a : {a : ℝ // 0 ≤ a} =>
      (1 / 5 : ℝ) ^ 2 * (a.1 - xi) ^ 2 + eta a.1) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact add_nonneg (by positivity) (eta_nonneg a.1)⟩
  have heta3 : eta 3 ≤ 423 / 10000 := by
    have h1 := eta_le_bound (a := 3) (by norm_num)
    have h2 : Real.exp (-(3 : ℝ) ^ 2 / 2) = (Real.exp (9 / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    have h3 : (Real.exp (9 / 2))⁻¹ < 1 / 89 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) exp_four_point_five_gt
    have h4 : 3 * Real.sqrt (Real.pi / 2) * Real.exp (-(3 : ℝ) ^ 2 / 2) ≤
        3 * 1.2534 * (1 / 89) := by
      rw [h2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left sqrt_pi_div_two_le (by norm_num))
        h3.le (by positivity) (by norm_num)
    linarith
  rcases le_or_gt xi (17 / 10) with h1 | h1
  · -- Case 1: ξ ≤ 1.7, take a = 0
    refine (ciInf_le hbdd ⟨0, le_rfl⟩).trans ?_
    rw [eta_zero, add_zero]
    nlinarith
  · rcases le_or_gt xi 3 with h2 | h2
    · -- Case 2: 1.7 < ξ ≤ 3, take a = 3
      refine (ciInf_le hbdd ⟨3, by norm_num⟩).trans ?_
      have hsq : (3 - xi) ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by nlinarith
      nlinarith
    · -- Case 3: ξ > 3, take a = ξ
      refine (ciInf_le hbdd ⟨xi, hxi⟩).trans ?_
      dsimp only
      rw [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
      have h3 := eta_le_bound (a := xi) (by linarith)
      have h4 := mul_exp_neg_sq_div_two_anti (a := 3) (b := xi) (by norm_num) h2.le
      have h5 : xi * Real.sqrt (Real.pi / 2) * Real.exp (-xi ^ 2 / 2) ≤
          3 * Real.sqrt (Real.pi / 2) * Real.exp (-(3 : ℝ) ^ 2 / 2) := by
        have := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (Real.pi / 2))
        linarith
      have h6 : Real.exp (-(3 : ℝ) ^ 2 / 2) = (Real.exp (9 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; norm_num
      have h7 : (Real.exp (9 / 2))⁻¹ < 1 / 89 := by
        rw [one_div]; exact inv_strictAnti₀ (by norm_num) exp_four_point_five_gt
      have h8 : 3 * Real.sqrt (Real.pi / 2) * Real.exp (-(3 : ℝ) ^ 2 / 2) ≤
          3 * 1.2534 * (1 / 89) := by
        rw [h6]
        exact mul_le_mul (mul_le_mul_of_nonneg_left sqrt_pi_div_two_le (by norm_num))
          h7.le (by positivity) (by norm_num)
      linarith

/-- Consequence of **Proposition 1 (`prop:ceiling`)**: any average of `V^{(2)}(|ξ|)` under a
probability measure `μ` (covering all Wu–Verdú (41)–(42) bounds and Witsenhausen's Theorem 3)
is at most `0.1156 = 289 / 2500`. -/
theorem two_point_coupling_ceiling {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → ℝ)
    (hint : Integrable (fun x => V2 (1 / 5) |ξ x|) μ) :
    ∫ x, V2 (1 / 5) |ξ x| ∂μ ≤ 289 / 2500 := by
  have h1 : ∫ x, V2 (1 / 5) |ξ x| ∂μ ≤ ∫ _x, (289 / 2500 : ℝ) ∂μ :=
    integral_mono hint (integrable_const _) fun x => two_point_ceiling (abs_nonneg _)
  simpa using h1

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
