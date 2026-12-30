import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.PartialCovering
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Calibration
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ChiSqIBP
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.LocalLimit
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Converse
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.RandomCoding

/-!
# Cone-Bound Expansion (Appendix D) and Corollaries 1 & 2

Formalizes:
- Appendix D (`cone_bound_expansion`): `j_n(P, ε) - L_n(P, ε) → U(P, ε)`.
- **Corollary 1** (`corollary1_relative`, `corollary1_absolute`, `corollary1_max_relative`,
  `corollary1_max_absolute`):
  `ln M_eq ≤ j_n - Δ + o(1) = L_n + U(P, ε) - Δ + o(1)` (and same for `M_eq_max`).
- **Corollary 2** (`corollary2_conditional_relative`, `corollary2_conditional_absolute`):
  conditional on Conjecture 1 (`IsUncoveredProfile (c_star P) (fun t => exp (-t))`),
  `ln M_eq - j_n → -γ` and `ln M_eq - L_n → U(P, ε) - γ`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. Gaussian Moment Integrals and Edgeworth Density -/

lemma integrable_pow_mul_phi (k : ℕ) : Integrable (fun x : ℝ => x ^ k * phi x) volume := by
  set C : ℝ := (2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ)
  have hC_ge2 : (2 : ℝ) ≤ C := by
    dsimp only [C]
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have : (2 : ℕ) ≤ 2 ^ (k + 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    nlinarith
  have hdom : Integrable (fun x : ℝ => C / (1 + x ^ 2)) volume := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  refine hdom.mono' ((continuous_pow k).mul phi_continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (phi_pos x)]
  unfold phi
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
  have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have h1 : |x| ^ k * (1 + x ^ 2) ≤ C * Real.exp (x ^ 2 / 2) := by
    by_cases hx1 : |x| ≤ 1
    · have hk1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
      have hsq1 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have hexp1 : (1 : ℝ) ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
      nlinarith
    · push Not at hx1
      have hsq_gt1 : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith
      have hxk : |x| ^ k ≤ (x ^ 2) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) (by rw [← sq_abs]; nlinarith) k
      have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by linarith
      have hsum_le : (x ^ 2 / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp (x ^ 2 / 2) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 2) (k + 2)
        have hterm : (x ^ 2 / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
            ∑ i ∈ Finset.range (k + 2), (x ^ 2 / 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i => (x ^ 2 / 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
        exact hterm.trans h
      have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      have hpow_eq : 2 * (x ^ 2) ^ (k + 1) = (2 : ℝ) ^ (k + 2) * (x ^ 2 / 2) ^ (k + 1) := by
        rw [div_pow, pow_succ (2 : ℝ) (k + 1)]; field_simp [pow_ne_zero (k + 1) two_ne_zero]
      calc
        |x| ^ k * (1 + x ^ 2) ≤ (x ^ 2) ^ k * (2 * x ^ 2) :=
            mul_le_mul hxk h1x (by positivity) (by positivity)
        _ = 2 * (x ^ 2) ^ (k + 1) := by rw [pow_succ]; ring
        _ = (2 : ℝ) ^ (k + 2) * (x ^ 2 / 2) ^ (k + 1) := hpow_eq
        _ = C * ((x ^ 2 / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
            dsimp only [C]; field_simp [hfac_pos.ne']
        _ ≤ C * Real.exp (x ^ 2 / 2) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hdiv : |x| ^ k * Real.exp (-(x ^ 2) / 2) ≤ C / (1 + x ^ 2) := by
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ hexp_pos (by positivity)]
    exact h1
  calc
    |x| ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ k * Real.exp (-(x ^ 2) / 2)) := by ring
    _ ≤ 1 * (C / (1 + x ^ 2)) := mul_le_mul hpi hdiv (by positivity) zero_le_one
    _ = C / (1 + x ^ 2) := one_mul _

lemma integral_x_mul_phi : ∫ x : ℝ, x * phi x = 0 := by
  have hodd : ∀ x : ℝ, (-1 * x) * phi (-1 * x) = -(x * phi x) := fun x => by
    unfold phi; simp
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => x * phi x) (-1)
  simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul] at hcomp
  simp_rw [hodd] at hcomp
  rw [integral_neg] at hcomp
  linarith

lemma integral_sq_mul_phi : ∫ x : ℝ, x ^ 2 * phi x = 1 := by
  -- Integration by parts: (-x * phi x)' = (x² - 1) * phi x, and -x * phi x → 0 at ±∞
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t * phi t) ((x ^ 2 - 1) * phi x) x := by
    intro x
    have hphi_d : HasDerivAt phi (-x * phi x) x := by
      unfold phi
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have h := (((hasDerivAt_id' x).pow 2).neg).div_const 2
        convert h using 1; ring
      have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      convert h2 using 1
      · ext t; rfl
      · ring
    have h1 := ((hasDerivAt_id' x).neg).mul hphi_d
    convert h1 using 1
    dsimp only [Pi.neg_apply]; ring
  have hlim_top : Tendsto (fun t : ℝ => -t * phi t) atTop (𝓝 0) := by
    have hle : ∀ᶠ t : ℝ in atTop, -2 / t ≤ -t * phi t ∧ -t * phi t ≤ 0 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      refine ⟨?_, by have := phi_pos t; nlinarith⟩
      unfold phi
      have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
      have hexp : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by linarith [Real.add_one_le_exp (t ^ 2 / 2)]
      have hmul : t * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) ≤ 2 / t := by
        rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg]
        have h1 : t * (Real.exp (t ^ 2 / 2))⁻¹ ≤ 2 / t := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
          nlinarith
        calc t * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (t ^ 2 / 2))⁻¹)
          = (Real.sqrt (2 * Real.pi))⁻¹ * (t * (Real.exp (t ^ 2 / 2))⁻¹) := by ring
          _ ≤ 1 * (2 / t) := mul_le_mul hpi h1 (by positivity) zero_le_one
          _ = 2 / t := one_mul _
      rw [neg_div, neg_mul]; linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds.div_atTop tendsto_id) tendsto_const_nhds
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have hlim_bot : Tendsto (fun t : ℝ => -t * phi t) atBot (𝓝 0) := by
    have h := (hlim_top.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h
    refine h.congr fun t => by unfold phi; simp
  have hint : Integrable (fun x : ℝ => (x ^ 2 - 1) * phi x) volume := by
    have heq : (fun x : ℝ => (x ^ 2 - 1) * phi x) = fun x => x ^ 2 * phi x - phi x := funext fun x => by ring
    rw [heq]; exact (integrable_pow_mul_phi 2).sub integrable_phi
  have h0 : ∫ x : ℝ, (x ^ 2 - 1) * phi x = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top
    simpa using this
  have heq : (fun x : ℝ => (x ^ 2 - 1) * phi x) = fun x => x ^ 2 * phi x - phi x := funext fun x => by ring
  rw [heq, integral_sub (integrable_pow_mul_phi 2) integrable_phi, integral_phi_eq_one] at h0
  linarith

private lemma integral_quad_mul_phi_aux {B : ℝ} (_hB_pos : 0 < B) (μ a b c : ℝ) :
    ∫ z : ℝ, (a + b * (z / B + μ) + c * (z / B + μ) ^ 2) * phi z =
      a + b * μ + c * (μ ^ 2 + 1 / B ^ 2) := by
  have hexpand : (fun z : ℝ => (a + b * (z / B + μ) + c * (z / B + μ) ^ 2) * phi z) =
      fun z => (a + b * μ + c * μ ^ 2) * phi z + ((b / B + 2 * c * μ / B) * (z * phi z) +
        (c / B ^ 2) * (z ^ 2 * phi z)) := by
    ext z; ring
  have hint1 : Integrable (fun z : ℝ => (a + b * μ + c * μ ^ 2) * phi z) volume :=
    integrable_phi.const_mul _
  have hint2 : Integrable (fun z : ℝ => (b / B + 2 * c * μ / B) * (z * phi z)) volume :=
    ((integrable_pow_mul_phi 1).congr (Filter.Eventually.of_forall fun z => by simp)).const_mul _
  have hint3 : Integrable (fun z : ℝ => (c / B ^ 2) * (z ^ 2 * phi z)) volume :=
    (integrable_pow_mul_phi 2).const_mul _
  have hint23 : Integrable (fun z : ℝ => (b / B + 2 * c * μ / B) * (z * phi z) +
      (c / B ^ 2) * (z ^ 2 * phi z)) volume := hint2.add hint3
  rw [hexpand, integral_add hint1 hint23, integral_add hint2 hint3,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_phi_eq_one, integral_x_mul_phi, integral_sq_mul_phi]
  ring

/-- Gaussian moment convolution: for any quadratic `a + b x + c x²`,
`∫ φ(u + σ x) (a + b x + c x²) φ(x) dx = (φ(u/B)/B) (a + b μ + c (μ² + 1/B²))`
where `B = √(1 + σ²)` and `μ = -u σ / B²`. -/
lemma integral_phi_mul_quad_mul_phi (σ u a b c : ℝ) :
    let B := Real.sqrt (1 + σ ^ 2)
    let μ := -(u * σ) / B ^ 2
    ∫ x : ℝ, phi (u + σ * x) * (a + b * x + c * x ^ 2) * phi x =
      (phi (u / B) / B) * (a + b * μ + c * (μ ^ 2 + 1 / B ^ 2)) := by
  intro B μ
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have h_eq : (fun x : ℝ => phi (u + σ * x) * (a + b * x + c * x ^ 2) * phi x) =
      fun x => (phi (u / B) / B) * (B * ((a + b * x + c * x ^ 2) * phi (B * (x - μ)))) := by
    ext x
    have hsq := phi_mul_phi_complete_square (σ := σ) u x
    dsimp only at hsq
    calc
      phi (u + σ * x) * (a + b * x + c * x ^ 2) * phi x
        = (phi (u + σ * x) * phi x) * (a + b * x + c * x ^ 2) := by ring
      _ = (phi (u / B) / B * (B * phi (B * (x - μ)))) * (a + b * x + c * x ^ 2) := by rw [hsq]
      _ = phi (u / B) / B * (B * ((a + b * x + c * x ^ 2) * phi (B * (x - μ)))) := by ring
  rw [h_eq, integral_const_mul, integral_const_mul]
  have hshift : ∫ x : ℝ, (a + b * x + c * x ^ 2) * phi (B * (x - μ)) =
      ∫ y : ℝ, (a + b * (y + μ) + c * (y + μ) ^ 2) * phi (B * y) := by
    have := integral_add_right_eq_self (μ := volume)
      (fun x : ℝ => (a + b * x + c * x ^ 2) * phi (B * (x - μ))) μ
    simpa [add_sub_cancel_right] using this.symm
  rw [hshift]
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun z : ℝ => (a + b * (z / B + μ) + c * (z / B + μ) ^ 2) * phi z) B
  simp only [abs_of_pos (inv_pos.mpr hB_pos), smul_eq_mul] at hscale
  have hcomp_eq : (fun y : ℝ => (a + b * (y + μ) + c * (y + μ) ^ 2) * phi (B * y)) =
      fun y => (a + b * (B * y / B + μ) + c * (B * y / B + μ) ^ 2) * phi (B * y) := by
    ext y; rw [mul_div_cancel_left₀ y hB_pos.ne']
  rw [hcomp_eq, hscale, ← mul_assoc B, mul_inv_cancel₀ hB_pos.ne', one_mul,
    integral_quad_mul_phi_aux hB_pos μ a b c]

/-- Gaussian integration by parts for the Edgeworth cubic term:
`∫ Φ(u + σ x) (x³ - 3x) φ(x) dx = σ³ B⁻³ (v² - 1) φ(v)`. -/
lemma integral_Phi_mul_hermite3 (σ u : ℝ) :
    let B := Real.sqrt (1 + σ ^ 2)
    let v := u / B
    ∫ x : ℝ, Phi (u + σ * x) * (x ^ 3 - 3 * x) * phi x =
      σ ^ 3 / B ^ 3 * (v ^ 2 - 1) * phi v := by
  intro B v
  have hB2_pos : 0 < 1 + σ ^ 2 := by positivity
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hB2 : B ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (le_of_lt hB2_pos)
  -- Derivative of Φ(u + σ x) * (x² - 1) * φ(x) is:
  -- σ φ(u + σ x) (x² - 1) φ(x) - Φ(u + σ x) (x³ - 3x) φ(x)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Phi (u + σ * t) * (t ^ 2 - 1) * phi t)
      (σ * phi (u + σ * x) * (x ^ 2 - 1) * phi x - Phi (u + σ * x) * (x ^ 3 - 3 * x) * phi x) x := by
    intro x
    have hPhi_d : HasDerivAt (fun t : ℝ => Phi (u + σ * t)) (σ * phi (u + σ * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => u + σ * t) σ x := by
        have h := ((hasDerivAt_id' x).const_mul σ).const_add u; convert h using 1; ring
      have h2 := (hasDerivAt_Phi (u + σ * x)).comp x h1
      simpa [Function.comp_def, mul_comm] using h2
    have hpoly_d : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
      have h := ((hasDerivAt_id' x).pow 2).sub_const 1
      convert h using 1; simp
    have hphi_d : HasDerivAt phi (-x * phi x) x := by
      unfold phi
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have h := (((hasDerivAt_id' x).pow 2).neg).div_const 2; convert h using 1; ring
      have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      convert h2 using 1
      · ext t; rfl
      · ring
    have h3 := (hPhi_d.mul hpoly_d).mul hphi_d
    convert h3 using 1
    dsimp only [Pi.mul_apply]; ring
  have hlim : ∀ l : Filter ℝ, (l = atTop ∨ l = atBot) →
      Tendsto (fun t : ℝ => Phi (u + σ * t) * (t ^ 2 - 1) * phi t) l (𝓝 0) := by
    intro l hl
    have hbound : ∀ t : ℝ, |t| ≥ 1 →
        |Phi (u + σ * t) * (t ^ 2 - 1) * phi t| ≤ 8 / t ^ 2 := by
      intro t ht
      rw [abs_mul, abs_mul, abs_of_nonneg (Phi_nonneg _), abs_of_pos (phi_pos t)]
      have hPhi1 := Phi_le_one (u + σ * t)
      have h1 : |t ^ 2 - 1| ≤ t ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_abs t]
      have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
      have hexp : (t ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; nlinarith
      have hmul : t ^ 2 * phi t ≤ 8 / t ^ 2 := by
        unfold phi
        have ht2_pos : 0 < t ^ 2 := by rw [← sq_abs]; positivity
        have h2 : t ^ 2 * Real.exp (-(t ^ 2) / 2) ≤ 8 / t ^ 2 := by
          rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) ht2_pos]
          nlinarith
        calc t ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ 2 * Real.exp (-(t ^ 2) / 2)) := by ring
          _ ≤ 1 * (8 / t ^ 2) := mul_le_mul hpi h2 (by positivity) zero_le_one
          _ = 8 / t ^ 2 := one_mul _
      calc Phi (u + σ * t) * |t ^ 2 - 1| * phi t
        ≤ 1 * t ^ 2 * phi t := by have := le_of_lt (phi_pos t); gcongr
        _ = t ^ 2 * phi t := by ring
        _ ≤ 8 / t ^ 2 := hmul
    have hsq_top : Tendsto (fun t : ℝ => t ^ 2) l atTop := by
      rcases hl with rfl | rfl
      · exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      · have h := (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
        refine h.congr fun t => by simp
    have h0 : Tendsto (fun t : ℝ => (8 : ℝ) / t ^ 2) l (𝓝 0) := tendsto_const_nhds.div_atTop hsq_top
    have h_ev : ∀ᶠ t : ℝ in l, |t| ≥ 1 := by
      rcases hl with rfl | rfl
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht; rw [abs_of_pos (by linarith)]; exact ht
      · filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with t ht; rw [abs_of_neg (by linarith)]; linarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (h_ev.mono fun t ht => by simpa [Real.norm_eq_abs] using hbound t ht)
  have hint1 : Integrable (fun x : ℝ => σ * phi (u + σ * x) * (x ^ 2 - 1) * phi x) volume := by
    have hdom : Integrable (fun x : ℝ => |σ| * (x ^ 2 * phi x + phi x)) volume :=
      ((integrable_pow_mul_phi 2).add integrable_phi).const_mul |σ|
    refine hdom.mono'
      ((((continuous_const.mul (phi_continuous.comp (by fun_prop))).mul (by fun_prop)).mul phi_continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (phi_pos _), abs_of_pos (phi_pos _)]
    have hphi1 : phi (u + σ * x) ≤ 1 := by
      unfold phi
      have h1 : Real.exp (-((u + σ * x) ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
      nlinarith [Real.exp_pos (-((u + σ * x) ^ 2) / 2)]
    have h2 : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by rw [abs_le]; constructor <;> nlinarith
    calc |σ| * phi (u + σ * x) * |x ^ 2 - 1| * phi x
      ≤ |σ| * 1 * (x ^ 2 + 1) * phi x := by have := le_of_lt (phi_pos x); gcongr
      _ = |σ| * (x ^ 2 * phi x + phi x) := by ring
  have hint2 : Integrable (fun x : ℝ => Phi (u + σ * x) * (x ^ 3 - 3 * x) * phi x) volume := by
    have hdom : Integrable (fun x : ℝ => |x ^ 3 * phi x| + 3 * |x * phi x|) volume :=
      (integrable_pow_mul_phi 3).abs.add (((integrable_pow_mul_phi 1).congr
        (Filter.Eventually.of_forall fun x => by simp)).abs.const_mul 3)
    refine hdom.mono' (((Phi_continuous.comp (by fun_prop)).mul (by fun_prop)).mul phi_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Phi_nonneg _), abs_of_pos (phi_pos x)]
    have htri : |x ^ 3 - 3 * x| ≤ |x ^ 3| + 3 * |x| := by
      calc |x ^ 3 - 3 * x| ≤ |x ^ 3| + |3 * x| := abs_sub _ _
        _ = |x ^ 3| + 3 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc Phi (u + σ * x) * |x ^ 3 - 3 * x| * phi x
      ≤ 1 * (|x ^ 3| + 3 * |x|) * phi x := by have := le_of_lt (phi_pos x); have := Phi_le_one (u + σ * x); gcongr
      _ = |x ^ 3| * phi x + 3 * (|x| * phi x) := by ring
      _ = |x ^ 3 * phi x| + 3 * |x * phi x| := by
          rw [abs_mul, abs_mul, abs_of_pos (phi_pos x)]
  have h0 : ∫ x : ℝ, (σ * phi (u + σ * x) * (x ^ 2 - 1) * phi x -
      Phi (u + σ * x) * (x ^ 3 - 3 * x) * phi x) = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) (hlim atBot (Or.inr rfl)) (hlim atTop (Or.inl rfl))
    simpa using this
  rw [integral_sub hint1 hint2] at h0
  have h_eq_quad : ∫ x : ℝ, σ * phi (u + σ * x) * (x ^ 2 - 1) * phi x =
      σ * ∫ x : ℝ, phi (u + σ * x) * (-1 + 0 * x + 1 * x ^ 2) * phi x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [integral_phi_mul_quad_mul_phi σ u (-1) 0 1] at h_eq_quad
  have hcalc : σ * (phi (u / B) / B * (-1 + 0 * (-(u * σ) / B ^ 2) + 1 * ((-(u * σ) / B ^ 2) ^ 2 + 1 / B ^ 2))) =
      σ ^ 3 / B ^ 3 * (v ^ 2 - 1) * phi v := by
    dsimp only [v]
    field_simp [hB_pos.ne']
    rw [hB2]; ring
  linarith [h0, h_eq_quad, hcalc]

/-- Derivative of `edgeworthPsi m`: `Ψ'_m(x) = φ(x) (1 + (√2 / (3√m)) (x³ - 3x))`. -/
def edgeworthPsi' (m : ℕ) (x : ℝ) : ℝ :=
  phi x * (1 + (Real.sqrt 2 / (3 * Real.sqrt (m : ℝ))) * (x ^ 3 - 3 * x))

lemma edgeworthPsi'_props {m : ℕ} (_hm : 1 ≤ m) :
    Integrable (edgeworthPsi' m) volume ∧
    (∫ x, edgeworthPsi' m x = 1) ∧
    (∀ x : ℝ, ∫ y in Iic x, edgeworthPsi' m y = edgeworthPsi m x) := by
  set c := Real.sqrt 2 / (3 * Real.sqrt (m : ℝ))
  have hderiv : ∀ x : ℝ, HasDerivAt (edgeworthPsi m) (edgeworthPsi' m x) x := by
    intro x
    unfold edgeworthPsi edgeworthPsi'
    have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      have h := ((hasDerivAt_id' x).pow 2).const_sub 1
      convert h using 1; simp
    have hphi_d : HasDerivAt phi (-x * phi x) x := by
      unfold phi
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have h := (((hasDerivAt_id' x).pow 2).neg).div_const 2; convert h using 1; ring
      have h2 := ((Real.hasDerivAt_exp _).comp x h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      convert h2 using 1
      · ext t; rfl
      · ring
    have hterm := (hpoly.const_mul c).mul hphi_d
    have htot := (hasDerivAt_Phi x).add hterm
    convert htot using 1; ring
  have hint : Integrable (edgeworthPsi' m) volume := by
    have heq : edgeworthPsi' m = fun x => phi x + c * (x ^ 3 * phi x - 3 * (x * phi x)) := by
      ext x; unfold edgeworthPsi'; dsimp only [c]; ring
    rw [heq]
    exact integrable_phi.add (((integrable_pow_mul_phi 3).sub
      (((integrable_pow_mul_phi 1).congr (Filter.Eventually.of_forall fun x => by simp)).const_mul 3)).const_mul c)
  have htail : ∀ l : Filter ℝ, (l = atTop ∨ l = atBot) →
      Tendsto (fun t : ℝ => (1 - t ^ 2) * phi t) l (𝓝 0) := by
    intro l hl
    have hsq_top : Tendsto (fun t : ℝ => t ^ 2) l atTop := by
      rcases hl with rfl | rfl
      · exact tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      · exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr fun t => by simp
    have h0 : Tendsto (fun t : ℝ => (8 : ℝ) / t ^ 2) l (𝓝 0) := tendsto_const_nhds.div_atTop hsq_top
    have h_ev : ∀ᶠ t : ℝ in l, |t| ≥ 1 := by
      rcases hl with rfl | rfl
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht; rw [abs_of_pos (by linarith)]; exact ht
      · filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with t ht; rw [abs_of_neg (by linarith)]; linarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (h_ev.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos t)]
        have h1 : |1 - t ^ 2| ≤ t ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_abs t]
        have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
        have hexp : (t ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
          have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; nlinarith
        have ht2_pos : 0 < t ^ 2 := by rw [← sq_abs]; positivity
        have h2 : t ^ 2 * Real.exp (-(t ^ 2) / 2) ≤ 8 / t ^ 2 := by
          rw [show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) ht2_pos]
          nlinarith
        unfold phi
        calc |1 - t ^ 2| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
          ≤ t ^ 2 * (1 * Real.exp (-(t ^ 2) / 2)) := by gcongr
          _ = t ^ 2 * Real.exp (-(t ^ 2) / 2) := by ring
          _ ≤ 8 / t ^ 2 := h2)
  have hlim_bot : Tendsto (edgeworthPsi m) atBot (𝓝 0) := by
    have h := Phi_tendsto_zero_atBot.add ((htail atBot (Or.inr rfl)).const_mul c)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun x => by unfold edgeworthPsi; dsimp only [c]; ring
  have hlim_top : Tendsto (edgeworthPsi m) atTop (𝓝 1) := by
    have h := Phi_tendsto_one_atTop.add ((htail atTop (Or.inl rfl)).const_mul c)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun x => by unfold edgeworthPsi; dsimp only [c]; ring
  refine ⟨hint, ?_, fun x => ?_⟩
  · have := integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top
    simpa using this
  · have := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => hderiv y) hint.integrableOn hlim_bot
    simpa using this

/-! ### 2. Step 3 & Step 4: Second-Order Quantile Expansion (eq. (14)) -/

/-- The Edgeworth drift `p_edge P u` in Appendix D, Step 3. -/
def p_edge (P u : ℝ) : ℝ :=
  let B := B_scale P
  let σ := Real.sqrt (P / 2)
  let v := u / B
  let μ := -(u * σ) / B ^ 2
  (phi v / B) * (-(Real.sqrt P) / 2 - (Real.sqrt P) / 4 * (μ ^ 2 + 1 / B ^ 2) + u * μ / Real.sqrt 2) +
    (Real.sqrt 2 * σ ^ 3 / (3 * B ^ 3)) * (v ^ 2 - 1) * phi v

/-- Exact value of `p_edge P (B_scale P * z)` (Appendix D, Step 3). -/
lemma p_edge_at_Bz {P : ℝ} (hP : 0 < P) (z : ℝ) :
    p_edge P (B_scale P * z) =
      -phi z * Real.sqrt (2 * P) * ((5 * P + 12) * z ^ 2 + 10 * P + 18) /
        (12 * (P + 2) ^ (3 / 2 : ℝ)) := by
  set B := B_scale P
  set σ := Real.sqrt (P / 2)
  have hB_pos : 0 < B := B_scale_pos hP
  have hP2_pos : 0 < P + 2 := by linarith
  have hB2 : B ^ 2 = 1 + P / 2 := Real.sq_sqrt (by linarith)
  have hσ2 : σ ^ 2 = P / 2 := Real.sq_sqrt (by positivity)
  have hv : B * z / B = z := mul_div_cancel_left₀ z hB_pos.ne'
  have hB3 : B ^ 3 = (P + 2) ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) := by
    have hB_eq : B = Real.sqrt (P + 2) / Real.sqrt 2 := by
      unfold B B_scale
      rw [show 1 + P / 2 = (P + 2) / 2 by ring, Real.sqrt_div (le_of_lt hP2_pos)]
    have hpow : (P + 2) ^ (3 / 2 : ℝ) = (P + 2) * Real.sqrt (P + 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hP2_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hB_eq, div_pow, hpow]
    have hsq1 : (Real.sqrt (P + 2)) ^ 3 = (P + 2) * Real.sqrt (P + 2) := by
      rw [pow_succ, Real.sq_sqrt (le_of_lt hP2_pos)]
    have hsq2 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [hsq1, hsq2]
  have hσ_eq : σ = Real.sqrt P / Real.sqrt 2 := Real.sqrt_div (le_of_lt hP) 2
  have h2P : Real.sqrt (2 * P) = Real.sqrt 2 * Real.sqrt P := Real.sqrt_mul (by norm_num) P
  unfold p_edge
  dsimp only
  rw [hv]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hP2_pow_ne : (P + 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP2_pos _).ne'
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqP_sq : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt (le_of_lt hP)
  -- Express everything in terms of B, √2, √P, φ(z), z
  have hσ3 : Real.sqrt 2 * σ ^ 3 = P * Real.sqrt P / 2 := by
    rw [pow_succ, hσ2, hσ_eq]
    field_simp [hsqrt2_ne]
  rw [hσ3, h2P]
  have hμ : -(B * z * σ) / B ^ 2 = -(z * σ) / B := by field_simp [hB_pos.ne']
  rw [hμ]
  have hμ2 : (-(z * σ) / B) ^ 2 = z ^ 2 * (P / 2) / B ^ 2 := by
    rw [div_pow, neg_sq, mul_pow, hσ2]
  have huμ : B * z * (-(z * σ) / B) / Real.sqrt 2 = -(z ^ 2 * Real.sqrt P / 2) := by
    rw [hσ_eq]; field_simp [hB_pos.ne', hsqrt2_ne]; rw [hsq2_sq]
  rw [hμ2, huμ, hB3]
  have hB_pow2 : B ^ 2 = (P + 2) / 2 := by linarith
  -- Now clear denominators using B^3 = (P+2)^{3/2} / (2√2) and B^2 = (P+2)/2
  have h_lhs : phi z / B * (-(Real.sqrt P) / 2 - Real.sqrt P / 4 * (z ^ 2 * (P / 2) / B ^ 2 + 1 / B ^ 2) +
      -(z ^ 2 * Real.sqrt P / 2)) +
      P * Real.sqrt P / 2 / (3 * ((P + 2) ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2))) * (z ^ 2 - 1) * phi z =
      (phi z * Real.sqrt P / B ^ 3) * (-(B ^ 2) / 2 - (z ^ 2 * P / 8 + 1 / 4) - z ^ 2 * B ^ 2 / 2 + P * (z ^ 2 - 1) / 6) := by
    rw [hB3]
    have hB_eq_div : B ^ 2 / ((P + 2) ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2)) = 1 / B := by
      rw [← hB3]; field_simp [hB_pos.ne']
    have h1 : phi z / B * (-(Real.sqrt P) / 2 - Real.sqrt P / 4 * (z ^ 2 * (P / 2) / B ^ 2 + 1 / B ^ 2) +
        -(z ^ 2 * Real.sqrt P / 2)) =
        (phi z * Real.sqrt P / B ^ 3) * (-(B ^ 2) / 2 - (z ^ 2 * P / 8 + 1 / 4) - z ^ 2 * B ^ 2 / 2) := by
      field_simp [hB_pos.ne']; ring
    have h2 : P * Real.sqrt P / 2 / (3 * ((P + 2) ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2))) * (z ^ 2 - 1) * phi z =
        (phi z * Real.sqrt P / ((P + 2) ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2))) * (P * (z ^ 2 - 1) / 6) := by
      field_simp [hP2_pow_ne, hsqrt2_ne]; ring
    rw [hB3] at h1
    linarith [h1, h2]
  rw [h_lhs, hB3, hB_pow2]
  field_simp [hP2_pow_ne, hsqrt2_ne]
  ring

set_option maxHeartbeats 1600000 in
/-- **Appendix D, Step 3 (sequence form)**:
For any sequence `u_n → u₀`,
`√n * (F_W P n (√P + u_n / √n) - Phi (u_n / B_scale P)) → p_edge P u₀`. -/
lemma edgeworth_F_W_seq (hF : FellerEdgeworthInput) {P : ℝ} (hP : 0 < P)
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (F_W P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) - Phi (u n / B_scale P)))
      atTop (𝓝 (p_edge P u₀)) := by
  set σ : ℝ := Real.sqrt (P / 2)
  set B : ℝ := B_scale P
  have hB_pos : 0 < B := B_scale_pos hP
  have hB_eq : B = Real.sqrt (1 + σ ^ 2) := by
    dsimp only [B, σ]; unfold B_scale; rw [Real.sq_sqrt (by positivity)]
  have hsqrtP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  -- Step 3a: Edgeworth IBP remainder is o(1) after multiplying by √n:
  -- √n * (F_W P n w_n - ∫ hPhi * edgeworthPsi' (n-1)) → 0
  have h_ibp_rem : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (F_W P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) -
        ∫ x, hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x * edgeworthPsi' (n - 1) x))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hEdge := hF.chiSq_edgeworth (η / 2) (by linarith)
    have hw_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt P + u n / Real.sqrt (n : ℝ) := by
      have ht : Tendsto (fun n : ℕ => Real.sqrt P + u n / Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt P)) := by
        simpa using tendsto_const_nhds.add
          (hu.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      exact ht.eventually (Ioi_mem_nhds hsqrtP_pos)
    have hall := (eventually_ge_atTop 2).and (hEdge.and hw_pos)
    rw [Filter.eventually_atTop] at hall
    obtain ⟨N, hN⟩ := hall
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn2, hEn, hwn⟩ := hN n hn
    have hm1 : 1 ≤ n - 1 := by omega
    set w := Real.sqrt P + u n / Real.sqrt (n : ℝ)
    have hFW_eq : F_W P n w = ∫ x, hPhi P n w x * chiSqNormPDF (n - 1) x := by
      rw [integral_mul_chiSqNormPDF hm1]
      unfold F_W hPhi
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hm' : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hs' : 0 < Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hsimp : ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) *
          ((y - ((n - 1 : ℕ) : ℝ)) / Real.sqrt (2 * ((n - 1 : ℕ) : ℝ))) = y := by
        field_simp [hs'.ne']; ring
      rw [hsimp, max_eq_right (le_of_lt hy.out)]
    have ⟨hh'_int, hh_eq, htv⟩ := hPhi_eq_const_add_integral (P := P) hn2 hwn
    have ⟨hΨ'_int, hΨ'_one, hΨ'_cdf⟩ := edgeworthPsi'_props hm1
    have h_ibp := ibp_density_diff_bound
      (integrable_chiSqNormPDF hm1) (integral_chiSqNormPDF_eq_one hm1)
      hΨ'_int hΨ'_one hh'_int hh_eq
      (fun x => by rw [integral_Iic_chiSqNormPDF hm1 x, hΨ'_cdf x]; exact hEn x)
    rw [← hFW_eq] at h_ibp
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hsqn_pos]
    calc
      Real.sqrt (n : ℝ) * |F_W P n w - ∫ x, hPhi P n w x * edgeworthPsi' (n - 1) x|
        ≤ Real.sqrt (n : ℝ) * ((η / 2) / Real.sqrt (n : ℝ) * ∫ x, |hPhiDeriv P n w x|) :=
            mul_le_mul_of_nonneg_left h_ibp (le_of_lt hsqn_pos)
      _ ≤ Real.sqrt (n : ℝ) * ((η / 2) / Real.sqrt (n : ℝ) * 1) := by gcongr
      _ = η / 2 := by field_simp [hsqn_pos.ne']
      _ < η := by linarith
  -- Step 3b: Skewness term: √n * (√2 / (3√(n-1))) * ∫ hPhi(x) (x³ - 3x) φ(x) dx → (√2 σ³ / (3 B³)) (v₀² - 1) φ(v₀)
  have h_skew_lim : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) *
        ∫ x, hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x * (x ^ 3 - 3 * x) * phi x)
      atTop (𝓝 ((Real.sqrt 2 * σ ^ 3 / (3 * B ^ 3)) * ((u₀ / B) ^ 2 - 1) * phi (u₀ / B))) := by
    have hcoef : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))))
        atTop (𝓝 (Real.sqrt 2 / 3)) := by
      have hrat : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
          refine hsub.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
        have hinv := h1.inv₀ one_ne_zero
        rw [inv_one] at hinv
        have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hinv
        rw [Real.sqrt_one] at hsq
        refine hsq.congr' (Filter.Eventually.of_forall fun n => by dsimp only [Function.comp_apply]; rw [inv_div])
      have hmul := hrat.const_mul (Real.sqrt 2 / 3)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hm' : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      rw [Real.sqrt_div (by positivity)]; ring
    have hint_lim : Tendsto (fun n : ℕ =>
        ∫ x, hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x * (x ^ 3 - 3 * x) * phi x)
        atTop (𝓝 (∫ x, Phi (u₀ + σ * x) * (x ^ 3 - 3 * x) * phi x)) := by
      have hdom : Integrable (fun x : ℝ => |x ^ 3 * phi x| + 3 * |x * phi x|) volume :=
        (integrable_pow_mul_phi 3).abs.add (((integrable_pow_mul_phi 1).congr
          (Filter.Eventually.of_forall fun x => by simp)).abs.const_mul 3)
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => |x ^ 3 * phi x| + 3 * |x * phi x|)
        (fun n => (((Phi_continuous.comp (by fun_prop)).mul (by fun_prop)).mul phi_continuous).aestronglyMeasurable)
        hdom (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
      · unfold hPhi
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Phi_nonneg _), abs_of_pos (phi_pos x)]
        have htri : |x ^ 3 - 3 * x| ≤ |x ^ 3| + 3 * |x| := by
          calc |x ^ 3 - 3 * x| ≤ |x ^ 3| + |3 * x| := abs_sub _ _
            _ = |x ^ 3| + 3 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hle1 : Phi ((Real.sqrt P + u n / Real.sqrt (n : ℝ)) *
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
            Real.sqrt ((n : ℝ) * P)) ≤ 1 := Phi_le_one _
        have hphip := le_of_lt (phi_pos x)
        calc Phi ((Real.sqrt P + u n / Real.sqrt (n : ℝ)) *
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
            Real.sqrt ((n : ℝ) * P)) * |x ^ 3 - 3 * x| * phi x
          ≤ 1 * (|x ^ 3| + 3 * |x|) * phi x := by gcongr
          _ = |x ^ 3 * phi x| + 3 * |x * phi x| := by rw [abs_mul, abs_mul, abs_of_pos (phi_pos x)]; ring
      · -- Pointwise convergence hPhi P n (√P + u n / √n) x → Phi (u₀ + σ x)
        have harg : Tendsto (fun n : ℕ =>
            (Real.sqrt P + u n / Real.sqrt (n : ℝ)) *
              Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
            Real.sqrt ((n : ℝ) * P)) atTop (𝓝 (u₀ + σ * x)) := by
          -- Same argument as F_W_limit, with u n → u₀
          have h_ratio : Tendsto (fun n : ℕ =>
              Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
                Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
            have h_inner : Tendsto (fun n : ℕ =>
                (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x) / (n : ℝ)) atTop (𝓝 1) := by
              have h1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
                    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
                  rwa [sub_zero] at h
                refine hsub.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
              have h2 : Tendsto (fun n : ℕ => Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
                  (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
                    Tendsto (fun n : ℕ => Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0))
                  (Filter.Eventually.of_forall fun _ => by positivity) ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                have hle : Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
                  rw [← Real.sqrt_mul (by norm_num)]
                  exact Real.sqrt_le_sqrt (by gcongr; exact_mod_cast Nat.sub_le n 1)
                rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hn')]
                calc Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)
                  ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
                  _ = Real.sqrt 2 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hn')]
              have hsum := h1.add (h2.mul_const x)
              simp only [zero_mul, add_zero] at hsum
              exact hsum.congr fun n => by ring
            have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h_inner
            rw [Real.sqrt_one] at hsq
            refine hsq.congr' ?_
            filter_upwards [eventually_ge_atTop 2, h_inner.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpos_d
            have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hpos : 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x :=
              (div_pos_iff_of_pos_right hn').mp (lt_trans (by norm_num) hpos_d)
            dsimp only [Function.comp_apply]
            rw [max_eq_right (le_of_lt hpos), Real.sqrt_div (le_of_lt hpos)]
          have h_diff : Tendsto (fun n : ℕ =>
              Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
                Real.sqrt (n : ℝ)) atTop (𝓝 (x / Real.sqrt 2)) := by
            -- Reuse the exact algebra from F_W_limit
            have h_num : Tendsto (fun n : ℕ =>
                (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x - 1) / Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt 2 * x)) := by
              have h1 : Tendsto (fun n : ℕ => Real.sqrt (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
                have hrat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                  have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
                      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
                    rwa [sub_zero] at h
                  refine hsub.congr' ?_
                  filter_upwards [eventually_ge_atTop 1] with n hn
                  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                  rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
                have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp (by simpa using hrat.const_mul 2)
                exact h2.congr fun n => by dsimp only [Function.comp_apply]; rw [mul_div_assoc]
              have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
              have hsub := (h1.mul_const x).sub h2
              rw [sub_zero] at hsub
              refine hsub.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              rw [Real.sqrt_div (by positivity)]; ring
            have h_den : Tendsto (fun n : ℕ =>
                Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
                  Real.sqrt (n : ℝ) + 1) atTop (𝓝 2) := by
              have h := h_ratio.add (tendsto_const_nhds (x := (1 : ℝ)))
              rw [show (1 : ℝ) + 1 = 2 by norm_num] at h; exact h
            have hquot := h_num.div h_den (by norm_num)
            have hval : Real.sqrt 2 * x / 2 = x / Real.sqrt 2 := by
              field_simp [hsqrt2_pos.ne']; rw [Real.sq_sqrt (by norm_num)]; ring
            rw [hval] at hquot
            refine hquot.congr' ?_
            filter_upwards [eventually_ge_atTop 2, h_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hr
            have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
            set H := ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x
            have hpos : 0 < H := by
              by_contra hle; push Not at hle
              rw [max_eq_left hle, Real.sqrt_zero, zero_div] at hr; linarith
            dsimp only [Pi.div_apply]
            rw [max_eq_right (le_of_lt hpos)]
            have hH_sub : H - (n : ℝ) = Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x - 1 := by
              dsimp only [H]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
            have hden_pos : 0 < Real.sqrt H + Real.sqrt (n : ℝ) := by positivity
            have hdiff_sq : (Real.sqrt H - Real.sqrt (n : ℝ)) * (Real.sqrt H + Real.sqrt (n : ℝ)) = H - (n : ℝ) := by
              nlinarith [Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (le_of_lt hn')]
            field_simp [hsqn.ne', hden_pos.ne']
            linarith [hH_sub, hdiff_sq]
          have hcomb := (h_diff.const_mul (Real.sqrt P)).add (hu.mul h_ratio)
          have hlim_eq : Real.sqrt P * (x / Real.sqrt 2) + u₀ * 1 = u₀ + σ * x := by
            dsimp only [σ]; rw [Real.sqrt_div (le_of_lt hP)]; ring
          rw [hlim_eq] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [Real.sqrt_mul (le_of_lt hn')]; ring
        exact ((Phi_continuous.continuousAt.tendsto.comp harg).mul_const (x ^ 3 - 3 * x)).mul_const (phi x)
    have hprod := hcoef.mul hint_lim
    rw [integral_Phi_mul_hermite3 σ u₀, ← hB_eq] at hprod
    convert hprod using 1
    ring
  -- Step 3c: Main Gaussian drift term:
  -- √n * (∫ hPhi(x) φ(x) dx - Φ(u_n / B)) → (φ(u₀/B)/B) * (-√P/2 - √P/4 (μ₀² + 1/B²) + u₀ μ₀ / √2)
  have h_main_lim : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * ((∫ x, hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x * phi x) -
        Phi (u n / B)))
      atTop (𝓝 ((phi (u₀ / B) / B) *
        (-(Real.sqrt P) / 2 - (Real.sqrt P) / 4 * ((-(u₀ * σ) / B ^ 2) ^ 2 + 1 / B ^ 2) +
          u₀ * (-(u₀ * σ) / B ^ 2) / Real.sqrt 2))) := by
    have h_target : (phi (u₀ / B) / B) *
        (-(Real.sqrt P) / 2 - (Real.sqrt P) / 4 * ((-(u₀ * σ) / B ^ 2) ^ 2 + 1 / B ^ 2) +
          u₀ * (-(u₀ * σ) / B ^ 2) / Real.sqrt 2) =
        ∫ x : ℝ, phi (u₀ + σ * x) * (-(Real.sqrt P) / 2 + (u₀ / Real.sqrt 2) * x + (-(Real.sqrt P) / 4) * x ^ 2) * phi x := by
      rw [integral_phi_mul_quad_mul_phi σ u₀ (-(Real.sqrt P) / 2) (u₀ / Real.sqrt 2) (-(Real.sqrt P) / 4), ← hB_eq]
      ring
    rw [h_target]
    -- Rewrite LHS as ∫ x, √n * (hPhi - Phi(u n + σ x)) * phi x
    have h_eq_int : ∀ n : ℕ,
        Real.sqrt (n : ℝ) * ((∫ x, hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x * phi x) -
          Phi (u n / B)) =
        ∫ x : ℝ, (Real.sqrt (n : ℝ) * (hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x -
          Phi (u n + σ * x))) * phi x := by
      intro n
      rw [hB_eq, ← integral_Phi_mul_phi σ (u n)]
      have h1 : Integrable (fun x : ℝ => hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x * phi x) volume :=
        integrable_phi.mono' ((Phi_continuous.comp (by fun_prop)).mul phi_continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            unfold hPhi; rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (le_of_lt (phi_pos x)))]
            exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) (Phi_le_one _))
      have h2 : Integrable (fun x : ℝ => Phi (u n + σ * x) * phi x) volume :=
        integrable_phi.mono' ((Phi_continuous.comp (by fun_prop)).mul phi_continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (le_of_lt (phi_pos x)))]
            exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) (Phi_le_one _))
      rw [← integral_sub h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    simp_rw [h_eq_int]
    -- Bound |u n| ≤ M_u eventually
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hu.eventually (Metric.closedBall_mem_nhds u₀ one_pos))
    set M_u : ℝ := |u₀| + 1
    have hMu_bd : ∀ n ≥ N₀, |u n| ≤ M_u := fun n hn => by
      have h1 := hN₀ n hn
      rw [Real.dist_eq] at h1
      have := abs_sub_abs_le_abs_sub (u n) u₀
      dsimp only [M_u]; linarith
    -- Dominated convergence on n ≥ max N₀ 4
    set C_dom : ℝ := 8 * (Real.sqrt P + M_u + 1)
    have hdom : Integrable (fun x : ℝ => C_dom * ((1 + x ^ 2) * phi x)) volume :=
      (integrable_phi.add (integrable_pow_mul_phi 2)).const_mul C_dom |>.congr
        (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
    -- Shift to n + max N₀ 4 so the uniform bound holds for all n
    rw [← tendsto_add_atTop_iff_nat (max N₀ 4)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => C_dom * ((1 + x ^ 2) * phi x))
      (fun k => ((aestronglyMeasurable_const.mul (((Phi_continuous.comp (by fun_prop)).sub
        (Phi_continuous.comp (by fun_prop))).aestronglyMeasurable)).mul phi_continuous.aestronglyMeasurable))
      hdom (fun k => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · set n := k + max N₀ 4
      have hn4 : 4 ≤ n := by omega
      have hnN₀ : N₀ ≤ n := by omega
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
      have hun_bd : |u n| ≤ M_u := hMu_bd n hnN₀
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsqn_pos, abs_of_pos (phi_pos x)]
      set m : ℝ := ((n - 1 : ℕ) : ℝ)
      have hm_eq : m = (n : ℝ) - 1 := by dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hm_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ m := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      set H := m + Real.sqrt (2 * m) * x
      by_cases hH : H < m / 4
      · -- Then √(2m) * (-x) > 3m/4, so |x| ≥ √n / 4, hence √n ≤ 4 |x| ≤ 4 (1 + x²)
        have hx_neg : x < 0 := by
          by_contra hge; push Not at hge
          have : 0 ≤ Real.sqrt (2 * m) * x := by positivity
          linarith
        have h_abs_x : (3 / 4 : ℝ) * m < Real.sqrt (2 * m) * |x| := by
          rw [abs_of_neg hx_neg]; linarith
        have h2m_le : Real.sqrt (2 * m) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsqn_le : Real.sqrt (n : ℝ) ≤ 4 * |x| := by
          have h1 : (9 / 16 : ℝ) * (n : ℝ) ≤ (3 / 4 : ℝ) * m := by linarith
          have h2 : (9 / 16 : ℝ) * (n : ℝ) < Real.sqrt 2 * Real.sqrt (n : ℝ) * |x| := by
            have := mul_le_mul_of_nonneg_right h2m_le (abs_nonneg x)
            linarith
          have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
          have h3 : Real.sqrt 2 * Real.sqrt (n : ℝ) * |x| ≤ 2 * Real.sqrt (n : ℝ) * |x| := by
            nlinarith [hsqn_pos, abs_nonneg x]
          have h4 : (9 / 16 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) < 2 * Real.sqrt (n : ℝ) * |x| := by
            rw [Real.mul_self_sqrt (le_of_lt hn')]; linarith
          nlinarith [hsqn_pos]
        have hdiff1 : |hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x - Phi (u n + σ * x)| ≤ 1 := by
          unfold hPhi
          rw [abs_le]; constructor <;> linarith [Phi_nonneg (u n + σ * x), Phi_le_one (u n + σ * x),
            Phi_nonneg ((Real.sqrt P + u n / Real.sqrt (n : ℝ)) * Real.sqrt (max 0 H) - Real.sqrt ((n : ℝ) * P)),
            Phi_le_one ((Real.sqrt P + u n / Real.sqrt (n : ℝ)) * Real.sqrt (max 0 H) - Real.sqrt ((n : ℝ) * P))]
        have h4x : 4 * |x| ≤ C_dom * (1 + x ^ 2) := by
          have h1 : |x| ≤ 1 + x ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (|x| - 1), sq_abs x]
          have hC4 : (4 : ℝ) ≤ C_dom := by dsimp only [C_dom]; linarith [hsqrtP_pos, abs_nonneg u₀]
          nlinarith [sq_nonneg x]
        have hphip := le_of_lt (phi_pos x)
        calc
          Real.sqrt (n : ℝ) * |hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x - Phi (u n + σ * x)| * phi x
            ≤ Real.sqrt (n : ℝ) * 1 * phi x := by gcongr
          _ ≤ (4 * |x|) * phi x := by nlinarith [phi_pos x]
          _ ≤ (C_dom * (1 + x ^ 2)) * phi x := by gcongr
          _ = C_dom * ((1 + x ^ 2) * phi x) := by ring
      · push Not at hH
        have hH_pos : 0 < H := by linarith
        -- Use 1-Lipschitzness of Phi: |Phi a - Phi b| ≤ |a - b|
        have hPhi_lip : ∀ a b : ℝ, |Phi a - Phi b| ≤ |a - b| := fun a b => by
          have hbound : ∀ t ∈ Set.univ, ‖phi t‖ ≤ (1 : ℝ) := fun t _ => by
            rw [Real.norm_of_nonneg (le_of_lt (phi_pos t))]; unfold phi
            have h1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
            nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
          simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t _ => (hasDerivAt_Phi t).hasDerivWithinAt) hbound (mem_univ b) (mem_univ a)
        have harg_eq : (Real.sqrt P + u n / Real.sqrt (n : ℝ)) * Real.sqrt (max 0 H) - Real.sqrt ((n : ℝ) * P) -
            (u n + σ * x) =
            Real.sqrt P * (Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2) +
            u n * (Real.sqrt H / Real.sqrt (n : ℝ) - 1) := by
          rw [max_eq_right (le_of_lt hH_pos), Real.sqrt_mul (le_of_lt hn')]
          dsimp only [σ]; rw [Real.sqrt_div (le_of_lt hP)]; ring
        -- Bound |√H - √n| ≤ 2 |x| + 1
        have hH_sub : H - (n : ℝ) = Real.sqrt (2 * m) * x - 1 := by dsimp only [H]; linarith
        have hden_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt H + Real.sqrt (n : ℝ) := by linarith [Real.sqrt_nonneg H]
        have hsq_diff : Real.sqrt H - Real.sqrt (n : ℝ) = (H - (n : ℝ)) / (Real.sqrt H + Real.sqrt (n : ℝ)) := by
          have hpos_d : 0 < Real.sqrt H + Real.sqrt (n : ℝ) := by positivity
          rw [eq_div_iff hpos_d.ne']
          nlinarith [Real.sq_sqrt (le_of_lt hH_pos), Real.sq_sqrt (le_of_lt hn')]
        have h2m_le : Real.sqrt (2 * m) ≤ 2 * Real.sqrt (n : ℝ) := by
          calc Real.sqrt (2 * m) ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt 2 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
            _ ≤ 2 * Real.sqrt (n : ℝ) := by gcongr; rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have habs_diff : |Real.sqrt H - Real.sqrt (n : ℝ)| ≤ 2 * |x| + 1 := by
          rw [hsq_diff, hH_sub, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt H + Real.sqrt (n : ℝ))]
          have h1 : |Real.sqrt (2 * m) * x - 1| ≤ 2 * Real.sqrt (n : ℝ) * |x| + 1 := by
            calc |Real.sqrt (2 * m) * x - 1| ≤ |Real.sqrt (2 * m) * x| + 1 := by simpa [abs_one] using abs_sub (Real.sqrt (2 * m) * x) 1
              _ = Real.sqrt (2 * m) * |x| + 1 := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              _ ≤ 2 * Real.sqrt (n : ℝ) * |x| + 1 := by gcongr
          have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
          rw [div_le_iff₀ (by positivity)]
          nlinarith [hden_ge, abs_nonneg x]
        -- Bound √n * |√H / √n - 1| = |√H - √n| ≤ 2 |x| + 1
        have h_term2 : Real.sqrt (n : ℝ) * |u n * (Real.sqrt H / Real.sqrt (n : ℝ) - 1)| ≤ M_u * (2 * |x| + 1) := by
          have hmul_eq : Real.sqrt (n : ℝ) * |Real.sqrt H / Real.sqrt (n : ℝ) - 1| = |Real.sqrt H - Real.sqrt (n : ℝ)| := by
            calc Real.sqrt (n : ℝ) * |Real.sqrt H / Real.sqrt (n : ℝ) - 1|
              = |Real.sqrt (n : ℝ)| * |Real.sqrt H / Real.sqrt (n : ℝ) - 1| := by rw [abs_of_pos hsqn_pos]
              _ = |Real.sqrt (n : ℝ) * (Real.sqrt H / Real.sqrt (n : ℝ) - 1)| := (abs_mul _ _).symm
              _ = |Real.sqrt H - Real.sqrt (n : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hsqn_pos.ne', mul_one]
          rw [abs_mul, show Real.sqrt (n : ℝ) * (|u n| * |Real.sqrt H / Real.sqrt (n : ℝ) - 1|) =
              |u n| * (Real.sqrt (n : ℝ) * |Real.sqrt H / Real.sqrt (n : ℝ) - 1|) by ring, hmul_eq]
          exact mul_le_mul hun_bd habs_diff (abs_nonneg _) (by positivity)
        -- Bound √n * |√H - √n - x / √2| ≤ 1 + |x| * (2 |x| + 3)
        have h_term1 : Real.sqrt (n : ℝ) * |Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2| ≤
            1 + |x| * (2 * |x| + 3) := by
          have hrew : Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2 =
              -1 / (Real.sqrt H + Real.sqrt (n : ℝ)) +
              x * ((2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)) /
                (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)))) := by
            rw [hsq_diff, hH_sub, Real.sqrt_mul (by norm_num)]
            have hd_ne : Real.sqrt H + Real.sqrt (n : ℝ) ≠ 0 := by positivity
            field_simp [hsqrt2_pos.ne', hd_ne]
            have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            linear_combination (Real.sqrt m * x) * h2s
          rw [hrew]
          have h1 : Real.sqrt (n : ℝ) * |-1 / (Real.sqrt H + Real.sqrt (n : ℝ))| ≤ 1 := by
            rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < Real.sqrt H + Real.sqrt (n : ℝ)),
              mul_one_div, div_le_one (by positivity)]
            exact hden_ge
          have h_m_n : |Real.sqrt m - Real.sqrt (n : ℝ)| ≤ 1 := by
            have hpos_d : 0 < Real.sqrt m + Real.sqrt (n : ℝ) := by positivity
            have hdiff : Real.sqrt m - Real.sqrt (n : ℝ) = -1 / (Real.sqrt m + Real.sqrt (n : ℝ)) := by
              rw [eq_div_iff hpos_d.ne']
              nlinarith [Real.sq_sqrt (by linarith : 0 ≤ m), Real.sq_sqrt (le_of_lt hn'), hm_eq]
            rw [hdiff, abs_div, abs_neg, abs_one, abs_of_pos hpos_d, div_le_one hpos_d]
            have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
            linarith [Real.sqrt_nonneg m]
          have hnum : |2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)| ≤ 2 * |x| + 3 := by
            have heq : 2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ) =
                2 * (Real.sqrt m - Real.sqrt (n : ℝ)) - (Real.sqrt H - Real.sqrt (n : ℝ)) := by ring
            rw [heq]
            calc |2 * (Real.sqrt m - Real.sqrt (n : ℝ)) - (Real.sqrt H - Real.sqrt (n : ℝ))|
              ≤ |2 * (Real.sqrt m - Real.sqrt (n : ℝ))| + |Real.sqrt H - Real.sqrt (n : ℝ)| := abs_sub _ _
              _ = 2 * |Real.sqrt m - Real.sqrt (n : ℝ)| + |Real.sqrt H - Real.sqrt (n : ℝ)| := by
                  rw [abs_mul, abs_of_pos two_pos]
              _ ≤ 2 * 1 + (2 * |x| + 1) := by linarith [h_m_n, habs_diff]
              _ = 2 * |x| + 3 := by ring
          have h2 : Real.sqrt (n : ℝ) * |x * ((2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)) /
              (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ))))| ≤ |x| * (2 * |x| + 3) := by
            rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)))]
            have hden2 : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)) := by
              have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
              nlinarith [hden_ge]
            have hrat_le : Real.sqrt (n : ℝ) / (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ))) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact hden2
            calc
              Real.sqrt (n : ℝ) * (|x| * (|2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)| /
                  (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)))))
                = (Real.sqrt (n : ℝ) / (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)))) *
                    (|x| * |2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)|) := by ring
              _ ≤ 1 * (|x| * (2 * |x| + 3)) := by
                  gcongr
              _ = |x| * (2 * |x| + 3) := one_mul _
          have htri := abs_add_le (-1 / (Real.sqrt H + Real.sqrt (n : ℝ)))
            (x * ((2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)) /
              (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)))))
          nlinarith [h1, h2, htri, hsqn_pos]
        -- Combine h_term1 and h_term2 via 1-Lipschitzness of Phi
        have h_lip_bd : Real.sqrt (n : ℝ) * |hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x - Phi (u n + σ * x)| ≤
            Real.sqrt P * (1 + |x| * (2 * |x| + 3)) + M_u * (2 * |x| + 1) := by
          unfold hPhi
          have h1 := hPhi_lip ((Real.sqrt P + u n / Real.sqrt (n : ℝ)) * Real.sqrt (max 0 H) - Real.sqrt ((n : ℝ) * P))
            (u n + σ * x)
          rw [harg_eq] at h1
          have h2 : |Real.sqrt P * (Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2) +
              u n * (Real.sqrt H / Real.sqrt (n : ℝ) - 1)| ≤
              Real.sqrt P * |Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2| +
              |u n * (Real.sqrt H / Real.sqrt (n : ℝ) - 1)| := by
            calc
              _ ≤ |Real.sqrt P * (Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2)| +
                    |u n * (Real.sqrt H / Real.sqrt (n : ℝ) - 1)| := abs_add_le _ _
              _ = Real.sqrt P * |Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2| +
                    |u n * (Real.sqrt H / Real.sqrt (n : ℝ) - 1)| := by
                  rw [abs_mul, abs_of_pos hsqrtP_pos]
          nlinarith [h1, h2, h_term1, h_term2, hsqn_pos, hsqrtP_pos]
        have hx_le : |x| ≤ 1 + x ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (|x| - 1), sq_abs x]
        have hsq_abs : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
        have h5 : 1 + |x| * (2 * |x| + 3) ≤ 5 * (1 + x ^ 2) := by
          calc 1 + |x| * (2 * |x| + 3) = 1 + 2 * (|x| * |x|) + 3 * |x| := by ring
            _ = 1 + 2 * x ^ 2 + 3 * |x| := by rw [hsq_abs]
            _ ≤ 1 + 2 * x ^ 2 + 3 * (1 + x ^ 2) := by linarith [hx_le]
            _ ≤ 5 * (1 + x ^ 2) := by linarith [sq_nonneg x]
        have h3 : 2 * |x| + 1 ≤ 3 * (1 + x ^ 2) := by linarith [hx_le, sq_nonneg x]
        have hMu_nn : 0 ≤ M_u := by dsimp only [M_u]; positivity
        have htot : Real.sqrt P * (1 + |x| * (2 * |x| + 3)) + M_u * (2 * |x| + 1) ≤ C_dom * (1 + x ^ 2) := by
          dsimp only [C_dom]
          have ha := mul_le_mul_of_nonneg_left h5 (le_of_lt hsqrtP_pos)
          have hb := mul_le_mul_of_nonneg_left h3 hMu_nn
          have hc : 0 ≤ (1 + x ^ 2) := by positivity
          have hd : 0 ≤ 3 * Real.sqrt P * (1 + x ^ 2) := by positivity
          have he : 0 ≤ 5 * M_u * (1 + x ^ 2) := by positivity
          linarith
        calc
          Real.sqrt (n : ℝ) * |hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x - Phi (u n + σ * x)| * phi x
            ≤ (C_dom * (1 + x ^ 2)) * phi x := by
                have := h_lip_bd.trans htot
                exact mul_le_mul_of_nonneg_right this (le_of_lt (phi_pos x))
          _ = C_dom * ((1 + x ^ 2) * phi x) := by ring
    · -- Pointwise limit as k → ∞ for fixed x
      suffices h_pt : Tendsto (fun n : ℕ =>
          Real.sqrt (n : ℝ) * (hPhi P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) x - Phi (u n + σ * x)) * phi x)
          atTop (𝓝 (phi (u₀ + σ * x) * (-(Real.sqrt P) / 2 + u₀ / Real.sqrt 2 * x + -(Real.sqrt P) / 4 * x ^ 2) * phi x)) by
        exact h_pt.comp (tendsto_add_atTop_nat (max N₀ 4))
      -- Helper limits for √H_n / √n → 1 and √H_n - √n → x / √2
      have h_ratio : Tendsto (fun n : ℕ =>
          Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
            Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
        have h_inner : Tendsto (fun n : ℕ =>
            (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x) / (n : ℝ)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
              have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
              rwa [sub_zero] at h
            refine hsub.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
          have h2 : Tendsto (fun n : ℕ => Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
                Tendsto (fun n : ℕ => Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0))
              (Filter.Eventually.of_forall fun _ => by positivity) ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hle : Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
              rw [← Real.sqrt_mul (by norm_num)]
              exact Real.sqrt_le_sqrt (by gcongr; exact_mod_cast Nat.sub_le n 1)
            rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hn')]
            calc Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)
              ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
              _ = Real.sqrt 2 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hn')]
          have hsum := h1.add (h2.mul_const x)
          simp only [zero_mul, add_zero] at hsum
          exact hsum.congr fun n => by ring
        have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h_inner
        rw [Real.sqrt_one] at hsq
        refine hsq.congr' ?_
        filter_upwards [eventually_ge_atTop 2, h_inner.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpos_d
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hpos : 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x :=
          (div_pos_iff_of_pos_right hn').mp (lt_trans (by norm_num) hpos_d)
        dsimp only [Function.comp_apply]
        rw [max_eq_right (le_of_lt hpos), Real.sqrt_div (le_of_lt hpos)]
      have h_diff : Tendsto (fun n : ℕ =>
          Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
            Real.sqrt (n : ℝ)) atTop (𝓝 (x / Real.sqrt 2)) := by
        have h_num : Tendsto (fun n : ℕ =>
            (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x - 1) / Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt 2 * x)) := by
          have h1 : Tendsto (fun n : ℕ => Real.sqrt (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
            have hrat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
              have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
                  ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
                rwa [sub_zero] at h
              refine hsub.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
              rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
            have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp (by simpa using hrat.const_mul 2)
            exact h2.congr fun n => by dsimp only [Function.comp_apply]; rw [mul_div_assoc]
          have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          have hsub := (h1.mul_const x).sub h2
          rw [sub_zero] at hsub
          refine hsub.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [Real.sqrt_div (by positivity)]; ring
        have h_den : Tendsto (fun n : ℕ =>
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
              Real.sqrt (n : ℝ) + 1) atTop (𝓝 2) := by
          have h := h_ratio.add (tendsto_const_nhds (x := (1 : ℝ)))
          rw [show (1 : ℝ) + 1 = 2 by norm_num] at h; exact h
        have hquot := h_num.div h_den (by norm_num)
        have hval : Real.sqrt 2 * x / 2 = x / Real.sqrt 2 := by
          field_simp [hsqrt2_pos.ne']; rw [Real.sq_sqrt (by norm_num)]; ring
        rw [hval] at hquot
        refine hquot.congr' ?_
        filter_upwards [eventually_ge_atTop 2, h_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hr
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        set H := ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x
        have hpos : 0 < H := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle, Real.sqrt_zero, zero_div] at hr; linarith
        dsimp only [Pi.div_apply]
        rw [max_eq_right (le_of_lt hpos)]
        have hH_sub : H - (n : ℝ) = Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x - 1 := by
          dsimp only [H]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
        have hden_pos : 0 < Real.sqrt H + Real.sqrt (n : ℝ) := by positivity
        have hdiff_sq : (Real.sqrt H - Real.sqrt (n : ℝ)) * (Real.sqrt H + Real.sqrt (n : ℝ)) = H - (n : ℝ) := by
          linear_combination Real.sq_sqrt (le_of_lt hpos) - Real.sq_sqrt (le_of_lt hn')
        field_simp [hsqn.ne', hden_pos.ne']
        linarith [hH_sub, hdiff_sq]
      -- Limit of √n * (a n - b n)
      set a : ℕ → ℝ := fun n => (Real.sqrt P + u n / Real.sqrt (n : ℝ)) *
          Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
          Real.sqrt ((n : ℝ) * P)
      set b : ℕ → ℝ := fun n => u n + σ * x
      set D : ℝ := -(Real.sqrt P) / 2 + u₀ / Real.sqrt 2 * x + -(Real.sqrt P) / 4 * x ^ 2
      have h_mn_zero : Tendsto (fun n : ℕ => Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        have hle : ∀ᶠ n : ℕ in atTop, -(1 / Real.sqrt (n : ℝ)) ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) ∧
            Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) ≤ 0 := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hm' : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hpos_d : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by positivity
          have hdiff : Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) =
              -1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) := by
            rw [eq_div_iff hpos_d.ne']
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
            nlinarith [Real.sq_sqrt hm', Real.sq_sqrt (le_of_lt hn'), hcast]
          rw [hdiff]
          refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hpos_d)⟩
          rw [neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn') (by linarith [Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)])
        have hneg : Tendsto (fun n : ℕ => -(1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
            Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)).neg
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds
          (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
      have h_ab_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (a n - b n)) atTop (𝓝 D) := by
        have h_den : Tendsto (fun n : ℕ =>
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
              Real.sqrt (n : ℝ) + 1) atTop (𝓝 2) := by
          have h := h_ratio.add (tendsto_const_nhds (x := (1 : ℝ)))
          rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
        have h_p1 : Tendsto (fun n : ℕ =>
            -(1 : ℝ) / (Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
              Real.sqrt (n : ℝ) + 1)) atTop (𝓝 (-(1 / 2 : ℝ))) := by
          have h := (tendsto_const_nhds (x := (-1 : ℝ))).div h_den (by norm_num)
          rwa [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num] at h
        have h_p2 : Tendsto (fun n : ℕ =>
            x * ((2 * (Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) -
              (Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) - Real.sqrt (n : ℝ))) /
              (Real.sqrt 2 * (Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
                Real.sqrt (n : ℝ) + 1)))) atTop (𝓝 (-(1 / 4 : ℝ) * x ^ 2)) := by
          have hnum := (h_mn_zero.const_mul 2).sub h_diff
          rw [mul_zero, zero_sub] at hnum
          have hden2 := h_den.const_mul (Real.sqrt 2)
          have hq := (hnum.div hden2 (by positivity)).const_mul x
          convert hq using 1
          field_simp [hsqrt2_pos.ne']
          rw [Real.sq_sqrt (by norm_num)]; ring
        have h_t1 := (h_p1.add h_p2).const_mul (Real.sqrt P)
        have h_t2 := hu.mul h_diff
        have h_tot := h_t1.add h_t2
        have hD_eq : Real.sqrt P * (-(1 / 2 : ℝ) + -(1 / 4 : ℝ) * x ^ 2) + u₀ * (x / Real.sqrt 2) = D := by
          dsimp only [D]; ring
        rw [hD_eq] at h_tot
        refine h_tot.congr' ?_
        filter_upwards [eventually_ge_atTop 2, h_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hr
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        set m : ℝ := ((n - 1 : ℕ) : ℝ)
        set H := m + Real.sqrt (2 * m) * x
        have hpos : 0 < H := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle, Real.sqrt_zero, zero_div] at hr; linarith
        dsimp only [a, b, σ]
        rw [max_eq_right (le_of_lt hpos), Real.sqrt_mul (le_of_lt hn'), Real.sqrt_div (le_of_lt hP)]
        have hH_sub : H - (n : ℝ) = Real.sqrt (2 * m) * x - 1 := by
          dsimp only [H, m]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
        have hden_pos : 0 < Real.sqrt H + Real.sqrt (n : ℝ) := by positivity
        have hsq_diff : Real.sqrt H - Real.sqrt (n : ℝ) = (H - (n : ℝ)) / (Real.sqrt H + Real.sqrt (n : ℝ)) := by
          rw [eq_div_iff hden_pos.ne']
          nlinarith [Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (le_of_lt hn')]
        have hrew : Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2 =
            -1 / (Real.sqrt H + Real.sqrt (n : ℝ)) +
            x * ((2 * Real.sqrt m - Real.sqrt H - Real.sqrt (n : ℝ)) /
              (Real.sqrt 2 * (Real.sqrt H + Real.sqrt (n : ℝ)))) := by
          rw [hsq_diff, hH_sub, Real.sqrt_mul (by norm_num)]
          field_simp [hsqrt2_pos.ne', hden_pos.ne']
          have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          linear_combination (Real.sqrt m * x) * h2s
        have hstep : Real.sqrt (n : ℝ) *
            ((Real.sqrt P + u n / Real.sqrt (n : ℝ)) * Real.sqrt H - Real.sqrt (n : ℝ) * Real.sqrt P -
              (u n + Real.sqrt P / Real.sqrt 2 * x)) =
            Real.sqrt P * (Real.sqrt (n : ℝ) * (Real.sqrt H - Real.sqrt (n : ℝ) - x / Real.sqrt 2)) +
            u n * (Real.sqrt H - Real.sqrt (n : ℝ)) := by
          field_simp [hsqn.ne']; ring
        rw [hstep, hrew]
        have hd_rat : Real.sqrt H / Real.sqrt (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hsqn.ne', hden_pos.ne', hsqrt2_pos.ne', hd_rat]
        ring
      -- Apply MVT on Phi to get √n * (Phi (a n) - Phi (b n)) → phi (u₀ + σ x) * D
      have hb_lim : Tendsto b atTop (𝓝 (u₀ + σ * x)) := hu.add tendsto_const_nhds
      have ha_lim : Tendsto a atTop (𝓝 (u₀ + σ * x)) := by
        have hdiff0 : Tendsto (fun n : ℕ => a n - b n) atTop (𝓝 0) := by
          have h := h_ab_lim.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          refine h.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
          dsimp only [Function.comp_apply]
          field_simp [hsqn.ne']
        simpa using (hdiff0.add hb_lim).congr fun n => by ring
      have hPhi_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Phi (a n) - Phi (b n)))
          atTop (𝓝 (phi (u₀ + σ * x) * D)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        set L := u₀ + σ * x
        set M_D := |D| + 1
        have hMD_pos : 0 < M_D := by positivity
        have hphi_cont := Metric.continuousAt_iff.mp (phi_continuous.continuousAt (x := L))
          (η / (2 * M_D)) (by positivity)
        obtain ⟨δ, hδ_pos, hδ⟩ := hphi_cont
        have ha_ev := ha_lim.eventually (Metric.ball_mem_nhds L hδ_pos)
        have hb_ev := hb_lim.eventually (Metric.ball_mem_nhds L hδ_pos)
        have hab_ev := h_ab_lim.eventually (Metric.ball_mem_nhds D
          (lt_min one_pos (show 0 < η / (2 * (phi L + 1)) by have := phi_pos L; positivity)))
        have hall := (eventually_ge_atTop 1).and (ha_ev.and (hb_ev.and hab_ev))
        rw [Filter.eventually_atTop] at hall
        obtain ⟨N, hN⟩ := hall
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨hn1, han, hbn, habn⟩ := hN n hn
        have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
        -- MVT on g(t) = Phi(t) - phi(L) * t on Metric.ball L δ
        have h_mvt : |(Phi (a n) - Phi (b n)) - phi L * (a n - b n)| ≤ (η / (2 * M_D)) * |a n - b n| := by
          have hbound : ∀ t ∈ Metric.ball L δ, ‖phi t - phi L‖ ≤ η / (2 * M_D) := fun t ht => by
            rw [Real.norm_eq_abs]; exact le_of_lt (by simpa [Real.dist_eq] using hδ ht)
          have hm := (convex_ball L δ).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun t => Phi t - phi L * t) (f' := fun t => phi t - phi L)
            (fun t _ => ((hasDerivAt_Phi t).sub (by simpa using (hasDerivAt_id' t).const_mul (phi L))).hasDerivWithinAt)
            hbound hbn han
          have h_eq : |(Phi (a n) - Phi (b n)) - phi L * (a n - b n)| =
              ‖Phi (a n) - phi L * a n - (Phi (b n) - phi L * b n)‖ := by
            rw [Real.norm_eq_abs]; congr 1; ring
          have h_rhs : (η / (2 * M_D)) * ‖a n - b n‖ = (η / (2 * M_D)) * |a n - b n| := by
            rw [Real.norm_eq_abs]
          rw [h_eq, ← h_rhs]
          exact hm
        have hab_dist : |Real.sqrt (n : ℝ) * (a n - b n) - D| < min 1 (η / (2 * (phi L + 1))) :=
          Real.dist_eq _ _ ▸ habn
        have hab_bd : |Real.sqrt (n : ℝ) * (a n - b n)| ≤ M_D := by
          have := abs_sub_abs_le_abs_sub (Real.sqrt (n : ℝ) * (a n - b n)) D
          dsimp only [M_D]; linarith [(lt_min_iff.mp hab_dist).1]
        have h1 : |Real.sqrt (n : ℝ) * (Phi (a n) - Phi (b n)) - phi L * (Real.sqrt (n : ℝ) * (a n - b n))| ≤ η / 2 := by
          have heq : Real.sqrt (n : ℝ) * (Phi (a n) - Phi (b n)) - phi L * (Real.sqrt (n : ℝ) * (a n - b n)) =
              Real.sqrt (n : ℝ) * ((Phi (a n) - Phi (b n)) - phi L * (a n - b n)) := by ring
          rw [heq, abs_mul, abs_of_pos hsqn]
          calc
            Real.sqrt (n : ℝ) * |(Phi (a n) - Phi (b n)) - phi L * (a n - b n)|
              ≤ Real.sqrt (n : ℝ) * ((η / (2 * M_D)) * |a n - b n|) :=
                  mul_le_mul_of_nonneg_left h_mvt (le_of_lt hsqn)
            _ = (η / (2 * M_D)) * |Real.sqrt (n : ℝ) * (a n - b n)| := by
                  rw [abs_mul, abs_of_pos hsqn]; ring
            _ ≤ (η / (2 * M_D)) * M_D := mul_le_mul_of_nonneg_left hab_bd (by positivity)
            _ = η / 2 := by field_simp [hMD_pos.ne']
        have h2 : |phi L * (Real.sqrt (n : ℝ) * (a n - b n)) - phi L * D| < η / 2 := by
          rw [← mul_sub, abs_mul, abs_of_pos (phi_pos L)]
          have hlt2 := (lt_min_iff.mp hab_dist).2
          have hpos_rhs : 0 ≤ η / (2 * (phi L + 1)) := by have := phi_pos L; positivity
          calc
            phi L * |Real.sqrt (n : ℝ) * (a n - b n) - D|
              < phi L * (η / (2 * (phi L + 1))) := mul_lt_mul_of_pos_left hlt2 (phi_pos L)
            _ ≤ (phi L + 1) * (η / (2 * (phi L + 1))) := by gcongr; linarith
            _ = η / 2 := by field_simp [(by linarith [phi_pos L] : phi L + 1 ≠ 0)]
        rw [Real.dist_eq]
        have hsplit : Real.sqrt (n : ℝ) * (Phi (a n) - Phi (b n)) - phi L * D =
            (Real.sqrt (n : ℝ) * (Phi (a n) - Phi (b n)) - phi L * (Real.sqrt (n : ℝ) * (a n - b n))) +
            (phi L * (Real.sqrt (n : ℝ) * (a n - b n)) - phi L * D) := by ring
        rw [hsplit]
        have htri := abs_add_le
          (Real.sqrt (n : ℝ) * (Phi (a n) - Phi (b n)) - phi L * (Real.sqrt (n : ℝ) * (a n - b n)))
          (phi L * (Real.sqrt (n : ℝ) * (a n - b n)) - phi L * D)
        linarith
      exact hPhi_lim.mul_const (phi x)
  -- Combine Step 3a, 3b, 3c!
  have h_sum := (h_ibp_rem.add h_main_lim).add h_skew_lim
  rw [zero_add] at h_sum
  have h_lim_eq : (phi (u₀ / B) / B) *
      (-(Real.sqrt P) / 2 - Real.sqrt P / 4 * ((-(u₀ * σ) / B ^ 2) ^ 2 + 1 / B ^ 2) +
        u₀ * (-(u₀ * σ) / B ^ 2) / Real.sqrt 2) +
      Real.sqrt 2 * σ ^ 3 / (3 * B ^ 3) * ((u₀ / B) ^ 2 - 1) * phi (u₀ / B) = p_edge P u₀ := by
    unfold p_edge; rfl
  rw [h_lim_eq] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hm1 : 1 ≤ n - 1 := by omega
  set w := Real.sqrt P + u n / Real.sqrt (n : ℝ)
  have h1 : Integrable (fun x : ℝ => hPhi P n w x * phi x) volume :=
    integrable_phi.mono' ((Phi_continuous.comp (by fun_prop)).mul phi_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        unfold hPhi; rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (le_of_lt (phi_pos x)))]
        exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) (Phi_le_one _))
  have h2 : Integrable (fun x : ℝ => hPhi P n w x * (x ^ 3 - 3 * x) * phi x) volume := by
    have hdom : Integrable (fun x : ℝ => |x ^ 3 * phi x| + 3 * |x * phi x|) volume :=
      (integrable_pow_mul_phi 3).abs.add (((integrable_pow_mul_phi 1).congr
        (Filter.Eventually.of_forall fun x => by simp)).abs.const_mul 3)
    refine hdom.mono' (((Phi_continuous.comp (by fun_prop)).mul (by fun_prop)).mul phi_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    unfold hPhi
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Phi_nonneg _), abs_of_pos (phi_pos x)]
    have htri : |x ^ 3 - 3 * x| ≤ |x ^ 3| + 3 * |x| := by
      calc |x ^ 3 - 3 * x| ≤ |x ^ 3| + |3 * x| := abs_sub _ _
        _ = |x ^ 3| + 3 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hle1 := Phi_le_one (w * Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
      Real.sqrt ((n : ℝ) * P))
    have hphip := le_of_lt (phi_pos x)
    calc Phi (w * Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
        Real.sqrt ((n : ℝ) * P)) * |x ^ 3 - 3 * x| * phi x
      ≤ 1 * (|x ^ 3| + 3 * |x|) * phi x := by gcongr
      _ = |x ^ 3 * phi x| + 3 * |x * phi x| := by rw [abs_mul, abs_mul, abs_of_pos (phi_pos x)]; ring
  have hsplit : ∫ x, hPhi P n w x * edgeworthPsi' (n - 1) x =
      (∫ x, hPhi P n w x * phi x) +
      (Real.sqrt 2 / (3 * Real.sqrt ((n - 1 : ℕ) : ℝ))) * ∫ x, hPhi P n w x * (x ^ 3 - 3 * x) * phi x := by
    rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold edgeworthPsi'; ring
  rw [hsplit]; ring

/-! ### 2. Reusable Second-Order Taylor Remainder and Step 4 (`w_n`, `q_n` Second-Order Expansion) -/

/-- Second-order Taylor remainder: if `g` is `C²` near `x₀` with `g'`, `g''` and `g''` continuous at `x₀`,
and `t_n → x₀` with `s_n * (t_n - x₀)` bounded, then
`s_n^2 * (g (t_n) - g x₀ - g' x₀ * (t_n - x₀) - (g'' x₀ / 2) * (t_n - x₀)^2) → 0`. -/
lemma taylor2_tendsto_zero {g g' g'' : ℝ → ℝ} {x₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hg' : ∀ t ∈ Metric.ball x₀ δ₀, HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Metric.ball x₀ δ₀, HasDerivAt g' (g'' t) t)
    (hg''_cont : ContinuousAt g'' x₀)
    {t : ℕ → ℝ} {s : ℕ → ℝ} {L : ℝ}
    (ht : Tendsto t atTop (𝓝 x₀))
    (hs : Tendsto (fun n => s n * (t n - x₀)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ =>
      (s n) ^ 2 * (g (t n) - g x₀ - g' x₀ * (t n - x₀) - (g'' x₀ / 2) * (t n - x₀) ^ 2))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set M_L : ℝ := (|L| + 1) ^ 2
  have hML_pos : 0 < M_L := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg''_cont (η / (2 * M_L)) (by positivity)
  set δ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀ hδ₁_pos
  have ht_ev := ht.eventually (Metric.ball_mem_nhds x₀ hδ_pos)
  have hs_ev := hs.eventually (Metric.ball_mem_nhds L one_pos)
  have hall := ht_ev.and hs_ev
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨htn, hsn⟩ := hN n hn
  have hball_sub : Metric.ball x₀ δ ⊆ Metric.ball x₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hball_sub1 : Metric.ball x₀ δ ⊆ Metric.ball x₀ δ₁ := Metric.ball_subset_ball (min_le_right _ _)
  -- Step 1: for all u in segment [x₀, t n], |g' u - g' x₀ - g'' x₀ * (u - x₀)| ≤ (η / (2 M_L)) * |u - x₀|
  have h_deriv_bd : ∀ u ∈ Metric.ball x₀ δ,
      |g' u - g' x₀ - g'' x₀ * (u - x₀)| ≤ (η / (2 * M_L)) * |u - x₀| := by
    intro u hu
    have hbd : ∀ v ∈ Metric.ball x₀ δ, ‖g'' v - g'' x₀‖ ≤ η / (2 * M_L) := fun v hv => by
      rw [Real.norm_eq_abs]; exact le_of_lt (by simpa [Real.dist_eq] using hδ₁ (hball_sub1 hv))
    have hm := (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => g' v - g'' x₀ * v) (f' := fun v => g'' v - g'' x₀)
      (fun v hv => ((hg'' v (hball_sub hv)).sub (by simpa using (hasDerivAt_id' v).const_mul (g'' x₀))).hasDerivWithinAt)
      hbd (Metric.mem_ball_self hδ_pos) hu
    simpa [Real.norm_eq_abs, show g' u - g'' x₀ * u - (g' x₀ - g'' x₀ * x₀) =
      g' u - g' x₀ - g'' x₀ * (u - x₀) by ring] using hm
  -- Step 2: on the closed ball around x₀ of radius |t n - x₀| (inside ball x₀ δ),
  -- |f' u| ≤ (η / (2 M_L)) * |t n - x₀| where f(u) = g u - g x₀ - g' x₀ * (u - x₀) - (g'' x₀ / 2) * (u - x₀)^2
  set r := |t n - x₀|
  have hr_lt : r < δ := by simpa [r, Real.dist_eq] using htn
  have h_cb_sub : Metric.closedBall x₀ r ⊆ Metric.ball x₀ δ :=
    Metric.closedBall_subset_ball hr_lt
  have h_f_bd : |g (t n) - g x₀ - g' x₀ * (t n - x₀) - (g'' x₀ / 2) * (t n - x₀) ^ 2| ≤
      (η / (2 * M_L)) * r ^ 2 := by
    have hf_deriv : ∀ u ∈ Metric.closedBall x₀ r,
        HasDerivWithinAt (fun v => g v - g x₀ - g' x₀ * (v - x₀) - (g'' x₀ / 2) * (v - x₀) ^ 2)
          (g' u - g' x₀ - g'' x₀ * (u - x₀)) (Metric.closedBall x₀ r) u := by
      intro u hu
      have h1 := hg' u (hball_sub (h_cb_sub hu))
      have h2 : HasDerivAt (fun v => g' x₀ * (v - x₀)) (g' x₀) u := by
        simpa using ((hasDerivAt_id' u).sub_const x₀).const_mul (g' x₀)
      have h3 : HasDerivAt (fun v => (g'' x₀ / 2) * (v - x₀) ^ 2) (g'' x₀ * (u - x₀)) u := by
        have h := (((hasDerivAt_id' u).sub_const x₀).pow 2).const_mul (g'' x₀ / 2)
        convert h using 1; ring
      exact (((h1.sub_const (g x₀)).sub h2).sub h3).hasDerivWithinAt
    have hbd2 : ∀ u ∈ Metric.closedBall x₀ r,
        ‖g' u - g' x₀ - g'' x₀ * (u - x₀)‖ ≤ (η / (2 * M_L)) * r := fun u hu => by
      rw [Real.norm_eq_abs]
      have hu_r : |u - x₀| ≤ r := by simpa [Real.dist_eq] using hu
      exact (h_deriv_bd u (h_cb_sub hu)).trans (mul_le_mul_of_nonneg_left hu_r (by positivity))
    have hm := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      hf_deriv hbd2 (Metric.mem_closedBall_self (abs_nonneg _))
      (show t n ∈ Metric.closedBall x₀ r by simp [r, Real.dist_eq])
    simpa [r, Real.norm_eq_abs, sq, mul_assoc] using hm
  have hsn_bd : |s n * (t n - x₀)| ≤ |L| + 1 := by
    have h1 : |s n * (t n - x₀) - L| < 1 := by simpa [Real.dist_eq] using hsn
    have h2 := abs_sub_abs_le_abs_sub (s n * (t n - x₀)) L
    linarith
  have hsq_bd : (s n) ^ 2 * r ^ 2 ≤ M_L := by
    have heq : (s n) ^ 2 * r ^ 2 = |s n * (t n - x₀)| ^ 2 := by
      dsimp only [r]; rw [abs_mul, mul_pow, sq_abs, sq_abs]
    rw [heq]; dsimp only [M_L]
    exact pow_le_pow_left₀ (abs_nonneg _) hsn_bd 2
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg (s n))]
  calc
    (s n) ^ 2 * |g (t n) - g x₀ - g' x₀ * (t n - x₀) - (g'' x₀ / 2) * (t n - x₀) ^ 2|
      ≤ (s n) ^ 2 * ((η / (2 * M_L)) * r ^ 2) := mul_le_mul_of_nonneg_left h_f_bd (sq_nonneg _)
    _ = (η / (2 * M_L)) * ((s n) ^ 2 * r ^ 2) := by ring
    _ ≤ (η / (2 * M_L)) * M_L := mul_le_mul_of_nonneg_left hsq_bd (by positivity)
    _ = η / 2 := by field_simp [hML_pos.ne']
    _ < η := by linarith

/-- Second-order quantile coefficient `w_2` of `W` in Appendix D, Step 2. -/
def w2_val (P ε : ℝ) : ℝ :=
  let z := z_eps ε
  Real.sqrt P * ((5 * P + 12) * z ^ 2 + 10 * P + 18) / (12 * (P + 2))

/-- Second-order quantile coefficient `e` of `q_n` in Appendix D, eq. (D2). -/
def e_val (P ε : ℝ) : ℝ :=
  let z := z_eps ε
  w2_val P ε / (1 + P) ^ (3 / 2 : ℝ) -
    3 * Real.sqrt P * (1 + P / 2) / (2 * (1 + P) ^ (5 / 2 : ℝ)) * z ^ 2

/-- **Appendix D, Step 4 (part 1)**: `n * (w_n - √P - B z / √n) → w_2`. -/
lemma w_n_second_order (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P - B_scale P * z_eps ε / Real.sqrt (n : ℝ)))
      atTop (𝓝 (w2_val P ε)) := by
  set z := z_eps ε
  set B := B_scale P
  have hB_pos : 0 < B := B_scale_pos hP
  have hphi_pos : 0 < phi z := phi_pos z
  set w : ℕ → ℝ := fun n => varsigma_inv (q_n P ε n)
  set u : ℕ → ℝ := fun n => Real.sqrt (n : ℝ) * (w n - Real.sqrt P)
  have hu : Tendsto u atTop (𝓝 (B * z)) := w_n_asymptotic hF sph hP hε
  have h_edge := edgeworth_F_W_seq hF hP hu
  -- For n ≥ 4, F_W P n (√P + u n / √n) = F_W P n (w n) = ε = Phi z
  have hFW_eq : ∀ᶠ n : ℕ in atTop,
      F_W P n (Real.sqrt P + u n / Real.sqrt (n : ℝ)) = Phi z := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hw_eq : Real.sqrt P + u n / Real.sqrt (n : ℝ) = w n := by
      dsimp only [u]; field_simp [hsqn.ne']; ring
    rw [hw_eq, Phi_z_eps hε.1 hε.2]
    have ⟨hj_pos, hFj⟩ := F_n_j_n sph (P := P) hn hε.1 hε.2
    have hq_mem : q_n P ε n ∈ Ioo (-1 : ℝ) 1 := r_n_mem_Ioo sph hn hj_pos
    have hFS : F_n P n (j_n P ε n) = F_W P n (w n) := by
      unfold F_n F_S
      simp only [not_le.mpr hj_pos, ↓reduceIte]
      change (if q_n P ε n ≤ -1 then 0 else if 1 ≤ q_n P ε n then 1 else F_W P n (w n)) = F_W P n (w n)
      simp only [not_le.mpr hq_mem.1, not_le.mpr hq_mem.2, ↓reduceIte]
    linarith
  have hPhi_diff : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Phi (u n / B) - Phi z))
      atTop (𝓝 (-p_edge P (B * z))) := by
    have h := h_edge.neg
    refine h.congr' ?_
    filter_upwards [hFW_eq] with n hn
    rw [hn]; ring
  -- Now invert Phi at z: u n / B → z and √n * (Phi (u n / B) - Phi z) → -p_edge P (B * z)
  -- implies √n * (u n / B - z) → -p_edge P (B * z) / phi z
  have huv : Tendsto (fun n : ℕ => u n / B) atTop (𝓝 z) := by
    have h := hu.div_const B
    rwa [mul_div_cancel_left₀ _ hB_pos.ne'] at h
  have h_inv_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (u n / B - z))
      atTop (𝓝 (-p_edge P (B * z) / phi z)) := by
    -- By MVT on Phi(t) - phi(z) * t: for any δ_1 > 0, eventually
    -- |(Phi (u n / B) - Phi z) - phi z * (u n / B - z)| ≤ δ_1 * |u n / B - z|
    have h_mvt_ev : ∀ η > 0, ∀ᶠ n : ℕ in atTop,
        |(Phi (u n / B) - Phi z) - phi z * (u n / B - z)| ≤ η * |u n / B - z| := by
      intro η hη
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (phi_continuous.continuousAt (x := z)) η hη
      filter_upwards [huv.eventually (Metric.ball_mem_nhds z hδ_pos)] with n hn
      have hbd : ∀ t ∈ Metric.ball z δ, ‖phi t - phi z‖ ≤ η := fun t ht => by
        rw [Real.norm_eq_abs]; exact le_of_lt (by simpa [Real.dist_eq] using hδ ht)
      have hm := (convex_ball z δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => Phi t - phi z * t) (f' := fun t => phi t - phi z)
        (fun t _ => ((hasDerivAt_Phi t).sub (by simpa using (hasDerivAt_id' t).const_mul (phi z))).hasDerivWithinAt)
        hbd (Metric.mem_ball_self hδ_pos) hn
      have h_eq : |(Phi (u n / B) - Phi z) - phi z * (u n / B - z)| =
          ‖Phi (u n / B) - phi z * (u n / B) - (Phi z - phi z * z)‖ := by
        rw [Real.norm_eq_abs]; congr 1; ring
      have h_rhs : η * ‖u n / B - z‖ = η * |u n / B - z| := by rw [Real.norm_eq_abs]
      rw [h_eq, ← h_rhs]
      exact hm
    -- First show √n * |u n / B - z| is eventually bounded
    have h_bdd : ∃ C > 0, ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * |u n / B - z| ≤ C := by
      refine ⟨(2 / phi z) * (|-p_edge P (B * z)| + 1), by positivity, ?_⟩
      filter_upwards [h_mvt_ev (phi z / 2) (by positivity),
        hPhi_diff.eventually (Metric.ball_mem_nhds (-p_edge P (B * z)) one_pos)] with n hm hd
      have h1 : |Real.sqrt (n : ℝ) * (Phi (u n / B) - Phi z)| ≤ |-p_edge P (B * z)| + 1 := by
        have hlt : |Real.sqrt (n : ℝ) * (Phi (u n / B) - Phi z) - (-p_edge P (B * z))| < 1 := by
          simpa [Real.dist_eq] using hd
        have := abs_sub_abs_le_abs_sub (Real.sqrt (n : ℝ) * (Phi (u n / B) - Phi z)) (-p_edge P (B * z))
        linarith
      have h2 : (phi z / 2) * |u n / B - z| ≤ |Phi (u n / B) - Phi z| := by
        have htri := abs_sub_abs_le_abs_sub (phi z * (u n / B - z)) (Phi (u n / B) - Phi z)
        rw [abs_mul, abs_of_pos hphi_pos, abs_sub_comm (phi z * (u n / B - z))] at htri
        linarith
      have h3 : (phi z / 2) * (Real.sqrt (n : ℝ) * |u n / B - z|) ≤ |-p_edge P (B * z)| + 1 := by
        have hsqn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hmul := mul_le_mul_of_nonneg_left h2 hsqn_nn
        rw [← abs_of_nonneg hsqn_nn, ← abs_mul] at hmul
        rw [abs_of_nonneg hsqn_nn] at hmul
        have heq : Real.sqrt (n : ℝ) * (phi z / 2 * |u n / B - z|) =
            phi z / 2 * (Real.sqrt (n : ℝ) * |u n / B - z|) := by ring
        have heq2 : Real.sqrt (n : ℝ) * |Phi (u n / B) - Phi z| =
            |Real.sqrt (n : ℝ) * (Phi (u n / B) - Phi z)| := by
          rw [abs_mul, abs_of_nonneg hsqn_nn]
        linarith
      have h4 : Real.sqrt (n : ℝ) * |u n / B - z| ≤ (2 / phi z) * (|-p_edge P (B * z)| + 1) := by
        have hpos2 : 0 < phi z / 2 := by positivity
        calc
          Real.sqrt (n : ℝ) * |u n / B - z|
            = (2 / phi z) * ((phi z / 2) * (Real.sqrt (n : ℝ) * |u n / B - z|)) := by field_simp [hphi_pos.ne']
          _ ≤ (2 / phi z) * (|-p_edge P (B * z)| + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
      exact h4
    obtain ⟨C, hC_pos, hC_ev⟩ := h_bdd
    have h_rem0 : Tendsto (fun n : ℕ =>
        Real.sqrt (n : ℝ) * ((Phi (u n / B) - Phi z) - phi z * (u n / B - z))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hall := (h_mvt_ev (η / (2 * C)) (by positivity)).and hC_ev
      rw [Filter.eventually_atTop] at hall
      obtain ⟨N, hN⟩ := hall
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hm, hC⟩ := hN n hn
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        Real.sqrt (n : ℝ) * |(Phi (u n / B) - Phi z) - phi z * (u n / B - z)|
          ≤ Real.sqrt (n : ℝ) * ((η / (2 * C)) * |u n / B - z|) :=
              mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)
        _ = (η / (2 * C)) * (Real.sqrt (n : ℝ) * |u n / B - z|) := by ring
        _ ≤ (η / (2 * C)) * C := mul_le_mul_of_nonneg_left hC (by positivity)
        _ = η / 2 := by field_simp [hC_pos.ne']
        _ < η := by linarith
    have h_lin := (hPhi_diff.sub h_rem0).div_const (phi z)
    rw [sub_zero] at h_lin
    refine h_lin.congr fun n => ?_
    field_simp [hphi_pos.ne']; ring
  have h_mulB := h_inv_lim.const_mul B
  have hw2_eq : B * (-p_edge P (B * z) / phi z) = w2_val P ε := by
    rw [p_edge_at_Bz hP z]
    dsimp only [w2_val, B, z] at hphi_pos ⊢
    unfold B_scale
    have hP2_pos : 0 < P + 2 := by linarith
    have hP2_ne : (P + 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP2_pos _).ne'
    have hB_rpow : Real.sqrt (1 + P / 2) = (P + 2) ^ (1 / 2 : ℝ) / Real.sqrt 2 := by
      rw [show (1 : ℝ) + P / 2 = (P + 2) / 2 by ring, Real.sqrt_div (le_of_lt hP2_pos), Real.sqrt_eq_rpow]
    have hP2_split : (P + 2) ^ (3 / 2 : ℝ) = (P + 2) * (P + 2) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hP2_pos, Real.rpow_one]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hP2_half_ne : (P + 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP2_pos _).ne'
    rw [hB_rpow, hP2_split, Real.sqrt_mul (by norm_num)]
    field_simp [hphi_pos.ne', hP2_pos.ne', hP2_half_ne, hsq2_ne]
  rw [hw2_eq] at h_mulB
  refine h_mulB.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  dsimp only [u]
  field_simp [hB_pos.ne', hsqn.ne']
  rw [Real.sq_sqrt (le_of_lt hn')]

/-- **Appendix D, Step 4 (eq. D2)**: `n * (q_n - c_star P - τ z / √n) → e_val P ε`. -/
lemma q_n_second_order (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (q_n P ε n - c_star P - tau_scale P * z_eps ε / Real.sqrt (n : ℝ)))
      atTop (𝓝 (e_val P ε)) := by
  set z := z_eps ε
  set B := B_scale P
  set w : ℕ → ℝ := fun n => varsigma_inv (q_n P ε n)
  have hw_lim1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (w n - Real.sqrt P)) atTop (𝓝 (B * z)) :=
    w_n_asymptotic hF sph hP hε
  have hw_lim2 : Tendsto (fun n : ℕ => (n : ℝ) * (w n - Real.sqrt P - B * z / Real.sqrt (n : ℝ)))
      atTop (𝓝 (w2_val P ε)) :=
    w_n_second_order hF sph hP hε
  have hw_to : Tendsto w atTop (𝓝 (Real.sqrt P)) := by
    have h0 := hw_lim1.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ => w n - Real.sqrt P) atTop (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      dsimp only [Function.comp_apply]
      field_simp [hsqn.ne']
    simpa using (h1.add tendsto_const_nhds).congr fun n => by ring
  -- Second-order Taylor of varsigma at √P
  have h1P : 0 < 1 + P := by linarith
  have h_deriv2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ (-(3 / 2 : ℝ)))
      (-3 * t * (1 + t ^ 2) ^ (-(5 / 2 : ℝ))) t := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_add 1
    have h2 := h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')
    convert h2 using 1
    have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have h_tay := taylor2_tendsto_zero (g := varsigma)
    (g' := fun x => (1 + x ^ 2) ^ (-(3 / 2 : ℝ)))
    (g'' := fun x => -3 * x * (1 + x ^ 2) ^ (-(5 / 2 : ℝ)))
    (x₀ := Real.sqrt P) (δ₀ := 1) one_pos
    (fun t _ => hasDerivAt_varsigma t)
    (fun t _ => h_deriv2 t)
    (by
      have hcont2 : ContinuousAt (fun x : ℝ => (1 + x ^ 2) ^ (-(5 / 2 : ℝ))) (Real.sqrt P) :=
        ((continuous_const.add (continuous_pow 2)).continuousAt).rpow_const
          (Or.inl (show (1 : ℝ) + (Real.sqrt P) ^ 2 ≠ 0 by positivity))
      exact ((continuous_const.mul continuous_id).continuousAt).mul hcont2)
    hw_to hw_lim1
  -- Evaluate at x₀ = √P: 1 + (√P)² = 1 + P, varsigma(√P) = c_star P
  have hsqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt (le_of_lt hP)
  have hv_sqP : varsigma (Real.sqrt P) = c_star P := by
    unfold varsigma c_star
    rw [hsqP, Real.sqrt_div (le_of_lt hP)]
  -- Combine linear, quadratic, and Taylor remainder terms
  have h_lin := hw_lim2.const_mul ((1 + P) ^ (-(3 / 2 : ℝ)))
  have h_quad := (hw_lim1.pow 2).const_mul ((-3 * Real.sqrt P * (1 + P) ^ (-(5 / 2 : ℝ))) / 2)
  have h_comb := (h_lin.add h_quad).add h_tay
  rw [add_zero] at h_comb
  have h_eval : (1 + P) ^ (-(3 / 2 : ℝ)) * w2_val P ε +
      -3 * Real.sqrt P * (1 + P) ^ (-(5 / 2 : ℝ)) / 2 * (B * z) ^ 2 = e_val P ε := by
    dsimp only [e_val, B, z]; unfold B_scale
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg (le_of_lt h1P),
      Real.rpow_neg (le_of_lt h1P)]
    ring
  rw [h_eval] at h_comb
  refine h_comb.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_mem : q_n P ε n ∈ Ioo (-1 : ℝ) 1 := r_n_mem_Ioo sph hn (F_n_j_n sph (P := P) hn hε.1 hε.2).1
  have hvw : varsigma (w n) = q_n P ε n := varsigma_varsigma_inv hq_mem
  have htau : tau_scale P = (1 + P) ^ (-(3 / 2 : ℝ)) * B := by
    unfold tau_scale; ring
  rw [hvw, hv_sqP, hsqP, mul_pow, Real.sq_sqrt (le_of_lt hn'), htau]
  ring

/-! ### 3. Gamma Midpoint Inequality and `k_n` Asymptotics (Appendix D, Step 1) -/

/-- Log-convexity midpoint inequality for Gamma: `Γ((a + b) / 2)² ≤ Γ(a) * Γ(b)` for `a, b > 0`. -/
lemma Gamma_midpoint_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.Gamma ((a + b) / 2)) ^ 2 ≤ Real.Gamma a * Real.Gamma b := by
  have hab : 0 < (a + b) / 2 := by linarith
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  set c : ℝ := Real.Gamma ((a + b) / 2) / Real.Gamma a
  have hint_a : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent ha
  have hint_b : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (b - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hb
  have hint_ab : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((a + b) / 2 - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hab
  have h_nn : 0 ≤ ∫ t in Ioi (0 : ℝ),
      (c ^ 2 * (Real.exp (-t) * t ^ (a - 1)) -
       2 * c * (Real.exp (-t) * t ^ ((a + b) / 2 - 1)) +
       (Real.exp (-t) * t ^ (b - 1))) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht.out
    have h1 : t ^ (a - 1) = (t ^ ((a - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]; congr 1; push_cast; ring
    have h2 : t ^ (b - 1) = (t ^ ((b - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]; congr 1; push_cast; ring
    have h3 : t ^ ((a + b) / 2 - 1) = t ^ ((a - 1) / 2) * t ^ ((b - 1) / 2) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hsq : 0 ≤ Real.exp (-t) * (c * t ^ ((a - 1) / 2) - t ^ ((b - 1) / 2)) ^ 2 := by positivity
    rw [h1, h2, h3]; linarith [hsq]
  have h_sub_int : IntegrableOn (fun t : ℝ =>
      c ^ 2 * (Real.exp (-t) * t ^ (a - 1)) - 2 * c * (Real.exp (-t) * t ^ ((a + b) / 2 - 1))) (Ioi 0) volume :=
    (hint_a.const_mul (c ^ 2)).sub (hint_ab.const_mul (2 * c))
  rw [integral_add h_sub_int hint_b,
    integral_sub (hint_a.const_mul (c ^ 2)) (hint_ab.const_mul (2 * c)),
    integral_const_mul, integral_const_mul,
    ← Real.Gamma_eq_integral ha, ← Real.Gamma_eq_integral hb, ← Real.Gamma_eq_integral hab] at h_nn
  dsimp only [c] at h_nn
  have hcalc : (Real.Gamma ((a + b) / 2) / Real.Gamma a) ^ 2 * Real.Gamma a -
      2 * (Real.Gamma ((a + b) / 2) / Real.Gamma a) * Real.Gamma ((a + b) / 2) + Real.Gamma b =
      (Real.Gamma a * Real.Gamma b - (Real.Gamma ((a + b) / 2)) ^ 2) / Real.Gamma a := by
    field_simp [hGa.ne']; ring
  rw [hcalc, div_nonneg_iff] at h_nn
  rcases h_nn with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- **Appendix D, Step 1**: `k_n n / √(n / (2π)) → 1`, hence `ln k_n - ½ ln n → -½ ln(2π)`. -/
lemma k_n_log_asymptotic :
    Tendsto (fun n : ℕ => Real.log (k_n n) - (1 / 2 : ℝ) * Real.log (n : ℝ))
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.log (2 * Real.pi))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_ratio : Tendsto (fun n : ℕ => k_n n / Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop (𝓝 1) := by
    have h_bounds : ∀ᶠ n : ℕ in atTop,
        Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) ≤ k_n n / Real.sqrt ((n : ℝ) / (2 * Real.pi)) ∧
        k_n n / Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn' : (0 : ℝ) < (n : ℝ) := by linarith
      have ha1 : 0 < ((n : ℝ) - 1) / 2 := by linarith
      have ha2 : 0 < ((n : ℝ) - 2) / 2 := by linarith
      have hb1 : 0 < ((n : ℝ) + 1) / 2 := by linarith
      have hG1 : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos ha1
      have hG2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
      -- Upper bound: Γ(n/2)² ≤ Γ((n-1)/2) Γ((n+1)/2) = ((n-1)/2) Γ((n-1)/2)²
      have hup_sq : (Real.Gamma ((n : ℝ) / 2)) ^ 2 ≤ ((n : ℝ) - 1) / 2 * (Real.Gamma (((n : ℝ) - 1) / 2)) ^ 2 := by
        have hm := Gamma_midpoint_sq_le ha1 hb1
        rw [show (((n : ℝ) - 1) / 2 + ((n : ℝ) + 1) / 2) / 2 = (n : ℝ) / 2 by ring,
          show ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 + 1 by ring,
          Real.Gamma_add_one ha1.ne'] at hm
        linarith
      -- Lower bound: Γ((n-1)/2)² ≤ Γ((n-2)/2) Γ(n/2), multiply by (n-2)/2:
      have hlo_sq : ((n : ℝ) - 2) / 2 * (Real.Gamma (((n : ℝ) - 1) / 2)) ^ 2 ≤ (Real.Gamma ((n : ℝ) / 2)) ^ 2 := by
        have hm := Gamma_midpoint_sq_le ha2 (by linarith : 0 < (n : ℝ) / 2)
        rw [show (((n : ℝ) - 2) / 2 + (n : ℝ) / 2) / 2 = ((n : ℝ) - 1) / 2 by ring] at hm
        have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt ha2)
        have hstep : ((n : ℝ) - 2) / 2 * (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((n : ℝ) / 2)) =
            (Real.Gamma ((n : ℝ) / 2)) ^ 2 := by
          have hG := Real.Gamma_add_one ha2.ne'
          rw [show ((n : ℝ) - 2) / 2 + 1 = (n : ℝ) / 2 by ring] at hG
          nlinarith [hG]
        linarith
      have h_eq_rat : k_n n / Real.sqrt ((n : ℝ) / (2 * Real.pi)) =
          Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) - 1) / 2) * Real.sqrt ((n : ℝ) / 2)) := by
        unfold k_n
        rw [Real.sqrt_div (le_of_lt hn'), Real.sqrt_mul two_pos.le, Real.sqrt_div (le_of_lt hn')]
        field_simp [hG1.ne', (Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr hn').ne',
          (Real.sqrt_pos.mpr two_pos).ne']
      rw [h_eq_rat]
      have hden_pos : 0 < Real.Gamma (((n : ℝ) - 1) / 2) * Real.sqrt ((n : ℝ) / 2) := by positivity
      constructor
      · rw [← Real.sqrt_sq (div_nonneg (le_of_lt hG2) (le_of_lt hden_pos))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hn']
        nlinarith [hlo_sq]
      · rw [← Real.sqrt_sq (div_nonneg (le_of_lt hG2) (le_of_lt hden_pos))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
        rw [div_mul_eq_mul_div, le_div_iff₀ hn']
        nlinarith [hup_sq]
    have hlo_lim : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) - 2) / (n : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 2) / (n : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 2 / (n : ℝ)) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          rwa [sub_zero] at h
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        field_simp [hn'.ne']
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rwa [Real.sqrt_one] at h2
    have hhi_lim : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          rwa [sub_zero] at h
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        field_simp [hn'.ne']
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rwa [Real.sqrt_one] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (h_bounds.mono fun _ h => h.1) (h_bounds.mono fun _ h => h.2)
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h_ratio
  rw [Real.log_one] at hlog
  have hsub := hlog.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log (2 * Real.pi)))
  rw [zero_sub, ← neg_mul] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : 0 < k_n n := k_n_pos (by omega)
  dsimp only [Function.comp_apply]
  rw [Real.log_div hk_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity), Real.log_div hn'.ne' (by positivity)]
  ring

/-! ### 4. Main Cone-Bound Expansion (Appendix D): `j_n - L_n → U(P, ε)` -/

/-- **Appendix D (`eq:jn`)**: For every `P > 0` and `ε ∈ (0, 1)`,
`j_n(P, ε) - L_n(P, ε) → U(P, ε)` as `n → ∞`. -/
theorem cone_bound_expansion (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => j_n P ε n - L_n P ε n) atTop (𝓝 (U_const P ε)) := by
  set z := z_eps ε
  set cs := c_star P
  have hcs_pos : 0 < cs := c_star_pos hP
  have hcs_lt1 : cs < 1 := c_star_lt_one hP
  have h1P : 0 < 1 + P := by linarith
  have h1cs2 : 1 - cs ^ 2 = 1 / (1 + P) := by
    dsimp only [cs]; unfold c_star
    rw [Real.sq_sqrt (by positivity)]; field_simp [h1P.ne']; ring
  have hlam_pos : 0 < lam_star P := by
    unfold lam_star lam; rw [h1cs2]; positivity
  -- Step 1: j_n - (1/2 ln n + 1/2 ln(2π) + ln λ_⋆ + (n - 3) ζ(q_n)) → 0
  set zeta : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * Real.log (1 - s ^ 2)
  have hq_to : Tendsto (q_n P ε) atTop (𝓝 cs) := q_n_tendsto hF sph hP hε
  have hq_lim1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (q_n P ε n - cs)) atTop (𝓝 (tau_scale P * z)) :=
    lemma3_part_a hF sph hP hε
  have hq_lim2 : Tendsto (fun n : ℕ => (n : ℝ) * (q_n P ε n - cs - tau_scale P * z / Real.sqrt (n : ℝ)))
      atTop (𝓝 (e_val P ε)) :=
    q_n_second_order hF sph hP hε
  have h_cap_b : Tendsto (fun n : ℕ => (n : ℝ) * v_n n (q_n P ε n) / f_n n (q_n P ε n))
      atTop (𝓝 (1 / lam_star P)) := by
    have h := lemma1_part_b hcs_pos hcs_lt1 hq_to 0
    simpa [Real.exp_zero, zero_div, add_zero, lam_star] using h
  have h_log_cap : Tendsto (fun n : ℕ => Real.log ((n : ℝ) * v_n n (q_n P ε n) / f_n n (q_n P ε n)))
      atTop (𝓝 (-Real.log (lam_star P))) := by
    have h := (Real.continuousAt_log (one_div_ne_zero hlam_pos.ne')).tendsto.comp h_cap_b
    rwa [one_div, Real.log_inv] at h
  -- Express j_n = -ln v_n(q_n) = ln n - ln(n v_n(q_n) / f_n(q_n)) - ln k_n + (n - 3) ζ(q_n)
  have h_step1 : Tendsto (fun n : ℕ =>
      j_n P ε n - ((1 / 2 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        Real.log (lam_star P) + ((n : ℝ) - 3) * zeta (q_n P ε n)))
      atTop (𝓝 0) := by
    have h_comb := (h_log_cap.neg).sub k_n_log_asymptotic
    have h0_eq : -(-Real.log (lam_star P)) - (-(1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
        Real.log (lam_star P) + (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by ring
    have h_sub := h_comb.sub (tendsto_const_nhds (x := Real.log (lam_star P) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)))
    rw [h0_eq, sub_self] at h_sub
    refine h_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 4, hq_to.eventually (Ioo_mem_nhds hcs_pos hcs_lt1)] with n hn hqn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hj_pos : 0 < j_n P ε n := (F_n_j_n sph (P := P) hn hε.1 hε.2).1
    have hv_eq : v_n n (q_n P ε n) = Real.exp (-j_n P ε n) := v_n_r_n sph hn hj_pos
    have hv_pos : 0 < v_n n (q_n P ε n) := by rw [hv_eq]; exact Real.exp_pos _
    have hf_pos : 0 < f_n n (q_n P ε n) := by
      unfold f_n
      have habs : |q_n P ε n| < 1 := abs_lt.mpr ⟨by linarith [hqn.1], hqn.2⟩
      simp only [habs, ↓reduceIte]
      exact mul_pos (k_n_pos (by omega)) (Real.rpow_pos_of_pos (by nlinarith [hqn.1, hqn.2]) _)
    have h1q2 : 0 < 1 - (q_n P ε n) ^ 2 := by nlinarith [hqn.1, hqn.2]
    have hlog_v : Real.log (v_n n (q_n P ε n)) = -j_n P ε n := by
      rw [hv_eq, Real.log_exp]
    have hlog_f : Real.log (f_n n (q_n P ε n)) =
        Real.log (k_n n) - ((n : ℝ) - 3) * zeta (q_n P ε n) := by
      unfold f_n
      have habs : |q_n P ε n| < 1 := abs_lt.mpr ⟨by linarith [hqn.1], hqn.2⟩
      simp only [habs, ↓reduceIte]
      rw [Real.log_mul (k_n_pos (by omega)).ne' (Real.rpow_pos_of_pos h1q2 _).ne',
        Real.log_rpow h1q2]
      dsimp only [zeta]; ring
    rw [Real.log_div (mul_pos hn' hv_pos).ne' hf_pos.ne',
      Real.log_mul hn'.ne' hv_pos.ne', hlog_v, hlog_f]
    ring
  -- Step 2: Second-order Taylor of zeta at c_star P
  have hδ₀ : 0 < min cs (1 - cs) := lt_min hcs_pos (by linarith)
  have hzeta_d1 : ∀ s ∈ Metric.ball cs (min cs (1 - cs)),
      HasDerivAt zeta (s / (1 - s ^ 2)) s := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hs).1, min_le_left cs (1 - cs)]
    have hs_lt1 : s < 1 := by linarith [(abs_lt.mp hs).2, min_le_right cs (1 - cs)]
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      have h := ((hasDerivAt_id' s).pow 2).const_sub 1
      convert h using 1; ring
    have h2 := (h1.log h1s2.ne').const_mul (-(1 / 2 : ℝ))
    convert h2 using 1; field_simp [h1s2.ne']
  have hzeta_d2 : ∀ s ∈ Metric.ball cs (min cs (1 - cs)),
      HasDerivAt (fun t : ℝ => t / (1 - t ^ 2)) ((1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hs).1, min_le_left cs (1 - cs)]
    have hs_lt1 : s < 1 := by linarith [(abs_lt.mp hs).2, min_le_right cs (1 - cs)]
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      have h := ((hasDerivAt_id' s).pow 2).const_sub 1
      convert h using 1; ring
    have h2 := (hasDerivAt_id' s).div h1 h1s2.ne'
    convert h2 using 1; field_simp [h1s2.ne']; ring
  have h_tay_z := taylor2_tendsto_zero (g := zeta)
    (g' := fun s => s / (1 - s ^ 2))
    (g'' := fun s => (1 + s ^ 2) / (1 - s ^ 2) ^ 2)
    (x₀ := cs) (δ₀ := min cs (1 - cs)) hδ₀
    hzeta_d1 hzeta_d2
    (by
      have hnum : ContinuousAt (fun t : ℝ => 1 + t ^ 2) cs := (continuous_const.add (continuous_pow 2)).continuousAt
      have hden : ContinuousAt (fun t : ℝ => (1 - t ^ 2) ^ 2) cs := ((continuous_const.sub (continuous_pow 2)).pow 2).continuousAt
      exact hnum.div hden (show (1 - cs ^ 2) ^ 2 ≠ 0 by rw [h1cs2]; positivity))
    hq_to hq_lim1
  -- Evaluate zeta, zeta', zeta'' at cs
  have hzeta_cs : zeta cs = C_awgn P := by
    dsimp only [zeta]; rw [h1cs2, one_div (1 + P), Real.log_inv]; unfold C_awgn; ring
  have hzeta'_cs : cs / (1 - cs ^ 2) = lam_star P := rfl
  have hzeta''_cs : (1 + cs ^ 2) / (1 - cs ^ 2) ^ 2 = (1 + 2 * P) * (1 + P) := by
    rw [h1cs2]
    have hcs2 : cs ^ 2 = P / (1 + P) := Real.sq_sqrt (by positivity)
    rw [hcs2]; field_simp [h1P.ne']; ring
  have h_zeta_q_to : Tendsto (fun n : ℕ => zeta (q_n P ε n)) atTop (𝓝 (C_awgn P)) := by
    rw [← hzeta_cs]
    exact (hzeta_d1 cs (Metric.mem_ball_self hδ₀)).continuousAt.tendsto.comp hq_to
  -- Compute (n - 3) * zeta(q_n) - (n C + √(n V) z) → λ_⋆ e + ½ ζ''(c_⋆) τ² z² - 3 C
  have h_step2 : Tendsto (fun n : ℕ =>
      ((n : ℝ) - 3) * zeta (q_n P ε n) - ((n : ℝ) * C_awgn P + Real.sqrt ((n : ℝ) * V_awgn P) * z))
      atTop (𝓝 (lam_star P * e_val P ε + (1 / 2 : ℝ) * ((1 + 2 * P) * (1 + P)) * (tau_scale P * z) ^ 2 - 3 * C_awgn P)) := by
    have h1 := hq_lim2.const_mul (lam_star P)
    have h2 := (hq_lim1.pow 2).const_mul ((1 / 2 : ℝ) * ((1 + 2 * P) * (1 + P)))
    have h3 := h_zeta_q_to.const_mul 3
    have hcomb := ((h1.add h2).add h_tay_z).sub h3
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt_eq : lam_star P * tau_scale P = Real.sqrt (V_awgn P) := by
      have hlam_eq : lam_star P = Real.sqrt (P * (1 + P)) := by
        unfold lam_star lam c_star
        have h1 : 1 - (Real.sqrt (P / (1 + P))) ^ 2 = 1 / (1 + P) := by
          rw [Real.sq_sqrt (by positivity)]; field_simp [h1P.ne']; ring
        rw [h1, one_div, div_inv_eq_mul, Real.sqrt_div (le_of_lt hP), Real.sqrt_mul (le_of_lt hP)]
        have hsq1P : 0 < Real.sqrt (1 + P) := Real.sqrt_pos.mpr h1P
        field_simp [hsq1P.ne']; rw [Real.sq_sqrt (le_of_lt h1P)]
      rw [hlam_eq]
      unfold tau_scale B_scale V_awgn
      have h1 : (1 + P) ^ (-(3 / 2 : ℝ)) = 1 / ((1 + P) * Real.sqrt (1 + P)) := by
        rw [Real.rpow_neg (le_of_lt h1P),
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1P, Real.rpow_one,
          ← Real.sqrt_eq_rpow, one_div]
      rw [h1, Real.sqrt_mul (le_of_lt hP), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le,
        Real.sqrt_sq (le_of_lt h1P),
        show (1 : ℝ) + P / 2 = (P + 2) / 2 by ring, Real.sqrt_div (by linarith)]
      have hsq1P : 0 < Real.sqrt (1 + P) := Real.sqrt_pos.mpr h1P
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      field_simp [hsq1P.ne', hsq2.ne', h1P.ne']
    rw [Real.sqrt_mul (le_of_lt hn'), ← hlt_eq, hzeta_cs, hzeta'_cs, hzeta''_cs, mul_pow, Real.sq_sqrt (le_of_lt hn')]
    field_simp [(Real.sqrt_pos.mpr hn').ne']
    linear_combination (2 * lam_star P * tau_scale P * z) * Real.mul_self_sqrt (le_of_lt hn')
  -- Add Step 1 + Step 2 and check the rational-function identity = U_const P ε!
  have h_final := h_step1.add h_step2
  rw [zero_add] at h_final
  have h_const_eq :
      lam_star P * e_val P ε + (1 / 2 : ℝ) * ((1 + 2 * P) * (1 + P)) * (tau_scale P * z) ^ 2 - 3 * C_awgn P +
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi) + Real.log (lam_star P)) = U_const P ε := by
    have hlam_eq : lam_star P = Real.sqrt (P * (1 + P)) := by
      unfold lam_star lam c_star
      have h1 : 1 - (Real.sqrt (P / (1 + P))) ^ 2 = 1 / (1 + P) := by
        rw [Real.sq_sqrt (by positivity)]; field_simp [h1P.ne']; ring
      rw [h1, one_div, div_inv_eq_mul, Real.sqrt_div (le_of_lt hP), Real.sqrt_mul (le_of_lt hP)]
      have hsq1P : 0 < Real.sqrt (1 + P) := Real.sqrt_pos.mpr h1P
      field_simp [hsq1P.ne']; rw [Real.sq_sqrt (le_of_lt h1P)]
    -- Log part: ½ ln(2π) + ln λ_⋆ - 3 C = ½ ln(2π P / (1 + P)²)
    have h_log_part : (1 / 2 : ℝ) * Real.log (2 * Real.pi) + Real.log (lam_star P) - 3 * C_awgn P =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * P / (1 + P) ^ 2) := by
      rw [hlam_eq, Real.log_sqrt (by positivity), Real.log_mul hP.ne' h1P.ne']
      unfold C_awgn
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hP.ne', Real.log_pow]
      push_cast; ring
    -- Rational part: λ_⋆ e + ½ (1 + 2P)(1 + P) τ² z² = S(P) z² + P(5P + 9)/(6(1+P)(2+P))
    have h_rat_part : lam_star P * e_val P ε +
        (1 / 2 : ℝ) * ((1 + 2 * P) * (1 + P)) * (tau_scale P * z) ^ 2 =
        S_skew P * z ^ 2 + P * (5 * P + 9) / (6 * (1 + P) * (2 + P)) := by
      have hP2 : (0 : ℝ) < P + 2 := by linarith
      have h1P_32 : (1 + P) ^ (3 / 2 : ℝ) = (1 + P) * Real.sqrt (1 + P) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1P, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have h1P_52 : (1 + P) ^ (5 / 2 : ℝ) = (1 + P) ^ 2 * Real.sqrt (1 + P) := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1P, Real.rpow_two, ← Real.sqrt_eq_rpow]
      have htau2 : (tau_scale P) ^ 2 = (1 + P / 2) / (1 + P) ^ 3 := by
        unfold tau_scale B_scale
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg (le_of_lt h1P),
          inv_pow, h1P_32, mul_pow, Real.sq_sqrt (le_of_lt h1P)]
        field_simp [h1P.ne']
      rw [hlam_eq, Real.sqrt_mul (le_of_lt hP)]
      dsimp only [e_val, w2_val, z]
      rw [h1P_32, h1P_52, mul_pow, htau2]
      unfold S_skew
      have hsq1P : 0 < Real.sqrt (1 + P) := Real.sqrt_pos.mpr h1P
      field_simp [h1P.ne', hP2.ne', hsq1P.ne', (by linarith : (2 : ℝ) + P ≠ 0)]
      rw [Real.sq_sqrt (le_of_lt hP)]
      ring
    unfold U_const B_underline
    linarith [h_log_part, h_rat_part]
  have h_final' := h_final.add (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log (2 * Real.pi) + Real.log (lam_star P)))
  rw [h_const_eq] at h_final'
  refine h_final'.congr fun n => ?_
  unfold L_n; ring

/-! ### 5. Corollary 1 (Unconditional Upper Bound) and Corollary 2 (Conditional Exact Constant) -/

/-- **Corollary 1 (relative to `j_n`, average error)**:
`limsup_n (ln M_eq(n, ε, P) - j_n(P, ε)) ≤ -Δ`. -/
theorem corollary1_relative (hS : SidakInput) (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput) {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Filter.limsup (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n) atTop ≤ -Delta_val :=
  theorem2_converse_real hF sph hP hε (theorem1_exp_neg_two_profile hS sph (c_star_pos hP) (c_star_lt_one hP))

/-- **Corollary 1 (relative to `L_n`, average error)**:
`limsup_n (ln M_eq(n, ε, P) - L_n(P, ε)) ≤ U(P, ε) - Δ`. -/
theorem corollary1_absolute (hS : SidakInput) (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput) {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Filter.limsup (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - L_n P ε n) atTop ≤
      U_const P ε - Delta_val := by
  have h_ev : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.log (M_eq P ε n : ℝ) - L_n P ε n ≤ U_const P ε - Delta_val + δ := by
    intro δ hδ
    have h1 := theorem2_converse_eventually hF sph hP hε
      (theorem1_exp_neg_two_profile hS sph (c_star_pos hP) (c_star_lt_one hP)) (δ / 2) (by linarith)
    have h2 := (cone_bound_expansion hF sph hP hε).eventually
      (Iio_mem_nhds (show U_const P ε < U_const P ε + δ / 2 by linarith))
    filter_upwards [h1, h2] with n hn1 hn2
    linarith [show Delta_func (fun t => Real.exp (-2 * t)) = Delta_val from rfl]
  have h_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - L_n P ε n) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le (l := atTop)
      (f := fun n : ℕ => Real.log (M_eq P ε n : ℝ) - L_n P ε n)
      (x := U_const P ε - Real.eulerMascheroniConstant - 2) ?_
    have h1 := proposition3_achievability_eventually hF sph hP hε 1 one_pos
    have h2 := (cone_bound_expansion hF sph hP hε).eventually
      (Ioi_mem_nhds (show U_const P ε - 1 < U_const P ε by linarith))
    filter_upwards [h1, h2] with n hn1 hn2
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  exact Filter.limsup_le_of_le h_cobdd (h_ev δ hδ)

/-- **Corollary 1 (relative to `j_n`, maximal error)**:
for every `δ > 0`, eventually `ln M_eq_max(n, ε, P) ≤ j_n(P, ε) - Δ + δ`. -/
theorem corollary1_max_relative (hS : SidakInput) (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput) {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (M_eq_max P ε n : ℝ) ≤ j_n P ε n - Delta_val + δ := by
  filter_upwards [theorem2_converse_max_eventually hF sph hP hε
    (theorem1_exp_neg_two_profile hS sph (c_star_pos hP) (c_star_lt_one hP)) δ hδ] with n hn
  linarith [show Delta_func (fun t => Real.exp (-2 * t)) = Delta_val from rfl]

/-- **Corollary 1 (relative to `L_n`, maximal error)**:
for every `δ > 0`, eventually `ln M_eq_max(n, ε, P) ≤ L_n(P, ε) + U(P, ε) - Δ + δ`. -/
theorem corollary1_max_absolute (hS : SidakInput) (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput) {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (M_eq_max P ε n : ℝ) ≤ L_n P ε n + U_const P ε - Delta_val + δ := by
  have h1 := corollary1_max_relative hS hF sph hP hε (δ := δ / 2) (by linarith)
  have h2 := (cone_bound_expansion hF sph hP hε).eventually
    (Iio_mem_nhds (show U_const P ε < U_const P ε + δ / 2 by linarith))
  filter_upwards [h1, h2] with n hn1 hn2
  linarith

/-- **Corollary 2 (relative to `j_n`, conditional on Conjecture 1)**:
if `t ↦ e^{-t}` is an uncovered-fraction profile at angle `c_⋆(P)`, then
`ln M_eq(n, ε, P) - j_n(P, ε) → -γ`. -/
theorem corollary2_conditional_relative (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput) {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hconj : IsUncoveredProfile (c_star P) (fun t => Real.exp (-t))) :
    Tendsto (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n)
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h_up := theorem2_converse_eventually hF sph hP hε hconj (δ / 2) (by linarith)
  have h_lo := proposition3_achievability_eventually hF sph hP hε (δ / 2) (by linarith)
  have h_cal : Delta_func (fun t => Real.exp (-t)) = Real.eulerMascheroniConstant :=
    proposition2_part_a
  have hall := h_up.and h_lo
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hup, hlo⟩ := hN n hn
  rw [h_cal] at hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Corollary 2 (relative to `L_n`, conditional on Conjecture 1)**:
if `t ↦ e^{-t}` is an uncovered-fraction profile at angle `c_⋆(P)`, then
`ln M_eq(n, ε, P) - L_n(P, ε) → U(P, ε) - γ`. -/
theorem corollary2_conditional_absolute (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput) {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hconj : IsUncoveredProfile (c_star P) (fun t => Real.exp (-t))) :
    Tendsto (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - L_n P ε n)
      atTop (𝓝 (U_const P ε - Real.eulerMascheroniConstant)) := by
  have h := (corollary2_conditional_relative hF sph hP hε hconj).add
    (cone_bound_expansion hF sph hP hε)
  refine (h.congr fun n => by ring).trans ?_
  rw [show -Real.eulerMascheroniConstant + U_const P ε = U_const P ε - Real.eulerMascheroniConstant by ring]

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
