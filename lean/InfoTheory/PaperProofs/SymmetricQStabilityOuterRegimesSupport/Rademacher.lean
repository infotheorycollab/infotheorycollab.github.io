import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Variational
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.RationalBounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Adaptive and Global Fourth-Power Rademacher Bound & Exact Jensen Entropy Bound

Proves Theorem 3 (`thm:rademacher`) and Lemma 1 (`lem:jensen-entropy`) of
`paper/symmetric-q-stability-outer-regimes/main.tex`:
- Gaussian characteristic function `∫ φ(z) cos(t z) dz = exp(-t^2 / 2)`,
- Exact Fourier `L^1` identity `|x| = (2 / π) ∫_0^∞ (1 - cos(t x)) / t^2 dt`,
- Adaptive fourth-power Rademacher bound `E|∑ b_i X_i| ≤ μ + C_F(b_0) Q_b` with
  `C_F` strictly increasing on `(0, 1)` and `lim_{b_0 → 0+} C_F(b_0) = (5/12) μ < 0.33246`,
- Global fourth-power Rademacher bound `E|∑ b_i X_i| ≤ μ + (47/100) ∑ b_i^4`,
- Exact Jensen entropy bound `∑ I(s_i) ≥ (r^2 / θ) I(√θ) = r^2 (1/2 + ψ(θ))`.
-/

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

open MeasureTheory
open scoped BigOperators

/-! ### 1. Constants `Kpi`, `CF`, and `psiEntropy` -/

/-- Exact post-zero peak constant `K_π = 3 (π^2 - 8) / π^4`. -/
noncomputable def Kpi : ℝ :=
  3 * (Real.pi ^ 2 - 8) / Real.pi ^ 4

/-- Adaptive fourth-power Rademacher constant `C_F(b_0)` for `b_0 ∈ (0, 1)`. -/
noncomputable def CF (b0 : ℝ) : ℝ :=
  mu / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2)) +
  2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * b0)) * Real.exp (-((Real.pi / (2 * b0)) ^ 2) / 2) +
  2 * mu * (1 / 6 + Kpi * b0 ^ 2)

/-- Higher-order entropy series `ψ(θ) = ∑_{m ≥ 2} θ^{m - 1} / (2m (2m - 1))`. -/
noncomputable def psiEntropy (θ : ℝ) : ℝ :=
  ∑' k : ℕ, θ ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))

lemma Kpi_pos : 0 < Kpi := by
  unfold Kpi
  have hpi := pi_gt_lo
  have hnum : 0 < Real.pi ^ 2 - 8 := by nlinarith
  positivity

/-! ### 2. Elementary Trigonometric and Exponential Bounds -/

/-- `0 ≤ 1 - cos u ≤ u^2 / 2` for all `u : ℝ`. -/
lemma one_sub_cos_bounds (u : ℝ) : 0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 / 2 := by
  constructor
  · linarith [Real.cos_le_one u]
  · suffices hpos : ∀ x ≥ 0, 1 - Real.cos x ≤ x ^ 2 / 2 by
      rcases le_or_gt 0 u with h | h
      · exact hpos u h
      · have := hpos (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
    intro x hx
    have hd : ∀ t : ℝ, HasDerivAt (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (t - Real.sin t) t := fun t => by
      have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hb : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).const_sub 1 using 1; ring
      exact ha.sub hb
    have hmono : MonotoneOn (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht; rw [(hd t).deriv]
          linarith [Real.sin_le ht.le])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp at h0; linarith

/-- `0 ≤ cos u ≤ exp(-u^2 / 2)` for `u ∈ [-π/2, π/2]`. -/
lemma cos_le_exp_neg_half_sq {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    0 ≤ Real.cos u ∧ Real.cos u ≤ Real.exp (-(u ^ 2) / 2) := by
  have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc (abs_le.mp hu)
  refine ⟨hcos_nn, ?_⟩
  suffices hpos : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), Real.cos x ≤ Real.exp (-(x ^ 2) / 2) by
    rcases le_or_gt 0 u with h | h
    · exact hpos u ⟨h, (abs_le.mp hu).2⟩
    · have := hpos (-u) ⟨by linarith, by linarith [(abs_le.mp hu).1]⟩
      rwa [Real.cos_neg, neg_sq] at this
  intro x hx
  -- Show `f(t) = exp(t^2 / 2) * cos t` is nonincreasing on `[0, π/2]`:
  -- `f'(t) = exp(t^2 / 2) * (t * cos t - sin t) ≤ 0` since `tan t ≥ t` on `[0, π/2)`!
  have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.exp (y ^ 2 / 2) * Real.cos y)
      (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := fun t => by
    have ha : HasDerivAt (fun y : ℝ => Real.exp (y ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact hp.exp
    convert ha.mul (Real.hasDerivAt_cos t) using 1; ring
  have hsin_ge : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := fun t ht => by
    have hc_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have htan : t ≤ Real.tan t := by
      have hd_tan : ∀ y ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun s => Real.tan s - s) ((Real.cos y ^ 2)⁻¹ - 1) y := fun y hy => by
        have hcy : Real.cos y ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩).ne'
        convert (Real.hasDerivAt_tan hcy).fun_sub (hasDerivAt_id' y) using 1
        rw [one_div]
      have hmono : MonotoneOn (fun s => Real.tan s - s) (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun y hy => (hd_tan y ⟨hy.1, lt_of_le_of_lt hy.2 ht.2⟩).continuousAt.continuousWithinAt)
          (fun y hy => (hd_tan y ⟨(interior_subset hy).1, lt_of_le_of_lt (interior_subset hy).2 ht.2⟩).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' := interior_subset hy
            rw [(hd_tan y ⟨hy'.1, lt_of_le_of_lt hy'.2 ht.2⟩).deriv]
            have hcy_pos : 0 < Real.cos y ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy'.1, Real.pi_pos], lt_of_le_of_lt hy'.2 ht.2⟩)
            have hle1 : Real.cos y ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one y, Real.neg_one_le_cos y]
            rw [sub_nonneg]; exact one_le_inv₀ hcy_pos |>.mpr hle1)
      have h0 := hmono (Set.left_mem_Icc.mpr ht.1.le) (Set.right_mem_Icc.mpr ht.1.le) ht.1.le
      simp at h0; linarith
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc_pos] at htan; exact htan
  have hanti : AntitoneOn (fun y => Real.exp (y ^ 2 / 2) * Real.cos y) (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hd t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsin_ge t ht]))
  have hle := hanti (Set.left_mem_Icc.mpr (by positivity)) hx hx.1
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, Real.cos_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(x ^ 2) / 2)).le
  have hcancel : Real.exp (-(x ^ 2) / 2) * (Real.exp (x ^ 2 / 2) * Real.cos x) = Real.cos x := by
    rw [← mul_assoc, ← Real.exp_add, show -(x ^ 2) / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
  linarith

/-- Quartic comparison `0 ≤ exp(-u^2 / 2) - cos u ≤ u^4 / 12` on `[0, π/2]`. -/
lemma exp_neg_half_sq_sub_cos_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    0 ≤ Real.exp (-(u ^ 2) / 2) - Real.cos u ∧ Real.exp (-(u ^ 2) / 2) - Real.cos u ≤ u ^ 4 / 12 := by
  have h1 := cos_le_exp_neg_half_sq (abs_le.mpr ⟨by linarith, hu1⟩)
  refine ⟨by linarith [h1.2], ?_⟩
  -- `exp(-t) ≤ 1 - t + t^2/2 - t^3/6 + t^4/24` for `t = u^2/2 ≥ 0`
  have hexp_up : ∀ t ≥ 0, Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    intro t ht
    -- Chain 4 derivative steps starting from `exp(-x) ≤ 1` for `x ≥ 0`
    have h0 : ∀ x ≥ 0, Real.exp (-x) ≤ 1 := fun x hx => Real.exp_le_one_iff.mpr (by linarith)
    have h1 : ∀ x ≥ 0, 1 - x ≤ Real.exp (-x) := fun x hx => by
      have := Real.add_one_le_exp (-x); linarith
    have h2 : ∀ x ≥ 0, Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := fun x hx => by
      have hd : ∀ y : ℝ, HasDerivAt (fun z => 1 - z + z ^ 2 / 2 - Real.exp (-z))
          (-1 + y + Real.exp (-y)) y := fun y => by
        have ha : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
          convert ((hasDerivAt_id' y).const_sub 1).fun_add ((hasDerivAt_pow 2 y).div_const 2) using 1; ring
        have hb : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
          convert (hasDerivAt_neg y).exp using 1; ring
        convert ha.fun_sub hb using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [interior_Ici] at hy; rw [(hd y).deriv]; linarith [h1 y hy.le])
      have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp at hv; linarith
    have h3 : ∀ x ≥ 0, 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := fun x hx => by
      have hd : ∀ y : ℝ, HasDerivAt (fun z => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))
          (-Real.exp (-y) + (1 - y + y ^ 2 / 2)) y := fun y => by
        have ha : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
          convert (hasDerivAt_neg y).exp using 1; ring
        have hb : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6) (-1 + y - y ^ 2 / 2) y := by
          have h1' : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
            convert ((hasDerivAt_id' y).const_sub 1).fun_add ((hasDerivAt_pow 2 y).div_const 2) using 1; ring
          have h2' : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
            convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
          exact h1'.fun_sub h2'
        convert ha.fun_sub hb using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [interior_Ici] at hy; rw [(hd y).deriv]; linarith [h2 y hy.le])
      have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp at hv; linarith
    have hd : ∀ y : ℝ, HasDerivAt (fun z => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - Real.exp (-z))
        ((-1 + y - y ^ 2 / 2 + y ^ 3 / 6) + Real.exp (-y)) y := fun y => by
      have ha : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24)
          (-1 + y - y ^ 2 / 2 + y ^ 3 / 6) y := by
        have h1' : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
          convert ((hasDerivAt_id' y).const_sub 1).fun_add ((hasDerivAt_pow 2 y).div_const 2) using 1; ring
        have h2' : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
          convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
        have h3' : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (y ^ 3 / 6) y := by
          convert (hasDerivAt_pow 4 y).div_const 24 using 1; ring
        exact (h1'.fun_sub h2').fun_add h3'
      have hb : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        convert (hasDerivAt_neg y).exp using 1; ring
      convert ha.fun_sub hb using 1; ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [interior_Ici] at hy; rw [(hd y).deriv]; linarith [h3 y hy.le])
    have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp at hv; linarith
  -- `cos u ≥ 1 - u^2/2 + u^4/24 - u^6/720` for `u ≥ 0`
  have hcos_lo : ∀ x ≥ 0, 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
    intro x hx
    -- Chain 6 steps from `cos y ≤ 1`:
    have c1 : ∀ y ≥ 0, Real.sin y ≤ y := fun y hy => Real.sin_le hy
    have c2 : ∀ y ≥ 0, 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by linarith [(one_sub_cos_bounds y).2]
    have c3 : ∀ y ≥ 0, y - y ^ 3 / 6 ≤ Real.sin y := fun y hy => by
      have hd : ∀ z : ℝ, HasDerivAt (fun w => Real.sin w - (w - w ^ 3 / 6)) (Real.cos z - (1 - z ^ 2 / 2)) z := fun z => by
        have hb : HasDerivAt (fun w : ℝ => w - w ^ 3 / 6) (1 - z ^ 2 / 2) z := by
          convert (hasDerivAt_id' z).fun_sub ((hasDerivAt_pow 3 z).div_const 6) using 1; ring
        exact (Real.hasDerivAt_sin z).fun_sub hb
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [interior_Ici] at hz; rw [(hd z).deriv]; linarith [c2 z hz.le])
      have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy; simp at hv; linarith
    have c4 : ∀ y ≥ 0, Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := fun y hy => by
      have hd : ∀ z : ℝ, HasDerivAt (fun w => 1 - w ^ 2 / 2 + w ^ 4 / 24 - Real.cos w)
          ((-z + z ^ 3 / 6) + Real.sin z) z := fun z => by
        have ha : HasDerivAt (fun w : ℝ => 1 - w ^ 2 / 2 + w ^ 4 / 24) (-z + z ^ 3 / 6) z := by
          convert ((hasDerivAt_pow 2 z).div_const 2 |>.const_sub 1).fun_add ((hasDerivAt_pow 4 z).div_const 24) using 1; ring
        convert ha.fun_sub (Real.hasDerivAt_cos z) using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [interior_Ici] at hz; rw [(hd z).deriv]; linarith [c3 z hz.le])
      have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy; simp at hv; linarith
    have c5 : ∀ y ≥ 0, Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := fun y hy => by
      have hd : ∀ z : ℝ, HasDerivAt (fun w => w - w ^ 3 / 6 + w ^ 5 / 120 - Real.sin w)
          ((1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) z := fun z => by
        have ha : HasDerivAt (fun w : ℝ => w - w ^ 3 / 6 + w ^ 5 / 120) (1 - z ^ 2 / 2 + z ^ 4 / 24) z := by
          convert ((hasDerivAt_id' z).fun_sub ((hasDerivAt_pow 3 z).div_const 6)).fun_add
            ((hasDerivAt_pow 5 z).div_const 120) using 1; ring
        exact ha.fun_sub (Real.hasDerivAt_sin z)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [interior_Ici] at hz; rw [(hd z).deriv]; linarith [c4 z hz.le])
      have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy; simp at hv; linarith
    have hd : ∀ z : ℝ, HasDerivAt (fun w => Real.cos w - (1 - w ^ 2 / 2 + w ^ 4 / 24 - w ^ 6 / 720))
        ((z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z) z := fun z => by
      have hb : HasDerivAt (fun w : ℝ => 1 - w ^ 2 / 2 + w ^ 4 / 24 - w ^ 6 / 720)
          (-z + z ^ 3 / 6 - z ^ 5 / 120) z := by
        convert (((hasDerivAt_pow 2 z).div_const 2 |>.const_sub 1).fun_add
          ((hasDerivAt_pow 4 z).div_const 24)).fun_sub ((hasDerivAt_pow 6 z).div_const 720) using 1; ring
      convert (Real.hasDerivAt_cos z).fun_sub hb using 1; ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [interior_Ici] at hz; rw [(hd z).deriv]; linarith [c5 z hz.le])
    have hv := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx; simp at hv; linarith
  have he := hexp_up (u ^ 2 / 2) (by positivity)
  have hc := hcos_lo u hu0
  have hpi := pi_lt_hi
  have hu2_lt : u ^ 2 < 112 / 15 := by nlinarith
  have hrem_nn : 0 ≤ u ^ 6 * (7 / 360 - u ^ 2 / 384) := mul_nonneg (pow_nonneg hu0 6) (by linarith)
  have hexp_arg : -(u ^ 2 / 2) = -(u ^ 2) / 2 := by ring
  rw [hexp_arg] at he
  have halg : (1 - u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 - (u ^ 2 / 2) ^ 3 / 6 + (u ^ 2 / 2) ^ 4 / 24) -
      (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) = u ^ 4 / 12 - u ^ 6 * (7 / 360 - u ^ 2 / 384) := by ring
  linarith

/-! ### 3. Gaussian Characteristic Function and Fourier `L^1` Identity -/

/-- Gaussian characteristic function `∫ φ(z) cos(t z) dz = exp(-t^2 / 2)`. -/
lemma integral_stdGaussPdf_mul_cos (t : ℝ) :
    ∫ z : ℝ, stdGaussPdf z * Real.cos (t * z) = Real.exp (-(t ^ 2) / 2) := by
  let g : ℝ → ℝ := fun s => ∫ z : ℝ, stdGaussPdf z * Real.cos (s * z)
  have hg0 : g 0 = 1 := by dsimp [g]; simp [integral_stdGaussPdf]
  have hderiv : ∀ s : ℝ, HasDerivAt g (-s * g s) s := by
    intro s
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u z => stdGaussPdf z * Real.cos (u * z))
      (F' := fun u z => -(stdGaussPdf z * (z * Real.sin (u * z))))
      (x₀ := s) (s := Set.univ) (bound := fun z => stdGaussPdf z * |z|)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun u =>
        (continuous_stdGaussPdf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (integrable_stdGaussPdf.mono'
        (continuous_stdGaussPdf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
          nlinarith [Real.abs_cos_le_one (s * z), stdGaussPdf_nonneg z]))
      ((continuous_stdGaussPdf.mul (continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).neg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z u _ => by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
        nlinarith [Real.abs_sin_le_one (u * z), mul_nonneg (stdGaussPdf_nonneg z) (abs_nonneg z)])
      integrable_stdGaussPdf_mul_abs
      (Filter.Eventually.of_forall fun z u _ => by
        have hlin : HasDerivAt (fun v : ℝ => v * z) z u := by simpa using (hasDerivAt_id' u).mul_const z
        have hcos := (Real.hasDerivAt_cos (u * z)).comp u hlin
        dsimp only [Function.comp_def] at hcos
        convert hcos.const_mul (stdGaussPdf z) using 1; ring)
    have hibp : (∫ z : ℝ, -(stdGaussPdf z * (z * Real.sin (s * z)))) = -s * g s := by
      have hd_prod : ∀ z : ℝ, HasDerivAt (fun x : ℝ => stdGaussPdf x * Real.sin (s * x))
          (-(stdGaussPdf z * (z * Real.sin (s * z))) + s * (stdGaussPdf z * Real.cos (s * z))) z := by
        intro z
        have hpdf : HasDerivAt stdGaussPdf (-z * stdGaussPdf z) z := by
          unfold stdGaussPdf
          have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-z) z := by
            convert ((hasDerivAt_pow 2 z).neg).div_const 2 using 1; ring
          convert hpoly.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (s * x)) (Real.cos (s * z) * s) z := by
          have hlin : HasDerivAt (fun x : ℝ => s * x) s z := by simpa using (hasDerivAt_id' z).const_mul s
          have hc := (Real.hasDerivAt_sin (s * z)).comp z hlin
          dsimp only [Function.comp_def] at hc; exact hc
        convert hpdf.fun_mul hsin using 1; ring
      have hint1 : Integrable (fun z : ℝ => -(stdGaussPdf z * (z * Real.sin (s * z)))) :=
        integrable_stdGaussPdf_mul_abs.mono'
          ((continuous_stdGaussPdf.mul (continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).neg.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
            nlinarith [Real.abs_sin_le_one (s * z), mul_nonneg (stdGaussPdf_nonneg z) (abs_nonneg z)])
      have hint2 : Integrable (fun z : ℝ => stdGaussPdf z * Real.cos (s * z)) :=
        integrable_stdGaussPdf.mono'
          (continuous_stdGaussPdf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
            nlinarith [Real.abs_cos_le_one (s * z), stdGaussPdf_nonneg z])
      have hpdf_top : Filter.Tendsto stdGaussPdf Filter.atTop (nhds 0) := by
        have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num) (0 : ℝ)).tendsto_div_nhds_zero
        have hexp0 : Filter.Tendsto (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
        have hmul := (h.mul hexp0).const_mul (Real.sqrt (2 * Real.pi))⁻¹
        simp only [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z _
        unfold stdGaussPdf
        rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', Real.rpow_zero, one_mul]; congr 2; ring
      have htop : Filter.Tendsto (fun x : ℝ => stdGaussPdf x * Real.sin (s * x)) Filter.atTop (nhds 0) :=
        squeeze_zero_norm (a := stdGaussPdf) (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
          nlinarith [Real.abs_sin_le_one (s * x), stdGaussPdf_nonneg x]) hpdf_top
      have hbot : Filter.Tendsto (fun x : ℝ => stdGaussPdf x * Real.sin (s * x)) Filter.atBot (nhds 0) :=
        squeeze_zero_norm (a := fun x => stdGaussPdf (-x)) (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos x), stdGaussPdf_neg]
          nlinarith [Real.abs_sin_le_one (s * x), stdGaussPdf_nonneg x])
          (hpdf_top.comp Filter.tendsto_neg_atBot_atTop)
      have hftc := integral_of_hasDerivAt_of_tendsto hd_prod (hint1.add (hint2.const_mul s)) hbot htop
      rw [sub_self, integral_add hint1 (hint2.const_mul s), integral_const_mul] at hftc
      dsimp [g]; linarith
    rw [← hibp]; exact hdiff.2
  have hconst : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2) * g u) 0 s := fun s => by
    have he : HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2)) (Real.exp (s ^ 2 / 2) * s) s := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      exact hp.exp
    convert he.fun_mul (hderiv s) using 1; ring
  have heq : Real.exp (t ^ 2 / 2) * g t = Real.exp ((0 : ℝ) ^ 2 / 2) * g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt) (fun s => (hconst s).deriv) t 0
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, one_mul, hg0] at heq
  have hneg : Real.exp (-(t ^ 2) / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg]; exact eq_inv_of_mul_eq_one_right heq

/-- Integrability of `(1 - cos(t x)) / t^2` on `Ioi 0`. -/
lemma integrableOn_one_sub_cos_div_sq (x : ℝ) :
    IntegrableOn (fun t : ℝ => (1 - Real.cos (t * x)) / t ^ 2) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => by rcases le_or_gt t 1 with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1,
      fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩
  rw [hsplit]
  have hmeas : ∀ s : Set ℝ, MeasurableSet s → (∀ t ∈ s, t ≠ 0) →
      AEStronglyMeasurable (fun t : ℝ => (1 - Real.cos (t * x)) / t ^ 2) (volume.restrict s) :=
    fun s hs hne => ContinuousOn.aestronglyMeasurable
      ((continuousOn_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).div
        (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hne t ht))) hs
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := x ^ 2 / 2) (hs := by simp)).mono'
      (hmeas _ measurableSet_Ioc (fun t ht => ht.1.ne')) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn := (one_sub_cos_bounds (t * x)).1
    have hup := (one_sub_cos_bounds (t * x)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (sq_nonneg t)), div_le_iff₀ (sq_pos_of_pos ht.1)]
    have : (t * x) ^ 2 / 2 = x ^ 2 / 2 * t ^ 2 := by ring
    linarith
  · have hpow : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 2
    refine hpow.mono' (hmeas _ measurableSet_Ioi (fun t ht => by linarith [Set.mem_Ioi.mp ht])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have hnn := (one_sub_cos_bounds (t * x)).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (sq_nonneg t)),
      Real.rpow_neg ht_pos.le, show t ^ (2 : ℝ) = t ^ 2 by norm_cast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * x)]) (sq_nonneg t)

/-- Exact identity `∫_{Ioi 0} (1 - exp(-t^2 / 2)) / t^2 dt = √(π / 2)`. -/
lemma integral_one_sub_exp_div_sq :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2 = Real.sqrt (Real.pi / 2) := by
  have hint : IntegrableOn (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) (Set.Ioi 0) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h => by rcases le_or_gt t 1 with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1,
        fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩
    rw [hsplit]
    have hmeas : ∀ s : Set ℝ, MeasurableSet s → (∀ t ∈ s, t ≠ 0) →
        AEStronglyMeasurable (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) (volume.restrict s) :=
      fun s hs hne => ContinuousOn.aestronglyMeasurable
        ((continuousOn_const.sub (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn).div
          (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hne t ht))) hs
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := by simp)).mono'
        (hmeas _ measurableSet_Ioc (fun t ht => ht.1.ne')) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)),
        div_le_iff₀ (sq_pos_of_pos ht.1)]
      linarith
    · have hpow : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
      refine hpow.mono' (hmeas _ measurableSet_Ioi (fun t ht => by linarith [Set.mem_Ioi.mp ht])) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)),
        Real.rpow_neg ht_pos.le, show t ^ (2 : ℝ) = t ^ 2 by norm_cast, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(t ^ 2) / 2)]) (sq_nonneg t)
  -- For any `ε > 0`, FTC on `F(t) = -(1 - exp(-t^2/2)) / t` gives
  -- `∫_{Ioi ε} ((1 - exp(-t^2/2))/t^2 - exp(-t^2/2)) dt = (1 - exp(-ε^2/2)) / ε`
  have hgauss_Ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2) = Real.sqrt (Real.pi / 2) := by
    have h := integral_gaussian_Ioi (1 / 2 : ℝ)
    have heq : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) = fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; congr 1; ring
    rw [heq, h]
    have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hdiv, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (Set.Ioi 0) := by
    have h := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn (s := Set.Ioi 0)
    have heq : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) = fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; congr 1; ring
    rw [heq]; exact h
  have hε_eq : ∀ ε > 0, (∫ t in Set.Ioi ε, (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) -
      (∫ t in Set.Ioi ε, Real.exp (-(t ^ 2) / 2)) = (1 - Real.exp (-(ε ^ 2) / 2)) / ε := by
    intro ε hε
    have hd : ∀ t ∈ Set.Ici ε, HasDerivAt (fun s : ℝ => -(1 - Real.exp (-(s ^ 2) / 2)) / s)
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2 - Real.exp (-(t ^ 2) / 2)) t := fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le hε ht
      have hnum : HasDerivAt (fun s : ℝ => -(1 - Real.exp (-(s ^ 2) / 2)))
          (-t * Real.exp (-(t ^ 2) / 2)) t := by
        have hp : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
          convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
        convert (hp.exp.const_sub 1).fun_neg using 1; ring
      convert hnum.fun_div (hasDerivAt_id' t) ht_pos.ne' using 1
      field_simp [ht_pos.ne']; ring
    have htop : Filter.Tendsto (fun s : ℝ => -(1 - Real.exp (-(s ^ 2) / 2)) / s) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun s : ℝ => 1 / s) ?_ (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
      have hle1 : Real.exp (-(s ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(s ^ 2) / 2)]) (by linarith)
    have hsub_int : IntegrableOn (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2 - Real.exp (-(t ^ 2) / 2))
        (Set.Ioi ε) :=
      (hint.mono_set (Set.Ioi_subset_Ioi hε.le)).sub (hint_exp.mono_set (Set.Ioi_subset_Ioi hε.le))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hd ε (Set.mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
      (fun t ht => hd t (Set.mem_Ioi.mp ht).le) hsub_int htop
    rw [integral_sub (hint.mono_set (Set.Ioi_subset_Ioi hε.le)) (hint_exp.mono_set (Set.Ioi_subset_Ioi hε.le))] at hftc
    rw [neg_div, sub_neg_eq_add, zero_add] at hftc; exact hftc
  -- Let `ε = 1 / (n + 1) → 0+` via DCT on `Ioi 0`
  have htend_Ioi : ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Ioi 0) →
      Filter.Tendsto (fun n : ℕ => ∫ t in Set.Ioi (1 / ((n : ℝ) + 1)), g t)
        Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ), g t)) := fun g hg => by
    have hrew : ∀ n : ℕ, ∫ t in Set.Ioi (1 / ((n : ℝ) + 1)), g t =
        ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (1 / ((n : ℝ) + 1))).indicator g t := fun n => by
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) ?_ hg.norm ?_ ?_
    · intro n; exact hg.aestronglyMeasurable.indicator measurableSet_Ioi
    · intro n; filter_upwards with t
      by_cases ht : t ∈ Set.Ioi (1 / ((n : ℝ) + 1))
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hlt : 1 / ((n : ℝ) + 1) < t := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : 1 < t * (N : ℝ) := by rw [div_lt_iff₀ ht_pos] at hN; linarith
        have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        nlinarith
      exact (Set.indicator_of_mem hlt g).symm
  have htend_lhs : Filter.Tendsto (fun n : ℕ =>
      (∫ t in Set.Ioi (1 / ((n : ℝ) + 1)), (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) -
      (∫ t in Set.Ioi (1 / ((n : ℝ) + 1)), Real.exp (-(t ^ 2) / 2)))
      Filter.atTop (nhds ((∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) -
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2)))) :=
    (htend_Ioi _ hint).sub (htend_Ioi _ hint_exp)
  have htend_rhs : Filter.Tendsto (fun n : ℕ =>
      (1 - Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2) / 2)) / (1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) (fun n => ?_) ?_
    · set ε := (1 : ℝ) / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hle1 : Real.exp (-(ε ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hge : 1 - ε ^ 2 / 2 ≤ Real.exp (-(ε ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(ε ^ 2) / 2); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hε.le), div_le_iff₀ hε]
      nlinarith
    · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [mul_zero] using h0.const_mul (1 / 2 : ℝ)
  have heq_seq : (fun n : ℕ =>
      (∫ t in Set.Ioi (1 / ((n : ℝ) + 1)), (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) -
      (∫ t in Set.Ioi (1 / ((n : ℝ) + 1)), Real.exp (-(t ^ 2) / 2))) =
      (fun n : ℕ => (1 - Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2) / 2)) / (1 / ((n : ℝ) + 1))) :=
    funext fun n => hε_eq _ (by positivity)
  rw [heq_seq] at htend_lhs
  have hdiff0 := tendsto_nhds_unique htend_lhs htend_rhs
  rw [hgauss_Ioi] at hdiff0; linarith

/-- Scaling substitution on `(a, ∞)`: `∫_{Ioi a} f(c t) dt = c⁻¹ * ∫_{Ioi (c a)} f(u) du` for `c > 0`. -/
private lemma setIntegral_comp_mul_left_Ioi (f : ℝ → ℝ) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi a, f (c * t) = c⁻¹ * ∫ u in Set.Ioi (c * a), f u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hind : (Set.Ioi a).indicator (fun t => f (c * t)) =
      fun t => (Set.Ioi (c * a)).indicator f (c * t + 0) := by
    ext t; simp only [add_zero, Set.indicator, Set.mem_Ioi]
    by_cases ht : a < t
    · rw [if_pos ht, if_pos (mul_lt_mul_of_pos_left ht hc)]
    · rw [if_neg ht, if_neg (fun h => ht (lt_of_mul_lt_mul_left h hc.le))]
  rw [hind, integral_comp_affine ((Set.Ioi (c * a)).indicator f) c 0, abs_of_pos hc]

private lemma integrableOn_finset_sum_set {ι : Type*} (s : Finset ι) (S : Set ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma setIntegral_finset_sum_set {ι : Type*} (s : Finset ι) (S : Set ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ t in S, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in S, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrableOn_finset_sum_set s S f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Exact Fourier `L^1` identity `|x| = (2 / π) ∫_{Ioi 0} (1 - cos(t x)) / t^2 dt`. -/
lemma abs_eq_fourier_integral (x : ℝ) :
    |x| = (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * x)) / t ^ 2 := by
  set c0 := ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ 2
  have hscale : ∀ y : ℝ, ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * y)) / t ^ 2 = c0 * |y| := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have habs_pos : 0 < |y| := abs_pos.mpr hy
      have hcos_abs : ∀ t : ℝ, Real.cos (t * y) = Real.cos (|y| * t) := fun t => by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h, mul_comm]
        · rw [abs_of_neg h, show (-y) * t = -(t * y) by ring, Real.cos_neg]
      simp_rw [hcos_abs]
      have hsub := setIntegral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 habs_pos
      rw [mul_zero] at hsub
      have hrew : (fun t : ℝ => (1 - Real.cos (|y| * t)) / (|y| * t) ^ 2) =
          fun t : ℝ => (|y| ^ 2)⁻¹ * ((1 - Real.cos (|y| * t)) / t ^ 2) := by
        ext t; field_simp [habs_pos.ne']
      rw [hrew, integral_const_mul] at hsub
      have hmul := congr_arg (fun v => |y| ^ 2 * v) hsub
      rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos habs_pos).ne', one_mul] at hmul
      rw [hmul]; field_simp [habs_pos.ne']; rfl
  -- Evaluate `c0 = π / 2` by integrating `hscale z` against `stdGaussPdf z` and applying Fubini/Tonelli
  have hc0_eq : c0 = Real.pi / 2 := by
    let F : ℝ × ℝ → ℝ := fun p => stdGaussPdf p.1 * ((1 - Real.cos (p.2 * p.1)) / p.2 ^ 2)
    have hF_int : Integrable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hmeas : AEStronglyMeasurable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have h1 : AEStronglyMeasurable F ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
          ContinuousOn.aestronglyMeasurable
            ((continuous_stdGaussPdf.comp continuous_fst).continuousOn.mul
              ((continuousOn_const.sub (Real.continuous_cos.comp (continuous_snd.mul continuous_fst)).continuousOn).div
                ((continuous_snd.pow 2).continuousOn) (fun p hp => pow_ne_zero 2 (Set.mem_Ioi.mp hp.2).ne')))
            (MeasurableSet.univ.prod measurableSet_Ioi)
        have hvol : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) =
            ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hvol]; exact h1
      rw [MeasureTheory.integrable_prod_iff hmeas]
      constructor
      · refine Filter.Eventually.of_forall fun z => ?_
        exact (integrableOn_one_sub_cos_div_sq z).const_mul (stdGaussPdf z)
      · have heq : (fun z : ℝ => ∫ t in Set.Ioi (0 : ℝ), ‖F (z, t)‖) = fun z => c0 * (stdGaussPdf z * |z|) := by
          ext z
          have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ‖F (z, t)‖ = stdGaussPdf z * ((1 - Real.cos (t * z)) / t ^ 2) := fun t _ =>
            abs_of_nonneg (mul_nonneg (stdGaussPdf_nonneg z) (div_nonneg (one_sub_cos_bounds _).1 (sq_nonneg t)))
          rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hscale z]; ring
        rw [heq]; exact integrable_stdGaussPdf_mul_abs.const_mul c0
    have hswap := MeasureTheory.integral_integral_swap (f := fun z t => F (z, t)) hF_int
    have hlhs : (∫ z : ℝ, ∫ t in Set.Ioi (0 : ℝ), F (z, t)) = c0 * mu := by
      have h1 : ∀ z : ℝ, (∫ t in Set.Ioi (0 : ℝ), F (z, t)) = c0 * (stdGaussPdf z * |z|) := fun z => by
        dsimp [F]; rw [integral_const_mul, hscale z]; ring
      simp_rw [h1]; rw [integral_const_mul, integral_stdGaussPdf_mul_abs]
    have hrhs : (∫ t in Set.Ioi (0 : ℝ), ∫ z : ℝ, F (z, t)) = Real.sqrt (Real.pi / 2) := by
      have h1 : ∀ t : ℝ, (∫ z : ℝ, F (z, t)) = (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2 := fun t => by
        dsimp [F]
        have hrew : (fun z : ℝ => stdGaussPdf z * ((1 - Real.cos (t * z)) / t ^ 2)) =
            fun z => (stdGaussPdf z - stdGaussPdf z * Real.cos (t * z)) / t ^ 2 := by ext z; ring
        have hint_cos : Integrable (fun z : ℝ => stdGaussPdf z * Real.cos (t * z)) :=
          integrable_stdGaussPdf.mono'
            (continuous_stdGaussPdf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos z)]
              nlinarith [Real.abs_cos_le_one (t * z), stdGaussPdf_nonneg z])
        rw [hrew, integral_div, integral_sub integrable_stdGaussPdf hint_cos,
          integral_stdGaussPdf, integral_stdGaussPdf_mul_cos]
      simp_rw [h1]; exact integral_one_sub_exp_div_sq
    rw [hlhs, hrhs] at hswap
    unfold mu at hswap
    have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hmul := congr_arg (fun v => v * Real.sqrt (Real.pi / 2)) hswap
    have hprod : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]; field_simp [Real.pi_pos.ne']; simp
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2) = Real.pi / 2 :=
      Real.mul_self_sqrt (by positivity)
    rw [mul_assoc, hprod, mul_one, hsq] at hmul; exact hmul
  rw [hscale x, hc0_eq]
  field_simp [Real.pi_pos.ne']

/-- Characteristic function of a Rademacher sum: `E[cos(t ∑ b_i X_i)] = ∏ cos(b_i t)`. -/
lemma expect_cos_rademacher : ∀ (n : ℕ) (b : Fin n → ℝ) (t : ℝ),
    expect (fun x : BoolCube n => Real.cos (t * ∑ i : Fin n, b i * bitSign (x i))) =
    ∏ i : Fin n, Real.cos (b i * t) := by
  intro n
  induction n with
  | zero =>
    intro b t; simp [expect_const]
  | succ n ih =>
    intro b t
    let b0 := b 0
    let b' : Fin n → ℝ := fun j => b j.succ
    let e : Bool × BoolCube n ≃ BoolCube (n + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun j => x j.succ)
        left_inv := fun ⟨a, y⟩ => by ext <;> simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hsplit : expect (fun x : BoolCube (n + 1) => Real.cos (t * ∑ i : Fin (n + 1), b i * bitSign (x i))) =
        Real.cos (b0 * t) * expect (fun y : BoolCube n => Real.cos (t * ∑ j : Fin n, b' j * bitSign (y j))) := by
      unfold expect
      rw [pow_succ, mul_inv, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [← Finset.sum_add_distrib]
      have hpair : ∀ y : BoolCube n,
          Real.cos (t * ∑ i : Fin (n + 1), b i * bitSign (e (true, y) i)) +
          Real.cos (t * ∑ i : Fin (n + 1), b i * bitSign (e (false, y) i)) =
          2 * Real.cos (b0 * t) * Real.cos (t * ∑ j : Fin n, b' j * bitSign (y j)) := fun y => by
        have hT : t * ∑ i : Fin (n + 1), b i * bitSign (e (true, y) i) =
            (t * ∑ j : Fin n, b' j * bitSign (y j)) + b0 * t := by
          rw [Fin.sum_univ_succ]; simp [e, b0, b', bitSign]; ring
        have hF : t * ∑ i : Fin (n + 1), b i * bitSign (e (false, y) i) =
            (t * ∑ j : Fin n, b' j * bitSign (y j)) - b0 * t := by
          rw [Fin.sum_univ_succ]; simp [e, b0, b', bitSign]; ring
        rw [hT, hF, Real.cos_add, Real.cos_sub]; ring
      simp_rw [hpair, ← Finset.mul_sum]; ring
    rw [hsplit, ih b' t, Fin.prod_univ_succ]

/-- Exact Fourier difference formula:
    `E|∑ b_i X_i| - μ = (2 / π) ∫_{Ioi 0} (exp(-t^2 / 2) - ∏ cos(b_i t)) / t^2 dt`. -/
lemma expect_rademacher_sub_mu_eq {n : ℕ} (b : Fin n → ℝ) :
    expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) - mu =
    (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 := by
  have hrad : expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 := by
    have hpt : (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) =
        fun x => (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * ∑ i, b i * bitSign (x i))) / t ^ 2 :=
      funext fun x => abs_eq_fourier_integral _
    rw [hpt, expect_mul_left]; congr 1
    unfold expect
    rw [← setIntegral_finset_sum_set _ _ _ (fun x _ => integrableOn_one_sub_cos_div_sq _), ← integral_const_mul]
    congr 1; ext t
    rw [← expect_cos_rademacher n b t]
    unfold expect
    have hcard : (∑ _x : BoolCube n, (1 : ℝ)) = (2 : ℝ) ^ n := by simp [BoolCube]
    have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hcard]
    field_simp [h1]
  have hmu : mu = (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2 := by
    rw [integral_one_sub_exp_div_sq]
    unfold mu
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div Real.pi_pos.le]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h2, hpi]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt Real.pi_pos.le]; ring
  have hint_rad : IntegrableOn (fun t : ℝ => (1 - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2) (Set.Ioi 0) := by
    have h := (integrableOn_finset_sum_set (Finset.univ : Finset (BoolCube n)) (Set.Ioi 0)
      (fun x t => (1 - Real.cos (t * ∑ i : Fin n, b i * bitSign (x i))) / t ^ 2)
      (fun x _ => integrableOn_one_sub_cos_div_sq (∑ i : Fin n, b i * bitSign (x i)))).const_mul ((2 : ℝ) ^ n)⁻¹
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    rw [← expect_cos_rademacher n b t]; unfold expect
    have hcard : (∑ _x : BoolCube n, (1 : ℝ)) = (2 : ℝ) ^ n := by simp [BoolCube]
    have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hcard]; field_simp [h1]
  have hint_exp : IntegrableOn (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) (Set.Ioi 0) := by
    -- Same as in `integral_one_sub_exp_div_sq`
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h => by rcases le_or_gt t 1 with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1,
        fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩
    rw [hsplit]
    have hmeas : ∀ s : Set ℝ, MeasurableSet s → (∀ t ∈ s, t ≠ 0) →
        AEStronglyMeasurable (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) (volume.restrict s) :=
      fun s hs hne => ContinuousOn.aestronglyMeasurable
        ((continuousOn_const.sub (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn).div
          (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hne t ht))) hs
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := by simp)).mono'
        (hmeas _ measurableSet_Ioc (fun t ht => ht.1.ne')) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)),
        div_le_iff₀ (sq_pos_of_pos ht.1)]; linarith
    · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).mono'
        (hmeas _ measurableSet_Ioi (fun t ht => by linarith [Set.mem_Ioi.mp ht])) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)),
        Real.rpow_neg ht_pos.le, show t ^ (2 : ℝ) = t ^ 2 by norm_cast, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(t ^ 2) / 2)]) (sq_nonneg t)
  rw [hrad, hmu, ← mul_sub, ← integral_sub hint_rad hint_exp]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_); ring

/-! ### 4. Basel / Post-Zero Peak Series and Weighted AM-GM -/

/-- `∑' j : ℕ, 1 / ((j + 1 : ℝ) * π)^2 = 1 / 6`. -/
lemma hasSum_inv_sq_mul_pi :
    HasSum (fun j : ℕ => (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2) (1 / 6) := by
  have hz : HasSum (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two
    simpa using h
  have hmul := hz.div_const (Real.pi ^ 2)
  have hval : Real.pi ^ 2 / 6 / Real.pi ^ 2 = 1 / 6 := by field_simp [Real.pi_pos.ne']
  rw [hval] at hmul
  refine hmul.congr_fun fun j => ?_
  rw [mul_pow, div_div]

/-- `∑' j : ℕ, 1 / (2 j + 1)^2 = π^2 / 8`. -/
lemma hasSum_inv_odd_sq :
    HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have heven : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have h := hasSum_zeta_two.div_const 4
    have hval : Real.pi ^ 2 / 6 / 4 = Real.pi ^ 2 / 24 := by ring
    rw [hval] at h
    refine h.congr_fun fun j => ?_
    push_cast; rw [mul_pow, div_div]; ring
  have hs_odd : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
    exact hasSum_zeta_two.summable.comp_injective
      (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun a b h => by dsimp only at h; omega)
  have hsum_eq := heven.tsum_eq
  have htot := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) heven.summable hs_odd
  rw [hasSum_zeta_two.tsum_eq, hsum_eq] at htot
  have hodd_val : ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
  rw [← hodd_val]; exact hs_odd.hasSum

/-- Exact partial-fraction sum `∑' j : ℕ, 3 / (((j + 1) * π)^2 - π^2 / 4)^2 = K_π`. -/
lemma hasSum_post_zero_Kpi :
    HasSum (fun j : ℕ => 3 / ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 - Real.pi ^ 2 / 4) ^ 2) Kpi := by
  -- `3 / (((j+1)π)^2 - π^2/4)^2 = (12 / π^4) * (1/(2j+1)^2 + 1/(2j+3)^2 - 1/(2j+1) + 1/(2j+3))`
  have h1 := hasSum_inv_odd_sq
  have h2 : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8 - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2)).mpr h1
    simpa using h
  have htel : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j + 3 : ℕ) : ℝ) - 1 / ((2 * j + 1 : ℕ) : ℝ)) (-1) := by
    have hpos_tel : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 / ((2 * j + 3 : ℕ) : ℝ)) =
            1 - 1 / ((2 * N + 1 : ℕ) : ℝ) := by
          intro N; induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have hstep : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
            rw [hstep]; ring
        simp_rw [hsum]
        have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_mono (fun N => by push_cast; linarith) tendsto_natCast_atTop_atTop)
        simpa using h0.const_sub 1
      · intro j
        have h1' : (0 : ℝ) < (2 * j + 1 : ℕ) := by positivity
        have h2' : ((2 * j + 1 : ℕ) : ℝ) ≤ (2 * j + 3 : ℕ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * j + 3)
        have := one_div_le_one_div_of_le h1' h2'; linarith
    simpa using hpos_tel.neg
  have hcomb := ((h1.add h2).add htel).mul_left (12 / Real.pi ^ 4)
  have hval : 12 / Real.pi ^ 4 * (Real.pi ^ 2 / 8 + (Real.pi ^ 2 / 8 - 1) + -1) = Kpi := by
    unfold Kpi; ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun j => ?_
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2j1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2j3 : ((2 * j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hstep : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [hstep]
  have hden : (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 - Real.pi ^ 2 / 4 =
      Real.pi ^ 2 / 4 * (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [hden]
  field_simp [hpi, h2j1, h2j3]
  push_cast; ring

/-- Weighted AM-GM for `∏ |c_i| ≤ ∑ w_i |c_i|^{1 / w_i}` when `∑ w_i = 1`, `w_i > 0`. -/
lemma prod_le_sum_rpow_of_weights {n : ℕ} {w c : Fin n → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hc_nn : ∀ i, 0 ≤ c i) :
    ∏ i : Fin n, c i ≤ ∑ i : Fin n, w i * (c i) ^ (1 / w i) := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i => (c i) ^ (1 / w i))
    (fun i _ => (hw_pos i).le) hw_sum (fun i _ => Real.rpow_nonneg (hc_nn i) _)
  refine le_trans (le_of_eq ?_) h
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (hc_nn i), one_div_mul_cancel (hw_pos i).ne', Real.rpow_one]

/-- Gaussian second-moment integral `∫_{Ioi 0} t^2 exp(-a t^2 / 2) dt = √(π / 2) * a^(-3/2)` for `a > 0`. -/
lemma integral_Ioi_sq_mul_exp_neg_half {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(a * t ^ 2) / 2) =
    Real.sqrt (Real.pi / 2) * a ^ (-(3 : ℝ) / 2) := by
  -- Change of variables `u = √a * t`, then `∫_{Ioi 0} u^2 exp(-u^2/2) du = √(π/2)` (half of `∫_ℝ u^2 φ = 1`)
  have hstd : ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-(u ^ 2) / 2) = Real.sqrt (Real.pi / 2) := by
    have hsym : ∫ u in Set.Iio (0 : ℝ), u ^ 2 * Real.exp (-(u ^ 2) / 2) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-(u ^ 2) / 2) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext u; simp [Set.mem_Iio]
      have h := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ 2) / 2)) (Set.Ioi 0)
      rw [hpre] at h; rw [← h]
      refine setIntegral_congr_fun measurableSet_Iio fun u _ => by simp
    have hint : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ 2) / 2)) := by
      have h := (integrable_stdGaussPdf_mul_pow 2).const_mul (Real.sqrt (2 * Real.pi))
      refine h.congr (Filter.Eventually.of_forall fun u => ?_)
      unfold stdGaussPdf
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    have htot : ∫ u : ℝ, u ^ 2 * Real.exp (-(u ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
      have h := integral_stdGaussPdf_mul_sq
      unfold stdGaussPdf at h
      have heq : (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) * u ^ 2) =
          fun u => (Real.sqrt (2 * Real.pi))⁻¹ * (u ^ 2 * Real.exp (-(u ^ 2) / 2)) := by ext u; ring
      rw [heq, integral_const_mul] at h
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hmul := congr_arg (fun v => Real.sqrt (2 * Real.pi) * v) h
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at hmul; exact hmul
    have hsplit : ∫ u : ℝ, u ^ 2 * Real.exp (-(u ^ 2) / 2) =
        (∫ u in Set.Iio (0 : ℝ), u ^ 2 * Real.exp (-(u ^ 2) / 2)) +
        (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-(u ^ 2) / 2)) := by
      rw [← setIntegral_univ, ← setIntegral_union
        (Set.disjoint_left.mpr fun u h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2])
        measurableSet_Ioi hint.integrableOn hint.integrableOn]
      refine setIntegral_congr_set ?_
      have hdiff : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = {0} := by
        ext u; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff, not_or, not_lt]
        exact ⟨fun h => le_antisymm h.2 h.1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
      rw [ae_eq_set]; exact ⟨by rw [hdiff, Real.volume_singleton], by simp⟩
    rw [htot, hsym] at hsplit
    have hsqrt : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div Real.pi_pos.le]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hsub := setIntegral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ 2) / 2)) 0 (Real.sqrt_pos.mpr ha)
  rw [mul_zero, hstd] at hsub
  have hrew : (fun t : ℝ => (Real.sqrt a * t) ^ 2 * Real.exp (-((Real.sqrt a * t) ^ 2) / 2)) =
      fun t => a * (t ^ 2 * Real.exp (-(a * t ^ 2) / 2)) := by
    ext t; rw [mul_pow, Real.sq_sqrt ha.le]; ring
  rw [hrew, integral_const_mul] at hsub
  have hmul := congr_arg (fun v => a⁻¹ * v) hsub
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hmul
  rw [hmul]
  have hpow : a⁻¹ * (Real.sqrt a)⁻¹ = a ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
    congr 1; norm_num
  calc a⁻¹ * ((Real.sqrt a)⁻¹ * Real.sqrt (Real.pi / 2))
      = Real.sqrt (Real.pi / 2) * (a⁻¹ * (Real.sqrt a)⁻¹) := by ring
    _ = Real.sqrt (Real.pi / 2) * a ^ (-(3 : ℝ) / 2) := by rw [hpow]

/-! ### 5. Theorem 3 Part 1: Adaptive Fourth-Power Rademacher Bound -/

/-- Monotonicity and `0+` limit of `C_F` on `(0, 1)`. -/
lemma CF_strictMonoOn_and_limit :
    StrictMonoOn CF (Set.Ioo 0 1) ∧
    Filter.Tendsto CF (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 / 12 : ℝ) * mu)) ∧
    (5 / 12 : ℝ) * mu < 0.33246 := by
  have hmu_pos : 0 < mu := by unfold mu; positivity
  -- Term 1: `b0 ↦ mu / (12 * (1 - b0^2)^(3/2))` is strictly increasing on `(0, 1)`
  have hm1 : StrictMonoOn (fun b0 : ℝ => mu / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2))) (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hlt : 1 - y ^ 2 < 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
    have hpow : (1 - y ^ 2) ^ ((3 : ℝ) / 2) < (1 - x ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow h1y.le hlt (by norm_num)
    exact div_lt_div_of_pos_left hmu_pos (by positivity) (by linarith)
  -- Term 2: `t ↦ t * exp(-t^2/2)` is strictly decreasing on `[1, ∞)`, and `b0 ↦ π/(2 b0)` is strictly decreasing into `(π/2, ∞) ⊂ [1, ∞)`
  have hm2 : StrictMonoOn (fun b0 : ℝ => 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * b0)) *
      Real.exp (-((Real.pi / (2 * b0)) ^ 2) / 2)) (Set.Ioo 0 1) := by
    have hte_anti : StrictAntiOn (fun t : ℝ => t * Real.exp (-(t ^ 2) / 2)) (Set.Ioi 1) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * Real.exp (-(s ^ 2) / 2))
          ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) t := fun t => by
        have hp : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
          convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
        convert (hasDerivAt_id' t).fun_mul hp.exp using 1; ring
      apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ioi] at ht; rw [(hd t).deriv]
        have ht1 : 1 < t := ht
        exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
    intro x hx y hy hxy
    have hpi := pi_gt_lo
    have htx : 1 < Real.pi / (2 * x) := by rw [one_lt_div (by linarith [hx.1])]; linarith [hx.2]
    have hty : 1 < Real.pi / (2 * y) := by rw [one_lt_div (by linarith [hy.1])]; linarith [hy.2]
    have ht_lt : Real.pi / (2 * y) < Real.pi / (2 * x) :=
      div_lt_div_of_pos_left Real.pi_pos (by linarith [hx.1]) (by linarith)
    have hanti' : Real.pi / (2 * x) * Real.exp (-((Real.pi / (2 * x)) ^ 2) / 2) <
        Real.pi / (2 * y) * Real.exp (-((Real.pi / (2 * y)) ^ 2) / 2) :=
      hte_anti (Set.mem_Ioi.mpr hty) (Set.mem_Ioi.mpr htx) ht_lt
    have hconst : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
    have h1 := mul_lt_mul_of_pos_left hanti' hconst
    change 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * x)) * Real.exp (-((Real.pi / (2 * x)) ^ 2) / 2) <
      2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * y)) * Real.exp (-((Real.pi / (2 * y)) ^ 2) / 2)
    simpa only [mul_assoc] using h1
  -- Term 3: `b0 ↦ 2 * mu * (1 / 6 + Kpi * b0 ^ 2)` is strictly increasing on `(0, 1)`
  have hm3 : StrictMonoOn (fun b0 : ℝ => 2 * mu * (1 / 6 + Kpi * b0 ^ 2)) (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    have hK := Kpi_pos
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
    change 2 * mu * (1 / 6 + Kpi * x ^ 2) < 2 * mu * (1 / 6 + Kpi * y ^ 2)
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * mu) hK]
  have hmono : StrictMonoOn CF (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    unfold CF
    linarith [hm1 hx hy hxy, hm2 hx hy hxy, hm3 hx hy hxy]
  -- Limit as `b0 → 0+`
  have hlim : Filter.Tendsto CF (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 / 12 : ℝ) * mu)) := by
    have h1 : Filter.Tendsto (fun b0 : ℝ => mu / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (mu / 12)) := by
      have hcont : ContinuousAt (fun b0 : ℝ => mu / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2))) 0 := by
        refine continuousAt_const.div (continuousAt_const.mul ?_) (by norm_num : (12 : ℝ) * (1 - (0 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0)
        exact ((continuousAt_const.sub (continuous_pow 2).continuousAt).rpow continuousAt_const
          (Or.inl (by norm_num : (1 : ℝ) - (0 : ℝ) ^ 2 ≠ 0)))
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    have h2 : Filter.Tendsto (fun b0 : ℝ => 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * b0)) *
        Real.exp (-((Real.pi / (2 * b0)) ^ 2) / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht_top : Filter.Tendsto (fun b0 : ℝ => Real.pi / (2 * b0)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        have hinv : Filter.Tendsto (fun b0 : ℝ => b0⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
          tendsto_inv_nhdsGT_zero
        have heq : (fun b0 : ℝ => Real.pi / (2 * b0)) = fun b0 => (Real.pi / 2) * b0⁻¹ := by ext b0; ring
        rw [heq]; exact Filter.Tendsto.const_mul_atTop (by positivity) hinv
      have hte0 : Filter.Tendsto (fun t : ℝ => t * Real.exp (-(t ^ 2) / 2)) Filter.atTop (nhds 0) := by
        have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num) (1 : ℝ)).tendsto_div_nhds_zero
        have hexp0 : Filter.Tendsto (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
        have hmul := h.mul hexp0
        simp only [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z _
        rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', Real.rpow_one]; congr 2; ring
      have hcomp := (hte0.comp ht_top).const_mul (2 * (2 / Real.pi) ^ 5)
      simp only [mul_zero] at hcomp
      exact hcomp.congr (fun b0 => by dsimp only [Function.comp_def]; ring)
    have h3 : Filter.Tendsto (fun b0 : ℝ => 2 * mu * (1 / 6 + Kpi * b0 ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (mu / 3)) := by
      have hcont : ContinuousAt (fun b0 : ℝ => 2 * mu * (1 / 6 + Kpi * b0 ^ 2)) 0 :=
        continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul (continuous_pow 2).continuousAt))
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      convert h using 2; ring
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    · ext b0; unfold CF; ring
    · congr 1; ring
  have hlt : (5 / 12 : ℝ) * mu < 0.33246 := by
    have := mu_lt_hi; linarith
  exact ⟨hmono, hlim, hlt⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 3, Part 1 (`thm:rademacher` adaptive bound)**:
    For any unit vector `b ∈ ℝ^n` with `max_i |b_i| ≤ b_0 < 1`,
    `E|∑ b_i X_i| ≤ μ + C_F(b_0) ∑ b_i^4`. -/
theorem thm_rademacher_adaptive {n : ℕ} (b : Fin n → ℝ) (hb_unit : ∑ i : Fin n, b i ^ 2 = 1)
    {b0 : ℝ} (hb0_pos : 0 < b0) (hb0_lt1 : b0 < 1) (hb_le : ∀ i : Fin n, |b i| ≤ b0) :
    expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤
    mu + CF b0 * ∑ i : Fin n, b i ^ 4 := by
  -- Step 0: Pass to strictly positive coordinates `S := Finset.univ.filter (fun i => b i ≠ 0)`
  let S : Finset (Fin n) := Finset.univ.filter (fun i => b i ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ i : Fin n, b i = 0 := fun i => by
      by_contra hne; exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hall] at hb_unit
  have hS_sum2 : ∑ i ∈ S, b i ^ 2 = 1 := by
    rw [← hb_unit, ← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => b i ≠ 0) Finset.univ)]
    intro i _ hi; simp [S] at hi; simp [hi]
  have hS_sum4 : ∑ i ∈ S, b i ^ 4 = ∑ i : Fin n, b i ^ 4 := by
    rw [Finset.sum_subset (Finset.filter_subset (fun i : Fin n => b i ≠ 0) Finset.univ)]
    intro i _ hi; simp [S] at hi; simp [hi]
  have hS_prod : ∀ t : ℝ, ∏ i : Fin n, Real.cos (b i * t) = ∏ i ∈ S, Real.cos (|b i| * t) := fun t => by
    rw [← Finset.prod_subset (Finset.filter_subset (fun i : Fin n => b i ≠ 0) Finset.univ)]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rcases le_or_gt 0 (b i) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg]
    · intro i _ hi; simp [S] at hi; simp [hi]
  -- Define `b_* = max_{i ∈ S} |b i| ∈ (0, b_0]` and `t_* = π / (2 b_*) ≥ t_0 = π / (2 b_0) > 1`
  set bstar := S.sup' hS_ne (fun i => |b i|)
  have hbstar_pos : 0 < bstar := by
    obtain ⟨i0, hi0⟩ := hS_ne
    have hne : b i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
    exact lt_of_lt_of_le (abs_pos.mpr hne) (Finset.le_sup' (fun i => |b i|) hi0)
  have hbstar_le : bstar ≤ b0 := Finset.sup'_le hS_ne _ fun i _ => hb_le i
  set tstar := Real.pi / (2 * bstar)
  set t0 := Real.pi / (2 * b0)
  have hpi := pi_gt_lo
  have ht0_gt1 : 1 < t0 := by dsimp [t0]; rw [one_lt_div (by linarith)]; linarith
  have ht0_le_tstar : t0 ≤ tstar := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have htstar_pos : 0 < tstar := by linarith
  set Q := ∑ i : Fin n, b i ^ 4
  have hQ_ge_bstar4 : bstar ^ 4 ≤ Q := by
    obtain ⟨i0, hi0, hi0_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun i => |b i|)
    have h1 : bstar ^ 4 = b i0 ^ 4 := by
      dsimp [bstar]; rw [hi0_eq]; have : |b i0| ^ 4 = (|b i0| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [h1]; exact Finset.single_le_sum (f := fun i : Fin n => b i ^ 4) (fun i _ => by positivity) (Finset.mem_univ i0)
  -- Split `expect_rademacher_sub_mu_eq` into `Ioc 0 tstar` and `Ioi tstar`
  rw [← sub_le_iff_le_add', expect_rademacher_sub_mu_eq]
  have hint_diff : IntegrableOn (fun t : ℝ => (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2) (Set.Ioi 0) := by
    -- Difference of the two integrable functions from `expect_rademacher_sub_mu_eq`
    have h1 : IntegrableOn (fun t : ℝ => (1 - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2) (Set.Ioi 0) := by
      have h := (integrableOn_finset_sum_set (Finset.univ : Finset (BoolCube n)) (Set.Ioi 0)
        (fun x t => (1 - Real.cos (t * ∑ i : Fin n, b i * bitSign (x i))) / t ^ 2)
        (fun x _ => integrableOn_one_sub_cos_div_sq (∑ i : Fin n, b i * bitSign (x i)))).const_mul ((2 : ℝ) ^ n)⁻¹
      refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
      rw [← expect_cos_rademacher n b t]; unfold expect
      have hcard : (∑ _x : BoolCube n, (1 : ℝ)) = (2 : ℝ) ^ n := by simp [BoolCube]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hcard]; field_simp [h2n]
    have h2 : IntegrableOn (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) (Set.Ioi 0) := by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h => by rcases le_or_gt t 1 with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1,
          fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩
      rw [hsplit]
      have hmeas : ∀ s : Set ℝ, MeasurableSet s → (∀ t ∈ s, t ≠ 0) →
          AEStronglyMeasurable (fun t : ℝ => (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) (volume.restrict s) :=
        fun s hs hne => ContinuousOn.aestronglyMeasurable
          ((continuousOn_const.sub (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn).div
            (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hne t ht))) hs
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := by simp)).mono'
          (hmeas _ measurableSet_Ioc (fun t ht => ht.1.ne')) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
          have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)),
          div_le_iff₀ (sq_pos_of_pos ht.1)]; linarith
      · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).mono'
          (hmeas _ measurableSet_Ioi (fun t ht => by linarith [Set.mem_Ioi.mp ht])) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t)),
          Real.rpow_neg ht_pos.le, show t ^ (2 : ℝ) = t ^ 2 by norm_cast, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(t ^ 2) / 2)]) (sq_nonneg t)
    exact (h1.sub h2).congr_fun (fun t _ => by
      dsimp only [Pi.sub_apply]
      have hprod : ∏ i : Fin n, Real.cos (t * b i) = ∏ i : Fin n, Real.cos (b i * t) :=
        Finset.prod_congr rfl fun i _ => by rw [mul_comm]
      rw [← hprod]; ring) measurableSet_Ioi
  have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc 0 tstar ∪ Set.Ioi tstar := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => by rcases le_or_gt t tstar with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1,
      fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩
  rw [hsplit_Ioi, setIntegral_union
    (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, Set.mem_Ioi.mp h2])
    measurableSet_Ioi (hint_diff.mono_set (show Set.Ioc (0 : ℝ) tstar ⊆ Set.Ioi 0 from fun t ht => ht.1))
    (hint_diff.mono_set (Set.Ioi_subset_Ioi htstar_pos.le)), mul_add]
  -- **Region 1: `[0, t_*]`** bounded by `mu / (12 * (1 - b0^2)^(3/2)) * Q`
  have hreg1 : (2 / Real.pi) * ∫ t in Set.Ioc 0 tstar,
      (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 ≤
      mu / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2)) * Q := by
    -- Pointwise telescoping on `(0, t_*]`: `exp(-t^2/2) - ∏ cos(b_i t) ≤ (t^4 / 12) * ∑ b_i^4 exp(-(1 - b_i^2) t^2 / 2)`
    have htele : ∀ t ∈ Set.Ioc (0 : ℝ) tstar,
        Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t) ≤
        (t ^ 4 / 12) * ∑ i : Fin n, b i ^ 4 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2) := by
      intro t ht
      -- General telescoping lemma: for `0 ≤ c_i ≤ e_i` on a Finset `T`,
      -- `∏ e_i - ∏ c_i ≤ ∑_{i ∈ T} (e_i - c_i) * ∏_{j ≠ i} e_j`
      have hprod_tele : ∀ (T : Finset (Fin n)) (e c : Fin n → ℝ),
          (∀ i ∈ T, 0 ≤ c i) → (∀ i ∈ T, c i ≤ e i) →
          ∏ i ∈ T, e i - ∏ i ∈ T, c i ≤ ∑ i ∈ T, (e i - c i) * ∏ j ∈ T.erase i, e j := by
        intro T e c hc_nn hce
        induction T using Finset.induction with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
          have ha_nn : 0 ≤ c a := hc_nn a (Finset.mem_insert_self a T)
          have ha_le : c a ≤ e a := hce a (Finset.mem_insert_self a T)
          have he_nn : ∀ i ∈ T, 0 ≤ e i := fun i hi => le_trans (hc_nn i (Finset.mem_insert_of_mem hi)) (hce i (Finset.mem_insert_of_mem hi))
          have hT_ih := ih (fun i hi => hc_nn i (Finset.mem_insert_of_mem hi)) (fun i hi => hce i (Finset.mem_insert_of_mem hi))
          have h1 : e a * ∏ i ∈ T, e i - c a * ∏ i ∈ T, c i =
              (e a - c a) * ∏ i ∈ T, e i + c a * (∏ i ∈ T, e i - ∏ i ∈ T, c i) := by ring
          rw [h1, Finset.erase_insert ha]
          have h2 : c a * (∏ i ∈ T, e i - ∏ i ∈ T, c i) ≤
              e a * ∑ i ∈ T, (e i - c i) * ∏ j ∈ T.erase i, e j := by
            have hsum_nn : 0 ≤ ∑ i ∈ T, (e i - c i) * ∏ j ∈ T.erase i, e j :=
              Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hce i (Finset.mem_insert_of_mem hi)))
                (Finset.prod_nonneg fun j hj => he_nn j (Finset.mem_of_mem_erase hj))
            calc c a * (∏ i ∈ T, e i - ∏ i ∈ T, c i)
                ≤ c a * ∑ i ∈ T, (e i - c i) * ∏ j ∈ T.erase i, e j := mul_le_mul_of_nonneg_left hT_ih ha_nn
              _ ≤ e a * ∑ i ∈ T, (e i - c i) * ∏ j ∈ T.erase i, e j := mul_le_mul_of_nonneg_right ha_le hsum_nn
          have h3 : e a * ∑ i ∈ T, (e i - c i) * ∏ j ∈ T.erase i, e j =
              ∑ i ∈ T, (e i - c i) * ∏ j ∈ (insert a T).erase i, e j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ a := fun heq => ha (heq ▸ hi)
            rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]; ring
          linarith
      let e : Fin n → ℝ := fun i => Real.exp (-((b i * t) ^ 2) / 2)
      let c_fn : Fin n → ℝ := fun i => Real.cos (b i * t)
      have he_prod : ∏ i : Fin n, e i = Real.exp (-(t ^ 2) / 2) := by
        dsimp [e]; rw [← Real.exp_sum]; congr 1
        have : ∑ i : Fin n, -((b i * t) ^ 2) / 2 = -(t ^ 2 / 2) * ∑ i : Fin n, b i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [this, hb_unit]; ring
      have hbi_t : ∀ i : Fin n, |b i * t| ≤ Real.pi / 2 := fun i => by
        rw [abs_mul, abs_of_pos ht.1]
        have hle_bs : |b i| ≤ bstar := by
          by_cases hbi : b i = 0
          · rw [hbi, abs_zero]; exact hbstar_pos.le
          · exact Finset.le_sup' (fun j => |b j|) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)
        calc |b i| * t ≤ bstar * tstar := mul_le_mul hle_bs ht.2 ht.1.le hbstar_pos.le
          _ = Real.pi / 2 := by dsimp [tstar]; field_simp [hbstar_pos.ne']
      rw [← he_prod]
      calc ∏ i : Fin n, e i - ∏ i : Fin n, c_fn i
          ≤ ∑ i : Fin n, (e i - c_fn i) * ∏ j ∈ Finset.univ.erase i, e j :=
            hprod_tele Finset.univ e c_fn
              (fun i _ => (cos_le_exp_neg_half_sq (hbi_t i)).1)
              (fun i _ => (cos_le_exp_neg_half_sq (hbi_t i)).2)
        _ ≤ ∑ i : Fin n, ((b i * t) ^ 4 / 12) * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdiff_i : e i - c_fn i ≤ (b i * t) ^ 4 / 12 := by
              have h := (exp_neg_half_sq_sub_cos_le (abs_nonneg (b i * t)) (hbi_t i)).2
              rw [sq_abs, show |b i * t| ^ 4 = (b i * t) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h
              rcases le_or_gt 0 (b i * t) with h0 | h0
              · rw [abs_of_nonneg h0] at h; exact h
              · rw [abs_of_neg h0, Real.cos_neg] at h; exact h
            have hprod_i : ∏ j ∈ Finset.univ.erase i, e j ≤ Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2) := by
              dsimp [e]; rw [← Real.exp_sum]
              apply Real.exp_le_exp.mpr
              have hsum_er : ∑ j ∈ Finset.univ.erase i, -((b j * t) ^ 2) / 2 = -((1 - b i ^ 2) * t ^ 2) / 2 := by
                have h1 : ∑ j ∈ Finset.univ.erase i, b j ^ 2 = 1 - b i ^ 2 := by
                  have := Finset.add_sum_erase Finset.univ (fun j => b j ^ 2) (Finset.mem_univ i)
                  linarith
                have h2 : ∑ j ∈ Finset.univ.erase i, -((b j * t) ^ 2) / 2 =
                    -(t ^ 2 / 2) * ∑ j ∈ Finset.univ.erase i, b j ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
                rw [h2, h1]; ring
              rw [hsum_er]
              have hbi2 : b i ^ 2 ≤ b0 ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_le i) 2
              nlinarith [sq_nonneg t]
            exact mul_le_mul hdiff_i hprod_i (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
        _ = (t ^ 4 / 12) * ∑ i : Fin n, b i ^ 4 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    have ha_pos : 0 < 1 - b0 ^ 2 := by nlinarith [hb0_pos, hb0_lt1]
    have hint_dom : IntegrableOn (fun t : ℝ => (Q / 12) * (t ^ 2 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2))) (Set.Ioi 0) := by
      have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 - b0 ^ 2) / 2) (by positivity)
        (s := (2 : ℝ)) (by norm_num)).const_mul (Q / 12)
      refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
      rw [show t ^ (2 : ℝ) = t ^ 2 by norm_cast]; congr 3; ring
    have hle_Ioc : ∫ t in Set.Ioc 0 tstar,
        (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 ≤
        ∫ t in Set.Ioc 0 tstar, (Q / 12) * (t ^ 2 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2)) := by
      refine setIntegral_mono_on (hint_diff.mono_set (fun t ht => ht.1))
        (hint_dom.mono_set (fun t ht => ht.1)) measurableSet_Ioc fun t ht => ?_
      have h1 := htele t ht
      have hsum_eq : ∑ i : Fin n, b i ^ 4 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2) =
          Q * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2) := (Finset.sum_mul _ _ _).symm
      rw [hsum_eq] at h1
      rw [div_le_iff₀ (sq_pos_of_pos ht.1)]
      have h2 : (t ^ 4 / 12) * (Q * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2)) =
          Q / 12 * (t ^ 2 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2)) * t ^ 2 := by ring
      linarith
    have hle_Ioi : ∫ t in Set.Ioc 0 tstar, (Q / 12) * (t ^ 2 * Real.exp (-((1 - b0 ^ 2) * t ^ 2) / 2)) ≤
        (Q / 12) * (Real.sqrt (Real.pi / 2) * (1 - b0 ^ 2) ^ (-(3 : ℝ) / 2)) := by
      refine le_trans (setIntegral_mono_set hint_dom (Filter.Eventually.of_forall fun t => by positivity)
        (show Set.Ioc (0 : ℝ) tstar ≤ᵐ[volume] Set.Ioi 0 from Filter.Eventually.of_forall fun t ht => ht.1)) ?_
      rw [integral_const_mul, integral_Ioi_sq_mul_exp_neg_half ha_pos]
    have hcalc : (2 / Real.pi) * ((Q / 12) * (Real.sqrt (Real.pi / 2) * (1 - b0 ^ 2) ^ (-(3 : ℝ) / 2))) =
        mu / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2)) * Q := by
      unfold mu
      have hsqrt : (2 / Real.pi) * Real.sqrt (Real.pi / 2) = Real.sqrt (2 / Real.pi) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hpi' : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [h2, hpi']
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt Real.pi_pos.le]; ring
      have hneg : (1 - b0 ^ 2) ^ (-(3 : ℝ) / 2) = ((1 - b0 ^ 2) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ha_pos.le]
      rw [hneg]
      calc (2 / Real.pi) * (Q / 12 * (Real.sqrt (Real.pi / 2) * ((1 - b0 ^ 2) ^ ((3 : ℝ) / 2))⁻¹))
          = ((2 / Real.pi) * Real.sqrt (Real.pi / 2)) / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2)) * Q := by ring
        _ = Real.sqrt (2 / Real.pi) / (12 * (1 - b0 ^ 2) ^ ((3 : ℝ) / 2)) * Q := by rw [hsqrt]
    have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (le_trans hle_Ioc hle_Ioi) h2pi_nn]
  -- **Region 2 + 3: `(t_*, ∞)`** via weighted AM-GM:
  -- `exp(-t^2/2) - ∏ cos(b_i t) ≤ exp(-t^2/2) + ∑_{i ∈ S} b_i^2 |cos(b_i t)|^{1 / b_i^2}`
  -- Split each `i ∈ S` integral into pre-zero `(t_*, π/(2|b_i|)]` (where `|cos(b_i t)|^{1/b_i^2} ≤ exp(-t^2/2)`)
  -- and post-zero `(π/(2|b_i|), ∞)` (partitioned into `[jπ - π/2, jπ + π/2]`).
  have hreg23 : (2 / Real.pi) * ∫ t in Set.Ioi tstar,
      (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 ≤
      (2 * (2 / Real.pi) ^ 5 * t0 * Real.exp (-(t0 ^ 2) / 2) + 2 * mu * (1 / 6 + Kpi * b0 ^ 2)) * Q := by
    -- Helper: `∫_{Ioi tstar} exp(-t^2/2) / t^2 ≤ tstar^(-3) * exp(-tstar^2/2)`
    have hpre_int : ∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2 ≤
        tstar⁻¹ ^ 3 * Real.exp (-(tstar ^ 2) / 2) := by
      have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2) / 2) / t ^ 2) (Set.Ioi tstar) := by
        refine ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn.const_mul (tstar ^ 2)⁻¹).mono' ?_ ?_
        · exact ContinuousOn.aestronglyMeasurable
            ((Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn.div
              (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (lt_trans htstar_pos ht).ne')) measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_gt : tstar < t := Set.mem_Ioi.mp ht
          rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos (lt_trans htstar_pos ht_gt)))]
          have hexp_eq : Real.exp (-(t ^ 2) / 2) = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by congr 1; ring
          rw [hexp_eq, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos htstar_pos) (by nlinarith)) (Real.exp_pos _).le
      have hint2 : IntegrableOn (fun t : ℝ => tstar⁻¹ ^ 3 * (t * Real.exp (-(t ^ 2) / 2))) (Set.Ioi tstar) := by
        have h := (integrable_stdGaussPdf_mul_id.const_mul (Real.sqrt (2 * Real.pi) * tstar⁻¹ ^ 3)).integrableOn (s := Set.Ioi tstar)
        refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
        unfold stdGaussPdf
        have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne]
      have hmono : ∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2 ≤
          ∫ t in Set.Ioi tstar, tstar⁻¹ ^ 3 * (t * Real.exp (-(t ^ 2) / 2)) := by
        refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t ht => ?_
        have ht_gt : tstar < t := Set.mem_Ioi.mp ht
        rw [div_le_iff₀ (sq_pos_of_pos (lt_trans htstar_pos ht_gt))]
        have hcube : tstar ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ htstar_pos.le ht_gt.le 3
        have h1 : 1 ≤ tstar⁻¹ ^ 3 * t ^ 3 := by
          rw [inv_pow, ← div_eq_inv_mul, one_le_div (pow_pos htstar_pos 3)]; exact hcube
        have h2 : tstar⁻¹ ^ 3 * (t * Real.exp (-(t ^ 2) / 2)) * t ^ 2 = (tstar⁻¹ ^ 3 * t ^ 3) * Real.exp (-(t ^ 2) / 2) := by ring
        nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
      have hftc : ∫ t in Set.Ioi tstar, t * Real.exp (-(t ^ 2) / 2) = Real.exp (-(tstar ^ 2) / 2) := by
        have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-(s ^ 2) / 2)) (t * Real.exp (-(t ^ 2) / 2)) t := fun t => by
          have hp : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
            convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
          convert hp.exp.fun_neg using 1; ring
        have htop : Filter.Tendsto (fun s : ℝ => -Real.exp (-(s ^ 2) / 2)) Filter.atTop (nhds 0) := by
          have h := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
            ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)))).neg
          simpa using h.congr (fun s => by dsimp only [Function.comp_def]; congr 2; ring)
        have hint_z : IntegrableOn (fun t : ℝ => t * Real.exp (-(t ^ 2) / 2)) (Set.Ioi tstar) := by
          have h := (integrable_stdGaussPdf_mul_id.const_mul (Real.sqrt (2 * Real.pi))).integrableOn (s := Set.Ioi tstar)
          refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
          unfold stdGaussPdf
          have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hne]
        have hf := integral_Ioi_of_hasDerivAt_of_tendsto (hd tstar).continuousAt.continuousWithinAt
          (fun t _ => hd t) hint_z htop
        linarith
      rw [integral_const_mul, hftc] at hmono; exact hmono
    -- Helper: for each `i ∈ S`, bound `∫_{Ioi (π/(2|b_i|))} |cos(b_i t)|^{1/b_i^2} / t^2 dt ≤ √(2π) * b_i^2 * (1/6 + K_π b_i^2)`
    have hpost_i : ∀ i ∈ S,
        IntegrableOn (fun t : ℝ => |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2) (Set.Ioi tstar) ∧
        ∫ t in Set.Ioi (Real.pi / (2 * |b i|)), |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 ≤
          Real.sqrt (2 * Real.pi) * b i ^ 2 * (1 / 6 + Kpi * b i ^ 2) := by
      intro i hi
      have hbi_ne : b i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hbi_pos : 0 < |b i| := abs_pos.mpr hbi_ne
      have hbi2_pos : 0 < b i ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hbi_pos
      have hti_pos : 0 < Real.pi / (2 * |b i|) := by positivity
      have hint_i : ∀ a > 0, IntegrableOn (fun t : ℝ => |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2) (Set.Ioi a) := fun a ha => by
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).mono' ?_ ?_
        · exact ContinuousOn.aestronglyMeasurable
            (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.rpow_const
              (fun _ => Or.inr (by positivity))).continuousOn.div
              (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (lt_trans ha ht).ne')) measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := lt_trans ha (Set.mem_Ioi.mp ht)
          have hcos_le : |Real.cos (b i * t)| ^ (1 / b i ^ 2) ≤ 1 :=
            Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg t)),
            Real.rpow_neg ht_pos.le, show t ^ (2 : ℝ) = t ^ 2 by norm_cast, inv_eq_one_div]
          exact div_le_div_of_nonneg_right hcos_le (sq_nonneg t)
      refine ⟨hint_i tstar htstar_pos, ?_⟩
      -- Substitute `u = |b i| * t` (so `t = u / |b i|`, `dt / t^2 = |b i| du / u^2`)
      have hsub : ∫ t in Set.Ioi (Real.pi / (2 * |b i|)), |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 =
          |b i| * ∫ u in Set.Ioi (Real.pi / 2), |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2 := by
        have h := setIntegral_comp_mul_left_Ioi
          (fun u : ℝ => |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2) (Real.pi / (2 * |b i|)) hbi_pos
        have hmul_end : |b i| * (Real.pi / (2 * |b i|)) = Real.pi / 2 := by field_simp [hbi_pos.ne']
        rw [hmul_end] at h
        have hrew : (fun t : ℝ => |Real.cos (|b i| * t)| ^ (1 / b i ^ 2) / (|b i| * t) ^ 2) =
            fun t => (|b i| ^ 2)⁻¹ * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2) := by
          ext t
          have hcos : |Real.cos (|b i| * t)| = |Real.cos (b i * t)| := by
            rcases le_or_gt 0 (b i) with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_neg h0, neg_mul, Real.cos_neg]
          rw [hcos]; field_simp [hbi_pos.ne']
        rw [hrew, integral_const_mul] at h
        have hmul := congr_arg (fun v => |b i| ^ 2 * v) h
        rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hbi_pos).ne', one_mul] at hmul
        rw [hmul]; field_simp [hbi_pos.ne']
      rw [hsub]
      -- Partition `Ioi (π / 2)` into `⋃_{j : ℕ} Ioc ((j + 1)π - π/2) ((j + 1)π + π/2)`
      let Ij : ℕ → Set ℝ := fun j => Set.Ioc (((j + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 2)
        (((j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2)
      have hIj_union : (⋃ j : ℕ, Ij j) = Set.Ioi (Real.pi / 2) := by
        ext u; simp only [Set.mem_iUnion, Ij, Set.mem_Ioc, Set.mem_Ioi]; constructor
        · rintro ⟨j, h1, _⟩
          have : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
          nlinarith [Real.pi_pos]
        · intro hu
          obtain ⟨j, hj⟩ := exists_nat_gt ((u - Real.pi / 2) / Real.pi)
          -- Take `k = Nat.floor ((u - π / 2) / π)`? Wait: if `(u - π/2)/π` is an integer `m ≥ 1`,
          -- `u = m π + π/2` lies in `Ioc (m π - π/2) (m π + π/2)` with `j = m - 1`!
          -- So `k = Nat.ceil ((u - π/2) / π) - 1` works for ALL `u > π/2`!
          let m := Nat.ceil ((u - Real.pi / 2) / Real.pi)
          have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (by linarith) Real.pi_pos)
          refine ⟨m - 1, ?_, ?_⟩
          · have hm1 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by norm_cast; omega
            rw [hm1]
            have hlt : (m : ℝ) - 1 < (u - Real.pi / 2) / Real.pi := by
              by_contra hle; push Not at hle
              have hle' : ((m - 1 : ℕ) : ℝ) ≥ (u - Real.pi / 2) / Real.pi := by
                have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; simp
                linarith
              have := Nat.ceil_le.mpr hle'
              omega
            rw [lt_div_iff₀ Real.pi_pos] at hlt; linarith
          · have hm1 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by norm_cast; omega
            rw [hm1]
            have hle : (u - Real.pi / 2) / Real.pi ≤ (m : ℝ) := Nat.le_ceil _
            rw [div_le_iff₀ Real.pi_pos] at hle; linarith
      have hIj_disj : Pairwise (Function.onFun Disjoint Ij) := by
        intro j k hjk
        rw [Function.onFun, Set.disjoint_left]
        intro u huj huk
        dsimp [Ij] at huj huk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hle : ((j + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 + 1 ≤ k + 1)
          have h1 : u ≤ ((j + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := huj.2
          have h2 : ((k + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 2 < u := huk.1
          nlinarith [Real.pi_pos]
        · have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 + 1 ≤ j + 1)
          have h1 : u ≤ ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := huk.2
          have h2 : ((j + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 2 < u := huj.1
          nlinarith [Real.pi_pos]
      have hint_u : IntegrableOn (fun u : ℝ => |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2) (Set.Ioi (Real.pi / 2)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)).mono' ?_ ?_
        · exact ContinuousOn.aestronglyMeasurable
            (((Real.continuous_cos.abs.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn.div
              (continuous_pow 2).continuousOn (fun u hu => pow_ne_zero 2 (lt_trans (by positivity : (0 : ℝ) < Real.pi / 2) hu).ne')) measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := lt_trans (by positivity) (Set.mem_Ioi.mp hu)
          have hcos_le : |Real.cos u| ^ (1 / b i ^ 2) ≤ 1 :=
            Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg u)),
            Real.rpow_neg hu_pos.le, show u ^ (2 : ℝ) = u ^ 2 by norm_cast, inv_eq_one_div]
          exact div_le_div_of_nonneg_right hcos_le (sq_nonneg u)
      -- Bound each piece `j`: `∫_{Ij j} |cos u|^{1/b_i^2} / u^2 ≤ √(2π) |b_i| * (1 / ((j+1)π)^2 + 3 b_i^2 / (((j+1)π)^2 - π^2/4)^2)`
      have hpiece : ∀ j : ℕ, ∫ u in Ij j, |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2 ≤
          Real.sqrt (2 * Real.pi) * |b i| *
            ((1 : ℝ) / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 +
              b i ^ 2 * (3 / ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 - Real.pi ^ 2 / 4) ^ 2)) := by
        intro j
        set a := ((j + 1 : ℕ) : ℝ) * Real.pi
        have ha_ge : Real.pi ≤ a := by
          have : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
          dsimp [a]; nlinarith [Real.pi_pos]
        -- Shift `u = a + w` for `w ∈ Ioc (-π/2) (π/2)`
        have hshift : ∫ u in Ij j, |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2 =
            ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2 := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          have h := integral_comp_affine
            ((Ij j).indicator (fun u : ℝ => |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2)) 1 a
          simp only [abs_one, inv_one, one_mul] at h
          rw [← h]; congr 1; ext w
          simp only [Set.indicator, Ij, Set.mem_Ioc]
          have hmem : a - Real.pi / 2 < w + a ∧ w + a ≤ a + Real.pi / 2 ↔
              -(Real.pi / 2) < w ∧ w ≤ Real.pi / 2 := by constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          by_cases hw : -(Real.pi / 2) < w ∧ w ≤ Real.pi / 2
          · rw [if_pos (hmem.mpr hw), if_pos hw]
            have hcos_shift : |Real.cos (w + a)| = |Real.cos w| := by
              dsimp [a]; rw [Real.cos_add_nat_mul_pi]; simp [abs_mul]
            rw [hcos_shift, add_comm w a]
          · rw [if_neg (fun h' => hw (hmem.mp h')), if_neg hw]
        rw [hshift]
        -- Pair `w` and `-w`: `∫_{Ioc (-π/2) (π/2)} f(w) = ∫_{Ioc (-π/2) (π/2)} (f(w) + f(-w)) / 2`
        have hpair : ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2 =
            ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
              |Real.cos w| ^ (1 / b i ^ 2) * ((1 / (a + w) ^ 2 + 1 / (a - w) ^ 2) / 2) := by
          have hint_w : IntegrableOn (fun w : ℝ => |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2)
              (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) := by
            refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
            exact ((Real.continuous_cos.abs.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn.div
              ((continuous_const.add continuous_id).pow 2).continuousOn
              (fun w hw => pow_ne_zero 2 (by linarith [hw.1, Real.pi_pos]))
          have hneg_int : ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a - w) ^ 2 =
              ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2 := by
            have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
            have hpre : Neg.neg ⁻¹' Set.Ico (-(Real.pi / 2)) (Real.pi / 2) = Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
              ext w; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
            have h := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
              (fun w : ℝ => |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2) (Set.Ico (-(Real.pi / 2)) (Real.pi / 2))
            rw [hpre, MeasureTheory.integral_Ico_eq_integral_Ioc] at h
            rw [← h]; refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
            rw [Real.cos_neg]; ring_nf
          have hint_wn : IntegrableOn (fun w : ℝ => |Real.cos w| ^ (1 / b i ^ 2) / (a - w) ^ 2)
              (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) := by
            refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
            exact ((Real.continuous_cos.abs.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn.div
              ((continuous_const.sub continuous_id).pow 2).continuousOn
              (fun w hw => pow_ne_zero 2 (by linarith [hw.2, Real.pi_pos]))
          have havg : (∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2) =
              ((∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a + w) ^ 2) +
               (∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), |Real.cos w| ^ (1 / b i ^ 2) / (a - w) ^ 2)) / 2 := by
            linarith
          rw [havg, ← integral_add hint_w hint_wn, ← integral_div]
          refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_; ring
        rw [hpair]
        -- Pointwise bound on `w ∈ (-π/2, π/2]`:
        -- `|cos w|^{1/b_i^2} ≤ exp(-w^2 / (2 b_i^2))`,
        -- `(1/(a+w)^2 + 1/(a-w)^2)/2 ≤ 1/a^2 + 3 w^2 / (a^2 - π^2/4)^2`
        have hdom_g : Integrable (fun w : ℝ =>
            Real.exp (-(w ^ 2) / (2 * b i ^ 2)) * (1 / a ^ 2 + 3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2)) := by
          have h0 : Integrable (fun w : ℝ => Real.exp (-(w ^ 2) / (2 * b i ^ 2))) := by
            have heq : (fun w : ℝ => Real.exp (-(w ^ 2) / (2 * b i ^ 2))) =
                fun w => Real.exp (-(1 / (2 * b i ^ 2)) * w ^ 2) := by ext w; congr 1; ring
            rw [heq]; exact integrable_exp_neg_mul_sq (by positivity)
          have h2 : Integrable (fun w : ℝ => w ^ 2 * Real.exp (-(w ^ 2) / (2 * b i ^ 2))) := by
            have h := (integrable_stdGaussPdf_mul_pow 2).comp_mul_left' (inv_ne_zero hbi_pos.ne')
            have hmul := h.const_mul (Real.sqrt (2 * Real.pi) * b i ^ 2)
            refine hmul.congr (Filter.Eventually.of_forall fun w => ?_)
            dsimp only [Function.comp_def, stdGaussPdf]
            have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsq : |b i| ^ 2 = b i ^ 2 := sq_abs (b i)
            have hexp_eq : -((|b i|⁻¹ * w) ^ 2) / 2 = -(w ^ 2) / (2 * b i ^ 2) := by
              rw [mul_pow, inv_pow, hsq]; field_simp [hbi2_pos.ne']
            rw [hexp_eq, mul_pow, inv_pow, hsq]
            field_simp [hne, hbi2_pos.ne']
          have hcomb := (h0.const_mul (1 / a ^ 2)).add (h2.const_mul (3 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2))
          exact hcomb.congr (Filter.Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring)
        have hle_dom : ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
              |Real.cos w| ^ (1 / b i ^ 2) * ((1 / (a + w) ^ 2 + 1 / (a - w) ^ 2) / 2) ≤
            ∫ w : ℝ, Real.exp (-(w ^ 2) / (2 * b i ^ 2)) * (1 / a ^ 2 + 3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2) := by
          have h1 : ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
                |Real.cos w| ^ (1 / b i ^ 2) * ((1 / (a + w) ^ 2 + 1 / (a - w) ^ 2) / 2) ≤
              ∫ w in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
                Real.exp (-(w ^ 2) / (2 * b i ^ 2)) * (1 / a ^ 2 + 3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2) := by
            refine setIntegral_mono_on ?_ hdom_g.integrableOn measurableSet_Ioc fun w hw => ?_
            · refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
              exact ((Real.continuous_cos.abs.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn.mul
                ((((continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
                    (fun w hw => pow_ne_zero 2 (by linarith [hw.1, ha_ge, Real.pi_pos] : 0 < a + w).ne')).add
                  (continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn
                    (fun w hw => pow_ne_zero 2 (by linarith [hw.2, ha_ge, Real.pi_pos] : 0 < a - w).ne')))).div_const 2)
            · have hw_abs : |w| ≤ Real.pi / 2 := abs_le.mpr ⟨hw.1.le, hw.2⟩
              have hcos_bd : |Real.cos w| ^ (1 / b i ^ 2) ≤ Real.exp (-(w ^ 2) / (2 * b i ^ 2)) := by
                have hc := cos_le_exp_neg_half_sq hw_abs
                rw [abs_of_nonneg hc.1]
                calc Real.cos w ^ (1 / b i ^ 2)
                    ≤ (Real.exp (-(w ^ 2) / 2)) ^ (1 / b i ^ 2) :=
                      Real.rpow_le_rpow hc.1 hc.2 (by positivity)
                  _ = Real.exp (-(w ^ 2) / 2 * (1 / b i ^ 2)) := (Real.exp_mul _ _).symm
                  _ = Real.exp (-(w ^ 2) / (2 * b i ^ 2)) := by congr 1; ring
              have hrat_bd : (1 / (a + w) ^ 2 + 1 / (a - w) ^ 2) / 2 ≤
                  1 / a ^ 2 + 3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2 := by
                have haw : a + w ≠ 0 := by linarith [hw.1, Real.pi_pos]
                have ham : a - w ≠ 0 := by linarith [hw.2, Real.pi_pos]
                have ha2 : a ^ 2 - w ^ 2 > 0 := by nlinarith [hw.1, hw.2, Real.pi_pos]
                have ha2p : a ^ 2 - Real.pi ^ 2 / 4 > 0 := by nlinarith [Real.pi_pos]
                have hident : (1 / (a + w) ^ 2 + 1 / (a - w) ^ 2) / 2 =
                    1 / a ^ 2 + w ^ 2 * (3 * a ^ 2 - w ^ 2) / (a ^ 2 * (a ^ 2 - w ^ 2) ^ 2) := by
                  field_simp [haw, ham, (by linarith [Real.pi_pos] : a ≠ 0), ha2.ne']; ring
                rw [hident]
                have hle_term : w ^ 2 * (3 * a ^ 2 - w ^ 2) / (a ^ 2 * (a ^ 2 - w ^ 2) ^ 2) ≤
                    3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2 := by
                  have hw2_le : w ^ 2 ≤ Real.pi ^ 2 / 4 := by
                    have : |w| ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg w) hw_abs 2
                    rw [sq_abs] at this; linarith
                  have hden_ge : a ^ 2 - Real.pi ^ 2 / 4 ≤ a ^ 2 - w ^ 2 := by linarith
                  have hden_sq : (a ^ 2 - Real.pi ^ 2 / 4) ^ 2 ≤ (a ^ 2 - w ^ 2) ^ 2 :=
                    pow_le_pow_left₀ ha2p.le hden_ge 2
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  have hnum_le : w ^ 2 * (3 * a ^ 2 - w ^ 2) ≤ 3 * a ^ 2 * w ^ 2 := by nlinarith [sq_nonneg w]
                  calc w ^ 2 * (3 * a ^ 2 - w ^ 2) * (a ^ 2 - Real.pi ^ 2 / 4) ^ 2
                      ≤ 3 * a ^ 2 * w ^ 2 * (a ^ 2 - Real.pi ^ 2 / 4) ^ 2 :=
                        mul_le_mul_of_nonneg_right hnum_le (sq_nonneg _)
                    _ ≤ 3 * a ^ 2 * w ^ 2 * (a ^ 2 - w ^ 2) ^ 2 :=
                        mul_le_mul_of_nonneg_left hden_sq (by positivity)
                    _ = 3 * w ^ 2 * (a ^ 2 * (a ^ 2 - w ^ 2) ^ 2) := by ring
                linarith
              exact mul_le_mul hcos_bd hrat_bd (by positivity) (Real.exp_pos _).le
          exact le_trans h1 (setIntegral_le_integral hdom_g (Filter.Eventually.of_forall fun w => by
            have ha2p : 0 < a ^ 2 - Real.pi ^ 2 / 4 := by nlinarith [ha_ge, Real.pi_pos]
            positivity))
        -- Evaluate the Gaussian integral on `ℝ`
        have hgauss_eval : ∫ w : ℝ, Real.exp (-(w ^ 2) / (2 * b i ^ 2)) *
              (1 / a ^ 2 + 3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2) =
            Real.sqrt (2 * Real.pi) * |b i| * (1 / a ^ 2 + b i ^ 2 * (3 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2)) := by
          have hsub_g := integral_comp_affine
            (fun w : ℝ => Real.exp (-(w ^ 2) / (2 * b i ^ 2)) * (1 / a ^ 2 + 3 * w ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2))
            |b i| 0
          simp only [add_zero, abs_abs] at hsub_g
          have hmul_g := congr_arg (fun v => |b i| * v) hsub_g
          rw [← mul_assoc, mul_inv_cancel₀ hbi_pos.ne', one_mul] at hmul_g
          rw [← hmul_g]
          have hrew_g : (fun z : ℝ => Real.exp (-((|b i| * z) ^ 2) / (2 * b i ^ 2)) *
              (1 / a ^ 2 + 3 * (|b i| * z) ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2)) =
              fun z => (Real.sqrt (2 * Real.pi) / a ^ 2) * stdGaussPdf z +
                (Real.sqrt (2 * Real.pi) * (3 * b i ^ 2 / (a ^ 2 - Real.pi ^ 2 / 4) ^ 2)) * (stdGaussPdf z * z ^ 2) := by
            ext z; unfold stdGaussPdf
            have hsq : (|b i| * z) ^ 2 = b i ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
            rw [hsq]
            have hexp : -(b i ^ 2 * z ^ 2) / (2 * b i ^ 2) = -(z ^ 2) / 2 := by field_simp [hbi2_pos.ne']
            rw [hexp]
            have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hne]
          rw [hrew_g, integral_add (integrable_stdGaussPdf.const_mul _) ((integrable_stdGaussPdf_mul_pow 2).const_mul _),
            integral_const_mul, integral_const_mul, integral_stdGaussPdf, integral_stdGaussPdf_mul_sq]
          ring
        linarith
      -- Sum `hpiece j` over `j : ℕ` using `integral_iUnion`
      have hsum_int : ∫ u in Set.Ioi (Real.pi / 2), |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2 =
          ∑' j : ℕ, ∫ u in Ij j, |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2 := by
        rw [← hIj_union, integral_iUnion (fun j => measurableSet_Ioc) hIj_disj (by rwa [hIj_union])]
      rw [hsum_int]
      have hsum_rhs : HasSum (fun j : ℕ => Real.sqrt (2 * Real.pi) * |b i| *
          ((1 : ℝ) / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 +
            b i ^ 2 * (3 / ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 - Real.pi ^ 2 / 4) ^ 2)))
          (Real.sqrt (2 * Real.pi) * |b i| * (1 / 6 + b i ^ 2 * Kpi)) :=
        (hasSum_inv_sq_mul_pi.add (hasSum_post_zero_Kpi.mul_left (b i ^ 2))).mul_left _
      have hs_lhs : Summable (fun j : ℕ => ∫ u in Ij j, |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2) :=
        Summable.of_nonneg_of_le (fun j => setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity)
          hpiece hsum_rhs.summable
      have hle_tsum := Summable.tsum_le_tsum hpiece hs_lhs hsum_rhs.summable
      rw [hsum_rhs.tsum_eq] at hle_tsum
      have hmul := mul_le_mul_of_nonneg_left hle_tsum hbi_pos.le
      calc |b i| * ∑' j : ℕ, ∫ u in Ij j, |Real.cos u| ^ (1 / b i ^ 2) / u ^ 2
          ≤ |b i| * (Real.sqrt (2 * Real.pi) * |b i| * (1 / 6 + b i ^ 2 * Kpi)) := hmul
        _ = Real.sqrt (2 * Real.pi) * b i ^ 2 * (1 / 6 + Kpi * b i ^ 2) := by
            have hsq : |b i| * |b i| = b i ^ 2 := by rw [← sq, sq_abs]
            calc |b i| * (Real.sqrt (2 * Real.pi) * |b i| * (1 / 6 + b i ^ 2 * Kpi))
                = Real.sqrt (2 * Real.pi) * (|b i| * |b i|) * (1 / 6 + Kpi * b i ^ 2) := by ring
              _ = Real.sqrt (2 * Real.pi) * b i ^ 2 * (1 / 6 + Kpi * b i ^ 2) := by rw [hsq]
    -- Now combine pointwise AM-GM on `(t_*, ∞)` and integrate
    have hint_exp_t : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2) / 2) / t ^ 2) (Set.Ioi tstar) := by
      refine ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn.const_mul (tstar ^ 2)⁻¹).mono' ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          ((Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn.div
            (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (lt_trans htstar_pos ht).ne')) measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_gt : tstar < t := Set.mem_Ioi.mp ht
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos (lt_trans htstar_pos ht_gt)))]
        have hexp_eq : Real.exp (-(t ^ 2) / 2) = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by congr 1; ring
        rw [hexp_eq, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos htstar_pos) (by nlinarith)) (Real.exp_pos _).le
    have hdom_amgm : IntegrableOn (fun t : ℝ =>
        Real.exp (-(t ^ 2) / 2) / t ^ 2 +
        ∑ i ∈ S, b i ^ 2 * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2)) (Set.Ioi tstar) :=
      hint_exp_t.add (integrableOn_finset_sum_set S (Set.Ioi tstar)
        (fun i t => b i ^ 2 * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2))
        (fun i hi => (hpost_i i hi).1.const_mul (b i ^ 2)))
    have hpt_amgm : ∀ t ∈ Set.Ioi tstar,
        (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 ≤
        Real.exp (-(t ^ 2) / 2) / t ^ 2 +
        ∑ i ∈ S, b i ^ 2 * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2) := fun t _ => by
      have hneg_prod : -∏ i : Fin n, Real.cos (b i * t) ≤ |∏ i : Fin n, Real.cos (b i * t)| :=
        neg_le_abs _
      have habs_prod : |∏ i : Fin n, Real.cos (b i * t)| ≤ ∑ i ∈ S, b i ^ 2 * |Real.cos (b i * t)| ^ (1 / b i ^ 2) := by
        rw [hS_prod t, Finset.abs_prod]
        have h := Real.geom_mean_le_arith_mean_weighted S (fun i => b i ^ 2)
          (fun i => |Real.cos (|b i| * t)| ^ (1 / b i ^ 2))
          (fun i _ => sq_nonneg _) hS_sum2 (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
        refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hbi2 : b i ^ 2 ≠ 0 := pow_ne_zero 2 (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hbi2, Real.rpow_one]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hcos : |Real.cos (|b i| * t)| = |Real.cos (b i * t)| := by
            rcases le_or_gt 0 (b i) with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_neg h0, neg_mul, Real.cos_neg]
          rw [hcos]
      have hdiv : (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 ≤
          (Real.exp (-(t ^ 2) / 2) + ∑ i ∈ S, b i ^ 2 * |Real.cos (b i * t)| ^ (1 / b i ^ 2)) / t ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
      have hrew : (Real.exp (-(t ^ 2) / 2) + ∑ i ∈ S, b i ^ 2 * |Real.cos (b i * t)| ^ (1 / b i ^ 2)) / t ^ 2 =
          Real.exp (-(t ^ 2) / 2) / t ^ 2 + ∑ i ∈ S, b i ^ 2 * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2) := by
        rw [add_div, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
      linarith
    have hint_le : ∫ t in Set.Ioi tstar, (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2 ≤
        (∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2) +
        ∑ i ∈ S, b i ^ 2 * ∫ t in Set.Ioi tstar, |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 := by
      have h := setIntegral_mono_on (hint_diff.mono_set (Set.Ioi_subset_Ioi htstar_pos.le))
        hdom_amgm measurableSet_Ioi hpt_amgm
      rw [integral_add hint_exp_t (integrableOn_finset_sum_set S (Set.Ioi tstar)
          (fun i t => b i ^ 2 * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2))
          (fun i hi => (hpost_i i hi).1.const_mul (b i ^ 2))),
        setIntegral_finset_sum_set S (Set.Ioi tstar)
          (fun i t => b i ^ 2 * (|Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2))
          (fun i hi => (hpost_i i hi).1.const_mul (b i ^ 2))] at h
      simp_rw [integral_const_mul] at h; exact h
    -- Split each `i ∈ S` integral at `ti = π / (2 |b i|) ≥ t_*`
    have hsplit_i : ∀ i ∈ S, ∫ t in Set.Ioi tstar, |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 ≤
        (∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2) +
        Real.sqrt (2 * Real.pi) * b i ^ 2 * (1 / 6 + Kpi * b i ^ 2) := by
      intro i hi
      have hbi_pos : 0 < |b i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
      have hbi_le_bs : |b i| ≤ bstar := Finset.le_sup' (fun j => |b j|) hi
      set ti := Real.pi / (2 * |b i|)
      have hti_ge : tstar ≤ ti := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      have hunion : Set.Ioi tstar = Set.Ioc tstar ti ∪ Set.Ioi ti := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h => by rcases le_or_gt t ti with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1,
          fun h => h.elim (fun h1 => h1.1) (fun h1 => by linarith)⟩
      have hsub_ti : Set.Ioc tstar ti ⊆ Set.Ioi tstar := fun t ht => ht.1
      rw [hunion, setIntegral_union
        (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, Set.mem_Ioi.mp h2])
        measurableSet_Ioi ((hpost_i i hi).1.mono_set hsub_ti)
        ((hpost_i i hi).1.mono_set (Set.Ioi_subset_Ioi hti_ge))]
      have hpre_i : ∫ t in Set.Ioc tstar ti, |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 ≤
          ∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2 := by
        have h1 : ∫ t in Set.Ioc tstar ti, |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 ≤
            ∫ t in Set.Ioc tstar ti, Real.exp (-(t ^ 2) / 2) / t ^ 2 := by
          refine setIntegral_mono_on ((hpost_i i hi).1.mono_set hsub_ti)
            (hint_exp_t.mono_set hsub_ti) measurableSet_Ioc fun t ht => ?_
          have hbit : |b i * t| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos (lt_trans htstar_pos ht.1)]
            calc |b i| * t ≤ |b i| * ti := mul_le_mul_of_nonneg_left ht.2 hbi_pos.le
              _ = Real.pi / 2 := by dsimp [ti]; field_simp [hbi_pos.ne']
          have hc := cos_le_exp_neg_half_sq hbit
          have hpow : |Real.cos (b i * t)| ^ (1 / b i ^ 2) ≤ Real.exp (-(t ^ 2) / 2) := by
            rw [abs_of_nonneg hc.1]
            calc Real.cos (b i * t) ^ (1 / b i ^ 2)
                ≤ (Real.exp (-((b i * t) ^ 2) / 2)) ^ (1 / b i ^ 2) :=
                  Real.rpow_le_rpow hc.1 hc.2 (by positivity)
              _ = Real.exp (-((b i * t) ^ 2) / 2 * (1 / b i ^ 2)) := (Real.exp_mul _ _).symm
              _ = Real.exp (-(t ^ 2) / 2) := by
                  congr 1; have hne : b i ≠ 0 := (Finset.mem_filter.mp hi).2
                  rw [mul_pow]; field_simp [hne]
          exact div_le_div_of_nonneg_right hpow (sq_nonneg t)
        exact le_trans h1 (setIntegral_mono_set hint_exp_t (Filter.Eventually.of_forall fun _ => by positivity)
          (show Set.Ioc tstar ti ≤ᵐ[volume] Set.Ioi tstar from Filter.Eventually.of_forall hsub_ti))
      rw [← hunion]; linarith [(hpost_i i hi).2]
    -- Sum `hsplit_i` with weights `b_i^2` (summing to 1)
    have hsum_all : ∑ i ∈ S, b i ^ 2 * ∫ t in Set.Ioi tstar, |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2 ≤
        (∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2) +
        Real.sqrt (2 * Real.pi) * (1 / 6 + Kpi * b0 ^ 2) * Q := by
      calc ∑ i ∈ S, b i ^ 2 * ∫ t in Set.Ioi tstar, |Real.cos (b i * t)| ^ (1 / b i ^ 2) / t ^ 2
          ≤ ∑ i ∈ S, b i ^ 2 * ((∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2) +
              Real.sqrt (2 * Real.pi) * b i ^ 2 * (1 / 6 + Kpi * b i ^ 2)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsplit_i i hi) (sq_nonneg _)
        _ = (∑ i ∈ S, b i ^ 2) * (∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2) +
              Real.sqrt (2 * Real.pi) * ∑ i ∈ S, b i ^ 4 * (1 / 6 + Kpi * b i ^ 2) := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ ≤ (∫ t in Set.Ioi tstar, Real.exp (-(t ^ 2) / 2) / t ^ 2) +
              Real.sqrt (2 * Real.pi) * (1 / 6 + Kpi * b0 ^ 2) * Q := by
            rw [hS_sum2, one_mul, ← hS_sum4]
            have hle_K : ∑ i ∈ S, b i ^ 4 * (1 / 6 + Kpi * b i ^ 2) ≤ (1 / 6 + Kpi * b0 ^ 2) * ∑ i ∈ S, b i ^ 4 := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
              have hbi2 : b i ^ 2 ≤ b0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_le i) 2
              have hK := Kpi_pos
              have hfac : 1 / 6 + Kpi * b i ^ 2 ≤ 1 / 6 + Kpi * b0 ^ 2 := by nlinarith
              calc b i ^ 4 * (1 / 6 + Kpi * b i ^ 2)
                  ≤ b i ^ 4 * (1 / 6 + Kpi * b0 ^ 2) := mul_le_mul_of_nonneg_left hfac (by positivity)
                _ = (1 / 6 + Kpi * b0 ^ 2) * b i ^ 4 := by ring
            have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
            nlinarith
    -- Convert `(4 / π) * t_*^{-3} * exp(-t_*^2/2) ≤ 2 (2/π)^5 * t_0 * exp(-t_0^2/2) * Q`
    have hpre_final : (4 / Real.pi) * (tstar⁻¹ ^ 3 * Real.exp (-(tstar ^ 2) / 2)) ≤
        2 * (2 / Real.pi) ^ 5 * t0 * Real.exp (-(t0 ^ 2) / 2) * Q := by
      have hte_anti : tstar * Real.exp (-(tstar ^ 2) / 2) ≤ t0 * Real.exp (-(t0 ^ 2) / 2) := by
        have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * Real.exp (-(s ^ 2) / 2))
            ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) t := fun t => by
          have hp : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
            convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
          convert (hasDerivAt_id' t).fun_mul hp.exp using 1; ring
        have hanti : AntitoneOn (fun t : ℝ => t * Real.exp (-(t ^ 2) / 2)) (Set.Ici 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 1)
            (fun t _ => (hd t).continuousAt.continuousWithinAt)
            (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Ici] at ht; rw [(hd t).deriv]
              have ht1 : 1 < t := ht
              exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le)
        exact hanti (Set.mem_Ici.mpr ht0_gt1.le) (Set.mem_Ici.mpr (by linarith)) ht0_le_tstar
      have hrel : (4 / Real.pi) * (tstar⁻¹ ^ 3 * Real.exp (-(tstar ^ 2) / 2)) =
          2 * (2 / Real.pi) ^ 5 * (tstar * Real.exp (-(tstar ^ 2) / 2)) * bstar ^ 4 := by
        dsimp [tstar]; field_simp [Real.pi_pos.ne', hbstar_pos.ne']; ring
      rw [hrel]
      calc 2 * (2 / Real.pi) ^ 5 * (tstar * Real.exp (-(tstar ^ 2) / 2)) * bstar ^ 4
          ≤ 2 * (2 / Real.pi) ^ 5 * (t0 * Real.exp (-(t0 ^ 2) / 2)) * Q :=
            mul_le_mul (mul_le_mul_of_nonneg_left hte_anti (by positivity)) hQ_ge_bstar4 (by positivity) (by positivity)
        _ = 2 * (2 / Real.pi) ^ 5 * t0 * Real.exp (-(t0 ^ 2) / 2) * Q := by ring
    have hpost_const : (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 * mu := by
      unfold mu
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hpi' : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi']; rw [Real.sq_sqrt Real.pi_pos.le]
    have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
    calc (2 / Real.pi) * ∫ t in Set.Ioi tstar, (Real.exp (-(t ^ 2) / 2) - ∏ i : Fin n, Real.cos (b i * t)) / t ^ 2
        ≤ (2 / Real.pi) * (2 * (tstar⁻¹ ^ 3 * Real.exp (-(tstar ^ 2) / 2)) +
            Real.sqrt (2 * Real.pi) * (1 / 6 + Kpi * b0 ^ 2) * Q) :=
          mul_le_mul_of_nonneg_left (by linarith [hint_le, hsum_all, hpre_int]) h2pi_nn
      _ = (4 / Real.pi) * (tstar⁻¹ ^ 3 * Real.exp (-(tstar ^ 2) / 2)) +
            ((2 / Real.pi) * Real.sqrt (2 * Real.pi)) * (1 / 6 + Kpi * b0 ^ 2) * Q := by ring
      _ ≤ (2 * (2 / Real.pi) ^ 5 * t0 * Real.exp (-(t0 ^ 2) / 2) + 2 * mu * (1 / 6 + Kpi * b0 ^ 2)) * Q := by
            rw [hpost_const]; linarith
  unfold CF
  linarith [hreg1, hreg23]

/-! ### 6. Theorem 3 Part 2: Global Bound `C = 47 / 100` via `b_0 = 5 / 8` Split -/

/-- Exact rational certification: `C_F(5 / 8) < 47 / 100`. -/
lemma CF_five_eighths_lt : CF (5 / 8) < 47 / 100 := by
  unfold CF
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hmu_hi := mu_lt_hi
  -- Term 1: `mu / (12 * (39/64)^(3/2)) < 0.13978`
  have ht1 : mu / (12 * (1 - (5 / 8 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.13978 := by
    have hbase : (1 - (5 / 8 : ℝ) ^ 2) = 39 / 64 := by norm_num
    rw [hbase]
    have hsqrt39 : (6.24499 : ℝ) < Real.sqrt 39 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.24499)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow : (39 / 64 : ℝ) ^ ((3 : ℝ) / 2) = (39 / 64 : ℝ) * Real.sqrt (39 / 64) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_eq : Real.sqrt (39 / 64) = Real.sqrt 39 / 8 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 64 = 8 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; norm_num]
    rw [hpow, hsqrt_eq]
    have hden_gt : (5.70831 : ℝ) < 12 * (39 / 64 * (Real.sqrt 39 / 8)) := by nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  -- Term 2: `2 * (2/π)^5 * t0 * exp(-t0^2/2) < 0.023` with `t0 = 4π/5 > 2.513274`
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (5 / 8 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (5 / 8 : ℝ))) ^ 2) / 2) < 0.023 := by
    set t0 := Real.pi / (2 * (5 / 8 : ℝ))
    have ht0_lo : (2.513274 : ℝ) < t0 := by dsimp [t0]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have ht0_hi : t0 < (2.513275 : ℝ) := by dsimp [t0]; rw [div_lt_iff₀ (by norm_num)]; linarith
    have hexp_lo : (23.52 : ℝ) < Real.exp (t0 ^ 2 / 2) := by
      have h1 := exp_lower_taylor (x := (2.513274 : ℝ) ^ 2 / 2) (by norm_num) 12
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      have h2 : (23.52 : ℝ) < Real.exp ((2.513274 : ℝ) ^ 2 / 2) := by
        have hval : (2.513274 : ℝ) ^ 2 / 2 = 1579136549769 / 500000000000 := by norm_num
        rw [hval] at h1 ⊢; norm_num at h1; linarith
      have h3 : Real.exp ((2.513274 : ℝ) ^ 2 / 2) < Real.exp (t0 ^ 2 / 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    have hexp_inv : Real.exp (-(t0 ^ 2) / 2) < (23.52 : ℝ)⁻¹ := by
      rw [show -(t0 ^ 2) / 2 = -(t0 ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow5 : (2 / Real.pi) ^ 5 < (2 / 3.14159265 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hcoeff : 2 * (2 / Real.pi) ^ 5 * t0 < 2 * (2 / 3.14159265 : ℝ) ^ 5 * 2.513275 := by
      have h1 : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
      nlinarith
    have hnum : 2 * (2 / 3.14159265 : ℝ) ^ 5 * 2.513275 * (23.52 : ℝ)⁻¹ < 0.023 := by norm_num
    nlinarith [Real.exp_pos (-(t0 ^ 2) / 2)]
  -- Term 3: `2 * mu * (1/6 + Kpi * 25/64) < 0.302`
  have ht3 : 2 * mu * (1 / 6 + Kpi * (5 / 8 : ℝ) ^ 2) < 0.302 := by
    have hK_hi : Kpi < 0.0576 := by
      unfold Kpi
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 3 * (Real.pi ^ 2 - 8) < 3 * ((3.14159266 : ℝ) ^ 2 - 8) := by nlinarith
      have h2 : (3.14159265 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
      have h3 : 3 * ((3.14159266 : ℝ) ^ 2 - 8) < 0.0576 * (3.14159265 : ℝ) ^ 4 := by norm_num
      nlinarith
    have hK_nn : 0 ≤ Kpi := Kpi_pos.le
    nlinarith
  linarith

/-- Conditioning bound `E|∑ b_i X_i| ≤ (3/4) b_* + 1/(4 b_*)` for any unit vector `b` and any `i_*` with `|b_{i_*}| = b_* > 0`. -/
lemma rademacher_large_bstar {n : ℕ} (b : Fin n → ℝ) (hb_unit : ∑ i : Fin n, b i ^ 2 = 1)
    (i0 : Fin n) (hbi0 : 0 < |b i0|) :
    expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤
    (3 / 4 : ℝ) * |b i0| + 1 / (4 * |b i0|) := by
  set bs := |b i0|
  -- For any `y ∈ ℝ`, `(|bs + y| + |-bs + y|) / 2 = max bs |y| ≤ bs + y^2 / (4 bs)`
  have hpt : ∀ y : ℝ, (|bs + y| + |-bs + y|) / 2 ≤ bs + y ^ 2 / (4 * bs) := fun y => by
    have hmax : (|bs + y| + |-bs + y|) / 2 = max bs |y| := by
      rcases le_or_gt |y| bs with h | h
      · rw [max_eq_left h]
        have h1 : 0 ≤ bs + y := by linarith [(abs_le.mp h).1]
        have h2 : -bs + y ≤ 0 := by linarith [(abs_le.mp h).2]
        rw [abs_of_nonneg h1, abs_of_nonpos h2]; ring
      · rw [max_eq_right h.le]
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy] at h ⊢
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring
        · rw [abs_of_neg hy] at h ⊢
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    rw [hmax, max_le_iff]; constructor
    · linarith [div_nonneg (sq_nonneg y) (by positivity : (0 : ℝ) ≤ 4 * bs)]
    · rw [← sub_nonneg]
      have : bs + y ^ 2 / (4 * bs) - |y| = (|y| - 2 * bs) ^ 2 / (4 * bs) := by
        have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
        field_simp [hbi0.ne']; linear_combination -hy2
      rw [this]; positivity
  -- Split `BoolCube n` on coordinate `i0`
  cases n with
  | zero => exact Fin.elim0 i0
  | succ m =>
    let e_idx : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i0 0
    let b' : Fin m → ℝ := fun j => b (e_idx.symm j.succ)
    let ec : Bool × BoolCube m ≃ BoolCube (m + 1) :=
      { toFun := fun p i => (Fin.cons p.1 p.2 : BoolCube (m + 1)) (e_idx i)
        invFun := fun x => (x i0, fun j => x (e_idx.symm j.succ))
        left_inv := fun ⟨a, y⟩ => by ext <;> simp [e_idx]
        right_inv := fun x => by
          ext i; by_cases hi : i = i0
          · subst hi; simp [e_idx]
          · have hne0 : e_idx i ≠ 0 := fun h0 => hi (e_idx.injective (h0.trans (by simp [e_idx])))
            obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
            dsimp only
            rw [← hj]; simp only [Fin.cons_succ]
            have : e_idx.symm j.succ = i := by rw [hj]; simp
            rw [this] }
    have hsplit : expect (fun x : BoolCube (m + 1) => |∑ i : Fin (m + 1), b i * bitSign (x i)|) =
        expect (fun y : BoolCube m =>
          (|bs + ∑ j : Fin m, b' j * bitSign (y j)| + |-bs + ∑ j : Fin m, b' j * bitSign (y j)|) / 2) := by
      unfold expect
      rw [pow_succ, mul_inv, ← Equiv.sum_comp ec, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      have hrew : ∀ (a : Bool) (y : BoolCube m),
          ∑ i : Fin (m + 1), b i * bitSign (ec (a, y) i) =
          b i0 * bitSign a + ∑ j : Fin m, b' j * bitSign (y j) := fun a y => by
        rw [← Equiv.sum_comp e_idx.symm, Fin.sum_univ_succ]
        have h0 : e_idx.symm 0 = i0 := by simp [e_idx]
        have hec0 : ec (a, y) (e_idx.symm 0) = a := by dsimp [ec]; simp
        rw [hec0, h0]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hecj : ec (a, y) (e_idx.symm j.succ) = y j := by dsimp [ec]; simp
        rw [hecj]
      simp_rw [hrew]
      have hpair : ∀ y : BoolCube m,
          |b i0 * bitSign true + ∑ j : Fin m, b' j * bitSign (y j)| +
          |b i0 * bitSign false + ∑ j : Fin m, b' j * bitSign (y j)| =
          |bs + ∑ j : Fin m, b' j * bitSign (y j)| + |-bs + ∑ j : Fin m, b' j * bitSign (y j)| := fun y => by
        simp only [bitSign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
        rcases le_or_gt 0 (b i0) with h | h
        · dsimp [bs]; rw [abs_of_nonneg h]
        · dsimp [bs]; rw [abs_of_neg h]; rw [neg_neg, add_comm]
      simp_rw [hpair, ← Finset.sum_div]; ring
    -- `E[(∑ b'_j Y_j)^2] = ∑ b'_j^2 = 1 - bs^2`
    have hE_Y2 : expect (fun y : BoolCube m => (∑ j : Fin m, b' j * bitSign (y j)) ^ 2) = 1 - bs ^ 2 := by
      have hsq : ∀ y : BoolCube m, (∑ j : Fin m, b' j * bitSign (y j)) ^ 2 =
          ∑ j : Fin m, ∑ l : Fin m, (b' j * b' l) * (bitSign (y j) * bitSign (y l)) := fun y => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      simp_rw [hsq]; rw [expect_sum]
      have hdiag : ∀ j : Fin m, expect (fun y : BoolCube m =>
          ∑ l : Fin m, (b' j * b' l) * (bitSign (y j) * bitSign (y l))) = b' j ^ 2 := fun j => by
        rw [expect_sum]
        have hterm : ∀ l : Fin m, expect (fun y : BoolCube m =>
            (b' j * b' l) * (bitSign (y j) * bitSign (y l))) = if l = j then b' j ^ 2 else 0 := fun l => by
          rw [expect_mul_left]
          by_cases hlj : l = j
          · subst hlj
            rw [show (fun y : BoolCube m => bitSign (y l) * bitSign (y l)) = fun _ => 1 from
              funext fun y => by rw [← sq]; exact bitSign_sq (y l), expect_const, if_pos rfl]; ring
          · rw [if_neg hlj]
            have hchi : (fun y : BoolCube m => bitSign (y j) * bitSign (y l)) = chi ({j, l} : Finset (Fin m)) := by
              ext y; unfold chi; rw [Finset.prod_pair (Ne.symm hlj)]
            rw [hchi, expect_chi, if_neg (by simp), mul_zero]
        simp_rw [hterm]; simp
      simp_rw [hdiag]
      have hsum_all : bs ^ 2 + ∑ j : Fin m, b' j ^ 2 = 1 := by
        rw [← hb_unit, ← Equiv.sum_comp e_idx.symm, Fin.sum_univ_succ]
        have h0 : e_idx.symm 0 = i0 := by simp [e_idx]
        rw [h0]; dsimp [bs, b']; rw [sq_abs]
      linarith
    rw [hsplit]
    calc expect (fun y : BoolCube m =>
            (|bs + ∑ j : Fin m, b' j * bitSign (y j)| + |-bs + ∑ j : Fin m, b' j * bitSign (y j)|) / 2)
        ≤ expect (fun y : BoolCube m => bs + (∑ j : Fin m, b' j * bitSign (y j)) ^ 2 / (4 * bs)) :=
          expect_mono fun y => hpt _
      _ = bs + expect (fun y : BoolCube m => (∑ j : Fin m, b' j * bitSign (y j)) ^ 2) / (4 * bs) := by
          rw [expect_add, expect_const, show (fun y : BoolCube m => (∑ j : Fin m, b' j * bitSign (y j)) ^ 2 / (4 * bs)) =
            fun y => (4 * bs)⁻¹ * (∑ j : Fin m, b' j * bitSign (y j)) ^ 2 by ext y; ring,
            expect_mul_left]; ring
      _ = bs + (1 - bs ^ 2) / (4 * bs) := by rw [hE_Y2]
      _ = (3 / 4 : ℝ) * bs + 1 / (4 * bs) := by field_simp [hbi0.ne']; ring

/-- **Theorem 3, Part 2 (`thm:rademacher` global bound)**:
    For every unit vector `b ∈ ℝ^n`, `E|∑ b_i X_i| ≤ μ + (47 / 100) ∑ b_i^4`. -/
theorem thm_rademacher_global {n : ℕ} (b : Fin n → ℝ) (hb_unit : ∑ i : Fin n, b i ^ 2 = 1) :
    expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤
    mu + (47 / 100 : ℝ) * ∑ i : Fin n, b i ^ 4 := by
  by_cases hle : ∀ i : Fin n, |b i| ≤ 5 / 8
  · have had := thm_rademacher_adaptive b hb_unit (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num) hle
    have hCF : CF (5 / 8) < 47 / 100 := by linarith [CF_five_eighths_lt]
    have hQ_nn : 0 ≤ ∑ i : Fin n, b i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  · push Not at hle
    obtain ⟨i0, hi0⟩ := hle
    have hbi0_pos : 0 < |b i0| := by linarith
    have hbi0_le1 : |b i0| ≤ 1 := by
      have hsq : |b i0| ^ 2 ≤ 1 := by
        rw [sq_abs, ← hb_unit]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i0)
      nlinarith
    have hcond := rademacher_large_bstar b hb_unit i0 hbi0_pos
    have hQ_ge : |b i0| ^ 4 ≤ ∑ i : Fin n, b i ^ 4 := by
      have : |b i0| ^ 4 = b i0 ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [this]; exact Finset.single_le_sum (f := fun i : Fin n => b i ^ 4) (fun _ _ => by positivity) (Finset.mem_univ i0)
    -- Show `g(u) = (3/4) u + 1/(4 u) - (47/100) u^4 ≤ mu` on `[5/8, 1]` via strict concavity + `g'(5/8) < 0` + `g(5/8) < mu`
    let g : ℝ → ℝ := fun u => (3 / 4 : ℝ) * u + 1 / (4 * u) - (47 / 100 : ℝ) * u ^ 4
    let g' : ℝ → ℝ := fun u => (3 / 4 : ℝ) - 1 / (4 * u ^ 2) - (47 / 25 : ℝ) * u ^ 3
    have hdg : ∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, HasDerivAt g (g' u) u := fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      have h1 : HasDerivAt (fun x : ℝ => (3 / 4 : ℝ) * x) (3 / 4 : ℝ) u := by
        simpa using (hasDerivAt_id' u).const_mul (3 / 4 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 1 / (4 * x)) (-(1 / (4 * u ^ 2))) u := by
        have hb : HasDerivAt (fun x : ℝ => 4 * x) 4 u := by simpa using (hasDerivAt_id' u).const_mul 4
        convert (hasDerivAt_const u (1 : ℝ)).fun_div hb (by linarith) using 1
        field_simp [hu_pos.ne']; ring
      have h3 : HasDerivAt (fun x : ℝ => (47 / 100 : ℝ) * x ^ 4) ((47 / 25 : ℝ) * u ^ 3) u := by
        convert (hasDerivAt_pow 4 u).const_mul (47 / 100 : ℝ) using 1; ring
      convert (h1.fun_add h2).fun_sub h3 using 1
    have hg'_neg : ∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, g' u ≤ 0 := fun u hu => by
      have hdg' : ∀ x ∈ Set.Icc (5 / 8 : ℝ) 1, HasDerivAt g' (1 / (2 * x ^ 3) - (141 / 25 : ℝ) * x ^ 2) x := fun x hx => by
        have hx_pos : 0 < x := by linarith [hx.1]
        have h1 : HasDerivAt (fun y : ℝ => 1 / (4 * y ^ 2)) (-(1 / (2 * x ^ 3))) x := by
          have hb : HasDerivAt (fun y : ℝ => 4 * y ^ 2) (8 * x) x := by
            convert (hasDerivAt_pow 2 x).const_mul 4 using 1; ring
          convert (hasDerivAt_const x (1 : ℝ)).fun_div hb (by positivity) using 1
          field_simp [hx_pos.ne']; ring
        have h2 : HasDerivAt (fun y : ℝ => (47 / 25 : ℝ) * y ^ 3) ((141 / 25 : ℝ) * x ^ 2) x := by
          convert (hasDerivAt_pow 3 x).const_mul (47 / 25 : ℝ) using 1; ring
        convert ((hasDerivAt_const x (3 / 4 : ℝ)).fun_sub h1).fun_sub h2 using 1; ring
      have hg'_anti : AntitoneOn g' (Set.Icc (5 / 8 : ℝ) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (5 / 8) 1)
          (fun x hx => (hdg' x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hdg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hdg' x hx').deriv]
            have hx_pos : 0 < x := by linarith [hx'.1]
            have h1 : (5 / 8 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx'.1 5
            rw [sub_nonpos, div_le_iff₀ (by positivity)]
            have h2 : (1 : ℝ) ≤ (141 / 25 : ℝ) * 2 * (5 / 8 : ℝ) ^ 5 := by norm_num
            nlinarith [show (141 / 25 : ℝ) * x ^ 2 * (2 * x ^ 3) = (141 / 25 : ℝ) * 2 * x ^ 5 by ring])
      have h58 : g' (5 / 8) ≤ 0 := by dsimp [g']; norm_num
      exact le_trans (hg'_anti (Set.left_mem_Icc.mpr (by norm_num)) hu hu.1) h58
    have hg_anti : AntitoneOn g (Set.Icc (5 / 8 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (5 / 8) 1)
        (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hdg x (interior_subset hx)).deriv]; exact hg'_neg x (interior_subset hx))
    have hg_le : g |b i0| ≤ g (5 / 8) := hg_anti (Set.left_mem_Icc.mpr (by norm_num)) ⟨hi0.le, hbi0_le1⟩ hi0.le
    have hg58_lt : g (5 / 8) < mu := by
      have hmu_lo := mu_gt_lo
      have : g (5 / 8) < 0.7978845 := by dsimp [g]; norm_num
      linarith
    dsimp [g] at hg_le
    linarith [hcond, hQ_ge, hg_le, hg58_lt]

/-- **Theorem 3 (`thm:rademacher`)**: Adaptive and global fourth-power Rademacher bounds. -/
theorem thm_rademacher :
    (∀ (n : ℕ) (b : Fin n → ℝ), ∑ i : Fin n, b i ^ 2 = 1 →
      ∀ b0 ∈ Set.Ioo (0 : ℝ) 1, (∀ i, |b i| ≤ b0) →
        expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤
          mu + CF b0 * ∑ i : Fin n, b i ^ 4) ∧
    StrictMonoOn CF (Set.Ioo 0 1) ∧
    Filter.Tendsto CF (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 / 12 : ℝ) * mu)) ∧
    (5 / 12 : ℝ) * mu < 0.33246 ∧
    (∀ (n : ℕ) (b : Fin n → ℝ), ∑ i : Fin n, b i ^ 2 = 1 →
      expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤
        mu + (47 / 100 : ℝ) * ∑ i : Fin n, b i ^ 4) :=
  ⟨fun _ b hb _ hb0 hle => thm_rademacher_adaptive b hb hb0.1 hb0.2 hle,
   CF_strictMonoOn_and_limit.1, CF_strictMonoOn_and_limit.2.1, CF_strictMonoOn_and_limit.2.2,
   fun _ b hb => thm_rademacher_global b hb⟩

/-! ### 7. Lemma 1 (`lem:jensen-entropy`): Exact Jensen Entropy Bound -/

set_option maxHeartbeats 400000 in
/-- Exact power series `I(t) = ∑_{k ≥ 0} t^{2(k+1)} / ((2k+2)(2k+1))` for all `t ∈ [-1, 1]`. -/
lemma hasSum_binEntI {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => t ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)))
      (binEntI t) := by
  -- First prove for `|t| < 1` by integrating `I'(x) = ∑_{k ≥ 0} x^{2k+1} / (2k+1)` from `0` to `t`,
  -- then extend continuously to `t = ±1` using `∑_{k ≥ 0} 1 / ((2k+2)(2k+1)) = log 2 = I(1)`.
  have hsumm_one : Summable (fun k : ℕ => (1 : ℝ) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hasSum_inv_odd_sq.summable)
    have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h2 : ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ) := by
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]; push_cast; nlinarith
    exact div_le_div_of_nonneg_left zero_le_one h1 h2
  have hsumm_t : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun k : ℕ => x ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ))) := fun x hx =>
    Summable.of_nonneg_of_le (fun k => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _) (by positivity))
      (fun k => div_le_div_of_nonneg_right
        (by rw [pow_mul]; exact pow_le_one₀ (sq_nonneg x) (by nlinarith [hx.1, hx.2])) (by positivity)) hsumm_one
  -- Prove for `|x| < 1` via `Real.hasSum_log_sub_log_of_abs_lt_one` (Mercator series for `log(1+x)` and `log(1-x)`)
  have hopen : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ => x ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)))
        (binEntI x) := by
    intro x hx
    -- Use `hasSum_log_one_add_div_one_sub`: `binEntI x = ∫_0^x atanh(s) ds`
    -- Since `atanh(s) = ∑_{k ≥ 0} s^{2k+1} / (2k+1)` converges uniformly on `[0, |x|]`,
    -- the partial sums `S_N(x)` satisfy `S_N'(s) = ∑_{k < N} s^{2k+1} / (2k+1)` and `|I(x) - S_N(x)| ≤ ∑_{k ≥ N} |x|^{2k+2}/((2k+2)(2k+1)) → 0`!
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _) (by positivity))]
    suffices hdiff : ∀ (N : ℕ) (y : ℝ), 0 ≤ y → y < 1 →
        0 ≤ binEntI y - ∑ k ∈ Finset.range N, y ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) ∧
        binEntI y - ∑ k ∈ Finset.range N, y ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) ≤
          y ^ (2 * N + 2) / (1 - y ^ 2) by
      have hy_abs : 0 ≤ |x| ∧ |x| < 1 := ⟨abs_nonneg x, hx⟩
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm (a := fun N : ℕ => |x| ^ (2 * N + 2) / (1 - |x| ^ 2)) (fun N => ?_) ?_
      · have hN := hdiff N |x| hy_abs.1 hy_abs.2
        have heq_I : binEntI |x| = binEntI x := by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, binEntI_neg]
        have heq_S : ∑ k ∈ Finset.range N, |x| ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range N, x ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_; rw [pow_mul, pow_mul, sq_abs]
        rw [heq_I, heq_S] at hN
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hN.1]; exact hN.2
      · have hpow0 : Filter.Tendsto (fun N : ℕ => (|x| ^ 2) ^ N * |x| ^ 2 / (1 - |x| ^ 2)) Filter.atTop (nhds 0) := by
          have h0 : Filter.Tendsto (fun N : ℕ => (|x| ^ 2) ^ N) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith [abs_nonneg x])
          simpa only [zero_mul, zero_div] using (h0.mul_const (|x| ^ 2)).div_const (1 - |x| ^ 2)
        exact hpow0.congr fun N => by congr 1; rw [← pow_mul, ← pow_add]
    intro N y hy0 hy1
    -- Derivative of `R_N(u) = binEntI u - ∑_{k < N} u^{2k+2}/((2k+2)(2k+1))` is `atanh u - ∑_{k < N} u^{2k+1}/(2k+1)`
    -- and its second derivative is `1/(1 - u^2) - ∑_{k < N} u^{2k} = u^{2N} / (1 - u^2) ∈ [0, u^{2N} / (1 - y^2)]` on `[0, y]`!
    let SN : ℝ → ℝ := fun u => ∑ k ∈ Finset.range N, u ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ))
    let SN' : ℝ → ℝ := fun u => ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
    let SN'' : ℝ → ℝ := fun u => ∑ k ∈ Finset.range N, u ^ (2 * k)
    have hd_SN : ∀ u : ℝ, HasDerivAt SN (SN' u) u := fun u => by
      dsimp [SN, SN']
      convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) =>
        (hasDerivAt_pow (2 * (k + 1)) u).div_const (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]
      have hne : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hd_SN' : ∀ u : ℝ, HasDerivAt SN' (SN'' u) u := fun u => by
      dsimp [SN', SN'']
      convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) =>
        (hasDerivAt_pow (2 * k + 1) u).div_const ((2 * k + 1 : ℕ) : ℝ) using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; field_simp [hne]
    have hgeom : ∀ u ∈ Set.Icc (0 : ℝ) y,
        0 ≤ 1 / (1 - u ^ 2) - SN'' u ∧ 1 / (1 - u ^ 2) - SN'' u ≤ u ^ (2 * N) / (1 - y ^ 2) := fun u hu => by
      have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hy1]
      have hy1' : 0 < 1 - y ^ 2 := by nlinarith [hy0, hy1]
      have hgs : SN'' u = (1 - (u ^ 2) ^ N) / (1 - u ^ 2) := by
        dsimp [SN'']
        have h1 : ∀ k : ℕ, u ^ (2 * k) = (u ^ 2) ^ k := fun k => pow_mul u 2 k
        simp_rw [h1]
        have hne : u ^ 2 ≠ 1 := by nlinarith [hu.1, hu.2, hy1]
        rw [geom_sum_eq hne]; field_simp [hu1.ne', sub_ne_zero.mpr hne]; ring
      rw [hgs, ← sub_div, show 1 - (1 - (u ^ 2) ^ N) = u ^ (2 * N) by rw [pow_mul]; ring]
      have hu0 : 0 ≤ u := hu.1
      refine ⟨by positivity, div_le_div_of_nonneg_left (pow_nonneg hu0 _) hy1' (by nlinarith [hu.1, hu.2])⟩
    -- Integrate twice from `0` to `y` via `monotoneOn_of_deriv_nonneg`
    have hR'_bd : ∀ u ∈ Set.Icc (0 : ℝ) y,
        0 ≤ (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - SN' u ∧
        (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - SN' u ≤ u ^ (2 * N + 1) / (1 - y ^ 2) := fun u hu => by
      have h1 : MonotoneOn (fun v => (1 / 2 : ℝ) * Real.log ((1 + v) / (1 - v)) - SN' v) (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun v hv => ((hasDerivAt_atanh (abs_lt.mpr ⟨by linarith [hv.1], lt_of_le_of_lt (le_trans hv.2 hu.2) hy1⟩)).fun_sub (hd_SN' v)).continuousAt.continuousWithinAt)
          (fun v hv => ((hasDerivAt_atanh (abs_lt.mpr ⟨by linarith [(interior_subset hv).1], lt_of_le_of_lt (le_trans (interior_subset hv).2 hu.2) hy1⟩)).fun_sub (hd_SN' v)).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            have hv' := interior_subset hv
            rw [((hasDerivAt_atanh (abs_lt.mpr ⟨by linarith [hv'.1], lt_of_le_of_lt (le_trans hv'.2 hu.2) hy1⟩)).fun_sub (hd_SN' v)).deriv]
            exact (hgeom v ⟨hv'.1, le_trans hv'.2 hu.2⟩).1)
      have hlo := h1 (Set.left_mem_Icc.mpr hu.1) (Set.right_mem_Icc.mpr hu.1) hu.1
      simp only [SN', add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (Nat.succ_ne_zero _), zero_div,
        Finset.sum_const_zero] at hlo
      have h2 : MonotoneOn (fun v => v ^ (2 * N + 1) / (1 - y ^ 2) - ((1 / 2 : ℝ) * Real.log ((1 + v) / (1 - v)) - SN' v)) (Set.Icc 0 u) := by
        have hd_up : ∀ v ∈ Set.Icc (0 : ℝ) u,
            HasDerivAt (fun w => w ^ (2 * N + 1) / (1 - y ^ 2) - ((1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w)) - SN' w))
              (((2 * N + 1 : ℕ) : ℝ) * v ^ (2 * N) / (1 - y ^ 2) - (1 / (1 - v ^ 2) - SN'' v)) v := fun v hv => by
          have ha := (hasDerivAt_pow (2 * N + 1) v).div_const (1 - y ^ 2)
          have hb := (hasDerivAt_atanh (abs_lt.mpr ⟨by linarith [hv.1], lt_of_le_of_lt (le_trans hv.2 hu.2) hy1⟩)).fun_sub (hd_SN' v)
          convert ha.fun_sub hb using 1
          have hsub : 2 * N + 1 - 1 = 2 * N := by omega
          rw [hsub]
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun v hv => (hd_up v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hd_up v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            have hv' := interior_subset hv
            rw [(hd_up v hv').deriv]
            have hge1 : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            have hle := (hgeom v ⟨hv'.1, le_trans hv'.2 hu.2⟩).2
            have hnn : 0 ≤ v ^ (2 * N) / (1 - y ^ 2) := div_nonneg (pow_nonneg hv'.1 _) (by nlinarith [hy0, hy1])
            nlinarith [show ((2 * N + 1 : ℕ) : ℝ) * v ^ (2 * N) / (1 - y ^ 2) =
              ((2 * N + 1 : ℕ) : ℝ) * (v ^ (2 * N) / (1 - y ^ 2)) by ring])
      have hhi := h2 (Set.left_mem_Icc.mpr hu.1) (Set.right_mem_Icc.mpr hu.1) hu.1
      simp only [SN', add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (Nat.succ_ne_zero _), zero_div,
        Finset.sum_const_zero] at hhi
      exact ⟨by linarith, by linarith⟩
    -- Second integration from `0` to `y`
    have hm_lo : MonotoneOn (fun u => binEntI u - SN u) (Set.Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun u hu => ((hasDerivAt_binEntI (abs_lt.mpr ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hy1⟩)).fun_sub (hd_SN u)).continuousAt.continuousWithinAt)
        (fun u hu => ((hasDerivAt_binEntI (abs_lt.mpr ⟨by linarith [(interior_subset hu).1], lt_of_le_of_lt (interior_subset hu).2 hy1⟩)).fun_sub (hd_SN u)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [((hasDerivAt_binEntI (abs_lt.mpr ⟨by linarith [hu'.1], lt_of_le_of_lt hu'.2 hy1⟩)).fun_sub (hd_SN u)).deriv]
          exact (hR'_bd u hu').1)
    have hlo_y := hm_lo (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
    simp only [SN, binEntI_zero, zero_pow (Nat.succ_ne_zero _), zero_div, Finset.sum_const_zero, sub_zero] at hlo_y
    have hm_hi : MonotoneOn (fun u => u ^ (2 * N + 2) / (1 - y ^ 2) - (binEntI u - SN u)) (Set.Icc 0 y) := by
      have hd_up : ∀ u ∈ Set.Icc (0 : ℝ) y,
          HasDerivAt (fun w => w ^ (2 * N + 2) / (1 - y ^ 2) - (binEntI w - SN w))
            (((2 * N + 2 : ℕ) : ℝ) * u ^ (2 * N + 1) / (1 - y ^ 2) -
              ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - SN' u)) u := fun u hu => by
        have ha := (hasDerivAt_pow (2 * N + 2) u).div_const (1 - y ^ 2)
        have hb := (hasDerivAt_binEntI (abs_lt.mpr ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hy1⟩)).fun_sub (hd_SN u)
        convert ha.fun_sub hb using 1
        have hsub : 2 * N + 2 - 1 = 2 * N + 1 := by omega
        rw [hsub]
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun u hu => (hd_up u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd_up u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hd_up u hu').deriv]
          have hge1 : (1 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          have hle := (hR'_bd u hu').2
          have hnn : 0 ≤ u ^ (2 * N + 1) / (1 - y ^ 2) := div_nonneg (pow_nonneg hu'.1 _) (by nlinarith [hy0, hy1])
          nlinarith [show ((2 * N + 2 : ℕ) : ℝ) * u ^ (2 * N + 1) / (1 - y ^ 2) =
            ((2 * N + 2 : ℕ) : ℝ) * (u ^ (2 * N + 1) / (1 - y ^ 2)) by ring])
    have hSN0 : SN 0 = 0 := by
      dsimp [SN]; refine Finset.sum_eq_zero fun k _ => by
        rw [zero_pow (by omega : 2 * (k + 1) ≠ 0), zero_div]
    have hhi_y := hm_hi (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
    dsimp only [SN] at hSN0 hhi_y
    rw [hSN0] at hlo_y hhi_y
    simp only [binEntI_zero, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero] at hlo_y hhi_y
    exact ⟨hlo_y, by linarith⟩
  -- Handle `|t| < 1` vs `t = ±1` by Abel continuity of the dominated series `tsum`
  by_cases ht1 : |t| < 1
  · exact hopen t ht1
  · have htsum_eq : ∑' k : ℕ, t ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) =
        binEntI t := by
      have ht_abs : |t| = 1 := le_antisymm (abs_le.mpr ht) (not_lt.mp ht1)
      have hcont_tsum : ContinuousOn (fun x : ℝ => ∑' k : ℕ, x ^ (2 * (k + 1)) /
          (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ))) (Set.Icc (-1) 1) := by
        refine continuousOn_tsum (fun k => ((continuous_pow _).div_const _).continuousOn) hsumm_one (fun k x hx => ?_)
        have hden : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ) := by
          have : 0 < 2 * (k + 1) - 1 := by omega
          positivity
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)) hden.le
      -- Sequence `x_n = (1 - 1 / (n + 2)) * t → t` in `(-1, 1)`
      let xn : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * t
      have hxn_tend : Filter.Tendsto xn Filter.atTop (nhds t) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [xn] using (h0.const_sub 1).mul_const t
      have hxn_mem : ∀ n : ℕ, xn n ∈ Set.Icc (-1 : ℝ) 1 := fun n => by
        have h1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          linarith
        have h2 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        exact Set.mem_Icc.mpr (abs_le.mp (by dsimp [xn]; rw [abs_mul, abs_of_nonneg h1, ht_abs, mul_one]; exact h2))
      have hxn_lt1 : ∀ n : ℕ, |xn n| < 1 := fun n => by
        have h1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          linarith
        have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        dsimp [xn]; rw [abs_mul, abs_of_nonneg h1, ht_abs, mul_one]; exact h2
      have hwithin : Filter.Tendsto xn Filter.atTop (nhdsWithin t (Set.Icc (-1) 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tend (Filter.Eventually.of_forall hxn_mem)
      have hl1 := (hcont_tsum t ht).tendsto.comp hwithin
      have hl2 := (continuousOn_binEntI t ht).tendsto.comp hwithin
      exact tendsto_nhds_unique (hl1.congr fun n => (hopen (xn n) (hxn_lt1 n)).tsum_eq) hl2
    rw [← htsum_eq]; exact (hsumm_t t ht).hasSum

/-- Relation `I(√u) = u * (1 / 2 + ψ(u))` for all `u ∈ [0, 1]`. -/
lemma binEntI_sqrt_eq {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    binEntI (Real.sqrt u) = u * (1 / 2 + psiEntropy u) := by
  have hmem : Real.sqrt u ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.sqrt_nonneg u], Real.sqrt_le_one.mpr hu.2⟩
  have hs := hasSum_binEntI hmem
  have hshift := (hasSum_nat_add_iff' 1 (f := fun k : ℕ =>
    (Real.sqrt u) ^ (2 * (k + 1)) / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)))).mpr hs
  have hterm0 : (Real.sqrt u) ^ (2 * (0 + 1)) / (((2 * (0 + 1) : ℕ) : ℝ) * ((2 * (0 + 1) - 1 : ℕ) : ℝ)) = u / 2 := by
    simp [Real.sq_sqrt hu.1]
  rw [Finset.sum_range_one, hterm0] at hshift
  have hrew : (fun k : ℕ => (Real.sqrt u) ^ (2 * (k + 1 + 1)) /
      (((2 * (k + 1 + 1) : ℕ) : ℝ) * ((2 * (k + 1 + 1) - 1 : ℕ) : ℝ))) =
      fun k : ℕ => u * (u ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) := by
    ext k
    have hpow : (Real.sqrt u) ^ (2 * (k + 1 + 1)) = u * u ^ (k + 1) := by
      rw [pow_mul, Real.sq_sqrt hu.1, pow_succ']
    rw [hpow, mul_div_assoc]
  rw [hrew] at hshift
  unfold psiEntropy
  have htsum := hshift.tsum_eq
  rw [tsum_mul_left] at htsum
  linarith

/-- **Lemma 1 (`lem:jensen-entropy`)**: Exact Jensen entropy bound.
    For every nonzero `s ∈ [-1, 1]^n` with `r^2 = ∑ s_i^2 > 0` and `θ = (∑ s_i^4) / r^2 ∈ (0, 1]`,
    `∑ I(s_i) ≥ (r^2 / θ) I(√θ) = r^2 (1/2 + ψ(θ))`, with equality whenever all nonzero coordinates
    have equal magnitude. -/
theorem lem_jensen_entropy {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1)
    (hr_pos : 0 < ∑ i : Fin n, s i ^ 2) :
    let r2 : ℝ := ∑ i : Fin n, s i ^ 2
    let θ : ℝ := (∑ i : Fin n, s i ^ 4) / r2
    θ ∈ Set.Ioc (0 : ℝ) 1 ∧
    (r2 / θ) * binEntI (Real.sqrt θ) = r2 * (1 / 2 + psiEntropy θ) ∧
    (r2 / θ) * binEntI (Real.sqrt θ) ≤ ∑ i : Fin n, binEntI (s i) ∧
    ((∀ i j : Fin n, s i ≠ 0 → s j ≠ 0 → |s i| = |s j|) →
      ∑ i : Fin n, binEntI (s i) = (r2 / θ) * binEntI (Real.sqrt θ)) := by
  intro r2 θ
  -- Show `θ ∈ (0, 1]`
  have hQ_pos : 0 < ∑ i : Fin n, s i ^ 4 := by
    by_contra hle; push Not at hle
    have hall : ∀ i : Fin n, s i = 0 := fun i => by
      have h4 : s i ^ 4 ≤ 0 := le_trans (Finset.single_le_sum (f := fun j : Fin n => s j ^ 4) (fun _ _ => by positivity) (Finset.mem_univ i)) hle
      have h4_eq : s i ^ 4 = 0 := le_antisymm h4 (by positivity)
      exact eq_zero_of_pow_eq_zero h4_eq
    have : r2 = 0 := by dsimp [r2]; simp [hall]
    linarith
  have hQ_le : ∑ i : Fin n, s i ^ 4 ≤ r2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : s i ^ 2 ≤ 1 := by nlinarith [(hs i).1, (hs i).2]
    nlinarith [sq_nonneg (s i)]
  have hθ_pos : 0 < θ := div_pos hQ_pos hr_pos
  have hθ_le1 : θ ≤ 1 := (div_le_one hr_pos).mpr hQ_le
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_pos.le, hθ_le1⟩
  -- Identity `(r2 / θ) * I(√θ) = r2 * (1/2 + ψ(θ))`
  have hid : (r2 / θ) * binEntI (Real.sqrt θ) = r2 * (1 / 2 + psiEntropy θ) := by
    rw [binEntI_sqrt_eq hθ_mem]; field_simp [hθ_pos.ne']
  -- Convexity of `Φ(u) = 1/2 + ψ(u)` on `[0, 1]`
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => 1 / 2 + psiEntropy u) := by
    have hsumm : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun k : ℕ => u ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) := fun u hu => by
      have h1 : Summable (fun k : ℕ => (1 : ℝ) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) :=
        Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
          have hsub : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
          rw [hsub]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith))
          (hasSum_inv_odd_sq.summable.comp_injective
            (show Function.Injective (fun k : ℕ => k + 1) from fun a b h => by dsimp only at h; omega))
      exact Summable.of_nonneg_of_le (fun k => div_nonneg (pow_nonneg hu.1 _) (by positivity))
        (fun k => div_le_div_of_nonneg_right (pow_le_one₀ hu.1 hu.2) (by positivity)) h1
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hterm : ∀ k : ℕ,
        (a * x + b * y) ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ)) ≤
        a * (x ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) +
        b * (y ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) := fun k => by
      have hc := (convexOn_pow (k + 1)).2 hx.1 hy.1 ha hb hab
      simp only [smul_eq_mul] at hc
      have hden : (0 : ℝ) < ((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ) := by
        have : 0 < 2 * (k + 2) - 1 := by omega
        positivity
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hc hden.le
    have hmem_comb : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    have hts := Summable.tsum_le_tsum hterm (hsumm _ hmem_comb)
      (((hsumm x hx).mul_left a).add ((hsumm y hy).mul_left b))
    rw [Summable.tsum_add ((hsumm x hx).mul_left a) ((hsumm y hy).mul_left b),
      tsum_mul_left, tsum_mul_left] at hts
    unfold psiEntropy; linarith
  -- Apply Jensen with weights `p_i = s_i^2 / r2`
  have hjensen : (r2 / θ) * binEntI (Real.sqrt θ) ≤ ∑ i : Fin n, binEntI (s i) := by
    rw [hid]
    have hsum_I : ∑ i : Fin n, binEntI (s i) = r2 * ∑ i : Fin n, (s i ^ 2 / r2) * (1 / 2 + psiEntropy (s i ^ 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hsi2 : s i ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [(hs i).1, (hs i).2]⟩
      have hsq : binEntI (s i) = binEntI (Real.sqrt (s i ^ 2)) := by
        rw [Real.sqrt_sq_eq_abs]; rcases le_or_gt 0 (s i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, binEntI_neg]
      rw [hsq, binEntI_sqrt_eq hsi2, ← mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
    rw [hsum_I]
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    have hjen := hconv.map_sum_le (t := Finset.univ) (w := fun i => s i ^ 2 / r2) (p := fun i => s i ^ 2)
      (fun i _ => div_nonneg (sq_nonneg _) hr_pos.le)
      (by rw [← Finset.sum_div, div_self hr_pos.ne'])
      (fun i _ => ⟨sq_nonneg _, by nlinarith [(hs i).1, (hs i).2]⟩)
    simp only [smul_eq_mul] at hjen
    have havg : ∑ i : Fin n, s i ^ 2 / r2 * s i ^ 2 = θ := by
      dsimp [θ]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rwa [havg] at hjen
  -- Equality case when all nonzero coordinates have equal magnitude
  have heq_case : (∀ i j : Fin n, s i ≠ 0 → s j ≠ 0 → |s i| = |s j|) →
      ∑ i : Fin n, binEntI (s i) = (r2 / θ) * binEntI (Real.sqrt θ) := by
    intro heq
    rw [hid]
    -- Pick any nonzero index `i0`
    have hex : ∃ i0 : Fin n, s i0 ≠ 0 := by
      by_contra h; push Not at h
      have : r2 = 0 := by dsimp [r2]; simp [h]
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hθ_eq : θ = s i0 ^ 2 := by
      dsimp [θ]
      have hQ_eq : ∑ i : Fin n, s i ^ 4 = s i0 ^ 2 * r2 := by
        dsimp [r2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : s i = 0
        · simp [hi]
        · have habs := heq i i0 hi hi0
          have hsq : s i ^ 2 = s i0 ^ 2 := by rw [← sq_abs (s i), ← sq_abs (s i0), habs]
          calc s i ^ 4 = s i ^ 2 * s i ^ 2 := by ring
            _ = s i0 ^ 2 * s i ^ 2 := by rw [hsq]
      rw [hQ_eq, mul_div_cancel_right₀ _ hr_pos.ne']
    rw [hθ_eq]
    have hsum_I : ∑ i : Fin n, binEntI (s i) = ∑ i : Fin n, s i ^ 2 * (1 / 2 + psiEntropy (s i0 ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : s i = 0
      · simp [hi, binEntI_zero]
      · have habs := heq i i0 hi hi0
        have hsq : s i ^ 2 = s i0 ^ 2 := by rw [← sq_abs (s i), ← sq_abs (s i0), habs]
        have hsi2 : s i ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [(hs i).1, (hs i).2]⟩
        have hI : binEntI (s i) = binEntI (Real.sqrt (s i ^ 2)) := by
          rw [Real.sqrt_sq_eq_abs]; rcases le_or_gt 0 (s i) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, binEntI_neg]
        rw [hI, binEntI_sqrt_eq hsi2, hsq]
    rw [hsum_I, ← Finset.sum_mul]
  exact ⟨⟨hθ_pos, hθ_le1⟩, hid, hjensen, heq_case⟩

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
