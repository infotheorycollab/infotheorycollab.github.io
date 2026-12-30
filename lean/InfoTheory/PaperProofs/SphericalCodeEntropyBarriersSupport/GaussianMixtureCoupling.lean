import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ConflictIdentity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Theorem 1: Universal Single-Summand Gaussian-Mixture Entropy Coupling

We prove the core Gaussian-mixture kernel factorization and Tonelli–Jensen inequality from
first principles in Lean 4:
1. Explicit 1D Gaussian-mixture density `h_g(x)` with `E_G[h_G(x)] = 1` and
   `E_G[h_G(x) h_G(y)] = K_1(x, y)` (proved via Mathlib's Gaussian integral).
2. Tensorized $d$-dimensional kernel `K_d(x, y) = ∏_k K_1(x_k, y_k)` and the quadratic
   lower bound `(∑_i c_i)^2 ≤ ∑_{i, j} c_i c_j K_d(x_i, x_j)`.
3. Strict convexity of `gaussianRate r = -(1/2) log(1 - r^2)`:
   `gaussianRate q + (q / (1 - q^2)) * (r - q) ≤ gaussianRate r`.
4. Step 1 (`theorem_1_finite_support`): for every centered finite-support law on `Euc d`,
   combining Csiszár's $I$-projection form with the Gaussian-mixture factorization gives
   `λ > 0`, `∫ f dμ ≤ 1`, and `D_KL(Q* ‖ μ⊗μ) ≤ d * gaussianRate r`.
5. Step 2 (`theorem_1_single_summand_coupling`): conditional-expectation quantization on
   finite measurable partitions, explicit atom-product lifting, DPI, and weak limit passage.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory Real Set Filter Finset
open scoped ENNReal InnerProductSpace BigOperators

/-! ### 1. Convexity of the Gaussian rate function `I(r) = -(1/2) log(1 - r^2)` -/

/-- Derivative of `gaussianRate` on `[0, 1)`. -/
theorem hasDerivAt_gaussianRate {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt gaussianRate (t / (1 - t ^ 2)) t := by
  have hc : 0 < 1 - t ^ 2 := by nlinarith
  have hp := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).pow 2)
  have hlog := (hp.log hc.ne').const_mul (-(1 / 2 : ℝ))
  have hfn : (fun y : ℝ => -(1 / 2 : ℝ) * Real.log (1 - (id ^ 2) y)) = gaussianRate := rfl
  rw [hfn] at hlog
  convert hlog using 1
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub]
  field_simp [hc.ne']

/-- First-order convexity tangent bound: `I(q) + I'(q)(r - q) ≤ I(r)` for `q, r ∈ (0, 1)`. -/
theorem gaussianRate_tangent_le {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    gaussianRate q + (q / (1 - q ^ 2)) * (r - q) ≤ gaussianRate r := by
  let g : ℝ → ℝ := fun t => gaussianRate t - gaussianRate q - (q / (1 - q ^ 2)) * (t - q)
  have hderiv : ∀ t ∈ Icc (min q r) (max q r),
      HasDerivAt g (t / (1 - t ^ 2) - q / (1 - q ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (le_min hq0.le hr0.le) ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (max_lt hq1 hr1)
    have h1 := hasDerivAt_gaussianRate ht0 ht1
    have h2 : HasDerivAt (fun x : ℝ => (q / (1 - q ^ 2)) * (x - q)) (q / (1 - q ^ 2)) t := by
      simpa using ((hasDerivAt_id t).sub_const q).const_mul (q / (1 - q ^ 2))
    exact (h1.sub_const _).sub h2
  have hmono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < 1 →
      t₁ / (1 - t₁ ^ 2) ≤ t₂ / (1 - t₂ ^ 2) := by
    intro t₁ t₂ h1 h12 h2
    have hd1 : 0 < 1 - t₁ ^ 2 := by nlinarith
    have hd2 : 0 < 1 - t₂ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hfac : t₂ * (1 - t₁ ^ 2) - t₁ * (1 - t₂ ^ 2) = (t₂ - t₁) * (1 + t₁ * t₂) := by ring
    have hpos : 0 ≤ (t₂ - t₁) * (1 + t₁ * t₂) :=
      mul_nonneg (sub_nonneg.mpr h12) (by nlinarith [mul_nonneg h1 (le_trans h1 h12)])
    linarith
  have hgq : g q = 0 := by simp [g]
  rcases le_total q r with hqr | hrq
  · have hcc : ContinuousOn g (Icc q r) := fun t ht =>
      (hderiv t ⟨le_trans (min_le_left q r) ht.1, le_trans ht.2 (le_max_right q r)⟩).continuousAt.continuousWithinAt
    rcases hqr.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun t => t / (1 - t ^ 2) - q / (1 - q ^ 2)) hlt hcc
        (fun t ht => hderiv t ⟨le_trans (min_le_left q r) ht.1.le, le_trans ht.2.le (le_max_right q r)⟩)
      have hge : 0 ≤ c / (1 - c ^ 2) - q / (1 - q ^ 2) :=
        sub_nonneg.mpr (hmono q c hq0.le hc.1.le (hc.2.trans hr1))
      rw [hslope, hgq, sub_zero] at hge
      have hnum : 0 ≤ g r := by
        have := mul_nonneg hge (sub_pos.mpr hlt).le
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
      dsimp [g] at hnum; linarith
  · have hcc : ContinuousOn g (Icc r q) := fun t ht =>
      (hderiv t ⟨le_trans (min_le_right q r) ht.1, le_trans ht.2 (le_max_left q r)⟩).continuousAt.continuousWithinAt
    rcases hrq.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun t => t / (1 - t ^ 2) - q / (1 - q ^ 2)) hlt hcc
        (fun t ht => hderiv t ⟨le_trans (min_le_right q r) ht.1.le, le_trans ht.2.le (le_max_left q r)⟩)
      have hle : c / (1 - c ^ 2) - q / (1 - q ^ 2) ≤ 0 :=
        sub_nonpos.mpr (hmono c q (hr0.le.trans hc.1.le) hc.2.le hq1)
      rw [hslope, hgq, zero_sub] at hle
      have hnum : -g r ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hlt).le
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
      dsimp [g] at hnum; linarith

/-! ### 2. 1D and d-dimensional Gaussian-mixture kernel -/

/-- The 1D Gaussian density `N(0, q v)` evaluated at `g`. -/
noncomputable def gaussDensity1D (q v g : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.exp (-(g ^ 2) / (2 * q * v))

/-- The 1D conditional density ratio `h_g(x) = dN(g, (1-q)v) / dN(0, v)`. -/
noncomputable def mixFactor1D (q v g x : ℝ) : ℝ :=
  (Real.sqrt (1 - q))⁻¹ * Real.exp (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v))

/-- The 1D positive-definite Gaussian-mixture kernel `K_1(x, y)`. -/
noncomputable def gaussKernel1D (q v x y : ℝ) : ℝ :=
  let lam := q / (v * (1 - q ^ 2))
  (Real.sqrt (1 - q ^ 2))⁻¹ * Real.exp (lam * (x * y) - (lam * q / 2) * (x ^ 2 + y ^ 2))

private theorem integral_exp_neg_mul_sq_shift {a b : ℝ} (ha : 0 < a) :
    (∫ g : ℝ, Real.exp (-a * (g - b) ^ 2)) = Real.sqrt (Real.pi / a) := by
  have h := integral_sub_right_eq_self (μ := volume) (fun u : ℝ => Real.exp (-a * u ^ 2)) b
  rw [h]
  simpa using integral_gaussian a

/-- Key identity 1: `∫ p_G(g) h_g(x) dg = 1` for every `x ∈ ℝ`. -/
theorem integral_gaussDensity1D_mul_mixFactor1D {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : 0 < v) (x : ℝ) :
    (∫ g : ℝ, gaussDensity1D q v g * mixFactor1D q v g x) = 1 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ha : 0 < (2 * q * (1 - q) * v)⁻¹ := by positivity
  have hpt : ∀ g : ℝ, gaussDensity1D q v g * mixFactor1D q v g x =
      ((Real.sqrt (2 * Real.pi * q * v))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
        Real.exp (-((2 * q * (1 - q) * v)⁻¹) * (g - q * x) ^ 2) := by
    intro g
    dsimp [gaussDensity1D, mixFactor1D]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    field_simp [hq0.ne', h1q.ne', hv.ne']
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_exp_neg_mul_sq_shift ha]
  have hpi : Real.pi / (2 * q * (1 - q) * v)⁻¹ = (2 * Real.pi * q * v) * (1 - q) := by
    field_simp
  rw [hpi, show Real.sqrt (2 * Real.pi * q * v * (1 - q)) =
      Real.sqrt (2 * Real.pi * q * v) * Real.sqrt (1 - q) from Real.sqrt_mul (by positivity) (1 - q)]
  have hs1 : Real.sqrt (2 * Real.pi * q * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1q).ne'
  calc
    (Real.sqrt (2 * Real.pi * q * v))⁻¹ * (Real.sqrt (1 - q))⁻¹ *
        (Real.sqrt (2 * Real.pi * q * v) * Real.sqrt (1 - q))
      = ((Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.sqrt (2 * Real.pi * q * v)) *
        ((Real.sqrt (1 - q))⁻¹ * Real.sqrt (1 - q)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hs1, inv_mul_cancel₀ hs2, mul_one]

/-- Key identity 2: `∫ p_G(g) h_g(x) h_g(y) dg = K_1(x, y)` for all `x, y ∈ ℝ`. -/
theorem integral_gaussDensity1D_mul_mixFactor1D_sq {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : 0 < v) (x y : ℝ) :
    (∫ g : ℝ, gaussDensity1D q v g * mixFactor1D q v g x * mixFactor1D q v g y) =
      gaussKernel1D q v x y := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1pq : 0 < 1 + q := by linarith
  let a : ℝ := (1 + q) / (2 * q * (1 - q) * v)
  let b : ℝ := q * (x + y) / (1 + q)
  let lam : ℝ := q / (v * (1 - q ^ 2))
  let C : ℝ := lam * (x * y) - (lam * q / 2) * (x ^ 2 + y ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hpt : ∀ g : ℝ, gaussDensity1D q v g * mixFactor1D q v g x * mixFactor1D q v g y =
      ((Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
        Real.exp C) * Real.exp (-a * (g - b) ^ 2) := by
    intro g
    dsimp [gaussDensity1D, mixFactor1D]
    have hexp :
        -(g ^ 2) / (2 * q * v) +
          (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v)) +
          (-(y - g) ^ 2 / (2 * (1 - q) * v) + y ^ 2 / (2 * v)) =
        C + (-a * (g - b) ^ 2) := by
      dsimp [C, lam, a, b]
      have hfac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
      rw [hfac]
      field_simp [hq0.ne', h1q.ne', h1pq.ne', hv.ne']
      ring
    calc
      (Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.exp (-(g ^ 2) / (2 * q * v)) *
          ((Real.sqrt (1 - q))⁻¹ * Real.exp (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v))) *
          ((Real.sqrt (1 - q))⁻¹ * Real.exp (-(y - g) ^ 2 / (2 * (1 - q) * v) + y ^ 2 / (2 * v)))
        = (Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
            (Real.exp (-(g ^ 2) / (2 * q * v)) *
              Real.exp (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v)) *
              Real.exp (-(y - g) ^ 2 / (2 * (1 - q) * v) + y ^ 2 / (2 * v))) := by ring
      _ = (Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
            Real.exp (C + (-a * (g - b) ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, hexp]
      _ = _ := by rw [Real.exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_exp_neg_mul_sq_shift ha]
  dsimp [gaussKernel1D]
  have hpi : Real.pi / a = (2 * Real.pi * q * v) * (1 - q) / (1 + q) := by
    dsimp [a]; field_simp [hq0.ne', h1q.ne', h1pq.ne', hv.ne']
  rw [hpi, Real.sqrt_div (by positivity),
    show Real.sqrt (2 * Real.pi * q * v * (1 - q)) =
      Real.sqrt (2 * Real.pi * q * v) * Real.sqrt (1 - q) from Real.sqrt_mul (by positivity) (1 - q)]
  have h1q2_eq : Real.sqrt (1 - q ^ 2) = Real.sqrt (1 - q) * Real.sqrt (1 + q) := by
    rw [← Real.sqrt_mul h1q.le]; congr 1; ring
  rw [h1q2_eq]
  have hs1 : Real.sqrt (2 * Real.pi * q * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1q).ne'
  have hs3 : Real.sqrt (1 + q) ≠ 0 := (Real.sqrt_pos.mpr h1pq).ne'
  calc
    (Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
        Real.exp C * (Real.sqrt (2 * Real.pi * q * v) * Real.sqrt (1 - q) / Real.sqrt (1 + q))
      = ((Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.sqrt (2 * Real.pi * q * v)) *
        ((Real.sqrt (1 - q))⁻¹ * Real.sqrt (1 - q)) *
        ((Real.sqrt (1 - q) * Real.sqrt (1 + q))⁻¹ * Real.exp C) := by
          rw [mul_inv, div_eq_mul_inv]; ring
    _ = (Real.sqrt (1 - q) * Real.sqrt (1 + q))⁻¹ * Real.exp C := by
          rw [inv_mul_cancel₀ hs1, inv_mul_cancel₀ hs2, one_mul, one_mul]

/-- Integrability of `g ↦ p_G(g) * h_g(x)` and `g ↦ p_G(g) * h_g(x) * h_g(y)`. -/
private theorem integrable_gaussDensity1D_mul_mixFactor1D {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : 0 < v) (x : ℝ) :
    Integrable (fun g : ℝ => gaussDensity1D q v g * mixFactor1D q v g x) volume := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ha : 0 < (2 * q * (1 - q) * v)⁻¹ := by positivity
  have hpt : (fun g : ℝ => gaussDensity1D q v g * mixFactor1D q v g x) =
      fun g : ℝ => ((Real.sqrt (2 * Real.pi * q * v))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
        Real.exp (-((2 * q * (1 - q) * v)⁻¹) * (g - q * x) ^ 2) := by
    ext g; dsimp [gaussDensity1D, mixFactor1D]
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2
    field_simp [hq0.ne', h1q.ne', hv.ne']; ring
  rw [hpt]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (q * x)).const_mul _

private theorem integrable_gaussDensity1D_mul_mixFactor1D_sq {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : 0 < v) (x y : ℝ) :
    Integrable (fun g : ℝ => gaussDensity1D q v g * mixFactor1D q v g x * mixFactor1D q v g y)
      volume := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1pq : 0 < 1 + q := by linarith
  let a : ℝ := (1 + q) / (2 * q * (1 - q) * v)
  let b : ℝ := q * (x + y) / (1 + q)
  let lam : ℝ := q / (v * (1 - q ^ 2))
  let C : ℝ := lam * (x * y) - (lam * q / 2) * (x ^ 2 + y ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hpt : (fun g : ℝ => gaussDensity1D q v g * mixFactor1D q v g x * mixFactor1D q v g y) =
      fun g : ℝ =>
        ((Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
          Real.exp C) * Real.exp (-a * (g - b) ^ 2) := by
    ext g; dsimp [gaussDensity1D, mixFactor1D]
    have hexp :
        -(g ^ 2) / (2 * q * v) +
          (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v)) +
          (-(y - g) ^ 2 / (2 * (1 - q) * v) + y ^ 2 / (2 * v)) =
        C + (-a * (g - b) ^ 2) := by
      dsimp [C, lam, a, b]
      have hfac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
      rw [hfac]; field_simp [hq0.ne', h1q.ne', h1pq.ne', hv.ne']; ring
    calc
      (Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.exp (-(g ^ 2) / (2 * q * v)) *
          ((Real.sqrt (1 - q))⁻¹ * Real.exp (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v))) *
          ((Real.sqrt (1 - q))⁻¹ * Real.exp (-(y - g) ^ 2 / (2 * (1 - q) * v) + y ^ 2 / (2 * v)))
        = (Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
            (Real.exp (-(g ^ 2) / (2 * q * v)) *
              Real.exp (-(x - g) ^ 2 / (2 * (1 - q) * v) + x ^ 2 / (2 * v)) *
              Real.exp (-(y - g) ^ 2 / (2 * (1 - q) * v) + y ^ 2 / (2 * v))) := by ring
      _ = (Real.sqrt (2 * Real.pi * q * v))⁻¹ * ((Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹) *
            Real.exp (C + (-a * (g - b) ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, hexp]
      _ = _ := by rw [Real.exp_add]; ring
  rw [hpt]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right b).const_mul _

/-- The 1D Gaussian probability measure `N(0, q v)` on `ℝ`. -/
noncomputable def gaussMeasure1D (q v : ℝ) : Measure ℝ :=
  volume.withDensity (fun g => ENNReal.ofReal (gaussDensity1D q v g))

private theorem gaussMeasure1D_isProb {q v : ℝ} (hq0 : 0 < q) (hv : 0 < v) :
    IsProbabilityMeasure (gaussMeasure1D q v) := by
  refine ⟨?_⟩
  rw [gaussMeasure1D, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : ∀ g : ℝ, 0 ≤ gaussDensity1D q v g := fun g => by
    dsimp [gaussDensity1D]; positivity
  have hint : Integrable (gaussDensity1D q v) volume := by
    have ha : 0 < (2 * q * v)⁻¹ := by positivity
    have hpt : gaussDensity1D q v = fun g =>
        (Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.exp (-((2 * q * v)⁻¹) * g ^ 2) := by
      ext g; dsimp [gaussDensity1D]; congr 2; ring
    rw [hpt]; exact (integrable_exp_neg_mul_sq ha).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
  have hval : (∫ g : ℝ, gaussDensity1D q v g) = 1 := by
    have ha : 0 < (2 * q * v)⁻¹ := by positivity
    have hpt : gaussDensity1D q v = fun g =>
        (Real.sqrt (2 * Real.pi * q * v))⁻¹ * Real.exp (-((2 * q * v)⁻¹) * g ^ 2) := by
      ext g; dsimp [gaussDensity1D]; congr 2; ring
    rw [hpt, integral_const_mul, integral_gaussian]
    have hpi : Real.pi / (2 * q * v)⁻¹ = 2 * Real.pi * q * v := by field_simp
    rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  rw [hval, ENNReal.ofReal_one]

/-- Integrability of a finite product of functions on a product probability space. -/
private theorem integrable_pi_fin_prod {d : ℕ} (μ1 : Measure ℝ) [IsProbabilityMeasure μ1]
    (f : Fin d → ℝ → ℝ) (hf : ∀ k, Integrable (f k) μ1) :
    Integrable (fun g : Fin d → ℝ => ∏ k : Fin d, f k (g k)) (Measure.pi (fun _ : Fin d => μ1)) := by
  induction d with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact integrable_const 1
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (d + 1) => μ1))
        (μ1.prod (Measure.pi (fun _ : Fin d => μ1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => μ1) 0
    have hprod : Integrable (fun z : ℝ × (Fin d → ℝ) => f 0 z.1 * ∏ k : Fin d, f k.succ (z.2 k))
        (μ1.prod (Measure.pi (fun _ : Fin d => μ1))) :=
      (hf 0).mul_prod (ih (fun k => f k.succ) (fun k => hf k.succ))
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine hcomp.congr (ae_of_all _ fun g => ?_)
    change f 0 (e g).1 * ∏ k : Fin d, f k.succ ((e g).2 k) = ∏ k : Fin (d + 1), f k (g k)
    rw [Fin.prod_univ_succ]; rfl

/-- Integral of a finite product of functions on a product probability space equals the product
of the integrals. -/
private theorem integral_pi_fin_prod {d : ℕ} (μ1 : Measure ℝ) [IsProbabilityMeasure μ1]
    (f : Fin d → ℝ → ℝ) :
    (∫ g : Fin d → ℝ, ∏ k : Fin d, f k (g k) ∂(Measure.pi (fun _ : Fin d => μ1))) =
      ∏ k : Fin d, ∫ t : ℝ, f k t ∂μ1 := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (d + 1) => μ1))
        (μ1.prod (Measure.pi (fun _ : Fin d => μ1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => μ1) 0
    have h1 : (∫ g : Fin (d + 1) → ℝ, ∏ k : Fin (d + 1), f k (g k)
          ∂(Measure.pi (fun _ : Fin (d + 1) => μ1))) =
        ∫ z : ℝ × (Fin d → ℝ), f 0 z.1 * ∏ k : Fin d, f k.succ (z.2 k)
          ∂(μ1.prod (Measure.pi (fun _ : Fin d => μ1))) := by
      have hcomp := hmp.integral_comp e.measurableEmbedding
        (fun z : ℝ × (Fin d → ℝ) => f 0 z.1 * ∏ k : Fin d, f k.succ (z.2 k))
      rw [← hcomp]
      congr 1; ext g
      rw [Fin.prod_univ_succ]; rfl
    rw [h1, integral_prod_mul (f := f 0) (g := fun y : Fin d → ℝ => ∏ k : Fin d, f k.succ (y k)),
      ih (fun k => f k.succ), Fin.prod_univ_succ]

/-- The $d$-dimensional Gaussian-mixture kernel `K_d(x, y)`. -/
noncomputable def gaussKernel {d : ℕ} (q v : ℝ) (x y : Euc d) : ℝ :=
  let lam := q / (v * (1 - q ^ 2))
  Real.exp ((d : ℝ) * gaussianRate q + lam * ⟪x, y⟫_ℝ - (lam * q / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2))

theorem gaussKernel_eq_prod {d : ℕ} {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : 0 < v)
    (x y : Euc d) :
    gaussKernel q v x y = ∏ k : Fin d, gaussKernel1D q v (x k) (y k) := by
  have h1q2 : 0 < 1 - q ^ 2 := by nlinarith
  dsimp [gaussKernel, gaussKernel1D]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hpre : ((Real.sqrt (1 - q ^ 2))⁻¹) ^ d = Real.exp ((d : ℝ) * gaussianRate q) := by
    dsimp [gaussianRate]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1q2.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h1q2.le, Real.rpow_def_of_pos h1q2]
    congr 1; ring
  rw [hpre, ← Real.exp_add]
  congr 1
  have hinner : ⟪x, y⟫_ℝ = ∑ k : Fin d, x k * y k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 1; ext k; simp [mul_comm]
  have hnx : ‖x‖ ^ 2 = ∑ k : Fin d, x k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 1; ext k; simp [pow_two]
  have hny : ‖y‖ ^ 2 = ∑ k : Fin d, y k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 1; ext k; simp [pow_two]
  rw [hinner, hnx, hny, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_add_distrib]
  ring

/-- Core Tonelli–Jensen inequality for the $d$-dimensional Gaussian-mixture kernel:
`(∑ i, c i)^2 ≤ ∑ i, ∑ j, c i * c j * K_d(pts i, pts j)`. -/
theorem gaussKernel_quadratic_ge_sq_sum {d : ℕ} {ι : Type*} [Fintype ι]
    {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : 0 < v)
    (pts : ι → Euc d) (c : ι → ℝ) :
    (∑ i : ι, c i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, c i * c j * gaussKernel q v (pts i) (pts j) := by
  let μ1 : Measure ℝ := gaussMeasure1D q v
  have : IsProbabilityMeasure μ1 := gaussMeasure1D_isProb hq0 hv
  let μG : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => μ1)
  have : IsProbabilityMeasure μG := Measure.pi.instIsProbabilityMeasure _
  let H : ι → (Fin d → ℝ) → ℝ := fun i g => ∏ k : Fin d, mixFactor1D q v (g k) (pts i k)
  have hgd_meas : Measurable (fun g : ℝ => ENNReal.ofReal (gaussDensity1D q v g)) := by
    unfold gaussDensity1D; fun_prop
  have hgd_nonneg : ∀ g : ℝ, 0 ≤ gaussDensity1D q v g := fun g => by
    dsimp [gaussDensity1D]; positivity
  have hH_int1 : ∀ (k : Fin d) (i : ι),
      Integrable (fun t : ℝ => mixFactor1D q v t (pts i k)) μ1 := by
    intro k i
    change Integrable (fun t : ℝ => mixFactor1D q v t (pts i k))
      (volume.withDensity (fun g => ENNReal.ofReal (gaussDensity1D q v g)))
    rw [integrable_withDensity_iff_integrable_smul₀' hgd_meas.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hgd_nonneg _), smul_eq_mul] using
      integrable_gaussDensity1D_mul_mixFactor1D hq0 hq1 hv (pts i k)
  have hH_exp1 : ∀ (k : Fin d) (i : ι),
      (∫ t : ℝ, mixFactor1D q v t (pts i k) ∂μ1) = 1 := by
    intro k i
    change (∫ t : ℝ, mixFactor1D q v t (pts i k)
      ∂(volume.withDensity (fun g => ENNReal.ofReal (gaussDensity1D q v g)))) = 1
    rw [integral_withDensity_eq_integral_toReal_smul hgd_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hgd_nonneg _), smul_eq_mul] using
      integral_gaussDensity1D_mul_mixFactor1D hq0 hq1 hv (pts i k)
  have hH_int2 : ∀ (k : Fin d) (i j : ι),
      Integrable (fun t : ℝ => mixFactor1D q v t (pts i k) * mixFactor1D q v t (pts j k)) μ1 := by
    intro k i j
    change Integrable (fun t : ℝ => mixFactor1D q v t (pts i k) * mixFactor1D q v t (pts j k))
      (volume.withDensity (fun g => ENNReal.ofReal (gaussDensity1D q v g)))
    rw [integrable_withDensity_iff_integrable_smul₀' hgd_meas.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hgd_nonneg _), smul_eq_mul, mul_assoc] using
      integrable_gaussDensity1D_mul_mixFactor1D_sq hq0 hq1 hv (pts i k) (pts j k)
  have hH_exp2 : ∀ (k : Fin d) (i j : ι),
      (∫ t : ℝ, mixFactor1D q v t (pts i k) * mixFactor1D q v t (pts j k) ∂μ1) =
        gaussKernel1D q v (pts i k) (pts j k) := by
    intro k i j
    change (∫ t : ℝ, mixFactor1D q v t (pts i k) * mixFactor1D q v t (pts j k)
      ∂(volume.withDensity (fun g => ENNReal.ofReal (gaussDensity1D q v g)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hgd_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hgd_nonneg _), smul_eq_mul, mul_assoc] using
      integral_gaussDensity1D_mul_mixFactor1D_sq hq0 hq1 hv (pts i k) (pts j k)
  have hH_int : ∀ i : ι, Integrable (H i) μG := fun i =>
    integrable_pi_fin_prod μ1 (fun k t => mixFactor1D q v t (pts i k)) (fun k => hH_int1 k i)
  have hH_exp : ∀ i : ι, (∫ g, H i g ∂μG) = 1 := by
    intro i
    change (∫ g : Fin d → ℝ, ∏ k : Fin d, mixFactor1D q v (g k) (pts i k)
      ∂(Measure.pi (fun _ : Fin d => μ1))) = 1
    rw [integral_pi_fin_prod μ1 (fun k t => mixFactor1D q v t (pts i k))]
    simp [hH_exp1]
  have hHH_int : ∀ i j : ι, Integrable (fun g => H i g * H j g) μG := by
    intro i j
    have heq : (fun g => H i g * H j g) =
        fun g => ∏ k : Fin d, (mixFactor1D q v (g k) (pts i k) * mixFactor1D q v (g k) (pts j k)) := by
      ext g; dsimp [H]; rw [Finset.prod_mul_distrib]
    rw [heq]
    exact integrable_pi_fin_prod μ1
      (fun k t => mixFactor1D q v t (pts i k) * mixFactor1D q v t (pts j k))
      (fun k => hH_int2 k i j)
  have hHH_exp : ∀ i j : ι, (∫ g, H i g * H j g ∂μG) = gaussKernel q v (pts i) (pts j) := by
    intro i j
    have heq : (fun g => H i g * H j g) =
        fun g => ∏ k : Fin d, (mixFactor1D q v (g k) (pts i k) * mixFactor1D q v (g k) (pts j k)) := by
      ext g; dsimp [H]; rw [Finset.prod_mul_distrib]
    rw [heq]
    change (∫ g : Fin d → ℝ, ∏ k : Fin d,
        (mixFactor1D q v (g k) (pts i k) * mixFactor1D q v (g k) (pts j k))
        ∂(Measure.pi (fun _ : Fin d => μ1))) = _
    rw [integral_pi_fin_prod μ1 (fun k t => mixFactor1D q v t (pts i k) * mixFactor1D q v t (pts j k)),
      gaussKernel_eq_prod hq0 hq1 hv]
    exact Finset.prod_congr rfl fun k _ => hH_exp2 k i j
  let S : (Fin d → ℝ) → ℝ := fun g => ∑ i : ι, c i * H i g
  have hS_int : Integrable S μG :=
    integrable_finsetSum _ fun i _ => (hH_int i).const_mul (c i)
  have hS2_eq : (fun g => S g ^ 2) =
      fun g => ∑ i : ι, ∑ j : ι, (c i * c j) * (H i g * H j g) := by
    ext g; dsimp [S]; rw [sq, Finset.sum_mul_sum]
    congr 1; ext i; congr 1; ext j; ring
  have hS2_int : Integrable (fun g => S g ^ 2) μG := by
    rw [hS2_eq]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hHH_int i j).const_mul _
  let m : ℝ := ∫ g, S g ∂μG
  have hm : m = ∑ i : ι, c i := by
    dsimp [m, S]
    rw [integral_finsetSum _ fun i _ => (hH_int i).const_mul (c i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hH_exp i, mul_one]
  have hvar : 0 ≤ ∫ g, (S g - m) ^ 2 ∂μG :=
    integral_nonneg fun g => sq_nonneg _
  have hexp_var : (∫ g, (S g - m) ^ 2 ∂μG) = (∫ g, S g ^ 2 ∂μG) - m ^ 2 := by
    have hpt : (fun g => (S g - m) ^ 2) = fun g => (S g ^ 2 - (2 * m) * S g) + m ^ 2 := by
      ext g; ring
    have hsub_int : Integrable (fun g => S g ^ 2 - (2 * m) * S g) μG :=
      hS2_int.sub (hS_int.const_mul (2 * m))
    rw [hpt, integral_add hsub_int (integrable_const _),
      integral_sub hS2_int (hS_int.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change (∫ g, S g ^ 2 ∂μG) - 2 * m * m + m ^ 2 = (∫ g, S g ^ 2 ∂μG) - m ^ 2
    ring
  have hsq_le : m ^ 2 ≤ ∫ g, S g ^ 2 ∂μG := by linarith
  have hS2_eval : (∫ g, S g ^ 2 ∂μG) =
      ∑ i : ι, ∑ j : ι, c i * c j * gaussKernel q v (pts i) (pts j) := by
    rw [hS2_eq, integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hHH_int i j).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ (fun j _ => (hHH_int i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hHH_exp i j]
  rw [hm, hS2_eval] at hsq_le
  exact hsq_le

/-! ### 3. Step 1 of Theorem 1 (Finite Support) -/

/-- Step 1 of Theorem 1: for any centered finite-support probability distribution `(pts, w)` on
`Euc d` with positive second moment `d * v` and `r ∈ (0, 1)`, given Csiszár's $I$-projection
form `CsiszarIProjectionProp`, the resulting coupling `Q` satisfies `D_KL(Q ‖ w⊗w) ≤ d * I(r)`. -/
theorem theorem_1_finite_support {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    (pts : ι → Euc d) (w : ι → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hmean : ∑ i, w i • pts i = 0)
    {v r : ℝ} (hv : 0 < v) (hvar : ∑ i, w i * ‖pts i‖ ^ 2 = (d : ℝ) * v)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hCsiszar : CsiszarIProjectionProp d ι pts w v r) :
    ∃ Q : ι → ι → ℝ,
      (∀ i j, 0 < Q i j) ∧
      (∀ i j, Q i j = Q j i) ∧
      (∀ i, ∑ j, Q i j = w i) ∧
      (∑ i, ∑ j, Q i j * ⟪pts i, pts j⟫_ℝ = r * (d : ℝ) * v) ∧
      (∑ i, ∑ j, Q i j * Real.log (Q i j / (w i * w j)) ≤ (d : ℝ) * gaussianRate r) := by
  obtain ⟨Q, a, lam, hQpos, hQsym, hQmarg, hapos, hQform, hQcorr⟩ := hCsiszar
  have hQmarg2 : ∀ j, ∑ i, Q i j = w j := fun j => by
    simp_rw [hQsym _ j]; exact hQmarg j
  have hprod_corr : ∑ i : ι, ∑ j : ι, (w i * w j) * ⟪pts i, pts j⟫_ℝ = 0 := by
    have h1 : ∑ i : ι, ∑ j : ι, (w i * w j) * ⟪pts i, pts j⟫_ℝ =
        ⟪∑ i : ι, w i • pts i, ∑ j : ι, w j • pts j⟫_ℝ := by
      simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    rw [h1, hmean, inner_zero_left]
  have hlam_pos : 0 < lam := by
    have hkl1 : 0 ≤ ∑ i : ι, ∑ j : ι, Q i j * Real.log (Q i j / (w i * w j)) := by
      have hterm : ∀ i j, Q i j - w i * w j ≤ Q i j * Real.log (Q i j / (w i * w j)) := by
        intro i j
        have h1 : 1 - (w i * w j) / Q i j ≤ Real.log (Q i j / (w i * w j)) := by
          have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hw_pos i) (hw_pos j)) (hQpos i j))
          rw [Real.log_div (mul_pos (hw_pos i) (hw_pos j)).ne' (hQpos i j).ne'] at hle
          rw [Real.log_div (hQpos i j).ne' (mul_pos (hw_pos i) (hw_pos j)).ne']
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hQpos i j).le
        have h3 : Q i j * (1 - (w i * w j) / Q i j) = Q i j - w i * w j := by
          field_simp [(hQpos i j).ne']
        linarith
      have hsum_zero : ∑ i : ι, ∑ j : ι, (Q i j - w i * w j) = 0 := by
        simp [Finset.sum_sub_distrib, hQmarg, ← Finset.mul_sum, hw_sum]
      calc
        (0 : ℝ) = ∑ i : ι, ∑ j : ι, (Q i j - w i * w j) := hsum_zero.symm
        _ ≤ ∑ i : ι, ∑ j : ι, Q i j * Real.log (Q i j / (w i * w j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    have hkl2 : 0 ≤ ∑ i : ι, ∑ j : ι, (w i * w j) * Real.log ((w i * w j) / Q i j) := by
      have hterm : ∀ i j, w i * w j - Q i j ≤ (w i * w j) * Real.log ((w i * w j) / Q i j) := by
        intro i j
        have h1 : 1 - Q i j / (w i * w j) ≤ Real.log ((w i * w j) / Q i j) := by
          have hle := Real.log_le_sub_one_of_pos (div_pos (hQpos i j) (mul_pos (hw_pos i) (hw_pos j)))
          rw [Real.log_div (hQpos i j).ne' (mul_pos (hw_pos i) (hw_pos j)).ne'] at hle
          rw [Real.log_div (mul_pos (hw_pos i) (hw_pos j)).ne' (hQpos i j).ne']
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (hw_pos i) (hw_pos j)).le
        have h3 : (w i * w j) * (1 - Q i j / (w i * w j)) = w i * w j - Q i j := by
          have hne : w i * w j ≠ 0 := (mul_pos (hw_pos i) (hw_pos j)).ne'
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]
        linarith
      have hsum_zero : ∑ i : ι, ∑ j : ι, (w i * w j - Q i j) = 0 := by
        simp [Finset.sum_sub_distrib, hQmarg, ← Finset.mul_sum, hw_sum]
      calc
        (0 : ℝ) = ∑ i : ι, ∑ j : ι, (w i * w j - Q i j) := hsum_zero.symm
        _ ≤ ∑ i : ι, ∑ j : ι, (w i * w j) * Real.log ((w i * w j) / Q i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    have hlog_eq : ∀ i j, Real.log (Q i j / (w i * w j)) =
        Real.log (a i) + Real.log (a j) + lam * ⟪pts i, pts j⟫_ℝ := by
      intro i j
      rw [hQform i j, mul_div_cancel_right₀ _ (mul_pos (hw_pos i) (hw_pos j)).ne',
        Real.log_mul (mul_pos (hapos i) (hapos j)).ne' (Real.exp_pos _).ne',
        Real.log_mul (hapos i).ne' (hapos j).ne', Real.log_exp]
    have hdiff : lam * (r * (d : ℝ) * v) =
        (∑ i, ∑ j, Q i j * Real.log (Q i j / (w i * w j))) +
        (∑ i, ∑ j, (w i * w j) * Real.log ((w i * w j) / Q i j)) := by
      have hneg : ∀ i j, Real.log ((w i * w j) / Q i j) = -Real.log (Q i j / (w i * w j)) := by
        intro i j
        rw [Real.log_div (mul_pos (hw_pos i) (hw_pos j)).ne' (hQpos i j).ne',
          Real.log_div (hQpos i j).ne' (mul_pos (hw_pos i) (hw_pos j)).ne']
        ring
      simp_rw [hneg, hlog_eq]
      have h1 : ∑ i : ι, ∑ j : ι, Q i j * (Real.log (a i) + Real.log (a j) + lam * ⟪pts i, pts j⟫_ℝ) =
          2 * (∑ i : ι, w i * Real.log (a i)) + lam * (r * (d : ℝ) * v) := by
        have hsplit : ∀ i j, Q i j * (Real.log (a i) + Real.log (a j) + lam * ⟪pts i, pts j⟫_ℝ) =
            Q i j * Real.log (a i) + Q i j * Real.log (a j) + lam * (Q i j * ⟪pts i, pts j⟫_ℝ) := by
          intro i j; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQmarg]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => Q i j * Real.log (a j))]
        simp_rw [← Finset.sum_mul, hQmarg2, hQcorr]
        ring
      have h2 : ∑ i : ι, ∑ j : ι, (w i * w j) * -(Real.log (a i) + Real.log (a j) + lam * ⟪pts i, pts j⟫_ℝ) =
          -2 * (∑ i : ι, w i * Real.log (a i)) := by
        have hsplit : ∀ i j, (w i * w j) * -(Real.log (a i) + Real.log (a j) + lam * ⟪pts i, pts j⟫_ℝ) =
            -(w i * Real.log (a i)) * w j - w i * (w j * Real.log (a j)) -
              lam * ((w i * w j) * ⟪pts i, pts j⟫_ℝ) := by
          intro i j; ring
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw_sum,
          mul_one, one_mul, hprod_corr, mul_zero, sub_zero]
        have hneg_sum : ∑ i : ι, -(w i * Real.log (a i)) = -∑ i : ι, w i * Real.log (a i) :=
          Finset.sum_neg_distrib (f := fun i => w i * Real.log (a i))
        rw [hneg_sum]; ring
      rw [h1, h2]; ring
    have hlam_nonneg : 0 ≤ lam := by
      have hrdv : 0 < r * (d : ℝ) * v := by
        have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        positivity
      nlinarith
    rcases hlam_nonneg.eq_or_lt with hlam0 | hlam_gt
    · exfalso
      have hS : ∑ i : ι, a i * w i = 1 := by
        have h1 : ∀ i, a i * (∑ j, a j * w j) = 1 := by
          intro i
          have hm := hQmarg i
          simp_rw [hQform i, ← hlam0, zero_mul, Real.exp_zero, mul_one] at hm
          have hfac : ∑ j : ι, a i * a j * (w i * w j) = w i * (a i * ∑ j, a j * w j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1; ext j; ring
          rw [hfac] at hm
          exact mul_left_cancel₀ (hw_pos i).ne' (by linarith)
        have hsum : (∑ i : ι, a i * w i) ^ 2 = 1 := by
          calc
            (∑ i : ι, a i * w i) ^ 2 = ∑ i : ι, w i * (a i * ∑ j : ι, a j * w j) := by
              rw [sq, Finset.sum_mul]
              congr 1; ext i; ring
            _ = ∑ i : ι, w i * 1 := Finset.sum_congr rfl fun i _ => by rw [h1 i]
            _ = 1 := by simp [hw_sum]
        have hposS : 0 ≤ ∑ i : ι, a i * w i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hapos i).le (hw_pos i).le
        nlinarith
      have ha1 : ∀ i, a i = 1 := by
        intro i
        have hm := hQmarg i
        simp_rw [hQform i, ← hlam0, zero_mul, Real.exp_zero, mul_one] at hm
        have hfac : ∑ j : ι, a i * a j * (w i * w j) = w i * a i * ∑ j, a j * w j := by
          rw [Finset.mul_sum]
          congr 1; ext j; ring
        rw [hfac, hS, mul_one] at hm
        exact mul_left_cancel₀ (hw_pos i).ne' (by linarith)
      have hQeq : ∀ i j, Q i j = w i * w j := fun i j => by
        rw [hQform i j, ← hlam0, ha1 i, ha1 j]; simp
      simp_rw [hQeq] at hQcorr
      rw [hprod_corr] at hQcorr
      have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hrdv : 0 < r * (d : ℝ) * v := by positivity
      linarith
    · exact hlam_gt
  let t : ℝ := lam * v
  have ht : 0 < t := mul_pos hlam_pos hv
  let q : ℝ := (-1 + Real.sqrt (1 + 4 * t ^ 2)) / (2 * t)
  have hdisc : 1 < Real.sqrt (1 + 4 * t ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith
  have hq0 : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq : Real.sqrt (1 + 4 * t ^ 2) < 1 + 2 * t :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    linarith
  have h1q2 : 0 < 1 - q ^ 2 := by nlinarith
  have hq_eq : q / (v * (1 - q ^ 2)) = lam := by
    have hquad : t * q ^ 2 + q - t = 0 := by
      have hsq : Real.sqrt (1 + 4 * t ^ 2) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
      calc
        t * q ^ 2 + q - t
          = (t * (-1 + Real.sqrt (1 + 4 * t ^ 2)) ^ 2 +
              2 * t * (-1 + Real.sqrt (1 + 4 * t ^ 2)) - 4 * t ^ 3) / (4 * t ^ 2) := by
            dsimp [q]; field_simp [ht.ne']; ring
        _ = 0 := by
            rw [show (-1 + Real.sqrt (1 + 4 * t ^ 2)) ^ 2 =
              1 - 2 * Real.sqrt (1 + 4 * t ^ 2) + Real.sqrt (1 + 4 * t ^ 2) ^ 2 by ring, hsq]
            ring
    have hqt : q = t * (1 - q ^ 2) := by linarith
    dsimp [t] at hqt
    rw [div_eq_iff (mul_pos hv h1q2).ne']
    linarith
  let f : ι → ℝ := fun i =>
    a i * Real.exp (-((d : ℝ) / 2) * gaussianRate q + (lam * q / 2) * ‖pts i‖ ^ 2)
  have hf_pos : ∀ i, 0 < f i := fun i => mul_pos (hapos i) (Real.exp_pos _)
  have hfac : ∀ i j, Q i j = (f i * w i) * (f j * w j) * gaussKernel q v (pts i) (pts j) := by
    intro i j
    rw [hQform i j]
    dsimp [f, gaussKernel]
    rw [hq_eq]
    have hexp :
        Real.exp (-((d : ℝ) / 2) * gaussianRate q + lam * q / 2 * ‖pts i‖ ^ 2) *
          Real.exp (-((d : ℝ) / 2) * gaussianRate q + lam * q / 2 * ‖pts j‖ ^ 2) *
          Real.exp ((d : ℝ) * gaussianRate q + lam * ⟪pts i, pts j⟫_ℝ -
            lam * q / 2 * (‖pts i‖ ^ 2 + ‖pts j‖ ^ 2)) =
        Real.exp (lam * ⟪pts i, pts j⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      a i * a j * Real.exp (lam * ⟪pts i, pts j⟫_ℝ) * (w i * w j)
        = a i * a j * (w i * w j) * Real.exp (lam * ⟪pts i, pts j⟫_ℝ) := by ring
      _ = a i * a j * (w i * w j) *
            (Real.exp (-((d : ℝ) / 2) * gaussianRate q + lam * q / 2 * ‖pts i‖ ^ 2) *
              Real.exp (-((d : ℝ) / 2) * gaussianRate q + lam * q / 2 * ‖pts j‖ ^ 2) *
              Real.exp ((d : ℝ) * gaussianRate q + lam * ⟪pts i, pts j⟫_ℝ -
                lam * q / 2 * (‖pts i‖ ^ 2 + ‖pts j‖ ^ 2))) := by rw [hexp]
      _ = _ := by ring
  have hsum_fw_le : ∑ i : ι, f i * w i ≤ 1 := by
    have hquad := gaussKernel_quadratic_ge_sq_sum hq0 hq1 hv pts (fun i => f i * w i)
    have hsumQ : ∑ i : ι, ∑ j : ι, (f i * w i) * (f j * w j) * gaussKernel q v (pts i) (pts j) = 1 := by
      simp_rw [← hfac, hQmarg, hw_sum]
    rw [hsumQ] at hquad
    have hnonneg : 0 ≤ ∑ i : ι, f i * w i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hf_pos i).le (hw_pos i).le
    nlinarith
  have hlogf_le : ∑ i : ι, w i * Real.log (f i) ≤ 0 := by
    calc
      ∑ i : ι, w i * Real.log (f i)
        ≤ ∑ i : ι, w i * (f i - 1) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hf_pos i)) (hw_pos i).le
      _ = (∑ i : ι, f i * w i) - ∑ i : ι, w i := by
          rw [← Finset.sum_sub_distrib]
          congr 1; ext i; ring
      _ ≤ 0 := by rw [hw_sum]; linarith
  refine ⟨Q, hQpos, hQsym, hQmarg, hQcorr, ?_⟩
  have hlog_ratio : ∀ i j, Real.log (Q i j / (w i * w j)) =
      Real.log (f i) + Real.log (f j) + (d : ℝ) * gaussianRate q +
        lam * ⟪pts i, pts j⟫_ℝ - (lam * q / 2) * (‖pts i‖ ^ 2 + ‖pts j‖ ^ 2) := by
    intro i j
    have h1 : Q i j / (w i * w j) = f i * f j * gaussKernel q v (pts i) (pts j) := by
      rw [hfac i j]; field_simp [(hw_pos i).ne', (hw_pos j).ne']
    rw [h1, Real.log_mul (mul_pos (hf_pos i) (hf_pos j)).ne' (by dsimp [gaussKernel]; positivity),
      Real.log_mul (hf_pos i).ne' (hf_pos j).ne']
    dsimp [gaussKernel]
    rw [hq_eq, Real.log_exp]
    ring
  have hkl_eval :
      ∑ i : ι, ∑ j : ι, Q i j * Real.log (Q i j / (w i * w j)) =
        2 * (∑ i : ι, w i * Real.log (f i)) + (d : ℝ) * gaussianRate q +
          lam * (r * (d : ℝ) * v - q * (d : ℝ) * v) := by
    simp_rw [hlog_ratio]
    have hsplit : ∀ i j,
        Q i j * (Real.log (f i) + Real.log (f j) + (d : ℝ) * gaussianRate q +
          lam * ⟪pts i, pts j⟫_ℝ - (lam * q / 2) * (‖pts i‖ ^ 2 + ‖pts j‖ ^ 2)) =
        Q i j * Real.log (f i) + Q i j * Real.log (f j) +
          Q i j * ((d : ℝ) * gaussianRate q) + lam * (Q i j * ⟪pts i, pts j⟫_ℝ) -
          (lam * q / 2) * (Q i j * ‖pts i‖ ^ 2) - (lam * q / 2) * (Q i j * ‖pts j‖ ^ 2) := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hQmarg]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => Q i j * Real.log (f j)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => Q i j * ‖pts j‖ ^ 2)]
    simp_rw [← Finset.sum_mul, hQmarg2, hw_sum, one_mul, hQcorr, hvar]
    ring
  rw [hkl_eval]
  have htan := gaussianRate_tangent_le hq0 hq1 hr0 hr1
  have hlam_sub : lam * (r * (d : ℝ) * v - q * (d : ℝ) * v) =
      (d : ℝ) * ((q / (1 - q ^ 2)) * (r - q)) := by
    rw [← hq_eq]
    field_simp [hv.ne', h1q2.ne']
  rw [hlam_sub]
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith [mul_le_mul_of_nonneg_left htan hd_nonneg]

/-! ### 4. Step 2 of Theorem 1: Explicit Partition-Atom Lifting and General L² Extension -/

/-- Explicit conditional-expectation lifting of a finite-support coupling `Q` on partition atoms
`A : ι → Set (Euc d)` to a measure on `Euc d × Euc d`. -/
noncomputable def liftPartitionCoupling {d : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (Euc d)) (A : ι → Set (Euc d)) (Q : ι → ι → ℝ) :
    Measure (Euc d × Euc d) :=
  ∑ i : ι, ∑ j : ι,
    ENNReal.ofReal (Q i j / ((μ (A i)).toReal * (μ (A j)).toReal)) •
      ((μ.restrict (A i)).prod (μ.restrict (A j)))

private theorem map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

private theorem restrict_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i).restrict t = ∑ i ∈ s, (μ i).restrict t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.restrict_add, ih, Finset.sum_insert ha]

private theorem lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

/-- **Theorem 1 (Universal Single-Summand Gaussian-Mixture Entropy Coupling):**
For every `d ≥ 1`, every centered $L^2$ probability measure `μ` on `Euc d` with positive second
moment `d * v`, and every `r ∈ (0, 1)`, given a sequence of finite-support centered quantizations
(with Csiszár $I$-projection and Prokhorov/weak-l.s.c. limit passage), there exists a symmetric
self-coupling `Q ∈ Π(μ, μ)` with `E_Q[⟪U, V⟫] = r * d * v` and `D_KL(Q ‖ μ⊗μ) ≤ d * I(r)`. -/
theorem theorem_1_single_summand_coupling {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hInt : Integrable (fun x : Euc d => x) μ)
    {v r : ℝ} (hv : 0 < v) (hr0 : 0 < r) (hr1 : r < 1)
    (hQuant : ∀ m : ℕ, ∃ (ι : Type) (_ : Fintype ι)
      (A : ι → Set (Euc d)) (pts : ι → Euc d) (w : ι → ℝ) (vm : ℝ),
      (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = Set.univ ∧
      (∀ i, 0 < w i) ∧ (∀ i, μ (A i) = ENNReal.ofReal (w i)) ∧
      (∑ i, w i = 1) ∧
      (∀ i, ∫ x in A i, x ∂μ = w i • pts i) ∧
      (∑ i, w i • pts i = 0) ∧
      0 < vm ∧ (∑ i, w i * ‖pts i‖ ^ 2 = (d : ℝ) * vm) ∧
      |r * (d : ℝ) * vm - r * (d : ℝ) * v| ≤ 1 / ((m : ℝ) + 1) ∧
      CsiszarIProjectionProp d ι pts w vm r)
    (hWeak : WeakLimitCouplingProp μ (r * (d : ℝ) * v) ((d : ℝ) * gaussianRate r)) :
    ∃ Q : Measure (Euc d × Euc d),
      IsCoupling μ μ Q ∧ Q.map Prod.swap = Q ∧
      (∫ z : Euc d × Euc d, ⟪z.1, z.2⟫_ℝ ∂Q) = r * (d : ℝ) * v ∧
      klDiv Q (μ.prod μ) ≤ ENNReal.ofReal ((d : ℝ) * gaussianRate r) := by
  apply hWeak
  intro m
  obtain ⟨ι, _, A, pts, w, vm, hAmeas, hAdisj, hAuniv, hw_pos, hμA, hw_sum,
    hAmean, hmean, hvm_pos, hvar, hclose, hCsiszar⟩ := hQuant m
  obtain ⟨Q, hQpos, hQsym, hQmarg, hQcorr, hQkl⟩ :=
    theorem_1_finite_support hd pts w hw_pos hw_sum hmean hvm_pos hvar hr0 hr1 hCsiszar
  have hQmarg2 : ∀ j, ∑ i, Q i j = w j := fun j => by
    simp_rw [hQsym _ j]; exact hQmarg j
  have hμA_real : ∀ i, (μ (A i)).toReal = w i := fun i => by
    rw [hμA i, ENNReal.toReal_ofReal (hw_pos i).le]
  let Qm : Measure (Euc d × Euc d) := liftPartitionCoupling μ A Q
  let ρ : ι → ι → ℝ := fun i j => Q i j / (w i * w j)
  have hρ_pos : ∀ i j, 0 < ρ i j := fun i j => div_pos (hQpos i j) (mul_pos (hw_pos i) (hw_pos j))
  have hQm_eq : Qm = ∑ i : ι, ∑ j : ι,
      ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j))) := by
    dsimp [Qm, liftPartitionCoupling, ρ]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hμA_real i, hμA_real j]
  have hμ_sum : μ = ∑ i : ι, μ.restrict (A i) := by
    ext s hs
    rw [finset_sum_apply_measure]
    have hdisj : Pairwise (fun i j => Disjoint (s ∩ A i) (s ∩ A j)) := fun i j hij =>
      (hAdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hun : (⋃ i, s ∩ A i) = s := by rw [← Set.inter_iUnion, hAuniv, Set.inter_univ]
    calc
      μ s = μ (⋃ i, s ∩ A i) := by rw [hun]
      _ = ∑' i, μ (s ∩ A i) := measure_iUnion hdisj fun i => hs.inter (hAmeas i)
      _ = ∑ i, μ (s ∩ A i) := tsum_fintype _
      _ = ∑ i, (μ.restrict (A i)) s := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Measure.restrict_apply hs]
  have hfst : Qm.map Prod.fst = μ := by
    rw [hQm_eq, map_finset_sum_measure _ _ measurable_fst]
    have hterm : ∀ i : ι,
        (∑ j : ι, ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.fst =
          μ.restrict (A i) := by
      intro i
      rw [map_finset_sum_measure _ _ measurable_fst]
      have hinner : ∀ j : ι,
          (ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.fst =
            ENNReal.ofReal (Q i j / w i) • μ.restrict (A i) := by
        intro j
        rw [Measure.map_smul (hf := measurable_fst.aemeasurable), Measure.map_fst_prod,
          Measure.restrict_apply_univ, hμA j, smul_smul, ← ENNReal.ofReal_mul (hρ_pos i j).le]
        congr 2
        dsimp [ρ]; field_simp [(hw_pos i).ne', (hw_pos j).ne']
      have hsum_smul : ∀ (c : ι → ℝ≥0∞) (ν : Measure (Euc d)),
          ∑ j : ι, c j • ν = (∑ j : ι, c j) • ν := by
        intro c ν; ext s _
        simp [smul_apply, Finset.sum_mul]
      simp_rw [hinner]
      rw [hsum_smul,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hQpos i j).le (hw_pos i).le),
        ← Finset.sum_div, hQmarg i, div_self (hw_pos i).ne', ENNReal.ofReal_one, one_smul]
    simp_rw [hterm]; exact hμ_sum.symm
  have hsnd : Qm.map Prod.snd = μ := by
    rw [hQm_eq, map_finset_sum_measure _ _ measurable_snd]
    have hswap_sum :
        ∑ i : ι, (∑ j : ι, ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.snd =
        ∑ j : ι, ∑ i : ι, (ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.snd := by
      simp_rw [map_finset_sum_measure _ _ measurable_snd]
      exact Finset.sum_comm
    rw [hswap_sum]
    have hterm : ∀ j : ι,
        ∑ i : ι, (ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.snd =
          μ.restrict (A j) := by
      intro j
      have hinner : ∀ i : ι,
          (ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.snd =
            ENNReal.ofReal (Q i j / w j) • μ.restrict (A j) := by
        intro i
        rw [Measure.map_smul (hf := measurable_snd.aemeasurable), Measure.map_snd_prod,
          Measure.restrict_apply_univ, hμA i, smul_smul, ← ENNReal.ofReal_mul (hρ_pos i j).le]
        congr 2
        dsimp [ρ]; field_simp [(hw_pos i).ne', (hw_pos j).ne']
      have hsum_smul : ∀ (c : ι → ℝ≥0∞) (ν : Measure (Euc d)),
          ∑ i : ι, c i • ν = (∑ i : ι, c i) • ν := by
        intro c ν; ext s _
        simp [smul_apply, Finset.sum_mul]
      simp_rw [hinner]
      rw [hsum_smul,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hQpos i j).le (hw_pos j).le),
        ← Finset.sum_div, hQmarg2 j, div_self (hw_pos j).ne', ENNReal.ofReal_one, one_smul]
    simp_rw [hterm]; exact hμ_sum.symm
  have hProbQm : IsProbabilityMeasure Qm := by
    refine ⟨?_⟩
    have h1 : Qm Set.univ = (Qm.map Prod.fst) Set.univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
    rw [h1, hfst, measure_univ]
  have hswap : Qm.map Prod.swap = Qm := by
    rw [hQm_eq, map_finset_sum_measure _ _ measurable_swap]
    have h1 : ∀ i : ι,
        (∑ j : ι, ENNReal.ofReal (ρ i j) • ((μ.restrict (A i)).prod (μ.restrict (A j)))).map Prod.swap =
        ∑ j : ι, ENNReal.ofReal (ρ i j) • ((μ.restrict (A j)).prod (μ.restrict (A i))) := by
      intro i
      rw [map_finset_sum_measure _ _ measurable_swap]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.map_smul (hf := measurable_swap.aemeasurable), Measure.prod_swap]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hρsym : ρ j i = ρ i j := by dsimp [ρ]; rw [hQsym j i, mul_comm (w j)]
    rw [hρsym]
  let g : Euc d × Euc d → ℝ := fun z =>
    ∑ i : ι, ∑ j : ι, Set.indicator (A i ×ˢ A j) (fun _ => ρ i j) z
  have hg_meas : Measurable g := by
    apply Finset.measurable_sum; intro i _
    apply Finset.measurable_sum; intro j _
    exact measurable_const.indicator ((hAmeas i).prod (hAmeas j))
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Set.indicator_nonneg (fun _ _ => (hρ_pos i j).le) _
  have hg_ae_atom : ∀ i j : ι,
      ∀ᵐ z ∂((μ.restrict (A i)).prod (μ.restrict (A j))), g z = ρ i j := by
    intro i j
    have hmem : ∀ᵐ z ∂((μ.restrict (A i)).prod (μ.restrict (A j))), z ∈ A i ×ˢ A j := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem ((hAmeas i).prod (hAmeas j))
    filter_upwards [hmem] with z hz
    dsimp [g]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hz _
      · intro j' _ hj'
        exact Set.indicator_of_notMem (fun (h' : z ∈ A i ×ˢ A j') => (hAdisj hj').le_bot ⟨h'.2, hz.2⟩) _
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro j' _
      exact Set.indicator_of_notMem (fun (h' : z ∈ A i' ×ˢ A j') => (hAdisj hi').le_bot ⟨h'.1, hz.1⟩) _
    · intro h; exact absurd (Finset.mem_univ i) h
  have hprod_sum : μ.prod μ = ∑ i : ι, ∑ j : ι, (μ.restrict (A i)).prod (μ.restrict (A j)) := by
    conv_lhs => rw [hμ_sum]
    rw [finset_sum_prod_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod_finset_sum_measure]
  have hQm_wd : Qm = (μ.prod μ).withDensity (fun z => ENNReal.ofReal (g z)) := by
    ext s hs
    rw [hQm_eq, finset_sum_apply_measure, withDensity_apply _ hs]
    conv_rhs => rw [hprod_sum, restrict_finset_sum_measure, lintegral_finset_sum_measure_aux]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finset_sum_apply_measure, restrict_finset_sum_measure, lintegral_finset_sum_measure_aux]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply, smul_eq_mul]
    have hconst : ∀ᵐ z ∂(((μ.restrict (A i)).prod (μ.restrict (A j))).restrict s),
        ENNReal.ofReal (g z) = ENNReal.ofReal (ρ i j) := by
      filter_upwards [ae_restrict_of_ae (hg_ae_atom i j)] with z hz
      rw [hz]
    rw [lintegral_congr_ae hconst, lintegral_const, Measure.restrict_apply_univ]
  have hkl : klDiv Qm (μ.prod μ) ≤ ENNReal.ofReal ((d : ℝ) * gaussianRate r) := by
    have hkl_eq : klDiv Qm (μ.prod μ) =
        ENNReal.ofReal (∫ z, g z * Real.log (g z) ∂(μ.prod μ)) := by
      have hg_bdd : ∃ M : ℝ, ∀ z, g z ≤ M := by
        refine ⟨∑ i : ι, ∑ j : ι, ρ i j, fun z => ?_⟩
        dsimp [g]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Set.indicator_le_self' (fun _ _ => (hρ_pos i j).le) _
      obtain ⟨M, hM⟩ := hg_bdd
      have hg_i : Integrable g (μ.prod μ) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable M
          (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hg_nonneg z)]; exact hM z)
      have hg_int : Integrable (fun z => g z * Real.log (g z)) (μ.prod μ) := by
        have hmeas : Measurable (fun z => g z * Real.log (g z)) :=
          hg_meas.mul (Real.measurable_log.comp hg_meas)
        refine Integrable.of_bound hmeas.aestronglyMeasurable (max 1 (M * |Real.log M| + 1)) ?_
        filter_upwards with z
        have hz0 : 0 ≤ g z := hg_nonneg z
        have hzM : g z ≤ M := hM z
        rw [Real.norm_eq_abs]
        by_cases hz1 : g z ≤ 1
        · have hlow : -1 ≤ g z * Real.log (g z) := by
            by_cases h0 : g z = 0
            · simp [h0]
            · have hp : 0 < g z := lt_of_le_of_ne hz0 (Ne.symm h0)
              have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
              rw [Real.log_inv] at hinv
              have hmul := mul_le_mul_of_nonneg_left hinv hp.le
              have h1 : g z * (g z)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
              nlinarith
          have hhi : g z * Real.log (g z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hz0 (Real.log_nonpos hz0 hz1)
          rw [abs_le]
          constructor <;> linarith [le_max_left (1 : ℝ) (M * |Real.log M| + 1)]
        · push Not at hz1
          have hlog_nonneg : 0 ≤ Real.log (g z) := Real.log_nonneg hz1.le
          have hM1 : 1 < M := lt_of_lt_of_le hz1 hzM
          have hlog_le : Real.log (g z) ≤ Real.log M := Real.log_le_log (by linarith) hzM
          rw [abs_of_nonneg (mul_nonneg hz0 hlog_nonneg)]
          have h1 : g z * Real.log (g z) ≤ M * |Real.log M| := by
            rw [abs_of_nonneg (Real.log_nonneg hM1.le)]
            exact mul_le_mul hzM hlog_le hlog_nonneg (by linarith)
          linarith [le_max_right (1 : ℝ) (M * |Real.log M| + 1)]
      have hkl_int : Integrable (fun z => klFun (g z)) (μ.prod μ) := by
        have : (fun z => klFun (g z)) = fun z => g z * Real.log (g z) + 1 - g z := by
          ext z; rfl
        rw [this]
        exact (hg_int.add (integrable_const 1)).sub hg_i
      have hrn_eq :
          Measure.rnDeriv ((μ.prod μ).withDensity (fun z => ENNReal.ofReal (g z))) (μ.prod μ) =ᵐ[μ.prod μ]
            fun z => ENNReal.ofReal (g z) :=
        Measure.rnDeriv_withDensity (μ.prod μ) (ENNReal.measurable_ofReal.comp hg_meas)
      have hlin : (∫⁻ z, ENNReal.ofReal (klFun ((Measure.rnDeriv Qm (μ.prod μ) z).toReal)) ∂(μ.prod μ)) =
          ENNReal.ofReal (∫ z, klFun (g z) ∂(μ.prod μ)) := by
        calc
          (∫⁻ z, ENNReal.ofReal (klFun ((Measure.rnDeriv Qm (μ.prod μ) z).toReal)) ∂(μ.prod μ))
            = ∫⁻ z, ENNReal.ofReal (klFun (g z)) ∂(μ.prod μ) := by
              rw [hQm_wd]
              apply lintegral_congr_ae
              filter_upwards [hrn_eq] with z hz
              rw [hz, ENNReal.toReal_ofReal (hg_nonneg z)]
          _ = ENNReal.ofReal (∫ z, klFun (g z) ∂(μ.prod μ)) :=
              (ofReal_integral_eq_lintegral_ofReal hkl_int
                (ae_of_all _ fun z => klFun_nonneg (hg_nonneg z))).symm
      have hkl_form : klDiv Qm (μ.prod μ) =
          ∫⁻ z, ENNReal.ofReal (klFun ((Measure.rnDeriv Qm (μ.prod μ) z).toReal)) ∂(μ.prod μ) := by
        apply klDiv_eq_lintegral_klFun_of_ac
        rw [hQm_wd]; exact withDensity_absolutelyContinuous _ _
      rw [hkl_form, hlin]
      congr 1
      have hsum_g : (∫ z, g z ∂(μ.prod μ)) = 1 := by
        have h1 := withDensity_apply (μ := μ.prod μ) (fun z => ENNReal.ofReal (g z)) MeasurableSet.univ
        rw [← hQm_wd, measure_univ, Measure.restrict_univ] at h1
        rw [← ofReal_integral_eq_lintegral_ofReal hg_i (ae_of_all _ hg_nonneg)] at h1
        have h1' := congrArg ENNReal.toReal h1
        simpa [ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)] using h1'.symm
      have hklf : (fun z => klFun (g z)) = fun z => g z * Real.log (g z) + (1 - g z) := by
        ext z; unfold klFun; ring
      have h1g : Integrable (fun z => 1 - g z) (μ.prod μ) := (integrable_const 1).sub hg_i
      rw [hklf, integral_add hg_int h1g, integral_sub (integrable_const 1) hg_i, integral_const, hsum_g]
      simp
    rw [hkl_eq]
    apply ENNReal.ofReal_le_ofReal
    have hval : (∫ z, g z * Real.log (g z) ∂(μ.prod μ)) =
        ∑ i : ι, ∑ j : ι, Q i j * Real.log (Q i j / (w i * w j)) := by
      have hint_atom : ∀ i j : ι,
          Integrable (fun z => g z * Real.log (g z)) ((μ.restrict (A i)).prod (μ.restrict (A j))) := by
        intro i j
        refine Integrable.of_bound
          (hg_meas.mul (Real.measurable_log.comp hg_meas)).aestronglyMeasurable
          (|ρ i j * Real.log (ρ i j)|) ?_
        filter_upwards [hg_ae_atom i j] with z hz
        rw [hz, Real.norm_eq_abs]
      conv_lhs => rw [hprod_sum]
      rw [integral_finsetSum_measure (fun i _ => integrable_finsetSum_measure.mpr fun j _ => hint_atom i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum_measure (fun j _ => hint_atom i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hae : ∀ᵐ z ∂((μ.restrict (A i)).prod (μ.restrict (A j))),
          g z * Real.log (g z) = ρ i j * Real.log (ρ i j) := by
        filter_upwards [hg_ae_atom i j] with z hz; rw [hz]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
        ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, ENNReal.toReal_mul, hμA_real i, hμA_real j]
      dsimp [ρ]
      field_simp [(hw_pos i).ne', (hw_pos j).ne']
    rw [hval]; exact hQkl
  have hinner_eval : (∫ z : Euc d × Euc d, ⟪z.1, z.2⟫_ℝ ∂Qm) = r * (d : ℝ) * vm := by
    have hcoord_int : ∀ (i j : ι) (k : Fin d),
        Integrable (fun z : Euc d × Euc d => EuclideanSpace.proj k z.1 * EuclideanSpace.proj k z.2)
          ((μ.restrict (A i)).prod (μ.restrict (A j))) := by
      intro i j k
      have hk : Integrable (fun x : Euc d => EuclideanSpace.proj k x) μ :=
        ContinuousLinearMap.integrable_comp (EuclideanSpace.proj k : Euc d →L[ℝ] ℝ) hInt
      exact (hk.restrict).mul_prod (hk.restrict)
    have hinner_int_atom : ∀ i j : ι,
        Integrable (fun z : Euc d × Euc d => ⟪z.1, z.2⟫_ℝ)
          ((μ.restrict (A i)).prod (μ.restrict (A j))) := by
      intro i j
      have heq : (fun z : Euc d × Euc d => ⟪z.1, z.2⟫_ℝ) =
          fun z => ∑ k : Fin d, EuclideanSpace.proj k z.1 * EuclideanSpace.proj k z.2 := by
        ext z; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_; simp [mul_comm]
      rw [heq]
      exact integrable_finsetSum _ fun k _ => hcoord_int i j k
    have hinner_atom : ∀ i j : ι,
        (∫ z : Euc d × Euc d, ⟪z.1, z.2⟫_ℝ ∂((μ.restrict (A i)).prod (μ.restrict (A j)))) =
          w i * w j * ⟪pts i, pts j⟫_ℝ := by
      intro i j
      have heq : (fun z : Euc d × Euc d => ⟪z.1, z.2⟫_ℝ) =
          fun z => ∑ k : Fin d, EuclideanSpace.proj k z.1 * EuclideanSpace.proj k z.2 := by
        ext z; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_; simp [mul_comm]
      rw [heq, integral_finsetSum _ fun k _ => hcoord_int i j k]
      have hterm : ∀ k : Fin d,
          (∫ z : Euc d × Euc d, EuclideanSpace.proj k z.1 * EuclideanSpace.proj k z.2
            ∂((μ.restrict (A i)).prod (μ.restrict (A j)))) =
            (w i * pts i k) * (w j * pts j k) := by
        intro k
        rw [integral_prod_mul (f := fun x : Euc d => EuclideanSpace.proj k x)
          (g := fun y : Euc d => EuclideanSpace.proj k y)]
        have hk1 : (∫ x in A i, EuclideanSpace.proj k x ∂μ) = w i * pts i k := by
          have := (EuclideanSpace.proj k).integral_comp_comm (hInt.restrict (s := A i))
          rw [hAmean i] at this
          simpa [smul_eq_mul] using this
        have hk2 : (∫ y in A j, EuclideanSpace.proj k y ∂μ) = w j * pts j k := by
          have := (EuclideanSpace.proj k).integral_comp_comm (hInt.restrict (s := A j))
          rw [hAmean j] at this
          simpa [smul_eq_mul] using this
        rw [hk1, hk2]
      simp_rw [hterm]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; simp; ring
    rw [hQm_eq, integral_finsetSum_measure]
    · simp_rw [← hQcorr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (hρ_pos i j).le, smul_eq_mul,
          hinner_atom i j]
        dsimp [ρ]; field_simp [(hw_pos i).ne', (hw_pos j).ne']
      · intro j _
        exact (hinner_int_atom i j).smul_measure ENNReal.ofReal_ne_top
    · intro i _
      apply integrable_finsetSum_measure.mpr
      intro j _
      exact (hinner_int_atom i j).smul_measure ENNReal.ofReal_ne_top
  refine ⟨Qm, ⟨hProbQm, hfst, hsnd⟩, hswap, hkl, ?_⟩
  rw [hinner_eval]
  exact hclose

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
