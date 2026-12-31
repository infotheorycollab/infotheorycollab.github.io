import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Core Definitions for `witsenhausen-certified-lower-bound`

Standard normal density `phi`, harmonic-mean weight `psi`, binary risk `F_bin`,
and lattice-chain weights `chainX`, `chainW`, matching Sections II–III of
*A Certified Lower Bound on the Optimal Cost of Witsenhausen's Counterexample*.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Finset Real
open scoped BigOperators

/-- Standard normal density `φ(z) = exp(-z² / 2) / √(2π)`. -/
def phi (z : ℝ) : ℝ :=
  Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Centered Gaussian density with standard deviation `σ > 0`. -/
def gaussPdf (σ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))

/-- Harmonic-mean weight `ψ(a, b) = ab / (a + b)` (with `ψ(0, 0) = 0` by Lean's `0 / 0 = 0`). -/
def psi (a b : ℝ) : ℝ :=
  a * b / (a + b)

/-- Binary hypothesis testing risk `F_{a,b}(t)` from eq. (4). -/
def F_bin (a b t : ℝ) : ℝ :=
  t ^ 2 * ∫ y : ℝ, psi (a * phi y) (b * phi (y - t))

/-- Lattice chain index set `{-n, ..., n}`. -/
def chainIdx (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Lattice link index set `{-n, ..., n - 1}`. -/
def linkIdx (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)

/-- `i`-th chain point `x_i(r) = r + i d`. -/
def chainX (d r : ℝ) (i : ℤ) : ℝ :=
  r + (i : ℝ) * d

/-- Unnormalized Gaussian weight `w_i(r) = exp(-x_i(r)² / (2σ²))`. -/
def chainW (σ d r : ℝ) (i : ℤ) : ℝ :=
  Real.exp (-(chainX d r i) ^ 2 / (2 * σ ^ 2))

/-! ### Basic properties of `phi` -/

lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.mpr (by positivity)

lemma phi_pos (z : ℝ) : 0 < phi z := by
  unfold phi
  exact div_pos (Real.exp_pos _) sqrt_two_pi_pos

lemma phi_nonneg (z : ℝ) : 0 ≤ phi z := (phi_pos z).le

lemma phi_even (z : ℝ) : phi (-z) = phi z := by
  unfold phi
  rw [neg_sq]

lemma phi_zero : phi 0 = 1 / Real.sqrt (2 * Real.pi) := by
  simp [phi]

lemma phi_le_phi_zero (z : ℝ) : phi z ≤ phi 0 := by
  unfold phi
  apply div_le_div_of_nonneg_right _ sqrt_two_pi_pos.le
  rw [show -(0 : ℝ) ^ 2 / 2 = 0 by ring, Real.exp_zero]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])

lemma continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

lemma measurable_phi : Measurable phi := continuous_phi.measurable

lemma integrable_phi : Integrable phi := by
  unfold phi
  have h : Integrable (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : (fun z : ℝ => Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z; rw [div_eq_inv_mul]; ring_nf
  rw [heq]
  exact h.const_mul _

lemma integral_phi : ∫ z : ℝ, phi z = 1 := by
  unfold phi
  have heq : (fun z : ℝ => Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z; rw [div_eq_inv_mul]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ sqrt_two_pi_pos.ne'

lemma integral_gaussPdf {σ : ℝ} (hσ : 0 < σ) : ∫ x : ℝ, gaussPdf σ x = 1 := by
  unfold gaussPdf
  have heq : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))) =
      fun x : ℝ => (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
    ext x; rw [div_eq_inv_mul]; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian (1 / (2 * σ ^ 2))]
  have h1 : Real.pi / (1 / (2 * σ ^ 2)) = σ ^ 2 * (2 * Real.pi) := by field_simp
  rw [h1, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  exact inv_mul_cancel₀ (mul_pos hσ sqrt_two_pi_pos).ne'

lemma integrable_gaussPdf {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussPdf σ) := by
  unfold gaussPdf
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))) =
      fun x : ℝ => (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
    ext x; rw [div_eq_inv_mul]; congr 2; ring
  rw [heq]
  exact h.const_mul _

lemma integrable_sq_mul_phi : Integrable (fun z : ℝ => z ^ 2 * phi z) := by
  unfold phi
  have h : Integrable (fun z : ℝ => z ^ 2 * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) := by
    simpa [pow_two] using integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)
      (s := 2) (by norm_num)
  have heq : (fun z : ℝ => z ^ 2 * (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi))) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (z ^ 2 * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) := by
    ext z; ring_nf
  rw [heq]
  exact h.const_mul _

lemma integrable_abs_mul_phi : Integrable (fun z : ℝ => |z| * phi z) := by
  refine (integrable_phi.add integrable_sq_mul_phi).mono'
    (continuous_abs.mul continuous_phi).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg z) (phi_nonneg z))]
  have h1 : |z| ≤ 1 + z ^ 2 := by
    have : (|z| - 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs z]
  show |z| * phi z ≤ phi z + z ^ 2 * phi z
  nlinarith [phi_nonneg z]

lemma integral_sq_mul_phi : ∫ z : ℝ, z ^ 2 * phi z = 1 := by
  -- Integration by parts: d/dz (-z * phi z) = (z^2 - 1) * phi z
  have hderiv : ∀ z : ℝ, HasDerivAt (fun x => -x * phi x) ((z ^ 2 - 1) * phi z) z := by
    intro z
    unfold phi
    have h1 : HasDerivAt (fun x => -x ^ 2 / 2) (-z) z := by
      have := ((hasDerivAt_pow 2 z).neg).div_const (2 : ℝ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun x => Real.exp (-x ^ 2 / 2)) (Real.exp (-z ^ 2 / 2) * (-z)) z :=
      h1.exp
    have h3 : HasDerivAt (fun x => Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
        (Real.exp (-z ^ 2 / 2) * (-z) / Real.sqrt (2 * Real.pi)) z :=
      h2.div_const _
    have h4 : HasDerivAt (fun x => -x) (-1) z := (hasDerivAt_id z).neg
    convert h4.mul h3 using 1; ring
  have hint : Integrable (fun z : ℝ => (z ^ 2 - 1) * phi z) := by
    have : (fun z : ℝ => (z ^ 2 - 1) * phi z) = fun z => z ^ 2 * phi z - phi z := by
      ext z; ring
    rw [this]
    exact integrable_sq_mul_phi.sub integrable_phi
  have htend_top : Filter.Tendsto (fun x : ℝ => -x * phi x) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) Filter.atTop Filter.atTop := by
        refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
        exact Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have h0 : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x ^ 2)))
          Filter.atTop (nhds 0) := by
        have hbase : Filter.Tendsto (fun u : ℝ => u * Real.exp (-u)) Filter.atTop (nhds 0) := by
          simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        exact hbase.comp hsq
      refine squeeze_zero_norm' (a := fun x => (1 / 2 : ℝ) * x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x ^ 2))) ?_ h0
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : x ≤ (1 / 2 : ℝ) * x ^ 2 := by nlinarith
      have heq : Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.exp (-((1 / 2 : ℝ) * x ^ 2)) := by
        congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    have heq : (fun x : ℝ => -x * phi x) =
        fun x => -(Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      ext x; unfold phi; ring_nf
    rw [heq]
    simpa using h.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  have htend_bot : Filter.Tendsto (fun x : ℝ => -x * phi x) Filter.atBot (nhds 0) := by
    have hcomp := (htend_top.comp Filter.tendsto_neg_atBot_atTop).neg
    have heq : (fun x : ℝ => -x * phi x) = fun x => -(-(-x) * phi (-x)) := by
      ext x; rw [phi_even]; ring
    rw [heq]
    simpa [Function.comp_def] using hcomp
  have hzero : ∫ z : ℝ, (z ^ 2 - 1) * phi z = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto hderiv hint htend_bot htend_top
  have hsplit : ∫ z : ℝ, (z ^ 2 - 1) * phi z = (∫ z : ℝ, z ^ 2 * phi z) - ∫ z : ℝ, phi z := by
    rw [← integral_sub integrable_sq_mul_phi integrable_phi]
    congr 1; ext z; ring
  rw [hsplit, integral_phi] at hzero
  linarith

lemma integral_abs_mul_phi_le_one : ∫ z : ℝ, |z| * phi z ≤ 1 := by
  -- |z| ≤ (1 + z^2) / 2
  have hle : ∫ z : ℝ, |z| * phi z ≤ ∫ z : ℝ, ((1 + z ^ 2) / 2) * phi z := by
    refine integral_mono integrable_abs_mul_phi ?_ ?_
    · have : (fun z : ℝ => ((1 + z ^ 2) / 2) * phi z) =
          fun z => (1 / 2 : ℝ) * (phi z + z ^ 2 * phi z) := by ext z; ring
      rw [this]
      exact (integrable_phi.add integrable_sq_mul_phi).const_mul _
    · intro z
      have : (|z| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_abs z]
      exact mul_le_mul_of_nonneg_right h1 (phi_nonneg z)
  have hval : ∫ z : ℝ, ((1 + z ^ 2) / 2) * phi z = 1 := by
    have : (fun z : ℝ => ((1 + z ^ 2) / 2) * phi z) =
        fun z => (1 / 2 : ℝ) * (phi z + z ^ 2 * phi z) := by ext z; ring
    rw [this, integral_const_mul, integral_add integrable_phi integrable_sq_mul_phi,
      integral_phi, integral_sq_mul_phi]
    ring
  linarith

/-! ### Basic properties of `psi` -/

lemma psi_zero_zero : psi 0 0 = 0 := by simp [psi]

lemma psi_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ psi a b := by
  unfold psi; positivity

lemma psi_comm (a b : ℝ) : psi a b = psi b a := by
  unfold psi; rw [mul_comm, add_comm]

lemma psi_le_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : psi a b ≤ a := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    simp [psi, ha0]
  unfold psi
  rw [div_le_iff₀ h]
  nlinarith

lemma psi_le_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : psi a b ≤ b := by
  rw [psi_comm]; exact psi_le_left hb ha

lemma psi_mono_left {a a' b : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a') (hb : 0 ≤ b) :
    psi a b ≤ psi a' b := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [psi, ha0, hb0]
  have h' : 0 < a' + b := by linarith
  unfold psi
  rw [div_le_div_iff₀ h h']
  nlinarith [sq_nonneg b]

lemma psi_mono_right {a b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbb' : b ≤ b') :
    psi a b ≤ psi a b' := by
  rw [psi_comm a b, psi_comm a b']
  exact psi_mono_left hb hbb' ha

lemma psi_pos_hom {c a b : ℝ} (hc : 0 ≤ c) : psi (c * a) (c * b) = c * psi a b := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp [psi]
  unfold psi
  rw [← mul_add, ← mul_div_assoc]
  field_simp

lemma psi_le_quad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s s' p : ℝ) :
    (s' - s) ^ 2 * psi a b ≤ a * (p - s) ^ 2 + b * (p - s') ^ 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [psi, ha0, hb0]
  unfold psi
  rw [← mul_div_assoc, div_le_iff₀ h]
  linarith only [sq_nonneg (a * (p - s) + b * (p - s'))]

lemma psi_superadditive {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    psi a₁ b₁ + psi a₂ b₂ ≤ psi (a₁ + a₂) (b₁ + b₂) := by
  rcases (add_nonneg ha₁ hb₁).eq_or_lt with h₁ | h₁
  · have ha : a₁ = 0 := by linarith
    have hb : b₁ = 0 := by linarith
    simp [psi, ha, hb]
  rcases (add_nonneg ha₂ hb₂).eq_or_lt with h₂ | h₂
  · have ha : a₂ = 0 := by linarith
    have hb : b₂ = 0 := by linarith
    simp [psi, ha, hb]
  have h12 : 0 < (a₁ + a₂) + (b₁ + b₂) := by linarith
  unfold psi
  rw [div_add_div _ _ h₁.ne' h₂.ne', div_le_div_iff₀ (mul_pos h₁ h₂) h12]
  have : ((a₁ + a₂) * (b₁ + b₂)) * ((a₁ + b₁) * (a₂ + b₂)) -
      (a₁ * b₁ * (a₂ + b₂) + (a₁ + b₁) * (a₂ * b₂)) * (a₁ + a₂ + (b₁ + b₂)) =
      (a₁ * b₂ - a₂ * b₁) ^ 2 := by ring
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]

lemma psi_concave_comb {a₁ b₁ a₂ b₂ θ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * psi a₁ b₁ + θ * psi a₂ b₂ ≤
      psi ((1 - θ) * a₁ + θ * a₂) ((1 - θ) * b₁ + θ * b₂) := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  rw [← psi_pos_hom h1, ← psi_pos_hom hθ0]
  exact psi_superadditive (mul_nonneg h1 ha₁) (mul_nonneg h1 hb₁)
    (mul_nonneg hθ0 ha₂) (mul_nonneg hθ0 hb₂)

/-! ### Sech representation of `F_bin` (eq. (5)) -/

lemma psi_gauss_shift {a b t y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    psi (a * phi (y + t / 2)) (b * phi (y - t / 2)) =
      Real.sqrt (a * b) * (1 / 2) * Real.exp (-t ^ 2 / 8) *
        (phi y / Real.cosh (t * y / 2 + Real.log (b / a) / 2)) := by
  set lam := Real.log (b / a) / 2
  have hlam : Real.exp lam = Real.sqrt (b / a) := by
    rw [show lam = Real.log (b / a) * (1 / 2) by ring, ← Real.rpow_def_of_pos (div_pos hb ha),
      Real.sqrt_eq_rpow]
  have hmlam : Real.exp (-lam) = Real.sqrt (a / b) := by
    rw [Real.exp_neg, hlam, ← Real.sqrt_inv, inv_div]
  have hphi1 : phi (y + t / 2) = phi y * Real.exp (-t ^ 2 / 8) * Real.exp (-t * y / 2) := by
    unfold phi
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hphi2 : phi (y - t / 2) = phi y * Real.exp (-t ^ 2 / 8) * Real.exp (t * y / 2) := by
    unfold phi
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have ha_eq : a = Real.sqrt (a * b) * Real.exp (-lam) := by
    rw [hmlam, ← Real.sqrt_mul (mul_pos ha hb).le]
    have : a * b * (a / b) = a ^ 2 := by field_simp
    rw [this, Real.sqrt_sq ha.le]
  have hb_eq : b = Real.sqrt (a * b) * Real.exp lam := by
    rw [hlam, ← Real.sqrt_mul (mul_pos ha hb).le]
    have : a * b * (b / a) = b ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hb.le]
  set C := Real.sqrt (a * b) * (phi y * Real.exp (-t ^ 2 / 8))
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr (mul_pos ha hb)) (mul_pos (phi_pos y) (Real.exp_pos _))
  have hA : a * phi (y + t / 2) = C * Real.exp (-(t * y / 2 + lam)) := by
    rw [ha_eq, hphi1, show -(t * y / 2 + lam) = -lam + (-t * y / 2) by ring, Real.exp_add]
    dsimp only [C]; ring
  have hB : b * phi (y - t / 2) = C * Real.exp (t * y / 2 + lam) := by
    rw [hb_eq, hphi2, show t * y / 2 + lam = lam + t * y / 2 by ring, Real.exp_add]
    dsimp only [C]; ring
  rw [hA, hB, psi_pos_hom hC.le]
  unfold psi
  have hexp_mul : Real.exp (-(t * y / 2 + lam)) * Real.exp (t * y / 2 + lam) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_add : Real.exp (-(t * y / 2 + lam)) + Real.exp (t * y / 2 + lam) =
      2 * Real.cosh (t * y / 2 + lam) := by
    rw [Real.cosh_eq]; ring
  rw [hexp_mul, hexp_add]
  have hcosh : 0 < Real.cosh (t * y / 2 + lam) := Real.cosh_pos _
  dsimp only [C]
  field_simp

/-- Equation (5): Sech representation of the binary risk `F_{a,b}(t)`. -/
theorem F_bin_eq_sech {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    F_bin a b t = Real.sqrt (a * b) * (t ^ 2 / 2) * Real.exp (-t ^ 2 / 8) *
      ∫ z : ℝ, phi z / Real.cosh (t * z / 2 + Real.log (b / a) / 2) := by
  unfold F_bin
  rw [← integral_add_right_eq_self (fun y => psi (a * phi y) (b * phi (y - t))) (t / 2)]
  have hsub : ∀ z : ℝ, z + t / 2 - t = z - t / 2 := fun z => by ring
  simp_rw [hsub, psi_gauss_shift ha hb]
  rw [integral_const_mul]
  ring

lemma integrable_psi_gauss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    Integrable (fun y : ℝ => psi (a * phi y) (b * phi (y - t))) := by
  refine (integrable_phi.const_mul a).mono' ?_ ?_
  · have hc : Continuous (fun y : ℝ => psi (a * phi y) (b * phi (y - t))) := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp [psi]; exact continuous_const
      unfold psi
      refine Continuous.div ?_ ?_ ?_
      · exact (continuous_const.mul continuous_phi).mul
          (continuous_const.mul (continuous_phi.comp (continuous_id.sub continuous_const)))
      · exact (continuous_const.mul continuous_phi).add
          (continuous_const.mul (continuous_phi.comp (continuous_id.sub continuous_const)))
      · intro y
        exact (add_pos_of_pos_of_nonneg (mul_pos ha' (phi_pos y))
          (mul_nonneg hb (phi_nonneg _))).ne'
    exact hc.aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (psi_nonneg (mul_nonneg ha (phi_nonneg _)) (mul_nonneg hb (phi_nonneg _)))]
    exact psi_le_left (mul_nonneg ha (phi_nonneg _)) (mul_nonneg hb (phi_nonneg _))

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
