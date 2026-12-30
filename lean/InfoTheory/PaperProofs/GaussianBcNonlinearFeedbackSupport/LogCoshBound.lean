import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 2 (Polynomial Bound on `ln cosh`)

Proves Lemma 2 of *Nonlinear Feedback Beats Linear Feedback on the Gaussian Broadcast Channel
at Low SNR*:

For every `y : ℝ`,
`Real.log (Real.cosh y) ≤ y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45`.

Also proves the elementary integrability bound `|u * t - Real.log (Real.cosh t)| ≤ 2 * |t|`
for `|u| ≤ 1`, and `0 ≤ Real.log (Real.cosh t) ≤ |t|`.
-/

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

/-- Derivative of `Real.tanh`: `HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x`. -/
lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hdiv : HasDerivAt (fun z => Real.sinh z / Real.cosh z)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have heq : (fun z => Real.sinh z / Real.cosh z) = Real.tanh := by
    funext z; exact (Real.tanh_eq_sinh_div_cosh z).symm
  rw [heq] at hdiv
  convert hdiv using 1
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp

/-- `Real.tanh y ≤ y` for `y ≥ 0`. -/
lemma tanh_le_self {y : ℝ} (hy : 0 ≤ y) : Real.tanh y ≤ y := by
  let f : ℝ → ℝ := fun x => x - Real.tanh x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.tanh x ^ 2) x := by
    intro x
    have h := (hasDerivAt_id' x).sub (hasDerivAt_tanh x)
    convert h using 1; ring
  have hf_diff : Differentiable ℝ f := fun x => (hf_deriv x).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn (fun x _ => by rw [(hf_deriv x).deriv]; positivity)
  have h0 : f 0 ≤ f y := hmono (le_rfl : (0 : ℝ) ≤ 0) hy hy
  simp only [f, Real.tanh_zero, sub_zero] at h0
  linarith

/-- `y - y ^ 3 / 3 ≤ Real.tanh y` for `y ≥ 0`. -/
lemma sub_cube_div_three_le_tanh {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 3 ≤ Real.tanh y := by
  let g : ℝ → ℝ := fun x => Real.tanh x - (x - x ^ 3 / 3)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ 2 - Real.tanh x ^ 2) x := by
    intro x
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 3) (1 - 3 * x ^ 2 / 3) x :=
      (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)
    have h := (hasDerivAt_tanh x).sub hp
    convert h using 1; ring
  have hg_diff : Differentiable ℝ g := fun x => (hg_deriv x).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun x hx => by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        have ht0 : 0 ≤ Real.tanh x := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg (Real.sinh_nonneg_iff.mpr hx0) (Real.cosh_pos x).le
        have htx : Real.tanh x ≤ x := tanh_le_self hx0
        nlinarith
  have h0 : g 0 ≤ g y := hmono (le_rfl : (0 : ℝ) ≤ 0) hy hy
  simp only [g, Real.tanh_zero] at h0
  linarith

/-- **Lemma 2 (`lem:lncosh`).** For every real `y`,
    `Real.log (Real.cosh y) ≤ y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45`. -/
theorem log_cosh_le_poly (y : ℝ) :
    Real.log (Real.cosh y) ≤ y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x →
      Real.log (Real.cosh x) ≤ x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 by
    rcases le_total 0 y with hy | hy
    · exact hnonneg y hy
    · have := hnonneg (-y) (neg_nonneg.mpr hy)
      rwa [Real.cosh_neg, neg_sq, show (-y) ^ 4 = y ^ 4 by ring,
        show (-y) ^ 6 = y ^ 6 by ring] at this
  intro x hx
  let ψ : ℝ → ℝ := fun t => t - t ^ 3 / 3 + 2 * t ^ 5 / 15 - Real.tanh t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (Real.tanh t ^ 2 - t ^ 2 + 2 * t ^ 4 / 3) t := by
    intro t
    have h1 := hasDerivAt_id' t
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h5 := ((hasDerivAt_pow 5 t).const_mul 2).div_const 15
    have h := ((h1.sub h3).add h5).sub (hasDerivAt_tanh t)
    convert h using 1; ring
  have hψ_diff : Differentiable ℝ ψ := fun t => (hψ_deriv t).differentiableAt
  have hψ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t := by
    have hmono : MonotoneOn ψ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_diff.continuous.continuousOn
        hψ_diff.differentiableOn fun t ht => by
          rw [(hψ_deriv t).deriv]
          have ht0 : 0 ≤ t := interior_subset ht
          by_cases hle : t ^ 2 ≤ 3
          · have hbase : 0 ≤ t - t ^ 3 / 3 := by nlinarith
            have htan := sub_cube_div_three_le_tanh ht0
            have hsq : (t - t ^ 3 / 3) ^ 2 ≤ Real.tanh t ^ 2 := by nlinarith
            have hexp : (t - t ^ 3 / 3) ^ 2 - t ^ 2 + 2 * t ^ 4 / 3 = t ^ 6 / 9 := by ring
            have : 0 ≤ t ^ 6 / 9 := by positivity
            linarith
          · push Not at hle
            have hpoly : 0 < 2 * t ^ 4 / 3 - t ^ 2 := by nlinarith
            have hsq : 0 ≤ Real.tanh t ^ 2 := sq_nonneg _
            linarith
    intro t ht
    have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    have hψ0 : ψ 0 = 0 := by simp [ψ, Real.tanh_zero]
    linarith
  let φ : ℝ → ℝ := fun t => t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 - Real.log (Real.cosh t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := by
    intro t
    have hlog : HasDerivAt (fun z => Real.log (Real.cosh z)) (Real.tanh t) t := by
      have h := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
      rwa [← Real.tanh_eq_sinh_div_cosh] at h
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    have h4 := (hasDerivAt_pow 4 t).div_const 12
    have h6 := (hasDerivAt_pow 6 t).div_const 45
    have h := ((h2.sub h4).add h6).sub hlog
    convert h using 1; simp only [ψ]; ring
  have hφ_diff : Differentiable ℝ φ := fun t => (hφ_deriv t).differentiableAt
  have hφ_mono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_diff.continuous.continuousOn
      hφ_diff.differentiableOn fun t ht => by
        rw [(hφ_deriv t).deriv]
        exact hψ_nonneg t (interior_subset ht)
  have h0 : φ 0 ≤ φ x := hφ_mono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [φ, Real.cosh_zero, Real.log_one] at h0
  linarith

/-- `0 ≤ Real.log (Real.cosh t)`. -/
lemma log_cosh_nonneg (t : ℝ) : 0 ≤ Real.log (Real.cosh t) :=
  Real.log_nonneg (Real.one_le_cosh t)

/-- `Real.log (Real.cosh t) ≤ |t|`. -/
lemma log_cosh_le_abs (t : ℝ) : Real.log (Real.cosh t) ≤ |t| := by
  have h1 : Real.cosh t ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    have ha : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
    have hb : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
    linarith
  have h2 := Real.log_le_log (Real.cosh_pos t) h1
  rwa [Real.log_exp] at h2

/-- Integrability helper used in Lemma 3: for `|u| ≤ 1`,
    `|u * t - Real.log (Real.cosh t)| ≤ 2 * |t|`. -/
lemma abs_mul_sub_log_cosh_le {u t : ℝ} (hu : |u| ≤ 1) :
    |u * t - Real.log (Real.cosh t)| ≤ 2 * |t| := by
  have h1 : |u * t| ≤ |t| := by
    rw [abs_mul]
    calc |u| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hu (abs_nonneg t)
      _ = |t| := one_mul _
  have h2 : |Real.log (Real.cosh t)| ≤ |t| := by
    rw [abs_of_nonneg (log_cosh_nonneg t)]
    exact log_cosh_le_abs t
  calc |u * t - Real.log (Real.cosh t)|
      ≤ |u * t| + |Real.log (Real.cosh t)| := abs_sub _ _
    _ ≤ |t| + |t| := add_le_add h1 h2
    _ = 2 * |t| := by ring

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
