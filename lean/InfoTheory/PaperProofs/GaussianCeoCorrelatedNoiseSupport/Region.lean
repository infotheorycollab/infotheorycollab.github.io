import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.Core.Entropy

/-!
# Gaussian Berger–Tung region of the normalized difference problem

The normalized difference problem reconstructs `T = A - c B` from separately encoded unit-variance
jointly Gaussian `(A, B)` with correlation `r ∈ (0, 1)`.  A Gaussian test channel
`U₁ = A + N₁`, `U₂ = B + N₂` is described by its precisions `b₁, b₂ ≥ 0` (`bᵢ = 1 / Var Nᵢ`,
`bᵢ = 0` being the "no description" channel).  With `α = 1 - r²` the standard Gaussian formulas give

* `I(A, B; U₁, U₂) = ½ log₂ Z`, `I(A; U₁ | U₂) = ½ log₂ (Z / (1 + b₂))`,
  `I(B; U₂ | U₁) = ½ log₂ (Z / (1 + b₁))`, where `Z = 1 + b₁ + b₂ + α b₁ b₂`;
* the posterior covariance `E = Z⁻¹ [[1 + α b₂, r], [r, 1 + α b₁]]`, so the MMSE of `T` is
  `(E₁₁ + c² E₂₂ - 2 c E₁₂) = ((1 + α b₂) + c² (1 + α b₁) - 2 c r) / Z`.

`gaussBTPoints r c d` is the set of rate pairs meeting the Berger–Tung constraints for one such
channel with MMSE at most `d`, and `RBTG r c d` is the closure of its convex hull.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `Z = 1 + b₁ + b₂ + (1 - r²) b₁ b₂`, the reciprocal of the determinant ratio `det E / det Σ`. -/
def faceZ (r b₁ b₂ : ℝ) : ℝ := 1 + b₁ + b₂ + (1 - r ^ 2) * b₁ * b₂

/-- MMSE of `T = A - c B` given the Gaussian test-channel outputs with precisions `b₁, b₂`. -/
def btDist (r c b₁ b₂ : ℝ) : ℝ :=
  ((1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r) / faceZ r b₁ b₂

/-- Rate pairs achievable by one Gaussian Berger–Tung test channel at MMSE at most `d`. -/
def gaussBTPoints (r c d : ℝ) : Set (ℝ × ℝ) :=
  {R | ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
      (1 / 2) * log2 (faceZ r b₁ b₂ / (1 + b₂)) ≤ R.1 ∧
      (1 / 2) * log2 (faceZ r b₁ b₂ / (1 + b₁)) ≤ R.2 ∧
      (1 / 2) * log2 (faceZ r b₁ b₂) ≤ R.1 + R.2 ∧
      btDist r c b₁ b₂ ≤ d}

/-- The Gaussian Berger–Tung inner bound at fixed distortion: closure of the convex hull. -/
def RBTG (r c d : ℝ) : Set (ℝ × ℝ) := closure (convexHull ℝ (gaussBTPoints r c d))

theorem gaussBTPoints_subset_RBTG (r c d : ℝ) : gaussBTPoints r c d ⊆ RBTG r c d :=
  (subset_convexHull ℝ _).trans subset_closure

/-- The point set is upward closed in both rates. -/
theorem gaussBTPoints_mono {r c d : ℝ} {R R' : ℝ × ℝ} (h : R ∈ gaussBTPoints r c d)
    (h1 : R.1 ≤ R'.1) (h2 : R.2 ≤ R'.2) : R' ∈ gaussBTPoints r c d := by
  obtain ⟨b₁, b₂, hb₁, hb₂, e1, e2, e3, e4⟩ := h
  exact ⟨b₁, b₂, hb₁, hb₂, e1.trans h1, e2.trans h2, e3.trans (by linarith), e4⟩

/-- The point set grows with the distortion level. -/
theorem gaussBTPoints_mono_d {r c d d' : ℝ} (hd : d ≤ d') :
    gaussBTPoints r c d ⊆ gaussBTPoints r c d' := by
  rintro R ⟨b₁, b₂, hb₁, hb₂, e1, e2, e3, e4⟩
  exact ⟨b₁, b₂, hb₁, hb₂, e1, e2, e3, e4.trans hd⟩

lemma log2_le_log2 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_nonneg (by norm_num))

lemma log2_mul' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log2 (a * b) = log2 a + log2 b := by
  unfold log2; rw [Real.log_mul ha.ne' hb.ne']; ring

lemma log2_inv' (a : ℝ) : log2 a⁻¹ = - log2 a := by
  unfold log2; rw [Real.log_inv]; ring

/-- Membership through the sum-rate face, parameterized by `u = 1 + α b₁`, `w = 1 + α b₂`
satisfying `u w = α / (p q) + r²`.  The resulting point has rates `(-½ log₂ p, -½ log₂ q)`. -/
theorem mem_of_face {r c d p q u w : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hu : 1 + (1 - r ^ 2) * (1 / p - 1) ≤ u) (hw : 1 + (1 - r ^ 2) * (1 / q - 1) ≤ w)
    (huw : u * w = (1 - r ^ 2) / (p * q) + r ^ 2)
    (hd : (w + c ^ 2 * u - 2 * c * r) * (p * q) ≤ d) :
    ((-(1 / 2)) * log2 p, (-(1 / 2)) * log2 q) ∈ gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hp' : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
  have hq' : 1 ≤ 1 / q := by rw [le_div_iff₀ hq]; linarith
  set b₁ := (u - 1) / (1 - r ^ 2) with hb₁
  set b₂ := (w - 1) / (1 - r ^ 2) with hb₂
  have hu' : u = 1 + (1 - r ^ 2) * b₁ := by rw [hb₁]; field_simp; ring
  have hw' : w = 1 + (1 - r ^ 2) * b₂ := by rw [hb₂]; field_simp; ring
  have hb₁0 : 0 ≤ b₁ := div_nonneg (by nlinarith) hα.le
  have hb₂0 : 0 ≤ b₂ := div_nonneg (by nlinarith) hα.le
  have hb₁p : 1 / p ≤ 1 + b₁ := by
    have : (1 - r ^ 2) * (1 / p - 1) ≤ (1 - r ^ 2) * b₁ := by linarith
    have := le_of_mul_le_mul_left this hα; linarith
  have hb₂q : 1 / q ≤ 1 + b₂ := by
    have : (1 - r ^ 2) * (1 / q - 1) ≤ (1 - r ^ 2) * b₂ := by linarith
    have := le_of_mul_le_mul_left this hα; linarith
  have hZ : faceZ r b₁ b₂ = 1 / (p * q) := by
    have h1 : (1 - r ^ 2) * faceZ r b₁ b₂ = u * w - r ^ 2 := by
      rw [hu', hw']; unfold faceZ; ring
    have h2 : u * w - r ^ 2 = (1 - r ^ 2) * (1 / (p * q)) := by rw [huw]; ring
    exact mul_left_cancel₀ hα.ne' (h1.trans h2)
  have hpq : 0 < p * q := mul_pos hp hq
  refine ⟨b₁, b₂, hb₁0, hb₂0, ?_, ?_, ?_, ?_⟩
  · -- `Z / (1 + b₂) ≤ 1 / p`
    have hpos : 0 < faceZ r b₁ b₂ / (1 + b₂) := by rw [hZ]; positivity
    have hle : faceZ r b₁ b₂ / (1 + b₂) ≤ p⁻¹ := by
      rw [hZ, div_le_iff₀ (by linarith)]
      have : p⁻¹ * (1 / q) ≤ p⁻¹ * (1 + b₂) :=
        mul_le_mul_of_nonneg_left hb₂q (inv_nonneg.mpr hp.le)
      calc 1 / (p * q) = p⁻¹ * (1 / q) := by field_simp
        _ ≤ _ := this
    have := log2_le_log2 hpos hle
    rw [log2_inv'] at this
    show (1 / 2) * log2 (faceZ r b₁ b₂ / (1 + b₂)) ≤ (-(1 / 2)) * log2 p
    linarith
  · have hpos : 0 < faceZ r b₁ b₂ / (1 + b₁) := by rw [hZ]; positivity
    have hle : faceZ r b₁ b₂ / (1 + b₁) ≤ q⁻¹ := by
      rw [hZ, div_le_iff₀ (by linarith)]
      have : q⁻¹ * (1 / p) ≤ q⁻¹ * (1 + b₁) :=
        mul_le_mul_of_nonneg_left hb₁p (inv_nonneg.mpr hq.le)
      calc 1 / (p * q) = q⁻¹ * (1 / p) := by field_simp
        _ ≤ _ := this
    have := log2_le_log2 hpos hle
    rw [log2_inv'] at this
    show (1 / 2) * log2 (faceZ r b₁ b₂ / (1 + b₁)) ≤ (-(1 / 2)) * log2 q
    linarith
  · show (1 / 2) * log2 (faceZ r b₁ b₂) ≤ (-(1 / 2)) * log2 p + (-(1 / 2)) * log2 q
    rw [hZ, show (1 : ℝ) / (p * q) = (p * q)⁻¹ from one_div _, log2_inv', log2_mul' hp hq]
    linarith
  · unfold btDist
    rw [hZ, ← hu', ← hw']
    rw [div_le_iff₀ (by positivity)] at *
    calc w + c ^ 2 * u - 2 * c * r = (w + c ^ 2 * u - 2 * c * r) * (p * q) * (1 / (p * q)) := by
            field_simp
      _ ≤ d * (1 / (p * q)) := mul_le_mul_of_nonneg_right hd (by positivity)

/-- Corner `A` distortion `p h + c² q (α + r² p q) / h - 2 c r p q` with `h = α + r² q`. -/
def dCornerA (r c p q : ℝ) : ℝ :=
  p * ((1 - r ^ 2) + r ^ 2 * q) + c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) /
    ((1 - r ^ 2) + r ^ 2 * q) - 2 * c * r * p * q

/-- Corner `B` distortion (sensor exchange of corner `A`). -/
def dCornerB (r c p q : ℝ) : ℝ :=
  c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p) + p * ((1 - r ^ 2) + r ^ 2 * p * q) /
    ((1 - r ^ 2) + r ^ 2 * p) - 2 * c * r * p * q

/-- Interior balance distortion `2 c (√(α p q + r² p² q²) - r p q)`. -/
def dBalance (r c p q : ℝ) : ℝ :=
  2 * c * (Real.sqrt ((1 - r ^ 2) * p * q + r ^ 2 * p ^ 2 * q ^ 2) - r * p * q)

/-- Corner `A` (`b₂ = 1/q - 1`, `b₁` on the sum-rate face) is always feasible. -/
theorem mem_cornerA {r c d p q : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hd : dCornerA r c p q ≤ d) :
    ((-(1 / 2)) * log2 p, (-(1 / 2)) * log2 q) ∈ gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hh : 0 < (1 - r ^ 2) + r ^ 2 * q := by positivity
  set h := (1 - r ^ 2) + r ^ 2 * q with hhdef
  set w := h / q
  set u := ((1 - r ^ 2) / (p * q) + r ^ 2) / w
  have hwpos : 0 < w := div_pos hh hq
  refine mem_of_face (u := u) (w := w) hr0 hr1 hp hp1 hq hq1 ?_ ?_ ?_ ?_
  · -- `u ≥ u_min` follows from `K - u_min w_min = α r² (1/p - 1)(1/q - 1) ≥ 0`.
    rw [le_div_iff₀ hwpos]
    have hw : w = 1 + (1 - r ^ 2) * (1 / q - 1) := by
      simp only [w, hhdef]; field_simp; ring
    rw [hw]
    have hp' : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp]; linarith
    have hq' : 0 ≤ 1 / q - 1 := by rw [sub_nonneg, le_div_iff₀ hq]; linarith
    have key : (1 - r ^ 2) / (p * q) + r ^ 2 - (1 + (1 - r ^ 2) * (1 / p - 1)) *
        (1 + (1 - r ^ 2) * (1 / q - 1)) = (1 - r ^ 2) * r ^ 2 * ((1 / p - 1) * (1 / q - 1)) := by
      field_simp; ring
    nlinarith [mul_nonneg (mul_nonneg hα.le (sq_nonneg r)) (mul_nonneg hp' hq')]
  · simp only [w, hhdef]; field_simp; nlinarith
  · simp only [u]; field_simp
  · simp only [u, w]
    unfold dCornerA at hd
    rw [← hhdef] at hd
    have : (h / q + c ^ 2 * (((1 - r ^ 2) / (p * q) + r ^ 2) / (h / q)) - 2 * c * r) * (p * q)
        = p * h + c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) / h - 2 * c * r * p * q := by
      field_simp
      try ring
    rw [this]; exact hd

/-- Corner `B` (`b₁ = 1/p - 1`) is always feasible. -/
theorem mem_cornerB {r c d p q : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hd : dCornerB r c p q ≤ d) :
    ((-(1 / 2)) * log2 p, (-(1 / 2)) * log2 q) ∈ gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hh : 0 < (1 - r ^ 2) + r ^ 2 * p := by positivity
  set h := (1 - r ^ 2) + r ^ 2 * p with hhdef
  set u := h / p
  set w := ((1 - r ^ 2) / (p * q) + r ^ 2) / u
  have hupos : 0 < u := div_pos hh hp
  refine mem_of_face (u := u) (w := w) hr0 hr1 hp hp1 hq hq1 ?_ ?_ ?_ ?_
  · simp only [u, hhdef]; field_simp; nlinarith
  · rw [le_div_iff₀ hupos]
    have hu : u = 1 + (1 - r ^ 2) * (1 / p - 1) := by
      simp only [u, hhdef]; field_simp; ring
    rw [hu]
    have hp' : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, le_div_iff₀ hp]; linarith
    have hq' : 0 ≤ 1 / q - 1 := by rw [sub_nonneg, le_div_iff₀ hq]; linarith
    have key : (1 - r ^ 2) / (p * q) + r ^ 2 - (1 + (1 - r ^ 2) * (1 / q - 1)) *
        (1 + (1 - r ^ 2) * (1 / p - 1)) = (1 - r ^ 2) * r ^ 2 * ((1 / p - 1) * (1 / q - 1)) := by
      field_simp; ring
    nlinarith [mul_nonneg (mul_nonneg hα.le (sq_nonneg r)) (mul_nonneg hp' hq')]
  · simp only [w]; field_simp
  · simp only [u, w]
    unfold dCornerB at hd
    rw [← hhdef] at hd
    have : (((1 - r ^ 2) / (p * q) + r ^ 2) / (h / p) + c ^ 2 * (h / p) - 2 * c * r) * (p * q)
        = c ^ 2 * q * h + p * ((1 - r ^ 2) + r ^ 2 * p * q) / h - 2 * c * r * p * q := by
      field_simp
      try ring
    rw [this]; exact hd

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
