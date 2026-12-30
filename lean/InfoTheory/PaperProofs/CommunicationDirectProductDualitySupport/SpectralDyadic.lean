import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.KlTail
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.ChainRule
import InfoTheory.Bridge.Coding
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Theorem 5 (Spectral–Dyadic Master Inequality):
For a total Boolean function `f : 𝒳 → 𝒴 → Bool`, a product distribution `μ = μX × μY` with
weighted spectral norm `σ = sigmaMu f μX μY`, any finite auxiliary sequence `V` jointly
distributed with `(X, Y) ~ μX × μY`, and any integer `T ≥ 3`,
`1 - h - √(2 ln 2 · d) ≤ (2 + √2) · σ · 2^(T/2) + (U + L - 2h - 2d) / (T - 1 - 1 / ln 2)`,
where `h = H(F | Y, V)` and `d = I(X; Y | V)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴]

/-! ### Weighted spectral norm `σ_μ(f)` -/

/-- `(-1)^b` for `b : Bool` (`false ↦ 1`, `true ↦ -1`). -/
def pmSign (b : Bool) : ℝ := if b then -1 else 1

lemma pmSign_xor (a b : Bool) : pmSign (xor a b) = pmSign a * pmSign b := by
  cases a <;> cases b <;> simp [pmSign]

lemma abs_pmSign (b : Bool) : |pmSign b| = 1 := by
  cases b <;> simp [pmSign]

lemma pmSign_sq (b : Bool) : (pmSign b) ^ 2 = 1 := by
  cases b <;> simp [pmSign]

/-- Squared `L²(μ)` norm `∑ x, μ(x) u(x)²`. -/
def l2NormSq {α : Type*} [Fintype α] (μ : ProbDist α) (u : α → ℝ) : ℝ :=
  ∑ x, μ.pmf x * (u x) ^ 2

lemma l2NormSq_nonneg {α : Type*} [Fintype α] (μ : ProbDist α) (u : α → ℝ) :
    0 ≤ l2NormSq μ u :=
  Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)

/-- Weighted spectral norm `σ_μ(f)` (`eq:sigma-def`). -/
def sigmaMu (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) : ℝ :=
  sSup { s : ℝ | ∃ (u : 𝒳 → ℝ) (w : 𝒴 → ℝ),
    l2NormSq μX u ≤ 1 ∧ l2NormSq μY w ≤ 1 ∧
    s = |∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y| }

private lemma sum_weighted_abs_le_sqrt {α : Type*} [Fintype α] (μ : ProbDist α) (u : α → ℝ) :
    ∑ x, μ.pmf x * |u x| ≤ Real.sqrt (l2NormSq μ u) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x => Real.sqrt (μ.pmf x)) (fun x => Real.sqrt (μ.pmf x) * |u x|)
  have hL : ∑ x, Real.sqrt (μ.pmf x) * (Real.sqrt (μ.pmf x) * |u x|) =
      ∑ x, μ.pmf x * |u x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg x)]
  have hR1 : ∑ x, (Real.sqrt (μ.pmf x)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (μ.nonneg _)]; exact μ.sum_one
  have hR2 : ∑ x, (Real.sqrt (μ.pmf x) * |u x|) ^ 2 = l2NormSq μ u := by
    unfold l2NormSq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (μ.nonneg x), sq_abs]
  rw [hL, hR1, hR2, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma sigmaMu_bddAbove (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) :
    BddAbove { s : ℝ | ∃ (u : 𝒳 → ℝ) (w : 𝒴 → ℝ),
      l2NormSq μX u ≤ 1 ∧ l2NormSq μY w ≤ 1 ∧
      s = |∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y| } := by
  refine ⟨1, ?_⟩
  rintro s ⟨u, w, hu, hw, rfl⟩
  calc |∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y|
      ≤ ∑ x, |∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, |μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = (∑ x, μX.pmf x * |u x|) * (∑ y, μY.pmf y * |w y|) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [abs_mul, abs_of_nonneg (μX.nonneg x), abs_of_nonneg (μY.nonneg y),
          abs_pmSign, mul_one]
        ring
    _ ≤ Real.sqrt (l2NormSq μX u) * Real.sqrt (l2NormSq μY w) :=
        mul_le_mul (sum_weighted_abs_le_sqrt μX u) (sum_weighted_abs_le_sqrt μY w)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (μY.nonneg _) (abs_nonneg _))
          (Real.sqrt_nonneg _)
    _ ≤ 1 * 1 := mul_le_mul (Real.sqrt_le_one.mpr hu) (Real.sqrt_le_one.mpr hw)
          (Real.sqrt_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma sigmaMu_nonneg (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) :
    0 ≤ sigmaMu f μX μY := by
  apply le_csSup (sigmaMu_bddAbove f μX μY)
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · simp [l2NormSq]
  · simp [l2NormSq]
  · simp

/-- Bilinear form bound in terms of `sigmaMu`. -/
lemma spectral_bilinear_le (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴)
    (u : 𝒳 → ℝ) (w : 𝒴 → ℝ) :
    |∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y| ≤
      sigmaMu f μX μY * Real.sqrt (l2NormSq μX u) * Real.sqrt (l2NormSq μY w) := by
  set nu := Real.sqrt (l2NormSq μX u) with hnu
  set nw := Real.sqrt (l2NormSq μY w) with hnw
  have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
  have hnw0 : 0 ≤ nw := Real.sqrt_nonneg _
  rcases hnu0.eq_or_lt with hnu_eq | hnu_pos
  · have hzero : l2NormSq μX u = 0 := by
      have := Real.sq_sqrt (l2NormSq_nonneg μX u)
      rw [← hnu, ← hnu_eq] at this; linarith
    have hsum : ∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hterm : μX.pmf x * (u x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
          mul_nonneg (μX.nonneg x') (sq_nonneg _)).mp hzero x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm with h | h
      · simp [h]
      · simp [sq_eq_zero_iff.mp h]
    rw [hsum, abs_zero, ← hnu_eq, mul_zero, zero_mul]
  rcases hnw0.eq_or_lt with hnw_eq | hnw_pos
  · have hzero : l2NormSq μY w = 0 := by
      have := Real.sq_sqrt (l2NormSq_nonneg μY w)
      rw [← hnw, ← hnw_eq] at this; linarith
    have hsum : ∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hterm : μY.pmf y * (w y) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ =>
          mul_nonneg (μY.nonneg y') (sq_nonneg _)).mp hzero y (Finset.mem_univ y)
      rcases mul_eq_zero.mp hterm with h | h
      · simp [h]
      · simp [sq_eq_zero_iff.mp h]
    rw [hsum, abs_zero, ← hnw_eq, mul_zero]
  set u' : 𝒳 → ℝ := fun x => u x / nu
  set w' : 𝒴 → ℝ := fun y => w y / nw
  have hu' : l2NormSq μX u' ≤ 1 := by
    unfold l2NormSq u'
    have : ∑ x, μX.pmf x * (u x / nu) ^ 2 = l2NormSq μX u / nu ^ 2 := by
      unfold l2NormSq; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hnu, Real.sq_sqrt (l2NormSq_nonneg μX u), div_self]
    intro h0; rw [hnu, h0, Real.sqrt_zero] at hnu_pos; exact lt_irrefl 0 hnu_pos
  have hw' : l2NormSq μY w' ≤ 1 := by
    unfold l2NormSq w'
    have : ∑ y, μY.pmf y * (w y / nw) ^ 2 = l2NormSq μY w / nw ^ 2 := by
      unfold l2NormSq; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, hnw, Real.sq_sqrt (l2NormSq_nonneg μY w), div_self]
    intro h0; rw [hnw, h0, Real.sqrt_zero] at hnw_pos; exact lt_irrefl 0 hnw_pos
  have hle : |∑ x, ∑ y, μX.pmf x * μY.pmf y * u' x * pmSign (f x y) * w' y| ≤
      sigmaMu f μX μY :=
    le_csSup (sigmaMu_bddAbove f μX μY) ⟨u', w', hu', hw', rfl⟩
  have hscale : ∑ x, ∑ y, μX.pmf x * μY.pmf y * u' x * pmSign (f x y) * w' y =
      (∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y) / (nu * nw) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => by simp only [u', w']; ring
  rw [hscale, abs_div, abs_of_pos (mul_pos hnu_pos hnw_pos), div_le_iff₀ (mul_pos hnu_pos hnw_pos)]
    at hle
  linarith

/-! ### Step 1: Binary entropy chord bound, Bayes predictor, and Pinsker decoupling -/

/-- Chord bound: `2u ≤ H₂(u)` for `u ∈ [0, 1/2]`. -/
lemma two_mul_le_binaryEntropy {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ binaryEntropy u := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp [binaryEntropy, negPLogP, log2]
  have h1u : 0 < 1 - u := by linarith
  -- Equivalent to `g(u) := 2u ln 2 + u ln u + (1 - u) ln (1 - u) ≤ 0`.
  set g : ℝ → ℝ := fun x => 2 * x * Real.log 2 + x * Real.log x + (1 - x) * Real.log (1 - x)
  suffices hg : g u ≤ 0 by
    unfold binaryEntropy negPLogP
    rw [if_neg (not_le.mpr hu_pos), if_neg (not_le.mpr h1u)]
    unfold log2
    have hEq : -u * (Real.log u / Real.log 2) + -(1 - u) * (Real.log (1 - u) / Real.log 2) - 2 * u =
        -g u / Real.log 2 := by
      simp only [g]; field_simp; ring
    have : 0 ≤ -g u / Real.log 2 := div_nonneg (by linarith) hL.le
    linarith
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (2 * Real.log 2 + Real.log x - Real.log (1 - x)) x := by
    intro x ⟨hx0, hx1⟩
    have hx1' : 0 < 1 - x := by linarith
    have d1 : HasDerivAt (fun t : ℝ => 2 * t * Real.log 2) (2 * Real.log 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const (Real.log 2)
    have d2 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne')
      convert this using 1
      field_simp [hx0.ne']
    have d3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log hx1'.ne').comp x hsub
      have := hsub.mul hlog
      convert this using 1
      field_simp [hx1'.ne']; ring
    convert (d1.add d2).add d3 using 1; ring
  have hcont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    intro x hx
    have h1 : ContinuousAt (fun t : ℝ => 2 * t * Real.log 2) x := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ => t * Real.log t) x := Real.continuous_mul_log.continuousAt
    have h3 : ContinuousAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) x :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id) |>.continuousAt
    exact ((h1.add h2).add h3).continuousWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : g (1 / 2) = 0 := by
    simp only [g]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h1, one_div, Real.log_inv]; ring
  rcases le_total u (1 / 5) with hu_lo | hu_hi
  · -- On `[0, 1/5]`, `g' ≤ 0`, so `g u ≤ g 0 = 0`.
    have hanti : AntitoneOn g (Set.Icc 0 (1 / 5)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 5))
      · exact hcont.mono (Set.Icc_subset_Icc_right (by norm_num))
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
        have hx0 : 0 < x := hx.1
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        have h4x : 4 * x ≤ 1 - x := by linarith [hx.2]
        have hlog : Real.log (4 * x) ≤ Real.log (1 - x) := Real.log_le_log (by positivity) h4x
        have hlog4 : Real.log (4 * x) = 2 * Real.log 2 + Real.log x := by
          rw [Real.log_mul (by norm_num) hx0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring
        linarith
    exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hu0, hu_lo⟩ hu0).trans (le_of_eq hg0)
  · -- On `[1/5, 1/2]`, `g' ≥ 0`, so `g u ≤ g (1/2) = 0`.
    have hmono : MonotoneOn g (Set.Icc (1 / 5) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 5) (1 / 2))
      · exact hcont.mono (Set.Icc_subset_Icc_left (by norm_num))
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
        have hx0 : 0 < x := by linarith [hx.1]
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        have h4x : 1 - x ≤ 4 * x := by linarith [hx.1]
        have hlog : Real.log (1 - x) ≤ Real.log (4 * x) := Real.log_le_log hx1 h4x
        have hlog4 : Real.log (4 * x) = 2 * Real.log 2 + Real.log x := by
          rw [Real.log_mul (by norm_num) hx0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring
        linarith
    exact (hmono ⟨hu_hi, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1).trans (le_of_eq hg_half)

/-- For nonnegative `a, b`, `2 * min a b ≤ negPLogP a + negPLogP b - negPLogP (a + b)`. -/
private lemma two_mul_min_le_negPLogP_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * min a b ≤ negPLogP a + negPLogP b - negPLogP (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp [negPLogP]
  set s := a + b
  set m := min a b
  have hm0 : 0 ≤ m := le_min ha hb
  have hm_half : m / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]; linarith [min_le_left a b, min_le_right a b]
  have h1 : negPLogP a + negPLogP b - negPLogP s = s * binaryEntropy (m / s) := by
    have hma : a / s = m / s ∨ b / s = m / s := by
      rcases le_total a b with h | h
      · left; simp [m, min_eq_left h]
      · right; simp [m, min_eq_right h]
    have hna : negPLogP a = (a / s) * negPLogP s + s * negPLogP (a / s) := by
      rw [← negPLogP_mul hs.le (div_nonneg ha hs.le)]; congr 1; field_simp
    have hnb : negPLogP b = (b / s) * negPLogP s + s * negPLogP (b / s) := by
      rw [← negPLogP_mul hs.le (div_nonneg hb hs.le)]; congr 1; field_simp
    have hsum1 : a / s + b / s = 1 := by rw [← add_div, div_self hs.ne']
    have h1a : 1 - a / s = b / s := by linarith
    have h1b : 1 - b / s = a / s := by linarith
    rw [hna, hnb]
    have hns : (a / s) * negPLogP s + (b / s) * negPLogP s = negPLogP s := by
      rw [← add_mul, hsum1, one_mul]
    unfold binaryEntropy
    rcases hma with h | h
    · rw [← h, h1a]; linarith
    · rw [← h, h1b]; linarith
  rw [h1]
  have hch := two_mul_le_binaryEntropy (div_nonneg hm0 hs.le) hm_half
  have := mul_le_mul_of_nonneg_left hch hs.le
  have hsm : s * (2 * (m / s)) = 2 * m := by field_simp
  linarith

/-! ### Step 2: Finite dyadic geometric series and per-`v` spectral bound -/

/-- Sum of `2^(s/2)` over any finite set of integers `s ≤ T` is at most `(2 + √2) * 2^(T/2)`. -/
lemma sum_rpow_half_le (S : Finset ℤ) (T : ℤ) (hS : ∀ s ∈ S, s ≤ T) :
    ∑ s ∈ S, (2 : ℝ) ^ ((s : ℝ) / 2) ≤ (2 + Real.sqrt 2) * (2 : ℝ) ^ ((T : ℝ) / 2) := by
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := inv_pos.mpr hsqrt2_pos
  have hr_lt : r < 1 := by
    rw [inv_lt_one_iff₀]; right
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_pow : ∀ k : ℕ, (2 : ℝ) ^ (((T - (k : ℤ) : ℤ) : ℝ) / 2) =
      (2 : ℝ) ^ ((T : ℝ) / 2) * r ^ k := by
    intro k
    have hr_eq : r = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [hr_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hinv_eq : (1 - r)⁻¹ = 2 + Real.sqrt 2 := by
    apply inv_eq_of_mul_eq_one_right
    simp only [r]
    field_simp [hsqrt2_pos.ne']
    nlinarith [hsqrt2_sq]
  -- Map `s ∈ S` injectively to `(T - s).toNat : ℕ` inside `Finset.range N`.
  let φ : ℤ → ℕ := fun s => (T - s).toNat
  set N : ℕ := (S.image φ).sup id + 1
  have hsub : S.image φ ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hinj : Set.InjOn φ S := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : 0 ≤ T - s₁ := sub_nonneg.mpr (hS s₁ hs₁)
    have h2 : 0 ≤ T - s₂ := sub_nonneg.mpr (hS s₂ hs₂)
    have : ((T - s₁).toNat : ℤ) = ((T - s₂).toNat : ℤ) := congrArg Nat.cast heq
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    omega
  calc ∑ s ∈ S, (2 : ℝ) ^ ((s : ℝ) / 2)
      = ∑ s ∈ S, (2 : ℝ) ^ ((T : ℝ) / 2) * r ^ (φ s) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have h1 : (T - (φ s : ℤ)) = s := by
          simp only [φ, Int.toNat_of_nonneg (sub_nonneg.mpr (hS s hs))]; omega
        rw [← hr_pow (φ s), h1]
    _ = ∑ k ∈ S.image φ, (2 : ℝ) ^ ((T : ℝ) / 2) * r ^ k := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ ∑ k ∈ Finset.range N, (2 : ℝ) ^ ((T : ℝ) / 2) * r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (2 : ℝ) ^ ((T : ℝ) / 2) * ∑ k ∈ Finset.range N, r ^ k := by rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ ((T : ℝ) / 2) * ((1 - r ^ N) / (1 - r)) := by
        rw [geom_sum_eq hr_lt.ne]
        congr 1; field_simp [show (1 : ℝ) - r ≠ 0 by linarith, show r - 1 ≠ 0 by linarith]; ring
    _ ≤ (2 : ℝ) ^ ((T : ℝ) / 2) * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [pow_nonneg hr_pos.le N]
    _ = (2 + Real.sqrt 2) * (2 : ℝ) ^ ((T : ℝ) / 2) := by
        rw [one_div, hinv_eq, mul_comm]

/-- Per-`v` dyadic spectral decomposition (Step 2 of Theorem 5, `eq:per-v-ub`). -/
lemma per_v_spectral_bound (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴)
    (PX : ProbDist 𝒳) (PY : ProbDist 𝒴) (hX : AbsCont PX μX) (hY : AbsCont PY μY)
    (fHat : 𝒴 → Bool) (T : ℤ) :
    |∑ x, ∑ y, PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y))| ≤
      (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) +
      ∑ x, ∑ y, if ((T : ℝ) - 1) < log2 ((PX.pmf x / μX.pmf x) * (PY.pmf y / μY.pmf y))
        then PX.pmf x * PY.pmf y else 0 := by
  classical
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α : 𝒳 → ℝ := fun x => PX.pmf x / μX.pmf x
  let β : 𝒴 → ℝ := fun y => PY.pmf y / μY.pmf y
  let suppX : Finset 𝒳 := Finset.univ.filter fun x => 0 < PX.pmf x
  let suppY : Finset 𝒴 := Finset.univ.filter fun y => 0 < PY.pmf y
  let jOf : 𝒳 → ℤ := fun x => ⌈log2 (α x)⌉
  let lOf : 𝒴 → ℤ := fun y => ⌈log2 (β y)⌉
  let J : Finset ℤ := suppX.image jOf
  let L : Finset ℤ := suppY.image lOf
  let A : ℤ → Finset 𝒳 := fun j => suppX.filter fun x => jOf x = j
  let B : ℤ → Finset 𝒴 := fun l => suppY.filter fun y => lOf y = l
  let p : ℤ → ℝ := fun j => ∑ x ∈ A j, PX.pmf x
  let q : ℤ → ℝ := fun l => ∑ y ∈ B l, PY.pmf y
  have hp_nonneg : ∀ j, 0 ≤ p j := fun j => Finset.sum_nonneg fun x _ => PX.nonneg x
  have hq_nonneg : ∀ l, 0 ≤ q l := fun l => Finset.sum_nonneg fun y _ => PY.nonneg y
  have hsum_p : ∑ j ∈ J, p j = 1 := by
    have h1 : ∑ j ∈ J, ∑ x ∈ A j, PX.pmf x = ∑ x ∈ suppX, PX.pmf x :=
      Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem jOf hx) _
    rw [show ∑ j ∈ J, p j = ∑ j ∈ J, ∑ x ∈ A j, PX.pmf x from rfl, h1]
    rw [← PX.sum_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    simp only [suppX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (PX.nonneg x)
  have hsum_q : ∑ l ∈ L, q l = 1 := by
    have h1 : ∑ l ∈ L, ∑ y ∈ B l, PY.pmf y = ∑ y ∈ suppY, PY.pmf y :=
      Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem lOf hy) _
    rw [show ∑ l ∈ L, q l = ∑ l ∈ L, ∑ y ∈ B l, PY.pmf y from rfl, h1]
    rw [← PY.sum_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
    simp only [suppY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    exact le_antisymm hy (PY.nonneg y)
  have hμX_pos : ∀ x ∈ suppX, 0 < μX.pmf x := by
    intro x hx
    simp only [suppX, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases (μX.nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (hX x h.symm) hx.ne'
  have hμY_pos : ∀ y ∈ suppY, 0 < μY.pmf y := by
    intro y hy
    simp only [suppY, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases (μY.nonneg y).lt_or_eq with h | h
    · exact h
    · exact absurd (hY y h.symm) hy.ne'
  have hα_bounds : ∀ j, ∀ x ∈ A j, (2 : ℝ) ^ ((j : ℝ) - 1) < α x ∧ α x ≤ (2 : ℝ) ^ (j : ℝ) := by
    intro j x hx
    simp only [A, Finset.mem_filter] at hx
    have hpx : 0 < PX.pmf x := by simpa [suppX] using hx.1
    have hmx : 0 < μX.pmf x := hμX_pos x hx.1
    have hαpos : 0 < α x := div_pos hpx hmx
    have hle : log2 (α x) ≤ (j : ℝ) := by rw [← hx.2]; exact Int.le_ceil _
    have hlt : (j : ℝ) - 1 < log2 (α x) := by rw [← hx.2]; linarith [Int.ceil_lt_add_one (log2 (α x))]
    have h2 : (2 : ℝ) ^ log2 (α x) = α x := Real.rpow_logb (by norm_num) (by norm_num) hαpos
    constructor
    · rw [← h2]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    · rw [← h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have hβ_bounds : ∀ l, ∀ y ∈ B l, (2 : ℝ) ^ ((l : ℝ) - 1) < β y ∧ β y ≤ (2 : ℝ) ^ (l : ℝ) := by
    intro l y hy
    simp only [B, Finset.mem_filter] at hy
    have hpy : 0 < PY.pmf y := by simpa [suppY] using hy.1
    have hmy : 0 < μY.pmf y := hμY_pos y hy.1
    have hβpos : 0 < β y := div_pos hpy hmy
    have hle : log2 (β y) ≤ (l : ℝ) := by rw [← hy.2]; exact Int.le_ceil _
    have hlt : (l : ℝ) - 1 < log2 (β y) := by rw [← hy.2]; linarith [Int.ceil_lt_add_one (log2 (β y))]
    have h2 : (2 : ℝ) ^ log2 (β y) = β y := Real.rpow_logb (by norm_num) (by norm_num) hβpos
    constructor
    · rw [← h2]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    · rw [← h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  -- Block spectral bound for `(j, l)`
  have hblock : ∀ j l,
      |∑ x ∈ A j, ∑ y ∈ B l, PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y))| ≤
        sigmaMu f μX μY * (2 : ℝ) ^ (((j + l : ℤ) : ℝ) / 2) * Real.sqrt (p j * q l) := by
    intro j l
    let u : 𝒳 → ℝ := fun x => if x ∈ A j then α x else 0
    let w : 𝒴 → ℝ := fun y => if y ∈ B l then β y * pmSign (fHat y) else 0
    have hEq : ∑ x ∈ A j, ∑ y ∈ B l, PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)) =
        ∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y := by
      rw [← Finset.sum_subset (Finset.subset_univ (A j))]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (B l))]
        · refine Finset.sum_congr rfl fun y hy => ?_
          have hmx : 0 < μX.pmf x := hμX_pos x (Finset.mem_filter.mp hx).1
          have hmy : 0 < μY.pmf y := hμY_pos y (Finset.mem_filter.mp hy).1
          simp only [u, w, if_pos hx, if_pos hy, α, β, pmSign_xor]
          field_simp [hmx.ne', hmy.ne']
        · intro y _ hy; simp [w, hy]
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [u, hx]
    have hu_norm : l2NormSq μX u ≤ (2 : ℝ) ^ (j : ℝ) * p j := by
      unfold l2NormSq
      rw [← Finset.sum_subset (Finset.subset_univ (A j)) (fun x _ hx => by simp [u, hx])]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hmx : 0 < μX.pmf x := hμX_pos x (Finset.mem_filter.mp hx).1
      have hpx : 0 ≤ PX.pmf x := PX.nonneg x
      simp only [u, if_pos hx, α]
      have hsq : μX.pmf x * (PX.pmf x / μX.pmf x) ^ 2 = PX.pmf x * α x := by
        simp only [α]; field_simp [hmx.ne']
      rw [hsq, mul_comm ((2 : ℝ) ^ (j : ℝ))]
      exact mul_le_mul_of_nonneg_left (hα_bounds j x hx).2 hpx
    have hw_norm : l2NormSq μY w ≤ (2 : ℝ) ^ (l : ℝ) * q l := by
      unfold l2NormSq
      rw [← Finset.sum_subset (Finset.subset_univ (B l)) (fun y _ hy => by simp [w, hy])]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hmy : 0 < μY.pmf y := hμY_pos y (Finset.mem_filter.mp hy).1
      have hpy : 0 ≤ PY.pmf y := PY.nonneg y
      simp only [w, if_pos hy, β]
      have hsq : μY.pmf y * (PY.pmf y / μY.pmf y * pmSign (fHat y)) ^ 2 = PY.pmf y * β y := by
        simp only [β, mul_pow, pmSign_sq, mul_one]; field_simp [hmy.ne']
      rw [hsq, mul_comm ((2 : ℝ) ^ (l : ℝ))]
      exact mul_le_mul_of_nonneg_left (hβ_bounds l y hy).2 hpy
    rw [hEq]
    calc |∑ x, ∑ y, μX.pmf x * μY.pmf y * u x * pmSign (f x y) * w y|
        ≤ sigmaMu f μX μY * Real.sqrt (l2NormSq μX u) * Real.sqrt (l2NormSq μY w) :=
          spectral_bilinear_le f μX μY u w
      _ ≤ sigmaMu f μX μY * Real.sqrt ((2 : ℝ) ^ (j : ℝ) * p j) *
            Real.sqrt ((2 : ℝ) ^ (l : ℝ) * q l) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_norm) (sigmaMu_nonneg _ _ _)
          · exact Real.sqrt_le_sqrt hw_norm
          · exact Real.sqrt_nonneg _
          · exact mul_nonneg (sigmaMu_nonneg _ _ _) (Real.sqrt_nonneg _)
      _ = sigmaMu f μX μY * (2 : ℝ) ^ (((j + l : ℤ) : ℝ) / 2) * Real.sqrt (p j * q l) := by
          rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg (by positivity) (hp_nonneg j))]
          have hmul : (2 : ℝ) ^ (j : ℝ) * p j * ((2 : ℝ) ^ (l : ℝ) * q l) =
              (2 : ℝ) ^ ((j + l : ℤ) : ℝ) * (p j * q l) := by
            push_cast; rw [Real.rpow_add (by norm_num)]; ring
          rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
          ring_nf
  -- Rewrite the full double sum over `J ×ˢ L`
  have hsplit : ∑ x, ∑ y, PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)) =
      ∑ jl ∈ J ×ˢ L, ∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
        PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)) := by
    rw [Finset.sum_product]
    have hXsum : ∀ g : 𝒳 → ℝ, (∀ x, PX.pmf x = 0 → g x = 0) →
        ∑ x, g x = ∑ j ∈ J, ∑ x ∈ A j, g x := by
      intro g hg
      rw [← Finset.sum_subset (Finset.filter_subset (fun x => 0 < PX.pmf x) Finset.univ)]
      · exact (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem jOf hx) g).symm
      · intro x _ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact hg x (le_antisymm hx (PX.nonneg x))
    have hYsum : ∀ g : 𝒴 → ℝ, (∀ y, PY.pmf y = 0 → g y = 0) →
        ∑ y, g y = ∑ l ∈ L, ∑ y ∈ B l, g y := by
      intro g hg
      rw [← Finset.sum_subset (Finset.filter_subset (fun y => 0 < PY.pmf y) Finset.univ)]
      · exact (Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem lOf hy) g).symm
      · intro y _ hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        exact hg y (le_antisymm hy (PY.nonneg y))
    rw [hXsum _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hx, zero_mul, zero_mul])]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ x ∈ A j,
        ∑ y, PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)) =
        ∑ l ∈ L, ∑ y ∈ B l, PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)) :=
      fun x _ => hYsum (fun y => PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)))
        (fun y hy => by rw [hy, mul_zero, zero_mul])
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hsplit]
  -- Partition `J ×ˢ L` into `j + l ≤ T` and `T < j + l`
  set S_le := (J ×ˢ L).filter (fun jl => jl.1 + jl.2 ≤ T)
  set S_gt := (J ×ˢ L).filter (fun jl => ¬ (jl.1 + jl.2 ≤ T))
  have hpart := (Finset.sum_filter_add_sum_filter_not (J ×ˢ L) (fun jl => jl.1 + jl.2 ≤ T)
    (fun jl => ∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
      PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y)))).symm
  rw [hpart]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Small-sum part: `j + l ≤ T`
    calc |∑ jl ∈ S_le, ∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
            PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y))|
        ≤ ∑ jl ∈ S_le, |∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
            PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ jl ∈ S_le, sigmaMu f μX μY * (2 : ℝ) ^ (((jl.1 + jl.2 : ℤ) : ℝ) / 2) *
            Real.sqrt (p jl.1 * q jl.2) :=
          Finset.sum_le_sum fun jl _ => hblock jl.1 jl.2
      _ = ∑ s ∈ S_le.image (fun jl : ℤ × ℤ => jl.1 + jl.2),
            ∑ jl ∈ S_le.filter (fun jl : ℤ × ℤ => jl.1 + jl.2 = s),
              sigmaMu f μX μY * (2 : ℝ) ^ (((jl.1 + jl.2 : ℤ) : ℝ) / 2) *
                Real.sqrt (p jl.1 * q jl.2) :=
          (Finset.sum_fiberwise_of_maps_to (fun jl hjl => Finset.mem_image_of_mem _ hjl) _).symm
      _ ≤ ∑ s ∈ S_le.image (fun jl : ℤ × ℤ => jl.1 + jl.2),
            sigmaMu f μX μY * (2 : ℝ) ^ ((s : ℝ) / 2) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hEq : ∑ jl ∈ S_le.filter (fun jl : ℤ × ℤ => jl.1 + jl.2 = s),
                sigmaMu f μX μY * (2 : ℝ) ^ (((jl.1 + jl.2 : ℤ) : ℝ) / 2) *
                  Real.sqrt (p jl.1 * q jl.2) =
              sigmaMu f μX μY * (2 : ℝ) ^ ((s : ℝ) / 2) *
                ∑ jl ∈ S_le.filter (fun jl : ℤ × ℤ => jl.1 + jl.2 = s), Real.sqrt (p jl.1 * q jl.2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun jl hjl => ?_
            rw [(Finset.mem_filter.mp hjl).2]
          rw [hEq]
          refine mul_le_of_le_one_right (mul_nonneg (sigmaMu_nonneg _ _ _) (by positivity)) ?_
          -- Cauchy-Schwarz on the fiber `j + l = s`
          set F := S_le.filter (fun jl : ℤ × ℤ => jl.1 + jl.2 = s)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
            (fun jl => Real.sqrt (p jl.1)) (fun jl => Real.sqrt (q jl.2))
          have hL' : ∑ jl ∈ F, Real.sqrt (p jl.1) * Real.sqrt (q jl.2) =
              ∑ jl ∈ F, Real.sqrt (p jl.1 * q jl.2) :=
            Finset.sum_congr rfl fun jl _ => (Real.sqrt_mul (hp_nonneg _) _).symm
          have hR1 : ∑ jl ∈ F, Real.sqrt (p jl.1) ^ 2 ≤ 1 := by
            simp_rw [Real.sq_sqrt (hp_nonneg _)]
            have hinj1 : Set.InjOn Prod.fst (F : Set (ℤ × ℤ)) := by
              intro a ha b hb heq
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Prod.ext heq (by omega)
            rw [← Finset.sum_image (fun a ha b hb h => hinj1 ha hb h)]
            rw [← hsum_p]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hp_nonneg _)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨jl, hjl, rfl⟩
            exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjl).1).1).1
          have hR2 : ∑ jl ∈ F, Real.sqrt (q jl.2) ^ 2 ≤ 1 := by
            simp_rw [Real.sq_sqrt (hq_nonneg _)]
            have hinj2 : Set.InjOn Prod.snd (F : Set (ℤ × ℤ)) := by
              intro a ha b hb heq
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Prod.ext (by omega) heq
            rw [← Finset.sum_image (fun a ha b hb h => hinj2 ha hb h)]
            rw [← hsum_q]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hq_nonneg _)
            intro l hl
            rcases Finset.mem_image.mp hl with ⟨jl, hjl, rfl⟩
            exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjl).1).1).2
          rw [hL'] at hcs
          have hsq1 : (∑ jl ∈ F, Real.sqrt (p jl.1 * q jl.2)) ^ 2 ≤ 1 := by
            have h0 : 0 ≤ ∑ jl ∈ F, Real.sqrt (q jl.2) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith
          nlinarith [Finset.sum_nonneg fun jl (_ : jl ∈ F) => Real.sqrt_nonneg (p jl.1 * q jl.2)]
      _ = sigmaMu f μX μY * ∑ s ∈ S_le.image (fun jl : ℤ × ℤ => jl.1 + jl.2), (2 : ℝ) ^ ((s : ℝ) / 2) := by
          rw [← Finset.mul_sum]
      _ ≤ sigmaMu f μX μY * ((2 + Real.sqrt 2) * (2 : ℝ) ^ ((T : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (sigmaMu_nonneg _ _ _)
          refine sum_rpow_half_le _ T fun s hs => ?_
          rcases Finset.mem_image.mp hs with ⟨jl, hjl, rfl⟩
          exact (Finset.mem_filter.mp hjl).2
      _ = (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) := by ring
  · -- Tail part: `j + l ≥ T + 1`
    calc |∑ jl ∈ S_gt, ∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
            PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y))|
        ≤ ∑ jl ∈ S_gt, |∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
            PX.pmf x * PY.pmf y * pmSign (xor (f x y) (fHat y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ jl ∈ S_gt, ∑ x ∈ A jl.1, ∑ y ∈ B jl.2, PX.pmf x * PY.pmf y := by
          refine Finset.sum_le_sum fun jl _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_pmSign, mul_one, abs_of_nonneg (mul_nonneg (PX.nonneg x) (PY.nonneg y))]
      _ ≤ ∑ jl ∈ J ×ˢ L, ∑ x ∈ A jl.1, ∑ y ∈ B jl.2,
            if ((T : ℝ) - 1) < log2 (α x * β y) then PX.pmf x * PY.pmf y else 0 := by
          refine (Finset.sum_le_sum fun jl hjl => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun jl _ _ =>
              Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
                split_ifs <;> [exact mul_nonneg (PX.nonneg x) (PY.nonneg y); exact le_rfl])
          have hgt : T + 1 ≤ jl.1 + jl.2 := by
            have := (Finset.mem_filter.mp hjl).2; omega
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          have hαgt := (hα_bounds jl.1 x hx).1
          have hβgt := (hβ_bounds jl.2 y hy).1
          have hprod : (2 : ℝ) ^ ((T : ℝ) - 1) < α x * β y := by
            have h1 : (2 : ℝ) ^ (((jl.1 : ℝ) - 1) + ((jl.2 : ℝ) - 1)) < α x * β y := by
              rw [Real.rpow_add (by norm_num)]
              exact mul_lt_mul'' hαgt hβgt (by positivity) (by positivity)
            have h2 : (T : ℝ) - 1 ≤ ((jl.1 : ℝ) - 1) + ((jl.2 : ℝ) - 1) := by
              have : ((T + 1 : ℤ) : ℝ) ≤ ((jl.1 + jl.2 : ℤ) : ℝ) := Int.cast_le.mpr hgt
              push_cast at this; linarith
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans_lt h1
          have hlog : (T : ℝ) - 1 < log2 (α x * β y) := by
            have hpos : 0 < α x * β y := lt_trans (by positivity) hprod
            unfold log2
            rw [lt_div_iff₀ hL]
            have := Real.log_lt_log (by positivity) hprod
            rw [Real.log_rpow (by norm_num)] at this
            linarith
          rw [if_pos hlog]
      _ = ∑ x, ∑ y, if ((T : ℝ) - 1) < log2 (α x * β y) then PX.pmf x * PY.pmf y else 0 := by
          rw [Finset.sum_product]
          have hYsum : ∀ x, ∑ l ∈ L, ∑ y ∈ B l,
              (if ((T : ℝ) - 1) < log2 (α x * β y) then PX.pmf x * PY.pmf y else 0) =
              ∑ y, if ((T : ℝ) - 1) < log2 (α x * β y) then PX.pmf x * PY.pmf y else 0 := by
            intro x
            rw [Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem lOf hy)]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
            simp only [suppY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
            have hy0 : PY.pmf y = 0 := le_antisymm hy (PY.nonneg y)
            simp [hy0]
          have hXsum : ∑ j ∈ J, ∑ x ∈ A j,
              (∑ y, if ((T : ℝ) - 1) < log2 (α x * β y) then PX.pmf x * PY.pmf y else 0) =
              ∑ x, ∑ y, if ((T : ℝ) - 1) < log2 (α x * β y) then PX.pmf x * PY.pmf y else 0 := by
            rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem jOf hx)]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
            simp only [suppX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
            have hx0 : PX.pmf x = 0 := le_antisymm hx (PX.nonneg x)
            refine Finset.sum_eq_zero fun y _ => by simp [hx0]
          rw [← hXsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => hYsum x

/-! ### Step 3: Conditional distributions, KL-tail averaging, and Theorem 5 -/

section Theorem5

variable {𝒱 : Type} [Fintype 𝒱]

/-- Conditional distribution of `(X, Y)` given `V = v` (for `PV(v) > 0`). -/
private def condXY (Q : ProbDist (𝒳 × 𝒴 × 𝒱)) (v : 𝒱)
    (hv : 0 < (Q.map fun t => t.2.2).pmf v) : ProbDist (𝒳 × 𝒴) where
  pmf xy := Q.pmf (xy.1, xy.2, v) / (Q.map fun t => t.2.2).pmf v
  nonneg xy := div_nonneg (Q.nonneg _) hv.le
  sum_one := by
    classical
    rw [← Finset.sum_div, div_eq_one_iff_eq hv.ne']
    unfold ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ v) h

private lemma condXY_fst_pmf (Q : ProbDist (𝒳 × 𝒴 × 𝒱)) (v : 𝒱)
    (hv : 0 < (Q.map fun t => t.2.2).pmf v) (x : 𝒳) :
    (condXY Q v hv).fst.pmf x =
      (Q.map fun t => (t.1, t.2.2)).pmf (x, v) / (Q.map fun t => t.2.2).pmf v := by
  classical
  unfold ProbDist.fst condXY ProbDist.map; dsimp only
  rw [← Finset.sum_div]; congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  · intro x' _ hne
    refine Finset.sum_eq_zero fun yv _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma condXY_snd_pmf (Q : ProbDist (𝒳 × 𝒴 × 𝒱)) (v : 𝒱)
    (hv : 0 < (Q.map fun t => t.2.2).pmf v) (y : 𝒴) :
    (condXY Q v hv).snd.pmf y =
      (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) / (Q.map fun t => t.2.2).pmf v := by
  classical
  unfold ProbDist.snd condXY ProbDist.map; dsimp only
  rw [← Finset.sum_div]; congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  · intro y' _ hne
    refine Finset.sum_eq_zero fun v' _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- `P_prod(x, y, v) = P_V(v) P_{X|v}(x) P_{Y|v}(y)`. -/
private def pProd (Q : ProbDist (𝒳 × 𝒴 × 𝒱)) : ProbDist (𝒳 × 𝒴 × 𝒱) where
  pmf t :=
    let pv := (Q.map fun s => s.2.2).pmf t.2.2
    if pv = 0 then 0
    else (Q.map fun s => (s.1, s.2.2)).pmf (t.1, t.2.2) *
      (Q.map fun s => (s.2.1, s.2.2)).pmf (t.2.1, t.2.2) / pv
  nonneg t := by
    dsimp only; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg ((Q.map _).nonneg _) ((Q.map _).nonneg _))
        ((Q.map _).nonneg _)
  sum_one := by
    classical
    set PV := Q.map fun s => s.2.2
    rw [Fintype.sum_prod_type]
    have hcomm : ∑ x, ∑ yv : 𝒴 × 𝒱,
        (if PV.pmf yv.2 = 0 then 0
         else (Q.map fun s => (s.1, s.2.2)).pmf (x, yv.2) *
           (Q.map fun s => (s.2.1, s.2.2)).pmf (yv.1, yv.2) / PV.pmf yv.2) =
        ∑ v : 𝒱, ∑ x : 𝒳, ∑ y : 𝒴,
        (if PV.pmf v = 0 then 0
         else (Q.map fun s => (s.1, s.2.2)).pmf (x, v) *
           (Q.map fun s => (s.2.1, s.2.2)).pmf (y, v) / PV.pmf v) := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      calc ∑ y : 𝒴, ∑ x : 𝒳, ∑ v : 𝒱, _
          = ∑ y : 𝒴, ∑ v : 𝒱, ∑ x : 𝒳, _ :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ v : 𝒱, ∑ y : 𝒴, ∑ x : 𝒳, _ := Finset.sum_comm
        _ = ∑ v : 𝒱, ∑ x : 𝒳, ∑ y : 𝒴, _ :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
    rw [hcomm, ← PV.sum_one]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : PV.pmf v = 0
    · simp [hv]
    · have hvpos : 0 < PV.pmf v := lt_of_le_of_ne (PV.nonneg v) (Ne.symm hv)
      simp only [if_neg hv]
      have hx : ∑ x, (Q.map fun s => (s.1, s.2.2)).pmf (x, v) = PV.pmf v := by
        have := (condXY Q v hvpos).fst.sum_one
        simp_rw [condXY_fst_pmf Q v hvpos, ← Finset.sum_div] at this
        rwa [div_eq_one_iff_eq hv] at this
      have hy : ∑ y, (Q.map fun s => (s.2.1, s.2.2)).pmf (y, v) = PV.pmf v := by
        have := (condXY Q v hvpos).snd.sum_one
        simp_rw [condXY_snd_pmf Q v hvpos, ← Finset.sum_div] at this
        rwa [div_eq_one_iff_eq hv] at this
      calc ∑ x, ∑ y, (Q.map fun s => (s.1, s.2.2)).pmf (x, v) *
              (Q.map fun s => (s.2.1, s.2.2)).pmf (y, v) / PV.pmf v
          = (∑ x, (Q.map fun s => (s.1, s.2.2)).pmf (x, v)) *
            (∑ y, (Q.map fun s => (s.2.1, s.2.2)).pmf (y, v)) / PV.pmf v := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
        _ = PV.pmf v * PV.pmf v / PV.pmf v := by rw [hx, hy]
        _ = PV.pmf v := mul_div_cancel_right₀ _ hv

/-- `Q_prod(x, y, v) = μX(x) μY(y) P_V(v)`. -/
private def qProd (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) (PV : ProbDist 𝒱) :
    ProbDist (𝒳 × 𝒴 × 𝒱) :=
  μX.prod (μY.prod PV)

private lemma condMutualInfo_eq_avg_kl (Q : ProbDist (𝒳 × 𝒴 × 𝒱)) :
    condMutualInfo Q =
      ∑ v : 𝒱, if hv : 0 < (Q.map fun t => t.2.2).pmf v then
        (Q.map fun t => t.2.2).pmf v *
          klDivergence (condXY Q v hv) ((condXY Q v hv).fst.prod (condXY Q v hv).snd)
      else 0 := by
  classical
  set PV := Q.map fun t => t.2.2
  set QXV := Q.map fun t => (t.1, t.2.2)
  set QYV := Q.map fun t => (t.2.1, t.2.2)
  have hcm : condMutualInfo Q =
      shannonEntropy QXV + shannonEntropy QYV - shannonEntropy Q - shannonEntropy PV := by
    unfold condMutualInfo; rfl
  -- Expand each entropy as a sum over `(x, y, v)` using marginals
  have hQ_sum : ∀ v, PV.pmf v = 0 → ∀ x y, Q.pmf (x, y, v) = 0 := by
    intro v hv x y
    have hle : Q.pmf (x, y, v) ≤ PV.pmf v := by
      unfold PV ProbDist.map; dsimp only
      have : Q.pmf (x, y, v) = (if (x, y, v).2.2 = v then Q.pmf (x, y, v) else 0) := by simp
      rw [this]
      exact Finset.single_le_sum (f := fun t : 𝒳 × 𝒴 × 𝒱 => if t.2.2 = v then Q.pmf t else 0)
        (fun t _ => by split_ifs <;> [exact Q.nonneg t; exact le_rfl]) (Finset.mem_univ _)
    exact le_antisymm (hle.trans (le_of_eq hv)) (Q.nonneg _)
  have hQXV_sum : ∀ x v, QXV.pmf (x, v) = ∑ y, Q.pmf (x, y, v) := by
    intro x v
    unfold QXV ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun yv _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hQYV_sum : ∀ y v, QYV.pmf (y, v) = ∑ x, Q.pmf (x, y, v) := by
    intro y v
    unfold QYV ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro y' _ hne; exact Finset.sum_eq_zero fun v' _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hPV_sum : ∀ v, PV.pmf v = ∑ x, ∑ y, Q.pmf (x, y, v) := by
    intro v
    unfold PV ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  -- Compute RHS
  have hRHS : (∑ v : 𝒱, if hv : 0 < PV.pmf v then
        PV.pmf v * klDivergence (condXY Q v hv) ((condXY Q v hv).fst.prod (condXY Q v hv).snd)
      else 0) =
      ∑ x, ∑ y, ∑ v, if Q.pmf (x, y, v) ≤ 0 then 0 else
        Q.pmf (x, y, v) * (log2 (Q.pmf (x, y, v)) + log2 (PV.pmf v)
          - log2 (QXV.pmf (x, v)) - log2 (QYV.pmf (y, v))) := by
    have h1 : ∀ v, (if hv : 0 < PV.pmf v then
        PV.pmf v * klDivergence (condXY Q v hv) ((condXY Q v hv).fst.prod (condXY Q v hv).snd)
      else 0) =
      ∑ x, ∑ y, if Q.pmf (x, y, v) ≤ 0 then 0 else
        Q.pmf (x, y, v) * (log2 (Q.pmf (x, y, v)) + log2 (PV.pmf v)
          - log2 (QXV.pmf (x, v)) - log2 (QYV.pmf (y, v))) := by
      intro v
      by_cases hv : 0 < PV.pmf v
      · rw [dif_pos hv]
        unfold klDivergence
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hPxy : (condXY Q v hv).pmf (x, y) = Q.pmf (x, y, v) / PV.pmf v := rfl
        rw [hPxy]
        by_cases hq : Q.pmf (x, y, v) ≤ 0
        · have hq0 : Q.pmf (x, y, v) = 0 := le_antisymm hq (Q.nonneg _)
          simp [hq, hq0]
        · push_neg at hq
          rw [if_neg (not_le.mpr (div_pos hq hv)), if_neg (not_le.mpr hq)]
          have hxv_pos : 0 < QXV.pmf (x, v) := by
            rw [hQXV_sum]; exact lt_of_lt_of_le hq
              (Finset.single_le_sum (fun y' _ => Q.nonneg _) (Finset.mem_univ y))
          have hyv_pos : 0 < QYV.pmf (y, v) := by
            rw [hQYV_sum]; exact lt_of_lt_of_le hq
              (Finset.single_le_sum (fun x' _ => Q.nonneg _) (Finset.mem_univ x))
          have hprod : ((condXY Q v hv).fst.prod (condXY Q v hv).snd).pmf (x, y) =
              QXV.pmf (x, v) * QYV.pmf (y, v) / (PV.pmf v * PV.pmf v) := by
            unfold ProbDist.prod; dsimp only
            rw [condXY_fst_pmf Q v hv, condXY_snd_pmf Q v hv]; ring
          rw [hprod]
          have hratio : Q.pmf (x, y, v) / PV.pmf v /
              (QXV.pmf (x, v) * QYV.pmf (y, v) / (PV.pmf v * PV.pmf v)) =
              (Q.pmf (x, y, v) * PV.pmf v) / (QXV.pmf (x, v) * QYV.pmf (y, v)) := by
            field_simp [hv.ne', hxv_pos.ne', hyv_pos.ne']
          rw [hratio, log2_div_pos (mul_pos hq hv) (mul_pos hxv_pos hyv_pos),
            log2_mul_pos hq hv, log2_mul_pos hxv_pos hyv_pos]
          field_simp [hv.ne']; ring
      · rw [dif_neg hv]
        have hv0 : PV.pmf v = 0 := le_antisymm (not_lt.mp hv) (PV.nonneg v)
        symm
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        simp [hQ_sum v hv0 x y]
    simp_rw [h1]
    calc ∑ v, ∑ x, ∑ y, _
        = ∑ x, ∑ v, ∑ y, _ := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ v, _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hRHS, hcm]
  -- Now expand `shannonEntropy` of `QXV`, `QYV`, `Q`, `PV` into sums over `(x, y, v)`
  have eQ : -shannonEntropy Q = ∑ x, ∑ y, ∑ v,
      if Q.pmf (x, y, v) ≤ 0 then 0 else Q.pmf (x, y, v) * log2 (Q.pmf (x, y, v)) := by
    unfold shannonEntropy negPLogP
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have ePV : -shannonEntropy PV = ∑ x, ∑ y, ∑ v,
      if Q.pmf (x, y, v) ≤ 0 then 0 else Q.pmf (x, y, v) * log2 (PV.pmf v) := by
    have h1 : -shannonEntropy PV = ∑ v, if PV.pmf v ≤ 0 then 0 else PV.pmf v * log2 (PV.pmf v) := by
      unfold shannonEntropy negPLogP
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h1]
    calc ∑ v, (if PV.pmf v ≤ 0 then 0 else PV.pmf v * log2 (PV.pmf v))
        = ∑ v, ∑ x, ∑ y, if Q.pmf (x, y, v) ≤ 0 then 0 else Q.pmf (x, y, v) * log2 (PV.pmf v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : PV.pmf v ≤ 0
          · have hv0 : PV.pmf v = 0 := le_antisymm hv (PV.nonneg v)
            rw [if_pos hv]; symm
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              simp [hQ_sum v hv0 x y]
          · rw [if_neg hv, hPV_sum v, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hq : Q.pmf (x, y, v) ≤ 0
            · have hq0 : Q.pmf (x, y, v) = 0 := le_antisymm hq (Q.nonneg _)
              simp [hq, hq0]
            · rw [if_neg hq]
      _ = ∑ x, ∑ v, ∑ y, _ := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ v, _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have eQXV : -shannonEntropy QXV = ∑ x, ∑ y, ∑ v,
      if Q.pmf (x, y, v) ≤ 0 then 0 else Q.pmf (x, y, v) * log2 (QXV.pmf (x, v)) := by
    have h1 : -shannonEntropy QXV =
        ∑ x, ∑ v, if QXV.pmf (x, v) ≤ 0 then 0 else QXV.pmf (x, v) * log2 (QXV.pmf (x, v)) := by
      unfold shannonEntropy negPLogP
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hxv : QXV.pmf (x, v) ≤ 0
    · have hxv0 : QXV.pmf (x, v) = 0 := le_antisymm hxv (QXV.nonneg _)
      rw [if_pos hxv]; symm
      refine Finset.sum_eq_zero fun y _ => ?_
      have hq0 : Q.pmf (x, y, v) = 0 := by
        have hle : Q.pmf (x, y, v) ≤ QXV.pmf (x, v) := by
          rw [hQXV_sum]; exact Finset.single_le_sum (fun y' _ => Q.nonneg _) (Finset.mem_univ y)
        exact le_antisymm (hle.trans (le_of_eq hxv0)) (Q.nonneg _)
      simp [hq0]
    · rw [if_neg hxv, hQXV_sum x v, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hq : Q.pmf (x, y, v) ≤ 0
      · have hq0 : Q.pmf (x, y, v) = 0 := le_antisymm hq (Q.nonneg _)
        simp [hq0]
      · rw [if_neg hq]
  have eQYV : -shannonEntropy QYV = ∑ x, ∑ y, ∑ v,
      if Q.pmf (x, y, v) ≤ 0 then 0 else Q.pmf (x, y, v) * log2 (QYV.pmf (y, v)) := by
    have h1 : -shannonEntropy QYV =
        ∑ y, ∑ v, if QYV.pmf (y, v) ≤ 0 then 0 else QYV.pmf (y, v) * log2 (QYV.pmf (y, v)) := by
      unfold shannonEntropy negPLogP
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [h1]
    calc ∑ y, ∑ v, (if QYV.pmf (y, v) ≤ 0 then 0 else QYV.pmf (y, v) * log2 (QYV.pmf (y, v)))
        = ∑ y, ∑ v, ∑ x, if Q.pmf (x, y, v) ≤ 0 then 0 else Q.pmf (x, y, v) * log2 (QYV.pmf (y, v)) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hyv : QYV.pmf (y, v) ≤ 0
          · have hyv0 : QYV.pmf (y, v) = 0 := le_antisymm hyv (QYV.nonneg _)
            rw [if_pos hyv]; symm
            refine Finset.sum_eq_zero fun x _ => ?_
            have hq0 : Q.pmf (x, y, v) = 0 := by
              have hle : Q.pmf (x, y, v) ≤ QYV.pmf (y, v) := by
                rw [hQYV_sum]; exact Finset.single_le_sum (fun x' _ => Q.nonneg _) (Finset.mem_univ x)
              exact le_antisymm (hle.trans (le_of_eq hyv0)) (Q.nonneg _)
            simp [hq0]
          · rw [if_neg hyv, hQYV_sum y v, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hq : Q.pmf (x, y, v) ≤ 0
            · have hq0 : Q.pmf (x, y, v) = 0 := le_antisymm hq (Q.nonneg _)
              simp [hq0]
            · rw [if_neg hq]
      _ = ∑ y, ∑ x, ∑ v, _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ v, _ := Finset.sum_comm
  have hcombine : shannonEntropy QXV + shannonEntropy QYV - shannonEntropy Q - shannonEntropy PV =
      (-shannonEntropy Q) + (-shannonEntropy PV) - (-shannonEntropy QXV) - (-shannonEntropy QYV) := by
    ring
  rw [hcombine, eQ, ePV, eQXV, eQYV]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private lemma kl_pProd_qProd (Q : ProbDist (𝒳 × 𝒴 × 𝒱)) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴)
    (hXmarg : Q.map (fun t => t.1) = μX) (hYmarg : Q.map (fun t => t.2.1) = μY) :
    klDivergence (pProd Q) (qProd μX μY (Q.map fun t => t.2.2)) =
      mutualInfo (Q.map fun t => (t.1, t.2.2)) + mutualInfo (Q.map fun t => (t.2.1, t.2.2)) := by
  classical
  set PV := Q.map fun t => t.2.2
  set QXV := Q.map fun t => (t.1, t.2.2)
  set QYV := Q.map fun t => (t.2.1, t.2.2)
  have hQXV_x : ∀ x, μX.pmf x = ∑ v, QXV.pmf (x, v) := by
    intro x; rw [← hXmarg]
    unfold QXV ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.2.2]
    · by_cases h : t.1 = x <;> simp [h]
    · intro v _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQYV_y : ∀ y, μY.pmf y = ∑ v, QYV.pmf (y, v) := by
    intro y; rw [← hYmarg]
    unfold QYV ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with ⟨x, y', v'⟩
    rw [Finset.sum_eq_single v']
    · by_cases h : y' = y <;> simp [h]
    · intro v _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQXV_v : ∀ v, PV.pmf v = ∑ x, QXV.pmf (x, v) := by
    intro v
    unfold PV QXV ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with ⟨x', y', v'⟩
    rw [Finset.sum_eq_single x']
    · by_cases h : v' = v <;> simp [h]
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQYV_v : ∀ v, PV.pmf v = ∑ y, QYV.pmf (y, v) := by
    intro v
    unfold PV QYV ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with ⟨x', y', v'⟩
    rw [Finset.sum_eq_single y']
    · by_cases h : v' = v <;> simp [h]
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite LHS as sum over `v, x, y`
  have hLHS : klDivergence (pProd Q) (qProd μX μY PV) =
      ∑ x, ∑ v, (if QXV.pmf (x, v) ≤ 0 then 0 else
        QXV.pmf (x, v) * log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v))) +
      ∑ y, ∑ v, (if QYV.pmf (y, v) ≤ 0 then 0 else
        QYV.pmf (y, v) * log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v))) := by
    unfold klDivergence
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ x, ∑ yv : 𝒴 × 𝒱,
        (if (pProd Q).pmf (x, yv) ≤ 0 then 0
         else (pProd Q).pmf (x, yv) * log2 ((pProd Q).pmf (x, yv) / (qProd μX μY PV).pmf (x, yv))) =
        ∑ x, ∑ y, ∑ v,
        (if (pProd Q).pmf (x, y, v) ≤ 0 then 0
         else (pProd Q).pmf (x, y, v) *
           (log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v)) +
            log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v)))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hp : (pProd Q).pmf (x, y, v) ≤ 0
      · rw [if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp]
        push_neg at hp
        have hv_ne : PV.pmf v ≠ 0 := by
          intro h0; simp [pProd, PV, h0] at hp
        have hv_pos : 0 < PV.pmf v := lt_of_le_of_ne (PV.nonneg v) (Ne.symm hv_ne)
        have hp_eq : (pProd Q).pmf (x, y, v) = QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v := by
          simp [pProd, PV, QXV, QYV, hv_ne]
        rw [hp_eq] at hp
        have hmul_pos : 0 < QXV.pmf (x, v) * QYV.pmf (y, v) := (div_pos_iff_of_pos_right hv_pos).mp hp
        have hxv_pos : 0 < QXV.pmf (x, v) := by
          rcases (QXV.nonneg (x, v)).lt_or_eq with h | h
          · exact h
          · rw [← h, zero_mul] at hmul_pos; exact absurd hmul_pos (lt_irrefl _)
        have hyv_pos : 0 < QYV.pmf (y, v) := by
          rcases (QYV.nonneg (y, v)).lt_or_eq with h | h
          · exact h
          · rw [← h, mul_zero] at hmul_pos; exact absurd hmul_pos (lt_irrefl _)
        have hmx_pos : 0 < μX.pmf x := by
          rw [hQXV_x]; exact lt_of_lt_of_le hxv_pos
            (Finset.single_le_sum (fun v' _ => QXV.nonneg _) (Finset.mem_univ v))
        have hmy_pos : 0 < μY.pmf y := by
          rw [hQYV_y]; exact lt_of_lt_of_le hyv_pos
            (Finset.single_le_sum (fun v' _ => QYV.nonneg _) (Finset.mem_univ v))
        congr 1
        have hq_eq : (qProd μX μY PV).pmf (x, y, v) = μX.pmf x * (μY.pmf y * PV.pmf v) := rfl
        rw [hp_eq, hq_eq]
        have hratio : QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v /
            (μX.pmf x * (μY.pmf y * PV.pmf v)) =
            (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v)) *
            (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v)) := by
          field_simp [hv_pos.ne', hmx_pos.ne', hmy_pos.ne']
        rw [hratio, log2_mul_pos (div_pos hxv_pos (mul_pos hmx_pos hv_pos))
          (div_pos hyv_pos (mul_pos hmy_pos hv_pos))]
    rw [hsplit]
    -- Split the sum into the `X` part and `Y` part
    have hadd : (∑ x, ∑ y, ∑ v, if (pProd Q).pmf (x, y, v) ≤ 0 then 0 else
        (pProd Q).pmf (x, y, v) * (log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v)) +
          log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v)))) =
        (∑ x, ∑ y, ∑ v, if (pProd Q).pmf (x, y, v) ≤ 0 then 0 else
          (pProd Q).pmf (x, y, v) * log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v))) +
        (∑ x, ∑ y, ∑ v, if (pProd Q).pmf (x, y, v) ≤ 0 then 0 else
          (pProd Q).pmf (x, y, v) * log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hadd]
    congr 1
    · -- Sum out `y` in the `X` part
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hxv : QXV.pmf (x, v) ≤ 0
      · have hxv0 : QXV.pmf (x, v) = 0 := le_antisymm hxv (QXV.nonneg _)
        rw [if_pos hxv]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hp0 : (pProd Q).pmf (x, y, v) = 0 := by simp [pProd, PV, QXV, hxv0]
        simp [hp0]
      · push_neg at hxv
        rw [if_neg (not_le.mpr hxv)]
        have hv_pos : 0 < PV.pmf v := by
          rw [hQXV_v]; exact lt_of_lt_of_le hxv
            (Finset.single_le_sum (fun x' _ => QXV.nonneg _) (Finset.mem_univ x))
        have hsum_y : ∑ y, (if (pProd Q).pmf (x, y, v) ≤ 0 then 0 else
            (pProd Q).pmf (x, y, v) * log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v))) =
            (∑ y, QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v) *
              log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hp_eq : (pProd Q).pmf (x, y, v) = QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v := by
            simp [pProd, PV, QXV, QYV, hv_pos.ne']
          rw [hp_eq]
          by_cases h : QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v ≤ 0
          · have h0 : QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v = 0 :=
              le_antisymm h (div_nonneg (mul_nonneg hxv.le (QYV.nonneg _)) hv_pos.le)
            rw [if_pos h, h0, zero_mul]
          · rw [if_neg h]
        rw [hsum_y, ← Finset.sum_div, ← Finset.mul_sum, ← hQYV_v v,
          mul_div_cancel_right₀ _ hv_pos.ne']
    · -- Sum out `x` in the `Y` part
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hyv : QYV.pmf (y, v) ≤ 0
      · have hyv0 : QYV.pmf (y, v) = 0 := le_antisymm hyv (QYV.nonneg _)
        rw [if_pos hyv]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hp0 : (pProd Q).pmf (x, y, v) = 0 := by simp [pProd, PV, QYV, hyv0]
        simp [hp0]
      · push_neg at hyv
        rw [if_neg (not_le.mpr hyv)]
        have hv_pos : 0 < PV.pmf v := by
          rw [hQYV_v]; exact lt_of_lt_of_le hyv
            (Finset.single_le_sum (fun y' _ => QYV.nonneg _) (Finset.mem_univ y))
        have hsum_x : ∑ x, (if (pProd Q).pmf (x, y, v) ≤ 0 then 0 else
            (pProd Q).pmf (x, y, v) * log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v))) =
            (∑ x, QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v) *
              log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hp_eq : (pProd Q).pmf (x, y, v) = QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v := by
            simp [pProd, PV, QXV, QYV, hv_pos.ne']
          rw [hp_eq]
          by_cases h : QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v ≤ 0
          · have h0 : QXV.pmf (x, v) * QYV.pmf (y, v) / PV.pmf v = 0 :=
              le_antisymm h (div_nonneg (mul_nonneg (QXV.nonneg _) hyv.le) hv_pos.le)
            rw [if_pos h, h0, zero_mul]
          · rw [if_neg h]
        rw [hsum_x, ← Finset.sum_div, ← Finset.sum_mul, ← hQXV_v v,
          mul_div_cancel_left₀ _ hv_pos.ne']
  rw [hLHS]
  -- Match each term with `mutualInfo` via `mutualInfo_eq_klDivergence`
  have hMI_X : mutualInfo QXV =
      ∑ x, ∑ v, if QXV.pmf (x, v) ≤ 0 then 0 else
        QXV.pmf (x, v) * log2 (QXV.pmf (x, v) / (μX.pmf x * PV.pmf v)) := by
    rw [mutualInfo_eq_klDivergence]
    unfold klDivergence
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    have hf : QXV.fst.pmf x = μX.pmf x := by
      rw [hQXV_x]; rfl
    have hs : QXV.snd.pmf v = PV.pmf v := by
      rw [hQXV_v]; rfl
    simp [ProbDist.prod, hf, hs]
  have hMI_Y : mutualInfo QYV =
      ∑ y, ∑ v, if QYV.pmf (y, v) ≤ 0 then 0 else
        QYV.pmf (y, v) * log2 (QYV.pmf (y, v) / (μY.pmf y * PV.pmf v)) := by
    rw [mutualInfo_eq_klDivergence]
    unfold klDivergence
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
    have hf : QYV.fst.pmf y = μY.pmf y := by
      rw [hQYV_y]; rfl
    have hs : QYV.snd.pmf v = PV.pmf v := by
      rw [hQYV_v]; rfl
    simp [ProbDist.prod, hf, hs]
  rw [hMI_X, hMI_Y]

/-- `I(X; Y) = 0` for a product distribution `μX × μY`. -/
lemma mutualInfo_prod_zero (μX : ProbDist 𝒳) (μY : ProbDist 𝒴) :
    mutualInfo (μX.prod μY) = 0 := by
  rw [mutualInfo_eq_klDivergence]
  have hf : (μX.prod μY).fst = μX := by
    apply probDist_ext_cdpd; intro x
    unfold ProbDist.fst ProbDist.prod; dsimp only
    rw [← Finset.mul_sum, μY.sum_one, mul_one]
  have hs : (μX.prod μY).snd = μY := by
    apply probDist_ext_cdpd; intro y
    unfold ProbDist.snd ProbDist.prod; dsimp only
    rw [← Finset.sum_mul, μX.sum_one, one_mul]
  rw [hf, hs]
  unfold klDivergence
  refine Finset.sum_eq_zero fun xy _ => ?_
  split_ifs with h
  · rfl
  · push_neg at h; rw [div_self h.ne']; simp [log2]

end Theorem5

/-- **Theorem 5 (Spectral–Dyadic Master Inequality, `eq:spectral-dyadic`).**
For any total Boolean function `f`, product distribution `μ = μX × μY`, finite auxiliary sequence
`A` jointly distributed with `(X, Y) ~ μX × μY`, and integer `T ≥ 3`,
`1 - h - √(2 ln 2 · d) ≤ (2 + √2) · σ · 2^(T/2) + (U + L - 2h - 2d) / (T - 1 - 1 / ln 2)`. -/
theorem spectral_dyadic (f : 𝒳 → 𝒴 → Bool) (μX : ProbDist 𝒳) (μY : ProbDist 𝒴)
    (A : AuxSeq (μX.prod μY)) (T : ℕ) (hT : 3 ≤ T) :
    let h := A.hY f
    let d := condMutualInfo (A.P.map fun ω => (A.X ω, A.Y ω, A.full ω))
    let L := A.L f .bobOnly
    let U := A.U f .bobOnly
    1 - h - Real.sqrt (2 * Real.log 2 * d) ≤
      (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) +
        (U + L - 2 * h - 2 * d) / ((T : ℝ) - 1 - 1 / Real.log 2) := by
  classical
  intro h d L U
  set 𝒱 := Fin A.m → A.β
  set Q : ProbDist (𝒳 × 𝒴 × 𝒱) := A.P.map fun ω => (A.X ω, A.Y ω, A.full ω) with hQ_def
  set PV : ProbDist 𝒱 := Q.map fun t => t.2.2 with hPV_def
  have hXY_law : Q.map (fun t => (t.1, t.2.1)) = μX.prod μY := by
    rw [hQ_def, map_comp_eq]; exact A.law
  have hX_law : Q.map (fun t => t.1) = μX := by
    have : Q.map (fun t => t.1) = (Q.map fun t => (t.1, t.2.1)).fst := by
      apply probDist_ext_cdpd; intro x
      unfold ProbDist.fst ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.2.1]
      · by_cases hx : t.1 = x <;> simp [hx]
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, hXY_law]
    apply probDist_ext_cdpd; intro x
    unfold ProbDist.fst ProbDist.prod; dsimp only
    rw [← Finset.mul_sum, μY.sum_one, mul_one]
  have hY_law : Q.map (fun t => t.2.1) = μY := by
    have : Q.map (fun t => t.2.1) = (Q.map fun t => (t.1, t.2.1)).snd := by
      apply probDist_ext_cdpd; intro y
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.1]
      · by_cases hy : t.2.1 = y <;> simp [hy]
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, hXY_law]
    apply probDist_ext_cdpd; intro y
    unfold ProbDist.snd ProbDist.prod; dsimp only
    rw [← Finset.sum_mul, μX.sum_one, one_mul]
  -- Bayes-optimal predictor `fHat(y, v)`
  let m0 : 𝒴 → 𝒱 → ℝ := fun y v => ∑ x, if f x y = false then Q.pmf (x, y, v) else 0
  let m1 : 𝒴 → 𝒱 → ℝ := fun y v => ∑ x, if f x y = true then Q.pmf (x, y, v) else 0
  let fHat : 𝒴 → 𝒱 → Bool := fun y v => decide (m0 y v < m1 y v)
  have hm0_nonneg : ∀ y v, 0 ≤ m0 y v := fun y v =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact Q.nonneg _; exact le_rfl]
  have hm1_nonneg : ∀ y v, 0 ≤ m1 y v := fun y v =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact Q.nonneg _; exact le_rfl]
  have hm_add : ∀ y v, m0 y v + m1 y v = (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) := by
    intro y v
    simp only [m0, m1, ← Finset.sum_add_distrib]
    unfold ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single v]
      · cases f x y <;> simp
      · intro v' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y' _ hne; exact Finset.sum_eq_zero fun v' _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 1a: `1 - h ≤ ∑_v PV(v) * |E_{PXY|v}[(-1)^{f ⊕ fHat}]|`
  have hStep1a : 1 - h ≤ ∑ v : 𝒱, if hv : 0 < PV.pmf v then
      PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).pmf (x, y) * pmSign (xor (f x y) (fHat y v))|
    else 0 := by
    have hFYV : h = ∑ y, ∑ v, (negPLogP (m0 y v) + negPLogP (m1 y v) - negPLogP (m0 y v + m1 y v)) := by
      show condEntropy (A.P.map fun ω => (f (A.X ω) (A.Y ω), (A.Y ω, A.full ω))) = _
      have hmap : A.P.map (fun ω => (f (A.X ω) (A.Y ω), (A.Y ω, A.full ω))) =
          Q.map (fun t => (f t.1 t.2.1, (t.2.1, t.2.2))) := by
        rw [hQ_def, map_comp_eq]; rfl
      rw [hmap]
      unfold condEntropy shannonEntropy
      have hsnd : (Q.map fun t => (f t.1 t.2.1, (t.2.1, t.2.2))).snd =
          Q.map fun t => (t.2.1, t.2.2) := by
        apply probDist_ext_cdpd; intro yv
        unfold ProbDist.snd ProbDist.map; dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (f t.1 t.2.1)]
        · by_cases h' : (t.2.1, t.2.2) = yv <;> simp [h']
        · intro b _ hne; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsnd, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [← hm_add]
      rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool]
      have h0 : (Q.map fun t => (f t.1 t.2.1, (t.2.1, t.2.2))).pmf (false, (y, v)) = m0 y v := by
        unfold ProbDist.map m0; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single v]
          · simp only [Prod.mk.injEq, and_true]
          · intro v' _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro y' _ hne; exact Finset.sum_eq_zero fun v' _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have h1 : (Q.map fun t => (f t.1 t.2.1, (t.2.1, t.2.2))).pmf (true, (y, v)) = m1 y v := by
        unfold ProbDist.map m1; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single v]
          · simp only [Prod.mk.injEq, and_true]
          · intro v' _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro y' _ hne; exact Finset.sum_eq_zero fun v' _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [h0, h1]; ring
    have hchord : 2 * ∑ y, ∑ v, min (m0 y v) (m1 y v) ≤ h := by
      rw [hFYV, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => two_mul_min_le_negPLogP_diff (hm0_nonneg y v) (hm1_nonneg y v)
    have hcorr : ∑ y, ∑ v, ∑ x, Q.pmf (x, y, v) * pmSign (xor (f x y) (fHat y v)) =
        1 - 2 * ∑ y, ∑ v, min (m0 y v) (m1 y v) := by
      have hterm : ∀ y v, ∑ x, Q.pmf (x, y, v) * pmSign (xor (f x y) (fHat y v)) =
          (m0 y v + m1 y v) - 2 * min (m0 y v) (m1 y v) := by
        intro y v
        have hsp : ∑ x, Q.pmf (x, y, v) * pmSign (xor (f x y) (fHat y v)) =
            if fHat y v then m1 y v - m0 y v else m0 y v - m1 y v := by
          cases hf : fHat y v
          · simp only [Bool.false_eq_true, ↓reduceIte, m0, m1, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by cases f x y <;> simp [pmSign]
          · simp only [↓reduceIte, m0, m1, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by cases f x y <;> simp [pmSign]
        rw [hsp]
        by_cases hlt : m0 y v < m1 y v
        · have : fHat y v = true := by simp [fHat, hlt]
          rw [this, if_pos rfl, min_eq_left hlt.le]; ring
        · have : fHat y v = false := by simp [fHat, hlt]
          rw [this, if_neg (by simp), min_eq_right (not_lt.mp hlt)]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hm_add]
      have htot : ∑ y, ∑ v, (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) = 1 := by
        rw [← Fintype.sum_prod_type]; exact (Q.map _).sum_one
      rw [htot]
    calc 1 - h
        ≤ 1 - 2 * ∑ y, ∑ v, min (m0 y v) (m1 y v) := by linarith
      _ = ∑ y, ∑ v, ∑ x, Q.pmf (x, y, v) * pmSign (xor (f x y) (fHat y v)) := hcorr.symm
      _ = ∑ v, ∑ x, ∑ y, Q.pmf (x, y, v) * pmSign (xor (f x y) (fHat y v)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ ∑ v, if hv : 0 < PV.pmf v then
            PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).pmf (x, y) * pmSign (xor (f x y) (fHat y v))|
          else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : 0 < PV.pmf v
          · rw [dif_pos hv]
            have hEq : ∑ x, ∑ y, Q.pmf (x, y, v) * pmSign (xor (f x y) (fHat y v)) =
                PV.pmf v * ∑ x, ∑ y, (condXY Q v hv).pmf (x, y) * pmSign (xor (f x y) (fHat y v)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by
                simp only [condXY, ← hPV_def]; field_simp [hv.ne']
            rw [hEq]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hv.le
          · rw [dif_neg hv]
            have hv0 : PV.pmf v = 0 := le_antisymm (not_lt.mp hv) (PV.nonneg v)
            have hzero : ∀ x y, Q.pmf (x, y, v) = 0 := by
              intro x y
              have hle : Q.pmf (x, y, v) ≤ PV.pmf v := by
                unfold PV ProbDist.map; dsimp only
                have hpt : Q.pmf (x, y, v) =
                    (if (x, y, v).2.2 = v then Q.pmf (x, y, v) else 0) := by simp
                rw [hpt]
                convert Finset.single_le_sum (f := fun t : 𝒳 × 𝒴 × 𝒱 => if t.2.2 = v then Q.pmf t else 0)
                  (fun t _ => by split_ifs <;> [exact Q.nonneg t; exact le_rfl]) (Finset.mem_univ (x, y, v))
              exact le_antisymm (hle.trans (le_of_eq hv0)) (Q.nonneg _)
            simp [hzero]
  -- Step 1b: Pinsker decoupling per `v` and averaging
  have hStep1b : (∑ v : 𝒱, if hv : 0 < PV.pmf v then
        PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).pmf (x, y) * pmSign (xor (f x y) (fHat y v))|
      else 0) -
      (∑ v : 𝒱, if hv : 0 < PV.pmf v then
        PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).fst.pmf x * (condXY Q v hv).snd.pmf y *
          pmSign (xor (f x y) (fHat y v))|
      else 0) ≤ Real.sqrt (2 * Real.log 2 * d) := by
    rw [← Finset.sum_sub_distrib]
    have hperv : ∀ v : 𝒱,
        (if hv : 0 < PV.pmf v then
          PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).pmf (x, y) * pmSign (xor (f x y) (fHat y v))|
        else 0) -
        (if hv : 0 < PV.pmf v then
          PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).fst.pmf x * (condXY Q v hv).snd.pmf y *
            pmSign (xor (f x y) (fHat y v))|
        else 0) ≤
        if hv : 0 < PV.pmf v then
          PV.pmf v * Real.sqrt (2 * Real.log 2 *
            klDivergence (condXY Q v hv) ((condXY Q v hv).fst.prod (condXY Q v hv).snd))
        else 0 := by
      intro v
      by_cases hv : 0 < PV.pmf v
      · rw [dif_pos hv, dif_pos hv, dif_pos hv, ← mul_sub]
        apply mul_le_mul_of_nonneg_left _ hv.le
        set Pxy := condXY Q v hv
        set Pprod := Pxy.fst.prod Pxy.snd
        have hdiff : |∑ x, ∑ y, Pxy.pmf (x, y) * pmSign (xor (f x y) (fHat y v))| -
            |∑ x, ∑ y, Pxy.fst.pmf x * Pxy.snd.pmf y * pmSign (xor (f x y) (fHat y v))| ≤
            2 * tvDistance Pxy Pprod := by
          have htri := abs_sub_abs_le_abs_sub
            (∑ x, ∑ y, Pxy.pmf (x, y) * pmSign (xor (f x y) (fHat y v)))
            (∑ x, ∑ y, Pxy.fst.pmf x * Pxy.snd.pmf y * pmSign (xor (f x y) (fHat y v)))
          refine htri.trans ?_
          rw [← Finset.sum_sub_distrib]
          calc |∑ x, ((∑ y, Pxy.pmf (x, y) * pmSign (xor (f x y) (fHat y v))) -
                  ∑ y, Pxy.fst.pmf x * Pxy.snd.pmf y * pmSign (xor (f x y) (fHat y v)))|
              ≤ ∑ x, |∑ y, (Pxy.pmf (x, y) - Pxy.fst.pmf x * Pxy.snd.pmf y) *
                  pmSign (xor (f x y) (fHat y v))| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                refine Finset.sum_congr rfl fun x _ => by
                  rw [← Finset.sum_sub_distrib]; congr 1
                  exact Finset.sum_congr rfl fun y _ => by ring
            _ ≤ ∑ x, ∑ y, |(Pxy.pmf (x, y) - Pxy.fst.pmf x * Pxy.snd.pmf y) *
                  pmSign (xor (f x y) (fHat y v))| :=
                Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ xy : 𝒳 × 𝒴, |Pxy.pmf xy - Pprod.pmf xy| := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                  rw [abs_mul, abs_pmSign, mul_one]; rfl
            _ = 2 * tvDistance Pxy Pprod := by unfold tvDistance; ring
        have hac : AbsCont Pxy Pprod := by
          intro ⟨x, y⟩ h0
          change Pxy.fst.pmf x * Pxy.snd.pmf y = 0 at h0
          rcases mul_eq_zero.mp h0 with hx | hy
          · have hle : Pxy.pmf (x, y) ≤ Pxy.fst.pmf x :=
              Finset.single_le_sum (fun y' _ => Pxy.nonneg _) (Finset.mem_univ y)
            exact le_antisymm (hle.trans (le_of_eq hx)) (Pxy.nonneg _)
          · have hle : Pxy.pmf (x, y) ≤ Pxy.snd.pmf y :=
              Finset.single_le_sum (fun x' _ => Pxy.nonneg _) (Finset.mem_univ x)
            exact le_antisymm (hle.trans (le_of_eq hy)) (Pxy.nonneg _)
        have hpinsk := pinsker_inequality Pxy Pprod hac
        have htv_le : 2 * tvDistance Pxy Pprod ≤
            Real.sqrt (2 * Real.log 2 * klDivergence Pxy Pprod) := by
          apply Real.le_sqrt_of_sq_le
          linarith
        exact hdiff.trans htv_le
      · rw [dif_neg hv, dif_neg hv, dif_neg hv, sub_self]
    refine (Finset.sum_le_sum fun v _ => hperv v).trans ?_
    -- Cauchy-Schwarz: `∑ v, PV(v) * √(c v) ≤ √(∑ v, PV(v) * c v)`
    let c : 𝒱 → ℝ := fun v => if hv : 0 < PV.pmf v then
      2 * Real.log 2 * klDivergence (condXY Q v hv) ((condXY Q v hv).fst.prod (condXY Q v hv).snd)
      else 0
    have hc_nonneg : ∀ v, 0 ≤ c v := by
      intro v; dsimp only [c]; split_ifs with hv
      · refine mul_nonneg (by positivity) (klDivergence_nonneg _ _ ?_)
        intro ⟨x, y⟩ h0
        change (condXY Q v hv).fst.pmf x * (condXY Q v hv).snd.pmf y = 0 at h0
        rcases mul_eq_zero.mp h0 with hx | hy
        · exact le_antisymm ((Finset.single_le_sum (f := fun y' => (condXY Q v hv).pmf (x, y'))
            (fun y' _ => (condXY Q v hv).nonneg _) (Finset.mem_univ y)).trans (le_of_eq hx))
            ((condXY Q v hv).nonneg _)
        · exact le_antisymm ((Finset.single_le_sum (f := fun x' => (condXY Q v hv).pmf (x', y))
            (fun x' _ => (condXY Q v hv).nonneg _) (Finset.mem_univ x)).trans (le_of_eq hy))
            ((condXY Q v hv).nonneg _)
      · exact le_rfl
    have hEq1 : (∑ v : 𝒱, if hv : 0 < PV.pmf v then
        PV.pmf v * Real.sqrt (2 * Real.log 2 *
          klDivergence (condXY Q v hv) ((condXY Q v hv).fst.prod (condXY Q v hv).snd))
        else 0) = ∑ v, Real.sqrt (PV.pmf v) * (Real.sqrt (PV.pmf v) * Real.sqrt (c v)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : 0 < PV.pmf v
      · simp only [dif_pos hv, c, ← mul_assoc, Real.mul_self_sqrt hv.le]
      · have hv0 : PV.pmf v = 0 := le_antisymm (not_lt.mp hv) (PV.nonneg v)
        simp [hv0]
    rw [hEq1]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset 𝒱)
      (fun v => Real.sqrt (PV.pmf v)) (fun v => Real.sqrt (PV.pmf v) * Real.sqrt (c v))
    have hR1 : ∑ v, Real.sqrt (PV.pmf v) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (PV.nonneg _)]; exact PV.sum_one
    have hR2 : ∑ v, (Real.sqrt (PV.pmf v) * Real.sqrt (c v)) ^ 2 = 2 * Real.log 2 * d := by
      have h1 : ∑ v, (Real.sqrt (PV.pmf v) * Real.sqrt (c v)) ^ 2 = ∑ v, PV.pmf v * c v := by
        refine Finset.sum_congr rfl fun v _ => by
          rw [mul_pow, Real.sq_sqrt (PV.nonneg v), Real.sq_sqrt (hc_nonneg v)]
      rw [h1]
      have hd_eq : d = condMutualInfo Q := rfl
      rw [hd_eq, condMutualInfo_eq_avg_kl Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [← hPV_def]
      by_cases hv : 0 < PV.pmf v
      · simp only [c, dif_pos hv]; ring
      · simp only [c, dif_neg hv, mul_zero]
    rw [hR1, hR2, one_mul] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  -- Step 2: Apply `per_v_spectral_bound` for each `v` with `PV(v) > 0`
  have hStep2 : (∑ v : 𝒱, if hv : 0 < PV.pmf v then
        PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).fst.pmf x * (condXY Q v hv).snd.pmf y *
          pmSign (xor (f x y) (fHat y v))|
      else 0) ≤
      (2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2) +
      klTailMass (pProd Q) (qProd μX μY PV) ((T : ℝ) - 1) := by
    have hperv : ∀ v : 𝒱, (if hv : 0 < PV.pmf v then
          PV.pmf v * |∑ x, ∑ y, (condXY Q v hv).fst.pmf x * (condXY Q v hv).snd.pmf y *
            pmSign (xor (f x y) (fHat y v))|
        else 0) ≤
        PV.pmf v * ((2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2)) +
        ∑ x, ∑ y, if ((T : ℝ) - 1) < log2 ((pProd Q).pmf (x, y, v) / (qProd μX μY PV).pmf (x, y, v))
          then (pProd Q).pmf (x, y, v) else 0 := by
      intro v
      by_cases hv : 0 < PV.pmf v
      · rw [dif_pos hv]
        have hXac : AbsCont (condXY Q v hv).fst μX := by
          intro x hx
          rw [condXY_fst_pmf Q v hv]
          have hle : (Q.map fun t => (t.1, t.2.2)).pmf (x, v) ≤ μX.pmf x := by
            calc (Q.map fun t => (t.1, t.2.2)).pmf (x, v)
                ≤ (Q.map fun t => t.1).pmf x := by
                  unfold ProbDist.map; dsimp only
                  refine Finset.sum_le_sum fun t _ => ?_
                  by_cases h1 : t.1 = x
                  · by_cases h2 : t.2.2 = v <;> simp [h1, h2, Q.nonneg]
                  · simp [h1]
              _ = μX.pmf x := congrArg (fun P => P.pmf x) hX_law
          have h0 : (Q.map fun t => (t.1, t.2.2)).pmf (x, v) = 0 :=
            le_antisymm (hle.trans (le_of_eq hx)) ((Q.map _).nonneg _)
          simp [h0]
        have hYac : AbsCont (condXY Q v hv).snd μY := by
          intro y hy
          rw [condXY_snd_pmf Q v hv]
          have hle : (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) ≤ μY.pmf y := by
            calc (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v)
                ≤ (Q.map fun t => t.2.1).pmf y := by
                  unfold ProbDist.map; dsimp only
                  refine Finset.sum_le_sum fun t _ => ?_
                  rcases t with ⟨x', y', v'⟩
                  by_cases h1 : y' = y
                  · by_cases h2 : v' = v <;> simp [h1, h2, Q.nonneg]
                  · simp [h1]
              _ = μY.pmf y := congrArg (fun P => P.pmf y) hY_law
          have h0 : (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) = 0 :=
            le_antisymm (hle.trans (le_of_eq hy)) ((Q.map _).nonneg _)
          simp [h0]
        have hbd := per_v_spectral_bound f μX μY (condXY Q v hv).fst (condXY Q v hv).snd
          hXac hYac (fun y => fHat y v) (T : ℤ)
        have hmul := mul_le_mul_of_nonneg_left hbd hv.le
        rw [mul_add] at hmul
        refine hmul.trans (le_of_eq ?_)
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hp_eq : PV.pmf v * ((condXY Q v hv).fst.pmf x * (condXY Q v hv).snd.pmf y) =
              (pProd Q).pmf (x, y, v) := by
            simp only [pProd, ← hPV_def, if_neg hv.ne', condXY_fst_pmf Q v hv, condXY_snd_pmf Q v hv]
            field_simp [hv.ne']
          have hrat : (condXY Q v hv).fst.pmf x / μX.pmf x *
              ((condXY Q v hv).snd.pmf y / μY.pmf y) =
              (pProd Q).pmf (x, y, v) / (qProd μX μY PV).pmf (x, y, v) := by
            have hq_eq : (qProd μX μY PV).pmf (x, y, v) = μX.pmf x * (μY.pmf y * PV.pmf v) := rfl
            rw [hq_eq, ← hp_eq]
            by_cases hmx : μX.pmf x = 0
            · simp [hmx]
            by_cases hmy : μY.pmf y = 0
            · simp [hmy]
            field_simp [hv.ne', hmx, hmy]
          rw [hrat]
          simp only [Int.cast_natCast]
          split_ifs with hcond
          · exact hp_eq
          · simp
      · rw [dif_neg hv]
        have hv0 : PV.pmf v = 0 := le_antisymm (not_lt.mp hv) (PV.nonneg v)
        have h1 : 0 ≤ PV.pmf v * ((2 + Real.sqrt 2) * sigmaMu f μX μY * (2 : ℝ) ^ ((T : ℝ) / 2)) :=
          mul_nonneg (PV.nonneg v) (by positivity [sigmaMu_nonneg f μX μY])
        have h2 : 0 ≤ ∑ x, ∑ y, if ((T : ℝ) - 1) <
            log2 ((pProd Q).pmf (x, y, v) / (qProd μX μY PV).pmf (x, y, v))
            then (pProd Q).pmf (x, y, v) else 0 :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
            split_ifs <;> [exact (pProd Q).nonneg _; exact le_rfl]
        linarith
    refine (Finset.sum_le_sum fun v _ => hperv v).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, PV.sum_one, one_mul]
    congr 1
    unfold klTailMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ v, ∑ x, ∑ y, _
        = ∑ x, ∑ v, ∑ y, _ := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ v, _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  -- Step 3: KL-tail averaging and conservation law
  have hStep3 : klTailMass (pProd Q) (qProd μX μY PV) ((T : ℝ) - 1) ≤
      (U + L - 2 * h - 2 * d) / ((T : ℝ) - 1 - 1 / Real.log 2) := by
    have hac : AbsCont (pProd Q) (qProd μX μY PV) := by
      intro ⟨x, y, v⟩ hq0
      change μX.pmf x * (μY.pmf y * PV.pmf v) = 0 at hq0
      rcases mul_eq_zero.mp hq0 with hx | hyz
      · have hle : (Q.map fun t => (t.1, t.2.2)).pmf (x, v) ≤ μX.pmf x := by
          calc (Q.map fun t => (t.1, t.2.2)).pmf (x, v)
              ≤ (Q.map fun t => t.1).pmf x := by
                unfold ProbDist.map; dsimp only
                refine Finset.sum_le_sum fun t _ => ?_
                by_cases h1 : t.1 = x
                · by_cases h2 : t.2.2 = v <;> simp [h1, h2, Q.nonneg]
                · simp [h1]
            _ = μX.pmf x := congrArg (fun P => P.pmf x) hX_law
        have h0 : (Q.map fun t => (t.1, t.2.2)).pmf (x, v) = 0 :=
          le_antisymm (hle.trans (le_of_eq hx)) ((Q.map _).nonneg _)
        simp [pProd, h0]
      · rcases mul_eq_zero.mp hyz with hy | hv
        · have hle : (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) ≤ μY.pmf y := by
            calc (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v)
                ≤ (Q.map fun t => t.2.1).pmf y := by
                  unfold ProbDist.map; dsimp only
                  refine Finset.sum_le_sum fun t _ => ?_
                  rcases t with ⟨x', y', v'⟩
                  by_cases h1 : y' = y
                  · by_cases h2 : v' = v <;> simp [h1, h2, Q.nonneg]
                  · simp [h1]
              _ = μY.pmf y := congrArg (fun P => P.pmf y) hY_law
          have h0 : (Q.map fun t => (t.2.1, t.2.2)).pmf (y, v) = 0 :=
            le_antisymm (hle.trans (le_of_eq hy)) ((Q.map _).nonneg _)
          simp [pProd, h0]
        · simp only [pProd, ← hPV_def, hv, ite_true]
    have ht : 1 / Real.log 2 < (T : ℝ) - 1 := by
      have hln2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hT3 : (3 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
      have h1 : 1 / Real.log 2 < 2 := by
        rw [div_lt_iff₀ (Real.log_pos (by norm_num))]; linarith
      linarith
    have htail := kl_tail (pProd Q) (qProd μX μY PV) hac ht
    rw [kl_pProd_qProd Q μX μY hX_law hY_law] at htail
    -- Show `I(X; V) + I(Y; V) = U + L - 2*h - 2*d`
    have hcons : mutualInfo (Q.map fun t => (t.1, t.2.2)) +
        mutualInfo (Q.map fun t => (t.2.1, t.2.2)) = U + L - 2 * h - 2 * d := by
      have h1 := A.sum_a
      have h2 := A.sum_b
      have hLU : (L - h) + (U - h) = ∑ t, A.a t + ∑ t, A.b t := by
        show (A.L f .bobOnly - A.hY f) + (A.U f .bobOnly - A.hY f) = _
        unfold AuxSeq.L AuxSeq.U AuxSeq.h
        rw [← Finset.sum_add_distrib]
        have : ∑ t, (A.a t + A.b t) = ∑ t, (min (A.a t) (A.b t) + max (A.a t) (A.b t)) :=
          Finset.sum_congr rfl fun t _ => (min_add_max _ _).symm
        rw [this, Finset.sum_add_distrib]; ring
      have hprod_mi : mutualInfo (A.P.map fun ω => (A.X ω, A.Y ω)) = 0 := by
        rw [A.law]; exact mutualInfo_prod_zero μX μY
      have hIxy : ent A.P (fun ω => (A.X ω, A.Y ω)) = ent A.P A.X + ent A.P A.Y := by
        rw [mutualInfo_map] at hprod_mi; linarith
      have hIX : mutualInfo (Q.map fun t => (t.1, t.2.2)) =
          ent A.P A.X + ent A.P A.full - ent A.P (fun ω => (A.X ω, A.full ω)) := by
        have : Q.map (fun t => (t.1, t.2.2)) = A.P.map (fun ω => (A.X ω, A.full ω)) := by
          rw [hQ_def, map_comp_eq]; rfl
        rw [this, mutualInfo_map]
      have hIY : mutualInfo (Q.map fun t => (t.2.1, t.2.2)) =
          ent A.P A.Y + ent A.P A.full - ent A.P (fun ω => (A.Y ω, A.full ω)) := by
        have : Q.map (fun t => (t.2.1, t.2.2)) = A.P.map (fun ω => (A.Y ω, A.full ω)) := by
          rw [hQ_def, map_comp_eq]; rfl
        rw [this, mutualInfo_map]
      rw [h1, h2, condMutualInfo_map, condMutualInfo_map] at hLU
      have hd_exp : d = ent A.P (fun ω => (A.X ω, A.full ω)) + ent A.P (fun ω => (A.Y ω, A.full ω))
          - ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) - ent A.P A.full := by
        exact condMutualInfo_map A.P A.X A.Y A.full
      have e1 : ent A.P (fun ω => (A.X ω, A.full ω, A.Y ω)) =
          ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) :=
        ent_congr _ _ _ (fun q => (q.1, q.2.2, q.2.1)) (fun q => (q.1, q.2.2, q.2.1))
          (fun _ => rfl) (fun _ => rfl)
      have e2 : ent A.P (fun ω => (A.Y ω, A.full ω, A.X ω)) =
          ent A.P (fun ω => (A.X ω, A.Y ω, A.full ω)) :=
        ent_congr _ _ _ (fun q => (q.2.1, q.2.2, q.1)) (fun q => (q.2.2, q.1, q.2.1))
          (fun _ => rfl) (fun _ => rfl)
      have e3 : ent A.P (fun ω => (A.Y ω, A.X ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
        ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
      have e4 : ent A.P (fun ω => (A.full ω, A.Y ω)) = ent A.P (fun ω => (A.Y ω, A.full ω)) :=
        ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
      have e5 : ent A.P (fun ω => (A.full ω, A.X ω)) = ent A.P (fun ω => (A.X ω, A.full ω)) :=
        ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
      rw [e1, e2, e3, e4, e5] at hLU
      linarith
    rw [hcons] at htail
    exact htail
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
