import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GeneralizedKL
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Pointwise posterior inequality behind the uniform curvature bound (Lemma 5)

For posterior weights `q`, nonnegative values `h` with mean `m`, and a positive reweighting `r`,
the loss at `m` under the reweighted posterior exceeds the loss of any other action by at most an
explicit quadratic error in `r - 1`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

lemma phi_expand {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) :
    phi h v = h * Real.log h - h * Real.log v - h + v := by
  rcases hh.eq_or_lt with rfl | hp
  · simp
  · rw [phi_of_pos hp, Real.log_div hp.ne' hv.ne']; ring

variable {J : Type*} [Fintype J] {q r h : J → ℝ}

/-- Loss defect of using the mean `m` instead of `v` under weights `q r`. -/
lemma defect_le (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hr : ∀ j, 0 < r j) (hh : ∀ j, 0 ≤ h j)
    {m v : ℝ} (hm : m = ∑ j, q j * h j) (hm0 : 0 < m) (hv : 0 < v) :
    ∑ j, q j * r j * phi (h j) m ≤ ∑ j, q j * r j * phi (h j) v +
      2 * (∑ j, q j * (r j - 1) ^ 2 * |h j - m|) / ∑ j, q j * r j := by
  set T := ∑ j, q j * r j with hT
  set N := ∑ j, q j * r j * h j with hN
  have hT0 : 0 < T := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < q j := by
      by_contra hno; push Not at hno
      have : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hno j) (hq j)
      linarith
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hq j) (hr j).le) ⟨j, mem_univ j, mul_pos hj (hr j)⟩
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hq j) (hr j).le) (hh j)
  have hdiff : ∑ j, q j * r j * phi (h j) m - ∑ j, q j * r j * phi (h j) v =
      N * Real.log (v / m) - T * (v - m) := by
    rw [← Finset.sum_sub_distrib, hN, hT, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phi_expand (hh j) hm0, phi_expand (hh j) hv, Real.log_div hv.ne' hm0.ne']; ring
  have hmain : N * Real.log (v / m) - T * (v - m) ≤ (N - T * m) ^ 2 / (T * m) := by
    set n := N / T
    have hNn : N = T * n := by simp only [n]; field_simp
    have hn0 : 0 ≤ n := div_nonneg hN0 hT0.le
    have h1 : n * Real.log (v / m) - (v - m) ≤ (n - m) ^ 2 / m := by
      have h2 := phi_nonneg hn0 hv
      have h3 := phi_le_quad hn0 hm0
      rw [phi_expand hn0 hv] at h2
      rw [phi_expand hn0 hm0] at h3
      rw [Real.log_div hv.ne' hm0.ne']
      linarith
    have h4 : (N - T * m) ^ 2 / (T * m) = T * ((n - m) ^ 2 / m) := by
      rw [hNn]; field_simp
    rw [h4, hNn]
    calc T * n * Real.log (v / m) - T * (v - m) = T * (n * Real.log (v / m) - (v - m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hT0.le
  have hcs : (N - T * m) ^ 2 ≤ 2 * m * ∑ j, q j * (r j - 1) ^ 2 * |h j - m| := by
    have e1 : N - T * m = ∑ j, q j * (r j - 1) * (h j - m) := by
      have : ∑ j, q j * (r j - 1) * (h j - m) =
          ∑ j, q j * r j * h j - (∑ j, q j * r j) * m - (∑ j, q j * h j - (∑ j, q j) * m) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hq1, ← hm]; ring
    have e2 : (∑ j, q j * (r j - 1) * (h j - m)) ^ 2 ≤
        (∑ j, q j * |h j - m|) * ∑ j, q j * (r j - 1) ^ 2 * |h j - m| := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun j _ => ?_) (fun j _ => ?_) fun j _ => ?_
      · exact mul_nonneg (hq j) (abs_nonneg _)
      · exact mul_nonneg (mul_nonneg (hq j) (sq_nonneg _)) (abs_nonneg _)
      · have : (h j - m) ^ 2 = |h j - m| * |h j - m| := by rw [abs_mul_abs_self]; ring
        calc (q j * (r j - 1) * (h j - m)) ^ 2 = q j ^ 2 * (r j - 1) ^ 2 * (h j - m) ^ 2 := by ring
          _ = _ := by rw [this]; ring
    have e3 : ∑ j, q j * |h j - m| ≤ 2 * m := by
      calc ∑ j, q j * |h j - m| ≤ ∑ j, (q j * h j + q j * m) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (hq j)
            rw [abs_le]; constructor <;> linarith [hh j]
        _ = 2 * m := by rw [Finset.sum_add_distrib, ← hm, ← Finset.sum_mul, hq1]; ring
    rw [e1]
    exact e2.trans (mul_le_mul_of_nonneg_right e3 (Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq j) (sq_nonneg _)) (abs_nonneg _)))
  have h5 : (N - T * m) ^ 2 / (T * m) ≤ 2 * (∑ j, q j * (r j - 1) ^ 2 * |h j - m|) / T := by
    rw [div_le_div_iff₀ (mul_pos hT0 hm0) hT0]
    nlinarith [mul_le_mul_of_nonneg_right hcs hT0.le]
  linarith

lemma inv_T_le (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hr : ∀ j, 0 < r j) :
    1 / ∑ j, q j * r j ≤
      4 / 3 + 16 * (∑ j, q j * (r j)⁻¹) * (∑ j, q j * r j - 1) ^ 2 := by
  set T := ∑ j, q j * r j
  set W := ∑ j, q j * (r j)⁻¹
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (inv_nonneg.mpr (hr j).le)
  have hTW : 1 ≤ T * W := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset J) (r := q)
      (f := fun j => q j * r j) (g := fun j => q j * (r j)⁻¹)
      (fun j _ => mul_nonneg (hq j) (hr j).le) (fun j _ => mul_nonneg (hq j) (inv_nonneg.mpr (hr j).le))
      (fun j _ => by have := (hr j).ne'; field_simp)
    rwa [hq1, one_pow] at this
  have hT0 : 0 < T := by
    have h0 : 0 ≤ T := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (hr j).le
    rcases h0.eq_or_lt with h | h
    · rw [← h] at hTW; linarith
    · exact h
  rcases le_total (3 / 4) T with h | h
  · have : 1 / T ≤ 4 / 3 := by rw [div_le_iff₀ hT0]; linarith
    have : 0 ≤ 16 * W * (T - 1) ^ 2 := by positivity
    linarith
  · have h1 : 1 / T ≤ W := by rw [div_le_iff₀ hT0]; linarith
    have h2 : 1 ≤ 16 * (T - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hW0]

lemma amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]

/-- Error density in the perturbation bound; `y = (r - 1)/s` and `D = h - x`. -/
noncomputable def curvErr (s a y ρ D : ℝ) : ℝ :=
  8 / 3 * s ^ 2 * (a / 2 * y ^ 4 + D ^ 2 / (2 * a)) +
    16 * s ^ 4 * (D ^ 2 + (ρ⁻¹ ^ 6 + 2 * y ^ 12) / 3)

/-- **Pointwise perturbation bound.** -/
theorem posterior_perturb (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hr : ∀ j, 0 < r j)
    (hh : ∀ j, 0 ≤ h j) {m v s a x : ℝ} (hm : m = ∑ j, q j * h j) (hm0 : 0 < m) (hv : 0 < v)
    (hs : 0 < s) (ha : 0 < a) :
    ∑ j, q j * r j * phi (h j) m ≤ ∑ j, q j * r j * phi (h j) v +
      ∑ j, q j * curvErr s a ((r j - 1) / s) (r j) (h j - x) := by
  refine (defect_le hq hq1 hr hh hm hm0 hv).trans (add_le_add le_rfl ?_)
  set T := ∑ j, q j * r j
  set W := ∑ j, q j * (r j)⁻¹
  let y : J → ℝ := fun j => (r j - 1) / s
  have hy : ∀ j, r j - 1 = s * y j := fun j => by simp only [y]; field_simp
  set τ := ∑ j, q j * y j
  have hτ : T - 1 = s * τ := by
    rw [Finset.mul_sum, ← hq1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      have := hy j; rw [← mul_left_comm, ← this]; ring
  let D : J → ℝ := fun j => |h j - m|
  have hD0 : ∀ j, 0 ≤ D j := fun j => abs_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (inv_nonneg.mpr (hr j).le)
  have hX0 : 0 ≤ ∑ j, q j * (r j - 1) ^ 2 * |h j - m| := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hq j) (sq_nonneg _)) (abs_nonneg _)
  -- average of squared deviations from `m`
  have hDx : ∑ j, q j * D j ^ 2 ≤ ∑ j, q j * (h j - x) ^ 2 := by
    have e : ∑ j, q j * (h j - x) ^ 2 - ∑ j, q j * D j ^ 2 = (m - x) ^ 2 := by
      have e1 : ∀ j, q j * (h j - x) ^ 2 - q j * D j ^ 2 =
          2 * (m - x) * (q j * h j) + (x ^ 2 - m ^ 2) * q j := by
        intro j; simp only [D, sq_abs]; ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← hm, hq1]; ring
    nlinarith [sq_nonneg (m - x)]
  have hW6 : W ^ 6 ≤ ∑ j, q j * (r j)⁻¹ ^ 6 :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ q (fun j => (r j)⁻¹) (fun j _ => hq j) hq1
      (fun j _ => inv_nonneg.mpr (hr j).le) 6
  have hτ12 : τ ^ 12 ≤ ∑ j, q j * y j ^ 12 :=
    Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ q y (fun j _ => hq j) hq1 (by decide)
  have hX : ∑ j, q j * (r j - 1) ^ 2 * |h j - m| = s ^ 2 * ∑ j, q j * (y j ^ 2 * D j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hy j]; simp only [D]; ring
  have hX1 : ∑ j, q j * (y j ^ 2 * D j) ≤
      a / 2 * ∑ j, q j * y j ^ 4 + (∑ j, q j * D j ^ 2) / (2 * a) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : y j ^ 2 * D j ≤ a / 2 * y j ^ 4 + D j ^ 2 / (2 * a) := by
      have h2 : a / 2 * y j ^ 4 + D j ^ 2 / (2 * a) - y j ^ 2 * D j =
          (a * y j ^ 2 - D j) ^ 2 / (2 * a) := by field_simp; ring
      have h3 : 0 ≤ (a * y j ^ 2 - D j) ^ 2 / (2 * a) := by positivity
      linarith
    calc q j * (y j ^ 2 * D j) ≤ q j * (a / 2 * y j ^ 4 + D j ^ 2 / (2 * a)) :=
          mul_le_mul_of_nonneg_left h1 (hq j)
      _ = _ := by ring
  have hX2 : W * τ ^ 2 * ∑ j, q j * (y j ^ 2 * D j) ≤
      1 / 2 * (∑ j, q j * D j ^ 2 + (W ^ 6 + τ ^ 12 + ∑ j, q j * y j ^ 12) / 3) := by
    have h1 : ∀ j, W * τ ^ 2 * (y j ^ 2 * D j) ≤
        1 / 2 * (D j ^ 2 + (W ^ 6 + τ ^ 12 + y j ^ 12) / 3) := by
      intro j
      have h2 := amgm3 (sq_nonneg W) (by positivity : 0 ≤ τ ^ 4) (by positivity : 0 ≤ y j ^ 4)
      nlinarith [sq_nonneg (W * τ ^ 2 * y j ^ 2 - D j)]
    calc W * τ ^ 2 * ∑ j, q j * (y j ^ 2 * D j) = ∑ j, q j * (W * τ ^ 2 * (y j ^ 2 * D j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, q j * (1 / 2 * (D j ^ 2 + (W ^ 6 + τ ^ 12 + y j ^ 12) / 3)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hq j)
      _ = _ := by
          have : ∀ j, q j * (1 / 2 * (D j ^ 2 + (W ^ 6 + τ ^ 12 + y j ^ 12) / 3)) =
              1 / 2 * (q j * D j ^ 2) + 1 / 6 * (W ^ 6 + τ ^ 12) * q j + 1 / 6 * (q j * y j ^ 12) := by
            intro j; ring
          rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hq1]; ring
  have hcurv : ∑ j, q j * curvErr s a ((r j - 1) / s) (r j) (h j - x) =
      8 / 3 * s ^ 2 * (a / 2 * ∑ j, q j * y j ^ 4 + (∑ j, q j * (h j - x) ^ 2) / (2 * a)) +
        16 * s ^ 4 * (∑ j, q j * (h j - x) ^ 2 +
          (∑ j, q j * (r j)⁻¹ ^ 6 + 2 * ∑ j, q j * y j ^ 12) / 3) := by
    have : ∀ j, q j * curvErr s a ((r j - 1) / s) (r j) (h j - x) =
        (8 / 3 * s ^ 2 * (a / 2)) * (q j * y j ^ 4) +
        (8 / 3 * s ^ 2 / (2 * a) + 16 * s ^ 4) * (q j * (h j - x) ^ 2) +
        (16 * s ^ 4 / 3) * (q j * (r j)⁻¹ ^ 6) + (32 * s ^ 4 / 3) * (q j * y j ^ 12) := by
      intro j; simp only [curvErr, y]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hT := inv_T_le hq hq1 hr
  change 1 / T ≤ 4 / 3 + 16 * W * (T - 1) ^ 2 at hT
  set Y := ∑ j, q j * (y j ^ 2 * D j)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hq j) (mul_nonneg (sq_nonneg _) (hD0 j))
  rw [hcurv, hX]
  have h1 : 2 * (s ^ 2 * Y) / T ≤ 8 / 3 * s ^ 2 * Y + 32 * s ^ 4 * (W * τ ^ 2 * Y) := by
    have h2 : 2 * (s ^ 2 * Y) / T = 2 * (s ^ 2 * Y) * (1 / T) := by ring
    rw [h2, hτ] at *
    have h3 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 * (s ^ 2 * Y))
    refine h3.trans (le_of_eq ?_); ring
  have h2 : a / 2 * ∑ j, q j * y j ^ 4 + (∑ j, q j * D j ^ 2) / (2 * a) ≤
      a / 2 * ∑ j, q j * y j ^ 4 + (∑ j, q j * (h j - x) ^ 2) / (2 * a) := by gcongr
  have hs2 : 0 ≤ 8 / 3 * s ^ 2 := by positivity
  have hs4 : 0 ≤ 32 * s ^ 4 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (hX1.trans h2) hs2
  have h4 := mul_le_mul_of_nonneg_left hX2 hs4
  have h5 : 32 * s ^ 4 * (1 / 2 * (∑ j, q j * D j ^ 2 + (W ^ 6 + τ ^ 12 + ∑ j, q j * y j ^ 12) / 3)) ≤
      16 * s ^ 4 * (∑ j, q j * (h j - x) ^ 2 +
          (∑ j, q j * (r j)⁻¹ ^ 6 + 2 * ∑ j, q j * y j ^ 12) / 3) := by
    have : 0 ≤ 16 * s ^ 4 := by positivity
    have h6 : ∑ j, q j * D j ^ 2 + (W ^ 6 + τ ^ 12 + ∑ j, q j * y j ^ 12) / 3 ≤
        ∑ j, q j * (h j - x) ^ 2 + (∑ j, q j * (r j)⁻¹ ^ 6 + 2 * ∑ j, q j * y j ^ 12) / 3 := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h6 this]
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
