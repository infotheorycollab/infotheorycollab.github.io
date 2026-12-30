import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-!
# Trace expansions of diagonally scaled matrices

For `X_{xy} = a_x a_y J_{xy}` the traces of `X²`, `X³`, `X⁴` and `X⁴ Y` are sums over
closed walks. Their absolute values are bounded by the corresponding walk sums of an
entrywise majorant of `J`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `X_{xy} = a_x a_y J_{xy}`. -/
def scaled (a : ι → ℝ) (J : ι → ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y => ((a x * a y : ℝ) : ℂ) * J x y

theorem trace_sq (X : Matrix ι ι ℂ) : (X ^ 2).trace = ∑ x, ∑ y, X x y * X y x := by
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem trace_cube (X : Matrix ι ι ℂ) :
    (X ^ 3).trace = ∑ x, ∑ y, ∑ w, X x y * X y w * X w x := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]

theorem trace_four (X : Matrix ι ι ℂ) :
    (X ^ 4).trace = ∑ x, ∑ v, ∑ w, ∑ y, X x y * X y w * X w v * X v x := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Finset.sum_mul]

theorem trace_four_mul (X Y : Matrix ι ι ℂ) :
    (X ^ 4 * Y).trace =
      ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, X x y * X y w * X w v * X v u * Y u x := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Finset.sum_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_scaled_entry {a : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (J : ι → ι → ℂ) (x y : ι) :
    ‖scaled a J x y‖ = a x * a y * ‖J x y‖ := by
  simp [scaled, norm_mul, Complex.norm_real, abs_of_nonneg (ha x), abs_of_nonneg (ha y)]

theorem abs_trace_cube_le {a : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (J : ι → ι → ℂ) (j : ι → ι → ℝ)
    (hJ : ∀ x y, ‖J x y‖ ≤ j x y) :
    |((scaled a J) ^ 3).trace.re| ≤
      ∑ x, ∑ y, ∑ w, (a x ^ 2 * a y ^ 2 * a w ^ 2) * (j x y * j y w * j w x) := by
  rw [trace_cube]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_mul, norm_mul, norm_scaled_entry ha, norm_scaled_entry ha, norm_scaled_entry ha]
  have h1 := hJ x y; have h2 := hJ y w; have h3 := hJ w x
  have n1 := norm_nonneg (J x y); have n2 := norm_nonneg (J y w); have n3 := norm_nonneg (J w x)
  have hax := ha x; have hay := ha y; have haw := ha w
  have e : a x * a y * ‖J x y‖ * (a y * a w * ‖J y w‖) * (a w * a x * ‖J w x‖) =
      (a x ^ 2 * a y ^ 2 * a w ^ 2) * (‖J x y‖ * ‖J y w‖ * ‖J w x‖) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (mul_le_mul h1 h2 n2 (n1.trans h1)) h3 n3
    (mul_nonneg (n1.trans h1) (n2.trans h2))

theorem trace_four_re_le {a : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (J : ι → ι → ℂ) (j : ι → ι → ℝ)
    (hJ : ∀ x y, ‖J x y‖ ≤ j x y) :
    ((scaled a J) ^ 4).trace.re ≤
      ∑ x, ∑ v, ∑ w, ∑ y, (a x ^ 2 * a y ^ 2 * a w ^ 2 * a v ^ 2) *
        (j x y * j y w * j w v * j v x) := by
  rw [trace_four]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_scaled_entry ha, norm_scaled_entry ha,
    norm_scaled_entry ha, norm_scaled_entry ha]
  have h1 := hJ x y; have h2 := hJ y w; have h3 := hJ w v; have h4 := hJ v x
  have n1 := norm_nonneg (J x y); have n2 := norm_nonneg (J y w)
  have n3 := norm_nonneg (J w v); have n4 := norm_nonneg (J v x)
  have hax := ha x; have hay := ha y; have haw := ha w; have hav := ha v
  have e : a x * a y * ‖J x y‖ * (a y * a w * ‖J y w‖) * (a w * a v * ‖J w v‖) *
      (a v * a x * ‖J v x‖) = (a x ^ 2 * a y ^ 2 * a w ^ 2 * a v ^ 2) *
        (‖J x y‖ * ‖J y w‖ * ‖J w v‖ * ‖J v x‖) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p12 := mul_le_mul h1 h2 n2 (n1.trans h1)
  have p123 := mul_le_mul p12 h3 n3 (mul_nonneg (n1.trans h1) (n2.trans h2))
  exact mul_le_mul p123 h4 n4
    (mul_nonneg (mul_nonneg (n1.trans h1) (n2.trans h2)) (n3.trans h3))

/-- The resolvent-weighted fourth trace against `Y_{ux} = b_u b_x L_{ux}` with
`a_u b_u = 1`. Only the three interior weights survive. -/
theorem trace_four_mul_re_le {a b : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (hab : ∀ x, a x * b x = 1)
    (J L : ι → ι → ℂ) (j l : ι → ι → ℝ)
    (hJ : ∀ x y, ‖J x y‖ ≤ j x y) (hL : ∀ x y, ‖L x y‖ ≤ l x y) :
    ((scaled a J) ^ 4 * scaled b L).trace.re ≤
      ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, (a y ^ 2 * a w ^ 2 * a v ^ 2) *
        (j x y * j y w * j w v * j v u * l u x) := by
  rw [trace_four_mul]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hb (x : ι) : 0 ≤ b x := by
    rcases (ha x).eq_or_lt with h | h
    · have := hab x; rw [← h, zero_mul] at this; exact absurd this zero_ne_one
    · exact (pos_of_mul_pos_right (by rw [hab x]; exact one_pos) h.le).le
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_scaled_entry ha, norm_scaled_entry ha,
    norm_scaled_entry ha, norm_scaled_entry ha, norm_scaled_entry hb]
  have h1 := hJ x y; have h2 := hJ y w; have h3 := hJ w v; have h4 := hJ v u; have h5 := hL u x
  have n1 := norm_nonneg (J x y); have n2 := norm_nonneg (J y w)
  have n3 := norm_nonneg (J w v); have n4 := norm_nonneg (J v u); have n5 := norm_nonneg (L u x)
  have hay := ha y; have haw := ha w; have hav := ha v
  have e : a x * a y * ‖J x y‖ * (a y * a w * ‖J y w‖) * (a w * a v * ‖J w v‖) *
      (a v * a u * ‖J v u‖) * (b u * b x * ‖L u x‖) =
      (a x * b x) * (a u * b u) * ((a y ^ 2 * a w ^ 2 * a v ^ 2) *
        (‖J x y‖ * ‖J y w‖ * ‖J w v‖ * ‖J v u‖ * ‖L u x‖)) := by ring
  rw [e, hab, hab, one_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have q1 := n1.trans h1; have q2 := n2.trans h2; have q3 := n3.trans h3; have q4 := n4.trans h4
  have p12 := mul_le_mul h1 h2 n2 q1
  have p123 := mul_le_mul p12 h3 n3 (mul_nonneg q1 q2)
  have p1234 := mul_le_mul p123 h4 n4 (mul_nonneg (mul_nonneg q1 q2) q3)
  exact mul_le_mul p1234 h5 n5 (mul_nonneg (mul_nonneg (mul_nonneg q1 q2) q3) q4)

/-- The real part of the square trace. -/
theorem trace_sq_scaled_re (a : ι → ℝ) (J : ι → ι → ℂ) :
    ((scaled a J) ^ 2).trace.re =
      ∑ x, ∑ y, (a x ^ 2 * a y ^ 2) * (J x y * J y x).re := by
  rw [trace_sq, Complex.re_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro y _
  simp only [scaled, Matrix.of_apply]
  have e : ((a x * a y : ℝ) : ℂ) * J x y * (((a y * a x : ℝ) : ℂ) * J y x) =
      ((a x ^ 2 * a y ^ 2 : ℝ) : ℂ) * (J x y * J y x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]

end InfoTheory.PaperProofs.QubitUnboundedHorizon
