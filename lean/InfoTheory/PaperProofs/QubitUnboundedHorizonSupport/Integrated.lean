import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Pointwise

/-!
# The integrated log-determinant bound

Pointwise AM–GM reduces the walk majorant to `Q(t) + Σ_x f_x(t)² α_x`, where `α_x` collects
closed-walk sums through `x`. Integrating with `∫ f_x f_y ≤ W(d_x,d_y)` and `∫ f_x² ≤ d_x`
and passing to the limit in the log-determinant identity bounds the entropy gap
`S(B) - S(A)` in nats (Lemma 3 before the cube-specific walk estimates).
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix Filter MeasureTheory

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitLogDet QubitEdgePenalty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed walks of length three through `x` (two placements). -/
def walk3a (j : ι → ι → ℝ) (x : ι) : ℝ := ∑ y, ∑ w, j x y * j y w * j w x
def walk3b (j : ι → ι → ℝ) (y : ι) : ℝ := ∑ x, ∑ w, j x y * j y w * j w x
/-- Closed walks of length four through `x` (two placements). -/
def walk4a (j : ι → ι → ℝ) (x : ι) : ℝ := ∑ v, ∑ w, ∑ y, j x y * j y w * j w v * j v x
def walk4b (j : ι → ι → ℝ) (v : ι) : ℝ := ∑ x, ∑ w, ∑ y, j x y * j y w * j w v * j v x
/-- Five-step closed walks with one kernel step (two placements). -/
def walk5a (j : ι → ι → ℝ) (v : ι) : ℝ :=
  ∑ x, ∑ u, ∑ w, ∑ y, j x y * j y w * j w v * j v u * ((if u = x then 1 else 0) + j u x)
def walk5b (j : ι → ι → ℝ) (w : ι) : ℝ :=
  ∑ x, ∑ u, ∑ v, ∑ y, j x y * j y w * j w v * j v u * ((if u = x then 1 else 0) + j u x)

/-- The vertex weight multiplying `f_x²`. -/
noncomputable def vertexWeight (j : ι → ι → ℝ) (κ : ℝ) (x : ι) : ℝ :=
  (walk3a j x + walk3b j x) / 3 + (walk4a j x + walk4b j x) / 8 +
    κ * (walk5a j x + walk5b j x) / 8

private theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    a * b * c ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b), mul_nonneg ha hb, mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)]

variable {d : ι → ℝ} {j : ι → ι → ℝ} {c : ι → ι → ℂ} {κ : ℝ} {MA MB : Matrix ι ι ℂ}
  {Kinv : ι → ι → ℂ}

/-- The quadratic part of the majorant. -/
noncomputable def quadPart (d : ι → ℝ) (j : ι → ι → ℝ) (c : ι → ι → ℂ) (t : ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, factor (d x) t * factor (d y) t * (j x y ^ 2 * (1 - ‖c x y‖ ^ 2))

theorem walkBound_le_reduced (H : TwoMatrixData d j c κ MA MB Kinv) (hκ : 0 ≤ κ) {t : ℝ}
    (ht : 0 ≤ t) :
    walkBound d j c κ t ≤
      quadPart d j c t + ∑ x, factor (d x) t ^ 2 * vertexWeight j κ x := by
  set f := fun x => factor (d x) t with hf
  have hf0 (x : ι) : 0 ≤ f x := (factor_pos (H.hd x) ht).le
  have hf1 (x : ι) : f x ≤ 1 := factor_le_one (H.hd x) ht
  have hj := H.hj
  have hkc (u x : ι) : 0 ≤ (if u = x then (1 : ℝ) else 0) + j u x := by
    have := hj u x; split_ifs <;> linarith
  -- three-cycles
  have h3 : (∑ x, ∑ y, ∑ w, f x * f y * f w * (j x y * j y w * j w x)) ≤
      (1 / 2) * ∑ x, f x ^ 2 * walk3a j x + (1 / 2) * ∑ y, f y ^ 2 * walk3b j y := by
    have e1 : ∑ x, f x ^ 2 * walk3a j x = ∑ x, ∑ y, ∑ w, f x ^ 2 * (j x y * j y w * j w x) := by
      simp only [walk3a, Finset.mul_sum]
    have e2 : ∑ y, f y ^ 2 * walk3b j y = ∑ x, ∑ y, ∑ w, f y ^ 2 * (j x y * j y w * j w x) := by
      rw [Finset.sum_comm (f := fun x y => ∑ w, f y ^ 2 * (j x y * j y w * j w x))]
      simp only [walk3b, Finset.mul_sum]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hJ : 0 ≤ j x y * j y w * j w x := by have := hj x y; have := hj y w; have := hj w x; positivity
    have := mul_le_mul_of_nonneg_right (amgm3 (hf0 x) (hf0 y) (hf0 w) (hf1 w)) hJ
    linarith
  -- four-cycles
  have h4 : (∑ x, ∑ v, ∑ w, ∑ y, f x * f y * f w * f v * (j x y * j y w * j w v * j v x)) ≤
      (1 / 2) * ∑ x, f x ^ 2 * walk4a j x + (1 / 2) * ∑ v, f v ^ 2 * walk4b j v := by
    have e1 : ∑ x, f x ^ 2 * walk4a j x =
        ∑ x, ∑ v, ∑ w, ∑ y, f x ^ 2 * (j x y * j y w * j w v * j v x) := by
      simp only [walk4a, Finset.mul_sum]
    have e2 : ∑ v, f v ^ 2 * walk4b j v =
        ∑ x, ∑ v, ∑ w, ∑ y, f v ^ 2 * (j x y * j y w * j w v * j v x) := by
      rw [Finset.sum_comm (f := fun x v => ∑ w, ∑ y, f v ^ 2 * (j x y * j y w * j w v * j v x))]
      simp only [walk4b, Finset.mul_sum]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hJ : 0 ≤ j x y * j y w * j w v * j v x := by
      have := hj x y; have := hj y w; have := hj w v; have := hj v x; positivity
    have hyw : f y * f w ≤ 1 := mul_le_one₀ (hf1 y) (hf0 w) (hf1 w)
    have := mul_le_mul_of_nonneg_right
      (amgm3 (hf0 x) (hf0 v) (mul_nonneg (hf0 y) (hf0 w)) hyw) hJ
    have e : f x * f y * f w * f v = f x * f v * (f y * f w) := by ring
    rw [e]; linarith
  -- five-step walks
  have h5 : (∑ x, ∑ u, ∑ v, ∑ w, ∑ y, f y * f w * f v *
      (j x y * j y w * j w v * j v u * ((if u = x then 1 else 0) + j u x))) ≤
      (1 / 2) * ∑ v, f v ^ 2 * walk5a j v + (1 / 2) * ∑ w, f w ^ 2 * walk5b j w := by
    set G : ι → ι → ι → ι → ι → ℝ := fun x u v w y =>
      j x y * j y w * j w v * j v u * ((if u = x then 1 else 0) + j u x) with hG
    have e1 : ∑ v, f v ^ 2 * walk5a j v = ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, f v ^ 2 * G x u v w y := by
      have s1 : ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, f v ^ 2 * G x u v w y =
          ∑ x, ∑ v, ∑ u, ∑ w, ∑ y, f v ^ 2 * G x u v w y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [s1, Finset.sum_comm]
      simp only [walk5a, Finset.mul_sum, hG]
    have e2 : ∑ w, f w ^ 2 * walk5b j w = ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, f w ^ 2 * G x u v w y := by
      have s1 : ∑ x, ∑ u, ∑ v, ∑ w, ∑ y, f w ^ 2 * G x u v w y =
          ∑ x, ∑ u, ∑ w, ∑ v, ∑ y, f w ^ 2 * G x u v w y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      have s2 : ∑ x, ∑ u, ∑ w, ∑ v, ∑ y, f w ^ 2 * G x u v w y =
          ∑ x, ∑ w, ∑ u, ∑ v, ∑ y, f w ^ 2 * G x u v w y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [s1, s2, Finset.sum_comm]
      simp only [walk5b, Finset.mul_sum, hG]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hJ : 0 ≤ G x u v w y := by
      have := hj x y; have := hj y w; have := hj w v; have := hj v u; have := hkc u x
      simp only [hG]; positivity
    have := mul_le_mul_of_nonneg_right (amgm3 (hf0 v) (hf0 w) (hf0 y) (hf1 y)) hJ
    have e : f y * f w * f v = f v * f w * f y := by ring
    simp only [hG] at this ⊢
    rw [e]; linarith
  have hsplit : ∑ x, f x ^ 2 * vertexWeight j κ x =
      (1 / 3) * (∑ x, f x ^ 2 * walk3a j x + ∑ y, f y ^ 2 * walk3b j y) +
      (1 / 8) * (∑ x, f x ^ 2 * walk4a j x + ∑ v, f v ^ 2 * walk4b j v) +
      (κ / 8) * (∑ v, f v ^ 2 * walk5a j v + ∑ w, f w ^ 2 * walk5b j w) := by
    simp only [vertexWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp only [walkBound, quadPart]
  rw [hsplit]
  nlinarith [h3, h4, h5, hκ]

end InfoTheory.PaperProofs.QubitUnboundedHorizon
