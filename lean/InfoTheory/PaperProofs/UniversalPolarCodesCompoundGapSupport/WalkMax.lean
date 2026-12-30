import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The maximum of a tilted random walk

For i.i.d. steps `ξ` with `E exp(θ (ξ + δ/2)) ≤ 1`, the expected maximum of
the walk `Z_j + j δ/2` is at most `1/θ`, uniformly in the horizon. The proof is
a one-line recursion (first-step analysis) in place of a maximal inequality:
for every level `w ≥ 0`, `E max(w, M_T) ≤ w + e^{-θ w}/θ`.

Consequently `E log₂ Σ_{j ≤ T} 2^{Z_j} ≤ 1/θ + log₂ (1/(1 - 2^{-δ/2}))`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace WalkMax

variable {α : Type*} [Fintype α] (μ : α → ℝ)

/-- Expectation over `T` i.i.d. samples of `μ`. -/
def Ex (T : ℕ) (f : (Fin T → α) → ℝ) : ℝ := ∑ w, (∏ i, μ (w i)) * f w

theorem Ex_zero (f : (Fin 0 → α) → ℝ) : Ex μ 0 f = f Fin.elim0 := by
  unfold Ex
  rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → α) fun w hw => absurd (Subsingleton.elim _ _) hw]
  simp

theorem Ex_succ (T : ℕ) (f : (Fin (T + 1) → α) → ℝ) :
    Ex μ (T + 1) f = ∑ a, μ a * Ex μ T fun w => f (Fin.cons a w) := by
  unfold Ex
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  ring

variable {μ}

theorem Ex_mono (hμ : ∀ a, 0 ≤ μ a) {T : ℕ} {f g : (Fin T → α) → ℝ} (h : ∀ w, f w ≤ g w) :
    Ex μ T f ≤ Ex μ T g :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w)
    (Finset.prod_nonneg fun i _ => hμ _)

theorem sum_weights (h1 : ∑ a, μ a = 1) (T : ℕ) : ∑ w : Fin T → α, ∏ i, μ (w i) = 1 := by
  classical
  rw [← Fintype.prod_sum fun (_ : Fin T) a => μ a]
  simp [h1]

theorem Ex_add_const (h1 : ∑ a, μ a = 1) {T : ℕ} (c : ℝ) (f : (Fin T → α) → ℝ) :
    Ex μ T (fun w => c + f w) = c + Ex μ T f := by
  unfold Ex
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights h1, one_mul]

/-- Time reversal. -/
theorem Ex_rev {T : ℕ} (f : (Fin T → α) → ℝ) :
    Ex μ T (fun w => f (w ∘ Fin.rev)) = Ex μ T f := by
  unfold Ex
  rw [← (Equiv.arrowCongr (Fin.revPerm (n := T)) (Equiv.refl α)).sum_comp
    fun w => (∏ i, μ (w i)) * f w]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : (Equiv.arrowCongr (Fin.revPerm (n := T)) (Equiv.refl α)) w = w ∘ Fin.rev := by
    funext i; rfl
  rw [h]
  congr 1
  exact (Equiv.prod_comp (Fin.revPerm (n := T)) fun i => μ (w i)).symm

/-- Maximum of the walk with steps `η`, over horizons `0, …, T`. -/
noncomputable def Mx (η : α → ℝ) : (T : ℕ) → (Fin T → α) → ℝ
  | 0, _ => 0
  | T + 1, w => max 0 (η (w 0) + Mx η T fun i => w i.succ)

theorem Mx_nonneg (η : α → ℝ) : ∀ (T : ℕ) (w : Fin T → α), 0 ≤ Mx η T w
  | 0, _ => le_rfl
  | _ + 1, _ => le_max_left _ _

/-- **First-step analysis.** -/
theorem Ex_max_le (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1) {η : α → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hmgf : ∑ a, μ a * Real.exp (θ * η a) ≤ 1) (T : ℕ) :
    ∀ w : ℝ, 0 ≤ w → Ex μ T (fun x => max w (Mx η T x)) ≤ w + Real.exp (-(θ * w)) / θ := by
  induction T with
  | zero =>
    intro w hw
    rw [Ex_zero]
    simp only [Mx, max_eq_left hw]
    linarith [div_nonneg (Real.exp_pos (-(θ * w))).le hθ.le]
  | succ T ih =>
    intro w hw
    rw [Ex_succ]
    have hstep : ∀ a, Ex μ T (fun x => max w (Mx η (T + 1) (Fin.cons a x))) ≤
        w + Real.exp (-(θ * w)) / θ * Real.exp (θ * η a) := by
      intro a
      have he : ∀ x : Fin T → α, max w (Mx η (T + 1) (Fin.cons a x)) =
          η a + max (w - η a) (Mx η T x) := by
        intro x
        simp only [Mx, Fin.cons_zero, Fin.cons_succ]
        rw [← max_assoc, max_eq_left hw, ← max_add_add_left]
        congr 1; ring
      simp_rw [he]
      rw [Ex_add_const h1]
      rcases le_total 0 (w - η a) with h | h
      · have := ih _ h
        have h2 : Real.exp (-(θ * (w - η a))) = Real.exp (-(θ * w)) * Real.exp (θ * η a) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2] at this
        rw [div_mul_eq_mul_div]
        linarith
      · have h3 : Ex μ T (fun x => max (w - η a) (Mx η T x)) ≤ Ex μ T fun x => max 0 (Mx η T x) :=
          Ex_mono hμ fun x => max_le_max_right _ h
        have h4 := ih 0 le_rfl
        rw [mul_zero, neg_zero, Real.exp_zero, zero_add] at h4
        have h5 : 1 + θ * (η a - w) ≤ Real.exp (-(θ * w)) * Real.exp (θ * η a) := by
          rw [← Real.exp_add]
          have := Real.add_one_le_exp (-(θ * w) + θ * η a)
          linarith
        have h6 : 1 / θ + (η a - w) ≤ Real.exp (-(θ * w)) / θ * Real.exp (θ * η a) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne']
          linarith
        linarith
    calc ∑ a, μ a * Ex μ T (fun x => max w (Mx η (T + 1) (Fin.cons a x)))
        ≤ ∑ a, μ a * (w + Real.exp (-(θ * w)) / θ * Real.exp (θ * η a)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hμ a)
      _ = w * ∑ a, μ a + Real.exp (-(θ * w)) / θ * ∑ a, μ a * Real.exp (θ * η a) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ w + Real.exp (-(θ * w)) / θ := by
          rw [h1, mul_one]
          have := mul_le_mul_of_nonneg_left hmgf
            (div_nonneg (Real.exp_pos (-(θ * w))).le hθ.le)
          linarith

/-- `Σ_{j ≤ T} Π_{i < j} a(w_i)`. -/
noncomputable def LS (a : α → ℝ) (T : ℕ) (w : Fin T → α) : ℝ :=
  ∑ j ∈ Finset.range (T + 1), ∏ i : Fin T, if i.val < j then a (w i) else 1

theorem LS_succ (a : α → ℝ) (T : ℕ) (w : Fin (T + 1) → α) :
    LS a (T + 1) w = 1 + a (w 0) * LS a T fun i => w i.succ := by
  unfold LS
  rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_succ]
    simp

theorem LS_ge_one {a : α → ℝ} (ha : ∀ x, 0 ≤ a x) : ∀ (T : ℕ) (w : Fin T → α), 1 ≤ LS a T w
  | 0, w => by simp [LS]
  | T + 1, w => by
    rw [LS_succ]
    have := mul_nonneg (ha (w 0)) (zero_le_one.trans (LS_ge_one ha T fun i => w i.succ))
    linarith

/-- The exponential sum is at most `2^{max} / (1 - 2^{-δ/2})`. -/
theorem LS_le {ξ : α → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (T : ℕ) (w : Fin T → α), LS (fun x => (2 : ℝ) ^ ξ x) T w ≤
      (2 : ℝ) ^ Mx (fun x => ξ x + δ / 2) T w * (1 / (1 - (2 : ℝ) ^ (-(δ / 2))))
  | 0, w => by
    have h : (2 : ℝ) ^ (-(δ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h0 : (0 : ℝ) < 2 ^ (-(δ / 2)) := by positivity
    simp only [LS, Mx, Real.rpow_zero, one_mul]
    rw [le_div_iff₀ (by linarith)]
    simp; positivity
  | T + 1, w => by
    have h : (2 : ℝ) ^ (-(δ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    set g := (2 : ℝ) ^ (-(δ / 2)) with hg
    have hG : 1 / (1 - g) = 1 + g * (1 / (1 - g)) := by
      have : 1 - g ≠ 0 := by linarith
      field_simp; ring
    have hG0 : 0 < 1 / (1 - g) := one_div_pos.2 (by linarith)
    have hg0 : 0 < g := by positivity
    rw [LS_succ]
    set M' := Mx (fun x => ξ x + δ / 2) T fun i => w i.succ with hM'
    set M := Mx (fun x => ξ x + δ / 2) (T + 1) w with hM
    have hMd : M = max 0 (ξ (w 0) + δ / 2 + M') := rfl
    have ih := LS_le (ξ := ξ) hδ T fun i => w i.succ
    rw [← hg, ← hM'] at ih
    have h1 : (1 : ℝ) ≤ 2 ^ M := Real.one_le_rpow one_le_two (Mx_nonneg _ _ _)
    have h2 : (2 : ℝ) ^ ξ (w 0) * 2 ^ M' ≤ 2 ^ M * g := by
      rw [hg, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := le_max_right 0 (ξ (w 0) + δ / 2 + M')
      rw [← hMd] at this
      linarith
    calc 1 + (2 : ℝ) ^ ξ (w 0) * LS (fun x => (2 : ℝ) ^ ξ x) T (fun i => w i.succ)
        ≤ 1 + 2 ^ ξ (w 0) * (2 ^ M' * (1 / (1 - g))) := by
          linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 2 ^ ξ (w 0))]
      _ = 1 + (2 ^ ξ (w 0) * 2 ^ M') * (1 / (1 - g)) := by ring
      _ ≤ 2 ^ M + (2 ^ M * g) * (1 / (1 - g)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_right h2 hG0.le)
      _ = 2 ^ M * (1 / (1 - g)) := by rw [mul_assoc, ← mul_one_add, ← hG]

/-- `log₂ (1/(1 - 2^{-δ/2})) ≤ 3/δ` for `0 < δ < 1`. -/
theorem geometric_log_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(δ / 2)))) ≤ 3 / δ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set y := δ * Real.log 2 / 2 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 0.35 := by rw [hy]; nlinarith
  have he : (2 : ℝ) ^ (-(δ / 2)) = Real.exp (-y) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; rw [hy]; ring
  -- `1 - e^{-y} ≥ y (1 - y)`, hence `≥ δ/5`
  have h2 : δ / 5 ≤ 1 - Real.exp (-y) := by
    have h3 := Real.add_one_le_exp y
    have h4 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (-y) * (y + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-y)).le
      rwa [h4] at this
    have h6 : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h7 : δ / 5 ≤ 1 - 1 / (1 + y) := by
      have : 1 - 1 / (1 + y) = y / (1 + y) := by field_simp; ring
      rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]
      have h8 : 0.6931 * δ / 2 ≤ y := by rw [hy]; nlinarith
      nlinarith
    linarith
  rw [he, Real.logb, div_le_div_iff₀ hl h0]
  have hu : 1 / (1 - Real.exp (-y)) ≤ 5 / δ := by
    rw [div_le_div_iff₀ (by linarith [div_pos h0 (by norm_num : (0 : ℝ) < 5)]) h0]; linarith
  have h9 : Real.log (1 / (1 - Real.exp (-y))) ≤ Real.log (5 / δ) :=
    Real.log_le_log (one_div_pos.2 (by linarith [div_pos h0 (by norm_num : (0 : ℝ) < 5)])) hu
  -- `ln u ≤ u / e`
  have h10 : Real.log (5 / δ) ≤ 5 / δ / Real.exp 1 := by
    have hp : 0 < 5 / δ / Real.exp 1 := by positivity
    have := Real.log_le_sub_one_of_pos hp
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at this
    linarith
  have h11 := Real.exp_one_gt_d9
  have h12 : 5 / δ / Real.exp 1 * δ = 5 / Real.exp 1 := by field_simp
  have h13 : 5 / Real.exp 1 ≤ 3 * Real.log 2 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
  calc _ ≤ 5 / δ / Real.exp 1 * δ := mul_le_mul_of_nonneg_right (h9.trans h10) h0.le
    _ ≤ _ := by rw [h12]; exact h13

/-- **Tilted-walk bound.** -/
theorem Ex_logb_LS_le (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1) {ξ : α → ℝ} {θ δ : ℝ} (hθ : 0 < θ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hmgf : ∑ a, μ a * Real.exp (θ * (ξ a + δ / 2)) ≤ 1) (T : ℕ) :
    Ex μ T (fun w => Real.logb 2 (LS (fun x => (2 : ℝ) ^ ξ x) T w)) ≤ 1 / θ + 3 / δ := by
  have hg : (2 : ℝ) ^ (-(δ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hG0 : 0 < 1 / (1 - (2 : ℝ) ^ (-(δ / 2))) := one_div_pos.2 (by linarith)
  have hpt : ∀ w : Fin T → α, Real.logb 2 (LS (fun x => (2 : ℝ) ^ ξ x) T w) ≤
      3 / δ + max 0 (Mx (fun x => ξ x + δ / 2) T w) := by
    intro w
    have hpos := zero_lt_one.trans_le (LS_ge_one (a := fun x => (2 : ℝ) ^ ξ x)
      (fun x => by positivity) T w)
    calc _ ≤ Real.logb 2 ((2 : ℝ) ^ Mx (fun x => ξ x + δ / 2) T w *
          (1 / (1 - (2 : ℝ) ^ (-(δ / 2))))) :=
          Real.logb_le_logb_of_le one_lt_two hpos (LS_le hδ T w)
      _ = Mx (fun x => ξ x + δ / 2) T w + Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(δ / 2)))) := by
          rw [Real.logb_mul (by positivity) hG0.ne', Real.logb_rpow two_pos (by norm_num)]
      _ ≤ _ := by
          rw [max_eq_right (Mx_nonneg _ _ _)]
          linarith [geometric_log_le hδ hδ1]
  refine (Ex_mono hμ hpt).trans ?_
  rw [Ex_add_const h1]
  have := Ex_max_le hμ h1 hθ hmgf T 0 le_rfl
  rw [mul_zero, neg_zero, Real.exp_zero, zero_add] at this
  linarith

end WalkMax
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
