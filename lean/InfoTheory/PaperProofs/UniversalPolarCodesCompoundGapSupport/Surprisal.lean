import InfoTheory.Known.Entropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BinaryChannel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 1: the universal binary-surprisal log-MGF

For a binary-input channel `W` with uniform input `X`, output `Y` and
posterior surprisal `T = -log₂ P(X | Y)`, with `H = E[T] = H(X | Y)`:

1. `P(T > u) ≤ 2^{-u}` and `P(|T - H| > u) ≤ 2^{-u}` for `u ≥ 1`;
2. `ln E[exp(θ (T - H))] ≤ 6 θ²` for `|θ| ≤ (ln 2)/4`.

The second part uses `e^z ≤ 1 + z + (z²/2) e^{|z|}` and the pointwise bound
`(1 + s)² 2^{-3s/4} ≤ 4.9` for `s ≥ 0`.
-/

open scoped BigOperators
open Real

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent

/-! ## Two exponential inequalities -/

theorem exp_le_quadratic_mul_exp_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    exp z ≤ 1 + z + z ^ 2 / 2 * exp z := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1; norm_num
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 * exp x - exp x)
      (1 + (x * exp x + x ^ 2 / 2 * exp x) - exp x) x := fun x =>
    (((hasDerivAt_id' x).const_add 1).add ((h1 x).mul (Real.hasDerivAt_exp x))).sub
      (Real.hasDerivAt_exp x)
  have hnn : ∀ x : ℝ, 0 ≤ 1 + (x * exp x + x ^ 2 / 2 * exp x) - exp x := by
    intro x
    have h := Real.add_one_le_exp (-x)
    have hmul : exp x * (1 - x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h (exp_pos x).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      linarith
    nlinarith [exp_pos x, sq_nonneg x]
  have hmono := monotone_of_hasDerivAt_nonneg hd hnn hz
  simp only [Real.exp_zero] at hmono
  norm_num at hmono
  linarith

theorem exp_le_quadratic_of_nonpos {z : ℝ} (hz : z ≤ 0) : exp z ≤ 1 + z + z ^ 2 / 2 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1; norm_num
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 - exp x)
      (1 + x - exp x) x := fun x =>
    (((hasDerivAt_id' x).const_add 1).add (h1 x)).sub (Real.hasDerivAt_exp x)
  have hnp : ∀ x : ℝ, 1 + x - exp x ≤ 0 := fun x => by linarith [Real.add_one_le_exp x]
  have hanti := antitone_of_hasDerivAt_nonpos hd hnp hz
  simp only [Real.exp_zero] at hanti
  norm_num at hanti
  linarith

/-- `e^z ≤ 1 + z + (z²/2) e^{|z|}` for every real `z`. -/
theorem exp_le_taylor_two (z : ℝ) : exp z ≤ 1 + z + z ^ 2 / 2 * exp |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; exact exp_le_quadratic_mul_exp_of_nonneg hz
  · have h1 : (1 : ℝ) ≤ exp |z| := Real.one_le_exp (abs_nonneg z)
    have h2 : 0 ≤ z ^ 2 / 2 := by positivity
    have := exp_le_quadratic_of_nonpos hz
    nlinarith

/-- `(1 + s)² ≤ 4.9 · 2^{3s/4}` for `s ≥ 0`, in the form used below. -/
theorem sq_succ_le_exp (s : ℝ) (hs : 0 ≤ s) :
    (s + 1) ^ 2 ≤ 49 / 10 * exp (3 / 4 * Real.log 2 * s) := by
  have hlog : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  set x := 3 / 4 * Real.log 2 * s with hx
  have hx0 : 0 ≤ x := by positivity
  have hxs : s / 2 ≤ x := by rw [hx]; nlinarith
  have hexp := Real.sum_le_exp_of_nonneg hx0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
  norm_num at hexp
  have hpoly : 1 + s / 2 + (s / 2) ^ 2 / 2 + (s / 2) ^ 3 / 6 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have h2 : (s / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hxs 2
    have h3 : (s / 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxs 3
    linarith
  have hcubic : (s + 1) ^ 2 ≤ 49 / 10 * (1 + s / 2 + (s / 2) ^ 2 / 2 + (s / 2) ^ 3 / 6) := by
    nlinarith [sq_nonneg (s - 8 / 5), mul_nonneg hs (sq_nonneg (s - 8 / 5)), sq_nonneg s,
      mul_nonneg hs (sq_nonneg s)]
  have : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by linarith
  nlinarith

/-! ## Surprisal of a binary-input channel -/

variable {Y : Type*} [Fintype Y]

/-- Posterior probability of the input `x` given `y`, for a uniform input. -/
noncomputable def posterior (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) : ℝ :=
  W.trans x y / (W.trans 0 y + W.trans 1 y)

/-- Posterior surprisal `T = -log₂ P(X = x | Y = y)` in bits. -/
noncomputable def surprisal (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) : ℝ :=
  -log2 (posterior W x y)

/-- Expectation under uniform input and output law `W(· | x)`. -/
noncomputable def uniformExpect (W : DMC (ZMod 2) Y) (f : ZMod 2 → Y → ℝ) : ℝ :=
  ∑ x : ZMod 2, ∑ y : Y, (1 / 2) * W.trans x y * f x y

/-- `H(X | Y) = E[T]`. -/
noncomputable def surprisalMean (W : DMC (ZMod 2) Y) : ℝ := uniformExpect W (surprisal W)

theorem uniformExpect_mono (W : DMC (ZMod 2) Y) {f g : ZMod 2 → Y → ℝ}
    (h : ∀ x y, 0 < W.trans x y → f x y ≤ g x y) : uniformExpect W f ≤ uniformExpect W g := by
  unfold uniformExpect
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rcases (W.nonneg x y).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (h x y hpos) (by positivity)

theorem uniformExpect_const (W : DMC (ZMod 2) Y) (c : ℝ) :
    uniformExpect W (fun _ _ => c) = c := by
  unfold uniformExpect
  have h : ∀ x : ZMod 2, ∑ y : Y, 1 / 2 * W.trans x y * c = 1 / 2 * c := fun x => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, W.sum_one]; ring
  simp_rw [h]
  rw [zmodTwo_sum]; ring

theorem uniformExpect_add (W : DMC (ZMod 2) Y) (f g : ZMod 2 → Y → ℝ) :
    uniformExpect W (fun x y => f x y + g x y) = uniformExpect W f + uniformExpect W g := by
  unfold uniformExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem uniformExpect_mul_const (W : DMC (ZMod 2) Y) (c : ℝ) (f : ZMod 2 → Y → ℝ) :
    uniformExpect W (fun x y => c * f x y) = c * uniformExpect W f := by
  unfold uniformExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem posterior_nonneg (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) : 0 ≤ posterior W x y :=
  div_nonneg (W.nonneg x y) (add_nonneg (W.nonneg 0 y) (W.nonneg 1 y))

theorem trans_le_mass (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) :
    W.trans x y ≤ W.trans 0 y + W.trans 1 y := by
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl
  · linarith [W.nonneg 1 y]
  · linarith [W.nonneg 0 y]

theorem posterior_le_one (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) : posterior W x y ≤ 1 := by
  unfold posterior
  rcases (add_nonneg (W.nonneg 0 y) (W.nonneg 1 y)).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · exact (div_le_one h).mpr (trans_le_mass W x y)

/-- `W(y | x) = (W(y|0) + W(y|1)) · P(x | y)`. -/
theorem trans_eq_mass_mul_posterior (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) :
    W.trans x y = (W.trans 0 y + W.trans 1 y) * posterior W x y := by
  unfold posterior
  rcases (add_nonneg (W.nonneg 0 y) (W.nonneg 1 y)).eq_or_lt with h | h
  · have := trans_le_mass W x y
    rw [← h] at this ⊢
    simp only [zero_mul]
    exact le_antisymm this (W.nonneg x y)
  · field_simp

theorem posterior_sum (W : DMC (ZMod 2) Y) (y : Y) (h : 0 < W.trans 0 y + W.trans 1 y) :
    posterior W 0 y + posterior W 1 y = 1 := by
  unfold posterior
  field_simp

theorem surprisal_nonneg (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) : 0 ≤ surprisal W x y := by
  unfold surprisal log2
  have h := Real.log_nonpos (posterior_nonneg W x y) (posterior_le_one W x y)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : Real.log (posterior W x y) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h h2.le
  linarith

/-- On the support, `P(x | y) = 2^{-T}`, written with `exp`. -/
theorem posterior_eq_exp (W : DMC (ZMod 2) Y) (x : ZMod 2) (y : Y) (h : 0 < W.trans x y) :
    posterior W x y = exp (-(Real.log 2 * surprisal W x y)) := by
  have hp : 0 < posterior W x y :=
    div_pos h (lt_of_lt_of_le h (trans_le_mass W x y))
  unfold surprisal log2
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show -(Real.log 2 * -(Real.log (posterior W x y) / Real.log 2)) =
    Real.log (posterior W x y) by field_simp, Real.exp_log hp]

theorem uniformExpect_swap (W : DMC (ZMod 2) Y) (f : ZMod 2 → Y → ℝ) :
    uniformExpect W f = ∑ y : Y, ∑ x : ZMod 2, (1 / 2) * W.trans x y * f x y := by
  unfold uniformExpect; exact Finset.sum_comm

theorem sum_mass (W : DMC (ZMod 2) Y) : ∑ y : Y, (W.trans 0 y + W.trans 1 y) = 2 := by
  rw [Finset.sum_add_distrib, W.sum_one, W.sum_one]; norm_num

/-- A per-output bound summed with the output masses. -/
theorem uniformExpect_le_of_cell (W : DMC (ZMod 2) Y) (f : ZMod 2 → Y → ℝ) (c : ℝ)
    (h : ∀ y, ∑ x : ZMod 2, (1 / 2) * W.trans x y * f x y ≤
      (W.trans 0 y + W.trans 1 y) / 2 * c) :
    uniformExpect W f ≤ c := by
  rw [uniformExpect_swap]
  calc _ ≤ ∑ y : Y, (W.trans 0 y + W.trans 1 y) / 2 * c := Finset.sum_le_sum fun y _ => h y
    _ = c := by rw [← Finset.sum_mul, ← Finset.sum_div, sum_mass]; norm_num

theorem surprisalMean_nonneg (W : DMC (ZMod 2) Y) : 0 ≤ surprisalMean W := by
  have := uniformExpect_mono W (f := fun _ _ => 0) (g := surprisal W)
    fun x y _ => surprisal_nonneg W x y
  rwa [uniformExpect_const] at this

/-- `H(X | Y) ≤ 1`. -/
theorem surprisalMean_le_one (W : DMC (ZMod 2) Y) : surprisalMean W ≤ 1 := by
  refine uniformExpect_le_of_cell W _ 1 fun y => ?_
  set s := W.trans 0 y + W.trans 1 y
  have hterm : ∀ x, (1 / 2) * W.trans x y * surprisal W x y =
      s / 2 * negPLogP (posterior W x y) := by
    intro x
    unfold negPLogP surprisal
    split_ifs with hp
    · have hp0 : posterior W x y = 0 := le_antisymm hp (posterior_nonneg W x y)
      rw [trans_eq_mass_mul_posterior W x y, hp0]; ring
    · rw [trans_eq_mass_mul_posterior W x y]; ring
  simp_rw [hterm]
  rw [zmodTwo_sum, ← mul_add]
  rcases (show 0 ≤ s from add_nonneg (W.nonneg 0 y) (W.nonneg 1 y)).eq_or_lt with h | h
  · rw [← h]; norm_num
  · have hsum := posterior_sum W y h
    have h1 : posterior W 1 y = 1 - posterior W 0 y := by linarith
    have hb : negPLogP (posterior W 0 y) + negPLogP (posterior W 1 y) ≤ 1 := by
      rw [h1]
      exact InfoTheory.Known.binaryEntropy_le_one (posterior_nonneg W 0 y)
        (posterior_le_one W 0 y)
    have : 0 ≤ s / 2 := by positivity
    nlinarith

/-- **Lemma 1(1), surprisal tail.** `P(T > u) ≤ 2^{-u}` for `u ≥ 1`. -/
theorem surprisal_tail (W : DMC (ZMod 2) Y) {u : ℝ} (hu : 1 ≤ u) :
    uniformExpect W (fun x y => if u < surprisal W x y then 1 else 0) ≤ (2 : ℝ) ^ (-u) := by
  set r : ℝ := (2 : ℝ) ^ (-u)
  have hr : r ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-u) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [Real.rpow_neg_one] using this
  have hr0 : 0 < r := by positivity
  -- `u < T` forces the posterior below `r`
  have hsmall : ∀ x y, u < surprisal W x y → 0 < posterior W x y ∧ posterior W x y < r := by
    intro x y hT
    have hp0 : 0 < posterior W x y := by
      rcases (posterior_nonneg W x y).eq_or_lt with h | h
      · exfalso
        unfold surprisal log2 at hT
        rw [← h, Real.log_zero] at hT
        norm_num at hT
        linarith
      · exact h
    refine ⟨hp0, ?_⟩
    unfold surprisal log2 at hT
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl : Real.log (posterior W x y) < Real.log 2 * (-u) := by
      have : Real.log (posterior W x y) / Real.log 2 < -u := by linarith
      rw [div_lt_iff₀ h2] at this
      linarith
    have := (Real.log_lt_iff_lt_exp hp0).mp hl
    rwa [← Real.rpow_def_of_pos two_pos] at this
  refine uniformExpect_le_of_cell W _ r fun y => ?_
  set s := W.trans 0 y + W.trans 1 y
  have hs : 0 ≤ s := add_nonneg (W.nonneg 0 y) (W.nonneg 1 y)
  have hterm : ∀ x, (1 / 2) * W.trans x y * (if u < surprisal W x y then 1 else 0) =
      s / 2 * (if u < surprisal W x y then posterior W x y else 0) := by
    intro x
    split_ifs
    · rw [trans_eq_mass_mul_posterior W x y]; ring
    · ring
  simp_rw [hterm]
  rw [zmodTwo_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h0 h1 h1
  · exfalso
    have hs_pos : 0 < s := by
      rcases hs.eq_or_lt with h | h
      · have := (hsmall 0 y h0).1
        unfold posterior at this
        rw [show W.trans 0 y + W.trans 1 y = 0 from h.symm, div_zero] at this
        exact absurd this (lt_irrefl 0)
      · exact h
    have hsum := posterior_sum W y hs_pos
    linarith [(hsmall 0 y h0).2, (hsmall 1 y h1).2]
  · linarith [(hsmall 0 y h0).2]
  · linarith [(hsmall 1 y h1).2]
  · linarith

/-- **Lemma 1(1), centered tail.** `P(|T - H| > u) ≤ 2^{-u}` for `u ≥ 1`. -/
theorem surprisal_centered_tail (W : DMC (ZMod 2) Y) {u : ℝ} (hu : 1 ≤ u) :
    uniformExpect W (fun x y => if u < |surprisal W x y - surprisalMean W| then 1 else 0) ≤
      (2 : ℝ) ^ (-u) := by
  refine le_trans (uniformExpect_mono W fun x y _ => ?_) (surprisal_tail W hu)
  have hT := surprisal_nonneg W x y
  have hH := surprisalMean_le_one W
  have hH0 := surprisalMean_nonneg W
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    rcases lt_abs.mp h1 with h | h
    · linarith
    · linarith
  · norm_num
  · exact le_rfl

/-- **Lemma 1(2), log-MGF.** `ln E[exp(θ(T - H))] ≤ 6 θ²` for `|θ| ≤ (ln 2)/4`. -/
theorem surprisal_logMGF_le (W : DMC (ZMod 2) Y) {θ : ℝ} (hθ : |θ| ≤ Real.log 2 / 4) :
    Real.log (uniformExpect W fun x y => exp (θ * (surprisal W x y - surprisalMean W))) ≤
      6 * θ ^ 2 := by
  set H := surprisalMean W
  set c := Real.log 2 / 4 with hc
  have hc0 : 0 < c := by have := Real.log_pos one_lt_two; positivity
  have hH := surprisalMean_le_one W
  have hH0 := surprisalMean_nonneg W
  -- pointwise Taylor bound
  have hpt : ∀ x y, 0 < W.trans x y →
      exp (θ * (surprisal W x y - H)) ≤
        1 + θ * (surprisal W x y - H) +
          θ ^ 2 / 2 * ((surprisal W x y + 1) ^ 2 * exp (c * (surprisal W x y + 1))) := by
    intro x y _
    set T := surprisal W x y
    have hT := surprisal_nonneg W x y
    have hU : |T - H| ≤ T + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 := exp_le_taylor_two (θ * (T - H))
    have hz : |θ * (T - H)| ≤ c * (T + 1) := by
      rw [abs_mul]
      exact mul_le_mul hθ hU (abs_nonneg _) hc0.le
    have he : exp |θ * (T - H)| ≤ exp (c * (T + 1)) := Real.exp_le_exp.mpr hz
    have hsq : (θ * (T - H)) ^ 2 ≤ θ ^ 2 * (T + 1) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hU).1 (abs_le.mp hU).2)
        (sq_nonneg θ)
    have hprod : (θ * (T - H)) ^ 2 / 2 * exp |θ * (T - H)| ≤
        θ ^ 2 / 2 * ((T + 1) ^ 2 * exp (c * (T + 1))) := by
      have := mul_le_mul hsq he (exp_pos _).le (by positivity)
      nlinarith
    linarith
  -- the second-moment term
  have hmom : uniformExpect W (fun x y =>
      (surprisal W x y + 1) ^ 2 * exp (c * (surprisal W x y + 1))) ≤
      2 * (exp c * (49 / 10)) := by
    refine uniformExpect_le_of_cell W _ _ fun y => ?_
    set s := W.trans 0 y + W.trans 1 y
    have hs : 0 ≤ s := add_nonneg (W.nonneg 0 y) (W.nonneg 1 y)
    have hcell : ∀ x, (1 / 2) * W.trans x y *
        ((surprisal W x y + 1) ^ 2 * exp (c * (surprisal W x y + 1))) ≤
        s / 2 * (exp c * (49 / 10)) := by
      intro x
      rcases (W.nonneg x y).eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [mul_zero, zero_mul]; positivity
      · set T := surprisal W x y
        have hT := surprisal_nonneg W x y
        have hw : W.trans x y = s * exp (-(Real.log 2 * T)) := by
          rw [trans_eq_mass_mul_posterior W x y, posterior_eq_exp W x y hpos]
        have hkey := sq_succ_le_exp T hT
        have hexp : exp (-(Real.log 2 * T)) * exp (c * (T + 1)) =
            exp c * exp (-(3 / 4 * Real.log 2 * T)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hc]; ring
        have hinv : (T + 1) ^ 2 * exp (-(3 / 4 * Real.log 2 * T)) ≤ 49 / 10 := by
          have hpos' := exp_pos (3 / 4 * Real.log 2 * T)
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos']
          exact hkey
        rw [hw]
        calc 1 / 2 * (s * exp (-(Real.log 2 * T))) * ((T + 1) ^ 2 * exp (c * (T + 1)))
            = s / 2 * exp c * ((T + 1) ^ 2 * exp (-(3 / 4 * Real.log 2 * T))) := by
              rw [show s / 2 * exp c * ((T + 1) ^ 2 * exp (-(3 / 4 * Real.log 2 * T))) =
                s / 2 * (T + 1) ^ 2 * (exp c * exp (-(3 / 4 * Real.log 2 * T))) by ring, ← hexp]
              ring
          _ ≤ s / 2 * exp c * (49 / 10) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = _ := by ring
    rw [zmodTwo_sum]
    have := add_le_add (hcell 0) (hcell 1)
    linarith
  -- mean zero
  have hmean : uniformExpect W (fun x y => surprisal W x y - H) = 0 := by
    have := uniformExpect_add W (surprisal W) (fun _ _ => -H)
    simp only [uniformExpect_const] at this
    simp only [sub_eq_add_neg]
    rw [this]
    simp [H, surprisalMean]
  -- assemble
  have hbound : uniformExpect W (fun x y => exp (θ * (surprisal W x y - H))) ≤
      1 + θ ^ 2 / 2 * (2 * (exp c * (49 / 10))) := by
    refine (uniformExpect_mono W hpt).trans ?_
    rw [uniformExpect_add, uniformExpect_add, uniformExpect_const, uniformExpect_mul_const,
      hmean, uniformExpect_mul_const]
    have : 0 ≤ θ ^ 2 / 2 := by positivity
    nlinarith
  have hexpc : exp c * (49 / 10) ≤ 6 := by
    have hc1 : |c| ≤ 1 := by
      rw [abs_of_pos hc0, hc]; have := Real.log_two_lt_d9; linarith
    have := Real.abs_exp_sub_one_sub_id_le hc1
    have hcu : c ≤ 0.1733 := by rw [hc]; have := Real.log_two_lt_d9; linarith
    have hle : exp c ≤ 1 + c + c ^ 2 := by linarith [le_abs_self (exp c - 1 - c)]
    nlinarith
  have hE : 0 < uniformExpect W (fun x y => exp (θ * (surprisal W x y - H))) := by
    obtain ⟨y, hy⟩ : ∃ y, 0 < W.trans 0 y := by
      by_contra hne
      push_neg at hne
      have := W.sum_one 0
      have : ∑ y : Y, W.trans 0 y ≤ 0 := Finset.sum_nonpos fun y _ => hne y
      linarith
    unfold uniformExpect
    refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => by
      have := W.nonneg x y; positivity) ⟨0, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun y _ => by have := W.nonneg 0 y; positivity)
      ⟨y, Finset.mem_univ _, by positivity⟩
  calc Real.log (uniformExpect W fun x y => exp (θ * (surprisal W x y - H)))
      ≤ Real.log (1 + θ ^ 2 / 2 * (2 * (exp c * (49 / 10)))) := Real.log_le_log hE hbound
    _ ≤ θ ^ 2 / 2 * (2 * (exp c * (49 / 10))) := by
        have := Real.log_le_sub_one_of_pos
          (show 0 < 1 + θ ^ 2 / 2 * (2 * (exp c * (49 / 10))) by positivity)
        linarith
    _ ≤ 6 * θ ^ 2 := by nlinarith [sq_nonneg θ]

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
