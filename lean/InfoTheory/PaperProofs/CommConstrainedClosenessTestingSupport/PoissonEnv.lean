import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-- Poisson probability mass function `e^{-x} x^r / r!` for `x ≥ 0` and `r ∈ ℕ`. -/
noncomputable def poisPMF (x : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-x) * x ^ r / (r.factorial : ℝ)

lemma poisPMF_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) : 0 ≤ poisPMF x r := by
  unfold poisPMF
  positivity

lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun r : ℕ => x ^ r / (r.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_poisPMF (x : ℝ) : HasSum (poisPMF x) 1 := by
  have h := (hasSum_pow_div_factorial x).mul_left (Real.exp (-x))
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at h
  refine h.congr_fun fun r => ?_
  unfold poisPMF
  ring

lemma summable_poisPMF (x : ℝ) : Summable (poisPMF x) :=
  (hasSum_poisPMF x).summable

/-- First factorial moment of `Poi(x)`: `∑' r, r * poisPMF x r = x`. -/
lemma hasSum_poisPMF_mul_nat (x : ℝ) :
    HasSum (fun r : ℕ => poisPMF x r * (r : ℝ)) x := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_poisPMF x).mul_left x
  rw [mul_one] at h
  refine h.congr_fun fun r => ?_
  unfold poisPMF
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne, hr1]

/-- Second falling factorial moment of `Poi(x)`: `∑' r, r * (r - 1) * poisPMF x r = x^2`. -/
lemma hasSum_poisPMF_mul_falling2 (x : ℝ) :
    HasSum (fun r : ℕ => poisPMF x r * ((r : ℝ) * ((r : ℝ) - 1))) (x ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, sub_self, mul_zero, add_zero, zero_mul, sub_zero]
  have h := (hasSum_poisPMF x).mul_left (x ^ 2)
  rw [mul_one] at h
  refine h.congr_fun fun r => ?_
  unfold poisPMF
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast
  have hne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hne, hr1, hr2]
  ring

/-- Second moment of `Poi(x)`: `∑' r, r^2 * poisPMF x r = x^2 + x`. -/
lemma hasSum_poisPMF_mul_sq (x : ℝ) :
    HasSum (fun r : ℕ => poisPMF x r * (r : ℝ) ^ 2) (x ^ 2 + x) := by
  have h := (hasSum_poisPMF_mul_falling2 x).add (hasSum_poisPMF_mul_nat x)
  refine h.congr_fun fun r => ?_
  ring

/-- Clipped repeat-count function `f(r) = max(r - 1, 0)`. -/
noncomputable def clipCount (r : ℕ) : ℝ :=
  max ((r : ℝ) - 1) 0

lemma clipCount_eq (r : ℕ) :
    clipCount r = (r : ℝ) - 1 + if r = 0 then 1 else 0 := by
  unfold clipCount
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.cast_succ, add_sub_cancel_right, Nat.succ_ne_zero, ↓reduceIte, add_zero]
    exact max_eq_left (Nat.cast_nonneg r)

/-- Expected clipped repeat count `g(x) = x - 1 + e^{-x}`. -/
noncomputable def gEnv (x : ℝ) : ℝ :=
  x - 1 + Real.exp (-x)

/-- `E[f(T)]` for `T ~ Poi(x)`. -/
noncomputable def poisClipMean (x : ℝ) : ℝ :=
  ∑' r : ℕ, poisPMF x r * clipCount r

/-- `Var(f(T))` for `T ~ Poi(x)`. -/
noncomputable def poisClipVar (x : ℝ) : ℝ :=
  ∑' r : ℕ, poisPMF x r * (clipCount r - poisClipMean x) ^ 2

/-- `Pr[T ≥ 2]` for `T ~ Poi(x)`. -/
noncomputable def poisGeTwo (x : ℝ) : ℝ :=
  ∑' r : ℕ, if 2 ≤ r then poisPMF x r else 0

lemma hasSum_poisPMF_zero_ind (x : ℝ) :
    HasSum (fun r : ℕ => poisPMF x r * if r = 0 then (1 : ℝ) else 0) (Real.exp (-x)) := by
  have h := hasSum_ite_eq (0 : ℕ) (Real.exp (-x))
  refine h.congr_fun fun r => ?_
  by_cases hr : r = 0
  · subst hr; simp [poisPMF]
  · simp [hr]

lemma hasSum_poisClipMean (x : ℝ) :
    HasSum (fun r : ℕ => poisPMF x r * clipCount r) (gEnv x) := by
  have h1 := (hasSum_poisPMF_mul_nat x).sub (hasSum_poisPMF x)
  have h2 := h1.add (hasSum_poisPMF_zero_ind x)
  refine h2.congr_fun fun r => ?_
  rw [clipCount_eq]
  ring

lemma poisClipMean_eq (x : ℝ) : poisClipMean x = gEnv x :=
  (hasSum_poisClipMean x).tsum_eq

lemma hasSum_poisClipSq (x : ℝ) :
    HasSum (fun r : ℕ => poisPMF x r * clipCount r ^ 2)
      (x ^ 2 - x + 1 - Real.exp (-x)) := by
  have h1 := ((hasSum_poisPMF_mul_sq x).sub ((hasSum_poisPMF_mul_nat x).mul_left 2)).add
    ((hasSum_poisPMF x).sub (hasSum_poisPMF_zero_ind x))
  have hval : x ^ 2 + x - 2 * x + (1 - Real.exp (-x)) = x ^ 2 - x + 1 - Real.exp (-x) := by ring
  rw [hval] at h1
  refine h1.congr_fun fun r => ?_
  rw [clipCount_eq]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, mul_zero, sub_zero]
    ring

lemma poisClipVar_eq (x : ℝ) :
    poisClipVar x = x + Real.exp (-x) - Real.exp (-2 * x) - 2 * x * Real.exp (-x) := by
  unfold poisClipVar
  rw [poisClipMean_eq]
  have h1 := hasSum_poisClipSq x
  have h2 := (hasSum_poisClipMean x).mul_left (2 * gEnv x)
  have h3 := (hasSum_poisPMF x).mul_right ((gEnv x) ^ 2)
  have h := (h1.sub h2).add h3
  have heq : (fun r : ℕ => poisPMF x r * (clipCount r - gEnv x) ^ 2) =
      (fun r : ℕ => poisPMF x r * clipCount r ^ 2 -
        2 * gEnv x * (poisPMF x r * clipCount r) + poisPMF x r * gEnv x ^ 2) := by
    funext r; ring
  rw [heq, h.tsum_eq]
  unfold gEnv
  have hexp : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linarith [hexp, show (x - 1 + Real.exp (-x)) ^ 2 =
    x ^ 2 - 2 * x + 1 + 2 * x * Real.exp (-x) - 2 * Real.exp (-x) + Real.exp (-x) ^ 2 by ring]

/-- Lower bound `(1/2) x^2 / (1 + x) ≤ g(x)` for `x ≥ 0`. -/
lemma gEnv_lower {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * (x ^ 2 / (1 + x)) ≤ gEnv x := by
  have h1x : 0 < 1 + x := by linarith
  rw [← mul_div_assoc, div_le_iff₀ h1x]
  -- Show `h1(x) = (1 + x) e^{-x} - 1 + (1/2) x^2 ≥ 0`
  let h1 : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - 1 + (1 / 2 : ℝ) * t ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt h1 (t * (1 - Real.exp (-t))) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have hd3 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2) t t := by
      have := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      convert this using 1; ring
    have := ((hd1.mul hd2).sub_const 1).add hd3
    convert this using 1; ring
  have hmono : MonotoneOn h1 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht)
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have h0 : h1 0 = 0 := by simp [h1]
  simp only [h1, gEnv] at hle ⊢
  have h10 : (1 + (0 : ℝ)) * Real.exp (-0) - 1 + 1 / 2 * 0 ^ 2 = 0 := by norm_num
  nlinarith [h10, hle]

/-- Upper bound `g(x) ≤ x^2 / (1 + x)` for `x ≥ 0`. -/
lemma gEnv_upper {x : ℝ} (hx : 0 ≤ x) :
    gEnv x ≤ x ^ 2 / (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h1x]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : (1 + x) * Real.exp (-x) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  unfold gEnv
  linarith

/-- Variance bound `Var(f(T)) ≤ 2 g(x)` for `x ≥ 0`. -/
lemma poisClipVar_le_two_gEnv {x : ℝ} (hx : 0 ≤ x) :
    poisClipVar x ≤ 2 * gEnv x := by
  rw [poisClipVar_eq]
  unfold gEnv
  -- Equivalent to `φ(x) := (x - 2) e^{2x} + (1 + 2x) e^x + 1 ≥ 0`
  let ψ' : ℝ → ℝ := fun t => (2 * t - 1) * Real.exp t + 2
  let ψ : ℝ → ℝ := fun t => (2 * t - 3) * Real.exp t + 2 * t + 3
  let φ : ℝ → ℝ := fun t => (t - 2) * Real.exp (2 * t) + (1 + 2 * t) * Real.exp t + 1
  have hψ'_deriv : ∀ t : ℝ, HasDerivAt ψ' ((2 * t + 1) * Real.exp t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
      convert this using 1; ring
    have := (hd1.mul (Real.hasDerivAt_exp t)).add_const 2
    convert this using 1; ring
  have hψ'_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ ψ' t := by
    intro t ht
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ => (hψ'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hψ'_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hψ'_deriv s).deriv]
        have hs0 : 0 ≤ s := interior_subset hs
        positivity)
    have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    have h0 : ψ' 0 = 1 := by simp [ψ']; norm_num
    linarith
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => 2 * s - 3) 2 t := by
      have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 3
      convert this using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have := ((hd1.mul (Real.hasDerivAt_exp t)).add hd2).add_const 3
    convert this using 1; simp only [ψ']; ring
  have hψ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ ψ t := by
    intro t ht
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hψ_deriv s).deriv]
        exact hψ'_nonneg s (interior_subset hs))
    have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    have h0 : ψ 0 = 0 := by simp [ψ]
    linarith
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (Real.exp t * ψ t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => s - 2) 1 t := (hasDerivAt_id' t).sub_const 2
    have hd2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp
      convert this using 1; ring
    have hd3 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
      have := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul (2 : ℝ))
      convert this using 1; ring
    have := ((hd1.mul hd2).add (hd3.mul (Real.hasDerivAt_exp t))).add_const 1
    convert this using 1
    have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [ψ, hexp2]; ring
  have hφ_nonneg : 0 ≤ φ x := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hφ_deriv s).deriv]
        exact mul_nonneg (Real.exp_pos s).le (hψ_nonneg s (interior_subset hs)))
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    have h0 : φ 0 = 0 := by simp [φ]; norm_num
    linarith
  have hmul := mul_nonneg hφ_nonneg (Real.exp_pos (-2 * x)).le
  have hsimp : φ x * Real.exp (-2 * x) =
      2 * (x - 1 + Real.exp (-x)) - (x + Real.exp (-x) - Real.exp (-2 * x) - 2 * x * Real.exp (-x)) := by
    simp only [φ]
    have e1 : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have e2 : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ((x - 2) * Real.exp (2 * x) + (1 + 2 * x) * Real.exp x + 1) * Real.exp (-2 * x)
        = (x - 2) * (Real.exp (2 * x) * Real.exp (-2 * x)) +
          (1 + 2 * x) * (Real.exp x * Real.exp (-2 * x)) + Real.exp (-2 * x) := by ring
      _ = (x - 2) * 1 + (1 + 2 * x) * Real.exp (-x) + Real.exp (-2 * x) := by rw [e1, e2]
      _ = _ := by ring
  linarith

/-- Tail bound `Pr[T ≥ 2] ≤ g(x)` for `T ~ Poi(x)`, `x ≥ 0`. -/
lemma poisGeTwo_le_gEnv {x : ℝ} (hx : 0 ≤ x) :
    poisGeTwo x ≤ gEnv x := by
  unfold poisGeTwo
  rw [← poisClipMean_eq]
  unfold poisClipMean
  have hsum1 : Summable (fun r : ℕ => if 2 ≤ r then poisPMF x r else 0) :=
    Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact poisPMF_nonneg hx r; exact le_rfl])
      (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg hx r])
      (summable_poisPMF x)
  have hsum2 : Summable (fun r : ℕ => poisPMF x r * clipCount r) := (hasSum_poisClipMean x).summable
  refine hsum1.tsum_le_tsum (fun r => ?_) hsum2
  split_ifs with hr
  · have hclip : (1 : ℝ) ≤ clipCount r := by
      unfold clipCount
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact le_max_of_le_left (by linarith)
    nlinarith [poisPMF_nonneg hx r]
  · exact mul_nonneg (poisPMF_nonneg hx r) (le_max_right _ _)

/-- **Lemma 1 (Poisson Repeat-Count Envelope).** -/
theorem lemma_poisson_env {x : ℝ} (hx : 0 ≤ x) :
    poisClipMean x = gEnv x ∧
    (1 / 2 : ℝ) * (x ^ 2 / (1 + x)) ≤ gEnv x ∧
    gEnv x ≤ x ^ 2 / (1 + x) ∧
    poisClipVar x ≤ 2 * gEnv x ∧
    poisGeTwo x ≤ gEnv x :=
  ⟨poisClipMean_eq x, gEnv_lower hx, gEnv_upper hx, poisClipVar_le_two_gEnv hx,
    poisGeTwo_le_gEnv hx⟩

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
