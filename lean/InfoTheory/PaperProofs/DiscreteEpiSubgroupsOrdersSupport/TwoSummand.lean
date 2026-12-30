import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Midpoint
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Reduction
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.DiscreteGaussian
import InfoTheory.Bridge.EntropyPower
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential-Rate Two-Summand Discrete EPI (Theorem 1)

This module proves **Theorem 1** (`thm:two-summand`) of *Discrete Entropy Power Inequalities:
Subgroup Transfer, All-Order Thresholds, and Discrete Gaussian Obstructions*:
for any discrete torsion-free abelian group `G` and independent finite-entropy `G`-valued
random variables `X, Y` with `x := H(X) ≥ y := H(Y) ≥ 0`, setting `t := min 1 (exp (2 - y))`
and `R(t) := (t² / 4) (1 + ln (4 / t²))`,
- `H(X + Y) ≥ ½ ln (e^{2x} + e^{2y}) - R(t)` (eq. (3)),
- `H(X + Y) ≥ ½ ln (e^{2x} + e^{2y}) - min ((e⁴ / 2) (1 + y) e^{-2y}) (½ e^{-2(x - y)})`
  `≥ ½ ln (e^{2x} + e^{2y}) - (e² / 2) √(1 + x) e^{-x}` (eq. (4)).

The proof combines:
1. Symmetric decreasing rearrangement `f_X, f_Y : Density 1` decomposed as finite nonnegative
   combinations of centered interval indicators, whose convolution `f_X * f_Y` is a finite
   combination of trapezoids;
2. L-chain peeling (`lchain_peeling_card_le`) and the rectangle-peeling midpoint inequality
   (`rectangle_peeling_midpoint`) to bound `L_s(k) ≤ min (F(k) + pq / 4) (F(k + 1))`;
3. The layer-cake comparison (Appendix A) + Shannon's continuous EPI (`Bridge.entropyPower_add_ge`);
4. Two-stage heavy-atom splitting (Step 2) and explicit exponential bounds (Step 3);
5. Free-abelian projection and countable-support truncation (`Reduction.lean`).
-/

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (integrable_zero α ℝ μ)
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simpa using intervalIntegrable_const (c := (0 : ℝ))
  | insert c s hc ih =>
    have hrew : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hc
    rw [hrew]
    exact (hf c (Finset.mem_insert_self c s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
    have hrew : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hc
    rw [hrew, Finset.sum_insert hc, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s))
      (intervalIntegrable_sum_finset s f a b fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma pmf_le_one {α : Type*} (P : GroupPMF α) (x : α) : P.pmf x ≤ 1 := by
  have h := P.summable.le_tsum x (fun y _ => P.nonneg y)
  rwa [P.tsum_one] at h

private lemma hasFiniteEntropy_of_finiteSupport {α : Type*} (P : GroupPMF α)
    (hfin : P.HasFiniteSupport) : P.HasFiniteEntropy := by
  classical
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
  have h0 : P.pmf x = 0 := by
    by_contra hne
    exact hx ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P.nonneg x) (Ne.symm hne)))
  rw [h0, entTerm_zero]

private lemma condPMF_hasFiniteSupport {α : Type*} [DecidableEq α] (P : GroupPMF α) (E : Finset α)
    (hpos : 0 < ∑ x ∈ E, P.pmf x) : (condPMF P E hpos).HasFiniteSupport := by
  refine E.finite_toSet.subset fun x hx => ?_
  by_contra hnot
  have h0 : (condPMF P E hpos).pmf x = 0 := by
    change (if x ∈ E then P.pmf x / ∑ z ∈ E, P.pmf z else 0) = 0
    simp [Finset.mem_coe.not.mp hnot]
  exact hx.ne' h0

private lemma map_pmf_eq {α β : Type*} [DecidableEq β] (f : α → β) (P : GroupPMF α) (y : β) :
    (P.map f).pmf y = ∑' x : α, if f x = y then P.pmf x else 0 := by
  classical
  unfold GroupPMF.map; dsimp only
  refine tsum_congr fun x => ?_
  split_ifs <;> rfl

section RemainderR

/-- The layer-cake remainder function `R(t) = (t² / 4) (1 + ln(4 / t²))` for `t > 0`, `0` for `t ≤ 0`. -/
noncomputable def remainderR (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (t ^ 2 / 4) * (1 + Real.log (4 / t ^ 2))

lemma remainderR_eq_of_pos {t : ℝ} (ht : 0 < t) :
    remainderR t = (t ^ 2 / 4) * (1 + Real.log (4 / t ^ 2)) := by
  unfold remainderR; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht))]

lemma remainderR_one : remainderR 1 = (1 + Real.log 4) / 4 := by
  rw [remainderR_eq_of_pos zero_lt_one]; ring

lemma remainderR_nonneg {t : ℝ} (ht1 : t ≤ 1) : 0 ≤ remainderR t := by
  unfold remainderR
  split_ifs with h0
  · exact le_rfl
  · push Not at h0
    have h4 : 1 ≤ 4 / t ^ 2 := by
      rw [one_le_div (sq_pos_of_pos h0)]
      nlinarith
    have hlog : 0 ≤ Real.log (4 / t ^ 2) := Real.log_nonneg h4
    positivity

/-- Exact integral representation: for `a ∈ (0, 1]` and `ρ ∈ (0, a]`,
    `∫ u in ρ..1, min a u / u = a - ρ + a * log (1 / a)` (and letting `ρ → 0⁺` gives `a (1 + log (1 / a))`). -/
lemma integral_min_div_eq {a ρ : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1) :
    ∫ u in ρ..1, min a u / u = a - ρ + a * Real.log (1 / a) := by
  have ha : 0 < a := lt_of_lt_of_le hρ hρa
  have h1 : IntervalIntegrable (fun u : ℝ => min a u / u) volume ρ a := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuous_const.min continuous_id).continuousOn.div continuousOn_id fun u hu => ?_)
    rw [Set.uIcc_of_le hρa] at hu
    exact (lt_of_lt_of_le hρ hu.1).ne'
  have h2 : IntervalIntegrable (fun u : ℝ => min a u / u) volume a 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuous_const.min continuous_id).continuousOn.div continuousOn_id fun u hu => ?_)
    rw [Set.uIcc_of_le ha1] at hu
    exact (lt_of_lt_of_le ha hu.1).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 : ∫ u in ρ..a, min a u / u = a - ρ := by
    have hcongr : ∀ u ∈ Set.uIcc ρ a, min a u / u = 1 := by
      intro u hu
      rw [Set.uIcc_of_le hρa] at hu
      rw [min_eq_right hu.2, div_self (lt_of_lt_of_le hρ hu.1).ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hint2 : ∫ u in a..1, min a u / u = a * Real.log (1 / a) := by
    have hcongr : ∀ u ∈ Set.uIcc a 1, min a u / u = a * u⁻¹ := by
      intro u hu
      rw [Set.uIcc_of_le ha1] at hu
      rw [min_eq_left hu.1, div_eq_mul_inv]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ha zero_lt_one]
  rw [hint1, hint2]

/-- Scaling monotonicity of `R`: if `0 ≤ P ≤ 1`, `0 ≤ p' ≤ 1`, `0 ≤ q' ≤ 1`, `0 < t ≤ 1`,
    and `P * (p' * q') ≤ t²`, then `P * R(√(p' q')) ≤ R(t)`. -/
lemma mul_remainderR_le {P p' q' t : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hp0 : 0 ≤ p') (hp1 : p' ≤ 1) (hq0 : 0 ≤ q') (hq1 : q' ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hprod : P * (p' * q') ≤ t ^ 2) :
    P * remainderR (Real.sqrt (p' * q')) ≤ remainderR t := by
  by_cases hpq0 : p' * q' = 0
  · rw [hpq0, Real.sqrt_zero]
    unfold remainderR; simp only [le_refl, ↓reduceIte, mul_zero]; exact remainderR_nonneg ht1
  · have hpq_pos : 0 < p' * q' := lt_of_le_of_ne (mul_nonneg hp0 hq0) (Ne.symm hpq0)
    have hsq_pos : 0 < Real.sqrt (p' * q') := Real.sqrt_pos.mpr hpq_pos
    rw [remainderR_eq_of_pos hsq_pos, remainderR_eq_of_pos ht0, Real.sq_sqrt hpq_pos.le]
    -- Use `a := p' * q' / 4 ∈ (0, 1/4]` and `b := t^2 / 4 ∈ (0, 1/4]`; `P * a ≤ b` and `P ≤ 1`
    set a : ℝ := p' * q' / 4
    set b : ℝ := t ^ 2 / 4
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have hPa_le_b : P * a ≤ b := by dsimp only [a, b]; linarith
    have h1a : 4 / (p' * q') = 1 / a := by dsimp only [a]; field_simp [hpq_pos.ne']
    have h1b : 4 / t ^ 2 = 1 / b := by dsimp only [b]; field_simp [ht0.ne']
    rw [h1a, h1b]
    change P * (a * (1 + Real.log (1 / a))) ≤ b * (1 + Real.log (1 / b))
    -- Note `P * a * (1 + log(1/a)) ≤ P * a * (1 + log(1/(P*a)))` since `P ≤ 1`,
    -- and `u ↦ u * (1 + log(1/u))` is increasing on `(0, 1]` since its derivative is `log(1/u) ≥ 0`!
    by_cases hPzero : P = 0
    · rw [hPzero, zero_mul]
      have hb1 : b ≤ 1 := by dsimp only [b]; nlinarith
      have hlog : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [one_le_div hb0]; exact hb1)
      positivity
    · have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hPzero)
      have hlogP : Real.log (1 / a) ≤ Real.log (1 / (P * a)) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ ha0 (mul_pos hPpos ha0)]
        nlinarith
      have hstep1 : P * (a * (1 + Real.log (1 / a))) ≤ (P * a) * (1 + Real.log (1 / (P * a))) := by
        have := mul_le_mul_of_nonneg_left hlogP (mul_nonneg hPpos.le ha0.le)
        linarith
      -- Show `u ↦ u * (1 + log(1/u)) = u - u log u` is monotone on `(0, 1]`
      have hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
          u * (1 + Real.log (1 / u)) ≤ v * (1 + Real.log (1 / v)) := by
        intro u v hu huv hv1
        have hv : 0 < v := lt_of_lt_of_le hu huv
        have hrew : ∀ w : ℝ, 0 < w → w * (1 + Real.log (1 / w)) = w - w * Real.log w := by
          intro w hw; rw [Real.log_div one_ne_zero hw.ne', Real.log_one, zero_sub]; ring
        rw [hrew u hu, hrew v hv]
        -- By `log(v/u) ≤ v/u - 1`? Wait: we want `u - u log u ≤ v - v log v`, i.e.
        -- `u log(v/u) + (v - u) log v ≤ v - u`.
        -- Since `u log(v/u) ≤ u (v/u - 1) = v - u` and `(v - u) log v ≤ 0` (as `v ≤ 1`), done!
        have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
        rw [Real.log_div hv.ne' hu.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hu.le
        have h3 : u * (v / u - 1) = v - u := by field_simp [hu.ne']
        rw [h3] at h2
        have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv.le hv1
        have h4 : (v - u) * Real.log v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlogv
        nlinarith
      have hb1 : b ≤ 1 := by dsimp only [b]; nlinarith
      exact le_trans hstep1 (hmono (P * a) b (mul_pos hPpos ha0) hPa_le_b hb1)

/-- Explicit exponential bound on `R(min 1 (exp(2 - y)))` (Step 3 of Theorem 1):
    `R(min 1 (exp(2 - y))) ≤ (e⁴ / 2) * (1 + y) * exp(-2y)` for all `y ≥ 0`. -/
lemma remainderR_le_exp_bound {y : ℝ} (hy : 0 ≤ y) :
    remainderR (min 1 (Real.exp (2 - y))) ≤ (Real.exp 4 / 2) * (1 + y) * Real.exp (-2 * y) := by
  by_cases hy2 : 2 ≤ y
  · have hmin : min 1 (Real.exp (2 - y)) = Real.exp (2 - y) :=
      min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
    rw [hmin, remainderR_eq_of_pos (Real.exp_pos _)]
    have hsq : Real.exp (2 - y) ^ 2 = Real.exp 4 * Real.exp (-2 * y) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hlog : Real.log (4 / Real.exp (2 - y) ^ 2) = Real.log 4 + 2 * y - 4 := by
      rw [Real.log_div (by norm_num) (pow_pos (Real.exp_pos _) 2).ne', Real.log_pow, Real.log_exp]
      push_cast; ring
    rw [hlog, hsq]
    have hlog4 : Real.log 4 < 3 := by
      have h1 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have hexp_pos : 0 < Real.exp 4 * Real.exp (-2 * y) := by positivity
    nlinarith
  · push Not at hy2
    have hmin : min 1 (Real.exp (2 - y)) = 1 :=
      min_eq_left (Real.one_le_exp (by linarith))
    rw [hmin, remainderR_one]
    -- Show `1 + log 4 / 4 < 3 / 2 ≤ (e⁴ / 2) * (1 + y) * e^{-2y}` on `[0, 2]`
    -- Derivative of `(1 + y) e^{-2y}` is `-(1 + 2y) e^{-2y} ≤ 0`, so it is decreasing on `[0, 2]`,
    -- with minimum at `y = 2` equal to `3 e^{-4}`, giving `(e⁴ / 2) * 3 e^{-4} = 3 / 2`!
    have hdec : (3 : ℝ) * Real.exp (-4) ≤ (1 + y) * Real.exp (-2 * y) := by
      -- Equivalently `3 ≤ (1 + y) * exp(4 - 2y)`; by `exp(4 - 2y) ≥ 1 + (4 - 2y) = 5 - 2y`?
      -- Check: `(1 + y)(5 - 2y) = 5 + 3y - 2y² ≥ 3` on `[0, 2]` since `2 + 3y - 2y² = (2 - y)(1 + 2y) ≥ 0`!
      have hexp : 5 - 2 * y ≤ Real.exp (4 - 2 * y) := by
        linarith [Real.add_one_le_exp (4 - 2 * y)]
      have hquad : 3 ≤ (1 + y) * (5 - 2 * y) := by nlinarith
      have h1 : 3 ≤ (1 + y) * Real.exp (4 - 2 * y) := le_trans hquad (mul_le_mul_of_nonneg_left hexp (by linarith))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-4)).le
      have h3 : (1 + y) * Real.exp (4 - 2 * y) * Real.exp (-4) = (1 + y) * Real.exp (-2 * y) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
    have h32 : (3 / 2 : ℝ) ≤ (Real.exp 4 / 2) * (1 + y) * Real.exp (-2 * y) := by
      have h := mul_le_mul_of_nonneg_left hdec (by positivity : (0 : ℝ) ≤ Real.exp 4 / 2)
      have hEq : Real.exp 4 / 2 * (3 * Real.exp (-4)) = 3 / 2 := by
        have : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; simp
        linarith
      linarith
    have hlog4 : Real.log 4 < 2 := by
      have h1 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    linarith

/-- Geometric-mean bound (eq. (4)):
    `min ((e⁴/2)(1+y) e^{-2y}) (½ e^{-2(x-y)}) ≤ (e²/2) √(1+x) e^{-x}` for `0 ≤ y ≤ x`. -/
lemma min_exp_bounds_le_geom {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    min ((Real.exp 4 / 2) * (1 + y) * Real.exp (-2 * y)) ((1 / 2 : ℝ) * Real.exp (-2 * (x - y))) ≤
      (Real.exp 2 / 2) * Real.sqrt (1 + x) * Real.exp (-x) := by
  set A := (Real.exp 4 / 2) * (1 + y) * Real.exp (-2 * y)
  set B := (1 / 2 : ℝ) * Real.exp (-2 * (x - y))
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hAB : A * B = ((Real.exp 2 / 2) * Real.sqrt (1 + y) * Real.exp (-x)) ^ 2 := by
    dsimp only [A, B]
    have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
    have hexp4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    have hexpx : Real.exp (-2 * y) * Real.exp (-2 * (x - y)) = Real.exp (-x) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Real.exp 4 / 2) * (1 + y) * Real.exp (-2 * y) * (1 / 2 * Real.exp (-2 * (x - y)))
        = (Real.exp 4 / 4) * (1 + y) * (Real.exp (-2 * y) * Real.exp (-2 * (x - y))) := by ring
      _ = (Real.exp 2 ^ 2 / 4) * (Real.sqrt (1 + y) ^ 2) * (Real.exp (-x) ^ 2) := by
          rw [hexp4, hsq, hexpx]
      _ = ((Real.exp 2 / 2) * Real.sqrt (1 + y) * Real.exp (-x)) ^ 2 := by ring
  have hmin_sq : (min A B) ^ 2 ≤ A * B := by
    rcases le_total A B with h | h
    · rw [min_eq_left h, sq]; exact mul_le_mul_of_nonneg_left h hA
    · rw [min_eq_right h, sq]; exact mul_le_mul_of_nonneg_right h hB
  rw [hAB] at hmin_sq
  have hmin_le : min A B ≤ (Real.exp 2 / 2) * Real.sqrt (1 + y) * Real.exp (-x) := by
    have h1 := Real.sqrt_le_sqrt hmin_sq
    rw [Real.sqrt_sq (le_min hA hB), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hsq_mono : Real.sqrt (1 + y) ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  calc min A B ≤ (Real.exp 2 / 2) * Real.sqrt (1 + y) * Real.exp (-x) := hmin_le
    _ ≤ (Real.exp 2 / 2) * Real.sqrt (1 + x) * Real.exp (-x) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_mono (by positivity)) (Real.exp_pos _).le

end RemainderR

section TrapezoidConv

/-- Centered unit-height indicator of `[-a/2, a/2]` for `a : ℕ`. -/
noncomputable def intervalInd (a : ℕ) (z : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-(a : ℝ) / 2) ((a : ℝ) / 2)) (fun _ => (1 : ℝ)) z

/-- Trapezoid function `T_{a, b}(z) = max 0 (min (min a b) ((a + b) / 2 - |z|))`. -/
noncomputable def trapezoid (a b : ℕ) (z : ℝ) : ℝ :=
  max 0 (min (min (a : ℝ) (b : ℝ)) (((a : ℝ) + (b : ℝ)) / 2 - |z|))

lemma intervalInd_nonneg (a : ℕ) (z : ℝ) : 0 ≤ intervalInd a z := by
  unfold intervalInd; exact Set.indicator_nonneg (fun _ _ => zero_le_one) z

lemma intervalInd_le_one (a : ℕ) (z : ℝ) : intervalInd a z ≤ 1 := by
  unfold intervalInd
  by_cases h : z ∈ Set.Icc (-(a : ℝ) / 2) ((a : ℝ) / 2)
  · simp [h]
  · simp [h]

lemma integrable_intervalInd (a : ℕ) : Integrable (intervalInd a) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma integral_intervalInd (a : ℕ) : ∫ z : ℝ, intervalInd a z = (a : ℝ) := by
  unfold intervalInd
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) a] : -(a : ℝ) / 2 ≤ (a : ℝ) / 2)]
  ring

/-- Convolution of two centered interval indicators equals the exact trapezoid function `trapezoid a b`. -/
lemma integral_intervalInd_conv (a b : ℕ) (z : ℝ) :
    ∫ x : ℝ, intervalInd a x * intervalInd b (z - x) = trapezoid a b z := by
  -- The product is the indicator of `[-a/2, a/2] ∩ [z - b/2, z + b/2] = [max(-a/2, z-b/2), min(a/2, z+b/2)]`
  let L : ℝ := max (-(a : ℝ) / 2) (z - (b : ℝ) / 2)
  let R : ℝ := min ((a : ℝ) / 2) (z + (b : ℝ) / 2)
  have hprod : (fun x : ℝ => intervalInd a x * intervalInd b (z - x)) =
      Set.indicator (Set.Icc L R) (fun _ => (1 : ℝ)) := by
    funext x
    unfold intervalInd Set.indicator
    by_cases hx : x ∈ Set.Icc L R
    · have hx' := hx
      simp only [Set.mem_Icc, L, R, max_le_iff, le_min_iff] at hx'
      have ha : x ∈ Set.Icc (-(a : ℝ) / 2) ((a : ℝ) / 2) := ⟨hx'.1.1, hx'.2.1⟩
      have hb : z - x ∈ Set.Icc (-(b : ℝ) / 2) ((b : ℝ) / 2) := ⟨by linarith [hx'.2.2], by linarith [hx'.1.2]⟩
      simp [hx, ha, hb]
    · simp only [hx, ite_false]
      by_cases ha : x ∈ Set.Icc (-(a : ℝ) / 2) ((a : ℝ) / 2)
      · by_cases hb : z - x ∈ Set.Icc (-(b : ℝ) / 2) ((b : ℝ) / 2)
        · exfalso; apply hx
          simp only [Set.mem_Icc, L, R, max_le_iff, le_min_iff]
          exact ⟨⟨ha.1, by linarith [hb.2]⟩, ⟨ha.2, by linarith [hb.1]⟩⟩
        · simp [ha, hb]
      · simp [ha]
  rw [hprod, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]
  -- Now show `max (R - L) 0 = trapezoid a b z`
  unfold trapezoid
  rw [max_comm]
  congr 1
  -- `R - L = min(a/2, z + b/2) - max(-a/2, z - b/2) = min (min a b) ((a + b) / 2 - |z|)`
  dsimp only [L, R]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    rcases le_total (a : ℝ) (b : ℝ) with hab | hab
    · rw [min_eq_left hab]
      have h1 : -(a : ℝ) / 2 ≤ z + (b : ℝ) / 2 := by linarith
      -- Case split on `z` vs `(b - a) / 2`
      rcases le_total z (((b : ℝ) - (a : ℝ)) / 2) with hz1 | hz1
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [min_eq_right hab]
      rcases le_total z (((a : ℝ) - (b : ℝ)) / 2) with hz1 | hz1
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos hz]
    rcases le_total (a : ℝ) (b : ℝ) with hab | hab
    · rw [min_eq_left hab]
      rcases le_total (-z) (((b : ℝ) - (a : ℝ)) / 2) with hz1 | hz1
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [min_eq_right hab]
      rcases le_total (-z) (((a : ℝ) - (b : ℝ)) / 2) with hz1 | hz1
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- Exact integral of `trapezoid a b` over `[-k/2, k/2]` equals `B_{min(a,b), max(a,b)}(k)`. -/
lemma setIntegral_trapezoid_eq_rectangleTrapezoidIntegral (a b k : ℕ) :
    ∫ z in Set.Icc (-(k : ℝ) / 2) ((k : ℝ) / 2), trapezoid a b z =
      rectangleTrapezoidIntegral (min a b) (max a b) (k : ℤ) := by
  let a' := min a b
  let b' := max a b
  have ha'b' : a' ≤ b' := min_le_max
  have hsum : (a : ℝ) + (b : ℝ) = (a' : ℝ) + (b' : ℝ) := by
    dsimp only [a', b']
    rcases le_total a b with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] <;> ring
  have hmin : min (a : ℝ) (b : ℝ) = (a' : ℝ) := by
    dsimp only [a']
    rcases le_total a b with h | h
    · rw [min_eq_left (by exact_mod_cast h), min_eq_left h]
    · rw [min_eq_right (by exact_mod_cast h), min_eq_right h]
  have htrap : ∀ z : ℝ, trapezoid a b z =
      max 0 (min (a' : ℝ) (((a' : ℝ) + (b' : ℝ)) / 2 - |z|)) := by
    intro z; unfold trapezoid; rw [hmin, hsum]
  -- Evaluate `4 * ∫_{-k/2}^{k/2} trapezoid` and compare with `four_mul_rectangleTrapezoidIntegral_eq`!
  suffices h4 : 4 * (∫ z in Set.Icc (-(k : ℝ) / 2) ((k : ℝ) / 2), trapezoid a b z) =
      4 * ((a' : ℝ) * (b' : ℝ)) - (max ((a' : ℝ) + (b' : ℝ) - (k : ℝ)) 0) ^ 2 +
        (max ((b' : ℝ) - (a' : ℝ) - (k : ℝ)) 0) ^ 2 by
    have hB := four_mul_rectangleTrapezoidIntegral_eq a' b' (k : ℤ)
    have hM4 : (rectangleMassFour a' b' (k : ℤ) : ℝ) =
        4 * ((a' : ℝ) * (b' : ℝ)) - (max ((a' : ℝ) + (b' : ℝ) - (k : ℝ)) 0) ^ 2 +
          (max ((b' : ℝ) - (a' : ℝ) - (k : ℝ)) 0) ^ 2 := by
      have hdef : rectangleMassFour a' b' (k : ℤ) =
          4 * (a' : ℤ) * (b' : ℤ) - (max ((a' : ℤ) + (b' : ℤ) - (k : ℤ)) 0) ^ 2 +
            (max ((b' : ℤ) - (a' : ℤ) - (k : ℤ)) 0) ^ 2 := rfl
      rw [hdef]; push_cast; ring
    linarith
  -- By evenness, `∫_{-k/2}^{k/2} T(z) dz = 2 ∫_0^{k/2} max 0 (min a' ((a'+b')/2 - z)) dz`
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hcont : Continuous (trapezoid a b) := by
    unfold trapezoid
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hsymm : ∫ z in Set.Icc (-(k : ℝ) / 2) ((k : ℝ) / 2), trapezoid a b z =
      2 * ∫ z in (0 : ℝ)..((k : ℝ) / 2), max 0 (min (a' : ℝ) (((a' : ℝ) + (b' : ℝ)) / 2 - z)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-(k : ℝ) / 2) 0)
      (hcont.intervalIntegrable (μ := volume) 0 ((k : ℝ) / 2))).symm
    rw [hsplit]
    have hneg' : ∫ z in (-(k : ℝ) / 2)..0, trapezoid a b z = ∫ z in (0 : ℝ)..((k : ℝ) / 2), trapezoid a b z := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (k : ℝ) / 2) (trapezoid a b)
      simp only [neg_zero] at hcomp
      have heven : ∀ z, trapezoid a b (-z) = trapezoid a b z := fun z => by
        unfold trapezoid; rw [abs_neg]
      simp_rw [heven] at hcomp
      rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring]
      exact hcomp.symm
    rw [hneg']
    have hpos : ∫ z in (0 : ℝ)..((k : ℝ) / 2), trapezoid a b z =
        ∫ z in (0 : ℝ)..((k : ℝ) / 2), max 0 (min (a' : ℝ) (((a' : ℝ) + (b' : ℝ)) / 2 - z)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hk0] at hz
      rw [htrap z, abs_of_nonneg hz.1]
    rw [hpos]; ring
  rw [hsymm]
  -- Now evaluate `8 * ∫_0^{k/2} max 0 (min a' ((a'+b')/2 - z)) dz` via explicit antiderivative!
  -- Let `c₁ := (b' - a') / 2 ≥ 0` and `c₂ := (a' + b') / 2 ≥ c₁`.
  -- The integrand `g(z)` equals `a'` on `[0, c₁]`, `c₂ - z` on `[c₁, c₂]`, and `0` on `[c₂, ∞)`.
  -- Its antiderivative `G(z)` is:
  -- `G(z) = a' * b' / 2 - (max (c₂ - z) 0)^2 / 2 + (max (c₁ - z) 0)^2 / 2`!
  -- Check:
  -- - On `[0, c₁]`: `G'(z) = (c₂ - z) - (c₁ - z) = c₂ - c₁ = a'`!
  -- - On `[c₁, c₂]`: `G'(z) = c₂ - z`!
  -- - On `[c₂, ∞)`: `G'(z) = 0`!
  -- - At `z = 0`: `G(0) = a' * b' / 2 - c₂² / 2 + c₁² / 2 = a' * b' / 2 - ((a'+b')² - (b'-a')²) / 8 = 0`!
  let c₁ : ℝ := ((b' : ℝ) - (a' : ℝ)) / 2
  let c₂ : ℝ := ((a' : ℝ) + (b' : ℝ)) / 2
  have hc₁0 : 0 ≤ c₁ := by
    dsimp only [c₁]
    have hle : (a' : ℝ) ≤ (b' : ℝ) := by exact_mod_cast ha'b'
    linarith
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp only [c₁, c₂]
    linarith [Nat.cast_nonneg (α := ℝ) a']
  let G : ℝ → ℝ := fun z =>
    (a' : ℝ) * (b' : ℝ) / 2 - (max (c₂ - z) 0) ^ 2 / 2 + (max (c₁ - z) 0) ^ 2 / 2
  let g : ℝ → ℝ := fun z => max 0 (min (a' : ℝ) (c₂ - z))
  -- Prove `HasDerivAt (fun x => (max (c - x) 0)^2 / 2) (-max (c - z) 0) z` by 3-way trichotomy on `z` vs `c`!
  have hderiv_pos_sq : ∀ c z : ℝ,
      HasDerivAt (fun x : ℝ => (max (c - x) 0) ^ 2 / 2) (-max (c - z) 0) z := by
    intro c z
    rcases lt_trichotomy z c with hlt | rfl | hgt
    · -- `z < c`: locally equal to `(c - x)^2 / 2`
      have hloc : (fun x : ℝ => (max (c - x) 0) ^ 2 / 2) =ᶠ[𝓝 z] (fun x : ℝ => (c - x) ^ 2 / 2) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        have hx' : x < c := hx
        rw [max_eq_left (by linarith : 0 ≤ c - x)]
      have hd : HasDerivAt (fun x : ℝ => (c - x) ^ 2 / 2) (-(c - z)) z := by
        have h1 : HasDerivAt (fun x : ℝ => c - x) (-1) z := by
          convert (hasDerivAt_const z c).sub (hasDerivAt_id' z) using 1; ring
        have h2 := (h1.pow 2).div_const 2
        convert h2 using 1; ring
      rw [max_eq_left (by linarith : 0 ≤ c - z)]
      exact hd.congr_of_eventuallyEq hloc
    · -- `z = c`: derivative is `0` by `|((max (-t) 0)^2 / 2) / t| ≤ |t| / 2 → 0`
      rw [sub_self, max_self, neg_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ t : ℝ, t ≠ 0 →
          ‖t⁻¹ • ((max (z - (z + t)) 0) ^ 2 / 2 - (max (z - z) 0) ^ 2 / 2)‖ ≤ |t| / 2 := by
        intro t ht
        have hsimpl : t⁻¹ • ((max (z - (z + t)) 0) ^ 2 / 2 - (max (z - z) 0) ^ 2 / 2) =
            t⁻¹ * ((max (-t) 0) ^ 2 / 2) := by
          rw [sub_self, max_self, zero_pow two_ne_zero, zero_div, sub_zero,
              show z - (z + t) = -t by ring, smul_eq_mul]
        rw [hsimpl, Real.norm_eq_abs, abs_mul, abs_inv, abs_div,
            abs_of_nonneg (sq_nonneg (max (-t) 0)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hle : (max (-t) 0) ^ 2 ≤ |t| ^ 2 := by
          have hm : max (-t) 0 ≤ |t| := max_le (neg_le_abs t) (abs_nonneg t)
          exact pow_le_pow_left₀ (le_max_right _ _) hm 2
        have htpos : 0 < |t| := abs_pos.mpr ht
        calc |t|⁻¹ * ((max (-t) 0) ^ 2 / 2) ≤ |t|⁻¹ * (|t| ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (by norm_num)) (inv_nonneg.mpr htpos.le)
          _ = |t| / 2 := by field_simp [htpos.ne']
      refine squeeze_zero_norm' ?_ (by
        have h : Tendsto (fun t : ℝ => |t| / 2) (𝓝[≠] 0) (𝓝 (|0| / 2)) :=
          (continuous_abs.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbd t ht
    · -- `c < z`: locally `0`
      have hloc : (fun x : ℝ => (max (c - x) 0) ^ 2 / 2) =ᶠ[𝓝 z] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        have hx' : c < x := hx
        rw [max_eq_right (by linarith : c - x ≤ 0)]; simp
      rw [max_eq_right (by linarith : c - z ≤ 0), neg_zero]
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hloc
  have hderivG : ∀ z : ℝ, HasDerivAt G (g z) z := by
    intro z
    have hG := ((hasDerivAt_const z ((a' : ℝ) * (b' : ℝ) / 2)).sub (hderiv_pos_sq c₂ z)).add (hderiv_pos_sq c₁ z)
    have hder_eq : (0 - -max (c₂ - z) 0) + -max (c₁ - z) 0 = g z := by
      have ha'0 : (0 : ℝ) ≤ (a' : ℝ) := Nat.cast_nonneg a'
      have hdiff : c₂ - c₁ = (a' : ℝ) := by dsimp only [c₁, c₂]; ring
      dsimp only [g]
      rcases le_total c₂ z with h2 | h2
      · have h1 : c₁ ≤ z := le_trans hc₁₂ h2
        rw [max_eq_right (by linarith : c₂ - z ≤ 0), max_eq_right (by linarith : c₁ - z ≤ 0),
            min_eq_right (by linarith : c₂ - z ≤ (a' : ℝ)), max_eq_left (by linarith : c₂ - z ≤ 0)]
        ring
      · rcases le_total c₁ z with h1 | h1
        · rw [max_eq_left (by linarith : 0 ≤ c₂ - z), max_eq_right (by linarith : c₁ - z ≤ 0),
              min_eq_right (by linarith : c₂ - z ≤ (a' : ℝ)), max_eq_right (by linarith : 0 ≤ c₂ - z)]
          ring
        · rw [max_eq_left (by linarith : 0 ≤ c₂ - z), max_eq_left (by linarith : 0 ≤ c₁ - z),
              min_eq_left (by linarith : (a' : ℝ) ≤ c₂ - z), max_eq_right ha'0]
          linarith
    rwa [hder_eq] at hG
  have hcont_g : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hderivG z)
    (hcont_g.intervalIntegrable 0 ((k : ℝ) / 2))
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    rw [sub_zero, sub_zero, max_eq_left (by linarith : 0 ≤ c₂), max_eq_left hc₁0]
    dsimp only [c₁, c₂]; ring
  rw [hFTC, hG0, sub_zero]
  dsimp only [G, c₁, c₂]
  have hmax_div2 : ∀ u : ℝ, max (u / 2) 0 = max u 0 / 2 := fun u => by
    rcases le_total u 0 with h | h
    · rw [max_eq_right (by linarith), max_eq_right h, zero_div]
    · rw [max_eq_left (by linarith), max_eq_left h]
  have hm1 : max (((a' : ℝ) + (b' : ℝ)) / 2 - (k : ℝ) / 2) 0 =
      max ((a' : ℝ) + (b' : ℝ) - (k : ℝ)) 0 / 2 := by
    rw [← sub_div, hmax_div2]
  have hm2 : max (((b' : ℝ) - (a' : ℝ)) / 2 - (k : ℝ) / 2) 0 =
      max ((b' : ℝ) - (a' : ℝ) - (k : ℝ)) 0 / 2 := by
    rw [← sub_div, hmax_div2]
  rw [hm1, hm2]
  ring

end TrapezoidConv

section SymRearrAndPeakEPI

/-- Given a finitely supported `P : GroupPMF ℤ`, extract a sorted enumeration of its support
    in decreasing order of probability mass. -/
lemma exists_sorted_support (P : GroupPMF ℤ) (hfin : P.HasFiniteSupport) :
    ∃ (n : ℕ) (e : Fin n → ℤ),
      0 < n ∧
      Function.Injective e ∧
      (∀ z : ℤ, P.pmf z ≠ 0 → ∃ i : Fin n, e i = z) ∧
      (∀ i : Fin n, 0 < P.pmf (e i)) ∧
      Antitone (fun i : Fin n => P.pmf (e i)) := by
  classical
  let S : Finset ℤ := hfin.toFinset
  have hS_iff : ∀ z : ℤ, z ∈ S ↔ P.pmf z ≠ 0 := by
    intro z; simp only [S, Set.Finite.mem_toFinset, GroupPMF.support, Set.mem_setOf_eq]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (P.nonneg z) (Ne.symm h)⟩
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ z : ℤ, P.pmf z = 0 := by
      intro z; by_contra hne
      have := (hS_iff z).mpr hne
      rw [h] at this; exact Finset.notMem_empty z this
    have := P.tsum_one
    simp_rw [h0, tsum_zero] at this
    norm_num at this
  -- Sort `S.toList` by decreasing `P.pmf`
  let L : List ℤ := S.toList.mergeSort (fun x y => decide (P.pmf y ≤ P.pmf x))
  have hperm : L.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList S)
  have hlen : 0 < L.length := by
    rw [hperm.length_eq, Finset.length_toList]
    exact Finset.card_pos.mpr hS_ne
  refine ⟨L.length, fun i => L[i], hlen, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  · intro z hz
    have hmem : z ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr ((hS_iff z).mpr hz))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨k, hk⟩, rfl⟩
  · intro i
    have hmem : L[i] ∈ S := Finset.mem_toList.mp (hperm.mem_iff.mp (List.getElem_mem i.isLt))
    exact lt_of_le_of_ne (P.nonneg _) (Ne.symm ((hS_iff _).mp hmem))
  · -- Antitone from `List.pairwise_mergeSort`
    have hpair : L.Pairwise (fun x y => decide (P.pmf y ≤ P.pmf x) = true) :=
      List.pairwise_mergeSort (by
        intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab)
        (by
          intro a b
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact le_total _ _) _
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h := List.pairwise_iff_getElem.mp hpair i.1 j.1 i.isLt j.isLt hlt
      exact of_decide_eq_true h

/-- Step jump `δ_i = w_i - w_{i+1}` (with `w_n = 0`) for an antitone sequence `w : Fin n → ℝ`. -/
def stepJump {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then w i - w ⟨i.1 + 1, h⟩ else w i

lemma stepJump_nonneg {n : ℕ} {w : Fin n → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hanti : Antitone w) (i : Fin n) :
    0 ≤ stepJump w i := by
  unfold stepJump
  split_ifs with h
  · have : w ⟨i.1 + 1, h⟩ ≤ w i := hanti (by show i.1 ≤ i.1 + 1; omega)
    linarith
  · exact hw0 i

/-- Telescoping identity: `∑_{i ≥ j} stepJump w i = w j`. -/
lemma sum_stepJump_tail {n : ℕ} (w : Fin n → ℝ) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i), stepJump w i = w j := by
  -- Induction on `n - 1 - j.1`
  suffices h : ∀ d : ℕ, ∀ j : Fin n, n - 1 - j.1 = d →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i), stepJump w i = w j from
    h (n - 1 - j.1) j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hj_last : ¬ (j.1 + 1 < n) := by omega
    have hfilt : Finset.univ.filter (fun i : Fin n => j ≤ i) = {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hle => Fin.ext (by have := i.isLt; omega), fun heq => heq ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    unfold stepJump; simp [hj_last]
  | succ d ih =>
    intro j hj
    have hj_lt : j.1 + 1 < n := by omega
    let j' : Fin n := ⟨j.1 + 1, hj_lt⟩
    have hfilt : Finset.univ.filter (fun i : Fin n => j ≤ i) =
        insert j (Finset.univ.filter (fun i : Fin n => j' ≤ i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, j']
      exact ⟨fun hle => by
        rcases eq_or_lt_of_le hle with h | h
        · left; exact (Fin.ext h).symm
        · right; omega,
        fun h => by rcases h with rfl | h <;> omega⟩
    have hnot : j ∉ Finset.univ.filter (fun i : Fin n => j' ≤ i) := by
      simp [Fin.le_def, j']
    rw [hfilt, Finset.sum_insert hnot, ih j' (by dsimp only [j']; omega)]
    unfold stepJump; simp [hj_lt, j']

lemma sum_stepJump_all {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    ∑ i : Fin n, stepJump w i = w ⟨0, hn⟩ := by
  have h := sum_stepJump_tail w ⟨0, hn⟩
  have hfilt : Finset.univ.filter (fun i : Fin n => (⟨0, hn⟩ : Fin n) ≤ i) = Finset.univ := by
    ext i; simp [Fin.le_def]
  rwa [hfilt] at h

/-- Weighted sum identity: `∑_i (i + 1) * stepJump w i = ∑_j w j`. -/
lemma sum_mul_stepJump {n : ℕ} (w : Fin n → ℝ) :
    ∑ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) * stepJump w i = ∑ j : Fin n, w j := by
  calc ∑ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) * stepJump w i
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), stepJump w i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun j : Fin n => j ≤ i)).card = i.1 + 1 := by
          have heq : Finset.univ.filter (fun j : Fin n => j ≤ i) =
              (Finset.range (i.1 + 1)).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; have := i.isLt; omega⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.le_def]
            exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
              fun ⟨m, hm, hmj⟩ => by have : m = j.1 := congrArg Fin.val hmj; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
        exact_mod_cast hcard.symm
    _ = ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i), stepJump w i := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
    _ = ∑ j : Fin n, w j := Finset.sum_congr rfl fun j _ => sum_stepJump_tail w j

/-- Symmetric decreasing rearrangement PDF from an antitone probability vector `w : Fin n → ℝ`. -/
noncomputable def symRearrPDF {n : ℕ} (w : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin n, stepJump w i * intervalInd (i.1 + 1) z

/-- Exact value of `symRearrPDF w z` on the `j`-th shell `(j/2, (j+1)/2)`: it equals `w j`! -/
lemma symRearrPDF_on_shell {n : ℕ} (w : Fin n → ℝ) (j : Fin n) {z : ℝ}
    (hz1 : (j.1 : ℝ) / 2 < |z|) (hz2 : |z| < ((j.1 + 1 : ℕ) : ℝ) / 2) :
    symRearrPDF w z = w j := by
  unfold symRearrPDF
  have hterm : ∀ i : Fin n, stepJump w i * intervalInd (i.1 + 1) z =
      if j ≤ i then stepJump w i else 0 := by
    intro i
    unfold intervalInd
    by_cases hji : j ≤ i
    · have hle : |z| ≤ ((i.1 + 1 : ℕ) : ℝ) / 2 := by
        have h1 : ((j.1 + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hji
        linarith
      have hmem : z ∈ Set.Icc (-((i.1 + 1 : ℕ) : ℝ) / 2) (((i.1 + 1 : ℕ) : ℝ) / 2) := by
        rw [Set.mem_Icc]
        have := abs_le.mp hle
        exact ⟨by linarith, this.2⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (fun h => absurd hji h), mul_one]
    · have hij : i.1 + 1 ≤ j.1 := by
        have : ¬ j.1 ≤ i.1 := hji; omega
      have hgt : ((i.1 + 1 : ℕ) : ℝ) / 2 < |z| := by
        have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
        linarith
      have hnot : z ∉ Set.Icc (-((i.1 + 1 : ℕ) : ℝ) / 2) (((i.1 + 1 : ℕ) : ℝ) / 2) := by
        rw [Set.mem_Icc]; rintro ⟨h1, h2⟩
        have : |z| ≤ ((i.1 + 1 : ℕ) : ℝ) / 2 := abs_le.mpr ⟨by linarith, h2⟩
        linarith
      rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.mpr (fun h => absurd h hji), mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  exact sum_stepJump_tail w j

lemma symRearrPDF_eq_zero_of_gt {n : ℕ} (w : Fin n → ℝ) {z : ℝ} (hz : (n : ℝ) / 2 < |z|) :
    symRearrPDF w z = 0 := by
  unfold symRearrPDF
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold intervalInd
  have hnot : z ∉ Set.Icc (-((i.1 + 1 : ℕ) : ℝ) / 2) (((i.1 + 1 : ℕ) : ℝ) / 2) := by
    rw [Set.mem_Icc]; rintro ⟨h1, h2⟩
    have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have : |z| ≤ ((i.1 + 1 : ℕ) : ℝ) / 2 := abs_le.mpr ⟨by linarith, h2⟩
    linarith
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Construct the `Density 1` for `symRearrPDF w`. -/
noncomputable def symRearrDensity {n : ℕ} (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hanti : Antitone w) (hsum : ∑ i : Fin n, w i = 1) : Density 1 where
  pdf x := symRearrPDF w (x 0)
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (stepJump_nonneg hw0 hanti i) (intervalInd_nonneg _ _)
  integrable := by
    rw [InfoTheory.Bridge.integrable_fin1_iff (symRearrPDF w)]
    exact integrable_sum_finset _ _ fun i _ => (integrable_intervalInd (i.1 + 1)).const_mul _
  integral_one := by
    rw [InfoTheory.Bridge.integral_fin1_eq (symRearrPDF w)]
    unfold symRearrPDF
    rw [integral_sum_finset _ _ fun i _ => (integrable_intervalInd (i.1 + 1)).const_mul _]
    simp_rw [integral_const_mul, integral_intervalInd]
    have hcomm : ∑ i : Fin n, stepJump w i * ((i.1 + 1 : ℕ) : ℝ) =
        ∑ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) * stepJump w i :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, sum_mul_stepJump, hsum]

/-- `symRearrDensity` has finite second moment (compactly supported and bounded). -/
lemma hasFiniteSecondMoment_symRearr {n : ℕ} (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hanti : Antitone w) (hsum : ∑ i : Fin n, w i = 1) :
    HasFiniteSecondMoment (symRearrDensity w hw0 hanti hsum) := by
  unfold HasFiniteSecondMoment
  have hrew : (fun x : Fin 1 → ℝ => (∑ i : Fin 1, (x i) ^ 2) * (symRearrDensity w hw0 hanti hsum).pdf x) =
      fun x : Fin 1 → ℝ => (x 0) ^ 2 * symRearrPDF w (x 0) := by
    funext x; simp [symRearrDensity]
  rw [hrew, InfoTheory.Bridge.integrable_fin1_iff (fun t : ℝ => t ^ 2 * symRearrPDF w t)]
  -- Bound by `((n/2)^2) * symRearrPDF w t`!
  have hpdf_int : Integrable (symRearrPDF w) volume :=
    integrable_sum_finset Finset.univ (fun i t => stepJump w i * intervalInd (i.1 + 1) t)
      fun i _ => (integrable_intervalInd (i.1 + 1)).const_mul _
  refine Integrable.mono' (hpdf_int.const_mul (((n : ℝ) / 2) ^ 2))
    (((continuous_pow 2).aestronglyMeasurable).mul hpdf_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  have hnn : 0 ≤ symRearrPDF w t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (stepJump_nonneg hw0 hanti i) (intervalInd_nonneg _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) hnn)]
  by_cases ht : |t| ≤ (n : ℝ) / 2
  · have hsq : t ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    exact mul_le_mul_of_nonneg_right hsq hnn
  · push Not at ht
    rw [symRearrPDF_eq_zero_of_gt w ht, mul_zero, mul_zero]

/-- `symRearrDensity` has finite differential entropy equal to `∑ i, entTerm (w i)`. -/
lemma diffEntropy_symRearr {n : ℕ} (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hanti : Antitone w) (hsum : ∑ i : Fin n, w i = 1) :
    HasFiniteDiffEntropy (symRearrDensity w hw0 hanti hsum) ∧
      diffEntropy (symRearrDensity w hw0 hanti hsum) = ∑ i : Fin n, entTerm (w i) := by
  let g : ℝ → ℝ := fun t => entTerm (symRearrPDF w t)
  let g_shell : ℝ → ℝ := fun t =>
    ∑ j : Fin n,
      (Set.indicator (Set.Ioo ((j.1 : ℝ) / 2) (((j.1 + 1 : ℕ) : ℝ) / 2)) (fun _ => entTerm (w j)) t +
       Set.indicator (Set.Ioo (-((j.1 + 1 : ℕ) : ℝ) / 2) (-(j.1 : ℝ) / 2)) (fun _ => entTerm (w j)) t)
  have hae : g =ᵐ[volume] g_shell := by
    let S_bad : Set ℝ := ⋃ k ∈ (Finset.range (n + 1) : Set ℕ), ({((k : ℝ) / 2), -((k : ℝ) / 2)} : Set ℝ)
    have hfin_bad : S_bad.Finite :=
      (Finset.finite_toSet _).biUnion fun _ _ => Set.Finite.insert _ (Set.finite_singleton _)
    have hmeas0 : volume S_bad = 0 := hfin_bad.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hmeas0] with t ht
    have hne : ∀ k : ℕ, k ≤ n → |t| ≠ (k : ℝ) / 2 := by
      intro k hk heq
      apply ht
      refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) ?_
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at heq; left; exact heq
      · rw [abs_of_nonpos ht0] at heq; right; exact Set.mem_singleton_iff.mpr (by linarith)
    by_cases hlt : |t| < (n : ℝ) / 2
    · -- `⌊2 |t|⌋₊ < n`, so `|t|` lies strictly in `(j/2, (j+1)/2)` for `j = ⌊2 |t|⌋₊`
      let j_nat : ℕ := Nat.floor (2 * |t|)
      have hj_lt : j_nat < n := by
        rw [Nat.floor_lt (by positivity)]; linarith
      let j₀ : Fin n := ⟨j_nat, hj_lt⟩
      have hj1 : (j₀.1 : ℝ) / 2 < |t| := by
        have hle : (j₀.1 : ℝ) ≤ 2 * |t| := Nat.floor_le (by positivity)
        have hne' := hne j₀.1 (by omega)
        have : (j₀.1 : ℝ) / 2 ≤ |t| := by linarith
        exact lt_of_le_of_ne this hne'.symm
      have hj2 : |t| < ((j₀.1 + 1 : ℕ) : ℝ) / 2 := by
        have hlt' : 2 * |t| < (j₀.1 : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast; linarith
      dsimp only [g, g_shell]
      rw [symRearrPDF_on_shell w j₀ hj1 hj2]
      rw [Finset.sum_eq_single j₀]
      · rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at hj1 hj2
          have hpos : t ∈ Set.Ioo ((j₀.1 : ℝ) / 2) (((j₀.1 + 1 : ℕ) : ℝ) / 2) := ⟨hj1, hj2⟩
          have hneg : t ∉ Set.Ioo (-((j₀.1 + 1 : ℕ) : ℝ) / 2) (-(j₀.1 : ℝ) / 2) := by
            rintro ⟨_, h2⟩; linarith [show (0 : ℝ) ≤ (j₀.1 : ℝ) / 2 by positivity]
          rw [Set.indicator_of_mem hpos, Set.indicator_of_notMem hneg, add_zero]
        · rw [abs_of_nonpos ht0] at hj1 hj2
          have hpos : t ∉ Set.Ioo ((j₀.1 : ℝ) / 2) (((j₀.1 + 1 : ℕ) : ℝ) / 2) := by
            rintro ⟨h1, _⟩; linarith [show (0 : ℝ) ≤ (j₀.1 : ℝ) / 2 by positivity]
          have hneg : t ∈ Set.Ioo (-((j₀.1 + 1 : ℕ) : ℝ) / 2) (-(j₀.1 : ℝ) / 2) := ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_notMem hpos, Set.indicator_of_mem hneg, zero_add]
      · intro j _ hne_j
        have hnot1 : t ∉ Set.Ioo ((j.1 : ℝ) / 2) (((j.1 + 1 : ℕ) : ℝ) / 2) := by
          rintro ⟨ha, hb⟩
          have h1 : j.1 < j₀.1 + 1 := by
            have : (j.1 : ℝ) < ((j₀.1 + 1 : ℕ) : ℝ) := by linarith [le_abs_self t]
            exact_mod_cast this
          have h2 : j₀.1 < j.1 + 1 := by
            have : (j₀.1 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by
              have ht0 : 0 ≤ t := by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) / 2 by positivity]
              rw [abs_of_nonneg ht0] at hj1; linarith
            exact_mod_cast this
          exact hne_j (Fin.ext (by omega))
        have hnot2 : t ∉ Set.Ioo (-((j.1 + 1 : ℕ) : ℝ) / 2) (-(j.1 : ℝ) / 2) := by
          rintro ⟨ha, hb⟩
          have ht0 : t ≤ 0 := by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) / 2 by positivity]
          rw [abs_of_nonpos ht0] at hj1 hj2
          have h1 : j.1 < j₀.1 + 1 := by
            have : (j.1 : ℝ) < ((j₀.1 + 1 : ℕ) : ℝ) := by linarith
            exact_mod_cast this
          have h2 : j₀.1 < j.1 + 1 := by
            have : (j₀.1 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by linarith
            exact_mod_cast this
          exact hne_j (Fin.ext (by omega))
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · push Not at hlt
      have hgt : (n : ℝ) / 2 < |t| := lt_of_le_of_ne hlt (hne n le_rfl).symm
      dsimp only [g, g_shell]
      rw [symRearrPDF_eq_zero_of_gt w hgt, entTerm_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hjle : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt
      have hnot1 : t ∉ Set.Ioo ((j.1 : ℝ) / 2) (((j.1 + 1 : ℕ) : ℝ) / 2) := by
        rintro ⟨ha, hb⟩
        have ht0 : 0 ≤ t := by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) / 2 by positivity]
        rw [abs_of_nonneg ht0] at hgt; linarith
      have hnot2 : t ∉ Set.Ioo (-((j.1 + 1 : ℕ) : ℝ) / 2) (-(j.1 : ℝ) / 2) := by
        rintro ⟨ha, hb⟩
        have ht0 : t ≤ 0 := by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) / 2 by positivity]
        rw [abs_of_nonpos ht0] at hgt; linarith
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero]
  have hint_shell : Integrable g_shell volume := by
    refine integrable_sum_finset _ _ fun j _ => Integrable.add ?_ ?_
    · exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    · exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  have hint_g : Integrable g volume := hint_shell.congr hae.symm
  have hval_shell : ∫ t : ℝ, g_shell t = ∑ j : Fin n, entTerm (w j) := by
    have hterm_int : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun t : ℝ =>
          Set.indicator (Set.Ioo ((j.1 : ℝ) / 2) (((j.1 + 1 : ℕ) : ℝ) / 2)) (fun _ => entTerm (w j)) t +
          Set.indicator (Set.Ioo (-((j.1 + 1 : ℕ) : ℝ) / 2) (-(j.1 : ℝ) / 2)) (fun _ => entTerm (w j)) t) volume :=
      fun j _ => Integrable.add
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo)
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo)
    dsimp only [g_shell]
    rw [integral_sum_finset Finset.univ _ hterm_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo)
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    have hle1 : (j.1 : ℝ) / 2 ≤ ((j.1 + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
    have hle2 : -((j.1 + 1 : ℕ) : ℝ) / 2 ≤ -(j.1 : ℝ) / 2 := by push_cast; linarith
    rw [Real.volume_real_Ioo_of_le hle1, Real.volume_real_Ioo_of_le hle2]
    push_cast; ring
  constructor
  · unfold HasFiniteDiffEntropy
    have hrew : (fun x : Fin 1 → ℝ => if (symRearrDensity w hw0 hanti hsum).pdf x ≤ 0 then 0 else
        -(symRearrDensity w hw0 hanti hsum).pdf x * Real.log ((symRearrDensity w hw0 hanti hsum).pdf x)) =
        fun x : Fin 1 → ℝ => g (x 0) := by
      funext x; rfl
    rw [hrew, InfoTheory.Bridge.integrable_fin1_iff g]
    exact hint_g
  · unfold diffEntropy
    have hrew : (fun x : Fin 1 → ℝ => if (symRearrDensity w hw0 hanti hsum).pdf x ≤ 0 then 0 else
        -(symRearrDensity w hw0 hanti hsum).pdf x * Real.log ((symRearrDensity w hw0 hanti hsum).pdf x)) =
        fun x : Fin 1 → ℝ => g (x 0) := by
      funext x; rfl
    rw [hrew, InfoTheory.Bridge.integral_fin1_eq g, integral_congr_ae hae, hval_shell]

/-- Convolution of two symmetric decreasing rearrangements is the exact finite nonnegative
    linear combination of trapezoids `∑_{i, j} δ_i η_j trapezoid (i+1) (j+1) z`. -/
lemma convDensity_symRearr_eq {n m : ℕ}
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hanti_w : Antitone w) (hsum_w : ∑ i : Fin n, w i = 1)
    (v : Fin m → ℝ) (hv0 : ∀ j, 0 ≤ v j) (hanti_v : Antitone v) (hsum_v : ∑ j : Fin m, v j = 1)
    (z : ℝ) :
    (InfoTheory.Bridge.convDensity (symRearrDensity w hw0 hanti_w hsum_w)
      (symRearrDensity v hv0 hanti_v hsum_v)).pdf (fun _ => z) =
      ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j * trapezoid (i.1 + 1) (j.1 + 1) z := by
  let fX := symRearrDensity w hw0 hanti_w hsum_w
  let fY := symRearrDensity v hv0 hanti_v hsum_v
  change ∫ x : Fin 1 → ℝ, fX.pdf x * fY.pdf ((fun _ => z) - x) = _
  have h1d : (fun x : Fin 1 → ℝ => fX.pdf x * fY.pdf ((fun _ => z) - x)) =
      fun x : Fin 1 → ℝ => symRearrPDF w (x 0) * symRearrPDF v (z - x 0) := by
    funext x; rfl
  rw [h1d, InfoTheory.Bridge.integral_fin1_eq (fun t : ℝ => symRearrPDF w t * symRearrPDF v (z - t))]
  unfold symRearrPDF
  have hprod : (fun t : ℝ => (∑ i : Fin n, stepJump w i * intervalInd (i.1 + 1) t) *
      (∑ j : Fin m, stepJump v j * intervalInd (j.1 + 1) (z - t))) =
      fun t : ℝ => ∑ i : Fin n, ∑ j : Fin m,
        (stepJump w i * stepJump v j) * (intervalInd (i.1 + 1) t * intervalInd (j.1 + 1) (z - t)) := by
    funext t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hprod]
  have hint_ij : ∀ i : Fin n, ∀ j : Fin m,
      Integrable (fun t : ℝ => (stepJump w i * stepJump v j) *
        (intervalInd (i.1 + 1) t * intervalInd (j.1 + 1) (z - t))) volume := by
    intro i j
    refine Integrable.const_mul ?_ _
    refine (integrable_intervalInd (i.1 + 1)).mono'
      (((integrable_intervalInd (i.1 + 1)).aestronglyMeasurable).mul
        (((integrable_intervalInd (j.1 + 1)).comp_sub_left z).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (intervalInd_nonneg _ _) (intervalInd_nonneg _ _))]
    calc intervalInd (i.1 + 1) t * intervalInd (j.1 + 1) (z - t)
        ≤ intervalInd (i.1 + 1) t * 1 :=
          mul_le_mul_of_nonneg_left (intervalInd_le_one _ _) (intervalInd_nonneg _ _)
      _ = intervalInd (i.1 + 1) t := mul_one _
  rw [integral_sum_finset _ _ fun i _ => integrable_sum_finset _ _ fun j _ => hint_ij i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_finset _ _ fun j _ => hint_ij i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_intervalInd_conv]

/-- Elementary layer-cake evaluation for a single value `x ∈ [0, 1]` and `ρ ∈ (0, 1]`:
    `∫ u in ρ..1, max (x - u) 0 / u = (if x ≤ ρ then 0 else x * ln x - x * ln ρ - x + ρ)`. -/
lemma integral_pos_sub_div_eq {x ρ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫ u in ρ..1, max (x - u) 0 / u =
      if x ≤ ρ then 0 else x * Real.log x - x * Real.log ρ - x + ρ := by
  split_ifs with hle
  · have hzero : ∀ u ∈ Set.uIcc ρ 1, max (x - u) 0 / u = 0 := by
      intro u hu; rw [Set.uIcc_of_le hρ1] at hu
      rw [max_eq_right (by linarith [hu.1]), zero_div]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  · push Not at hle
    have hxpos : 0 < x := lt_trans hρ0 hle
    have h1 : IntervalIntegrable (fun u : ℝ => max (x - u) 0 / u) volume ρ x := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuous_const.sub continuous_id).max continuous_const).continuousOn).div continuousOn_id fun u hu => ?_
      rw [Set.uIcc_of_le hle.le] at hu; exact (lt_of_lt_of_le hρ0 hu.1).ne'
    have h2 : IntervalIntegrable (fun u : ℝ => max (x - u) 0 / u) volume x 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuous_const.sub continuous_id).max continuous_const).continuousOn).div continuousOn_id fun u hu => ?_
      rw [Set.uIcc_of_le hx1] at hu; exact (lt_of_lt_of_le hxpos hu.1).ne'
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hpart2 : ∫ u in x..1, max (x - u) 0 / u = 0 := by
      have hzero : ∀ u ∈ Set.uIcc x 1, max (x - u) 0 / u = 0 := by
        intro u hu; rw [Set.uIcc_of_le hx1] at hu
        rw [max_eq_right (by linarith [hu.1]), zero_div]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have hpart1 : ∫ u in ρ..x, max (x - u) 0 / u = x * Real.log x - x * Real.log ρ - x + ρ := by
      have hcongr : ∀ u ∈ Set.uIcc ρ x, max (x - u) 0 / u = x * u⁻¹ - 1 := by
        intro u hu; rw [Set.uIcc_of_le hle.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hρ0 hu.1
        rw [max_eq_left (by linarith [hu.2])]
        field_simp [hu_pos.ne']
      rw [intervalIntegral.integral_congr hcongr]
      have hi1 : IntervalIntegrable (fun u : ℝ => x * u⁻¹) volume ρ x :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => by
          rw [Set.uIcc_of_le hle.le] at hu; exact (lt_of_lt_of_le hρ0 hu.1).ne')).intervalIntegrable
      have hi2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume ρ x := continuousOn_const.intervalIntegrable
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hρ0 hxpos, intervalIntegral.integral_const, smul_eq_mul, mul_one,
          Real.log_div hxpos.ne' hρ0.ne']
      ring
    rw [hpart1, hpart2, add_zero]

/-- Two-sided bound for `x ∈ [0, 1]` and `ρ ∈ (0, 1]`:
    `0 ≤ (-entTerm x - x * ln ρ - x + ρ) - ∫ u in ρ..1, max (x - u) 0 / u ≤ ρ`. -/
lemma integral_pos_sub_div_approx {x ρ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (-entTerm x - x * Real.log ρ - x + ρ) - ρ ≤ ∫ u in ρ..1, max (x - u) 0 / u ∧
    ∫ u in ρ..1, max (x - u) 0 / u ≤ -entTerm x - x * Real.log ρ - x + ρ := by
  rw [integral_pos_sub_div_eq hx0 hx1 hρ0 hρ1]
  split_ifs with hle
  · -- `0 ≤ x ≤ ρ`: need `0 ≤ -entTerm x - x ln ρ - x + ρ ≤ ρ`
    by_cases hx_zero : x = 0
    · subst hx_zero; simp [entTerm_zero]; linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
      unfold entTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hxpos))]
      have hlog_le : Real.log (x / ρ) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hρ0).mpr hle)
      have hlog_ge : 1 - ρ / x ≤ Real.log (x / ρ) := by
        have := Real.log_le_sub_one_of_pos (div_pos hρ0 hxpos)
        rw [Real.log_div hρ0.ne' hxpos.ne'] at this
        rw [Real.log_div hxpos.ne' hρ0.ne']
        linarith
      rw [Real.log_div hxpos.ne' hρ0.ne'] at hlog_le hlog_ge
      have h1 : x * (Real.log x - Real.log ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxpos.le hlog_le
      have h2 : x - ρ ≤ x * (Real.log x - Real.log ρ) := by
        have := mul_le_mul_of_nonneg_left hlog_ge hxpos.le
        have hEq : x * (1 - ρ / x) = x - ρ := by field_simp [hxpos.ne']
        linarith
      constructor <;> linarith
  · push Not at hle
    have hxpos : 0 < x := lt_trans hρ0 hle
    unfold entTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hxpos))]
    constructor <;> linarith

/-- **Step 1 of Theorem 1 (Peak-dependent two-summand discrete EPI, eq. (6))**:
    For finitely supported `P, Q : GroupPMF ℤ` with peak masses `p = sup P.pmf`, `q = sup Q.pmf`,
    `H(P * Q) ≥ ½ ln(e^{2 H(P)} + e^{2 H(Q)}) - R(√(p * q))`. -/
theorem peak_two_summand_epi (P Q : GroupPMF ℤ)
    (hPfin : P.HasFiniteSupport) (hQfin : Q.HasFiniteSupport)
    {p q : ℝ} (hp : ∀ x : ℤ, P.pmf x ≤ p) (hq : ∀ y : ℤ, Q.pmf y ≤ q)
    (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
        remainderR (Real.sqrt (p * q)) ≤ (P.conv Q).entropy := by
  classical
  -- Extract sorted supports of `P` and `Q`
  obtain ⟨n, eP, hn, heP_inj, heP_surj, heP_pos, heP_anti⟩ := exists_sorted_support P hPfin
  obtain ⟨m, eQ, hm, heQ_inj, heQ_surj, heQ_pos, heQ_anti⟩ := exists_sorted_support Q hQfin
  let w : Fin n → ℝ := fun i => P.pmf (eP i)
  let v : Fin m → ℝ := fun j => Q.pmf (eQ j)
  have hw0 : ∀ i, 0 ≤ w i := fun i => (heP_pos i).le
  have hv0 : ∀ j, 0 ≤ v j := fun j => (heQ_pos j).le
  -- `∑ w = 1` and `∑ v = 1`, `∑ entTerm w = H(P)` and `∑ entTerm v = H(Q)`
  let SP : Finset ℤ := Finset.univ.image eP
  let SQ : Finset ℤ := Finset.univ.image eQ
  have hPout : ∀ z : ℤ, z ∉ SP → P.pmf z = 0 := by
    intro z hz; by_contra hne
    obtain ⟨i, rfl⟩ := heP_surj z hne
    exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hQout : ∀ z : ℤ, z ∉ SQ → Q.pmf z = 0 := by
    intro z hz; by_contra hne
    obtain ⟨j, rfl⟩ := heQ_surj z hne
    exact hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hsum_w : ∑ i : Fin n, w i = 1 := by
    rw [← P.tsum_one, tsum_eq_sum (s := SP) hPout, Finset.sum_image (fun a _ b _ h => heP_inj h)]
  have hsum_v : ∑ j : Fin m, v j = 1 := by
    rw [← Q.tsum_one, tsum_eq_sum (s := SQ) hQout, Finset.sum_image (fun a _ b _ h => heQ_inj h)]
  have hHP : P.entropy = ∑ i : Fin n, entTerm (w i) := by
    rw [entropy_eq_finset_sum P hPout, Finset.sum_image (fun a _ b _ h => heP_inj h)]
  have hHQ : Q.entropy = ∑ j : Fin m, entTerm (v j) := by
    rw [entropy_eq_finset_sum Q hQout, Finset.sum_image (fun a _ b _ h => heQ_inj h)]
  have hp_ge : w ⟨0, hn⟩ ≤ p := hp (eP ⟨0, hn⟩)
  have hq_ge : v ⟨0, hm⟩ ≤ q := hq (eQ ⟨0, hm⟩)
  have hp_pos : 0 < p := lt_of_lt_of_le (heP_pos ⟨0, hn⟩) hp_ge
  have hq_pos : 0 < q := lt_of_lt_of_le (heQ_pos ⟨0, hm⟩) hq_ge
  -- Construct `f_X, f_Y` and `f = f_X * f_Y`
  let fX := symRearrDensity w hw0 heP_anti hsum_w
  let fY := symRearrDensity v hv0 heQ_anti hsum_v
  let f := InfoTheory.Bridge.convDensity fX fY
  let f1 : ℝ → ℝ := fun z => f.pdf (fun _ => z)
  have hf1_eq : ∀ z : ℝ, f1 z =
      ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j * trapezoid (i.1 + 1) (j.1 + 1) z :=
    convDensity_symRearr_eq w hw0 heP_anti hsum_w v hv0 heQ_anti hsum_v
  -- `f1` is continuous, nonnegative, bounded by `1`, and vanishes outside `[-M, M]` where `M = (n + m) / 2`
  let M : ℝ := ((n : ℝ) + (m : ℝ)) / 2
  have hMpos : 0 < M := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hf1_cont : Continuous f1 := by
    have hrew : f1 = fun z => ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j * trapezoid (i.1 + 1) (j.1 + 1) z :=
      funext hf1_eq
    rw [hrew]
    refine continuous_sum_finset _ _ fun i _ => continuous_sum_finset _ _ fun j _ => ?_
    refine continuous_const.mul ?_
    change Continuous (fun z : ℝ => max 0 (min (min ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ))
      ((((i.1 + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) / 2 - |z|)))
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hf1_nonneg : ∀ z : ℝ, 0 ≤ f1 z := fun z => f.nonneg (fun _ => z)
  have hf1_le_one : ∀ z : ℝ, f1 z ≤ 1 := by
    intro z
    rw [hf1_eq z]
    -- `trapezoid (i+1) (j+1) z ≤ min (i+1) (j+1) ≤ i + 1`, so `∑_i ∑_j δ_i η_j trap ≤ (∑_i (i+1) δ_i)(∑_j η_j) = 1 * v_0 ≤ 1`!
    calc ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j * trapezoid (i.1 + 1) (j.1 + 1) z
        ≤ ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j * ((i.1 + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (stepJump_nonneg hw0 heP_anti i) (stepJump_nonneg hv0 heQ_anti j))
          unfold trapezoid
          exact max_le (by positivity) (le_trans (min_le_left _ _) (min_le_left _ _))
      _ = (∑ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) * stepJump w i) * (∑ j : Fin m, stepJump v j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 * v ⟨0, hm⟩ := by rw [sum_mul_stepJump, hsum_w, sum_stepJump_all hm]
      _ ≤ 1 := by linarith [hq_ge, hq1]
  have hf1_zero_out : ∀ z : ℝ, M < |z| → f1 z = 0 := by
    intro z hz
    rw [hf1_eq z]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have htrap0 : trapezoid (i.1 + 1) (j.1 + 1) z = 0 := by
      unfold trapezoid
      have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt
      have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt
      have hneg : (((i.1 + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) / 2 - |z| ≤ 0 := by
        dsimp only [M] at hz; linarith
      exact max_eq_left (le_trans (min_le_right _ _) hneg)
    rw [htrap0, mul_zero]
  -- `f` has finite differential entropy (bounded continuous compactly supported!)
  have hf_ent : HasFiniteDiffEntropy f := by
    unfold HasFiniteDiffEntropy
    have hrew : (fun x : Fin 1 → ℝ => if f.pdf x ≤ 0 then 0 else -f.pdf x * Real.log (f.pdf x)) =
        fun x : Fin 1 → ℝ => entTerm (f1 (x 0)) := by
      funext x; rfl
    rw [hrew, InfoTheory.Bridge.integrable_fin1_iff (fun z : ℝ => entTerm (f1 z))]
    have hcont_ent : Continuous (fun z : ℝ => entTerm (f1 z)) := by
      have h1 : Continuous (fun u : ℝ => if u ≤ 0 then 0 else -u * Real.log u) := by
        -- `u ↦ -u * log u` is continuous on `ℝ` since `0 * log 0 = 0`, and `if u ≤ 0 then 0 else -u * log u`
        -- equals `-(max u 0) * Real.log (max u 0)`!
        have heq : (fun u : ℝ => if u ≤ 0 then 0 else -u * Real.log u) =
            fun u : ℝ => -(max u 0 * Real.log (max u 0)) := by
          funext u; split_ifs with h
          · rw [max_eq_right h]; simp
          · push Not at h; rw [max_eq_left h.le]; ring
        rw [heq]
        exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg
      exact h1.comp hf1_cont
    have hsupp : Function.support (fun z : ℝ => entTerm (f1 z)) ⊆ Set.Icc (-M) M := by
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hnot
      apply hz
      have hgt : M < |z| := by
        rw [Set.mem_Icc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
      rw [hf1_zero_out z hgt, entTerm_zero]
    have hind : (fun z : ℝ => entTerm (f1 z)) = Set.indicator (Set.Icc (-M) M) (fun z : ℝ => entTerm (f1 z)) := by
      funext z
      by_cases hz : z ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        by_contra hne
        exact hz (hsupp (Function.mem_support.mpr hne))
    rw [hind]
    exact (hcont_ent.integrableOn_Icc (a := -M) (b := M)).integrable_indicator measurableSet_Icc
  -- Apply Shannon's continuous EPI (`InfoTheory.Bridge.entropyPower_add_ge`)!
  have hfX_ent := (diffEntropy_symRearr w hw0 heP_anti hsum_w).1
  have hfY_ent := (diffEntropy_symRearr v hv0 heQ_anti hsum_v).1
  have hfX_h := (diffEntropy_symRearr w hw0 heP_anti hsum_w).2
  have hfY_h := (diffEntropy_symRearr v hv0 heQ_anti hsum_v).2
  have hfX_m2 := hasFiniteSecondMoment_symRearr w hw0 heP_anti hsum_w
  have hfY_m2 := hasFiniteSecondMoment_symRearr v hv0 heQ_anti hsum_v
  have hepi := InfoTheory.Bridge.entropyPower_add_ge fX fY hfX_ent hfY_ent hf_ent hfX_m2 hfY_m2
  have hcont_epi : (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) ≤
      diffEntropy f := by
    unfold entropyPower at hepi
    simp only [Nat.cast_one, div_one] at hepi
    have hcpos : 0 < 1 / (2 * Real.pi * Real.exp 1) := by positivity
    rw [← mul_add] at hepi
    have hexp_le : Real.exp (2 * diffEntropy fX) + Real.exp (2 * diffEntropy fY) ≤
        Real.exp (2 * diffEntropy f) := le_of_mul_le_mul_left hepi hcpos
    rw [hfX_h, hfY_h, ← hHP, ← hHQ] at hexp_le
    have hlog := Real.log_le_log (by positivity) hexp_le
    rw [Real.log_exp] at hlog
    linarith
  -- Step 1b: Key mass-concentration bound `L_s(k) ≤ min(F(k) + p * q / 4, F(k + 1))`
  let s := P.conv Q
  let SS : Finset ℤ := (SP ×ˢ SQ).image (fun p => p.1 + p.2)
  have hs_out : ∀ z : ℤ, z ∉ SS → s.pmf z = 0 := by
    intro z hz
    dsimp only [s]
    rw [conv_pmf_eq]
    have hall : ∀ x : ℤ, P.pmf x * Q.pmf (z - x) = 0 := by
      intro x
      by_cases hx : x ∈ SP
      · by_cases hy : z - x ∈ SQ
        · exfalso; exact hz (Finset.mem_image.mpr ⟨(x, z - x), Finset.mem_product.mpr ⟨hx, hy⟩, by ring⟩)
        · rw [hQout (z - x) hy, mul_zero]
      · rw [hPout x hx, zero_mul]
    simp_rw [hall]; exact tsum_zero
  -- Express `s(z)` via top-level sets `A_i = {eP 0, ..., eP i}`, `B_j = {eQ 0, ..., eQ j}`
  let Aset : Fin n → Finset ℤ := fun i => (Finset.univ.filter (fun i' : Fin n => i' ≤ i)).image eP
  let Bset : Fin m → Finset ℤ := fun j => (Finset.univ.filter (fun j' : Fin m => j' ≤ j)).image eQ
  have hAcard : ∀ i : Fin n, (Aset i).card = i.1 + 1 := by
    intro i
    rw [Finset.card_image_of_injective _ heP_inj]
    have heq : Finset.univ.filter (fun i' : Fin n => i' ≤ i) =
        (Finset.range (i.1 + 1)).attach.image (fun r => ⟨r.1, by have := Finset.mem_range.mp r.2; have := i.isLt; omega⟩) := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.le_def]
      exact ⟨fun h => ⟨i'.1, by omega, Fin.ext rfl⟩,
        fun ⟨r, hr, heq⟩ => by have : r = i'.1 := congrArg Fin.val heq; omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
  have hBcard : ∀ j : Fin m, (Bset j).card = j.1 + 1 := by
    intro j
    rw [Finset.card_image_of_injective _ heQ_inj]
    have heq : Finset.univ.filter (fun j' : Fin m => j' ≤ j) =
        (Finset.range (j.1 + 1)).attach.image (fun r => ⟨r.1, by have := Finset.mem_range.mp r.2; have := j.isLt; omega⟩) := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.le_def]
      exact ⟨fun h => ⟨j'.1, by omega, Fin.ext rfl⟩,
        fun ⟨r, hr, heq⟩ => by have : r = j'.1 := congrArg Fin.val heq; omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
  have hP_layer : ∀ x : ℤ, P.pmf x = ∑ i : Fin n, if x ∈ Aset i then stepJump w i else 0 := by
    intro x
    by_cases hx : x ∈ SP
    · rcases Finset.mem_image.mp hx with ⟨i₀, _, rfl⟩
      have hmem : ∀ i : Fin n, (eP i₀ ∈ Aset i) ↔ i₀ ≤ i := by
        intro i; simp only [Aset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i', hi', heq⟩ => heP_inj heq ▸ hi', fun h => ⟨i₀, h, rfl⟩⟩
      simp_rw [hmem, ← Finset.sum_filter]
      exact (sum_stepJump_tail w i₀).symm
    · rw [hPout x hx]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : x ∉ Aset i := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨i', _, rfl⟩
        exact hx (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', rfl⟩)
      simp [hnot]
  have hQ_layer : ∀ y : ℤ, Q.pmf y = ∑ j : Fin m, if y ∈ Bset j then stepJump v j else 0 := by
    intro y
    by_cases hy : y ∈ SQ
    · rcases Finset.mem_image.mp hy with ⟨j₀, _, rfl⟩
      have hmem : ∀ j : Fin m, (eQ j₀ ∈ Bset j) ↔ j₀ ≤ j := by
        intro j; simp only [Bset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j', hj', heq⟩ => heQ_inj heq ▸ hj', fun h => ⟨j₀, h, rfl⟩⟩
      simp_rw [hmem, ← Finset.sum_filter]
      exact (sum_stepJump_tail v j₀).symm
    · rw [hQout y hy]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : y ∉ Bset j := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨j', _, rfl⟩
        exact hy (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩)
      simp [hnot]
  have hsum_K_le : ∀ K : Finset ℤ,
      ∑ z ∈ K, s.pmf z ≤
        min ((∫ z in Set.Icc (-(K.card : ℝ) / 2) ((K.card : ℝ) / 2), f1 z) + p * q / 4)
            (∫ z in Set.Icc (-((K.card + 1 : ℕ) : ℝ) / 2) (((K.card + 1 : ℕ) : ℝ) / 2), f1 z) := by
    intro K
    -- First express `∑_{z ∈ K} s(z) = ∑_{i, j} δ_i η_j * #{(x, y) ∈ A_i × B_j : x + y ∈ K}`
    have hK_eq : ∑ z ∈ K, s.pmf z =
        ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
          (((Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K)).card : ℝ) := by
      have hs_fin : ∀ z : ℤ, s.pmf z = ∑ x ∈ SP, P.pmf x * Q.pmf (z - x) := by
        intro z; dsimp only [s]; rw [conv_pmf_eq]
        exact tsum_eq_sum fun x hx => by rw [hPout x hx, zero_mul]
      calc ∑ z ∈ K, s.pmf z
          = ∑ z ∈ K, ∑ x ∈ SP, ∑ y ∈ SQ, if x + y = z then P.pmf x * Q.pmf y else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hs_fin z]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hy : z - x ∈ SQ
            · rw [Finset.sum_eq_single (z - x)]
              · simp
              · intro y _ hne; simp [show x + y ≠ z by omega]
              · intro h; exact absurd hy h
            · rw [hQout (z - x) hy, mul_zero]
              symm; refine Finset.sum_eq_zero fun y hy' => ?_
              have hne : x + y ≠ z := fun heq => hy (by rw [← heq]; ring_nf; exact hy')
              simp [hne]
        _ = ∑ x ∈ SP, ∑ y ∈ SQ, if x + y ∈ K then P.pmf x * Q.pmf y else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hm : x + y ∈ K
            · rw [Finset.sum_eq_single (x + y)] <;> simp [hm]
              intro z _ hne; exact fun h => absurd h.symm hne
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
              refine Finset.sum_eq_zero fun z hz => ?_
              exact ite_eq_right_iff.mpr (fun (heq : x + y = z) => absurd (heq ▸ hz) hm)
        _ = ∑ x ∈ SP, ∑ y ∈ SQ, ∑ i : Fin n, ∑ j : Fin m,
              if x + y ∈ K ∧ x ∈ Aset i ∧ y ∈ Bset j then stepJump w i * stepJump v j else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hP_layer x, hQ_layer y]
            by_cases hxy : x + y ∈ K
            · simp only [hxy, true_and, ite_true]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hi : x ∈ Aset i <;> by_cases hj : y ∈ Bset j <;> simp [hi, hj]
            · simp only [hxy, false_and, ite_false, Finset.sum_const_zero]
        _ = ∑ i : Fin n, ∑ j : Fin m, ∑ x ∈ SP, ∑ y ∈ SQ,
              if x + y ∈ K ∧ x ∈ Aset i ∧ y ∈ Bset j then stepJump w i * stepJump v j else 0 := by
            -- Swap `(x, y)` with `(i, j)`
            trans ∑ x ∈ SP, ∑ i : Fin n, ∑ y ∈ SQ, ∑ j : Fin m,
              if x + y ∈ K ∧ x ∈ Aset i ∧ y ∈ Bset j then stepJump w i * stepJump v j else 0
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            trans ∑ x ∈ SP, ∑ j : Fin m, ∑ y ∈ SQ,
              if x + y ∈ K ∧ x ∈ Aset i ∧ y ∈ Bset j then stepJump w i * stepJump v j else 0
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            exact Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
              (((Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K)).card : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_product']
            have hsub : (Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K) ⊆ SP ×ˢ SQ := by
              intro r hr
              have hr' := (Finset.mem_filter.mp hr).1
              rcases Finset.mem_product.mp hr' with ⟨h1, h2⟩
              rcases Finset.mem_image.mp h1 with ⟨i', _, hi'⟩
              rcases Finset.mem_image.mp h2 with ⟨j', _, hj'⟩
              exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi'⟩,
                Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj'⟩⟩
            have heq_f : (SP ×ˢ SQ).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K ∧ r.1 ∈ Aset i ∧ r.2 ∈ Bset j) =
                (Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_product]
              exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩,
                fun ⟨⟨h2, h3⟩, h1⟩ => ⟨Finset.mem_product.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h3⟩, h1⟩)), h1, h2, h3⟩⟩
            rw [← Finset.sum_filter, heq_f, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Also express `F(r) = ∑_{i, j} δ_i η_j B_{min(i+1,j+1), max(i+1,j+1)}(r)`
    have hF_eq : ∀ r : ℕ, ∫ z in Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2), f1 z =
        ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
          rectangleTrapezoidIntegral (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1)) (r : ℤ) := by
      intro r
      have hrew : f1 = fun z => ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j * trapezoid (i.1 + 1) (j.1 + 1) z :=
        funext hf1_eq
      rw [hrew]
      have hint_t : ∀ i : Fin n, ∀ j : Fin m,
          IntegrableOn (fun z : ℝ => stepJump w i * stepJump v j * trapezoid (i.1 + 1) (j.1 + 1) z)
            (Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2)) volume := by
        intro i j
        refine (Continuous.const_mul ?_ _).integrableOn_Icc
        unfold trapezoid
        exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
      rw [integral_sum_finset _ _ fun i _ => integrable_sum_finset _ _ fun j _ => hint_t i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sum_finset _ _ fun j _ => hint_t i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, setIntegral_trapezoid_eq_rectangleTrapezoidIntegral]
    -- Symmetric L-chain peeling bound for arbitrary `i, j` (swapping when `j + 1 < i + 1`)
    have hpeel_symm : ∀ (i : Fin n) (j : Fin m),
        (((Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K)).card : ℝ) ≤
          (rectangleMidpointSum (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1)) (K.card : ℤ) : ℝ) := by
      intro i j
      rcases le_total (i.1 + 1) (j.1 + 1) with hij | hji
      · rw [min_eq_left hij, max_eq_right hij]
        have hp := lchain_peeling_card_le (Aset i) (Bset j) K (by rw [hAcard i, hBcard j]; exact hij)
        rw [hAcard i, hBcard j] at hp
        exact_mod_cast hp
      · rw [min_eq_right hji, max_eq_left hji]
        have hp := lchain_peeling_card_le (Bset j) (Aset i) K (by rw [hAcard i, hBcard j]; exact hji)
        rw [hAcard i, hBcard j] at hp
        have hswap_card : ((Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K)).card =
            ((Bset j ×ˢ Aset i).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K)).card := by
          refine Finset.card_bij (fun r _ => (r.2, r.1)) ?_ ?_ ?_
          · intro ⟨x, y⟩ hr
            simp only [Finset.mem_filter, Finset.mem_product] at hr ⊢
            exact ⟨⟨hr.1.2, hr.1.1⟩, by rw [add_comm]; exact hr.2⟩
          · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.2 heq.1
          · intro ⟨y, x⟩ hr
            simp only [Finset.mem_filter, Finset.mem_product] at hr
            exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr.1.2, hr.1.1⟩, by rw [add_comm]; exact hr.2⟩, rfl⟩
        rw [hswap_card]
        exact_mod_cast hp
    -- Apply `hpeel_symm` and `rectangle_peeling_midpoint` to each `(i, j)`!
    rw [hK_eq, hF_eq K.card, hF_eq (K.card + 1)]
    refine le_min ?_ ?_
    · calc ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
              (((Aset i ×ˢ Bset j).filter (fun r : ℤ × ℤ => r.1 + r.2 ∈ K)).card : ℝ)
          ≤ ∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
              (rectangleTrapezoidIntegral (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1)) (K.card : ℤ) + 1 / 4) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (stepJump_nonneg hw0 heP_anti i) (stepJump_nonneg hv0 heQ_anti j))
            have hpeelR := hpeel_symm i j
            have hmid := (rectangle_peeling_midpoint (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1))
              (K.card : ℤ) min_le_max).2.1
            have hind_le : (if 0 < ((min (i.1 + 1) (j.1 + 1) : ℕ) : ℤ) + (max (i.1 + 1) (j.1 + 1) : ℕ) - (K.card : ℤ) ∧
                ((max (i.1 + 1) (j.1 + 1) : ℕ) : ℤ) - (min (i.1 + 1) (j.1 + 1) : ℕ) - (K.card : ℤ) ≤ 0 ∧
                (((min (i.1 + 1) (j.1 + 1) : ℕ) : ℤ) + (max (i.1 + 1) (j.1 + 1) : ℕ) - (K.card : ℤ)) % 2 = 1
                then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            linarith
        _ = (∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
              rectangleTrapezoidIntegral (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1)) (K.card : ℤ)) +
              (∑ i : Fin n, stepJump w i) * (∑ j : Fin m, stepJump v j) / 4 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (∑ i : Fin n, ∑ j : Fin m, stepJump w i * stepJump v j *
              rectangleTrapezoidIntegral (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1)) (K.card : ℤ)) +
              p * q / 4 := by
            rw [sum_stepJump_all hn, sum_stepJump_all hm]
            have : w ⟨0, hn⟩ * v ⟨0, hm⟩ ≤ p * q :=
              mul_le_mul hp_ge hq_ge (hv0 ⟨0, hm⟩) hp_pos.le
            linarith
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (stepJump_nonneg hw0 heP_anti i) (stepJump_nonneg hv0 heQ_anti j))
      have hpeelR := hpeel_symm i j
      have hmid := (rectangle_peeling_midpoint (min (i.1 + 1) (j.1 + 1)) (max (i.1 + 1) (j.1 + 1))
        (K.card : ℤ) min_le_max).2.2
      have hcast : ((K.card + 1 : ℕ) : ℤ) = (K.card : ℤ) + 1 := by omega
      rw [hcast]
      linarith
  -- Step 1c: Pointwise layer-cake inequality (eq. (5)):
  -- For every `u ∈ (0, 1]`, `∑_{z ∈ SS} max (s(z) - u) 0 - ∫_{[-M, M]} max (f1 z - u) 0 ≤ min (p * q / 4) u`
  have hlayer_pt : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (∑ z ∈ SS, max (s.pmf z - u) 0) - (∫ z in Set.Icc (-M) M, max (f1 z - u) 0) ≤
        min (p * q / 4) u := by
    intro u hu0 _
    let K : Finset ℤ := SS.filter (fun z => u < s.pmf z)
    have hsum_s : ∑ z ∈ SS, max (s.pmf z - u) 0 = (∑ z ∈ K, s.pmf z) - (K.card : ℝ) * u := by
      have h1 : ∑ z ∈ SS, max (s.pmf z - u) 0 = ∑ z ∈ K, (s.pmf z - u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · exact max_eq_left (by linarith)
        · push Not at h; exact max_eq_right (by linarith)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_s]
    -- For any `r : ℕ`, `∫_{[-M, M]} max (f1 z - u) 0 ≥ ∫_{[-r/2, r/2]} f1 z - r * u`
    have hF_lower : ∀ r : ℕ,
        (∫ z in Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2), f1 z) - (r : ℝ) * u ≤
          ∫ z in Set.Icc (-M) M, max (f1 z - u) 0 := by
      intro r
      -- Note `max (f1 z - u) 0 = 0` outside `[-M, M]` since `f1 z = 0 < u`, so
      -- `∫_{[-M, M]} max (f1 z - u) 0 = ∫_{[-R, R]} max (f1 z - u) 0` for `R = max M (r / 2)`!
      let R : ℝ := max M ((r : ℝ) / 2)
      have hMR : M ≤ R := le_max_left _ _
      have hrR : (r : ℝ) / 2 ≤ R := le_max_right _ _
      have hcont_m : Continuous (fun z : ℝ => max (f1 z - u) 0) :=
        (hf1_cont.sub continuous_const).max continuous_const
      have heq_R : ∫ z in Set.Icc (-M) M, max (f1 z - u) 0 = ∫ z in Set.Icc (-R) R, max (f1 z - u) 0 := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hzM : z ∈ Set.Icc (-M) M
        · have hzR : z ∈ Set.Icc (-R) R := ⟨by linarith [hzM.1, hMR], by linarith [hzM.2, hMR]⟩
          rw [Set.indicator_of_mem hzM, Set.indicator_of_mem hzR]
        · rw [Set.indicator_of_notMem hzM]
          by_cases hzR : z ∈ Set.Icc (-R) R
          · rw [Set.indicator_of_mem hzR]
            have hgt : M < |z| := by
              rw [Set.mem_Icc, not_and_or] at hzM
              rcases hzM with h1 | h2
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
              · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
            rw [hf1_zero_out z hgt, zero_sub, max_eq_right (by linarith)]
          · rw [Set.indicator_of_notMem hzR]
      rw [heq_R]
      have hsub : Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2) ⊆ Set.Icc (-R) R :=
        fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hmono := setIntegral_mono_set (hcont_m.integrableOn_Icc (a := -R) (b := R) (μ := volume))
        (Filter.Eventually.of_forall fun z => le_max_right _ _) (Filter.Eventually.of_forall hsub)
      have hpt : (∫ z in Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2), (f1 z - u)) ≤
          ∫ z in Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2), max (f1 z - u) 0 :=
        setIntegral_mono_on
          ((hf1_cont.sub continuous_const).integrableOn_Icc (a := -(r : ℝ) / 2) (b := (r : ℝ) / 2) (μ := volume))
          (hcont_m.integrableOn_Icc (a := -(r : ℝ) / 2) (b := (r : ℝ) / 2) (μ := volume))
          measurableSet_Icc (fun z _ => le_max_left (f1 z - u) 0)
      have hsub_int : ∫ z in Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2), (f1 z - u) =
          (∫ z in Set.Icc (-(r : ℝ) / 2) ((r : ℝ) / 2), f1 z) - (r : ℝ) * u := by
        rw [integral_sub hf1_cont.integrableOn_Icc continuous_const.integrableOn_Icc,
            setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) r] : -(r : ℝ) / 2 ≤ (r : ℝ) / 2)]
        ring
      linarith
    have hK := hsum_K_le K
    have h1 := hF_lower K.card
    have h2 := hF_lower (K.card + 1)
    have h2' : (∫ z in Set.Icc (-((K.card + 1 : ℕ) : ℝ) / 2) (((K.card + 1 : ℕ) : ℝ) / 2), f1 z) -
        (K.card : ℝ) * u - u ≤ ∫ z in Set.Icc (-M) M, max (f1 z - u) 0 := by
      have hc : ((K.card + 1 : ℕ) : ℝ) * u = (K.card : ℝ) * u + u := by push_cast; ring
      linarith
    refine le_min ?_ ?_
    · linarith [le_trans hK (min_le_left _ _)]
    · linarith [le_trans hK (min_le_right _ _)]
  -- Step 1d: Integrate `hlayer_pt` over `u ∈ [ρ, 1]` against `du / u` and let `ρ → 0⁺`!
  -- This proves `diffEntropy f - s.entropy ≤ remainderR (Real.sqrt (p * q))`.
  suffices hgap : diffEntropy f - s.entropy ≤ remainderR (Real.sqrt (p * q)) by linarith
  -- Show `∀ ε > 0, diffEntropy f - s.entropy ≤ remainderR (√(p*q)) + ε`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a : ℝ := p * q / 4
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith
  -- Choose `ρ ∈ (0, min a 1]` small enough that `((SS.card : ℝ) + 2 * M) * ρ ≤ ε`
  let ρ : ℝ := min (a / 2) (ε / ((SS.card : ℝ) + 2 * M + 1))
  have hden_pos : 0 < (SS.card : ℝ) + 2 * M + 1 := by linarith [Nat.cast_nonneg (α := ℝ) SS.card, hMpos]
  have hρ0 : 0 < ρ := lt_min (by linarith) (div_pos hε hden_pos)
  have hρa : ρ ≤ a := le_trans (min_le_left _ _) (by linarith)
  have hρ1 : ρ ≤ 1 := le_trans hρa ha1
  have hρ_eps : ((SS.card : ℝ) + 2 * M) * ρ ≤ ε := by
    have h1 : ρ ≤ ε / ((SS.card : ℝ) + 2 * M + 1) := min_le_right _ _
    have h2 : ((SS.card : ℝ) + 2 * M + 1) * ρ ≤ ε := (le_div_iff₀' hden_pos).mp h1
    nlinarith
  -- Integrate `hlayer_pt` over `u ∈ [ρ, 1]`
  have hcont_s : ContinuousOn (fun u : ℝ => (∑ z ∈ SS, max (s.pmf z - u) 0) / u) (Set.Icc ρ 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun u hu => (lt_of_lt_of_le hρ0 hu.1).ne'
    exact continuousOn_sum_finset _ _ _ fun z _ => (((continuous_const.sub continuous_id).max continuous_const).continuousOn)
  have hcont_f : ContinuousOn (fun u : ℝ => (∫ z in Set.Icc (-M) M, max (f1 z - u) 0) / u) (Set.Icc ρ 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun u hu => (lt_of_lt_of_le hρ0 hu.1).ne'
    -- `u ↦ ∫_{[-M, M]} max (f1 z - u) 0` is 2M-Lipschitz, hence continuous!
    refine Continuous.continuousOn ?_
    refine continuous_iff_continuousAt.mpr fun u₀ => Metric.continuousAt_iff.mpr fun δ hδ => ?_
    refine ⟨δ / (2 * M + 1), by positivity, fun u hu => ?_⟩
    rw [Real.dist_eq]
    have hdiff : (∫ z in Set.Icc (-M) M, max (f1 z - u) 0) - (∫ z in Set.Icc (-M) M, max (f1 z - u₀) 0) =
        ∫ z in Set.Icc (-M) M, (max (f1 z - u) 0 - max (f1 z - u₀) 0) :=
      (integral_sub ((hf1_cont.sub continuous_const).max continuous_const).integrableOn_Icc
        ((hf1_cont.sub continuous_const).max continuous_const).integrableOn_Icc).symm
    have hbd : |(∫ z in Set.Icc (-M) M, max (f1 z - u) 0) - (∫ z in Set.Icc (-M) M, max (f1 z - u₀) 0)| ≤
        2 * M * |u - u₀| := by
      rw [hdiff]
      calc |∫ z in Set.Icc (-M) M, (max (f1 z - u) 0 - max (f1 z - u₀) 0)|
          ≤ ∫ z in Set.Icc (-M) M, |max (f1 z - u) 0 - max (f1 z - u₀) 0| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in Set.Icc (-M) M, |u - u₀| := by
            refine setIntegral_mono_on
              ((((hf1_cont.sub continuous_const).max continuous_const).sub
                ((hf1_cont.sub continuous_const).max continuous_const)).abs.integrableOn_Icc)
              continuous_const.integrableOn_Icc measurableSet_Icc fun z _ => ?_
            rw [abs_le]
            constructor
            · rcases le_total (f1 z - u₀) 0 with h | h
              · rw [max_eq_right h]; linarith [le_max_right (f1 z - u) 0, abs_nonneg (u - u₀)]
              · rw [max_eq_left h]; linarith [le_max_left (f1 z - u) 0, le_abs_self (u - u₀)]
            · rcases le_total (f1 z - u) 0 with h | h
              · rw [max_eq_right h]; linarith [le_max_right (f1 z - u₀) 0, abs_nonneg (u - u₀)]
              · rw [max_eq_left h]; linarith [le_max_left (f1 z - u₀) 0, neg_le_abs (u - u₀)]
        _ = 2 * M * |u - u₀| := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
    rw [Real.dist_eq] at hu
    have hlt : 2 * M * |u - u₀| < δ := by
      have h1 : (2 * M + 1) * |u - u₀| < δ := (lt_div_iff₀' (by positivity)).mp hu
      nlinarith [abs_nonneg (u - u₀)]
    exact lt_of_le_of_lt hbd hlt
  have hcont_rhs : ContinuousOn (fun u : ℝ => min a u / u) (Set.Icc ρ 1) :=
    (((continuous_const.min continuous_id).continuousOn).div continuousOn_id fun u hu => (lt_of_lt_of_le hρ0 hu.1).ne')
  have hint_ineq : (∫ u in ρ..1, (∑ z ∈ SS, max (s.pmf z - u) 0) / u) -
      (∫ u in ρ..1, (∫ z in Set.Icc (-M) M, max (f1 z - u) 0) / u) ≤
      ∫ u in ρ..1, min a u / u := by
    rw [← intervalIntegral.integral_sub (hcont_s.intervalIntegrable_of_Icc hρ1) (hcont_f.intervalIntegrable_of_Icc hρ1)]
    refine intervalIntegral.integral_mono_on hρ1
      ((hcont_s.sub hcont_f).intervalIntegrable_of_Icc hρ1) (hcont_rhs.intervalIntegrable_of_Icc hρ1)
      fun u hu => ?_
    have hu0 : 0 < u := lt_of_lt_of_le hρ0 hu.1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hlayer_pt u hu0 hu.2) hu0.le
  -- Bound the RHS: `∫_ρ^1 min a u / u = a - ρ + a ln(1/a) ≤ remainderR (√(p * q))`
  have hrhs_le : ∫ u in ρ..1, min a u / u ≤ remainderR (Real.sqrt (p * q)) := by
    rw [integral_min_div_eq hρ0 hρa ha1, remainderR_eq_of_pos (Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)),
        Real.sq_sqrt (mul_pos hp_pos hq_pos).le]
    have h1a : 1 / a = 4 / (p * q) := by dsimp only [a]; field_simp [hp_pos.ne', hq_pos.ne']
    rw [h1a]; dsimp only [a]; linarith
  -- Lower bound the discrete term `∫_ρ^1 (∑_{z ∈ SS} max (s(z) - u) 0) / u ≥ -s.entropy - ln ρ - 1`
  have hdisc_ge : -s.entropy - Real.log ρ - 1 ≤ ∫ u in ρ..1, (∑ z ∈ SS, max (s.pmf z - u) 0) / u := by
    have hrew : (fun u : ℝ => (∑ z ∈ SS, max (s.pmf z - u) 0) / u) =
        fun u : ℝ => ∑ z ∈ SS, max (s.pmf z - u) 0 / u := by
      funext u; rw [Finset.sum_div]
    rw [hrew, intervalIntegral_sum_finset]
    · have hsum_s1 : ∑ z ∈ SS, s.pmf z = 1 := by
        rw [← s.tsum_one, tsum_eq_sum (s := SS) hs_out]
      have hHs : s.entropy = ∑ z ∈ SS, entTerm (s.pmf z) := entropy_eq_finset_sum s hs_out
      have hterm : ∀ z ∈ SS,
          (-entTerm (s.pmf z) - s.pmf z * Real.log ρ - s.pmf z) ≤
            ∫ u in ρ..1, max (s.pmf z - u) 0 / u := by
        intro z _
        have h1 := (integral_pos_sub_div_approx (s.nonneg z) (pmf_le_one s z) hρ0 hρ1).1
        linarith
      calc -s.entropy - Real.log ρ - 1
          = ∑ z ∈ SS, (-entTerm (s.pmf z) - s.pmf z * Real.log ρ - s.pmf z) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_s1, hHs, one_mul]
        _ ≤ ∑ z ∈ SS, ∫ u in ρ..1, max (s.pmf z - u) 0 / u := Finset.sum_le_sum hterm
    · intro z _
      refine (ContinuousOn.div (s := Set.Icc ρ 1) (((continuous_const.sub continuous_id).max continuous_const).continuousOn)
        continuousOn_id fun u hu => (lt_of_lt_of_le hρ0 hu.1).ne').intervalIntegrable_of_Icc hρ1
  -- Upper bound the continuous term `∫_ρ^1 (∫_{[-M, M]} max (f1 z - u) 0) / u ≤ -diffEntropy f - ln ρ - 1 + 2 M ρ`
  have hcont_le : ∫ u in ρ..1, (∫ z in Set.Icc (-M) M, max (f1 z - u) 0) / u ≤
      -diffEntropy f - Real.log ρ - 1 + 2 * M * ρ := by
    -- Swap the integrals on the compact rectangle `Set.Icc ρ 1 × Set.Icc (-M) M` via Fubini (`integral_integral_swap`)!
    rw [intervalIntegral.integral_of_le hρ1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hdiv_in : ∀ u : ℝ, (∫ z in Set.Icc (-M) M, max (f1 z - u) 0) / u =
        ∫ z in Set.Icc (-M) M, max (f1 z - u) 0 / u := fun u => by
      simp_rw [div_eq_mul_inv, integral_mul_const]
    simp_rw [hdiv_in]
    -- Product integrability on `Icc ρ 1 × Icc (-M) M` (bounded continuous on compact!)
    have hF_int : Integrable (fun p : ℝ × ℝ => max (f1 p.2 - p.1) 0 / p.1)
        ((volume.restrict (Set.Icc ρ 1)).prod (volume.restrict (Set.Icc (-M) M))) := by
      have hcont_prod : ContinuousOn (fun p : ℝ × ℝ => max (f1 p.2 - p.1) 0 / p.1)
          (Set.Icc ρ 1 ×ˢ Set.Icc (-M) M) := by
        refine ContinuousOn.div ?_ continuousOn_fst fun p hp => (lt_of_lt_of_le hρ0 hp.1.1).ne'
        exact (((hf1_cont.comp continuous_snd).sub continuous_fst).max continuous_const).continuousOn
      rw [MeasureTheory.Measure.prod_restrict (μ := volume) (ν := volume)]
      exact hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.integral_integral_swap hF_int]
    -- Now bound the inner integral `∫ u in Icc ρ 1, max (f1 z - u) 0 / u` pointwise for each `z ∈ [-M, M]`!
    have hinner : ∀ z ∈ Set.Icc (-M) M,
        ∫ u in Set.Icc ρ 1, max (f1 z - u) 0 / u ≤ -entTerm (f1 z) - f1 z * Real.log ρ - f1 z + ρ := by
      intro z _
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρ1]
      exact (integral_pos_sub_div_approx (hf1_nonneg z) (hf1_le_one z) hρ0 hρ1).2
    have hf_int_M : ∫ z in Set.Icc (-M) M, f1 z = 1 := by
      have h1 : ∫ z : ℝ, f1 z = 1 := by
        rw [← InfoTheory.Bridge.integral_fin1_eq f1]
        have hfun : (fun x : Fin 1 → ℝ => f1 (x 0)) = f.pdf := by
          funext x; dsimp only [f1]; congr 1; ext i; fin_cases i; rfl
        rw [hfun]; exact f.integral_one
      rw [← h1, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Set.Icc (-M) M
      · simp [hz]
      · simp only [Set.indicator_of_notMem hz]
        have hgt : M < |z| := by
          rw [Set.mem_Icc, not_and_or] at hz
          rcases hz with h1 | h2
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
        exact (hf1_zero_out z hgt).symm
    have hhf_M : ∫ z in Set.Icc (-M) M, entTerm (f1 z) = diffEntropy f := by
      have h1 : ∫ z : ℝ, entTerm (f1 z) = diffEntropy f := by
        unfold diffEntropy
        rw [← InfoTheory.Bridge.integral_fin1_eq (fun z : ℝ => entTerm (f1 z))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hx : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
        dsimp only [f1]; rw [hx]; rfl
      rw [← h1, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Set.Icc (-M) M
      · simp [hz]
      · simp only [Set.indicator_of_notMem hz]
        have hgt : M < |z| := by
          rw [Set.mem_Icc, not_and_or] at hz
          rcases hz with h1 | h2
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
        rw [hf1_zero_out z hgt, entTerm_zero]
    have hcont_ent : Continuous (fun z : ℝ => entTerm (f1 z)) := by
      have h1 : Continuous (fun u : ℝ => if u ≤ 0 then 0 else -u * Real.log u) := by
        have heq : (fun u : ℝ => if u ≤ 0 then 0 else -u * Real.log u) =
            fun u : ℝ => -(max u 0 * Real.log (max u 0)) := by
          funext u; split_ifs with h
          · rw [max_eq_right h]; simp
          · push Not at h; rw [max_eq_left h.le]; ring
        rw [heq]
        exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg
      exact h1.comp hf1_cont
    have hrhs_int : IntegrableOn (fun z : ℝ => -entTerm (f1 z) - f1 z * Real.log ρ - f1 z + ρ)
        (Set.Icc (-M) M) volume :=
      ((((hcont_ent.neg).sub (hf1_cont.mul continuous_const)).sub hf1_cont).add continuous_const).integrableOn_Icc
    have hmono := setIntegral_mono_on (hF_int.integral_prod_right) hrhs_int measurableSet_Icc hinner
    have hrhs_eval : ∫ z in Set.Icc (-M) M, (-entTerm (f1 z) - f1 z * Real.log ρ - f1 z + ρ) =
        -diffEntropy f - Real.log ρ - 1 + 2 * M * ρ := by
      have hi1 : Integrable (fun z : ℝ => -entTerm (f1 z)) (volume.restrict (Set.Icc (-M) M)) :=
        hcont_ent.neg.integrableOn_Icc
      have hi2 : Integrable (fun z : ℝ => f1 z * Real.log ρ) (volume.restrict (Set.Icc (-M) M)) :=
        (hf1_cont.mul continuous_const).integrableOn_Icc
      have hi3 : Integrable (fun z : ℝ => f1 z) (volume.restrict (Set.Icc (-M) M)) :=
        hf1_cont.integrableOn_Icc
      have hi4 : Integrable (fun _ : ℝ => ρ) (volume.restrict (Set.Icc (-M) M)) :=
        continuous_const.integrableOn_Icc
      have hi12 : Integrable (fun z : ℝ => -entTerm (f1 z) - f1 z * Real.log ρ) (volume.restrict (Set.Icc (-M) M)) :=
        hi1.sub hi2
      have hi123 : Integrable (fun z : ℝ => -entTerm (f1 z) - f1 z * Real.log ρ - f1 z) (volume.restrict (Set.Icc (-M) M)) :=
        hi12.sub hi3
      rw [integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
          integral_neg, integral_mul_const, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith), hhf_M, hf_int_M]
      ring
    exact le_trans hmono hrhs_eval.le
  -- Combine `hdisc_ge`, `hcont_le`, `hint_ineq`, `hrhs_le`, and `hρ_eps`!
  nlinarith

end SymRearrAndPeakEPI

section HeavyAtomSplitAndMain

/-- Tangent-line concavity inequality (eq. (7)):
    For `x, y, x', y' : ℝ`, with `λ = e^{2x} / (e^{2x} + e^{2y})`, `μ = 1 - λ`,
    `c = ½ h₂(λ)`, we have `λ x' + μ y' + c ≤ ½ ln(e^{2x'} + e^{2y'})`. -/
lemma tangent_line_epi_le (x y x' y' : ℝ) :
    let lam := Real.exp (2 * x) / (Real.exp (2 * x) + Real.exp (2 * y))
    let mu := 1 - lam
    let c := (1 / 2 : ℝ) * binEnt lam
    lam * x' + mu * y' + c ≤ (1 / 2 : ℝ) * Real.log (Real.exp (2 * x') + Real.exp (2 * y')) := by
  intro lam mu c
  have hden : 0 < Real.exp (2 * x) + Real.exp (2 * y) := by positivity
  have hlam0 : 0 < lam := div_pos (Real.exp_pos _) hden
  have hmu_eq : mu = Real.exp (2 * y) / (Real.exp (2 * x) + Real.exp (2 * y)) := by
    dsimp only [mu, lam]; field_simp [hden.ne']; ring
  have hmu0 : 0 < mu := by rw [hmu_eq]; exact div_pos (Real.exp_pos _) hden
  have hlam1 : lam < 1 := by linarith
  -- By `ln u ≤ u - 1` applied to `e^{2x'} / (lam * S)` and `e^{2y'} / (mu * S)` where `S = e^{2x'} + e^{2y'}`:
  set S := Real.exp (2 * x') + Real.exp (2 * y')
  have hS : 0 < S := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (2 * x')) (mul_pos hlam0 hS))
  have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (2 * y')) (mul_pos hmu0 hS))
  rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hlam0 hS).ne', Real.log_mul hlam0.ne' hS.ne', Real.log_exp] at h1
  rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hmu0 hS).ne', Real.log_mul hmu0.ne' hS.ne', Real.log_exp] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hlam0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hmu0.le
  have hEq1 : lam * (Real.exp (2 * x') / (lam * S) - 1) = Real.exp (2 * x') / S - lam := by
    field_simp [hlam0.ne', hS.ne']
  have hEq2 : mu * (Real.exp (2 * y') / (mu * S) - 1) = Real.exp (2 * y') / S - mu := by
    field_simp [hmu0.ne', hS.ne']
  have hsumS : Real.exp (2 * x') / S + Real.exp (2 * y') / S = 1 := by
    rw [← add_div, div_self hS.ne']
  have hc_eq : c = -(1 / 2 : ℝ) * (lam * Real.log lam + mu * Real.log mu) := by
    dsimp only [c, mu]
    unfold binEnt entTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hlam0)),
        ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (show 0 < 1 - lam by linarith)))]
    ring
  have hlm : lam + mu = 1 := by dsimp only [mu]; ring
  rw [hc_eq]
  nlinarith

/-- Heavy-atom conditioning split (eq. (8)):
    For any finitely supported `P : GroupPMF ℤ` with `H(P) ≥ y > 2` and `t = exp(2 - y)`,
    letting `E = {x : P(x) > t}` and `α = P(E)`, we have `α < 1`, and writing `P_-` for
    `P` conditioned on `Eᶜ`:
    1. `∀ x, P_-(x) ≤ t / (1 - α)`;
    2. `(1 - α) * H(P_-) ≥ (1 - α) * H(P) + α * (H(P) - y + 1)` (hence `H(P_-) ≥ H(P)`). -/
lemma heavy_atom_split (P : GroupPMF ℤ) (hfin : P.HasFiniteSupport)
    {y : ℝ} (hy2 : 2 < y) (hHy : y ≤ P.entropy) :
    let t := Real.exp (2 - y)
    let S := hfin.toFinset
    let E_hi := S.filter (fun x => t < P.pmf x)
    let E_lo := S.filter (fun x => P.pmf x ≤ t)
    let α := ∑ x ∈ E_hi, P.pmf x
    0 ≤ α ∧ α < 1 ∧
    ∃ (hlo : 0 < ∑ x ∈ E_lo, P.pmf x),
      let P_lo := condPMF P E_lo hlo
      (∀ x : ℤ, P_lo.pmf x ≤ t / (1 - α)) ∧
      (1 - α) * P.entropy + α * (P.entropy - y + 1) ≤ (1 - α) * P_lo.entropy ∧
      P.entropy ≤ P_lo.entropy ∧
      P_lo.HasFiniteSupport := by
  classical
  intro t S E_hi E_lo α
  have ht0 : 0 < t := Real.exp_pos (2 - y)
  have hSout : ∀ x : ℤ, x ∉ S → P.pmf x = 0 := by
    intro x hx; by_contra hne
    exact hx ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P.nonneg x) (Ne.symm hne)))
  have hSsum : ∑ x ∈ S, P.pmf x = 1 := by
    rw [← P.tsum_one, tsum_eq_sum (s := S) hSout]
  have hsplit_sum : α + ∑ x ∈ E_lo, P.pmf x = 1 := by
    dsimp only [α, E_hi, E_lo]
    have hcompl : S.filter (fun x => P.pmf x ≤ t) = S.filter (fun x => ¬ t < P.pmf x) := by
      ext x; simp [not_lt]
    rw [hcompl, Finset.sum_filter_add_sum_filter_not, hSsum]
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun x _ => P.nonneg x
  -- Show `α < 1`: if `α = 1`, then every atom in `S` has `P(x) > t`, so `|S| < 1/t = exp(y - 2)` and `H(P) ≤ ln |S| < y - 2 < y`
  have hcard_hi : (E_hi.card : ℝ) * t ≤ α := by
    calc (E_hi.card : ℝ) * t = ∑ _x ∈ E_hi, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ E_hi, P.pmf x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
  have hα1 : α < 1 := by
    by_contra hge
    push Not at hge
    have hα_eq1 : α = 1 := le_antisymm (by
      have hlo0 : 0 ≤ ∑ x ∈ E_lo, P.pmf x := Finset.sum_nonneg fun x _ => P.nonneg x
      linarith) hge
    have hlo_zero : ∑ x ∈ E_lo, P.pmf x = 0 := by linarith
    have hE_hi_ne : E_hi.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [α, hempty] at hα_eq1
    have hcard_lt : (E_hi.card : ℝ) < 1 / t := by
      have hstrict : (E_hi.card : ℝ) * t < α := by
        calc (E_hi.card : ℝ) * t = ∑ _x ∈ E_hi, t := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ x ∈ E_hi, P.pmf x := Finset.sum_lt_sum_of_nonempty hE_hi_ne fun x hx => (Finset.mem_filter.mp hx).2
      rw [hα_eq1] at hstrict
      exact (lt_div_iff₀ ht0).mpr hstrict
    -- Every `x ∉ E_hi` has `P.pmf x = 0`
    have hhi_out : ∀ x : ℤ, x ∉ E_hi → P.pmf x = 0 := by
      intro x hx
      by_cases hxS : x ∈ S
      · have hxlo : x ∈ E_lo := Finset.mem_filter.mpr ⟨hxS, by
          by_contra hlt; push Not at hlt; exact hx (Finset.mem_filter.mpr ⟨hxS, hlt⟩)⟩
        exact le_antisymm (by
          have := Finset.single_le_sum (fun z _ => P.nonneg z) hxlo; linarith) (P.nonneg x)
      · exact hSout x hxS
    -- `H(P) ≤ log |E_hi| < log(1/t) = y - 2 < y`
    have hHP_le : P.entropy ≤ Real.log (E_hi.card : ℝ) := by
      rw [entropy_eq_finset_sum P hhi_out]
      have hcard_pos : (0 : ℝ) < E_hi.card := by exact_mod_cast Finset.card_pos.mpr hE_hi_ne
      -- By `log(1/(|E_hi| p)) ≤ 1/(|E_hi| p) - 1`
      have hterm : ∀ x ∈ E_hi, entTerm (P.pmf x) ≤ P.pmf x * Real.log (E_hi.card : ℝ) + (1 / (E_hi.card : ℝ) - P.pmf x) := by
        intro x hx
        have hpx : 0 < P.pmf x := lt_trans ht0 (Finset.mem_filter.mp hx).2
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpx))]
        have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 1 / (E_hi.card : ℝ)) hpx)
        rw [Real.log_div (by positivity) hpx.ne', Real.log_div one_ne_zero hcard_pos.ne', Real.log_one, zero_sub] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hpx.le
        have hEq : P.pmf x * (1 / (E_hi.card : ℝ) / P.pmf x - 1) = 1 / (E_hi.card : ℝ) - P.pmf x := by
          field_simp [hpx.ne', hcard_pos.ne']
        linarith
      calc ∑ x ∈ E_hi, entTerm (P.pmf x)
          ≤ ∑ x ∈ E_hi, (P.pmf x * Real.log (E_hi.card : ℝ) + (1 / (E_hi.card : ℝ) - P.pmf x)) :=
            Finset.sum_le_sum hterm
        _ = (∑ x ∈ E_hi, P.pmf x) * Real.log (E_hi.card : ℝ) + (1 - ∑ x ∈ E_hi, P.pmf x) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Finset.sum_const, nsmul_eq_mul]
            have : (E_hi.card : ℝ) * (1 / (E_hi.card : ℝ)) = 1 := by field_simp [hcard_pos.ne']
            linarith
        _ = Real.log (E_hi.card : ℝ) := by rw [show ∑ x ∈ E_hi, P.pmf x = 1 from hα_eq1]; ring
    have hlog_lt : Real.log (E_hi.card : ℝ) < y - 2 := by
      have hcard_pos : (0 : ℝ) < E_hi.card := by exact_mod_cast Finset.card_pos.mpr hE_hi_ne
      calc Real.log (E_hi.card : ℝ) < Real.log (1 / t) := Real.log_lt_log hcard_pos hcard_lt
        _ = y - 2 := by dsimp only [t]; rw [Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]; ring
    linarith
  have hlo_pos : 0 < ∑ x ∈ E_lo, P.pmf x := by linarith
  have hlo_eq : ∑ x ∈ E_lo, P.pmf x = 1 - α := by linarith
  let P_lo := condPMF P E_lo hlo_pos
  have hkey : (1 - α) * P.entropy + α * (P.entropy - y + 1) ≤ (1 - α) * P_lo.entropy := by
    have hlo_ent : ∑ x ∈ E_lo, entTerm (P.pmf x) = entTerm (1 - α) + (1 - α) * P_lo.entropy := by
      have hPlo_out : ∀ x : ℤ, x ∉ E_lo → P_lo.pmf x = 0 := fun x hx => by
        change (if x ∈ E_lo then P.pmf x / ∑ z ∈ E_lo, P.pmf z else 0) = 0; simp [hx]
      rw [entropy_eq_finset_sum P_lo hPlo_out]
      have hterm : ∀ x ∈ E_lo, entTerm (P.pmf x) =
          (1 - α) * entTerm (P_lo.pmf x) + P.pmf x * (-Real.log (1 - α)) := by
        intro x hx
        have hpx_eq : P.pmf x = (1 - α) * P_lo.pmf x := by
          change P.pmf x = (1 - α) * (if x ∈ E_lo then P.pmf x / ∑ z ∈ E_lo, P.pmf z else 0)
          rw [ite_eq_left_iff.mpr (fun h => absurd hx h), hlo_eq]
          field_simp [show 1 - α ≠ 0 by linarith]
        by_cases h0 : P.pmf x = 0
        · have h0' : P_lo.pmf x = 0 := by
            have : (1 - α) * P_lo.pmf x = 0 := h0 ▸ hpx_eq.symm
            exact (mul_eq_zero.mp this).resolve_left (by linarith)
          rw [h0, h0', entTerm_zero]; ring
        · have hpos : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm h0)
          have hpos' : 0 < P_lo.pmf x := by
            have : 0 < (1 - α) * P_lo.pmf x := hpx_eq ▸ hpos
            exact pos_of_mul_pos_right this (by linarith)
          unfold entTerm
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos)),
              ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos'))]
          rw [hpx_eq, Real.log_mul (by linarith) hpos'.ne']
          ring
      calc ∑ x ∈ E_lo, entTerm (P.pmf x)
          = ∑ x ∈ E_lo, ((1 - α) * entTerm (P_lo.pmf x) + P.pmf x * (-Real.log (1 - α))) :=
            Finset.sum_congr rfl hterm
        _ = (1 - α) * (∑ x ∈ E_lo, entTerm (P_lo.pmf x)) + (∑ x ∈ E_lo, P.pmf x) * (-Real.log (1 - α)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = entTerm (1 - α) + (1 - α) * ∑ x ∈ E_lo, entTerm (P_lo.pmf x) := by
            rw [hlo_eq]; unfold entTerm
            rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by linarith : 0 < 1 - α)))]
            ring
    have hent_1mα : entTerm (1 - α) ≤ α := by
      unfold entTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by linarith : 0 < 1 - α)))]
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - α))
      rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - α)
      have hEq : (1 - α) * (1 / (1 - α) - 1) = α := by field_simp [show 1 - α ≠ 0 by linarith]; ring
      linarith
    have hhi_ent : ∑ x ∈ E_hi, entTerm (P.pmf x) ≤ α * (y - 2) := by
      have hterm : ∀ x ∈ E_hi, entTerm (P.pmf x) ≤ P.pmf x * (y - 2) := by
        intro x hx
        have hgt : t < P.pmf x := (Finset.mem_filter.mp hx).2
        have hpos : 0 < P.pmf x := lt_trans ht0 hgt
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos))]
        have hlog : 2 - y < Real.log (P.pmf x) := by
          have := Real.log_lt_log ht0 hgt
          dsimp only [t] at this; rwa [Real.log_exp] at this
        nlinarith
      calc ∑ x ∈ E_hi, entTerm (P.pmf x)
          ≤ ∑ x ∈ E_hi, P.pmf x * (y - 2) := Finset.sum_le_sum hterm
        _ = α * (y - 2) := by rw [← Finset.sum_mul]
    have hH_split : P.entropy = (∑ x ∈ E_hi, entTerm (P.pmf x)) + ∑ x ∈ E_lo, entTerm (P.pmf x) := by
      rw [entropy_eq_finset_sum P hSout]
      have hcompl : E_lo = S.filter (fun x => ¬ t < P.pmf x) := by ext x; simp [E_lo, not_lt]
      rw [hcompl, Finset.sum_filter_add_sum_filter_not]
    linarith
  refine ⟨hα0, hα1, hlo_pos, ?_, hkey, ?_, condPMF_hasFiniteSupport P E_lo hlo_pos⟩
  · intro x
    change (if x ∈ E_lo then P.pmf x / ∑ z ∈ E_lo, P.pmf z else 0) ≤ t / (1 - α)
    rw [hlo_eq]
    split_ifs with hx
    · exact div_le_div_of_nonneg_right (Finset.mem_filter.mp hx).2 (by linarith)
    · positivity
  · have h1mα : 0 < 1 - α := by linarith
    have hsurp : 0 ≤ α * (P.entropy - y + 1) := mul_nonneg hα0 (by linarith)
    nlinarith

/-- Concavity of `entTerm` on `[0, ∞)`: `α * entTerm u + (1 - α) * entTerm v ≤ entTerm (α u + (1 - α) v)`. -/
lemma entTerm_concave {α u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    α * entTerm u + (1 - α) * entTerm v ≤ entTerm (α * u + (1 - α) * v) := by
  set w := α * u + (1 - α) * v
  have hw : 0 ≤ w := by positivity
  by_cases hw0 : w = 0
  · have hu0 : α * u = 0 := by nlinarith
    have hv0 : (1 - α) * v = 0 := by nlinarith
    have h1 : α * entTerm u = 0 := by
      rcases mul_eq_zero.mp hu0 with h | h <;> simp [h, entTerm_zero]
    have h2 : (1 - α) * entTerm v = 0 := by
      rcases mul_eq_zero.mp hv0 with h | h <;> simp [h, entTerm_zero]
    rw [hw0, entTerm_zero, h1, h2, add_zero]
  · have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
    -- Show `α * (-u ln u) + (1 - α) * (-v ln v) ≤ -w ln w`, i.e., `α u ln(w/u) + (1-α) v ln(w/v) ≤ 0`?
    -- Wait: by `ln(w/u) ≤ w/u - 1`, `u ln(w/u) ≤ w - u`!
    -- So `α u ln(w/u) + (1-α) v ln(w/v) ≤ α (w - u) + (1-α) (w - v) = w - w = 0`!
    have hpt : ∀ x : ℝ, 0 ≤ x → entTerm x + x * Real.log w ≤ w - x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [entTerm_zero]; exact hw
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hxpos))]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hwpos hxpos)
        rw [Real.log_div hwpos.ne' hxpos.ne'] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hxpos.le
        have hEq : x * (w / x - 1) = w - x := by field_simp [hxpos.ne']
        linarith
    have h1 := mul_le_mul_of_nonneg_left (hpt u hu) hα0
    have h2 := mul_le_mul_of_nonneg_left (hpt v hv) (by linarith : 0 ≤ 1 - α)
    conv_rhs => unfold entTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hwpos))]
    have hw_def : α * u + (1 - α) * v = w := rfl
    nlinarith

/-- Concavity of Shannon entropy under splitting one summand of a convolution:
    if `P.pmf = α • P1.pmf + (1 - α) • P2.pmf`, then `H(P * Q) ≥ α H(P1 * Q) + (1 - α) H(P2 * Q)`. -/
lemma entropy_conv_mix_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (P P1 P2 Q : GroupPMF ℤ)
    (hP1 : P1.HasFiniteSupport) (hP2 : P2.HasFiniteSupport) (hQ : Q.HasFiniteSupport)
    (hmix : ∀ x : ℤ, P.pmf x = α * P1.pmf x + (1 - α) * P2.pmf x) :
    α * (P1.conv Q).entropy + (1 - α) * (P2.conv Q).entropy ≤ (P.conv Q).entropy := by
  classical
  let S1 := hP1.toFinset
  let S2 := hP2.toFinset
  let SQ := hQ.toFinset
  let S := ((S1 ∪ S2) ×ˢ SQ).image (fun p => p.1 + p.2)
  have hconv_mix : ∀ z : ℤ, (P.conv Q).pmf z = α * (P1.conv Q).pmf z + (1 - α) * (P2.conv Q).pmf z := by
    intro z
    rw [conv_pmf_eq, conv_pmf_eq, conv_pmf_eq]
    have hs1 : Summable (fun x : ℤ => α * (P1.pmf x * Q.pmf (z - x))) :=
      (Summable.of_nonneg_of_le (fun x => mul_nonneg (P1.nonneg x) (Q.nonneg _))
        (fun x => by
          have := pmf_le_one Q (z - x)
          nlinarith [P1.nonneg x]) P1.summable).mul_left α
    have hs2 : Summable (fun x : ℤ => (1 - α) * (P2.pmf x * Q.pmf (z - x))) :=
      (Summable.of_nonneg_of_le (fun x => mul_nonneg (P2.nonneg x) (Q.nonneg _))
        (fun x => by
          have := pmf_le_one Q (z - x)
          nlinarith [P2.nonneg x]) P2.summable).mul_left (1 - α)
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    refine tsum_congr fun x => ?_
    rw [hmix x]; ring
  have hzero1 : ∀ z : ℤ, z ∉ S → (P1.conv Q).pmf z = 0 := by
    intro z hz; rw [conv_pmf_eq]
    have hall : ∀ x : ℤ, P1.pmf x * Q.pmf (z - x) = 0 := by
      intro x
      by_cases hx : x ∈ S1
      · by_cases hy : z - x ∈ SQ
        · exfalso; exact hz (Finset.mem_image.mpr ⟨(x, z - x), Finset.mem_product.mpr ⟨Finset.mem_union_left _ hx, hy⟩, by ring⟩)
        · have : Q.pmf (z - x) = 0 := by
            by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (Q.nonneg _) (Ne.symm hne)))
          rw [this, mul_zero]
      · have : P1.pmf x = 0 := by
          by_contra hne; exact hx ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P1.nonneg _) (Ne.symm hne)))
        rw [this, zero_mul]
    simp_rw [hall]; exact tsum_zero
  have hzero2 : ∀ z : ℤ, z ∉ S → (P2.conv Q).pmf z = 0 := by
    intro z hz; rw [conv_pmf_eq]
    have hall : ∀ x : ℤ, P2.pmf x * Q.pmf (z - x) = 0 := by
      intro x
      by_cases hx : x ∈ S2
      · by_cases hy : z - x ∈ SQ
        · exfalso; exact hz (Finset.mem_image.mpr ⟨(x, z - x), Finset.mem_product.mpr ⟨Finset.mem_union_right _ hx, hy⟩, by ring⟩)
        · have : Q.pmf (z - x) = 0 := by
            by_contra hne; exact hy ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (Q.nonneg _) (Ne.symm hne)))
          rw [this, mul_zero]
      · have : P2.pmf x = 0 := by
          by_contra hne; exact hx ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P2.nonneg _) (Ne.symm hne)))
        rw [this, zero_mul]
    simp_rw [hall]; exact tsum_zero
  have hzeroP : ∀ z : ℤ, z ∉ S → (P.conv Q).pmf z = 0 := fun z hz => by
    rw [hconv_mix z, hzero1 z hz, hzero2 z hz]; ring
  rw [entropy_eq_finset_sum _ hzero1, entropy_eq_finset_sum _ hzero2, entropy_eq_finset_sum _ hzeroP,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [hconv_mix z]
  exact entTerm_concave hα0 hα1 ((P1.conv Q).nonneg z) ((P2.conv Q).nonneg z)

set_option maxHeartbeats 400000 in
/-- **Step 2 of Theorem 1 for finitely supported integer PMFs**:
    For finitely supported `P, Q : GroupPMF ℤ` with `x = H(P) ≥ y = H(Q) ≥ 0`,
    `H(P * Q) ≥ ½ ln(e^{2x} + e^{2y}) - R(min 1 (exp(2 - y)))`. -/
theorem two_summand_epi_int_fin (P Q : GroupPMF ℤ)
    (hPfin : P.HasFiniteSupport) (hQfin : Q.HasFiniteSupport)
    (hxy : Q.entropy ≤ P.entropy) :
    (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
        remainderR (min 1 (Real.exp (2 - Q.entropy))) ≤ (P.conv Q).entropy := by
  classical
  set x := P.entropy
  set y := Q.entropy
  have hPfe : P.HasFiniteEntropy := hasFiniteEntropy_of_finiteSupport P hPfin
  have hQfe : Q.HasFiniteEntropy := hasFiniteEntropy_of_finiteSupport Q hQfin
  have hx0 : 0 ≤ x := entropy_nonneg P
  have hy0 : 0 ≤ y := entropy_nonneg Q
  by_cases hy2 : y ≤ 2
  · -- Trivial regime `y ≤ 2`: `t = 1`, `R(1) = (1 + ln 4)/4 > ½ ln 2`, and `H(P * Q) ≥ x ≥ ½ ln(e^{2x} + e^{2y}) - ½ ln 2`
    have hmin : min 1 (Real.exp (2 - y)) = 1 := min_eq_left (Real.one_le_exp (by linarith))
    rw [hmin, remainderR_one]
    have hge : x ≤ (P.conv Q).entropy := entropy_conv_ge_left P Q hPfe hQfe
    have hlog : (1 / 2 : ℝ) * Real.log (Real.exp (2 * x) + Real.exp (2 * y)) ≤ x + (1 / 2 : ℝ) * Real.log 2 := by
      have h1 : Real.exp (2 * x) + Real.exp (2 * y) ≤ 2 * Real.exp (2 * x) := by
        have := Real.exp_le_exp.mpr (by linarith : 2 * y ≤ 2 * x)
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
      linarith
    have hR1 : (1 / 2 : ℝ) * Real.log 2 ≤ (1 + Real.log 4) / 4 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    linarith
  · push Not at hy2
    -- Main regime `y > 2`: `t = exp(2 - y) ∈ (0, 1)`
    set t := Real.exp (2 - y)
    have ht0 : 0 < t := Real.exp_pos (2 - y)
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmin : min 1 t = t := min_eq_right ht1
    rw [hmin]
    -- Define tangent weights `lam, mu, c`
    let lam : ℝ := Real.exp (2 * x) / (Real.exp (2 * x) + Real.exp (2 * y))
    let mu : ℝ := 1 - lam
    let c : ℝ := (1 / 2 : ℝ) * binEnt lam
    have hden : 0 < Real.exp (2 * x) + Real.exp (2 * y) := by positivity
    have hlam_ge_half : 1 / 2 ≤ lam := by
      dsimp only [lam]
      rw [div_le_div_iff₀ (by norm_num) hden]
      have := Real.exp_le_exp.mpr (by linarith : 2 * y ≤ 2 * x)
      linarith
    have hlam0 : 0 < lam := by linarith
    have hmu_eq : mu = Real.exp (2 * y) / (Real.exp (2 * x) + Real.exp (2 * y)) := by
      dsimp only [mu, lam]; field_simp [hden.ne']; ring
    have hmu0 : 0 < mu := by rw [hmu_eq]; exact div_pos (Real.exp_pos _) hden
    have hlam1 : lam < 1 := by linarith
    have htangent_eq : lam * x + mu * y + c = (1 / 2 : ℝ) * Real.log (Real.exp (2 * x) + Real.exp (2 * y)) := by
      have hc_eq : c = -(1 / 2 : ℝ) * (lam * Real.log lam + mu * Real.log mu) := by
        dsimp only [c, mu]
        unfold binEnt entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hlam0)),
            ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (show 0 < 1 - lam by linarith)))]
        ring
      rw [hc_eq]
      have hlog_lam : Real.log lam = 2 * x - Real.log (Real.exp (2 * x) + Real.exp (2 * y)) := by
        dsimp only [lam]; rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
      have hlog_mu : Real.log mu = 2 * y - Real.log (Real.exp (2 * x) + Real.exp (2 * y)) := by
        rw [hmu_eq, Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
      rw [hlog_lam, hlog_mu]
      have hlm : lam + mu = 1 := by dsimp only [mu]; ring
      nlinarith
    -- Nonnegativity of the two surplus brackets:
    -- (1) `c ≤ mu * (x - y + 1)`
    have hbrack1 : c ≤ mu * (x - y + 1) := by
      -- Put `d = x - y ≥ 0`, `u = exp(-2d) ∈ (0, 1]`; then `lam = 1 / (1 + u)`, `mu = u / (1 + u)`,
      -- and `c / mu = d + (1 + u) / (2 u) * ln(1 + u) ≤ d + (1 + u) / 2 ≤ d + 1`!
      set d := x - y
      set u := Real.exp (-2 * d)
      have hd0 : 0 ≤ d := by linarith
      have hu0 : 0 < u := Real.exp_pos _
      have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hlam_u : lam = 1 / (1 + u) := by
        dsimp only [lam, u, d]
        have h1 : Real.exp (2 * y) = Real.exp (2 * x) * Real.exp (-2 * (x - y)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]
        have he : Real.exp (2 * x) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [he, show 1 + Real.exp (-2 * (x - y)) ≠ 0 by positivity]
      have hmu_u : mu = u / (1 + u) := by
        dsimp only [mu]; rw [hlam_u]; field_simp [show 1 + u ≠ 0 by positivity]; ring
      have hc_eq : c = -(1 / 2 : ℝ) * (lam * Real.log lam + mu * Real.log mu) := by
        dsimp only [c, mu]
        unfold binEnt entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hlam0)),
            ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (show 0 < 1 - lam by linarith)))]
        ring
      have hlog_lam : Real.log lam = -Real.log (1 + u) := by
        rw [hlam_u, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]
      have hlog_mu : Real.log mu = -2 * d - Real.log (1 + u) := by
        rw [hmu_u, Real.log_div hu0.ne' (by positivity)]
        dsimp only [u]; rw [Real.log_exp]
      rw [hc_eq, hlog_lam, hlog_mu]
      have hlm : lam + mu = 1 := by dsimp only [mu]; ring
      have hc_simp : -(1 / 2 : ℝ) * (lam * -Real.log (1 + u) + mu * (-2 * d - Real.log (1 + u))) =
          mu * d + (1 / 2 : ℝ) * Real.log (1 + u) := by nlinarith
      rw [hc_simp]
      have hlog_le : Real.log (1 + u) ≤ u := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)
        linarith
      have hhalf_u : (1 / 2 : ℝ) * u ≤ mu := by
        rw [hmu_u, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    -- (2) `c ≤ lam` (since `c = ½ h₂(lam) ≤ ½ ln 2 < ½ ≤ lam`)
    have hbrack2 : c ≤ lam := by
      have hbin : binEnt lam ≤ Real.log 2 := by
        by_cases hh : lam = 1 / 2
        · rw [hh]; exact binEnt_half.le
        · exact (binEnt_lt_log_two hlam0 hlam1 hh).le
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      dsimp only [c]; linarith
    -- Apply `heavy_atom_split` to `Q` (with `H(Q) = y > 2`) and `P` (with `H(P) = x ≥ y > 2`)
    obtain ⟨hαY0, hαY1, hloY_pos, hQlo_max, hQlo_key, hQlo_ge, hQlo_fin⟩ :=
      heavy_atom_split Q hQfin hy2 le_rfl
    obtain ⟨hαX0, hαX1, hloX_pos, hPlo_max, hPlo_key, _, hPlo_fin⟩ :=
      heavy_atom_split P hPfin hy2 hxy
    set αY := ∑ z ∈ hQfin.toFinset.filter (fun z => t < Q.pmf z), Q.pmf z
    set αX := ∑ z ∈ hPfin.toFinset.filter (fun z => t < P.pmf z), P.pmf z
    let Q_lo := condPMF Q (hQfin.toFinset.filter (fun z => Q.pmf z ≤ t)) hloY_pos
    let P_lo := condPMF P (hPfin.toFinset.filter (fun z => P.pmf z ≤ t)) hloX_pos
    -- Lower bound `H(P * Q) ≥ αY * x + (1 - αY) * H(P * Q_lo)`
    have hstepY : αY * x + (1 - αY) * (P.conv Q_lo).entropy ≤ (P.conv Q).entropy := by
      by_cases hαY_zero : αY = 0
      · have hQ_eq : Q = Q_lo := by
          ext z
          change Q.pmf z = if z ∈ hQfin.toFinset.filter (fun z => Q.pmf z ≤ t) then
            Q.pmf z / ∑ w ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t), Q.pmf w else 0
          have hsum_lo : ∑ w ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t), Q.pmf w = 1 := by
            have hSout : ∀ w : ℤ, w ∉ hQfin.toFinset → Q.pmf w = 0 := fun w hw => by
              by_contra hne; exact hw ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (Q.nonneg w) (Ne.symm hne)))
            have h1 : αY + ∑ w ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t), Q.pmf w = 1 := by
              have hsum_S : ∑ w ∈ hQfin.toFinset, Q.pmf w = 1 := by
                rw [← Q.tsum_one]; exact (tsum_eq_sum hSout).symm
              dsimp only [αY]
              have hc : hQfin.toFinset.filter (fun w => Q.pmf w ≤ t) =
                  hQfin.toFinset.filter (fun w => ¬ t < Q.pmf w) := by ext w; simp [not_lt]
              rw [hc, Finset.sum_filter_add_sum_filter_not, hsum_S]
            linarith
          rw [hsum_lo, div_one]
          split_ifs with hz
          · rfl
          · by_cases hzS : z ∈ hQfin.toFinset
            · have hz_hi : z ∈ hQfin.toFinset.filter (fun w => t < Q.pmf w) :=
                Finset.mem_filter.mpr ⟨hzS, by by_contra hle; push Not at hle; exact hz (Finset.mem_filter.mpr ⟨hzS, hle⟩)⟩
              exact le_antisymm (by have := Finset.single_le_sum (fun w _ => Q.nonneg w) hz_hi; linarith) (Q.nonneg z)
            · by_contra hne; exact hzS ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (Q.nonneg z) (Ne.symm hne)))
        rw [hαY_zero, zero_mul, sub_zero, one_mul, zero_add, ← hQ_eq]
      · have hhiY_pos : 0 < αY := lt_of_le_of_ne hαY0 (Ne.symm hαY_zero)
        let Q_hi := condPMF Q (hQfin.toFinset.filter (fun z => t < Q.pmf z)) hhiY_pos
        have hQmix : ∀ z : ℤ, Q.pmf z = αY * Q_hi.pmf z + (1 - αY) * Q_lo.pmf z := by
          intro z
          have hsum_lo : ∑ w ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t), Q.pmf w = 1 - αY := by
            have hSout : ∀ w : ℤ, w ∉ hQfin.toFinset → Q.pmf w = 0 := fun w hw => by
              by_contra hne; exact hw ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (Q.nonneg w) (Ne.symm hne)))
            have h1 : αY + ∑ w ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t), Q.pmf w = 1 := by
              have hsum_S : ∑ w ∈ hQfin.toFinset, Q.pmf w = 1 := by
                rw [← Q.tsum_one]; exact (tsum_eq_sum hSout).symm
              dsimp only [αY]
              have hc : hQfin.toFinset.filter (fun w => Q.pmf w ≤ t) =
                  hQfin.toFinset.filter (fun w => ¬ t < Q.pmf w) := by ext w; simp [not_lt]
              rw [hc, Finset.sum_filter_add_sum_filter_not, hsum_S]
            linarith
          change Q.pmf z = αY * (if z ∈ hQfin.toFinset.filter (fun w => t < Q.pmf w) then Q.pmf z / αY else 0) +
            (1 - αY) * (if z ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t) then Q.pmf z / ∑ w ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t), Q.pmf w else 0)
          rw [hsum_lo]
          by_cases hzS : z ∈ hQfin.toFinset
          · by_cases hgt : t < Q.pmf z
            · have h1 : z ∈ hQfin.toFinset.filter (fun w => t < Q.pmf w) := Finset.mem_filter.mpr ⟨hzS, hgt⟩
              have h2 : z ∉ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t) := by simp [not_le.mpr hgt]
              rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2),
                  mul_zero, add_zero]; field_simp [hhiY_pos.ne']
            · have h1 : z ∉ hQfin.toFinset.filter (fun w => t < Q.pmf w) := by simp [hgt]
              have h2 : z ∈ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t) := Finset.mem_filter.mpr ⟨hzS, not_lt.mp hgt⟩
              rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h),
                  mul_zero, zero_add]; field_simp [show 1 - αY ≠ 0 by linarith]
          · have h1 : z ∉ hQfin.toFinset.filter (fun w => t < Q.pmf w) := by simp [hzS]
            have h2 : z ∉ hQfin.toFinset.filter (fun w => Q.pmf w ≤ t) := by simp [hzS]
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
                mul_zero, mul_zero, add_zero]
            by_contra hne; exact hzS ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (Q.nonneg z) (Ne.symm hne)))
        have hmix := entropy_conv_mix_ge hαY0 hαY1.le Q Q_hi Q_lo P
          (condPMF_hasFiniteSupport Q _ hhiY_pos) hQlo_fin hPfin hQmix
        rw [conv_comm Q P, conv_comm Q_hi P, conv_comm Q_lo P] at hmix
        have hhi_ge : x ≤ (P.conv Q_hi).entropy :=
          entropy_conv_ge_left P Q_hi hPfe (hasFiniteEntropy_of_finiteSupport _ (condPMF_hasFiniteSupport Q _ hhiY_pos))
        nlinarith
    -- Lower bound `H(P * Q_lo) ≥ αX * H(Q_lo) + (1 - αX) * H(P_lo * Q_lo)`
    have hstepX : αX * Q_lo.entropy + (1 - αX) * (P_lo.conv Q_lo).entropy ≤ (P.conv Q_lo).entropy := by
      by_cases hαX_zero : αX = 0
      · have hP_eq : P = P_lo := by
          ext z
          change P.pmf z = if z ∈ hPfin.toFinset.filter (fun z => P.pmf z ≤ t) then
            P.pmf z / ∑ w ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t), P.pmf w else 0
          have hsum_lo : ∑ w ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t), P.pmf w = 1 := by
            have hSout : ∀ w : ℤ, w ∉ hPfin.toFinset → P.pmf w = 0 := fun w hw => by
              by_contra hne; exact hw ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P.nonneg w) (Ne.symm hne)))
            have h1 : αX + ∑ w ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t), P.pmf w = 1 := by
              have hsum_S : ∑ w ∈ hPfin.toFinset, P.pmf w = 1 := by
                rw [← P.tsum_one]; exact (tsum_eq_sum hSout).symm
              dsimp only [αX]
              have hc : hPfin.toFinset.filter (fun w => P.pmf w ≤ t) =
                  hPfin.toFinset.filter (fun w => ¬ t < P.pmf w) := by ext w; simp [not_lt]
              rw [hc, Finset.sum_filter_add_sum_filter_not, hsum_S]
            linarith
          rw [hsum_lo, div_one]
          split_ifs with hz
          · rfl
          · by_cases hzS : z ∈ hPfin.toFinset
            · have hz_hi : z ∈ hPfin.toFinset.filter (fun w => t < P.pmf w) :=
                Finset.mem_filter.mpr ⟨hzS, by by_contra hle; push Not at hle; exact hz (Finset.mem_filter.mpr ⟨hzS, hle⟩)⟩
              exact le_antisymm (by have := Finset.single_le_sum (fun w _ => P.nonneg w) hz_hi; linarith) (P.nonneg z)
            · by_contra hne; exact hzS ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P.nonneg z) (Ne.symm hne)))
        rw [hαX_zero, zero_mul, sub_zero, one_mul, zero_add, ← hP_eq]
      · have hhiX_pos : 0 < αX := lt_of_le_of_ne hαX0 (Ne.symm hαX_zero)
        let P_hi := condPMF P (hPfin.toFinset.filter (fun z => t < P.pmf z)) hhiX_pos
        have hPmix : ∀ z : ℤ, P.pmf z = αX * P_hi.pmf z + (1 - αX) * P_lo.pmf z := by
          intro z
          have hsum_lo : ∑ w ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t), P.pmf w = 1 - αX := by
            have hSout : ∀ w : ℤ, w ∉ hPfin.toFinset → P.pmf w = 0 := fun w hw => by
              by_contra hne; exact hw ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P.nonneg w) (Ne.symm hne)))
            have h1 : αX + ∑ w ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t), P.pmf w = 1 := by
              have hsum_S : ∑ w ∈ hPfin.toFinset, P.pmf w = 1 := by
                rw [← P.tsum_one]; exact (tsum_eq_sum hSout).symm
              dsimp only [αX]
              have hc : hPfin.toFinset.filter (fun w => P.pmf w ≤ t) =
                  hPfin.toFinset.filter (fun w => ¬ t < P.pmf w) := by ext w; simp [not_lt]
              rw [hc, Finset.sum_filter_add_sum_filter_not, hsum_S]
            linarith
          change P.pmf z = αX * (if z ∈ hPfin.toFinset.filter (fun w => t < P.pmf w) then P.pmf z / αX else 0) +
            (1 - αX) * (if z ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t) then P.pmf z / ∑ w ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t), P.pmf w else 0)
          rw [hsum_lo]
          by_cases hzS : z ∈ hPfin.toFinset
          · by_cases hgt : t < P.pmf z
            · have h1 : z ∈ hPfin.toFinset.filter (fun w => t < P.pmf w) := Finset.mem_filter.mpr ⟨hzS, hgt⟩
              have h2 : z ∉ hPfin.toFinset.filter (fun w => P.pmf w ≤ t) := by simp [not_le.mpr hgt]
              rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2),
                  mul_zero, add_zero]; field_simp [hhiX_pos.ne']
            · have h1 : z ∉ hPfin.toFinset.filter (fun w => t < P.pmf w) := by simp [hgt]
              have h2 : z ∈ hPfin.toFinset.filter (fun w => P.pmf w ≤ t) := Finset.mem_filter.mpr ⟨hzS, not_lt.mp hgt⟩
              rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h),
                  mul_zero, zero_add]; field_simp [show 1 - αX ≠ 0 by linarith]
          · have h1 : z ∉ hPfin.toFinset.filter (fun w => t < P.pmf w) := by simp [hzS]
            have h2 : z ∉ hPfin.toFinset.filter (fun w => P.pmf w ≤ t) := by simp [hzS]
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2),
                mul_zero, mul_zero, add_zero]
            by_contra hne; exact hzS ((Set.Finite.mem_toFinset _).mpr (lt_of_le_of_ne (P.nonneg z) (Ne.symm hne)))
        have hmix := entropy_conv_mix_ge hαX0 hαX1.le P P_hi P_lo Q_lo
          (condPMF_hasFiniteSupport P _ hhiX_pos) hPlo_fin hQlo_fin hPmix
        have hhi_ge : Q_lo.entropy ≤ (P_hi.conv Q_lo).entropy :=
          entropy_conv_ge_right P_hi Q_lo (hasFiniteEntropy_of_finiteSupport _ (condPMF_hasFiniteSupport P _ hhiX_pos))
            (hasFiniteEntropy_of_finiteSupport _ hQlo_fin)
        nlinarith
    -- On the light-light branch `(P_lo, Q_lo)`, apply `peak_two_summand_epi` + `tangent_line_epi_le`!
    set p' := min 1 (t / (1 - αX))
    set q' := min 1 (t / (1 - αY))
    have hp'_bound : ∀ z : ℤ, P_lo.pmf z ≤ p' := fun z => le_min (pmf_le_one P_lo z) (hPlo_max z)
    have hq'_bound : ∀ z : ℤ, Q_lo.pmf z ≤ q' := fun z => le_min (pmf_le_one Q_lo z) (hQlo_max z)
    have hpeak := peak_two_summand_epi P_lo Q_lo hPlo_fin hQlo_fin hp'_bound hq'_bound (min_le_left _ _) (min_le_left _ _)
    have htan := tangent_line_epi_le x y P_lo.entropy Q_lo.entropy
    dsimp only at htan
    have hll : lam * P_lo.entropy + mu * Q_lo.entropy + c - remainderR (Real.sqrt (p' * q')) ≤
        (P_lo.conv Q_lo).entropy := by
      change (1 / 2 : ℝ) * Real.log (Real.exp (2 * P_lo.entropy) + Real.exp (2 * Q_lo.entropy)) -
        remainderR (Real.sqrt (p' * q')) ≤ (P_lo.conv Q_lo).entropy at hpeak
      have htan' : lam * P_lo.entropy + mu * Q_lo.entropy + c ≤
          (1 / 2 : ℝ) * Real.log (Real.exp (2 * P_lo.entropy) + Real.exp (2 * Q_lo.entropy)) := htan
      linarith
    -- Bound `(1 - αY) * (1 - αX) * R(√(p' q')) ≤ R(t)` via `mul_remainderR_le`!
    set Pprob := (1 - αY) * (1 - αX)
    have hPprob0 : 0 ≤ Pprob := mul_nonneg (by linarith) (by linarith)
    have hPprob1 : Pprob ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
    have hprod_le : Pprob * (p' * q') ≤ t ^ 2 := by
      have h1mX_pos : 0 < 1 - αX := sub_pos.mpr hαX1
      have h1mY_pos : 0 < 1 - αY := sub_pos.mpr hαY1
      have hp'0 : 0 ≤ p' := le_min zero_le_one (div_nonneg ht0.le h1mX_pos.le)
      have hq'0 : 0 ≤ q' := le_min zero_le_one (div_nonneg ht0.le h1mY_pos.le)
      have h1 : p' * q' ≤ (t / (1 - αX)) * (t / (1 - αY)) :=
        mul_le_mul (min_le_right _ _) (min_le_right _ _) hq'0 (div_nonneg ht0.le h1mX_pos.le)
      have h2 : Pprob * ((t / (1 - αX)) * (t / (1 - αY))) = t ^ 2 := by
        calc Pprob * ((t / (1 - αX)) * (t / (1 - αY)))
            = ((1 - αX) * (t / (1 - αX))) * ((1 - αY) * (t / (1 - αY))) := by dsimp only [Pprob]; ring
          _ = t * t := by rw [mul_div_cancel₀ _ h1mX_pos.ne', mul_div_cancel₀ _ h1mY_pos.ne']
          _ = t ^ 2 := by ring
      calc Pprob * (p' * q') ≤ Pprob * ((t / (1 - αX)) * (t / (1 - αY))) :=
            mul_le_mul_of_nonneg_left h1 hPprob0
        _ = t ^ 2 := h2
    have hR_le : Pprob * remainderR (Real.sqrt (p' * q')) ≤ remainderR t :=
      mul_remainderR_le hPprob0 hPprob1
        (le_min zero_le_one (div_nonneg ht0.le (sub_pos.mpr hαX1).le)) (min_le_left _ _)
        (le_min zero_le_one (div_nonneg ht0.le (sub_pos.mpr hαY1).le)) (min_le_left _ _)
        ht0 ht1 hprod_le
    -- Assemble all branches!
    rw [← htangent_eq]
    have h1mY : 0 ≤ 1 - αY := by linarith
    have h1mX : 0 ≤ 1 - αX := by linarith
    have hcomb1 : αY * x + (1 - αY) * αX * Q_lo.entropy + Pprob * (lam * P_lo.entropy + mu * Q_lo.entropy + c) -
        Pprob * remainderR (Real.sqrt (p' * q')) ≤ (P.conv Q).entropy := by
      have h1 : (1 - αX) * (lam * P_lo.entropy + mu * Q_lo.entropy + c - remainderR (Real.sqrt (p' * q'))) ≤
          (1 - αX) * (P_lo.conv Q_lo).entropy := mul_le_mul_of_nonneg_left hll h1mX
      have h2 : αX * Q_lo.entropy + (1 - αX) * (lam * P_lo.entropy + mu * Q_lo.entropy + c - remainderR (Real.sqrt (p' * q'))) ≤
          (P.conv Q_lo).entropy := by linarith [h1, hstepX]
      have h3 := mul_le_mul_of_nonneg_left h2 h1mY
      have hEq : αY * x + (1 - αY) * (αX * Q_lo.entropy + (1 - αX) * (lam * P_lo.entropy + mu * Q_lo.entropy + c - remainderR (Real.sqrt (p' * q')))) =
          αY * x + (1 - αY) * αX * Q_lo.entropy + Pprob * (lam * P_lo.entropy + mu * Q_lo.entropy + c) -
            Pprob * remainderR (Real.sqrt (p' * q')) := by
        dsimp only [Pprob]; ring
      linarith [h3, hstepY, hEq]
    -- Use `hPlo_key : (1 - αX) * x + αX * (x - y + 1) ≤ (1 - αX) * P_lo.entropy`
    -- and `hQlo_key : (1 - αY) * y + αY * 1 ≤ (1 - αY) * Q_lo.entropy`
    have hsurp1 : 0 ≤ αY * (mu * (x - y + 1) - c) := mul_nonneg hαY0 (by linarith)
    have hsurp2 : 0 ≤ (1 - αY) * αX * (lam * (Q_lo.entropy - y + 1) - c) := by
      refine mul_nonneg (mul_nonneg h1mY hαX0) ?_
      have h1 : 1 ≤ Q_lo.entropy - y + 1 := by linarith
      nlinarith
    have hlm : lam + mu = 1 := by dsimp only [mu]; ring
    have halg : αY * x + (1 - αY) * αX * Q_lo.entropy + Pprob * (lam * P_lo.entropy + mu * Q_lo.entropy + c) -
        (lam * x + mu * y + c) =
        αY * (mu * (x - y + 1) - c) + (1 - αY) * αX * (lam * (Q_lo.entropy - y + 1) - c) +
          (1 - αY) * lam * ((1 - αX) * P_lo.entropy - ((1 - αX) * x + αX * (x - y + 1))) +
          mu * ((1 - αY) * Q_lo.entropy - ((1 - αY) * y + αY)) := by
      dsimp only [Pprob, mu]; ring
    have ht1_nn : 0 ≤ (1 - αY) * lam * ((1 - αX) * P_lo.entropy - ((1 - αX) * x + αX * (x - y + 1))) :=
      mul_nonneg (mul_nonneg h1mY hlam0.le) (by linarith)
    have ht2_nn : 0 ≤ mu * ((1 - αY) * Q_lo.entropy - ((1 - αY) * y + αY)) :=
      mul_nonneg hmu0.le (by linarith)
    linarith

/-- **Theorem 1 (Unequal-Entropy Two-Summand Discrete EPI, eq. (3))**:
    For any discrete torsion-free abelian group `G` and finite-entropy `P, Q : GroupPMF G`
    with `x := H(P) ≥ y := H(Q) ≥ 0`,
    `H(P * Q) ≥ ½ ln(e^{2x} + e^{2y}) - R(min 1 (exp(2 - y)))`. -/
theorem two_summand_discrete_epi {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (P Q : GroupPMF G) (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy)
    (hxy : Q.entropy ≤ P.entropy) :
    (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
        remainderR (min 1 (Real.exp (2 - Q.entropy))) ≤ (P.conv Q).entropy := by
  classical
  -- First prove for finitely supported `P, Q : GroupPMF G` using `freeAbelian_projection_preserves_entropy`
  have hfin_G : ∀ (A B : GroupPMF G), A.HasFiniteSupport → B.HasFiniteSupport →
      (1 / 2 : ℝ) * Real.log (Real.exp (2 * A.entropy) + Real.exp (2 * B.entropy)) -
        remainderR (min 1 (Real.exp (2 - min A.entropy B.entropy))) ≤ (A.conv B).entropy := by
    intro A B hAfin hBfin
    let F : Finset G := hAfin.toFinset ∪ hBfin.toFinset
    obtain ⟨gφ, hgφ_add, hgφ_inj, hgφ_ent⟩ := freeAbelian_projection_preserves_entropy F 2
    have hA_supp : A.support ⊆ (F : Set G) := by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hx))
    have hB_supp : B.support ⊆ (F : Set G) := by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hx))
    have hA_supp1 : A.support ⊆ (kFoldSumset F 1 : Set G) := fun x hx => by
      have hxF : x ∈ F := hA_supp hx
      simpa [kFoldSumset] using hxF
    have hB_supp1 : B.support ⊆ (kFoldSumset F 1 : Set G) := fun x hx => by
      have hxF : x ∈ F := hB_supp hx
      simpa [kFoldSumset] using hxF
    have hA_ent : (A.map gφ).entropy = A.entropy := hgφ_ent 1 le_rfl (by omega) A hA_supp1
    have hB_ent : (B.map gφ).entropy = B.entropy := hgφ_ent 1 le_rfl (by omega) B hB_supp1
    -- Also `H((A.map gφ) * (B.map gφ)) = H(A * B)` since `gφ` is a homomorphism on `⟨F⟩` injective on `2F`!
    have hconv_map : (A.map gφ).conv (B.map gφ) = (A.conv B).map gφ := by
      -- Standard homomorphism pushforward of convolution when `A, B` are supported on `F ⊆ ⟨F⟩`
      ext z
      rw [conv_pmf_eq, map_pmf_eq]
      -- Both sides are finite sums over `x ∈ F, y ∈ F` with `gφ x + gφ y = z` (and `gφ (x + y) = gφ x + gφ y`)
      have hAout : ∀ x : G, x ∉ F → A.pmf x = 0 := fun x hx =>
        A.pmf_eq_zero_of_not_mem_support fun h => hx (hA_supp h)
      have hBout : ∀ y : G, y ∉ F → B.pmf y = 0 := fun y hy =>
        B.pmf_eq_zero_of_not_mem_support fun h => hy (hB_supp h)
      have hmapA_zero : ∀ u : ℤ, u ∉ F.image gφ → (A.map gφ).pmf u = 0 := by
        intro u hu; rw [map_pmf_eq]
        have hall : ∀ x : G, (if gφ x = u then A.pmf x else 0) = 0 := fun x => by
          split_ifs with h
          · by_cases hx : x ∈ F
            · exfalso; exact hu (Finset.mem_image.mpr ⟨x, hx, h⟩)
            · exact hAout x hx
          · rfl
        simp_rw [hall]; exact tsum_zero
      have hAB_out : ∀ w : G, w ∉ (F ×ˢ F).image (fun p => p.1 + p.2) → (A.conv B).pmf w = 0 := by
        intro w hw; rw [conv_pmf_eq]
        have hall : ∀ x : G, A.pmf x * B.pmf (w - x) = 0 := fun x => by
          by_cases hx : x ∈ F
          · by_cases hy : w - x ∈ F
            · exfalso; exact hw (Finset.mem_image.mpr ⟨(x, w - x), Finset.mem_product.mpr ⟨hx, hy⟩, by dsimp only; abel⟩)
            · rw [hBout _ hy, mul_zero]
          · rw [hAout _ hx, zero_mul]
        simp_rw [hall]; exact tsum_zero
      have hA_fin : ∀ u : ℤ, (A.map gφ).pmf u = ∑ x ∈ F, if gφ x = u then A.pmf x else 0 := fun u => by
        rw [map_pmf_eq]; exact tsum_eq_sum (s := F) fun x hx => by split_ifs <;> [exact hAout x hx; rfl]
      have hB_fin : ∀ v : ℤ, (B.map gφ).pmf v = ∑ y ∈ F, if gφ y = v then B.pmf y else 0 := fun v => by
        rw [map_pmf_eq]; exact tsum_eq_sum (s := F) fun y hy => by split_ifs <;> [exact hBout y hy; rfl]
      have hAB_fin : ∀ w : G, (A.conv B).pmf w = ∑ x ∈ F, ∑ y ∈ F, if x + y = w then A.pmf x * B.pmf y else 0 := fun w => by
        rw [conv_pmf_eq, tsum_eq_sum (s := F) (fun x hx => by rw [hAout x hx, zero_mul])]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hy : w - x ∈ F
        · rw [Finset.sum_eq_single (w - x)]
          · simp
          · intro y _ hne; simp [show x + y ≠ w by intro h; exact hne (by rw [← h]; abel)]
          · intro h; exact absurd hy h
        · rw [hBout (w - x) hy, mul_zero]
          symm; refine Finset.sum_eq_zero fun y hy' => ?_
          have hne : x + y ≠ w := fun h => hy (by rw [← h]; abel_nf; exact hy')
          simp [hne]
      rw [tsum_eq_sum (s := F.image gφ) (fun u hu => by rw [hmapA_zero u hu, zero_mul]),
          tsum_eq_sum (s := (F ×ˢ F).image (fun p => p.1 + p.2)) (fun w hw => by
            by_cases h : gφ w = z
            · rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), hAB_out w hw]
            · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)])]
      simp_rw [hA_fin, hB_fin, hAB_fin]
      -- Expand LHS = `∑ x ∈ F, ∑ y ∈ F, if gφ x + gφ y = z then A(x) B(y) else 0`
      have hLHS : ∑ u ∈ F.image gφ, (∑ x ∈ F, if gφ x = u then A.pmf x else 0) *
          (∑ y ∈ F, if gφ y = z - u then B.pmf y else 0) =
          ∑ x ∈ F, ∑ y ∈ F, if gφ x + gφ y = z then A.pmf x * B.pmf y else 0 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (gφ x)]
        · simp only [ite_true]
          by_cases h : gφ y = z - gφ x
          · have h' : gφ x + gφ y = z := by omega
            rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h' hn)]
          · have h' : ¬ gφ x + gφ y = z := by omega
            rw [ite_eq_right_iff.mpr (fun hy => absurd hy h), ite_eq_right_iff.mpr (fun hy => absurd hy h'), mul_zero]
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_image.mpr ⟨x, hx, rfl⟩) h
      have hRHS : ∑ w ∈ (F ×ˢ F).image (fun p => p.1 + p.2),
          (if gφ w = z then ∑ x ∈ F, ∑ y ∈ F, if x + y = w then A.pmf x * B.pmf y else 0 else 0) =
          ∑ x ∈ F, ∑ y ∈ F, if gφ (x + y) = z then A.pmf x * B.pmf y else 0 := by
        have hpush : ∀ w : G, (if gφ w = z then ∑ x ∈ F, ∑ y ∈ F, if x + y = w then A.pmf x * B.pmf y else 0 else 0) =
            ∑ x ∈ F, ∑ y ∈ F, if gφ w = z ∧ x + y = w then A.pmf x * B.pmf y else 0 := by
          intro w; split_ifs with hw
          · simp [hw]
          · simp [hw]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.sum_eq_single (x + y)]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩) h
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hxcl : x ∈ AddSubgroup.closure (F : Set G) := AddSubgroup.subset_closure (Finset.mem_coe.mpr hx)
      have hycl : y ∈ AddSubgroup.closure (F : Set G) := AddSubgroup.subset_closure (Finset.mem_coe.mpr hy)
      rw [hgφ_add x y hxcl hycl]
    have hAB_ent : ((A.map gφ).conv (B.map gφ)).entropy = (A.conv B).entropy := by
      rw [hconv_map]
      refine hgφ_ent 2 (by omega) le_rfl (A.conv B) fun w hw => ?_
      by_contra hnot
      have h0 : (A.conv B).pmf w = 0 := by
        rw [conv_pmf_eq]
        have hall : ∀ x : G, A.pmf x * B.pmf (w - x) = 0 := fun x => by
          by_cases hx : x ∈ F
          · by_cases hy : w - x ∈ F
            · exfalso; apply hnot
              have hmem2 : w ∈ kFoldSumset F 2 := by
                have h1 : x ∈ kFoldSumset F 1 := by simpa [kFoldSumset] using hx
                have hw_eq : x + (w - x) = w := by abel
                rw [← hw_eq]
                exact Finset.mem_biUnion.mpr ⟨x, h1, Finset.mem_image.mpr ⟨w - x, hy, rfl⟩⟩
              exact Finset.mem_coe.mpr hmem2
            · rw [B.pmf_eq_zero_of_not_mem_support fun h => hy (hB_supp h), mul_zero]
          · rw [A.pmf_eq_zero_of_not_mem_support fun h => hx (hA_supp h), zero_mul]
        simp_rw [hall]; exact tsum_zero
      exact hw.ne' h0
    have hAmap_fin : (A.map gφ).HasFiniteSupport := by
      refine (F.image gφ).finite_toSet.subset fun z hz => ?_
      by_contra hnot
      have h0 : (A.map gφ).pmf z = 0 := by
        rw [map_pmf_eq gφ A z]
        have hall : ∀ x : G, (if gφ x = z then A.pmf x else 0) = 0 := fun x => by
          split_ifs with h
          · by_cases hx : x ∈ F
            · exfalso; exact hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, h⟩))
            · exact A.pmf_eq_zero_of_not_mem_support fun hm => hx (hA_supp hm)
          · rfl
        simp_rw [hall]; exact tsum_zero
      exact hz.ne' h0
    have hBmap_fin : (B.map gφ).HasFiniteSupport := by
      refine (F.image gφ).finite_toSet.subset fun z hz => ?_
      by_contra hnot
      have h0 : (B.map gφ).pmf z = 0 := by
        rw [map_pmf_eq gφ B z]
        have hall : ∀ x : G, (if gφ x = z then B.pmf x else 0) = 0 := fun x => by
          split_ifs with h
          · by_cases hx : x ∈ F
            · exfalso; exact hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, h⟩))
            · exact B.pmf_eq_zero_of_not_mem_support fun hm => hx (hB_supp hm)
          · rfl
        simp_rw [hall]; exact tsum_zero
      exact hz.ne' h0
    rcases le_total B.entropy A.entropy with hle | hle
    · rw [min_eq_right hle, ← hA_ent, ← hB_ent, ← hAB_ent]
      exact two_summand_epi_int_fin (A.map gφ) (B.map gφ) hAmap_fin hBmap_fin (by rw [hA_ent, hB_ent]; exact hle)
    · rw [min_eq_left hle, add_comm (Real.exp (2 * A.entropy)), ← hA_ent, ← hB_ent, ← hAB_ent, conv_comm]
      exact two_summand_epi_int_fin (B.map gφ) (A.map gφ) hBmap_fin hAmap_fin (by rw [hA_ent, hB_ent]; exact hle)
  -- Now lift to countable-support finite-entropy `P, Q : GroupPMF G` via `countable_truncation_tendsto`!
  -- Exhaust `P.support` and `Q.support` by increasing finite sets `E_P N`, `E_Q N`
  have hP_count : P.support.Countable := P.support_countable
  have hQ_count : Q.support.Countable := Q.support_countable
  have hP_ne : P.support.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ x : G, P.pmf x = 0 := fun x => P.pmf_eq_zero_of_not_mem_support (by rw [h]; exact Set.notMem_empty x)
    have := P.tsum_one; simp_rw [h0, tsum_zero] at this; norm_num at this
  have hQ_ne : Q.support.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ x : G, Q.pmf x = 0 := fun x => Q.pmf_eq_zero_of_not_mem_support (by rw [h]; exact Set.notMem_empty x)
    have := Q.tsum_one; simp_rw [h0, tsum_zero] at this; norm_num at this
  obtain ⟨eP, heP⟩ := hP_count.exists_eq_range hP_ne
  obtain ⟨eQ, heQ⟩ := hQ_count.exists_eq_range hQ_ne
  let EP : ℕ → Finset G := fun N => (Finset.range (N + 1)).image eP
  let EQ : ℕ → Finset G := fun N => (Finset.range (N + 1)).image eQ
  have hEP_mono : Monotone EP := fun a b hab => Finset.image_subset_image (Finset.range_mono (by omega))
  have hEQ_mono : Monotone EQ := fun a b hab => Finset.image_subset_image (Finset.range_mono (by omega))
  have hEP_cov : ∀ x ∈ P.support, ∃ N, x ∈ EP N := by
    intro x hx; rw [heP] at hx; rcases hx with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hEQ_cov : ∀ x ∈ Q.support, ∃ N, x ∈ EQ N := by
    intro x hx; rw [heQ] at hx; rcases hx with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hEP_pos : ∀ N, 0 < ∑ x ∈ EP N, P.pmf x := fun N => by
    have hmem : eP 0 ∈ EP N := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hpos : 0 < P.pmf (eP 0) := by
      have : eP 0 ∈ P.support := by rw [heP]; exact Set.mem_range_self 0
      exact this
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => P.nonneg x) hmem)
  have hEQ_pos : ∀ N, 0 < ∑ x ∈ EQ N, Q.pmf x := fun N => by
    have hmem : eQ 0 ∈ EQ N := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hpos : 0 < Q.pmf (eQ 0) := by
      have : eQ 0 ∈ Q.support := by rw [heQ]; exact Set.mem_range_self 0
      exact this
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => Q.nonneg x) hmem)
  let PN : ℕ → GroupPMF G := fun N => condPMF P (EP N) (hEP_pos N)
  let QN : ℕ → GroupPMF G := fun N => condPMF Q (EQ N) (hEQ_pos N)
  -- Apply `countable_truncation_tendsto` to `(P)`, `(Q)`, and `(P, Q)`!
  have hP_tend : Tendsto (fun N => (PN N).entropy) atTop (𝓝 P.entropy) := by
    have h := (countable_truncation_tendsto (m := 1) (fun _ => P) (fun _ => hP) (fun _ => EP)
      (fun _ N => hEP_mono (Nat.le_succ N)) (fun _ => hEP_cov) (fun _ => hEP_pos)).1
    have h1 : convFin (fun _ : Fin 1 => P) = P := by
      change (dirac 0).conv P = P
      rw [conv_comm, conv_dirac_zero]
    have h2 : ∀ N, convFin (fun _ : Fin 1 => condPMF P (EP N) (hEP_pos N)) = PN N := fun N => by
      change (dirac 0).conv (PN N) = PN N
      rw [conv_comm, conv_dirac_zero]
    rw [h1] at h
    simpa [h2] using h
  have hQ_tend : Tendsto (fun N => (QN N).entropy) atTop (𝓝 Q.entropy) := by
    have h := (countable_truncation_tendsto (m := 1) (fun _ => Q) (fun _ => hQ) (fun _ => EQ)
      (fun _ N => hEQ_mono (Nat.le_succ N)) (fun _ => hEQ_cov) (fun _ => hEQ_pos)).1
    have h1 : convFin (fun _ : Fin 1 => Q) = Q := by
      change (dirac 0).conv Q = Q
      rw [conv_comm, conv_dirac_zero]
    have h2 : ∀ N, convFin (fun _ : Fin 1 => condPMF Q (EQ N) (hEQ_pos N)) = QN N := fun N => by
      change (dirac 0).conv (QN N) = QN N
      rw [conv_comm, conv_dirac_zero]
    rw [h1] at h
    simpa [h2] using h
  have hPQ_tend : Tendsto (fun N => ((PN N).conv (QN N)).entropy) atTop (𝓝 (P.conv Q).entropy) := by
    let Y : Fin 2 → GroupPMF G := ![P, Q]
    let E : Fin 2 → ℕ → Finset G := ![EP, EQ]
    have hY : ∀ i : Fin 2, (Y i).HasFiniteEntropy := fun i => by fin_cases i <;> [exact hP; exact hQ]
    have hEm : ∀ i : Fin 2, ∀ N, E i N ⊆ E i (N + 1) := fun i N => by
      fin_cases i <;> [exact hEP_mono (Nat.le_succ N); exact hEQ_mono (Nat.le_succ N)]
    have hEc : ∀ i : Fin 2, ∀ x ∈ (Y i).support, ∃ N, x ∈ E i N := fun i => by fin_cases i <;> [exact hEP_cov; exact hEQ_cov]
    have hEp : ∀ i : Fin 2, ∀ N, 0 < ∑ x ∈ E i N, (Y i).pmf x := fun i => by fin_cases i <;> [exact hEP_pos; exact hEQ_pos]
    have h := (countable_truncation_tendsto (m := 2) Y hY E hEm hEc hEp).1
    have hconv_eq : convFin Y = P.conv Q := by
      change ((dirac 0).conv (Y 0)).conv (Y 1) = P.conv Q
      change ((dirac 0).conv P).conv Q = P.conv Q
      rw [conv_comm (dirac 0) P, conv_dirac_zero]
    have hconvN_eq : ∀ N, convFin (fun i => condPMF (Y i) (E i N) (hEp i N)) = (PN N).conv (QN N) := fun N => by
      change ((dirac 0).conv (condPMF (Y 0) (E 0 N) (hEp 0 N))).conv (condPMF (Y 1) (E 1 N) (hEp 1 N)) =
        (PN N).conv (QN N)
      rw [conv_comm (dirac 0), conv_dirac_zero]
      rfl
    rw [hconv_eq] at h
    simpa [hconvN_eq] using h
  -- Continuity of `R(min 1 (exp(2 - u)))` at `u = Q.entropy`
  have hR_cont : Continuous (fun u : ℝ => remainderR (min 1 (Real.exp (2 - u)))) := by
    have hpos : ∀ u : ℝ, 0 < min 1 (Real.exp (2 - u)) := fun u => lt_min zero_lt_one (Real.exp_pos _)
    have hrew : (fun u : ℝ => remainderR (min 1 (Real.exp (2 - u)))) =
        fun u : ℝ => ((min 1 (Real.exp (2 - u))) ^ 2 / 4) *
          (1 + Real.log (4 / (min 1 (Real.exp (2 - u))) ^ 2)) := by
      funext u; exact remainderR_eq_of_pos (hpos u)
    rw [hrew]
    have hbase : Continuous (fun u : ℝ => min 1 (Real.exp (2 - u))) :=
      continuous_const.min (Real.continuous_exp.comp (continuous_const.sub continuous_id))
    refine ((hbase.pow 2).div_const 4).mul (continuous_const.add ?_)
    refine Continuous.log (continuous_const.div (hbase.pow 2) fun u => (pow_pos (hpos u) 2).ne')
      fun u => (div_pos (by norm_num) (pow_pos (hpos u) 2)).ne'
  have hLHS_tend : Tendsto (fun N =>
      (1 / 2 : ℝ) * Real.log (Real.exp (2 * (PN N).entropy) + Real.exp (2 * (QN N).entropy)) -
        remainderR (min 1 (Real.exp (2 - min (PN N).entropy (QN N).entropy))))
      atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
        remainderR (min 1 (Real.exp (2 - min P.entropy Q.entropy))))) := by
    refine Tendsto.sub ?_ ?_
    · refine Tendsto.const_mul (1 / 2 : ℝ) ?_
      refine (Real.continuousAt_log (by positivity)).tendsto.comp ?_
      exact ((Real.continuous_exp.tendsto _).comp (hP_tend.const_mul 2)).add
        ((Real.continuous_exp.tendsto _).comp (hQ_tend.const_mul 2))
    · exact (hR_cont.tendsto _).comp (hP_tend.min hQ_tend)
  rw [min_eq_right hxy] at hLHS_tend
  exact le_of_tendsto_of_tendsto hLHS_tend hPQ_tend
    (Filter.Eventually.of_forall fun N =>
      hfin_G (PN N) (QN N) (condPMF_hasFiniteSupport P (EP N) (hEP_pos N))
        (condPMF_hasFiniteSupport Q (EQ N) (hEQ_pos N)))

/-- **Theorem 1, Explicit Exponential Bounds (eq. (4))**:
    For all discrete torsion-free abelian groups `G` and finite-entropy `P, Q : GroupPMF G`
    with `x := H(P) ≥ y := H(Q) ≥ 0`:
    1. `H(P * Q) ≥ ½ ln(e^{2x} + e^{2y}) - min ((e⁴ / 2) (1 + y) e^{-2y}) (½ e^{-2(x - y)})`;
    2. `H(P * Q) ≥ ½ ln(e^{2x} + e^{2y}) - (e² / 2) √(1 + x) e^{-x}`. -/
theorem two_summand_discrete_epi_explicit {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (P Q : GroupPMF G) (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy)
    (hxy : Q.entropy ≤ P.entropy) :
    (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
        min ((Real.exp 4 / 2) * (1 + Q.entropy) * Real.exp (-2 * Q.entropy))
            ((1 / 2 : ℝ) * Real.exp (-2 * (P.entropy - Q.entropy))) ≤ (P.conv Q).entropy ∧
    (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
        (Real.exp 2 / 2) * Real.sqrt (1 + P.entropy) * Real.exp (-P.entropy) ≤ (P.conv Q).entropy := by
  have hmain := two_summand_discrete_epi P Q hP hQ hxy
  have hR := remainderR_le_exp_bound (entropy_nonneg Q)
  have h1 : (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
      (Real.exp 4 / 2) * (1 + Q.entropy) * Real.exp (-2 * Q.entropy) ≤ (P.conv Q).entropy := by
    linarith
  have h2 : (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
      (1 / 2 : ℝ) * Real.exp (-2 * (P.entropy - Q.entropy)) ≤ (P.conv Q).entropy := by
    have hge := entropy_conv_ge_left P Q hP hQ
    have hlog : (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) =
        P.entropy + (1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 * (P.entropy - Q.entropy))) := by
      have hfac : Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy) =
          Real.exp (2 * P.entropy) * (1 + Real.exp (-2 * (P.entropy - Q.entropy))) := by
        rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
    have hln : Real.log (1 + Real.exp (-2 * (P.entropy - Q.entropy))) ≤ Real.exp (-2 * (P.entropy - Q.entropy)) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-2 * (P.entropy - Q.entropy)))]
    linarith
  have hmin : (1 / 2 : ℝ) * Real.log (Real.exp (2 * P.entropy) + Real.exp (2 * Q.entropy)) -
      min ((Real.exp 4 / 2) * (1 + Q.entropy) * Real.exp (-2 * Q.entropy))
          ((1 / 2 : ℝ) * Real.exp (-2 * (P.entropy - Q.entropy))) ≤ (P.conv Q).entropy := by
    rcases le_total ((Real.exp 4 / 2) * (1 + Q.entropy) * Real.exp (-2 * Q.entropy))
        ((1 / 2 : ℝ) * Real.exp (-2 * (P.entropy - Q.entropy))) with h | h
    · rw [min_eq_left h]; exact h1
    · rw [min_eq_right h]; exact h2
  refine ⟨hmin, ?_⟩
  have hgeom := min_exp_bounds_le_geom (entropy_nonneg Q) hxy
  linarith

end HeavyAtomSplitAndMain

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

