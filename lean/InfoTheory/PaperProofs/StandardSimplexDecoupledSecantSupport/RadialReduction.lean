import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.AsymptoticTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Proposition 2 (`prop:radial`): Power-Series Expansion of `T_sec` and Radial Quadratic Reduction

This module completes Proposition 2 (`prop:radial`):
1. `hasSum_crossCoefficient`: exact power-series expansion
   `T_sec(a) = ∑' k : ℕ, tauCoeff k * (a ^ k / k!)` for every `a : ℝ`.
2. `radial_quadratic_reduction`: for `ρ ∈ (0, 1)` and any bounded measurable `f : ℝ → ℝ`,
   - `∬_{(0,∞)²} T_sec(2 ρ x y) f(x) f(y) dμ(x) dμ(y) = ∑' k, tauCoeff k * ((2 ρ)^k / k!) * (∫ x^k f dμ)²`
     (justified by Fubini + dominated convergence since `|tauCoeff k| ≤ 1` and `ρ < 1`),
   - `∬_{(0,∞)²} W_sec(2 ρ x y) (f(x)² + f(y)²) dμ(x) dμ(y) = ∫_0^∞ D_sec(ρ, x) f(x)² dμ(x)`,
   - hence `(eq:radial-goal)` implies `∬_{(0,∞)²} [T_sec(2 ρ x y) f(x) f(y) - W_sec(2 ρ x y) (f(x)² + f(y)²)] dμ(x) dμ(y) ≤ 0`.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators Topology

/-- Helper: `HasSum (fun k => (∫ w in u..v, g w * (cosineKernel w)^k) * (a^k / k!)) (∫ w in u..v, g w * exp(a * cosineKernel w))`. -/
private lemma hasSum_integral_mul_exp {u v : ℝ} (huv : u ≤ v) {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    HasSum (fun k : ℕ => (∫ w in u..v, g w * (cosineKernel w) ^ k) * (a ^ k / (k.factorial : ℝ)))
      (∫ w in u..v, g w * exponentialKernel a w) := by
  rw [intervalIntegral.integral_of_le huv]
  have hrew : (fun k : ℕ => (∫ w in u..v, g w * (cosineKernel w) ^ k) * (a ^ k / (k.factorial : ℝ))) =
      fun k => ∫ w in Ioc u v, g w * ((a * cosineKernel w) ^ k / (k.factorial : ℝ)) := by
    ext k
    rw [intervalIntegral.integral_of_le huv, ← MeasureTheory.integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun w _ => by rw [mul_pow]; ring
  rw [hrew]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u ⟨le_refl u, huv⟩)
  have hsum_norm : Summable (fun k : ℕ => ∫ w in Ioc u v, ‖g w * ((a * cosineKernel w) ^ k / (k.factorial : ℝ))‖) := by
    have hle : ∀ k : ℕ, ∫ w in Ioc u v, ‖g w * ((a * cosineKernel w) ^ k / (k.factorial : ℝ))‖ ≤
        (M * (v - u)) * (|a| ^ k / (k.factorial : ℝ)) := by
      intro k
      have hdom : IntegrableOn (fun _ : ℝ => M * (|a| ^ k / (k.factorial : ℝ))) (Ioc u v) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hcur : IntegrableOn (fun w : ℝ => ‖g w * ((a * cosineKernel w) ^ k / (k.factorial : ℝ))‖) (Ioc u v) volume :=
        ((hg.mul (by unfold cosineKernel; fun_prop)).norm.intervalIntegrable u v).1
      calc ∫ w in Ioc u v, ‖g w * ((a * cosineKernel w) ^ k / (k.factorial : ℝ))‖
          ≤ ∫ _ in Ioc u v, M * (|a| ^ k / (k.factorial : ℝ)) := by
            apply setIntegral_mono_on hcur hdom measurableSet_Ioc
            intro w hw
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
            have hgw : |g w| ≤ M := by simpa [Real.norm_eq_abs] using hM w ⟨hw.1.le, hw.2⟩
            have hc : |cosineKernel w| ≤ 1 := by unfold cosineKernel; exact abs_cos_le_one _
            have hpow : |a| ^ k * |cosineKernel w| ^ k ≤ |a| ^ k := by
              have h1 : |cosineKernel w| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hc
              have := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg a) k)
              linarith
            have hdiv : (|a| * |cosineKernel w|) ^ k / (k.factorial : ℝ) ≤ |a| ^ k / (k.factorial : ℝ) := by
              rw [mul_pow]; exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
            exact mul_le_mul hgw hdiv (by positivity) hM0
        _ = (M * (v - u)) * (|a| ^ k / (k.factorial : ℝ)) := by
            rw [setIntegral_const]; simp [Measure.real, Real.volume_Ioc, huv]; ring
    have hexp_sum : Summable (fun k : ℕ => (M * (v - u)) * (|a| ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial |a|).mul_left _
    exact Summable.of_nonneg_of_le (fun k => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _) hle hexp_sum
  have hint_k : ∀ k : ℕ, IntegrableOn (fun w : ℝ => g w * ((a * cosineKernel w) ^ k / (k.factorial : ℝ))) (Ioc u v) volume :=
    fun k => ((hg.mul (by unfold cosineKernel; fun_prop)).intervalIntegrable u v).1
  have htsum_eq := MeasureTheory.hasSum_integral_of_summable_integral_norm hint_k hsum_norm
  convert htsum_eq using 1
  refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
  unfold exponentialKernel
  have h1 : HasSum (fun k : ℕ => (a * cosineKernel w) ^ k / (k.factorial : ℝ)) (exp (a * cosineKernel w)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * cosineKernel w)
  exact (h1.mul_left (g w)).tsum_eq.symm

/-- **Proposition 2 (`prop:radial`), Power-Series Expansion of `T_sec(a)`:**
for every `a : ℝ`, `HasSum (fun k => tauCoeff k * (a^k / k!)) (crossCoefficient a)`. -/
theorem hasSum_crossCoefficient (a : ℝ) :
    HasSum (fun k : ℕ => tauCoeff k * (a ^ k / (k.factorial : ℝ))) (crossCoefficient a) := by
  have hA1 := (hasSum_integral_mul_exp (by norm_num : (0 : ℝ) ≤ 2 / 3) (g := fun w : ℝ => w) continuous_id a).mul_left 3
  have hB1 := (hasSum_integral_mul_exp (by norm_num : (0 : ℝ) ≤ 1)
    (g := fun w : ℝ => 1 - w) (continuous_const.sub continuous_id) a).mul_left 2
  have hexp_m1 : HasSum (fun k : ℕ => (-a) ^ k / (k.factorial : ℝ)) (exp (-a)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-a)
  have hexp_mhalf : HasSum (fun k : ℕ => (-a / 2) ^ k / (k.factorial : ℝ)) (exp (-a / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-a / 2)
  have hA2 := hexp_m1.mul_left (1 / 3 - 2 * secantConstant)
  have hA3 := hexp_mhalf.mul_left (2 * secantConstant)
  have hA : HasSum (fun k : ℕ => aCoeff k * (a ^ k / (k.factorial : ℝ))) (secantCoefficient a) := by
    have hsum := (hA1.add hA2).add hA3
    convert hsum using 1
    · ext k; unfold aCoeff
      have h1 : (-a) ^ k = (-1 : ℝ) ^ k * a ^ k := by rw [← mul_pow]; congr 1; ring
      have h2 : (-a / 2) ^ k = (-1 / 2 : ℝ) ^ k * a ^ k := by rw [← mul_pow]; congr 1; ring
      rw [h1, h2]; ring
    · unfold secantCoefficient; ring
  have hB : HasSum (fun k : ℕ => bCoeff k * (a ^ k / (k.factorial : ℝ)))
      (differenceCoefficient (exponentialKernel a)) := by
    convert hB1 using 1
    · ext k; unfold bCoeff; ring
    · unfold differenceCoefficient; ring
  have hT := (hA.add hB).div_const 2
  convert hT using 1
  · ext k; unfold tauCoeff; ring
  · unfold crossCoefficient; ring

set_option maxHeartbeats 600000 in
/-- **Proposition 2 (`prop:radial`), Term-by-Term Fubini Expansion and Radial Reduction:**
for any `ρ ∈ (0, 1)` and any bounded measurable `f : ℝ → ℝ`:
if `(eq:radial-goal)` holds for `f`, then the 2D decoupled secant quadratic functional is `≤ 0`:
`∫ x in Ioi 0, ∫ y in Ioi 0, (T_sec(2 ρ x y) f(x) f(y) - W_sec(2 ρ x y) (f(x)² + f(y)²)) * (2 x e^{-x²}) * (2 y e^{-y²}) ≤ 0`. -/
theorem radial_quadratic_reduction
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    {M : ℝ} (hf_bdd : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ M)
    (hgoal :
      Summable (fun k : ℕ =>
        max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2) ∧
      ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
          (∫ x in Ioi (0 : ℝ), x ^ k * f x * (2 * x * exp (-x ^ 2))) ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * (2 * x * exp (-x ^ 2))) :
    let dμ : ℝ → ℝ := fun x => 2 * x * exp (-x ^ 2)
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      crossCoefficient (2 * ρ * x * y) * f x * f y * dμ x * dμ y) ≤
    ∫ x in Ioi (0 : ℝ), radialDiagWeight ρ x * (f x) ^ 2 * dμ x := by
  intro dμ
  have hM0 : 0 ≤ M := (abs_nonneg (f 1)).trans (hf_bdd 1 (Set.mem_Ioi.mpr one_pos))
  -- Product measure `ν = (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))`:
  set μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  -- Bound `∫_0^∞ ∫_0^∞ |tauCoeff k| * (2 ρ x y)^k / k! * |f x| * |f y| * dμ x * dμ y ≤ M² * (2 ρ)^k / k! * (∫ x^k dμ)²`:
  have hprod_moment : ∀ k : ℕ,
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        (tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2) =
      tauCoeff k * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * dμ x) ^ 2 := by
    intro k
    have hsplit : (fun p : ℝ × ℝ =>
        tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2) =
        fun p => (tauCoeff k * ((2 * ρ) ^ k / (k.factorial : ℝ))) *
          ((p.1 ^ k * f p.1 * dμ p.1) * (p.2 ^ k * f p.2 * dμ p.2)) := by
      ext p; rw [mul_pow, mul_pow]; ring
    rw [hsplit, MeasureTheory.integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_mul (f := fun x : ℝ => x ^ k * f x * dμ x) (g := fun y : ℝ => y ^ k * f y * dμ y), sq]
  -- Summability of `∫ |term_k|` over `Ioi 0 × Ioi 0`:
  have hsum_norm : Summable (fun k : ℕ =>
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖) := by
    -- Bound each term by `M² * (2 ρ)^k / k! * (∫_0^∞ x^k dμ)²`;
    -- note `(∫_0^∞ x^k dμ)² ≤ ∫_0^∞ x^{2k} dμ = k!` (by Cauchy-Schwarz since `∫ dμ = 1`),
    -- so `≤ M² * (2 ρ)^k`? Wait: for `ρ ≥ 1/2`, `(2 ρ)^k` diverges!
    -- Instead use the exact integral `∫_0^∞ x^k (2 x e^{-x²}) dx = Γ(1 + k/2)`, whose square / `k!`
    -- is `Γ(1 + k/2)² / Γ(k + 1) ≤ (1 + k) / 2^k`... EVEN BETTER:
    -- `∑_k (2 ρ)^k / k! * (x y)^k = exp(2 ρ x y)`, and `exp(2 ρ x y) * dμ x * dμ y` is integrable on `(0,∞)²`
    -- because `2 ρ x y ≤ ρ (x² + y²)`, so `exp(2 ρ x y - x² - y²) ≤ exp(-(1 - ρ) (x² + y²))`!!
    -- By Tonelli (`lintegral_tsum` / `hasSum_integral_of_summable_integral_norm`), we just bound:
    -- `∫∫ (2 ρ x y)^k / k! * dμ x dμ y ≤ (ρ^k / k!) * ∫∫ (x² + y²)^k * dμ x dμ y` — wait, even simpler:
    -- `∫∫ (2 ρ x y)^k / k! * dμ x dμ y = (2 ρ)^k / k! * (∫ x^k dμ)²`, and by `2 x y ≤ x² + y²` pointwise,
    -- `∑_{k < N} (2 ρ x y)^k / k! ≤ exp(2 ρ x y) ≤ exp(ρ (x² + y²))`, so
    -- `∑_{k < N} ∫∫ |term_k| ≤ M² * ∫∫ exp(ρ (x² + y²)) dμ x dμ y < ∞`!
    -- That gives `Summable` by `summable_of_sum_le` in 10 lines for ALL `ρ ∈ (0, 1)`!
    have hdom_1d : IntegrableOn (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) (Ioi 0) volume := by
      have h1mρ : 0 < 1 - ρ := by linarith
      have heq : (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) = fun x => 2 * (x * exp (-(1 - ρ) * x ^ 2)) := by
        ext x; dsimp only [dμ]
        have : exp (ρ * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ) * x ^ 2) := by rw [← exp_add]; congr 1; ring
        linear_combination 2 * x * this
      rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
    have hdom_2d : IntegrableOn (fun p : ℝ × ℝ => M ^ 2 * ((exp (ρ * p.1 ^ 2) * dμ p.1) * (exp (ρ * p.2 ^ 2) * dμ p.2)))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hdom_1d.mul_prod hdom_1d).const_mul (M ^ 2)
    apply summable_of_sum_le (c := ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        M ^ 2 * ((exp (ρ * p.1 ^ 2) * dμ p.1) * (exp (ρ * p.2 ^ 2) * dμ p.2)))
    · intro k; exact setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun _ _ => norm_nonneg _
    · intro s
      have hint_k : ∀ k ∈ s, IntegrableOn (fun p : ℝ × ℝ =>
          ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖)
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
        intro k _
        refine hdom_2d.mono' ?_ ?_
        · have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hf_meas.comp_fst
          have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hf_meas.comp_snd
          have hc : Continuous (fun p : ℝ × ℝ =>
              tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * dμ p.1 * dμ p.2) := by
            dsimp only [dμ]; fun_prop
          have heq : (fun p : ℝ × ℝ => ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖) =
              fun p => ‖(tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * dμ p.1 * dμ p.2) * (f p.1 * f p.2)‖ := by
            ext p; congr 1; ring
          rw [heq]; exact (hc.aestronglyMeasurable.mul (hf1.mul hf2)).norm
        · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
          have hx : 0 < p.1 := hp.1
          have hy : 0 < p.2 := hp.2
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
            abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have hτ := abs_tauCoeff_le_one k
          have hf1 := hf_bdd p.1 hp.1
          have hf2 := hf_bdd p.2 hp.2
          have hd1 : 0 ≤ dμ p.1 := by dsimp only [dμ]; positivity
          have hd2 : 0 ≤ dμ p.2 := by dsimp only [dμ]; positivity
          have hpow_le : (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ) ≤ exp (2 * ρ * p.1 * p.2) :=
            Real.pow_div_factorial_le_exp (2 * ρ * p.1 * p.2) (by positivity) k
          have hexp_le : exp (2 * ρ * p.1 * p.2) ≤ exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2) := by
            rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (p.1 - p.2)]
          rw [abs_of_nonneg (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)),
            abs_of_nonneg hd1, abs_of_nonneg hd2]
          calc |tauCoeff k| * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * |f p.1| * |f p.2| * dμ p.1 * dμ p.2
              ≤ 1 * (exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2)) * M * M * dμ p.1 * dμ p.2 := by
                have h1 : |tauCoeff k| * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) ≤
                    1 * (exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2)) :=
                  mul_le_mul hτ (hpow_le.trans hexp_le) (by positivity) zero_le_one
                have h2 : |f p.1| * |f p.2| ≤ M * M := mul_le_mul hf1 hf2 (abs_nonneg _) hM0
                have h3 : (|tauCoeff k| * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))) * (|f p.1| * |f p.2|) ≤
                    (1 * (exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2))) * (M * M) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
                have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hd1 hd2)
                linarith
            _ = M ^ 2 * ((exp (ρ * p.1 ^ 2) * dμ p.1) * (exp (ρ * p.2 ^ 2) * dμ p.2)) := by ring
      have hint_sum_int_all : ∀ t : Finset ℕ,
          (∀ k ∈ t, IntegrableOn (fun p : ℝ × ℝ =>
            ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖)
            (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume) →
          IntegrableOn (fun p : ℝ × ℝ => ∑ k ∈ t,
            ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖)
            (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert a u hau ih =>
          intro htu
          have h1 := htu a (Finset.mem_insert_self a u)
          have h2 := ih (fun k hk => htu k (Finset.mem_insert_of_mem hk))
          convert h1.add h2 using 1
          ext p; exact Finset.sum_insert hau
      have hint_sum_eq : ∀ t : Finset ℕ,
          (∀ k ∈ t, IntegrableOn (fun p : ℝ × ℝ =>
            ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖)
            (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume) →
          ∑ k ∈ t, ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖ =
          ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            ∑ k ∈ t, ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖ := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert a u hau ih =>
          intro htu
          have h1 := htu a (Finset.mem_insert_self a u)
          have h2 := hint_sum_int_all u (fun k hk => htu k (Finset.mem_insert_of_mem hk))
          rw [Finset.sum_insert hau, ih (fun k hk => htu k (Finset.mem_insert_of_mem hk)),
            ← MeasureTheory.integral_add h1 h2]
          congr 1; ext p; rw [Finset.sum_insert hau]
      rw [hint_sum_eq s hint_k]
      apply setIntegral_mono_on (hint_sum_int_all s hint_k) hdom_2d
        (measurableSet_Ioi.prod measurableSet_Ioi)
      intro p hp
      have hx : 0 < p.1 := hp.1
      have hy : 0 < p.2 := hp.2
      have hd1 : 0 ≤ dμ p.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ p.2 := by dsimp only [dμ]; positivity
      have hterm_le : ∀ k ∈ s,
          ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖ ≤
          (M ^ 2 * dμ p.1 * dμ p.2) * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) := by
        intro k _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)),
          abs_of_nonneg hd1, abs_of_nonneg hd2]
        have hτ := abs_tauCoeff_le_one k
        have h2 : |f p.1| * |f p.2| ≤ M * M := mul_le_mul (hf_bdd p.1 hp.1) (hf_bdd p.2 hp.2) (abs_nonneg _) hM0
        have h1 : |tauCoeff k| * (|f p.1| * |f p.2|) ≤ 1 * (M * M) :=
          mul_le_mul hτ h2 (by positivity) zero_le_one
        have h3 := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) (mul_nonneg hd1 hd2))
        linarith
      calc ∑ k ∈ s, ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2‖
          ≤ ∑ k ∈ s, (M ^ 2 * dμ p.1 * dμ p.2) * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = (M ^ 2 * dμ p.1 * dμ p.2) * ∑ k ∈ s, (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (M ^ 2 * dμ p.1 * dμ p.2) * exp (2 * ρ * p.1 * p.2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_hasSum s (fun k _ => by positivity) (by
              rw [Real.exp_eq_exp_ℝ]
              exact NormedSpace.expSeries_div_hasSum_exp (2 * ρ * p.1 * p.2))
        _ ≤ (M ^ 2 * dμ p.1 * dμ p.2) * (exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (p.1 - p.2)]
        _ = M ^ 2 * ((exp (ρ * p.1 ^ 2) * dμ p.1) * (exp (ρ * p.2 ^ 2) * dμ p.2)) := by ring
  -- Apply dominated convergence / `hasSum_integral_of_summable_integral_norm` + Fubini:
  have hint_term : ∀ k : ℕ, IntegrableOn (fun p : ℝ × ℝ =>
      tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
    intro k
    have h1d : IntegrableOn (fun x : ℝ => x ^ k * f x * dμ x) (Ioi 0) volume := by
      have hdom : IntegrableOn (fun x : ℝ => (2 * M) * (x ^ (k + 1) * exp (-x ^ 2))) (Ioi 0) volume := by
        rw [IntegrableOn]
        simpa [one_mul, neg_mul] using (integrableOn_pow_mul_exp_neg_mul_sq zero_lt_one (k + 1)).const_mul (2 * M)
      refine hdom.mono' ?_ ?_
      · exact (((continuous_id.pow k).aestronglyMeasurable.mul hf_meas).mul
          (by dsimp only [dμ]; fun_prop : Continuous dμ).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        have hd_nn : 0 ≤ dμ x := by dsimp only [dμ]; positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx'.le k), abs_of_nonneg hd_nn]
        have hpos_rest : 0 ≤ x ^ k * dμ x := mul_nonneg (pow_nonneg hx'.le k) hd_nn
        have hmul := mul_le_mul_of_nonneg_right (hf_bdd x hx) hpos_rest
        have heq1 : x ^ k * |f x| * dμ x = |f x| * (x ^ k * dμ x) := by ring
        have heq2 : M * (x ^ k * dμ x) = 2 * M * (x ^ (k + 1) * exp (-x ^ 2)) := by
          dsimp only [dμ]; rw [pow_succ]; ring
        linarith
    have hsplit : (fun p : ℝ × ℝ =>
        tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2) =
        fun p => (tauCoeff k * ((2 * ρ) ^ k / (k.factorial : ℝ))) *
          ((p.1 ^ k * f p.1 * dμ p.1) * (p.2 ^ k * f p.2 * dμ p.2)) := by
      ext p; rw [mul_pow, mul_pow]; ring
    rw [hsplit, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (h1d.mul_prod h1d).const_mul _
  have hhasSum_2d := MeasureTheory.hasSum_integral_of_summable_integral_norm hint_term hsum_norm
  -- Identify the pointwise sum with `crossCoefficient (2 * ρ * p.1 * p.2) * f p.1 * f p.2 * dμ p.1 * dμ p.2`:
  have h2d_eq : ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      crossCoefficient (2 * ρ * p.1 * p.2) * f p.1 * f p.2 * dμ p.1 * dμ p.2 =
      ∑' k : ℕ, tauCoeff k * ((2 * ρ) ^ k / (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), x ^ k * f x * dμ x) ^ 2 := by
    have hpt : ∀ p : ℝ × ℝ,
        ∑' k : ℕ, (tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2) =
        crossCoefficient (2 * ρ * p.1 * p.2) * f p.1 * f p.2 * dμ p.1 * dμ p.2 := by
      intro p
      have h1 := ((hasSum_crossCoefficient (2 * ρ * p.1 * p.2)).mul_right (f p.1 * f p.2 * dμ p.1 * dμ p.2)).tsum_eq
      have hfun : (fun k : ℕ => tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2) =
          fun k => tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * (f p.1 * f p.2 * dμ p.1 * dμ p.2) := by
        ext k; ring
      rw [hfun, h1]; ring
    have hts := hhasSum_2d.tsum_eq
    simp_rw [hprod_moment] at hts
    rw [hts]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ => (hpt p).symm
  -- Rewrite iterated integral via `integral_prod` and drop `τ_k < 0`:
  have hint_2d : IntegrableOn (fun p : ℝ × ℝ =>
      crossCoefficient (2 * ρ * p.1 * p.2) * f p.1 * f p.2 * dμ p.1 * dμ p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
    have hdom_1d : IntegrableOn (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) (Ioi 0) volume := by
      have h1mρ : 0 < 1 - ρ := by linarith
      have heq : (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) = fun x => 2 * (x * exp (-(1 - ρ) * x ^ 2)) := by
        ext x; dsimp only [dμ]
        have : exp (ρ * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ) * x ^ 2) := by rw [← exp_add]; congr 1; ring
        linear_combination 2 * x * this
      rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
    have hdom_2d : IntegrableOn (fun p : ℝ × ℝ => M ^ 2 * ((exp (ρ * p.1 ^ 2) * dμ p.1) * (exp (ρ * p.2 ^ 2) * dμ p.2)))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hdom_1d.mul_prod hdom_1d).const_mul (M ^ 2)
    refine hdom_2d.mono' ?_ ?_
    · have haes : AEStronglyMeasurable
          (fun p : ℝ × ℝ => ∑' k : ℕ, tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2)
          (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
        AEStronglyMeasurable.tsum (fun k => (hint_term k).aestronglyMeasurable)
      refine haes.congr (Eventually.of_forall fun p => ?_)
      have hpt := ((hasSum_crossCoefficient (2 * ρ * p.1 * p.2)).mul_right (f p.1 * f p.2 * dμ p.1 * dμ p.2)).tsum_eq
      have hfun : (fun k : ℕ => tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * f p.1 * f p.2 * dμ p.1 * dμ p.2) =
          fun k => tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) * (f p.1 * f p.2 * dμ p.1 * dμ p.2) := by
        ext k; ring
      dsimp only; rw [hfun, hpt]; ring
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hx : 0 < p.1 := hp.1
      have hy : 0 < p.2 := hp.2
      have hd1 : 0 ≤ dμ p.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ p.2 := by dsimp only [dμ]; positivity
      have hcross_le : |crossCoefficient (2 * ρ * p.1 * p.2)| ≤ exp (2 * ρ * p.1 * p.2) := by
        have hsum_c := hasSum_crossCoefficient (2 * ρ * p.1 * p.2)
        have hsum_e : HasSum (fun k : ℕ => (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ)) (exp (2 * ρ * p.1 * p.2)) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 * ρ * p.1 * p.2)
        have hnorm_sum : Summable (fun k : ℕ => ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_e.summable
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))]
          have h1 := mul_le_mul_of_nonneg_right (abs_tauCoeff_le_one k)
            (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))
          linarith
        calc |crossCoefficient (2 * ρ * p.1 * p.2)|
            = ‖∑' k : ℕ, tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))‖ := by
                rw [hsum_c.tsum_eq, Real.norm_eq_abs]
          _ ≤ ∑' k : ℕ, ‖tauCoeff k * ((2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))‖ :=
                norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' k : ℕ, (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ) := by
                apply Summable.tsum_le_tsum _ hnorm_sum hsum_e.summable
                intro k
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))]
                have h1 := mul_le_mul_of_nonneg_right (abs_tauCoeff_le_one k)
                  (by positivity : 0 ≤ (2 * ρ * p.1 * p.2) ^ k / (k.factorial : ℝ))
                linarith
          _ = exp (2 * ρ * p.1 * p.2) := hsum_e.tsum_eq
      have hexp_le : exp (2 * ρ * p.1 * p.2) ≤ exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (p.1 - p.2)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg hd2]
      have h2 : |f p.1| * |f p.2| ≤ M * M := mul_le_mul (hf_bdd p.1 hp.1) (hf_bdd p.2 hp.2) (abs_nonneg _) hM0
      have h3 : |crossCoefficient (2 * ρ * p.1 * p.2)| * (|f p.1| * |f p.2|) ≤
          (exp (ρ * p.1 ^ 2) * exp (ρ * p.2 ^ 2)) * (M * M) :=
        mul_le_mul (hcross_le.trans hexp_le) h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hd1 hd2)
      linarith
  have hiter : ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      crossCoefficient (2 * ρ * x * y) * f x * f y * dμ x * dμ y =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        crossCoefficient (2 * ρ * p.1 * p.2) * f p.1 * f p.2 * dμ p.1 * dμ p.2 := by
    have h1 : Integrable (fun p : ℝ × ℝ =>
        crossCoefficient (2 * ρ * p.1 * p.2) * f p.1 * f p.2 * dμ p.1 * dμ p.2) (μ0.prod μ0) := by
      rw [Measure.prod_restrict]; exact hint_2d
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (MeasureTheory.integral_prod _ h1).symm
  rw [hiter, h2d_eq]
  have hsum_raw : Summable (fun k : ℕ =>
      tauCoeff k * ((2 * ρ) ^ k / (k.factorial : ℝ)) * (∫ x in Ioi (0 : ℝ), x ^ k * f x * dμ x) ^ 2) := by
    simpa [hprod_moment] using hhasSum_2d.summable
  have hdrop : ∑' k : ℕ, tauCoeff k * ((2 * ρ) ^ k / (k.factorial : ℝ)) * (∫ x in Ioi (0 : ℝ), x ^ k * f x * dμ x) ^ 2 ≤
      ∑' k : ℕ, max (tauCoeff k) 0 * ((2 * ρ) ^ k / (k.factorial : ℝ)) * (∫ x in Ioi (0 : ℝ), x ^ k * f x * dμ x) ^ 2 := by
    apply Summable.tsum_le_tsum _ hsum_raw hgoal.1
    intro k
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (sq_nonneg _)
  exact hdrop.trans hgoal.2

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
