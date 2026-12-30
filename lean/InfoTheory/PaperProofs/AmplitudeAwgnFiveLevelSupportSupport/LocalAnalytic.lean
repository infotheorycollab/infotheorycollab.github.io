import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.OriginCriterion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Appendix Lemma 3 (`lem:hessian`) and Theorem 3 (`thm:local-analytic`)

Formalizes:
1. `Lemma~\ref{lem:hessian}` (Appendix A):
   - `splitKernel_eq_binaryOutPdf`: `R_t(y) = φ(y) e^{-t/2} ∑_{k=0}^∞ t^k y^{2k} / (2k)!` equals
     `g_{√t}(y)` for all `t ≥ 0` and extends holomorphically to `t ∈ ℂ` with
     `‖R_t(y) / φ(y)‖ ≤ exp (‖t‖/2 + √‖t‖ |y|)`.
   - `expPoly_linIndep`: Linear independence of exponential polynomials `∑_{r ∈ S} Q_r(y) e^{r y}`
     over distinct real exponents `r ∈ S`.
   - `local_hessian_neg_def`: Strict negative definiteness of the second variation `F̈ < 0` in every
     nonzero tangent direction `(ẇ, ȧ, ṫ)` at a KKT-optimal symmetric input `P₀`.
2. `Theorem~\ref{thm:local-analytic}` (Parts 1–4):
   - `analytic_transitions_locally_finite` (Part 1): Local finiteness of transition amplitudes from
     real-analyticity of the scalar switching function `s`.
   - `analytic_branch_rule` (Part 2): Exact real-analytic branch formulas `t⋆ = L [s]_+` and
     `V(A, t⋆) = B + G [s]_+^2` from `V_{tt} < 0` and `V_t(A, τ(A)) = 0`.
   - `capacity_branch_C1`, `capacity_branch_jump_odd_order`, `global_monotonicity_iff_odd_upward`
     (Part 3): `C^1` regularity of `C(A)`, `(2m)! G(A₀) c^2 > 0` jump at odd-order zeros, and
     equivalence of global monotonicity of `K(A)` with odd-order upward crossings.
   - `mmse_profile_envelope_identity` (Part 4): `A₀ s'(A₀) = mmse'(0) = ∫ μ₀ dṖ`, including the
     split-chart derivative `d/dt|_{t=0} (w₀ μ₀(√t)) = (1/2) w₀ μ₀''(0)` for smooth even `μ₀`.
-/

open scoped BigOperators Real
open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-! ### Part A: Squared-radius kernel `R_t(y)` and holomorphic growth bound (`lem:hessian`) -/

/-- The squared-radius Gaussian mixture kernel `R_t(y) = φ(y) e^{-t/2} ∑_{k=0}^∞ t^k y^{2k} / (2k)!`. -/
noncomputable def splitKernel (t y : ℝ) : ℝ :=
  stdGauss y * Real.exp (-t / 2) * ∑' k : ℕ, t ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Complex extension of `R_t(y) / φ(y)` in `t ∈ ℂ`. -/
noncomputable def splitKernelRatioC (t : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-t / 2) * ∑' k : ℕ, t ^ k * (y : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)

lemma summable_splitKernel_series (t : ℂ) (y : ℝ) :
    Summable fun k : ℕ => t ^ k * (y : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ) := by
  have hdom : Summable fun k : ℕ => (Real.sqrt ‖t‖ * |y|) ^ (2 * k) / ((2 * k).factorial : ℝ) :=
    (Real.summable_pow_div_factorial (Real.sqrt ‖t‖ * |y|)).comp_injective
      (fun a b h => by omega)
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  have h1 : ‖t‖ ^ k * |y| ^ (2 * k) = (Real.sqrt ‖t‖ * |y|) ^ (2 * k) := by
    rw [mul_pow, pow_mul (Real.sqrt ‖t‖), Real.sq_sqrt (norm_nonneg t)]
  rw [h1]

/-- For `t ≥ 0`, `R_t(y)` coincides with the symmetric binary output density `g_{√t}(y)`. -/
theorem splitKernel_eq_binaryOutPdf {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    splitKernel t y = (DiscreteLaw.binaryLaw (Real.sqrt t)).outPdf y := by
  have hbin : (DiscreteLaw.binaryLaw (Real.sqrt t)).outPdf y =
      stdGauss y * Real.exp (-t / 2) * Real.cosh (Real.sqrt t * y) := by
    unfold DiscreteLaw.outPdf DiscreteLaw.MFun DiscreteLaw.binaryLaw
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq,
      Real.sq_sqrt ht, Real.cosh_eq]
    rw [sub_eq_add_neg (-Real.sqrt t * y), sub_eq_add_neg (Real.sqrt t * y),
      Real.exp_add, Real.exp_add, neg_mul]
    ring
  rw [hbin]
  unfold splitKernel
  congr 1
  -- Show `∑' k, t^k * y^(2k) / (2k)! = cosh (√t * y)` via `exp u = ∑ u^n / n!`
  let u := Real.sqrt t * y
  have heven_sum : ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) = Real.cosh u := by
    rw [Real.cosh_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have h1 := Real.summable_pow_div_factorial u
    have h2 := Real.summable_pow_div_factorial (-u)
    rw [← Summable.tsum_add h1 h2, ← tsum_div_const]
    have hterm : ∀ n : ℕ, (u ^ n / (n.factorial : ℝ) + (-u) ^ n / (n.factorial : ℝ)) / 2 =
        if Even n then u ^ n / (n.factorial : ℝ) else 0 := fun n => by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [if_pos ⟨k, rfl⟩, ← two_mul, neg_pow, Even.neg_one_pow ⟨k, two_mul k⟩, one_mul]; ring
      · rw [if_neg (by intro ⟨m, hm⟩; omega), neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
    simp_rw [hterm]
    have hsum_even : ∑' n : ℕ, (if Even n then u ^ n / (n.factorial : ℝ) else 0) =
        ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b (h : 2 * a = 2 * b) => by omega
      have h1 := hinj.tsum_eq (f := fun n => if Even n then u ^ n / (n.factorial : ℝ) else 0) (by
        intro n hn
        rw [Function.mem_support] at hn
        have he : Even n := by by_contra hne; simp [hne] at hn
        rcases he with ⟨k, rfl⟩
        exact ⟨k, two_mul k⟩)
      rw [← h1]
      exact tsum_congr fun k => by rw [if_pos ⟨k, two_mul k⟩]
    exact hsum_even.symm
  rw [← heven_sum]
  refine tsum_congr fun k => ?_
  dsimp [u]
  rw [mul_pow, pow_mul (Real.sqrt t), Real.sq_sqrt ht]

/-- Complex growth bound from Appendix A: `‖R_t(y) / φ(y)‖ ≤ exp (‖t‖/2 + √‖t‖ |y|)`. -/
theorem norm_splitKernelRatioC_le (t : ℂ) (y : ℝ) :
    ‖splitKernelRatioC t y‖ ≤ Real.exp (‖t‖ / 2 + Real.sqrt ‖t‖ * |y|) := by
  unfold splitKernelRatioC
  rw [norm_mul, Complex.norm_exp, Real.exp_add]
  have h1 : Real.exp (-t / 2).re ≤ Real.exp (‖t‖ / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hre : (-t / 2).re = -(t.re) / 2 := by simp
    rw [hre]
    have h2 : -t.re ≤ ‖t‖ := by linarith [Complex.abs_re_le_norm t, neg_le_abs t.re]
    linarith
  have h2 : ‖∑' k : ℕ, t ^ k * (y : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)‖ ≤
      Real.exp (Real.sqrt ‖t‖ * |y|) := by
    have hsum_n : Summable fun n : ℕ => (Real.sqrt ‖t‖ * |y|) ^ n / (n.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    have hsum_even : Summable fun k : ℕ => (Real.sqrt ‖t‖ * |y|) ^ (2 * k) / ((2 * k).factorial : ℝ) :=
      hsum_n.comp_injective (fun a b h => by omega)
    have hle1 : ‖∑' k : ℕ, t ^ k * (y : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)‖ ≤
        ∑' k : ℕ, (Real.sqrt ‖t‖ * |y|) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      refine (norm_tsum_le_tsum_norm (summable_splitKernel_series t y).norm).trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_splitKernel_series t y).norm hsum_even
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, mul_pow, pow_mul (Real.sqrt ‖t‖), Real.sq_sqrt (norm_nonneg t)]
    have hle2 : ∑' k : ℕ, (Real.sqrt ‖t‖ * |y|) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
        ∑' n : ℕ, (Real.sqrt ‖t‖ * |y|) ^ n / (n.factorial : ℝ) := by
      have hterm : ∀ n : ℕ, (if Even n then (Real.sqrt ‖t‖ * |y|) ^ n / (n.factorial : ℝ) else 0) ≤
          (Real.sqrt ‖t‖ * |y|) ^ n / (n.factorial : ℝ) := fun n => by
        split_ifs
        · exact le_rfl
        · positivity
      have heven_eq : ∑' k : ℕ, (Real.sqrt ‖t‖ * |y|) ^ (2 * k) / ((2 * k).factorial : ℝ) =
          ∑' n : ℕ, (if Even n then (Real.sqrt ‖t‖ * |y|) ^ n / (n.factorial : ℝ) else 0) := by
        have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b (h : 2 * a = 2 * b) => by omega
        have h1 := hinj.tsum_eq (f := fun n => if Even n then (Real.sqrt ‖t‖ * |y|) ^ n / (n.factorial : ℝ) else 0) (by
          intro n hn
          rw [Function.mem_support] at hn
          have he : Even n := by by_contra hne; simp [hne] at hn
          rcases he with ⟨k, rfl⟩
          exact ⟨k, two_mul k⟩)
        rw [← h1]
        exact tsum_congr fun k => by rw [if_pos ⟨k, two_mul k⟩]
      rw [heven_eq]
      exact Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hterm hsum_n) hsum_n
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact hle1.trans hle2
  exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le

/-! ### Part B: Linear independence of exponential polynomials and strict negative definiteness (`lem:hessian`) -/

/-- For any polynomial `Q` and `c > 0`, `Q(y) * exp (-c * y) → 0` as `y → +∞`. -/
lemma tendsto_poly_mul_exp_neg_atTop (Q : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => Q.eval y * Real.exp (-c * y)) atTop (𝓝 0) := by
  have hmon : ∀ k : ℕ, Tendsto (fun y : ℝ => y ^ k * Real.exp (-c * y)) atTop (𝓝 0) := fun k => by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hcomp := h1.comp (Tendsto.const_mul_atTop hc tendsto_id)
    have h2 := hcomp.const_mul (c ^ k)⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun y => ?_
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
    field_simp [hck]
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hrew : (fun y : ℝ => (p + q).eval y * Real.exp (-c * y)) =
        fun y => p.eval y * Real.exp (-c * y) + q.eval y * Real.exp (-c * y) := by
      ext y; simp [Polynomial.eval_add]; ring
    rw [hrew]; simpa using hp.add hq
  | monomial n a =>
    have hrew : (fun y : ℝ => (Polynomial.monomial n a).eval y * Real.exp (-c * y)) =
        fun y => a * (y ^ n * Real.exp (-c * y)) := by
      ext y; simp [Polynomial.eval_monomial]; ring
    rw [hrew]; simpa using (hmon n).const_mul a

private lemma tendsto_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun y => ∑ i ∈ s, f i y) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- If `Q : Polynomial ℝ` satisfies `Q.eval y → 0` as `y → +∞`, then `Q = 0`. -/
lemma poly_eq_zero_of_tendsto_zero {Q : Polynomial ℝ}
    (hlim : Tendsto (fun y : ℝ => Q.eval y) atTop (𝓝 0)) : Q = 0 := by
  by_contra hne
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  -- `Q.eval y / y ^ Q.natDegree → Q.leadingCoeff` as `y → +∞`, while `Q.eval y / y ^ d → 0`
  let d := Q.natDegree
  have hdiv_zero : Tendsto (fun y : ℝ => Q.eval y / y ^ d) atTop (𝓝 0) := by
    by_cases hd : d = 0
    · simpa [hd] using hlim
    · have hinv : Tendsto (fun y : ℝ => (y ^ d)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hd)
      simpa [div_eq_mul_inv] using hlim.mul hinv
  have hdiv_lc : Tendsto (fun y : ℝ => Q.eval y / y ^ d) atTop (𝓝 Q.leadingCoeff) := by
    have hsum : ∀ᶠ y : ℝ in atTop, Q.eval y / y ^ d =
        ∑ k ∈ Finset.range (d + 1), Q.coeff k * (y ^ (d - k))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : y ^ d = y ^ k * y ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
      rw [hpow]
      have hyk : y ^ k ≠ 0 := pow_ne_zero k hy.ne'
      have hydk : y ^ (d - k) ≠ 0 := pow_ne_zero (d - k) hy.ne'
      field_simp [hyk, hydk]
    rw [tendsto_congr' hsum]
    have hlim_sum : Tendsto (fun y : ℝ => ∑ k ∈ Finset.range (d + 1), Q.coeff k * (y ^ (d - k))⁻¹) atTop
        (𝓝 (∑ k ∈ Finset.range (d + 1), if k = d then Q.coeff k else 0)) := by
      refine tendsto_finset_sum' _ fun k hk => ?_
      by_cases hkd : k = d
      · subst hkd; simp
      · rw [if_neg hkd]
        have hpos : d - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
        have hinv : Tendsto (fun y : ℝ => (y ^ (d - k))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hpos)
        simpa using hinv.const_mul (Q.coeff k)
    have heq : (∑ k ∈ Finset.range (d + 1), if k = d then Q.coeff k else 0) = Q.leadingCoeff := by
      rw [Finset.sum_ite_eq' _ d (fun k => Q.coeff k), if_pos (Finset.mem_range.mpr (Nat.lt_succ_self d))]
      rfl
    rwa [heq] at hlim_sum
  exact hlc (tendsto_nhds_unique hdiv_lc hdiv_zero)

/-- Linear independence of exponential polynomials `∑_{r ∈ S} Q_r(y) e^{r y}` over distinct
real exponents `r ∈ S`. -/
theorem expPoly_linIndep : ∀ (S : Finset ℝ) (Q : ℝ → Polynomial ℝ),
    (∀ y : ℝ, ∑ r ∈ S, (Q r).eval y * Real.exp (r * y) = 0) →
    ∀ r ∈ S, Q r = 0 := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro Q hzero r hr
    by_cases hne : S.Nonempty
    · let rMax := S.max' hne
      have hrMax_mem : rMax ∈ S := Finset.max'_mem S hne
      have hQrMax : Q rMax = 0 := by
        refine poly_eq_zero_of_tendsto_zero ?_
        have hrew : ∀ y : ℝ, (Q rMax).eval y =
            -(∑ r ∈ S.erase rMax, (Q r).eval y * Real.exp ((r - rMax) * y)) := fun y => by
          have h1 := hzero y
          rw [← Finset.add_sum_erase S _ hrMax_mem] at h1
          have h2 : (Q rMax).eval y * Real.exp (rMax * y) =
              -(∑ r ∈ S.erase rMax, (Q r).eval y * Real.exp (r * y)) := by linarith
          have hmul := congr_arg (· * Real.exp (-(rMax * y))) h2
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
            neg_mul, Finset.sum_mul] at hmul
          rw [hmul]; congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        simp_rw [hrew]
        have hlim_sum : Tendsto (fun y : ℝ => ∑ r ∈ S.erase rMax, (Q r).eval y * Real.exp ((r - rMax) * y))
            atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _ ∈ S.erase rMax, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finset_sum' _ fun s hs => ?_
          have hs_lt : s < rMax := lt_of_le_of_ne (Finset.le_max' S s (Finset.mem_of_mem_erase hs))
            (Finset.ne_of_mem_erase hs)
          have harg : (fun y : ℝ => (Q s).eval y * Real.exp ((s - rMax) * y)) =
              fun y => (Q s).eval y * Real.exp (-(rMax - s) * y) := by ext y; congr 2; ring
          rw [harg]
          exact tendsto_poly_mul_exp_neg_atTop (Q s) (sub_pos.mpr hs_lt)
        simpa using hlim_sum.neg
      by_cases hreq : r = rMax
      · rwa [hreq]
      · have hzero' : ∀ y : ℝ, ∑ s ∈ S.erase rMax, (Q s).eval y * Real.exp (s * y) = 0 := fun y => by
          have h1 := hzero y
          rw [← Finset.add_sum_erase S _ hrMax_mem, hQrMax, Polynomial.eval_zero, zero_mul, zero_add] at h1
          exact h1
        have hcard_lt : (S.erase rMax).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hrMax_mem
        exact ih (S.erase rMax).card hcard_lt (S.erase rMax) rfl Q hzero' r (Finset.mem_erase.mpr ⟨hreq, hr⟩)
    · exact absurd ⟨r, hr⟩ hne

/-- Strict negative definiteness of the local second variation `F̈` (`lem:hessian`):
if `p₀ > 0` is continuous, `ṗ` is continuous with `∫ (ṗ)^2 / p₀ < ∞` and `ṗ y₀ ≠ 0` at some `y₀`,
and the curvature term `curv ≤ 0`, then `F̈ = -∫ (ṗ)^2 / p₀ + curv < 0` strictly. -/
theorem local_hessian_neg_def {p₀ p_dot : ℝ → ℝ} {curv y₀ : ℝ}
    (hp₀_cont : Continuous p₀) (hp₀_pos : ∀ y, 0 < p₀ y)
    (hpdot_cont : Continuous p_dot) (hpdot_ne : p_dot y₀ ≠ 0)
    (hint : Integrable (fun y => (p_dot y) ^ 2 / p₀ y) volume)
    (hcurv : curv ≤ 0) :
    -(∫ y : ℝ, (p_dot y) ^ 2 / p₀ y) + curv < 0 := by
  have hcont : Continuous (fun y => (p_dot y) ^ 2 / p₀ y) :=
    (hpdot_cont.pow 2).div hp₀_cont fun y => (hp₀_pos y).ne'
  have hnn : ∀ y, 0 ≤ (p_dot y) ^ 2 / p₀ y := fun y => div_nonneg (sq_nonneg _) (hp₀_pos y).le
  have hpos_y₀ : 0 < (p_dot y₀) ^ 2 / p₀ y₀ := div_pos (sq_pos_of_ne_zero hpdot_ne) (hp₀_pos y₀)
  have hint_pos : 0 < ∫ y : ℝ, (p_dot y) ^ 2 / p₀ y :=
    integral_pos_of_integrable_nonneg_ne_zero (x := y₀) hcont hint hnn hpos_y₀.ne'
  linarith

/-! ### Part C: Theorem 3 (`thm:local-analytic`), Parts 1–4 -/

/-- Theorem 3(1a): If `s` is real-analytic at `A₀`, then near `A₀` either `s ≡ 0` (so `1_{s > 0}`
is locally constant) or `s` is nonzero on a punctured neighborhood of `A₀`. -/
theorem analytic_switching_isolated {s : ℝ → ℝ} {A₀ : ℝ} (hs : AnalyticAt ℝ s A₀) :
    (∀ᶠ A in 𝓝 A₀, s A = 0) ∨ (∀ᶠ A in 𝓝[≠] A₀, s A ≠ 0) :=
  hs.eventually_eq_zero_or_eventually_ne_zero

/-- Theorem 3(1b): Local finiteness of transitions: if every point `A₀ > 0` has an open
neighborhood containing at most one point of `𝒯 ⊆ (0, ∞)`, then `𝒯 ∩ K` is finite for every
compact `K ⊆ (0, ∞)`. -/
theorem analytic_transitions_locally_finite {𝒯 : Set ℝ}
    (hloc : ∀ A₀ > 0, ∃ U : Set ℝ, IsOpen U ∧ A₀ ∈ U ∧ (𝒯 ∩ U).Subsingleton)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_pos : K ⊆ Set.Ioi 0) :
    (𝒯 ∩ K).Finite := by
  -- For each `x ∈ K`, pick an open neighborhood `U x` containing at most 1 point of `𝒯`.
  choose U hU_open hU_mem hU_sub using fun x : K => hloc x.1 (hK_pos x.2)
  have hcov : K ⊆ ⋃ x : K, U x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hU_mem ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover U hU_open hcov
  have hsub : 𝒯 ∩ K ⊆ ⋃ x ∈ s, (𝒯 ∩ U x) := fun y ⟨hyT, hyK⟩ => by
    have hmem := hs hyK
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨x, hx_s, hyU⟩ := hmem
    exact ⟨x, hx_s, hyT, hyU⟩
  exact ((Finset.finite_toSet s).biUnion fun x _ => (hU_sub x).finite).subset hsub

/-- Theorem 3(2): Exact real-analytic branch rule from profiled objective `V(A, t)`.
Given `V_t(A, τ(A)) = 0` and `V_{tt}(A, t) < 0` on the segment between `0` and `τ(A)`, with
`s(A) = V_t(A, 0)`, `B(A) = V(A, 0)`, `L(A) = (-∫_0^1 V_{tt}(A, v τ(A)) dv)⁻¹`, and
`G(A) = -L(A)^2 ∫_0^1 v V_{tt}(A, v τ(A)) dv`:
1. `L(A) > 0` and `G(A) > 0`;
2. `τ(A) = L(A) * s(A)`, so `t⋆ := max (τ(A)) 0 = L(A) * max (s(A)) 0`;
3. `V(A, t⋆) = B(A) + G(A) * (max (s(A)) 0)^2`. -/
theorem analytic_branch_rule
    {V Vt Vtt : ℝ → ℝ} {τ : ℝ}
    (hV_d : ∀ t, HasDerivAt V (Vt t) t)
    (hVt_d : ∀ t, HasDerivAt Vt (Vtt t) t)
    (hVtt_cont : Continuous Vtt)
    (hVtt_neg : ∀ t, Vtt t < 0)
    (hτ_root : Vt τ = 0) :
    let s := Vt 0
    let B := V 0
    let L := (-(∫ v in (0 : ℝ)..1, Vtt (v * τ)))⁻¹
    let G := -(L ^ 2) * (∫ v in (0 : ℝ)..1, v * Vtt (v * τ))
    let tStar := max τ 0
    0 < L ∧ 0 < G ∧
    τ = L * s ∧
    tStar = L * max s 0 ∧
    V tStar = B + G * (max s 0) ^ 2 := by
  intro s B L G tStar
  have hI1_neg : ∫ v in (0 : ℝ)..1, Vtt (v * τ) < 0 := by
    have hcont : Continuous (fun v : ℝ => -Vtt (v * τ)) := (hVtt_cont.comp (continuous_id.mul continuous_const)).neg
    have hpos : 0 < ∫ v in (0 : ℝ)..1, -Vtt (v * τ) :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
        (fun v _ => (neg_pos.mpr (hVtt_neg _)).le) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, neg_pos.mpr (hVtt_neg _)⟩
    rw [intervalIntegral.integral_neg] at hpos; linarith
  have hI2_neg : ∫ v in (0 : ℝ)..1, v * Vtt (v * τ) < 0 := by
    have hcont : Continuous (fun v : ℝ => -(v * Vtt (v * τ))) :=
      (continuous_id.mul (hVtt_cont.comp (continuous_id.mul continuous_const))).neg
    have hpos : 0 < ∫ v in (0 : ℝ)..1, -(v * Vtt (v * τ)) :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
        (fun v hv => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith [hv.1]) (hVtt_neg _).le))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (hVtt_neg _))⟩
    rw [intervalIntegral.integral_neg] at hpos; linarith
  have hL_pos : 0 < L := inv_pos.mpr (neg_pos.mpr hI1_neg)
  have hG_pos : 0 < G := by dsimp [G]; nlinarith [sq_pos_of_pos hL_pos]
  -- FTC for `Vt τ - Vt 0 = τ * ∫_0^1 Vtt (v * τ) dv`
  have hftc1 : Vt τ - Vt 0 = τ * ∫ v in (0 : ℝ)..1, Vtt (v * τ) := by
    have hanti : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => Vt (u * τ)) (Vtt (v * τ) * τ) v := fun v _ =>
      (hVt_d (v * τ)).comp v (by simpa using (hasDerivAt_id' v).mul_const τ)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (((hVtt_cont.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
    simp only [one_mul, zero_mul] at hint
    rw [intervalIntegral.integral_mul_const] at hint
    linarith
  have hτ_eq : τ = L * s := by
    rw [hτ_root, zero_sub] at hftc1
    have hs_eq : -s = τ * ∫ v in (0 : ℝ)..1, Vtt (v * τ) := hftc1
    dsimp [L]
    have hne : -(∫ v in (0 : ℝ)..1, Vtt (v * τ)) ≠ 0 := (neg_pos.mpr hI1_neg).ne'
    have hmul : τ * (-(∫ v in (0 : ℝ)..1, Vtt (v * τ))) = s := by linarith [hs_eq]
    rw [← hmul, inv_mul_eq_div, mul_div_cancel_right₀ _ hne]
  -- IBP for `V τ - V 0 = -τ^2 * ∫_0^1 v * Vtt (v * τ) dv`
  have hftc2 : V τ - V 0 = -(τ ^ 2) * ∫ v in (0 : ℝ)..1, v * Vtt (v * τ) := by
    have hanti : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => V (u * τ) - u * τ * Vt (u * τ)) (-(τ ^ 2) * (v * Vtt (v * τ))) v := fun v _ => by
      have h1 : HasDerivAt (fun u => V (u * τ)) (Vt (v * τ) * τ) v :=
        (hV_d (v * τ)).comp v (by simpa using (hasDerivAt_id' v).mul_const τ)
      have h2 : HasDerivAt (fun u => u * τ) τ v := by simpa using (hasDerivAt_id' v).mul_const τ
      have h3 : HasDerivAt (fun u => Vt (u * τ)) (Vtt (v * τ) * τ) v :=
        (hVt_d (v * τ)).comp v (by simpa using (hasDerivAt_id' v).mul_const τ)
      convert h1.sub (h2.mul h3) using 1; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((continuous_const.mul (continuous_id.mul (hVtt_cont.comp (continuous_id.mul continuous_const)))).intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, hτ_root, mul_zero, sub_zero] at hint
    rw [intervalIntegral.integral_const_mul] at hint
    exact hint.symm
  have htStar_eq : tStar = L * max s 0 := by
    dsimp [tStar]; rw [hτ_eq, mul_max_of_nonneg _ _ hL_pos.le, mul_zero]
  have hV_eq : V tStar = B + G * (max s 0) ^ 2 := by
    rcases le_or_gt s 0 with hs | hs
    · have hmax : max s 0 = 0 := max_eq_right hs
      have hτ_le : τ ≤ 0 := by rw [hτ_eq]; exact mul_nonpos_of_nonneg_of_nonpos hL_pos.le hs
      have htStar0 : tStar = 0 := max_eq_right hτ_le
      rw [htStar0, hmax]; dsimp [B]; ring
    · have hmax : max s 0 = s := max_eq_left hs.le
      have hτ_pos : 0 < τ := by rw [hτ_eq]; exact mul_pos hL_pos hs
      have htStarτ : tStar = τ := max_eq_left hτ_pos.le
      rw [htStarτ, hmax]
      have hsq : τ ^ 2 = L ^ 2 * s ^ 2 := by rw [hτ_eq]; ring
      dsimp [B, G]
      have hring : -(τ ^ 2) * ∫ v in (0 : ℝ)..1, v * Vtt (v * τ) =
          -(L ^ 2) * (∫ v in (0 : ℝ)..1, v * Vtt (v * τ)) * s ^ 2 := by rw [hsq]; ring
      linarith [hftc2, hring]
  exact ⟨hL_pos, hG_pos, hτ_eq, htStar_eq, hV_eq⟩

/-- Theorem 3(3a): `C^1` regularity of the capacity branch `C(A) = B(A) + G(A) * [s(A)]_+^2`. -/
theorem capacity_branch_C1 {B G s : ℝ → ℝ} {A₀ B' G' s' : ℝ}
    (hB : HasDerivAt B B' A₀) (hG : HasDerivAt G G' A₀) (hs : HasDerivAt s s' A₀) :
    HasDerivAt (fun A => B A + G A * (max (s A) 0) ^ 2)
      (B' + (G' * (max (s A₀) 0) ^ 2 + G A₀ * (2 * max (s A₀) 0 * s'))) A₀ := by
  have hpos_sq : HasDerivAt (fun u : ℝ => (max u 0) ^ 2) (2 * max (s A₀) 0) (s A₀) := by
    rcases lt_trichotomy (s A₀) 0 with hlt | heq | hgt
    · have hev : (fun u : ℝ => (max u 0) ^ 2) =ᶠ[𝓝 (s A₀)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        rw [max_eq_right hu.le]; ring
      rw [max_eq_right hlt.le, mul_zero]
      exact (hasDerivAt_const (s A₀) (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [heq, max_self, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm' ?_ (by
        have hc : Continuous (fun u : ℝ => |u|) := continuous_abs
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)))
      filter_upwards [self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with u hu
      simp only [slope_def_field, max_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.norm_eq_abs, abs_div]
      rcases le_or_gt u 0 with hle | hgt
      · rw [max_eq_right hle]; simp
      · rw [max_eq_left hgt.le, abs_of_pos (sq_pos_of_pos hgt), abs_of_pos hgt, sq, mul_div_cancel_right₀ _ hgt.ne']
    · have hev : (fun u : ℝ => (max u 0) ^ 2) =ᶠ[𝓝 (s A₀)] fun u => u ^ 2 := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        rw [max_eq_left hu.le]
      rw [max_eq_left hgt.le]
      have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s A₀) (s A₀) := by
        simpa using hasDerivAt_pow 2 (s A₀)
      exact hd.congr_of_eventuallyEq hev
  have hcomp : HasDerivAt (fun A => (max (s A) 0) ^ 2) (2 * max (s A₀) 0 * s') A₀ :=
    hpos_sq.comp A₀ hs
  exact hB.add (hG.mul hcomp)

/-- Theorem 3(3b): At an odd-order zero `s(A) = c * (A - A₀)^m + O((A - A₀)^{m+1})` (`Odd m, c ≠ 0`),
the `(2m)`-th derivative of `G(A) * s(A)^2` at `A₀` equals `(2m)! * G(A₀) * c^2 > 0` (the one-sided
`(2m)`-th derivative jump of `G(A) * [s(A)]_+^2`). -/
theorem capacity_branch_jump_odd_order {G s : ℝ → ℝ} {A₀ c : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hG_pos : 0 < G A₀) (hc : c ≠ 0)
    (hG_smooth : ContDiffAt ℝ (2 * m) G A₀)
    (hs_smooth : ContDiffAt ℝ (2 * m) s A₀)
    (hs_zero : ∀ k < m, iteratedDeriv k s A₀ = 0)
    (hs_lead : iteratedDeriv m s A₀ = (m.factorial : ℝ) * c) :
    iteratedDeriv (2 * m) (fun A => G A * (s A) ^ 2) A₀ =
      ((2 * m).factorial : ℝ) * G A₀ * c ^ 2 ∧
    0 < ((2 * m).factorial : ℝ) * G A₀ * c ^ 2 := by
  -- Use Leibniz rule for `iteratedDeriv (2 * m)` of `G * (s * s)`!
  have hpos : 0 < ((2 * m).factorial : ℝ) * G A₀ * c ^ 2 := by
    have hfac : (0 : ℝ) < ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    positivity
  refine ⟨?_, hpos⟩
  have hsq_smooth : ContDiffAt ℝ (2 * m) (fun A => s A * s A) A₀ := hs_smooth.mul hs_smooth
  have hsq_deriv : ∀ j ≤ 2 * m, iteratedDeriv j (fun A => s A * s A) A₀ =
      if j = 2 * m then ((2 * m).factorial : ℝ) * c ^ 2 else 0 := by
    intro j hj
    have hleib := iteratedDeriv_mul (n := j) (hs_smooth.of_le (by exact_mod_cast hj))
      (hs_smooth.of_le (by exact_mod_cast hj))
    change iteratedDeriv j (s * s) A₀ = _
    rw [hleib]
    by_cases hjeq : j = 2 * m
    · subst hjeq
      rw [if_pos rfl]
      have hterm : ∀ i ∈ Finset.range (2 * m + 1),
          ((2 * m).choose i : ℝ) * iteratedDeriv i s A₀ * iteratedDeriv (2 * m - i) s A₀ =
            if i = m then ((2 * m).choose m : ℝ) * ((m.factorial : ℝ) * c) * ((m.factorial : ℝ) * c) else 0 := by
        intro i hi
        by_cases him : i = m
        · rw [him, if_pos rfl, show 2 * m - m = m by omega, hs_lead]
        · rw [if_neg him]
          rcases lt_or_gt_of_ne him with hlt | hgt
          · rw [hs_zero i hlt]; ring
          · rw [hs_zero (2 * m - i) (by omega)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ m,
        if_pos (Finset.mem_range.mpr (by omega))]
      have hchoose : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) = ((2 * m).factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * m - m = m by omega] at hnat
        exact_mod_cast hnat
      calc ((2 * m).choose m : ℝ) * ((m.factorial : ℝ) * c) * ((m.factorial : ℝ) * c)
          = (((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ)) * c ^ 2 := by ring
        _ = ((2 * m).factorial : ℝ) * c ^ 2 := by rw [hchoose]
    · rw [if_neg hjeq]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_lt : j < 2 * m := lt_of_le_of_ne hj hjeq
      by_cases him : i < m
      · rw [hs_zero i him]; ring
      · rw [hs_zero (j - i) (by omega)]; ring
  have hrew : (fun A => G A * (s A) ^ 2) = G * (fun A => s A * s A) := by ext A; simp [sq]
  rw [hrew, iteratedDeriv_mul hG_smooth hsq_smooth]
  have hterm : ∀ i ∈ Finset.range (2 * m + 1),
      ((2 * m).choose i : ℝ) * iteratedDeriv i G A₀ * iteratedDeriv (2 * m - i) (fun A => s A * s A) A₀ =
        if i = 0 then G A₀ * (((2 * m).factorial : ℝ) * c ^ 2) else 0 := by
    intro i hi
    have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hsq_deriv (2 * m - i) (by omega)]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [if_neg hi0, if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega))]
  ring

/-- Theorem 3(4): MMSE-profile envelope identity (`eq:mmse-slope`):
1. From `mmse(t) = A₀ * V_A(A₀, t) + (if split then 2 * t * V_t(A₀, t) else 0)` with `V_t(A₀, 0) = 0`,
   differentiating at `t = 0` gives `mmse'(0) = A₀ * s'(A₀)`.
2. For a split at `0` with smooth even MSE profile `μ₀`, `t ↦ w₀ * μ₀(√t)` has right derivative
   `(1/2) * w₀ * μ₀''(0)` at `t = 0`. -/
theorem mmse_profile_envelope_identity
    {VA Vt : ℝ → ℝ} {A₀ VAt : ℝ} (isSplit : Bool)
    (hVA : HasDerivAt VA VAt 0) (hVt0 : Vt 0 = 0) (hVt_cont : ContinuousAt Vt 0) :
    HasDerivAt (fun t => A₀ * VA t + if isSplit then 2 * t * Vt t else 0) (A₀ * VAt) 0 := by
  cases isSplit
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hVA.const_mul A₀
  · simp only [↓reduceIte]
    have hsplit_d : HasDerivAt (fun t : ℝ => 2 * t * Vt t) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h1 : Tendsto (fun t : ℝ => 2 * Vt t) (𝓝[≠] 0) (𝓝 0) := by
        have := (hVt_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).const_mul (2 : ℝ)
        rwa [hVt0, mul_zero] at this
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with t ht
      simp only [slope_def_field, mul_zero, zero_mul, sub_zero]
      have htne : t ≠ 0 := ht
      field_simp [htne]
    exact ((hVA.const_mul A₀).add hsplit_d).congr_deriv (add_zero _)

/-- Split-chart distributional tangent identity: for any `C^2` even function `μ₀`,
`t ↦ w₀ * μ₀(√t)` has right derivative `(1/2) * w₀ * μ₀''(0)` at `t = 0⁺`. -/
theorem split_chart_mse_deriv {μ₀ : ℝ → ℝ} (w₀ : ℝ)
    (heven : ∀ x, μ₀ (-x) = μ₀ x) (hsmooth : ContDiff ℝ 2 μ₀) :
    HasDerivWithinAt (fun t => w₀ * μ₀ (Real.sqrt t)) ((1 / 2 : ℝ) * w₀ * deriv (deriv μ₀) 0)
      (Set.Ici 0) 0 := by
  have hd1 : ∀ x, HasDerivAt μ₀ (deriv μ₀ x) x := fun x =>
    (hsmooth.differentiable (by norm_num) x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (deriv μ₀) (deriv (deriv μ₀) x) x := fun x =>
    (((contDiff_succ_iff_deriv (n := 1)).mp hsmooth).2.2.differentiable (by norm_num) x).hasDerivAt
  have hμ'_zero : deriv μ₀ 0 = 0 := by
    have h1 : HasDerivAt (fun x => μ₀ (-x)) (deriv μ₀ 0 * (-1)) 0 := by
      have hc := (hd1 0).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using hc
    have heq : (fun x => μ₀ (-x)) = μ₀ := funext heven
    rw [heq] at h1
    have h2 := h1.unique (hd1 0)
    linarith
  -- Show `(μ₀(√t) - μ₀(0)) / t → (1/2) * μ₀''(0)` as `t → 0⁺` via MVT twice
  have hbase : HasDerivWithinAt (fun t => μ₀ (Real.sqrt t)) ((1 / 2 : ℝ) * deriv (deriv μ₀) 0) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hIci : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x; simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (Ne.symm h2), fun h => ⟨h.le, h.ne'⟩⟩
    rw [hIci]
    -- For every `t > 0`, by Cauchy MVT or MVT on `g(r) = μ₀(r) - μ₀(0) - (1/2) μ₀''(0) r^2`:
    -- Actually, by MVT on `r ↦ μ₀(r)` on `[0, √t]`: `μ₀(√t) - μ₀(0) = √t * μ₀'(ξ)` for `ξ ∈ (0, √t)`.
    -- Wait: MVT on `r ↦ μ₀(r)` gives `√t * μ₀'(ξ)`, which doesn't have the `1/2` factor!
    -- Instead use `h(r) := μ₀(r) - μ₀(0) - (1/2) μ₀''(0) r^2`: `h(0) = h'(0) = h''(0) = 0`,
    -- and by continuity of `h''` at `0`, for any `ε > 0`, `|h''(x)| ≤ ε` on `(-δ, δ)`,
    -- so `|h'(r)| ≤ ε r` and `|h(r)| ≤ ε r^2 / 2` for `r ∈ [0, δ]`!
    -- Thus `|(μ₀(√t) - μ₀(0)) / t - (1/2) μ₀''(0)| = |h(√t)| / t ≤ ε / 2 < ε` for `t ∈ (0, δ^2)`!!
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let h : ℝ → ℝ := fun r => μ₀ r - μ₀ 0 - (1 / 2 : ℝ) * deriv (deriv μ₀) 0 * r ^ 2
    have hh0 : h 0 = 0 := by simp [h]
    have hh_d : ∀ r, HasDerivAt h (deriv μ₀ r - deriv (deriv μ₀) 0 * r) r := fun r => by
      have h1 := hd1 r
      have h2 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * deriv (deriv μ₀) 0 * u ^ 2) (deriv (deriv μ₀) 0 * r) r := by
        convert (hasDerivAt_pow 2 r).const_mul ((1 / 2 : ℝ) * deriv (deriv μ₀) 0) using 1; ring
      exact (h1.sub_const (μ₀ 0)).sub h2
    have hh'_0 : deriv h 0 = 0 := by rw [(hh_d 0).deriv, hμ'_zero]; ring
    have hh_d2 : ∀ r, HasDerivAt (deriv h) (deriv (deriv μ₀) r - deriv (deriv μ₀) 0) r := fun r => by
      have heq : deriv h = fun u => deriv μ₀ u - deriv (deriv μ₀) 0 * u := funext fun u => (hh_d u).deriv
      rw [heq]
      exact (hd2 r).sub (by simpa using (hasDerivAt_id' r).const_mul (deriv (deriv μ₀) 0))
    have hh''_cont : ContinuousAt (fun r => deriv (deriv μ₀) r - deriv (deriv μ₀) 0) 0 :=
      ((((contDiff_succ_iff_deriv (n := 0)).mp ((contDiff_succ_iff_deriv (n := 1)).mp hsmooth).2.2).2.2.continuous).continuousAt).sub
        continuousAt_const
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hh''_cont ε hε
    refine ⟨δ ^ 2, sq_pos_of_pos hδ, fun t ht hdist => ?_⟩
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hrt_lt : Real.sqrt t < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist
      have := Real.sqrt_lt_sqrt ht_pos.le hdist
      rwa [Real.sqrt_sq hδ.le] at this
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    -- MVT on `h` on `[0, √t]` gives `h (√t) = √t * deriv h ξ₁` for `ξ₁ ∈ (0, √t)`
    obtain ⟨ξ₁, hξ₁, hmv1⟩ := exists_deriv_eq_slope h hrt_pos
      (fun r _ => (hh_d r).continuousAt.continuousWithinAt)
      (fun r _ => (hh_d r).differentiableAt.differentiableWithinAt)
    rw [hh0, sub_zero, sub_zero, eq_div_iff hrt_pos.ne'] at hmv1
    -- MVT on `deriv h` on `[0, ξ₁]` gives `deriv h ξ₁ = ξ₁ * deriv (deriv h) ξ₂` for `ξ₂ ∈ (0, ξ₁)`
    obtain ⟨ξ₂, hξ₂, hmv2⟩ := exists_deriv_eq_slope (deriv h) hξ₁.1
      (fun r _ => (hh_d2 r).continuousAt.continuousWithinAt)
      (fun r _ => (hh_d2 r).differentiableAt.differentiableWithinAt)
    rw [hh'_0, sub_zero, sub_zero, eq_div_iff hξ₁.1.ne'] at hmv2
    rw [(hh_d2 ξ₂).deriv] at hmv2
    have hξ₂_lt : |ξ₂ - 0| < δ := by rw [sub_zero, abs_of_pos hξ₂.1]; linarith [hξ₂.2, hξ₁.2]
    have h2_bd : |deriv (deriv μ₀) ξ₂ - deriv (deriv μ₀) 0| < ε := by
      simpa [Real.dist_eq] using hδ_bd (by simpa [Real.dist_eq] using hξ₂_lt)
    rw [Real.dist_eq, slope_def_field, Real.sqrt_zero, sub_zero]
    have hrew : (μ₀ (Real.sqrt t) - μ₀ 0) / t - (1 / 2 : ℝ) * deriv (deriv μ₀) 0 =
        h (Real.sqrt t) / t := by
      dsimp [h]; rw [Real.sq_sqrt ht_pos.le]; field_simp [ht_pos.ne']
    rw [hrew, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    have hh_eq : |h (Real.sqrt t)| = |deriv (deriv μ₀) ξ₂ - deriv (deriv μ₀) 0| * (ξ₁ * Real.sqrt t) := by
      have : h (Real.sqrt t) = (deriv (deriv μ₀) ξ₂ - deriv (deriv μ₀) 0) * (ξ₁ * Real.sqrt t) := by
        rw [← hmv1, ← hmv2]; ring
      rw [this, abs_mul, abs_of_pos (mul_pos hξ₁.1 hrt_pos)]
    rw [hh_eq]
    have hprod_le : ξ₁ * Real.sqrt t ≤ t := by
      have : ξ₁ * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := mul_le_mul_of_nonneg_right hξ₁.2.le hrt_pos.le
      rwa [Real.mul_self_sqrt ht_pos.le] at this
    calc |deriv (deriv μ₀) ξ₂ - deriv (deriv μ₀) 0| * (ξ₁ * Real.sqrt t)
        < ε * (ξ₁ * Real.sqrt t) := mul_lt_mul_of_pos_right h2_bd (mul_pos hξ₁.1 hrt_pos)
      _ ≤ ε * t := mul_le_mul_of_nonneg_left hprod_le hε.le
  convert hbase.const_mul w₀ using 1; ring

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
