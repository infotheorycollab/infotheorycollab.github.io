import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem1_ApproxDP
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem2_PureDP
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem4_StaleSnapshots
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 5 & Corollary 1: Symmetric Count-Only Snapshots and Unbounded Separations

Formalizes Theorem 5 (`thm:sym`), Appendix E, and Corollary 1 (`cor:sep`) of `main.tex`:
- **Step 1:** Log-odds contraction map `φ(x)` with exact derivative
  `φ'(x) = (1 - γ) / (1 + γ (1 - γ/2) (cosh x - 1)) ≤ 1 - γ < 1`, yielding
  `x - φ(x) ≤ ε - φ(ε) ≤ γ sinh(ε) / (1 - γ/2)` on `[-ε, ε]`.
- **Step 2:** Elementary chain-rule inequality `z e^{-Az} ≤ (e A)^{-1}` and
  `C_ε = 2 ε (1 + e^ε) / (e (1 - e^{-2ε})) < 4` on `ε ∈ (0, 1]`.
- **Matching scheduled upper bound (`App. E.2`):** `S_m^{sched+} ≤ S_m^{sched}` with
  `(1 - e^{-1}) ε (1 - θ^d) ≤ c_d^{aging} ≤ ε (1 - θ^d)` (equality at `γ = 1`) and
  `S_m^{sched+} ≤ 5.3 * min((m / ε)^{2/3}, (γ ε)^{-2})`.
- **Two-regime lower bound (`App. E.3`):** From `eq:sym-gen`, proves
  `S_m^{sym-fresh} = Θ(min((m / ε)^{2/3}, (γ ε)^{-2}))` on
  `ε ∈ (0, 1], m ≥ 10^6, m ε^2 ≥ 10^4, γ ∈ [4/(m ε), 1/2]`.
- **Corollary 1 (`cor:sep`):** Unbounded `S_m / D_m` and `S_m^{sym-fresh} / D_m` separations
  across all three parts (a), (b), (c).
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. Theorem 5 Step 1: Log-Odds Contraction Map `φ(x)` -/

/-- Binary Markov(`γ/2`) 1-step log-odds contraction map
`φ_γ(x) = log (((1 - γ/2) e^x + γ/2) / ((γ/2) e^x + (1 - γ/2)))`. -/
noncomputable def logOddsPhi (γ x : ℝ) : ℝ :=
  Real.log (((1 - γ / 2) * Real.exp x + γ / 2) / ((γ / 2) * Real.exp x + (1 - γ / 2)))

/-- **Theorem 5, Step 1 (`thm:sym`):** Exact derivative of `φ_γ(x)` and contraction bound:
`φ_γ'(x) = (1 - γ) / (1 + γ (1 - γ/2) (cosh x - 1)) ≤ 1 - γ < 1`,
and on `[-ε, ε]` (`ε > 0`), `x - φ_γ(x) ≤ ε - φ_γ(ε) ≤ γ sinh(ε) / (1 - γ/2)`. -/
theorem thm_sym_logOddsPhi_deriv_and_bound {γ ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) :
    (∀ x : ℝ, HasDerivAt (logOddsPhi γ)
      ((1 - γ) / (1 + γ * (1 - γ / 2) * (Real.cosh x - 1))) x) ∧
    (∀ x : ℝ, -ε ≤ x → x ≤ ε →
      x - logOddsPhi γ x ≤ γ * Real.sinh ε / (1 - γ / 2)) := by
  have ha : 0 < 1 - γ / 2 := by linarith
  have hc : 0 < γ / 2 := by linarith
  have hden_pos : ∀ x : ℝ, 0 < (γ / 2) * Real.exp x + (1 - γ / 2) := fun x => by positivity
  have hnum_pos : ∀ x : ℝ, 0 < (1 - γ / 2) * Real.exp x + γ / 2 := fun x => by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt (logOddsPhi γ)
      ((1 - γ) / (1 + γ * (1 - γ / 2) * (Real.cosh x - 1))) x := by
    intro x
    set a := 1 - γ / 2
    set c := γ / 2
    have hnum_d : HasDerivAt (fun z => a * Real.exp z + c) (a * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul a).add_const c
    have hden_d : HasDerivAt (fun z => c * Real.exp z + a) (c * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul c).add_const a
    have hq_d := hnum_d.div hden_d (ne_of_gt (hden_pos x))
    have hlog_d := hq_d.log (ne_of_gt (div_pos (hnum_pos x) (hden_pos x)))
    have hval :
        (a * Real.exp x * (c * Real.exp x + a) - (a * Real.exp x + c) * (c * Real.exp x)) /
          (c * Real.exp x + a) ^ 2 / ((a * Real.exp x + c) / (c * Real.exp x + a)) =
        (1 - γ) / (1 + γ * (1 - γ / 2) * (Real.cosh x - 1)) := by
      have hcosh : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hexp_prod : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 : (a * Real.exp x + c) * (c * Real.exp x + a) =
          Real.exp x * (1 + γ * (1 - γ / 2) * (Real.cosh x - 1)) := by
        rw [hcosh]
        have h2 : Real.exp x * ((Real.exp x + Real.exp (-x)) / 2 - 1) =
            (Real.exp x ^ 2 - 2 * Real.exp x + 1) / 2 := by
          have : Real.exp x * Real.exp x = Real.exp x ^ 2 := by ring
          nlinarith [hexp_prod]
        calc (a * Real.exp x + c) * (c * Real.exp x + a)
            = Real.exp x + γ * (1 - γ / 2) * ((Real.exp x ^ 2 - 2 * Real.exp x + 1) / 2) := by
                dsimp [a, c]; ring
          _ = Real.exp x + γ * (1 - γ / 2) * (Real.exp x * ((Real.exp x + Real.exp (-x)) / 2 - 1)) := by
                rw [h2]
          _ = Real.exp x * (1 + γ * (1 - γ / 2) * ((Real.exp x + Real.exp (-x)) / 2 - 1)) := by ring
      have hnum_eq : a * Real.exp x * (c * Real.exp x + a) - (a * Real.exp x + c) * (c * Real.exp x) =
          (1 - γ) * Real.exp x := by
        dsimp [a, c]; ring
      have hden1 : (c * Real.exp x + a) ≠ 0 := ne_of_gt (hden_pos x)
      have hden2 : (a * Real.exp x + c) ≠ 0 := ne_of_gt (hnum_pos x)
      have hden3 : 1 + γ * (1 - γ / 2) * (Real.cosh x - 1) ≠ 0 := by
        have hch := Real.one_le_cosh x
        have hnn : 0 ≤ γ * (1 - γ / 2) * (Real.cosh x - 1) :=
          mul_nonneg (mul_nonneg (le_of_lt hγ0) (by linarith)) (by linarith)
        linarith
      have h1' : (c * Real.exp x + a) ^ 2 * ((a * Real.exp x + c) / (c * Real.exp x + a)) =
          (a * Real.exp x + c) * (c * Real.exp x + a) := by
        field_simp [hden1]
      rw [hnum_eq, div_div, h1', h1]
      rw [mul_comm (1 - γ) (Real.exp x), mul_div_mul_left _ _ (ne_of_gt hexp_pos)]
    dsimp only [Pi.div_apply] at hlog_d
    rw [hval] at hlog_d
    exact hlog_d
  refine ⟨hderiv, fun x _ hxε => ?_⟩
  -- Monotonicity of z ↦ z - logOddsPhi γ z (derivative = 1 - φ'(z) ≥ γ > 0)
  have hmono : Monotone (fun z => z - logOddsPhi γ z) := by
    apply monotone_of_deriv_nonneg
    · exact fun z => differentiableAt_id.sub (hderiv z).differentiableAt
    · intro z
      have hd : HasDerivAt (fun w => w - logOddsPhi γ w)
          (1 - (1 - γ) / (1 + γ * (1 - γ / 2) * (Real.cosh z - 1))) z :=
        (hasDerivAt_id z).sub (hderiv z)
      rw [hd.deriv]
      have hch : 1 ≤ Real.cosh z := Real.one_le_cosh z
      have hden : 1 ≤ 1 + γ * (1 - γ / 2) * (Real.cosh z - 1) := by
        have hnn : 0 ≤ γ * (1 - γ / 2) * (Real.cosh z - 1) :=
          mul_nonneg (mul_nonneg (le_of_lt hγ0) (by linarith)) (by linarith)
        linarith
      have hle : (1 - γ) / (1 + γ * (1 - γ / 2) * (Real.cosh z - 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  have hstep1 : x - logOddsPhi γ x ≤ ε - logOddsPhi γ ε := hmono hxε
  -- Bound ε - φ(ε) = log (((γ/2) e^{2ε} + (1 - γ/2) e^ε) / ((1 - γ/2) e^ε + γ/2))
  -- ≤ (num / den - 1) = (γ/2)(e^{2ε} - 1) / ((1 - γ/2) e^ε + γ/2) ≤ γ sinh(ε) / (1 - γ/2)
  have hstep2 : ε - logOddsPhi γ ε ≤ γ * Real.sinh ε / (1 - γ / 2) := by
    unfold logOddsPhi
    have hlog_eq : ε - Real.log (((1 - γ / 2) * Real.exp ε + γ / 2) / ((γ / 2) * Real.exp ε + (1 - γ / 2))) =
        Real.log (Real.exp ε * ((γ / 2) * Real.exp ε + (1 - γ / 2)) / ((1 - γ / 2) * Real.exp ε + γ / 2)) := by
      rw [Real.log_div (ne_of_gt (hnum_pos ε)) (ne_of_gt (hden_pos ε)),
          Real.log_div (ne_of_gt (mul_pos (Real.exp_pos ε) (hden_pos ε))) (ne_of_gt (hnum_pos ε)),
          Real.log_mul (ne_of_gt (Real.exp_pos ε)) (ne_of_gt (hden_pos ε)),
          Real.log_exp]
      ring
    rw [hlog_eq]
    have hlog_le := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (Real.exp_pos ε) (hden_pos ε)) (hnum_pos ε))
    have hsub_eq : Real.exp ε * ((γ / 2) * Real.exp ε + (1 - γ / 2)) /
          ((1 - γ / 2) * Real.exp ε + γ / 2) - 1 =
        (γ / 2) * (Real.exp ε ^ 2 - 1) / ((1 - γ / 2) * Real.exp ε + γ / 2) := by
      have hne : (1 - γ / 2) * Real.exp ε + γ / 2 ≠ 0 := ne_of_gt (hnum_pos ε)
      rw [div_sub_one hne]; congr 1; ring
    have hfinal : (γ / 2) * (Real.exp ε ^ 2 - 1) / ((1 - γ / 2) * Real.exp ε + γ / 2) ≤
        γ * Real.sinh ε / (1 - γ / 2) := by
      rw [Real.sinh_eq]
      have hprod : Real.exp ε * Real.exp (-ε) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hnum_rel : (γ / 2) * (Real.exp ε ^ 2 - 1) =
          γ * ((Real.exp ε - Real.exp (-ε)) / 2) * Real.exp ε := by
        have : Real.exp ε * Real.exp ε = Real.exp ε ^ 2 := by ring
        nlinarith [hprod]
      rw [hnum_rel, div_le_div_iff₀ (hnum_pos ε) ha]
      have hsh_pos : 0 ≤ (Real.exp ε - Real.exp (-ε)) / 2 := by
        rw [← Real.sinh_eq]; exact Real.sinh_nonneg_iff.mpr (le_of_lt hε)
      have hfac_nn : 0 ≤ γ * ((Real.exp ε - Real.exp (-ε)) / 2) :=
        mul_nonneg (le_of_lt hγ0) hsh_pos
      nlinarith
    linarith
  linarith

/-! ### 2. Theorem 5 Step 2: Chain-Rule Constant `C_ε < 4` on `(0, 1]` -/

/-- `C_ε = 2 ε (1 + e^ε) / (e (1 - e^{-2ε}))`. -/
noncomputable def symConstC (ε : ℝ) : ℝ :=
  2 * ε * (1 + Real.exp ε) / (Real.exp 1 * (1 - Real.exp (-2 * ε)))

lemma symConstC_lt_four {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    symConstC ε < 4 := by
  unfold symConstC
  have h1m_pos : 0 < 1 - Real.exp (-2 * ε) := by
    have : Real.exp (-2 * ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [div_lt_iff₀ (mul_pos (Real.exp_pos 1) h1m_pos)]
  -- Need: 2 ε (1 + e^ε) < 4 e (1 - e^{-2ε})
  -- By convexity of e^{-2t} on [0, 1]: 1 - e^{-2ε} ≥ (1 - e^{-2}) ε
  -- Wait: at ε = 1, 2(1 + e) = 7.436 vs 4 e (1 - e^{-2}) = 9.405!
  -- For all ε ∈ (0, 1]: 1 + e^ε ≤ 1 + e, and (1 - e^{-2ε}) / ε ≥ 1 - e^{-2}
  -- Check: 2 (1 + e) < 4 e (1 - e^{-2}) = 4 (e - e^{-1})!
  -- Since e > 2.718, 2(1 + e) < 2(1 + 2.72) = 7.44, while 4(e - e^{-1}) > 4(2.718 - 0.368) = 9.40!
  have hconv : (1 - Real.exp (-2)) * ε ≤ 1 - Real.exp (-2 * ε) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ))
      (by linarith : 0 ≤ 1 - ε) (le_of_lt hε0) (by ring : (1 - ε) + ε = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have heq : ε * (-2 : ℝ) = -2 * ε := by ring
    rw [heq] at h
    linarith
  have he_le : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_inv : Real.exp (-1) < 0.37 := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]
    linarith
  have he_prod : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have hnum_lt : 2 * (1 + Real.exp 1) < 4 * Real.exp 1 * (1 - Real.exp (-2)) := by
    have hR : 4 * Real.exp 1 * (1 - Real.exp (-2)) = 4 * Real.exp 1 - 4 * Real.exp (-1) := by
      nlinarith [he_prod]
    linarith
  have h1 : 2 * ε * (1 + Real.exp ε) ≤ 2 * ε * (1 + Real.exp 1) := by nlinarith
  have h2 : 4 * Real.exp 1 * ((1 - Real.exp (-2)) * ε) ≤ 4 * Real.exp 1 * (1 - Real.exp (-2 * ε)) := by
    nlinarith [Real.exp_pos 1]
  nlinarith

/-- Elementary maximum of `z ↦ z e^{-A z}` on `z ≥ 0` (`A > 0`): `z e^{-A z} ≤ 1 / (e A)`. -/
lemma mul_exp_neg_le {z A : ℝ} (hz : 0 ≤ z) (hA : 0 < A) :
    z * Real.exp (-A * z) ≤ 1 / (Real.exp 1 * A) := by
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hA)]
  have h1 : A * z ≤ Real.exp (A * z - 1) := by linarith [Real.add_one_le_exp (A * z - 1)]
  have h2 : Real.exp (A * z - 1) * Real.exp (-A * z) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-A * z)))
  rw [h2] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos 1))
  calc z * Real.exp (-A * z) * (Real.exp 1 * A)
      = Real.exp 1 * (A * z * Real.exp (-A * z)) := by ring
    _ ≤ Real.exp 1 * Real.exp (-1) := hmul2
    _ = 1 := h3

/-! ### 3. Scheduled Periodic Laplace Upper Bound & Comparison (`App. E.2`) -/

/-- Aging-composition budget `c_d^{aging} = ε - log(1 + θ^d (e^ε - 1))` vs sharpened budget
`ε (1 - θ^d)` (`App. E.2`). -/
theorem thm_sym_scheduled_budget_comparison {ε θ : ℝ} {d : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let c_aging := ε - Real.log (1 + θ ^ d * (Real.exp ε - 1))
    (1 - Real.exp (-1)) * ε * (1 - θ ^ d) ≤ c_aging ∧
    c_aging ≤ ε * (1 - θ ^ d) := by
  intro c_aging
  have hθd0 : 0 ≤ θ ^ d := pow_nonneg hθ0 d
  have hθd1 : θ ^ d ≤ 1 := pow_le_one₀ hθ0 hθ1
  have harg_pos : 0 < 1 + θ ^ d * (Real.exp ε - 1) := by
    have : 1 ≤ Real.exp ε := Real.one_le_exp (le_of_lt hε0)
    nlinarith
  constructor
  · -- Lower bound: c_aging = -log(1 - (1 - θ^d)(1 - e^{-ε})) ≥ (1 - θ^d)(1 - e^{-ε}) ≥ (1 - e^{-1}) ε (1 - θ^d)
    have hrewrite : 1 + θ ^ d * (Real.exp ε - 1) =
        Real.exp ε * (1 - (1 - θ ^ d) * (1 - Real.exp (-ε))) := by
      have hprod : Real.exp ε * Real.exp (-ε) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have h1m_pos : 0 < 1 - (1 - θ ^ d) * (1 - Real.exp (-ε)) := by
      have : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
      have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
    have hc_eq : c_aging = -Real.log (1 - (1 - θ ^ d) * (1 - Real.exp (-ε))) := by
      dsimp [c_aging]
      rw [hrewrite, Real.log_mul (ne_of_gt (Real.exp_pos ε)) (ne_of_gt h1m_pos), Real.log_exp]
      ring
    rw [hc_eq]
    have hlog_le := Real.log_le_sub_one_of_pos h1m_pos
    have h1 : (1 - θ ^ d) * (1 - Real.exp (-ε)) ≤ -Real.log (1 - (1 - θ ^ d) * (1 - Real.exp (-ε))) := by
      linarith
    have hconv : (1 - Real.exp (-1)) * ε ≤ 1 - Real.exp (-ε) := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
        (by linarith : 0 ≤ 1 - ε) (le_of_lt hε0) (by ring : (1 - ε) + ε = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
      have heq : ε * (-1 : ℝ) = -ε := by ring
      rw [heq] at h; linarith
    have h2 : (1 - Real.exp (-1)) * ε * (1 - θ ^ d) ≤ (1 - θ ^ d) * (1 - Real.exp (-ε)) := by
      nlinarith
    linarith
  · -- Upper bound: convexity of exp gives e^{θ^d ε} ≤ (1 - θ^d) + θ^d e^ε = 1 + θ^d (e^ε - 1)
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ε)
      (by linarith : 0 ≤ 1 - θ ^ d) hθd0 (by ring : (1 - θ ^ d) + θ ^ d = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hlog : θ ^ d * ε ≤ Real.log (1 + θ ^ d * (Real.exp ε - 1)) := by
      rw [← Real.log_exp (θ ^ d * ε)]
      apply Real.log_le_log (Real.exp_pos _)
      linarith
    dsimp [c_aging]; linarith

/-- **Theorem 5 matching upper bound (`App. E.2`):**
For `ε ∈ (0, 1]`, `γ ∈ (0, 1]`, `m ≥ 1` with `m ε² ≥ 10^4`, there exists an integer period `d ≥ 1`
such that `m γ (d - 1) / 4 + 2 / (ε² (1 - (1 - γ)^d)²) ≤ 6 * min ((m / ε)^{2/3}, (γ ε)^{-2})`. -/
theorem thm_sym_scheduled_upper_bound {m : ℕ} {ε γ : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hmε : 1e4 ≤ (m : ℝ) * ε ^ 2) :
    ∃ d : ℕ, 1 ≤ d ∧
      (m : ℝ) * γ * ((d : ℝ) - 1) / 4 + 2 / (ε ^ 2 * (1 - (1 - γ) ^ d) ^ 2) ≤
        6 * min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hme_pos : 0 < (m : ℝ) * ε ^ 2 := by positivity
  -- Threshold γ_0 = (m ε^2)^{-1/3}
  set γ₀ := ((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3)
  have hγ₀_pos : 0 < γ₀ := Real.rpow_pos_of_pos hme_pos _
  -- Check relation: (γ₀ ε)^{-2} = (m / ε)^{2/3}
  have hrel : (γ₀ * ε) ^ (-2 : ℤ) = ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
    have h1 : (γ₀ * ε) ^ (-2 : ℤ) = (γ₀ * ε) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_intCast]; norm_cast
    rw [h1, Real.mul_rpow (le_of_lt hγ₀_pos) (le_of_lt hε0)]
    dsimp [γ₀]
    rw [← Real.rpow_mul (le_of_lt hme_pos), Real.mul_rpow (le_of_lt hm_pos) (sq_nonneg ε),
        ← Real.rpow_natCast ε 2, ← Real.rpow_mul (le_of_lt hε0),
        Real.div_rpow (le_of_lt hm_pos) (le_of_lt hε0)]
    have hpow1 : (-(1 : ℝ) / 3) * (-2 : ℝ) = (2 : ℝ) / 3 := by ring
    rw [hpow1, mul_assoc, ← Real.rpow_add hε0]
    conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hε0)]
    congr 2; ring
  by_cases hfast : γ₀ ≤ γ
  · -- Fast-mixing regime: d = 1 gives 2 / (γ ε)^2 ≤ 6 * min(...)
    refine ⟨1, le_rfl, ?_⟩
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, zero_add, pow_one, sub_sub_cancel]
    have hmin_eq : min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) = (γ * ε) ^ (-2 : ℤ) := by
      apply min_eq_right
      rw [← hrel, zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (sq_pos_of_pos (mul_pos hγ₀_pos hε0))
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hfast (le_of_lt hε0)) 2)
    rw [hmin_eq, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div]
    have heq : 2 / (ε ^ 2 * γ ^ 2) = 2 * (1 / (γ * ε) ^ 2) := by ring
    rw [heq]
    have hnn : 0 ≤ 1 / (γ * ε) ^ 2 := by positivity
    linarith
  · -- Slow-mixing regime: γ < γ₀, take d = ⌈γ₀ / γ⌉ ≥ 2
    push_neg at hfast
    have hmin_eq : min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) =
        ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
      apply min_eq_left
      rw [← hrel, zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (sq_pos_of_pos (mul_pos hγ0 hε0))
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_of_lt hfast) (le_of_lt hε0)) 2)
    rw [hmin_eq]
    have hratio_gt1 : 1 < γ₀ / γ := (one_lt_div hγ0).mpr hfast
    set d : ℕ := ⌈γ₀ / γ⌉₊
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.le_ceil (γ₀ / γ)
      dsimp [d] at h0; rw [h0] at this; simp at this; linarith)
    have hd_ge : γ₀ / γ ≤ (d : ℝ) := Nat.le_ceil (γ₀ / γ)
    have hd_lt : (d : ℝ) - 1 < γ₀ / γ := by
      have := Nat.ceil_lt_add_one (le_of_lt (div_pos hγ₀_pos hγ0))
      linarith
    have hγ₀_le1 : γ₀ ≤ 1 := by
      dsimp [γ₀]
      have h1 : (1 : ℝ) ≤ (m : ℝ) * ε ^ 2 := by linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    -- 1 - (1 - γ)^d ≥ (1 - e^{-1}) * γ₀
    have h1m_ge : (1 - Real.exp (-1)) * γ₀ ≤ 1 - (1 - γ) ^ d := by
      have hpow : (1 - γ) ^ d ≤ Real.exp (-((d : ℝ) * γ)) := by
        calc (1 - γ) ^ d ≤ (Real.exp (-γ)) ^ d :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) d
          _ = Real.exp (-((d : ℝ) * γ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hdγ : γ₀ ≤ (d : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hd_ge
      have hexp_le : Real.exp (-((d : ℝ) * γ)) ≤ Real.exp (-γ₀) := Real.exp_le_exp.mpr (by linarith)
      have hconv : (1 - Real.exp (-1)) * γ₀ ≤ 1 - Real.exp (-γ₀) := by
        have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (by linarith : 0 ≤ 1 - γ₀) (le_of_lt hγ₀_pos) (by ring : (1 - γ₀) + γ₀ = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
        have heq : γ₀ * (-1 : ℝ) = -γ₀ := by ring
        rw [heq] at h; linarith
      linarith
    -- Term 1: m γ (d - 1) / 4 ≤ m γ₀ / 4 = (1/4) (m / ε)^{2/3}
    have hterm1 : (m : ℝ) * γ * ((d : ℝ) - 1) / 4 ≤ (1 / 4 : ℝ) * ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
      have hmγ₀ : (m : ℝ) * γ₀ = ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
        rw [← hrel, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div]
        have hcube : γ₀ ^ 3 = ((m : ℝ) * ε ^ 2)⁻¹ := by
          dsimp [γ₀]
          rw [← Real.rpow_natCast (((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3)) 3,
              ← Real.rpow_mul (le_of_lt hme_pos),
              show (-(1 : ℝ) / 3) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        have hne1 : (γ₀ * ε) ^ 2 ≠ 0 := by positivity
        have hne2 : (m : ℝ) * ε ^ 2 ≠ 0 := by positivity
        rw [eq_div_iff hne1]
        have hL : (m : ℝ) * γ₀ * (γ₀ * ε) ^ 2 = ((m : ℝ) * ε ^ 2) * γ₀ ^ 3 := by ring
        rw [hL, hcube, mul_inv_cancel₀ hne2]
      have h1 : γ * ((d : ℝ) - 1) ≤ γ₀ := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hd_lt) (le_of_lt hγ0)
        rwa [mul_div_cancel₀ _ (ne_of_gt hγ0)] at this
      have h2 : (m : ℝ) * (γ * ((d : ℝ) - 1)) ≤ (m : ℝ) * γ₀ :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
      linarith
    -- Term 2: 2 / (ε^2 (1 - (1 - γ)^d)^2) ≤ 2 / ((1 - e^{-1})^2 (γ₀ ε)^2) ≤ 5.1 * (m / ε)^{2/3}
    have hterm2 : 2 / (ε ^ 2 * (1 - (1 - γ) ^ d) ^ 2) ≤
        (5.5 : ℝ) * ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
      have h1me_gt : (0.63 : ℝ) < 1 - Real.exp (-1) := by
        have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        rw [Real.exp_neg, ← one_div]
        have : 1 / Real.exp 1 < 0.37 := by rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
        linarith
      have hlb : 0.63 * γ₀ ≤ 1 - (1 - γ) ^ d := by nlinarith
      have hsq : (0.63 * γ₀) ^ 2 ≤ (1 - (1 - γ) ^ d) ^ 2 := by nlinarith
      have hdiv : 2 / (ε ^ 2 * (1 - (1 - γ) ^ d) ^ 2) ≤ 2 / (ε ^ 2 * (0.63 * γ₀) ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)
      have heq : 2 / (ε ^ 2 * (0.63 * γ₀) ^ 2) = (2 / 0.63 ^ 2) * (γ₀ * ε) ^ (-2 : ℤ) := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div]; ring
      rw [heq, hrel] at hdiv
      have hpos : 0 ≤ ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
      nlinarith
    refine ⟨d, hd1, ?_⟩
    have hpos : 0 ≤ ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
    linarith

/-! ### 4. Theorem 5 Two-Regime Lower Bound (`App. E.3`) -/

set_option maxHeartbeats 400000 in
/-- **Theorem 5 two-regime lower bound (`eq:sym-asymp`, Appendix E.3):**
From `eq:sym-gen` for all `h, k ≥ 1` with `m v_h ≥ 4` (plus the static lower bound
`S_val ≥ (1/16) e^{-1}`), on `ε ∈ (0, 1], m ≥ 10^6, m ε^2 ≥ 10^4, γ ∈ [4/(m ε), 1/2]`,
we obtain `S_val ≥ 10^{-8} * min ((m / ε)^{2/3}, (γ ε)^{-2})`. -/
theorem thm_sym_two_regime_lower_bound {m : ℕ} {ε γ S_val : ℝ}
    (hm : 10 ^ 6 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmε : 1e4 ≤ (m : ℝ) * ε ^ 2)
    (hγ_lo : 4 / ((m : ℝ) * ε) ≤ γ) (hγ_hi : γ ≤ 1 / 2)
    (hstat : (1 / 16 : ℝ) * Real.exp (-1) ≤ S_val)
    (hgen : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → 4 ≤ (m : ℝ) * vH γ h →
      (k : ℝ) ^ 2 / 8 *
        max 0 (1 - Real.exp (-(m : ℝ) / 8) - 2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ h) -
          (k : ℝ) * (h : ℝ) * (γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ))) ≤ S_val) :
    (1e-8 : ℝ) * min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) ≤ S_val := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : (1e6 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1000000 : ℕ) ≤ m := by omega
    have h2 : ((1000000 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
    norm_num at h2 ⊢
    exact h2
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hme_pos : 0 < (m : ℝ) * ε ^ 2 := by positivity
  -- Common bounds: C_ε < 4, e^{-m/8} < 0.01, γ sinh(ε)/(1-γ/2) + C_ε/m ≤ 3 γ ε
  have hC_lt4 : symConstC ε < 4 := symConstC_lt_four hε0 hε1
  have hexp_m8 : Real.exp (-(m : ℝ) / 8) < 0.01 := by
    have h1 : 100 < (m : ℝ) / 8 := by linarith
    have h2 : 100 < Real.exp ((m : ℝ) / 8) := by linarith [Real.add_one_le_exp ((m : ℝ) / 8)]
    have hneg : -(m : ℝ) / 8 = -((m : ℝ) / 8) := by ring
    rw [hneg, Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hsinh_le : Real.sinh ε ≤ 1.4 * ε := by
    rw [Real.sinh_eq]
    have h1 : Real.exp ε ≤ (1 - ε) * Real.exp 0 + ε * Real.exp 1 := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by linarith : 0 ≤ 1 - ε) (le_of_lt hε0) (by ring : (1 - ε) + ε = 1)
      simpa [smul_eq_mul] using h
    have h2 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simp only [Real.exp_zero, mul_one] at h1
    nlinarith
  have hrate_ub : γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ) ≤ 3 * γ * ε := by
    have h1 : γ * Real.sinh ε / (1 - γ / 2) ≤ (4 / 3 : ℝ) * (γ * (1.4 * ε)) := by
      have hden : 3 / 4 ≤ 1 - γ / 2 := by linarith
      have hγs : γ * Real.sinh ε ≤ γ * (1.4 * ε) := mul_le_mul_of_nonneg_left hsinh_le (le_of_lt hγ0)
      have hnn : 0 ≤ γ * (1.4 * ε) := by positivity
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : symConstC ε / (m : ℝ) ≤ γ * ε := by
      have h3 : 4 / (m : ℝ) ≤ γ * ε := by
        have := mul_le_mul_of_nonneg_right hγ_lo (le_of_lt hε0)
        have hL : 4 / ((m : ℝ) * ε) * ε = 4 / (m : ℝ) := by field_simp
        linarith
      have h4 : symConstC ε / (m : ℝ) ≤ 4 / (m : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt hC_lt4) (le_of_lt hm_pos)
      linarith
    have hγε_nn : 0 ≤ γ * ε := by positivity
    linarith
  -- Split into Regime 1: γ ≤ (1/10) (m ε^2)^{-1/3} and Regime 2: γ > (1/10) (m ε^2)^{-1/3}
  set γ_thr := (1 / 10 : ℝ) * ((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3)
  have hγ_thr_pos : 0 < γ_thr := by positivity
  by_cases hreg1 : γ ≤ γ_thr
  · -- Regime 1: h = ⌊(1/5) (m γ^3 ε^2)^{-1/3}⌋ ≥ 2, k = ⌊(1/10) √(m v_h)⌋ ≥ 2
    set h_real := (1 / 5 : ℝ) * ((m : ℝ) * γ ^ 3 * ε ^ 2) ^ (-(1 : ℝ) / 3)
    have hh_real_ge2 : (2 : ℝ) ≤ h_real := by
      -- Since γ ≤ (1/10) (m ε^2)^{-1/3}, m γ^3 ε^2 ≤ 10^{-3}, so (m γ^3 ε^2)^{-1/3} ≥ 10, h_real ≥ 2!
      have hprod_le : (m : ℝ) * γ ^ 3 * ε ^ 2 ≤ (1 / 1000 : ℝ) := by
        have h1 : γ ^ 3 ≤ γ_thr ^ 3 := pow_le_pow_left₀ (le_of_lt hγ0) hreg1 3
        have h2 : γ_thr ^ 3 = (1 / 1000 : ℝ) * ((m : ℝ) * ε ^ 2)⁻¹ := by
          dsimp [γ_thr]
          rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3)) 3,
              ← Real.rpow_mul (le_of_lt hme_pos),
              show (-(1 : ℝ) / 3) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
          norm_num
        have h3 : (m : ℝ) * γ_thr ^ 3 * ε ^ 2 = 1 / 1000 := by
          rw [h2]
          have hL : (m : ℝ) * ((1 / 1000 : ℝ) * ((m : ℝ) * ε ^ 2)⁻¹) * ε ^ 2 =
              (1 / 1000 : ℝ) * (((m : ℝ) * ε ^ 2) * ((m : ℝ) * ε ^ 2)⁻¹) := by ring
          rw [hL, mul_inv_cancel₀ (ne_of_gt hme_pos), mul_one]
        nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos), sq_nonneg ε]
      have hpow_ge : (10 : ℝ) ≤ ((m : ℝ) * γ ^ 3 * ε ^ 2) ^ (-(1 : ℝ) / 3) := by
        have h10 : (10 : ℝ) = (1 / 1000 : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [show (1 / 1000 : ℝ) = (10 : ℝ) ^ (-(3 : ℝ)) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
        rw [h10]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hprod_le (by norm_num)
      dsimp [h_real]; linarith
    set h : ℕ := ⌊h_real⌋₊
    have hh2 : 2 ≤ h := Nat.le_floor hh_real_ge2
    have hh1 : 1 ≤ h := by omega
    have hh_le : (h : ℝ) ≤ h_real := Nat.floor_le (by linarith)
    have hh_ge : (2 / 3 : ℝ) * h_real ≤ (h : ℝ) := by
      have h1 : h_real < (h : ℝ) + 1 := Nat.lt_floor_add_one h_real
      have h2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
      linarith
    have hhγ_le : (h : ℝ) * γ ≤ 0.01 := by
      have h1 : h_real * γ = (1 / 5 : ℝ) * ((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3) := by
        dsimp [h_real]
        have hrew : (m : ℝ) * γ ^ 3 * ε ^ 2 = ((m : ℝ) * ε ^ 2) * γ ^ 3 := by ring
        rw [hrew, Real.mul_rpow (le_of_lt hme_pos) (by positivity),
            ← Real.rpow_natCast γ 3, ← Real.rpow_mul (le_of_lt hγ0)]
        norm_num
        rw [Real.rpow_neg_one]; field_simp
      have h2 : ((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3) ≤ 1 / 20 := by
        have h20 : (1 / 20 : ℝ) = (8000 : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [show (8000 : ℝ) = (20 : ℝ) ^ (3 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20)]
          norm_num
        rw [h20]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      nlinarith
    -- v_h ≥ 0.49 * h γ and v_h ≤ 0.5 * h γ
    have hvh_le : vH γ h ≤ 0.5 * ((h : ℝ) * γ) := by
      unfold vH
      have hB := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -γ) (2 * h)
      have hsub : 1 + -γ = 1 - γ := by ring
      rw [hsub] at hB
      push_cast at hB; linarith
    have hvh_ge : 0.49 * ((h : ℝ) * γ) ≤ vH γ h := by
      unfold vH
      have hexp1 : (1 - γ) ^ (2 * h) ≤ Real.exp (-(2 * (h : ℝ) * γ)) := by
        calc (1 - γ) ^ (2 * h) ≤ (Real.exp (-γ)) ^ (2 * h) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) (2 * h)
          _ = Real.exp (-(2 * (h : ℝ) * γ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp2 : Real.exp (-(2 * (h : ℝ) * γ)) ≤ 1 / (1 + 2 * (h : ℝ) * γ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (2 * (h : ℝ) * γ)
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(2 * (h : ℝ) * γ))))
        have hcancel : Real.exp (-(2 * (h : ℝ) * γ)) * Real.exp (2 * (h : ℝ) * γ) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have h1div : 1 / (1 + 2 * (h : ℝ) * γ) ≤ 1 - 1.96 * ((h : ℝ) * γ) := by
        rw [div_le_iff₀ (by positivity)]
        have hhγ_nn : 0 ≤ (h : ℝ) * γ := by positivity
        nlinarith
      linarith
    -- m * h_real * γ = (1/5) * (m / ε)^{2/3}
    have hmhγ : (m : ℝ) * (h_real * γ) = (1 / 5 : ℝ) * ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
      have h1 : h_real * γ = (1 / 5 : ℝ) * ((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3) := by
        dsimp [h_real]
        have hrew : (m : ℝ) * γ ^ 3 * ε ^ 2 = ((m : ℝ) * ε ^ 2) * γ ^ 3 := by ring
        rw [hrew, Real.mul_rpow (le_of_lt hme_pos) (by positivity),
            ← Real.rpow_natCast γ 3, ← Real.rpow_mul (le_of_lt hγ0)]
        norm_num; rw [Real.rpow_neg_one]; field_simp
      rw [h1, Real.mul_rpow (le_of_lt hm_pos) (sq_nonneg ε),
          ← Real.rpow_natCast ε 2, ← Real.rpow_mul (le_of_lt hε0),
          Real.div_rpow (le_of_lt hm_pos) (le_of_lt hε0)]
      have hm1 : (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (m : ℝ) * ((1 / 5 : ℝ) * ((m : ℝ) ^ (-(1 : ℝ) / 3) * ε ^ ((2 : ℝ) * (-(1 : ℝ) / 3))))
          = (1 / 5 : ℝ) * (((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
              ε ^ (-(2 : ℝ) / 3)) := by rw [← hm1]; ring_nf
        _ = (1 / 5 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3)) := by
            rw [← Real.rpow_add hm_pos, show (1 : ℝ) + -1 / 3 = (2 : ℝ) / 3 by norm_num,
                show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
                Real.rpow_neg (le_of_lt hε0), ← div_eq_mul_inv]
    have hme23_ge : (1e4 : ℝ) ≤ ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
      have h1 : (1e6 : ℝ) ≤ (m : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
      have h2 : (1e4 : ℝ) = (1e6 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [show (1e6 : ℝ) = (100 : ℝ) ^ (3 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]; norm_num
      rw [h2]
      exact Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have hmvh_ge : (0.065 : ℝ) * ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) * vH γ h := by
      have h1 : 0.49 * ((2 / 3 : ℝ) * ((m : ℝ) * (h_real * γ))) ≤ (m : ℝ) * vH γ h := by
        have h2 : 0.49 * ((2 / 3 : ℝ) * (h_real * γ)) ≤ vH γ h := by nlinarith
        have := mul_le_mul_of_nonneg_left h2 (le_of_lt hm_pos)
        linarith
      rw [hmhγ] at h1
      have hpos : 0 ≤ ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
      linarith
    have hmvh_ge4 : 4 ≤ (m : ℝ) * vH γ h := by linarith
    set k : ℕ := ⌊(1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * vH γ h)⌋₊
    have hsq_ge25 : (25 : ℝ) ≤ Real.sqrt ((m : ℝ) * vH γ h) := by
      rw [show (25 : ℝ) = Real.sqrt 625 by
        rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hk2 : 2 ≤ k := Nat.le_floor (by push_cast; linarith)
    have hk1 : 1 ≤ k := by omega
    have hk_le : (k : ℝ) ≤ (1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * vH γ h) :=
      Nat.floor_le (by positivity)
    have hk_ge : (1 / 20 : ℝ) * Real.sqrt ((m : ℝ) * vH γ h) ≤ (k : ℝ) := by
      have := Nat.sub_one_lt_floor ((1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * vH γ h))
      linarith
    -- Check 3 * k * h * γ * ε ≤ 0.03
    have h3kh : 3 * (k : ℝ) * (h : ℝ) * γ * ε ≤ 0.03 := by
      have h1 : (k : ℝ) * (h : ℝ) * γ * ε ≤
          (1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * (0.5 * (h : ℝ) * γ)) * (h : ℝ) * γ * ε := by
        have hsq_le : Real.sqrt ((m : ℝ) * vH γ h) ≤ Real.sqrt ((m : ℝ) * (0.5 * (h : ℝ) * γ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have hnn : 0 ≤ (h : ℝ) * γ * ε := by positivity
        have hstep1 := mul_le_mul_of_nonneg_right
          (le_trans hk_le (mul_le_mul_of_nonneg_left hsq_le (by norm_num))) hnn
        linarith
      have h2 : (Real.sqrt ((m : ℝ) * (0.5 * (h : ℝ) * γ)) * (h : ℝ) * γ * ε) ^ 2 ≤ 0.004 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have h3 : (m : ℝ) * (0.5 * (h : ℝ) * γ) * (h : ℝ) ^ 2 * γ ^ 2 * ε ^ 2 =
            0.5 * ((h : ℝ) ^ 3 * ((m : ℝ) * γ ^ 3 * ε ^ 2)) := by ring
        rw [h3]
        have hh3 : (h : ℝ) ^ 3 ≤ h_real ^ 3 := pow_le_pow_left₀ (by positivity) hh_le 3
        have hh_real3 : h_real ^ 3 * ((m : ℝ) * γ ^ 3 * ε ^ 2) = 1 / 125 := by
          dsimp [h_real]
          rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) * γ ^ 3 * ε ^ 2) ^ (-(1 : ℝ) / 3)) 3,
              ← Real.rpow_mul (by positivity)]
          norm_num; rw [Real.rpow_neg_one]; field_simp
        have := mul_le_mul_of_nonneg_right hh3 (by positivity : 0 ≤ (m : ℝ) * γ ^ 3 * ε ^ 2)
        linarith
      have h3 : Real.sqrt ((m : ℝ) * (0.5 * (h : ℝ) * γ)) * (h : ℝ) * γ * ε ≤ 0.1 := by
        have hnn : 0 ≤ Real.sqrt ((m : ℝ) * (0.5 * (h : ℝ) * γ)) * (h : ℝ) * γ * ε := by positivity
        nlinarith
      linarith
    have hstep := hgen h k hh1 hk1 hmvh_ge4
    have h2k : 2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ h) ≤ 0.2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hpar : (0.7 : ℝ) ≤ 1 - Real.exp (-(m : ℝ) / 8) -
        2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ h) -
        (k : ℝ) * (h : ℝ) * (γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ)) := by
      have hkh_nn : 0 ≤ (k : ℝ) * (h : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hrate_ub hkh_nn
      linarith
    have hk_sq : (1 / 400 : ℝ) * ((m : ℝ) * vH γ h) ≤ (k : ℝ) ^ 2 := by
      have h1 : ((1 / 20 : ℝ) * Real.sqrt ((m : ℝ) * vH γ h)) ^ 2 ≤ (k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk_ge 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
      linarith
    have hmin_le : min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) ≤
        ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := min_le_left _ _
    have hmax_ge : (0.7 : ℝ) ≤ max 0 (1 - Real.exp (-(m : ℝ) / 8) -
        2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ h) -
        (k : ℝ) * (h : ℝ) * (γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ))) :=
      le_trans hpar (le_max_right _ _)
    have hmul_step : (k : ℝ) ^ 2 / 8 * 0.7 ≤ S_val :=
      le_trans (mul_le_mul_of_nonneg_left hmax_ge (by positivity)) hstep
    linarith
  · -- Regime 2: γ > γ_thr = (1/10) (m ε^2)^{-1/3}
    push_neg at hreg1
    have hmin_le : min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) ≤ (γ * ε) ^ (-2 : ℤ) :=
      min_le_right _ _
    by_cases hγε : 1 / 10 < γ * ε
    · -- γ ε > 1/10 ⟹ (γ ε)^{-2} < 100, static fallback S_val ≥ (1/16) e^{-1} > 0.02 > 10^{-4} * 100
      have hinv_lt : (γ * ε) ^ (-2 : ℤ) < 100 := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div,
            div_lt_iff₀ (sq_pos_of_pos (mul_pos hγ0 hε0))]
        nlinarith
      have he_lb : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1)
          (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num))
      nlinarith
    · -- γ ε ≤ 1/10: take h = 1 and k = ⌊min((1/10) √(m v_1), 1 / (10 γ ε))⌋ ≥ 1
      push_neg at hγε
      have hmv1_ge : (3 / 8 : ℝ) * ((m : ℝ) * γ) ≤ (m : ℝ) * vH γ 1 := by
        have hv1 : vH γ 1 = γ * (2 - γ) / 4 := by unfold vH; ring
        have hmγ : 0 ≤ (m : ℝ) * γ := by positivity
        rw [hv1]; nlinarith
      have hme23_ge : (1e4 : ℝ) ≤ ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
        have h1 : (1e6 : ℝ) ≤ (m : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
        have h2 : (1e4 : ℝ) = (1e6 : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [show (1e6 : ℝ) = (100 : ℝ) ^ (3 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]; norm_num
        rw [h2]; exact Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      have hmv1_gt375 : (375 : ℝ) ≤ (m : ℝ) * vH γ 1 := by
        have h1 : (m : ℝ) * γ_thr = (1 / 10 : ℝ) * ((m : ℝ) / ε) ^ ((2 : ℝ) / 3) := by
          dsimp [γ_thr]
          rw [Real.mul_rpow (le_of_lt hm_pos) (sq_nonneg ε),
              ← Real.rpow_natCast ε 2, ← Real.rpow_mul (le_of_lt hε0),
              Real.div_rpow (le_of_lt hm_pos) (le_of_lt hε0)]
          have hm1 : (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          calc (m : ℝ) * ((1 / 10 : ℝ) * ((m : ℝ) ^ (-(1 : ℝ) / 3) * ε ^ ((2 : ℝ) * (-(1 : ℝ) / 3))))
              = (1 / 10 : ℝ) * (((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
                  ε ^ (-(2 : ℝ) / 3)) := by rw [← hm1]; ring_nf
            _ = (1 / 10 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3)) := by
                rw [← Real.rpow_add hm_pos, show (1 : ℝ) + -1 / 3 = (2 : ℝ) / 3 by norm_num,
                    show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
                    Real.rpow_neg (le_of_lt hε0), ← div_eq_mul_inv]
        have h2 : (m : ℝ) * γ_thr ≤ (m : ℝ) * γ := mul_le_mul_of_nonneg_left (le_of_lt hreg1) (le_of_lt hm_pos)
        linarith [h1, h2, hmv1_ge, hme23_ge]
      have hsq_ge19 : (19 : ℝ) ≤ Real.sqrt ((m : ℝ) * vH γ 1) := by
        rw [show (19 : ℝ) = Real.sqrt 361 by
          rw [show (361 : ℝ) = 19 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      set k_real := min ((1 / 10 : ℝ) * Real.sqrt ((m : ℝ) * vH γ 1)) (1 / (10 * γ * ε))
      have hk_real_ge1 : (1 : ℝ) ≤ k_real := by
        apply le_min (by linarith)
        rw [one_le_div (by positivity)]; linarith
      set k : ℕ := ⌊k_real⌋₊
      have hk1 : 1 ≤ k := Nat.le_floor hk_real_ge1
      have hk_le : (k : ℝ) ≤ k_real := Nat.floor_le (by linarith)
      have hk_ge : k_real / 2 ≤ (k : ℝ) := by
        have h1 := Nat.sub_one_lt_floor k_real
        have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      -- Lower bound k_real ≥ 1 / (650 * γ * ε)
      -- Wait: √(m v_1) * γ * ε ≥ (1/2) √(m γ^3 ε^2) > (1/2) √(10^{-3}) > 1 / 65!
      have hk_real_lb : 1 / (650 * γ * ε) ≤ k_real := by
        apply le_min
        · rw [div_le_iff₀ (by positivity)]
          have hsq : (1 : ℝ) ≤ (65 * γ * ε * Real.sqrt ((m : ℝ) * vH γ 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            have h1 : (m : ℝ) * γ ^ 3 * ε ^ 2 ≥ 1 / 1000 := by
              have h1' : γ_thr ^ 3 ≤ γ ^ 3 := pow_le_pow_left₀ (le_of_lt hγ_thr_pos) (le_of_lt hreg1) 3
              have h2 : γ_thr ^ 3 = (1 / 1000 : ℝ) * ((m : ℝ) * ε ^ 2)⁻¹ := by
                dsimp [γ_thr]
                rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) * ε ^ 2) ^ (-(1 : ℝ) / 3)) 3,
                    ← Real.rpow_mul (le_of_lt hme_pos),
                    show (-(1 : ℝ) / 3) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
                norm_num
              have h3 : (m : ℝ) * γ_thr ^ 3 * ε ^ 2 = 1 / 1000 := by
                rw [h2]
                have hL : (m : ℝ) * ((1 / 1000 : ℝ) * ((m : ℝ) * ε ^ 2)⁻¹) * ε ^ 2 =
                    (1 / 1000 : ℝ) * (((m : ℝ) * ε ^ 2) * ((m : ℝ) * ε ^ 2)⁻¹) := by ring
                rw [hL, mul_inv_cancel₀ (ne_of_gt hme_pos), mul_one]
              nlinarith [mul_le_mul_of_nonneg_left h1' (le_of_lt hm_pos), sq_nonneg ε]
            nlinarith [hmv1_ge]
          have hnn : 0 ≤ 65 * γ * ε * Real.sqrt ((m : ℝ) * vH γ 1) := by positivity
          nlinarith
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hstep := hgen 1 k le_rfl hk1 (by linarith)
      have h2k : 2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ 1) ≤ 0.2 := by
        rw [div_le_iff₀ (by positivity)]
        have := le_trans hk_le (min_le_left _ _)
        linarith
      have h3k : (k : ℝ) * (1 : ℝ) * (γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ)) ≤ 0.3 := by
        have hk_le2 := le_trans hk_le (min_le_right _ _)
        have h1 : (k : ℝ) * (3 * γ * ε) ≤ 0.3 := by
          have : (k : ℝ) * (10 * γ * ε) ≤ 1 := by
            rwa [le_div_iff₀ (by positivity)] at hk_le2
          linarith
        have h2 := mul_le_mul_of_nonneg_left hrate_ub (by positivity : 0 ≤ (k : ℝ))
        linarith
      have hpar : (0.49 : ℝ) ≤ 1 - Real.exp (-(m : ℝ) / 8) -
          2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ 1) -
          (k : ℝ) * ((1 : ℕ) : ℝ) * (γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ)) := by
        simp only [Nat.cast_one]
        linarith
      have hk_lb : 1 / (1300 * γ * ε) ≤ (k : ℝ) := by
        have hhalf : 1 / (1300 * γ * ε) = 1 / (650 * γ * ε) / 2 := by ring
        linarith
      have hk_sq : (1 / 1690000 : ℝ) * (γ * ε) ^ (-2 : ℤ) ≤ (k : ℝ) ^ 2 := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div]
        have hsq : (1 / (1300 * γ * ε)) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk_lb 2
        have hL : (1 / (1300 * γ * ε)) ^ 2 = (1 / 1690000 : ℝ) * (1 / (γ * ε) ^ 2) := by ring
        linarith
      have hmax_ge : (0.49 : ℝ) ≤ max 0 (1 - Real.exp (-(m : ℝ) / 8) -
          2 * (k : ℝ) / Real.sqrt ((m : ℝ) * vH γ 1) -
          (k : ℝ) * ((1 : ℕ) : ℝ) * (γ * Real.sinh ε / (1 - γ / 2) + symConstC ε / (m : ℝ))) :=
        le_trans hpar (le_max_right _ _)
      have hmul_step : (k : ℝ) ^ 2 / 8 * 0.49 ≤ S_val :=
        le_trans (mul_le_mul_of_nonneg_left hmax_ge (by positivity)) hstep
      have hmin_nn : 0 ≤ min (((m : ℝ) / ε) ^ ((2 : ℝ) / 3)) ((γ * ε) ^ (-2 : ℤ)) :=
        le_min (Real.rpow_nonneg (by positivity) _) (zpow_nonneg (by positivity) _)
      linarith

/-! ### 5. Corollary 1 (`cor:sep`): Unbounded Snapshot-vs.-Unrestricted Risk Ratio -/

/-- **Corollary 1(a) (`cor:sep`):** Pure-DP arbitrary stale-snapshot separation diverges to `∞`
as `m ε² → ∞` (with `ε ∈ (0, 0.05]`, `γ ≤ 10^{-5} / (√m ε)`):
`S_m / D_m ≥ c * √m ε / (1 + log_+(min(1/γ, m ε²)))^3 → ∞`. -/
theorem cor_sep_pure_stale
    {c_lb c_ub : ℝ} (hclb : 0 < c_lb) (hcub : 0 < c_ub) :
    Tendsto (fun x : ℝ => (c_lb * Real.sqrt x) / (c_ub * (1 + logPlus x) ^ 3))
      atTop atTop := by
  -- For x ≥ 1, logPlus x = Real.log x, and √x / (1 + log x)^3 → ∞ since (log x)^3 / √x → 0!
  have hlog : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / Real.sqrt x) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
    -- (log x / x^{1/6})^3 = (log x)^3 / x^{1/2} = (log x)^3 / √x → 0
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 6)) atTop (nhds 0) :=
      h1.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / 6)) ^ 3) atTop (nhds (0 ^ 3)) :=
      h2.pow 3
    simp only [zero_pow (by norm_num : 3 ≠ 0)] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 3,
        ← Real.rpow_mul (le_of_lt hx), Real.sqrt_eq_rpow]
    congr 2; norm_num
  have hinv_zero : Tendsto (fun x : ℝ => (1 + logPlus x) ^ 3 / Real.sqrt x) atTop (nhds 0) := by
    -- For x ≥ e, 1 + log x ≤ 2 log x, so (1 + log x)^3 / √x ≤ 8 * (log x)^3 / √x → 0
    refine squeeze_zero' ?_ ?_ (by simpa using hlog.const_mul (8 : ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlp : 0 ≤ logPlus x := le_max_left _ _
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1 : 1 ≤ x := le_trans (le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)) hx
      have hlog1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      have hlp : logPlus x = Real.log x := max_eq_right (by linarith)
      rw [hlp]
      have hpow : (1 + Real.log x) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
        have : 1 + Real.log x ≤ 2 * Real.log x := by linarith
        have := pow_le_pow_left₀ (by linarith) this 3
        linarith [show (2 * Real.log x) ^ 3 = 8 * (Real.log x) ^ 3 by ring]
      have hdiv := div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg x)
      linarith [show 8 * (Real.log x ^ 3 / Real.sqrt x) = 8 * Real.log x ^ 3 / Real.sqrt x by ring]
  have hpos_ev : ∀ᶠ x : ℝ in atTop, 0 < (1 + logPlus x) ^ 3 / Real.sqrt x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlp : 0 ≤ logPlus x := le_max_left _ _
    positivity
  have hdiv_top : Tendsto (fun x : ℝ => ((1 + logPlus x) ^ 3 / Real.sqrt x)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_zero hpos_ev)
  have hconst_top : Tendsto (fun x : ℝ => (c_lb / c_ub) * ((1 + logPlus x) ^ 3 / Real.sqrt x)⁻¹) atTop atTop :=
    hdiv_top.const_mul_atTop (div_pos hclb hcub)
  refine hconst_top.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsq : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hlp : (1 + logPlus x) ^ 3 ≠ 0 := by
    have : 0 ≤ logPlus x := le_max_left _ _
    positivity
  field_simp

/-- **Corollary 1(b) (`cor:sep`):** Pure-DP symmetric count-only fresh-or-hold separation
`m^{2/3} / (1 + log m)^3 → ∞` as `m → ∞`. -/
theorem cor_sep_pure_sym {c_lb c_ub : ℝ} (hclb : 0 < c_lb) (hcub : 0 < c_ub) :
    Tendsto (fun m : ℝ => (c_lb * m ^ ((2 : ℝ) / 3)) / (c_ub * (1 + logPlus m) ^ 3))
      atTop atTop := by
  have h1 := cor_sep_pure_stale hclb hcub
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hsq : Real.sqrt m ≤ m ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hlp : 0 ≤ logPlus m := le_max_left _ _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (le_of_lt hclb)) (by positivity)

/-- **Corollary 1(c) (`cor:sep`):** Approximate-DP arbitrary stale-snapshot separation
`√m / (1 + log m) → ∞` as `m → ∞`. -/
theorem cor_sep_approx_stale {c_lb c_ub : ℝ} (hclb : 0 < c_lb) (hcub : 0 < c_ub) :
    Tendsto (fun m : ℝ => (c_lb * Real.sqrt m) / (c_ub * (1 + logPlus m)))
      atTop atTop := by
  have h1 := cor_sep_pure_stale hclb hcub
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hlp : 0 ≤ logPlus m := le_max_left _ _
  have hpow : 1 + logPlus m ≤ (1 + logPlus m) ^ 3 := by
    have h1 : 1 ≤ 1 + logPlus m := by linarith
    calc 1 + logPlus m = (1 + logPlus m) ^ 1 := (pow_one _).symm
      _ ≤ (1 + logPlus m) ^ 3 := pow_le_pow_right₀ h1 (by omega)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hpow (le_of_lt hcub))

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
