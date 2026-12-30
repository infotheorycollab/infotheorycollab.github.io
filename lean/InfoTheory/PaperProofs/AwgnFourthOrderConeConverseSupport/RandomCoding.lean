import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.LocalLimit
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Converse
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.RandomCodeWitness
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Random Spherical Coding (Proposition 3)

Formalizes Proposition 3 (Section VI) of `paper/awgn-fourth-order-cone-converse/main.tex`:
- `bar_e_eq_integral_pA`: exact representation `bar_e P n M = ∫ x, F_n(ln M + x) pA_M(x) dx`.
- `integral_mul_pA_eq_harmonic_sub_log`: exact finite-`M` expectation `E[A] = H_{M-1} - ln M → γ`.
- `proposition3_random_coding_limit`: for `M_n = ⌈exp(j_n + ℓ)⌉`,
  `√n (bar_e P n M_n - ε) → κ(P, ε) (ℓ + γ)`.
- `proposition3_achievability_eventually`, `proposition3_achievability`:
  `liminf_{n→∞} (ln M_eq(n, ε, P) - j_n(P, ε)) ≥ -γ`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. The Gumbel-Like Density `pA` of `A = -ln(M W)` -/

/-- Density of `A = -ln(M W)` where `W = min(U_1, …, U_{M-1})`, `U_i ~ Unif(0, 1)` (`M ≥ 2`). -/
def pA (M : ℕ) (x : ℝ) : ℝ :=
  if -Real.log (M : ℝ) < x then
    ((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-x) * (1 - Real.exp (-x) / (M : ℝ)) ^ (M - 2)
  else 0

lemma pA_nonneg {M : ℕ} (hM : 2 ≤ M) (x : ℝ) : 0 ≤ pA M x := by
  unfold pA
  split_ifs with hx
  · have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1 : Real.exp (-x) / (M : ℝ) < 1 := by
      rw [div_lt_one hM', ← Real.exp_log hM']
      exact Real.exp_lt_exp.mpr (by linarith)
    have h2 : 0 ≤ 1 - Real.exp (-x) / (M : ℝ) := by linarith
    positivity
  · exact le_rfl

lemma pA_le_exp_neg {M : ℕ} (hM : 2 ≤ M) (x : ℝ) : pA M x ≤ Real.exp (-x) := by
  unfold pA
  split_ifs with hx
  · have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM']; exact_mod_cast Nat.sub_le M 1
    have h2 : Real.exp (-x) / (M : ℝ) < 1 := by
      rw [div_lt_one hM', ← Real.exp_log hM']
      exact Real.exp_lt_exp.mpr (by linarith)
    have h3 : (1 - Real.exp (-x) / (M : ℝ)) ^ (M - 2) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [div_pos (Real.exp_pos (-x)) hM'])
    have h4 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-x) ≤ 1 * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    calc
      ((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-x) * (1 - Real.exp (-x) / (M : ℝ)) ^ (M - 2)
        ≤ ((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-x) * 1 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ Real.exp (-x) := by linarith
  · exact le_of_lt (Real.exp_pos _)

/-- Exact CDF of `pA M`: `∫ y in Iic x, pA M y = (1 - e^{-x}/M)^{M-1}` for `x > -ln M`. -/
lemma integral_Iic_pA {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    ∫ y in Iic x, pA M y =
      if -Real.log (M : ℝ) < x then (1 - Real.exp (-x) / (M : ℝ)) ^ (M - 1) else 0 := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  split_ifs with hx
  · -- Split Iic x = Iic (-ln M) ∪ Ioc (-ln M) x
    have hsplit : Iic x = Iic (-Real.log (M : ℝ)) ∪ Ioc (-Real.log (M : ℝ)) x :=
      (Set.Iic_union_Ioc_eq_Iic (le_of_lt hx)).symm
    have hzero : ∫ y in Iic (-Real.log (M : ℝ)), pA M y = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
        unfold pA; simp [not_lt.mpr hy.out]
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (1 - Real.exp (-t) / (M : ℝ)) ^ (M - 1))
        (((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-y) * (1 - Real.exp (-y) / (M : ℝ)) ^ (M - 2)) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t) / (M : ℝ)) (Real.exp (-y) / (M : ℝ)) y := by
        have h := (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id' y).neg).div_const (M : ℝ)).const_sub 1
        convert h using 1
        · ext t; simp
        · ring
      have h2 := h1.pow (M - 1)
      have hsub : M - 1 - 1 = M - 2 := by omega
      rw [hsub] at h2
      convert h2 using 1
      ring
    have hcont : ContinuousOn (pA M) (Ioc (-Real.log (M : ℝ)) x) := by
      intro y hy
      have hca : ContinuousAt (fun t : ℝ =>
          ((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-t) * (1 - Real.exp (-t) / (M : ℝ)) ^ (M - 2)) y := by
        fun_prop
      refine hca.continuousWithinAt.congr_of_eventuallyEq ?_ (by unfold pA; simp [hy.1])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy.1)] with t ht
      unfold pA; simp [ht.out]
    have hint_Ioc : IntegrableOn (pA M) (Ioc (-Real.log (M : ℝ)) x) volume := by
      refine (integrableOn_const (C := Real.exp (Real.log (M : ℝ))) measure_Ioc_lt_top.ne).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_of_nonneg (pA_nonneg hM y)]
      exact (pA_le_exp_neg hM y).trans (Real.exp_le_exp.mpr (by linarith [hy.1]))
    have hint_Iic : IntegrableOn (pA M) (Iic (-Real.log (M : ℝ))) volume :=
      (integrableOn_zero (μ := volume) (s := Iic (-Real.log (M : ℝ)))).congr_fun
        (fun y hy => by unfold pA; simp [not_lt.mpr hy.out]) measurableSet_Iic
    rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_Iic hint_Ioc,
      hzero, zero_add]
    have h_eq_ftc : ∫ y in Ioc (-Real.log (M : ℝ)) x, pA M y =
        ∫ y in (-Real.log (M : ℝ))..x,
          ((M - 1 : ℕ) : ℝ) / (M : ℝ) * Real.exp (-y) * (1 - Real.exp (-y) / (M : ℝ)) ^ (M - 2) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hx)]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by unfold pA; simp [hy.1]
    rw [h_eq_ftc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [neg_neg, Real.exp_log hM', div_self hM'.ne', sub_self, zero_pow (by omega : M - 1 ≠ 0), sub_zero]
  · exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      unfold pA; simp [not_lt.mpr (hy.out.trans (not_lt.mp hx))]

lemma integrable_pA {M : ℕ} (hM : 2 ≤ M) : Integrable (pA M) volume := by
  have hmeas : Measurable (pA M) := by
    unfold pA
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have hdom : Integrable (fun x : ℝ => (Ioi (-Real.log (M : ℝ))).indicator (fun t => Real.exp (-t)) x) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_neg_Ioi (-Real.log (M : ℝ))
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (pA_nonneg hM x)]
  by_cases hx : -Real.log (M : ℝ) < x
  · rw [Set.indicator_of_mem hx]; exact pA_le_exp_neg hM x
  · rw [Set.indicator_of_notMem hx]; unfold pA; simp [hx]

lemma integral_pA_eq_one {M : ℕ} (hM : 2 ≤ M) : ∫ x, pA M x = 1 := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : Tendsto (fun k : ℕ => ∫ y in Iic (k : ℝ), pA M y) atTop (𝓝 (∫ y, pA M y)) := by
    have h_ind : Tendsto (fun k : ℕ => ∫ y, (Iic (k : ℝ)).indicator (pA M) y) atTop (𝓝 (∫ y, pA M y)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (pA M)
        (fun k => (integrable_pA hM).aestronglyMeasurable.indicator measurableSet_Iic)
        (integrable_pA hM) (fun k => Filter.Eventually.of_forall fun y => ?_)
        (Filter.Eventually.of_forall fun y => ?_)
      · by_cases hy : y ≤ (k : ℝ)
        · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (pA_nonneg hM y)]
        · rw [Set.indicator_of_notMem hy, norm_zero]; exact pA_nonneg hM y
      · obtain ⟨K, hK⟩ := exists_nat_gt y
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K] with k hk
        have : y ≤ (k : ℝ) := le_trans (le_of_lt hK) (by exact_mod_cast hk)
        rw [Set.indicator_of_mem (show y ∈ Iic (k : ℝ) from this)]
    exact h_ind.congr fun k => integral_indicator measurableSet_Iic
  have h2 : Tendsto (fun k : ℕ => ∫ y in Iic (k : ℝ), pA M y) atTop (𝓝 1) := by
    have hexp : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ)) / (M : ℝ)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).div_const (M : ℝ)
    have hpow : Tendsto (fun k : ℕ => (1 - Real.exp (-(k : ℝ)) / (M : ℝ)) ^ (M - 1)) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).pow (M - 1)
      simpa using h
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [integral_Iic_pA hM]
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    simp [show -Real.log (M : ℝ) < (k : ℝ) by linarith]
  exact tendsto_nhds_unique h1 h2

/-- Tail bounds for `pA M` (`x ≥ 0`, `M ≥ 2`):
`∫_{y > x} pA M y ≤ e^{-x}` and `∫_{y ≤ -x} pA M y ≤ e^{-e^x / 2}`. -/
lemma pA_tail_bounds {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (_hx : 0 ≤ x) :
    (∫ y in Ioi x, pA M y) ≤ Real.exp (-x) ∧
    (∫ y in Iic (-x), pA M y) ≤ Real.exp (-Real.exp x / 2) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  constructor
  · -- ∫_{y > x} pA M y ≤ ∫_{y > x} e^{-y} = e^{-x}
    have h1 : ∫ y in Ioi x, Real.exp (-y) = Real.exp (-x) := by
      have h := integral_exp_neg_Ioi x
      simpa using h
    rw [← h1]
    exact setIntegral_mono_on (integrable_pA hM).integrableOn (integrableOn_exp_neg_Ioi x)
      measurableSet_Ioi fun y _ => pA_le_exp_neg hM y
  · rw [integral_Iic_pA hM]
    split_ifs with hlt
    · rw [neg_neg]
      have h1 : 1 - Real.exp x / (M : ℝ) ≤ Real.exp (-(Real.exp x / (M : ℝ))) := by
        linarith [Real.add_one_le_exp (-(Real.exp x / (M : ℝ)))]
      have hnn : 0 ≤ 1 - Real.exp x / (M : ℝ) := by
        have : Real.exp x < (M : ℝ) := by
          rw [← Real.exp_log hM']; exact Real.exp_lt_exp.mpr (by linarith)
        rw [sub_nonneg, div_le_one hM']; exact le_of_lt this
      calc
        (1 - Real.exp x / (M : ℝ)) ^ (M - 1)
          ≤ (Real.exp (-(Real.exp x / (M : ℝ)))) ^ (M - 1) := pow_le_pow_left₀ hnn h1 _
        _ = Real.exp (-(((M - 1 : ℕ) : ℝ) / (M : ℝ)) * Real.exp x) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.exp x / 2) := by
            apply Real.exp_le_exp.mpr
            have hhalf : (1 / 2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
              rw [div_le_div_iff₀ two_pos hM']
              have : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
              linarith
            nlinarith [Real.exp_pos x]
    · exact le_of_lt (Real.exp_pos _)

/-! ### 2. Exact Expectation `∫ x, x * pA M x = H_{M-1} - ln M → γ` -/

lemma integrable_abs_mul_pA {M : ℕ} (hM : 2 ≤ M) :
    Integrable (fun x : ℝ => |x| * pA M x) volume ∧
    ∫ x, |x| * pA M x ≤ 4 := by
  -- Split ℝ = Iic 0 ∪ Ioi 0
  -- On Ioi 0: |x| * pA M x ≤ x * e^{-x}, whose integral is 1
  have h_pos_int : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * x)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hx.out) (le_of_lt (Real.exp_pos _)))]
    have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    have h2 : Real.exp (-x) = Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
    calc
      x * (Real.exp (-(1 / 2 : ℝ) * x) * (Real.exp (x / 2))⁻¹)
        = Real.exp (-(1 / 2 : ℝ) * x) * (x / Real.exp (x / 2)) := by ring
      _ ≤ Real.exp (-(1 / 2 : ℝ) * x) * 2 := by
          gcongr; rw [div_le_iff₀ hexp_pos]; linarith
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by ring
  have h_pos_val : ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
    have h_ftc : ∀ R : ℝ, 0 < R →
        ∫ x in Ioc (0 : ℝ) R, x * Real.exp (-x) = 1 - (R + 1) * Real.exp (-R) := by
      intro R hR
      rw [← intervalIntegral.integral_of_le (le_of_lt hR)]
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x :=
          ((hasDerivAt_id' x).add_const 1).neg
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg
          simpa [Function.comp_def, mul_neg_one] using h
        have h3 := h1.mul h2
        convert h3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp; ring
    have h_lhs : Tendsto (fun k : ℕ => ∫ x in Ioc (0 : ℝ) ((k : ℝ) + 1), x * Real.exp (-x))
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), x * Real.exp (-x))) := by
      have h_ind : Tendsto (fun k : ℕ => ∫ x in Ioi (0 : ℝ),
          (Ioc (0 : ℝ) ((k : ℝ) + 1)).indicator (fun t => t * Real.exp (-t)) x)
          atTop (𝓝 (∫ x in Ioi (0 : ℝ), x * Real.exp (-x))) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => t * Real.exp (-t))
          (fun k => h_pos_int.aestronglyMeasurable.indicator measurableSet_Ioc) h_pos_int
          (fun k => by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            by_cases hmem : x ∈ Ioc (0 : ℝ) ((k : ℝ) + 1)
            · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (mul_nonneg (le_of_lt hx.out) (le_of_lt (Real.exp_pos _)))]
            · rw [Set.indicator_of_notMem hmem, norm_zero]; exact mul_nonneg (le_of_lt hx.out) (le_of_lt (Real.exp_pos _)))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            obtain ⟨K, hK⟩ := exists_nat_gt x
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop K] with k hk
            have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) ((k : ℝ) + 1) from ⟨hx.out, by linarith⟩)])
      refine h_ind.congr fun k => ?_
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Ioc_subset_Ioi_self]
    have h_rhs : Tendsto (fun k : ℕ => 1 - (((k : ℝ) + 1) + 1) * Real.exp (-((k : ℝ) + 1))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => (((k : ℝ) + 1) + 1) * Real.exp (-((k : ℝ) + 1))) atTop (𝓝 0) := by
        have hle : ∀ k : ℕ, 0 ≤ (((k : ℝ) + 1) + 1) * Real.exp (-((k : ℝ) + 1)) ∧
            (((k : ℝ) + 1) + 1) * Real.exp (-((k : ℝ) + 1)) ≤ 4 / ((k : ℝ) + 1) := by
          intro k
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          refine ⟨by positivity, ?_⟩
          have hexp : ((k : ℝ) + 1) ^ 2 / 2 ≤ Real.exp ((k : ℝ) + 1) := by
            have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1
            nlinarith
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          nlinarith
        have hzero : Tendsto (fun k : ℕ => (4 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
          (Filter.Eventually.of_forall fun k => (hle k).1) (Filter.Eventually.of_forall fun k => (hle k).2)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_nhds_unique (h_lhs.congr fun (k : ℕ) => h_ftc ((k : ℝ) + 1) (by positivity)) h_rhs
  -- On Iic 0: pA M x is supported on (-ln M, 0] (compact!), so |x| * pA M x is integrable on Iic 0
  -- Moreover by Fubini/layer-cake: ∫_{x ≤ 0} (-x) pA M x = ∫_{t > 0} (∫_{x ≤ -t} pA M x) dt ≤ ∫_{t > 0} e^{-e^t/2} dt ≤ 3
  have hint_pos : IntegrableOn (fun x : ℝ => |x| * pA M x) (Ioi 0) volume := by
    refine h_pos_int.mono' (continuous_abs.aestronglyMeasurable.mul (integrable_pA hM).aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pA_nonneg hM x)), abs_of_pos hx.out]
    exact mul_le_mul_of_nonneg_left (pA_le_exp_neg hM x) (le_of_lt hx.out)
  have hint_neg : IntegrableOn (fun x : ℝ => |x| * pA M x) (Iic 0) volume := by
    have hbd : ∀ x ∈ Iic (0 : ℝ), |x| * pA M x ≤ Real.log (M : ℝ) * pA M x := by
      intro x hx
      by_cases hlt : -Real.log (M : ℝ) < x
      · rw [abs_of_nonpos hx.out]
        exact mul_le_mul_of_nonneg_right (by linarith) (pA_nonneg hM x)
      · unfold pA; simp [hlt]
    refine ((integrable_pA hM).const_mul (Real.log (M : ℝ))).integrableOn.mono'
      (continuous_abs.aestronglyMeasurable.mul (integrable_pA hM).aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pA_nonneg hM x))]
    exact hbd x hx
  have hint_all : Integrable (fun x : ℝ => |x| * pA M x) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hint_neg, hint_pos⟩
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos]
  have h_part1 : ∫ x in Ioi (0 : ℝ), |x| * pA M x ≤ 1 := by
    rw [← h_pos_val]
    exact setIntegral_mono_on hint_pos h_pos_int measurableSet_Ioi fun x hx => by
      rw [abs_of_pos hx.out]; exact mul_le_mul_of_nonneg_left (pA_le_exp_neg hM x) (le_of_lt hx.out)
  -- Layer-cake on Iic 0: ∫_{x ≤ 0} (-x) pA M x = ∫_{t > 0} (∫_{x ≤ -t} pA M x) dt ≤ ∫_{t > 0} e^{-e^t/2} dt ≤ 2
  have h_part2 : ∫ x in Iic (0 : ℝ), |x| * pA M x ≤ 3 := by
    have h_layer : ∫ x in Iic (0 : ℝ), |x| * pA M x =
        ∫ t in Ioi (0 : ℝ), ∫ x in Iic (-t), pA M x := by
      have h_prod_int : Integrable (fun z : ℝ × ℝ => if z.2 ≤ -z.1 then pA M z.2 else 0)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (0 : ℝ)))) := by
        have hdom : Integrable (fun z : ℝ × ℝ => (Ioc (0 : ℝ) (Real.log (M : ℝ))).indicator (fun _ => (1 : ℝ)) z.1 * pA M z.2)
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (0 : ℝ)))) := by
          have h1 : Integrable (fun t : ℝ => (Ioc (0 : ℝ) (Real.log (M : ℝ))).indicator (fun _ => (1 : ℝ)) t)
              (volume.restrict (Ioi (0 : ℝ))) := by
            rw [integrable_indicator_iff measurableSet_Ioc]
            exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
          exact h1.mul_prod (integrable_pA hM).integrableOn
        refine hdom.mono' ?_ ?_
        · have hmeas : MeasurableSet {z : ℝ × ℝ | z.2 ≤ -z.1} :=
            isClosed_le continuous_snd continuous_fst.neg |>.measurableSet
          have h_ind : (fun z : ℝ × ℝ => if z.2 ≤ -z.1 then pA M z.2 else 0) =
              {z : ℝ × ℝ | z.2 ≤ -z.1}.indicator (fun z => pA M z.2) := by
            ext z; by_cases h : z.2 ≤ -z.1 <;> simp [Set.indicator, h]
          rw [h_ind]
          exact ((integrable_pA hM).integrableOn.aestronglyMeasurable.comp_snd).indicator hmeas
        · have hae : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (0 : ℝ)))),
              z ∈ Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ) := by
            rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Iic)
          filter_upwards [hae] with z hz
          by_cases h1 : z.2 ≤ -z.1
          · simp only [h1, ↓reduceIte, Real.norm_of_nonneg (pA_nonneg hM z.2)]
            by_cases h2 : -Real.log (M : ℝ) < z.2
            · have hz1 : z.1 ∈ Ioc (0 : ℝ) (Real.log (M : ℝ)) := ⟨hz.1, by linarith⟩
              rw [Set.indicator_of_mem hz1, one_mul]
            · unfold pA; simp only [h2, ↓reduceIte, mul_zero, le_rfl]
          · simp only [h1, ↓reduceIte, norm_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (pA_nonneg hM z.2)
      have hswap := MeasureTheory.integral_integral_swap (f := fun t x => if x ≤ -t then pA M x else 0) h_prod_int
      have h_lhs_eq : ∫ x in Iic (0 : ℝ), |x| * pA M x =
          ∫ x in Iic (0 : ℝ), ∫ t in Ioi (0 : ℝ), (if x ≤ -t then pA M x else 0) := by
        refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
        have h_ind : (fun t : ℝ => if x ≤ -t then pA M x else 0) =
            (Iic (-x)).indicator (fun _ => pA M x) := by
          ext t; by_cases h : x ≤ -t
          · simp [Set.indicator, h, show t ≤ -x by linarith]
          · simp [Set.indicator, h, show ¬ t ≤ -x by linarith]
        rw [h_ind, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
          show Ioi (0 : ℝ) ∩ Iic (-x) = Ioc 0 (-x) by rfl,
          Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by linarith [hx.out]),
          abs_of_nonpos hx.out]
      have h_rhs_eq : ∫ t in Ioi (0 : ℝ), ∫ x in Iic (0 : ℝ), (if x ≤ -t then pA M x else 0) =
          ∫ t in Ioi (0 : ℝ), ∫ x in Iic (-t), pA M x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have h_ind : (fun x : ℝ => if x ≤ -t then pA M x else 0) =
            (Iic (-t)).indicator (pA M) := by
          ext x; by_cases h : x ≤ -t <;> simp [Set.indicator, h]
        rw [h_ind, setIntegral_indicator measurableSet_Iic,
          Set.inter_eq_right.mpr (Iic_subset_Iic.mpr (by linarith [ht.out]))]
      rw [h_lhs_eq, ← hswap, h_rhs_eq]
    rw [h_layer]
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
    have h_le_dom : ∫ t in Ioi (0 : ℝ), (∫ x in Iic (-t), pA M x) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t) := by
      refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t ht => ?_
      · refine hdom.mono' ?_ ?_
        · have hcont : ContinuousOn (fun t : ℝ => ∫ x in Iic (-t), pA M x) (Ioi 0) := by
            have h_eq : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Iic (-t), pA M x =
                if -Real.log (M : ℝ) < -t then (1 - Real.exp t / (M : ℝ)) ^ (M - 1) else 0 := by
              intro t _; rw [integral_Iic_pA hM, neg_neg]
            have hcont' : Continuous (fun t : ℝ => max (1 - Real.exp t / (M : ℝ)) 0 ^ (M - 1)) := by fun_prop
            refine hcont'.continuousOn.congr fun t ht => ?_
            dsimp only
            rw [h_eq t ht]
            have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            split_ifs with hlt
            · have h1 : Real.exp t / (M : ℝ) < 1 := by
                rw [div_lt_one hM', ← Real.exp_log hM']; exact Real.exp_lt_exp.mpr (by linarith)
              rw [max_eq_left (by linarith)]
            · have h1 : 1 ≤ Real.exp t / (M : ℝ) := by
                rw [one_le_div hM', ← Real.exp_log hM']; exact Real.exp_le_exp.mpr (by linarith)
              rw [max_eq_right (by linarith), zero_pow (by omega : M - 1 ≠ 0)]
          exact hcont.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hnn : 0 ≤ ∫ x in Iic (-t), pA M x :=
            setIntegral_nonneg measurableSet_Iic fun x _ => pA_nonneg hM x
          rw [Real.norm_of_nonneg hnn]
          exact (pA_tail_bounds hM (le_of_lt ht.out)).2.trans
            (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp t]))
      · exact (pA_tail_bounds hM (le_of_lt ht.out)).2.trans
          (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp t]))
    have hdom_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t) = 2 := by
      rw [integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num
    linarith [h_le_dom, hdom_val]
  linarith

/-- Exact finite-`M` expectation: `∫ x, x * pA M x = harmonic (M - 1) - ln M`. -/
lemma integral_mul_pA_eq_harmonic_sub_log {M : ℕ} (hM : 2 ≤ M) :
    ∫ x, x * pA M x = (harmonic (M - 1) : ℝ) - Real.log (M : ℝ) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Express ∫ x, x * pA M x = ∫ x, (x + ln M) * pA M x - ln M
  have hint_x : Integrable (fun x : ℝ => x * pA M x) volume := by
    refine (integrable_abs_mul_pA hM).1.mono'
      (continuous_id.aestronglyMeasurable.mul (integrable_pA hM).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pA_nonneg hM x)]
  have h_shift : ∫ x, x * pA M x = (∫ x in Ioi (0 : ℝ), x * pA M (x - Real.log (M : ℝ))) - Real.log (M : ℝ) := by
    have h1 : ∫ x, (x + Real.log (M : ℝ)) * pA M x = (∫ x, x * pA M x) + Real.log (M : ℝ) := by
      have heq : (fun x : ℝ => (x + Real.log (M : ℝ)) * pA M x) =
          fun x => x * pA M x + Real.log (M : ℝ) * pA M x := funext fun x => by ring
      rw [heq, integral_add hint_x ((integrable_pA hM).const_mul _), integral_const_mul,
        integral_pA_eq_one hM, mul_one]
    have h2 : ∫ x, (x + Real.log (M : ℝ)) * pA M x = ∫ y, y * pA M (y - Real.log (M : ℝ)) := by
      have := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => y * pA M (y - Real.log (M : ℝ))) (-Real.log (M : ℝ))
      simpa [sub_neg_eq_add] using this
    have h3 : ∫ y, y * pA M (y - Real.log (M : ℝ)) = ∫ y in Ioi (0 : ℝ), y * pA M (y - Real.log (M : ℝ)) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : 0 < y
      · simp [Set.indicator, hy]
      · simp only [Set.indicator, Set.mem_Ioi, hy, ↓reduceIte]
        unfold pA; simp [show ¬ -Real.log (M : ℝ) < y - Real.log (M : ℝ) by linarith]
    linarith [h1, h2, h3]
  rw [h_shift]
  congr 1
  -- Compute ∫_{y > 0} y * pA M (y - ln M) dy = ∫_{y > 0} y * (M - 1) e^{-y} (1 - e^{-y})^{M - 2} dy
  -- By layer-cake on y > 0: = ∫_{t > 0} (∫_{y > t} (M - 1) e^{-y} (1 - e^{-y})^{M - 2} dy) dt
  -- = ∫_{t > 0} (1 - (1 - e^{-t})^{M - 1}) dt = ∑_{k = 0}^{M - 2} ∫_{t > 0} e^{-t} (1 - e^{-t})^k dt = ∑_{k=0}^{M-2} 1/(k+1) = H_{M-1}!
  have h_eq_pA : ∀ y > 0, pA M (y - Real.log (M : ℝ)) =
      ((M - 1 : ℕ) : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (M - 2) := by
    intro y hy
    unfold pA
    simp only [show -Real.log (M : ℝ) < y - Real.log (M : ℝ) by linarith, ↓reduceIte]
    have hexp : Real.exp (-(y - Real.log (M : ℝ))) = (M : ℝ) * Real.exp (-y) := by
      rw [neg_sub, Real.exp_sub, Real.exp_log hM', div_eq_mul_inv, ← Real.exp_neg]
    rw [hexp, mul_div_cancel_left₀ _ hM'.ne']
    field_simp [hM'.ne']
  have h_rhs_eq : ∫ y in Ioi (0 : ℝ), y * pA M (y - Real.log (M : ℝ)) =
      ∫ y in Ioi (0 : ℝ), y * (((M - 1 : ℕ) : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (M - 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [h_eq_pA y hy.out]
  rw [h_rhs_eq]
  -- Prove by induction on m = M - 1 ≥ 1: ∫_{y > 0} y * m e^{-y} (1 - e^{-y})^{m - 1} dy = harmonic m
  have h_ind_harm : ∀ m : ℕ, 1 ≤ m →
      ∫ y in Ioi (0 : ℝ), y * ((m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1)) =
        (harmonic m : ℝ) := by
    intro m hm
    -- Use finite sum: y * m e^{-y} (1 - e^{-y})^{m - 1} is integrated by layer-cake against t ∈ (0, y):
    -- ∫_{t > 0} (1 - (1 - e^{-t})^m) dt
    have h_layer_m : ∫ y in Ioi (0 : ℝ), y * ((m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1)) =
        ∫ t in Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ m) := by
      have h_prod : Integrable (fun z : ℝ × ℝ =>
          if z.1 < z.2 then (m : ℝ) * Real.exp (-z.2) * (1 - Real.exp (-z.2)) ^ (m - 1) else 0)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hdom : Integrable (fun z : ℝ × ℝ =>
            if z.1 < z.2 then (m : ℝ) * Real.exp (-z.2) else 0)
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          -- Dominated by (m : ℝ) * e^{-z.1 / 2} * e^{-z.2 / 2} on z.1 < z.2!
          have h1 : IntegrableOn (fun t : ℝ => (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 0) volume :=
            (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
          have h2 : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y)) (Ioi 0) volume :=
            integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
          refine (h1.mul_prod h2).mono' ?_ ?_
          · have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
              isOpen_lt continuous_fst continuous_snd |>.measurableSet
            have h_ind : (fun z : ℝ × ℝ => if z.1 < z.2 then (m : ℝ) * Real.exp (-z.2) else 0) =
                {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => (m : ℝ) * Real.exp (-z.2)) := by
              ext z; by_cases h : z.1 < z.2 <;> simp [Set.indicator, h]
            rw [h_ind]
            exact (by fun_prop : Continuous (fun z : ℝ × ℝ => (m : ℝ) * Real.exp (-z.2))).aestronglyMeasurable.indicator hmeas
          · have hae : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
                z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
              rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
            filter_upwards [hae] with z hz
            by_cases hlt : z.1 < z.2
            · simp only [hlt, ↓reduceIte, Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) * Real.exp (-z.2))]
              rw [mul_assoc, ← Real.exp_add]
              gcongr; linarith
            · simp only [hlt, ↓reduceIte, norm_zero]; positivity
        refine hdom.mono' ?_ ?_
        · have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
            isOpen_lt continuous_fst continuous_snd |>.measurableSet
          have h_ind : (fun z : ℝ × ℝ => if z.1 < z.2 then (m : ℝ) * Real.exp (-z.2) * (1 - Real.exp (-z.2)) ^ (m - 1) else 0) =
              {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => (m : ℝ) * Real.exp (-z.2) * (1 - Real.exp (-z.2)) ^ (m - 1)) := by
            ext z; by_cases h : z.1 < z.2 <;> simp [Set.indicator, h]
          rw [h_ind]
          exact (by fun_prop : Continuous (fun z : ℝ × ℝ => (m : ℝ) * Real.exp (-z.2) * (1 - Real.exp (-z.2)) ^ (m - 1))).aestronglyMeasurable.indicator hmeas
        · have hae : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
              z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
            rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
          filter_upwards [hae] with z hz
          by_cases hlt : z.1 < z.2
          · have hz2 : 0 < z.2 := hz.2
            have he_lt : Real.exp (-z.2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            have hpow_le : (1 - Real.exp (-z.2)) ^ (m - 1) ≤ 1 :=
              pow_le_one₀ (by linarith) (by linarith [Real.exp_pos (-z.2)])
            have hnn : 0 ≤ (m : ℝ) * Real.exp (-z.2) := by positivity
            simp only [hlt, ↓reduceIte, Real.norm_of_nonneg (mul_nonneg hnn (pow_nonneg (show 0 ≤ 1 - Real.exp (-z.2) by linarith) _))]
            exact mul_le_of_le_one_right hnn hpow_le
          · simp only [hlt, ↓reduceIte, norm_zero, le_rfl]
      have hswap := MeasureTheory.integral_integral_swap
        (f := fun t y => if t < y then (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1) else 0) h_prod
      have h_lhs_eq : ∫ y in Ioi (0 : ℝ), y * ((m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1)) =
          ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
            (if t < y then (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1) else 0) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        have h_ind : (fun t : ℝ => if t < y then (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1) else 0) =
            (Iio y).indicator (fun _ => (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1)) := by
          ext t; by_cases h : t < y <;> simp [Set.indicator, h]
        rw [h_ind, setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
          show Ioi (0 : ℝ) ∩ Iio y = Ioo 0 y by rfl,
          Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (le_of_lt hy.out)]
      have h_rhs_eq : ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
            (if t < y then (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1) else 0) =
          ∫ t in Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ m) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have h_ind : (fun y : ℝ => if t < y then (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1) else 0) =
            (Ioi t).indicator (fun y => (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1)) := by
          ext y; by_cases h : t < y <;> simp [Set.indicator, h]
        rw [h_ind, setIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt ht.out))]
        -- FTC on (t, ∞): derivative of (1 - e^{-y})^m is m e^{-y} (1 - e^{-y})^{m-1}
        have hderiv : ∀ y : ℝ, HasDerivAt (fun s : ℝ => (1 - Real.exp (-s)) ^ m)
            ((m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1)) y := by
          intro y
          have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-y)) y := by
            have h := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id' y).neg).const_sub 1
            convert h using 1
            · ext s; simp
            · ring
          have h2 := h1.pow m
          convert h2 using 1; ring
        have hint_t : IntegrableOn (fun y : ℝ => (m : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) ^ (m - 1))
            (Ioi t) volume := by
          refine ((integrableOn_exp_neg_Ioi t).const_mul (m : ℝ)).mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hy0 : 0 < y := lt_trans ht.out hy.out
          have he_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith [Real.exp_pos (-y)]))
        have hlim_top : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) ^ m) atTop (𝓝 1) := by
          have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).pow m
          simpa using h
        exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hderiv y) hint_t hlim_top
      rw [h_lhs_eq, ← hswap, h_rhs_eq]
    rw [h_layer_m]
    -- Algebraic identity: 1 - (1 - e^{-t})^m = ∑_{k ∈ range m} e^{-t} (1 - e^{-t})^k
    have h_geom : ∀ t : ℝ, 1 - (1 - Real.exp (-t)) ^ m =
        ∑ k ∈ Finset.range m, Real.exp (-t) * (1 - Real.exp (-t)) ^ k := by
      intro t
      have h := geom_sum_mul (1 - Real.exp (-t)) m
      rw [← Finset.mul_sum]
      linarith [h]
    simp_rw [h_geom]
    -- Integrate term by term: ∫_{t > 0} e^{-t} (1 - e^{-t})^k dt = 1 / (k + 1)
    have h_term : ∀ k : ℕ, IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 - Real.exp (-t)) ^ k) (Ioi 0) volume ∧
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (1 - Real.exp (-t)) ^ k = 1 / ((k : ℝ) + 1) := by
      intro k
      have hint_k : IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 - Real.exp (-t)) ^ k) (Ioi 0) volume := by
        refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have he_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.out])
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) _))]
        exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _))
          (pow_le_one₀ (by linarith) (by linarith [Real.exp_pos (-t)]))
      refine ⟨hint_k, ?_⟩
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 - Real.exp (-s)) ^ (k + 1) / ((k : ℝ) + 1))
          (Real.exp (-t) * (1 - Real.exp (-t)) ^ k) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
          have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).const_sub 1
          convert h using 1
          · ext s; simp
          · ring
        have h2 := (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
        convert h2 using 1
        push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      have hlim_top : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) ^ (k + 1) / ((k : ℝ) + 1)) atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
        have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).pow (k + 1)).div_const ((k : ℝ) + 1)
        simpa using h
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint_k hlim_top
      simpa using hftc
    have h_sum_int : ∀ s : Finset ℕ,
        ∫ t in Ioi (0 : ℝ), (∑ k ∈ s, Real.exp (-t) * (1 - Real.exp (-t)) ^ k) =
          ∑ k ∈ s, 1 / ((k : ℝ) + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int : IntegrableOn (fun t : ℝ => ∑ k ∈ s, Real.exp (-t) * (1 - Real.exp (-t)) ^ k) (Ioi 0) volume := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b u hb ihu =>
            simp_rw [Finset.sum_insert hb]
            exact (h_term b).1.add ihu
        rw [integral_add (h_term a).1 hs_int, (h_term a).2, ih]
    rw [h_sum_int (Finset.range m), harmonic]
    push_cast
    refine Finset.sum_congr rfl fun k _ => by rw [one_div]
  exact h_ind_harm (M - 1) (by omega)

/-! ### 3. Representation `bar_e P n M = ∫ x, F_n(ln M + x) pA M x` -/

/-- Exact representation of Shannon's random-coding error probability (Section VI):
`bar_e P n M = ∫ x, F_n P n (ln M + x) * pA M x` for `n ≥ 4`, `M ≥ 2`. -/
lemma bar_e_eq_integral_pA (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hn : 4 ≤ n) (hM : 2 ≤ M) :
    bar_e P n M = ∫ x, F_n P n (Real.log (M : ℝ) + x) * pA M x := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Step 1: Fubini on (s, x) ∈ (-1, 1) × ℝ with -ln(M * v_n n s) < x
  -- Since 1 - (1 - v_n n s)^{M - 1} = ∫ x in Ioi (-ln (M * v_n n s)), pA M x
  have h_inner_s : ∀ s ∈ Ioo (-1 : ℝ) 1,
      1 - (1 - v_n n s) ^ (M - 1) = ∫ x in Ioi (-Real.log ((M : ℝ) * v_n n s)), pA M x := by
    intro s hs
    have hv_pos : 0 < v_n n s := by
      have := v_n_strictAntiOn hn (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr (by norm_num)) hs.2
      rwa [v_n_eq_zero_of_one_le le_rfl] at this
    have hv_lt1 : v_n n s < 1 := by
      have := v_n_strictAntiOn hn (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hs) hs.1
      rwa [v_n_neg_one sph hn] at this
    have hsplit : (∫ x in Iic (-Real.log ((M : ℝ) * v_n n s)), pA M x) +
        (∫ x in Ioi (-Real.log ((M : ℝ) * v_n n s)), pA M x) = ∫ x, pA M x := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrable_pA hM).integrableOn (integrable_pA hM).integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ]
    rw [integral_pA_eq_one hM, integral_Iic_pA hM] at hsplit
    have hgt : -Real.log (M : ℝ) < -Real.log ((M : ℝ) * v_n n s) := by
      rw [Real.log_mul hM'.ne' hv_pos.ne']
      linarith [Real.log_neg hv_pos hv_lt1]
    simp only [hgt, ↓reduceIte, neg_neg, Real.exp_log (mul_pos hM' hv_pos),
      mul_div_cancel_left₀ _ hM'.ne'] at hsplit
    linarith
  have hfS_nn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ f_S P n s := by
    intro s hs
    unfold f_S
    simp only [abs_lt.mpr hs, ↓reduceIte]
    have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact mul_nonneg (le_of_lt (f_W_pos (by omega) _)) (le_of_lt (Real.rpow_pos_of_pos h1 _))
  have hfS_cont : ContinuousOn (f_S P n) (Ioo (-1 : ℝ) 1) := by
    intro s hs
    have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hfw_cont : Continuous (f_W P n) := by
      refine continuous_iff_continuousAt.mpr fun w => Metric.continuousAt_iff.mpr fun ε hε => ?_
      have hsqn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      refine ⟨ε / Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ), by positivity, fun w' hw' => ?_⟩
      have hlip := f_W_div_sqrt_lipschitz (P := P) (by omega : 2 ≤ n)
        (Real.sqrt (n : ℝ) * (w' - Real.sqrt P)) (Real.sqrt (n : ℝ) * (w - Real.sqrt P))
      have hw1 : Real.sqrt P + Real.sqrt (n : ℝ) * (w' - Real.sqrt P) / Real.sqrt (n : ℝ) = w' := by
        field_simp [hsqn.ne']; ring
      have hw2 : Real.sqrt P + Real.sqrt (n : ℝ) * (w - Real.sqrt P) / Real.sqrt (n : ℝ) = w := by
        field_simp [hsqn.ne']; ring
      rw [hw1, hw2, ← sub_div, abs_div, abs_of_pos hsqn, div_le_iff₀ hsqn] at hlip
      rw [Real.dist_eq] at hw' ⊢
      have hdiff : Real.sqrt (n : ℝ) * (w' - Real.sqrt P) - Real.sqrt (n : ℝ) * (w - Real.sqrt P) =
          Real.sqrt (n : ℝ) * (w' - w) := by ring
      rw [hdiff, abs_mul, abs_of_pos hsqn] at hlip
      have h2 : |w' - w| * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) < ε := by
        have h := (lt_div_iff₀ hsqn).mp ((lt_div_iff₀ hsqn).mp hw')
        linarith
      nlinarith [hlip, h2]
    have hcont : ContinuousAt (fun t : ℝ => f_W P n (varsigma_inv t) * (1 - t ^ 2) ^ (-(3 / 2 : ℝ))) s :=
      (hfw_cont.continuousAt.comp (hasDerivAt_varsigma_inv hs).continuousAt).mul
        ((continuousAt_const.sub (continuous_pow 2).continuousAt).rpow_const (Or.inl h1.ne'))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by unfold f_S; simp [abs_lt.mpr hs])
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)] with t ht
    unfold f_S; simp [abs_lt.mpr ht]
  have hfS_ftc : ∀ a b : ℝ, -1 < a → a ≤ b → b < 1 →
      ∫ s in Ioc a b, f_S P n s = F_S P n b - F_S P n a := by
    intro a b ha hab hb
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) ?_
    · rw [uIcc_of_le hab] at hs
      exact hasDerivAt_F_S (by omega) ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact hfS_cont.mono fun s hs => ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
  have hFS_bot : Tendsto (F_S P n) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    have h1 := (F_W_tendsto_zero_atBot (P := P) (n := n) (by omega)).comp varsigma_inv_tendsto_atBot
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with s hs
    simp only [Function.comp_apply, F_S, not_le.mpr hs.1, not_le.mpr hs.2, ↓reduceIte]
  have hFS_top : Tendsto (F_S P n) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h1 := (F_W_tendsto_one_atTop (P := P) (n := n) (by omega)).comp varsigma_inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with s hs
    simp only [Function.comp_apply, F_S, not_le.mpr hs.1, not_le.mpr hs.2, ↓reduceIte]
  have hfS_int : IntegrableOn (f_S P n) (Ioo (-1 : ℝ) 1) volume := by
    have hmeas : AEMeasurable (fun s => ENNReal.ofReal (f_S P n s)) (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      (hfS_cont.aestronglyMeasurable measurableSet_Ioo).aemeasurable.ennreal_ofReal
    let a : ℕ → ℝ := fun k => -1 + 1 / ((k : ℝ) + 2)
    let b : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hab : ∀ k, -1 < a k ∧ a k < b k ∧ b k < 1 := fun k => by
      dsimp only [a, b]
      have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨by linarith, by linarith, by linarith⟩
    have h_mono : ∀ s, Monotone (fun k : ℕ => (Ioc (a k) (b k)).indicator (fun t => ENNReal.ofReal (f_S P n t)) s) := by
      intro s k₁ k₂ hk
      have ha_le : a k₂ ≤ a k₁ := by dsimp only [a]; gcongr
      have hb_le : b k₁ ≤ b k₂ := by dsimp only [b]; gcongr
      by_cases h1 : s ∈ Ioc (a k₁) (b k₁)
      · dsimp only
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Ioc (a k₂) (b k₂) from ⟨lt_of_le_of_lt ha_le h1.1, h1.2.trans hb_le⟩)]
      · dsimp only
        rw [Set.indicator_of_notMem h1]; exact bot_le
    have h_lim := lintegral_tendsto_of_tendsto_of_monotone
      (μ := volume.restrict (Ioo (-1 : ℝ) 1))
      (f := fun k => (Ioc (a k) (b k)).indicator (fun t => ENNReal.ofReal (f_S P n t)))
      (F := fun t => ENNReal.ofReal (f_S P n t))
      (fun k => hmeas.indicator measurableSet_Ioc)
      (Filter.Eventually.of_forall h_mono)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / (s + 1))
        obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / (1 - s))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max K₁ K₂)] with k hk
        have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hk
        have hk2 : (K₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
        have hlo : a k < s := by
          dsimp only [a]
          have h1 : 1 / ((k : ℝ) + 2) < s + 1 := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith [hs.1] : 0 < s + 1)).mp (lt_of_lt_of_le hK₁ hk1)
            nlinarith [hs.1]
          linarith
        have hhi : s ≤ b k := by
          dsimp only [b]
          have h1 : 1 / ((k : ℝ) + 2) < 1 - s := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith [hs.2] : 0 < 1 - s)).mp (lt_of_lt_of_le hK₂ hk2)
            nlinarith [hs.2]
          linarith
        rw [Set.indicator_of_mem (show s ∈ Ioc (a k) (b k) from ⟨hlo, hhi⟩)])
    have hlint_le : ∫⁻ s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (f_S P n s) ≤ ENNReal.ofReal 1 := by
      refine le_of_tendsto h_lim (Filter.Eventually.of_forall fun k => ?_)
      rw [setLIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_left.mpr (show Ioc (a k) (b k) ⊆ Ioo (-1 : ℝ) 1 from
          fun s hs => ⟨lt_trans (hab k).1 hs.1, lt_of_le_of_lt hs.2 (hab k).2.2⟩)]
      have hint_k : IntegrableOn (f_S P n) (Ioc (a k) (b k)) volume :=
        (hfS_cont.mono (show Icc (a k) (b k) ⊆ Ioo (-1 : ℝ) 1 from
          fun s hs => ⟨lt_of_lt_of_le (hab k).1 hs.1, lt_of_le_of_lt hs.2 (hab k).2.2⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hfS_nn s ⟨lt_trans (hab k).1 hs.1, lt_of_le_of_lt hs.2 (hab k).2.2⟩),
        hfS_ftc (a k) (b k) (hab k).1 (le_of_lt (hab k).2.1) (hab k).2.2]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : F_S P n (b k) ≤ 1 := by
        unfold F_S; simp only [not_le.mpr (lt_trans (hab k).1 (hab k).2.1), not_le.mpr (hab k).2.2, ↓reduceIte]
        unfold F_W
        rw [← integral_chiSqPDF_eq_one (k := n - 1) (by omega)]
        exact setIntegral_mono_on
          ((integrableOn_chiSqPDF (k := n - 1) (by omega)).mono'
            ((Phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const)).aestronglyMeasurable.restrict |>.mul
              (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _; rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (chiSqPDF_nonneg (by omega) h))]; exact mul_le_of_le_one_left (chiSqPDF_nonneg (by omega) h) (Phi_le_one _)))
          (integrableOn_chiSqPDF (k := n - 1) (by omega)) measurableSet_Ioi fun h _ =>
            mul_le_of_le_one_left (chiSqPDF_nonneg (by omega) h) (Phi_le_one _)
      have h2 : 0 ≤ F_S P n (a k) := by
        unfold F_S; simp only [not_le.mpr (hab k).1, not_le.mpr (lt_trans (hab k).2.1 (hab k).2.2), ↓reduceIte]
        unfold F_W
        exact setIntegral_nonneg measurableSet_Ioi fun h _ => mul_nonneg (Phi_nonneg _) (chiSqPDF_nonneg (by omega) h)
      linarith
    refine ⟨hfS_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hfS_nn s hs)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  -- For any t ∈ (-1, 1), ∫ s in Ioo (-1) t, f_S P n s = F_S P n t
  have h_cdf_s : ∀ t ∈ Ioo (-1 : ℝ) 1, ∫ s in Ioo (-1 : ℝ) t, f_S P n s = F_S P n t := by
    intro t ht
    let a : ℕ → ℝ := fun k => -1 + (t + 1) / ((k : ℝ) + 2)
    have ha_mem : ∀ k, -1 < a k ∧ a k < t := fun k => by
      dsimp only [a]
      have h1 : 0 < (t + 1) / ((k : ℝ) + 2) := div_pos (by linarith [ht.1]) (by positivity)
      have h2 : (t + 1) / ((k : ℝ) + 2) < t + 1 :=
        div_lt_self (by linarith [ht.1]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨by linarith, by linarith⟩
    have ha_lim : Tendsto a atTop (𝓝[>] (-1 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun k => (ha_mem k).1)
      have hdiv : Tendsto (fun k : ℕ => (t + 1) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    have h_lhs : Tendsto (fun k : ℕ => ∫ s in Ioc (a k) t, f_S P n s) atTop (𝓝 (∫ s in Ioo (-1 : ℝ) t, f_S P n s)) := by
      have h_ind : Tendsto (fun k : ℕ => ∫ s in Ioo (-1 : ℝ) t, (Ioc (a k) t).indicator (f_S P n) s)
          atTop (𝓝 (∫ s in Ioo (-1 : ℝ) t, f_S P n s)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (f_S P n)
          (fun k => (hfS_int.mono_set (Ioo_subset_Ioo_right (le_of_lt ht.2))).aestronglyMeasurable.indicator measurableSet_Ioc)
          (hfS_int.mono_set (Ioo_subset_Ioo_right (le_of_lt ht.2)))
          (fun k => by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hnn := hfS_nn s ⟨hs.1, lt_trans hs.2 ht.2⟩
            by_cases hmem : s ∈ Ioc (a k) t
            · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hnn]
            · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hev := (ha_lim.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hs.1)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with k hk
            rw [Set.indicator_of_mem (show s ∈ Ioc (a k) t from ⟨hk, le_of_lt hs.2⟩)])
      refine h_ind.congr fun k => ?_
      rw [setIntegral_indicator measurableSet_Ioc,
        show Ioo (-1 : ℝ) t ∩ Ioc (a k) t = Ioo (a k) t by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]; constructor
          · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨lt_trans (ha_mem k).1 h1, h2⟩, ⟨h1, le_of_lt h2⟩⟩,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    have h_rhs : Tendsto (fun k : ℕ => F_S P n t - F_S P n (a k)) atTop (𝓝 (F_S P n t)) := by
      simpa using tendsto_const_nhds.sub (hFS_bot.comp ha_lim)
    exact tendsto_nhds_unique
      (h_lhs.congr fun k => hfS_ftc (a k) t (ha_mem k).1 (le_of_lt (ha_mem k).2) ht.2) h_rhs
  -- Now apply Fubini on (s, x) ∈ Ioo (-1) 1 × ℝ
  have h_prod_int : Integrable (fun z : ℝ × ℝ =>
      if -Real.log ((M : ℝ) * v_n n z.1) < z.2 then f_S P n z.1 * pA M z.2 else 0)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod volume) := by
    have hdom : Integrable (fun z : ℝ × ℝ => f_S P n z.1 * pA M z.2)
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod volume) :=
      hfS_int.mul_prod (integrable_pA hM)
    refine hdom.mono' ?_ ?_
    · have hmeas : MeasurableSet {z : ℝ × ℝ | -Real.log ((M : ℝ) * v_n n z.1) < z.2} :=
        measurableSet_lt (((Real.measurable_log.comp
          (measurable_const.mul (v_n_continuous hn).measurable)).neg).comp measurable_fst) measurable_snd
      have h_ind : (fun z : ℝ × ℝ => if -Real.log ((M : ℝ) * v_n n z.1) < z.2 then f_S P n z.1 * pA M z.2 else 0) =
          {z : ℝ × ℝ | -Real.log ((M : ℝ) * v_n n z.1) < z.2}.indicator (fun z => f_S P n z.1 * pA M z.2) := by
        ext z; by_cases h : -Real.log ((M : ℝ) * v_n n z.1) < z.2 <;> simp [Set.indicator, h]
      rw [h_ind]
      exact hdom.aestronglyMeasurable.indicator hmeas
    · have hae : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod volume),
          z ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
        rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
      filter_upwards [hae] with z hz
      have hnn : 0 ≤ f_S P n z.1 * pA M z.2 := mul_nonneg (hfS_nn z.1 hz.1) (pA_nonneg hM z.2)
      by_cases h : -Real.log ((M : ℝ) * v_n n z.1) < z.2
      · simp [h, Real.norm_of_nonneg hnn]
      · simp [h, hnn]
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun s x => if -Real.log ((M : ℝ) * v_n n s) < x then f_S P n s * pA M x else 0) h_prod_int
  have h_lhs : bar_e P n M =
      ∫ s in Ioo (-1 : ℝ) 1, ∫ x, (if -Real.log ((M : ℝ) * v_n n s) < x then f_S P n s * pA M x else 0) := by
    unfold bar_e
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [h_inner_s s hs, mul_comm, ← integral_const_mul]
    have h_ind : (fun x : ℝ => if -Real.log ((M : ℝ) * v_n n s) < x then f_S P n s * pA M x else 0) =
        (Ioi (-Real.log ((M : ℝ) * v_n n s))).indicator (fun x => f_S P n s * pA M x) := by
      ext x; by_cases h : -Real.log ((M : ℝ) * v_n n s) < x <;> simp [Set.indicator, h]
    rw [h_ind, integral_indicator measurableSet_Ioi]
  have h_rhs : ∫ x, ∫ s in Ioo (-1 : ℝ) 1, (if -Real.log ((M : ℝ) * v_n n s) < x then f_S P n s * pA M x else 0) =
      ∫ x, F_n P n (Real.log (M : ℝ) + x) * pA M x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : -Real.log (M : ℝ) < x
    · have hlog_pos : 0 < Real.log (M : ℝ) + x := by linarith
      have hr_mem : r_n n (Real.log (M : ℝ) + x) ∈ Ioo (-1 : ℝ) 1 := r_n_mem_Ioo sph hn hlog_pos
      have hv_r : v_n n (r_n n (Real.log (M : ℝ) + x)) = Real.exp (-(Real.log (M : ℝ) + x)) :=
        v_n_r_n sph hn hlog_pos
      have hiff' : ∀ s ∈ Ioo (-1 : ℝ) 1,
          -Real.log ((M : ℝ) * v_n n s) < x ↔ s < r_n n (Real.log (M : ℝ) + x) := by
        intro s hs
        have hv_pos : 0 < v_n n s := by
          have := v_n_strictAntiOn hn (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr (by norm_num)) hs.2
          rwa [v_n_eq_zero_of_one_le le_rfl] at this
        have h1 : -Real.log ((M : ℝ) * v_n n s) < x ↔ Real.exp (-(Real.log (M : ℝ) + x)) < v_n n s := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hM']
          constructor
          · intro h
            have h2 : -x < Real.log ((M : ℝ) * v_n n s) := by linarith
            have h3 := Real.exp_lt_exp.mpr h2
            rw [Real.exp_log (mul_pos hM' hv_pos)] at h3
            rw [inv_mul_eq_div, div_lt_iff₀ hM']; linarith
          · intro h
            rw [inv_mul_eq_div, div_lt_iff₀ hM'] at h
            have h2 : -x < Real.log ((M : ℝ) * v_n n s) := by
              rw [← Real.exp_lt_exp, Real.exp_log (mul_pos hM' hv_pos)]; linarith
            linarith
        rw [h1, ← hv_r]
        constructor
        · intro hlt
          by_contra hle; push Not at hle
          exact not_lt_of_ge (v_n_antitone hn hle) hlt
        · intro hlt
          exact v_n_strictAntiOn hn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hr_mem) hlt
      have h_eq_fn : ∫ s in Ioo (-1 : ℝ) 1, (if -Real.log ((M : ℝ) * v_n n s) < x then f_S P n s * pA M x else 0) =
          (∫ s in Ioo (-1 : ℝ) (r_n n (Real.log (M : ℝ) + x)), f_S P n s) * pA M x := by
        rw [← integral_mul_const]
        have h_ind : ∫ s in Ioo (-1 : ℝ) (r_n n (Real.log (M : ℝ) + x)), f_S P n s * pA M x =
            ∫ s in Ioo (-1 : ℝ) 1, (Iio (r_n n (Real.log (M : ℝ) + x))).indicator (fun t => f_S P n t * pA M x) s := by
          rw [setIntegral_indicator measurableSet_Iio,
            show Ioo (-1 : ℝ) 1 ∩ Iio (r_n n (Real.log (M : ℝ) + x)) = Ioo (-1 : ℝ) (r_n n (Real.log (M : ℝ) + x)) by
              ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; constructor
              · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_trans h2 hr_mem.2⟩, h2⟩]
        rw [h_ind]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        by_cases h : -Real.log ((M : ℝ) * v_n n s) < x
        · simp [Set.indicator, h, (hiff' s hs).mp h]
        · simp [Set.indicator, h, mt (hiff' s hs).mpr h]
      dsimp only
      rw [h_eq_fn, h_cdf_s _ hr_mem]
      unfold F_n
      simp only [not_le.mpr hlog_pos, ↓reduceIte]
    · -- x ≤ -ln M: pA M x = 0!
      have hp0 : pA M x = 0 := by unfold pA; simp [hx]
      simp [hp0]
  rw [h_lhs, hswap, h_rhs]

/-! ### 4. Proposition 3: Random Spherical Coding Limit and Achievability -/

/-- **Proposition 3 (first part)**:
At `M_n = ⌈exp(j_n + ℓ)⌉`, `√n (bar_e P n M_n - ε) → κ(P, ε) (ℓ + γ)`. -/
theorem proposition3_random_coding_limit (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (ℓ : ℝ) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (bar_e P n (Nat.ceil (Real.exp (j_n P ε n + ℓ))) - ε))
      atTop (𝓝 (kappa P ε * (ℓ + Real.eulerMascheroniConstant))) := by
  let M : ℕ → ℕ := fun n => Nat.ceil (Real.exp (j_n P ε n + ℓ))
  let ℓn : ℕ → ℝ := fun n => Real.log (M n : ℝ) - j_n P ε n
  have hkappa_pos : 0 < kappa P ε := by
    unfold kappa; exact div_pos (phi_pos _) (Real.sqrt_pos.mpr (V_awgn_pos hP))
  -- j_n → +∞, so M n → +∞ and ℓn → ℓ
  have hj_top := j_n_tendsto_atTop hF sph hP hε
  have hM_top : Tendsto (fun n : ℕ => (M n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => Nat.le_ceil _) ?_
    exact Real.tendsto_exp_atTop.comp (hj_top.atTop_add tendsto_const_nhds)
  have hℓn_lim : Tendsto ℓn atTop (𝓝 ℓ) := by
    have h_le : ∀ᶠ n : ℕ in atTop, ℓ ≤ ℓn n ∧ ℓn n ≤ ℓ + Real.exp (-(j_n P ε n + ℓ)) := by
      filter_upwards [hj_top.eventually (Filter.eventually_gt_atTop (-ℓ))] with n hn
      have hexp_pos : 0 < Real.exp (j_n P ε n + ℓ) := Real.exp_pos _
      have h1 : Real.exp (j_n P ε n + ℓ) ≤ (M n : ℝ) := Nat.le_ceil _
      have h2 : (M n : ℝ) < Real.exp (j_n P ε n + ℓ) + 1 := Nat.ceil_lt_add_one (le_of_lt hexp_pos)
      have hlo : j_n P ε n + ℓ ≤ Real.log (M n : ℝ) := by
        rw [← Real.log_exp (j_n P ε n + ℓ)]; exact Real.log_le_log hexp_pos h1
      have hhi : Real.log (M n : ℝ) ≤ j_n P ε n + ℓ + Real.exp (-(j_n P ε n + ℓ)) := by
        have h3 : (M n : ℝ) / Real.exp (j_n P ε n + ℓ) ≤ 1 + Real.exp (-(j_n P ε n + ℓ)) := by
          rw [div_le_iff₀ hexp_pos, add_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne']
          linarith
        have h4 : Real.log ((M n : ℝ) / Real.exp (j_n P ε n + ℓ)) ≤ Real.exp (-(j_n P ε n + ℓ)) :=
          (Real.log_le_log (div_pos (lt_of_lt_of_le hexp_pos h1) hexp_pos) h3).trans
            (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-(j_n P ε n + ℓ)))])
        rw [Real.log_div (lt_of_lt_of_le hexp_pos h1).ne' hexp_pos.ne', Real.log_exp] at h4
        linarith
      dsimp only [ℓn]; exact ⟨by linarith, by linarith⟩
    have h_hi_lim : Tendsto (fun n : ℕ => ℓ + Real.exp (-(j_n P ε n + ℓ))) atTop (𝓝 ℓ) := by
      have h0 : Tendsto (fun n : ℕ => Real.exp (-(j_n P ε n + ℓ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hj_top.atTop_add tendsto_const_nhds))
      simpa using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi_lim
      (h_le.mono fun _ h => h.1) (h_le.mono fun _ h => h.2)
  -- E[A_n] = harmonic (M n - 1) - ln (M n) → γ
  have hEA_lim : Tendsto (fun n : ℕ => ∫ x, x * pA (M n) x) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hM_nat_top : Tendsto (fun n : ℕ => M n - 1) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop ((B + 1 : ℕ) : ℝ))] with n hn
      have : B + 1 ≤ M n := by exact_mod_cast hn
      omega
    have h1 := Real.tendsto_harmonic_sub_log.comp hM_nat_top
    have h2 : Tendsto (fun n : ℕ => Real.log ((M n - 1 : ℕ) : ℝ) - Real.log (M n : ℝ)) atTop (𝓝 0) := by
      have hrat : Tendsto (fun n : ℕ => ((M n - 1 : ℕ) : ℝ) / (M n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (M n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hM_top
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (M n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        refine hsub.congr' ?_
        filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn
        have hM2 : 2 ≤ M n := by exact_mod_cast hn
        have hM' : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (by omega : 0 < M n)
        rw [Nat.cast_sub (by omega : 1 ≤ M n), Nat.cast_one]; field_simp [hM'.ne']
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn
      have hM2 : 2 ≤ M n := by exact_mod_cast hn
      have hM' : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (by omega : 0 < M n)
      have hMm1 : (0 : ℝ) < ((M n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M n - 1)
      exact Real.log_div hMm1.ne' hM'.ne'
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn
    have hM2 : 2 ≤ M n := by exact_mod_cast hn
    rw [integral_mul_pA_eq_harmonic_sub_log hM2]
    dsimp only [Function.comp_apply]; ring
  -- Define β_n = ln n + |ℓ| + 1, so β_n / √n → 0
  let β : ℕ → ℝ := fun n => Real.log (n : ℝ) + |ℓ| + 1
  have hβ_nn : ∀ n, 0 ≤ β n := fun n => by
    dsimp only [β]
    have : 0 ≤ Real.log (n : ℝ) := by
      cases n with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
    positivity
  have hβ_lim : Tendsto (fun n : ℕ => β n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hle : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) ∧
          Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _), ?_⟩
        have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn' _)).trans (by linarith)
        rw [Real.log_rpow hn'] at h1
        have hsq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']; norm_num
        rw [hsq, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hn' _)]
        nlinarith [Real.rpow_pos_of_pos hn' (1 / 4 : ℝ)]
      have h0 : Tendsto (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
    have hconst : Tendsto (fun n : ℕ => (|ℓ| + 1) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum := hlog_div.add hconst
    rw [add_zero] at hsum
    refine hsum.congr fun n => by dsimp only [β]; ring
  have ⟨h_in_Ioo, _⟩ := lemma3_part_b_threshold hF sph hP hε hβ_nn hβ_lim
  have h_dens := lemma3_part_b_density hF sph hP hε hβ_nn hβ_lim
  -- Tail integrals vanish: √n * ∫_{|x| > ln n} pA (M n) x → 0 and ∫_{|x| > ln n} |x| pA (M n) x → 0
  have h_tail_prob : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * ((∫ x in Ioi (Real.log (n : ℝ)), pA (M n) x) +
        (∫ x in Iic (-Real.log (n : ℝ)), pA (M n) x))) atTop (𝓝 0) := by
    have hle : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.sqrt (n : ℝ) * ((∫ x in Ioi (Real.log (n : ℝ)), pA (M n) x) +
          (∫ x in Iic (-Real.log (n : ℝ)), pA (M n) x)) ∧
        Real.sqrt (n : ℝ) * ((∫ x in Ioi (Real.log (n : ℝ)), pA (M n) x) +
          (∫ x in Iic (-Real.log (n : ℝ)), pA (M n) x)) ≤ 3 / Real.sqrt (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 2, hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hMn
      have hM2 : 2 ≤ M n := by exact_mod_cast hMn
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have ⟨ht1, ht2⟩ := pA_tail_bounds hM2 hlog_nn
      rw [Real.exp_neg, Real.exp_log hn'] at ht1
      rw [Real.exp_log hn'] at ht2
      have hexp_le : Real.exp (-(n : ℝ) / 2) ≤ 2 / (n : ℝ) := by
        have h1 : (n : ℝ) / 2 ≤ Real.exp ((n : ℝ) / 2) := by linarith [Real.add_one_le_exp ((n : ℝ) / 2)]
        rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.exp_neg, ← one_div,
          div_le_div_iff₀ (Real.exp_pos _) hn']
        linarith
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun x _ => pA_nonneg hM2 x)
        (setIntegral_nonneg measurableSet_Iic fun x _ => pA_nonneg hM2 x)), ?_⟩
      have hsum_le : (∫ x in Ioi (Real.log (n : ℝ)), pA (M n) x) +
          (∫ x in Iic (-Real.log (n : ℝ)), pA (M n) x) ≤ 3 / (n : ℝ) := by
        rw [← one_div] at ht1
        linarith [ht1, ht2, hexp_le, show (1 : ℝ) / (n : ℝ) + 2 / (n : ℝ) = 3 / (n : ℝ) by ring]
      calc
        Real.sqrt (n : ℝ) * ((∫ x in Ioi (Real.log (n : ℝ)), pA (M n) x) +
            (∫ x in Iic (-Real.log (n : ℝ)), pA (M n) x))
          ≤ Real.sqrt (n : ℝ) * (3 / (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
        _ = 3 / Real.sqrt (n : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hn').ne', hn'.ne']
            rw [Real.sq_sqrt (le_of_lt hn')]
    have h0 : Tendsto (fun n : ℕ => (3 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have h_tail_abs : Tendsto (fun n : ℕ =>
      (∫ x in Ioi (Real.log (n : ℝ)), |x| * pA (M n) x) +
      (∫ x in Iic (-Real.log (n : ℝ)), |x| * pA (M n) x)) atTop (𝓝 0) := by
    have hle : ∀ᶠ n : ℕ in atTop,
        0 ≤ (∫ x in Ioi (Real.log (n : ℝ)), |x| * pA (M n) x) +
          (∫ x in Iic (-Real.log (n : ℝ)), |x| * pA (M n) x) ∧
        (∫ x in Ioi (Real.log (n : ℝ)), |x| * pA (M n) x) +
          (∫ x in Iic (-Real.log (n : ℝ)), |x| * pA (M n) x) ≤
        (Real.log (n : ℝ) + 1) / (n : ℝ) + (Real.log (n : ℝ) + 2) * Real.exp (-(n : ℝ) / 2) := by
      filter_upwards [eventually_ge_atTop 2, hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hMn
      have hM2 : 2 ≤ M n := by exact_mod_cast hMn
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      set R := Real.log (n : ℝ)
      have hR_pos : 0 < R := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      refine ⟨add_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (abs_nonneg _) (pA_nonneg hM2 x))
        (setIntegral_nonneg measurableSet_Iic fun x _ => mul_nonneg (abs_nonneg _) (pA_nonneg hM2 x)), ?_⟩
      -- Part 1: ∫_{x > R} |x| pA ≤ ∫_{x > R} x e^{-x} = (R + 1) e^{-R} = (R + 1)/n
      have h1 : ∫ x in Ioi R, |x| * pA (M n) x ≤ (R + 1) / (n : ℝ) := by
        have hint_xexp : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi R) volume := by
          have hdom : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * x)) (Ioi R) volume :=
            (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) R).const_mul 2
          refine hdom.mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := lt_trans hR_pos hx.out
          rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hx0) (le_of_lt (Real.exp_pos _)))]
          have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
          have h2 : Real.exp (-x) = Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(x / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h2, Real.exp_neg]
          have : x / Real.exp (x / 2) ≤ 2 := by rw [div_le_iff₀ (Real.exp_pos _)]; linarith
          calc x * (Real.exp (-(1 / 2 : ℝ) * x) * (Real.exp (x / 2))⁻¹)
            = Real.exp (-(1 / 2 : ℝ) * x) * (x / Real.exp (x / 2)) := by ring
            _ ≤ Real.exp (-(1 / 2 : ℝ) * x) * 2 := by gcongr
            _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by ring
        have hval : ∫ x in Ioi R, x * Real.exp (-x) = (R + 1) / (n : ℝ) := by
          have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
            intro x
            have ha : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x :=
              ((hasDerivAt_id' x).add_const 1).neg
            have hb : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
              have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg
              simpa [Function.comp_def, mul_neg_one] using h
            have hc := ha.mul hb; convert hc using 1; ring
          have htop : Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
            have hle' : ∀ᶠ t : ℝ in atTop, -4 / t ≤ -(t + 1) * Real.exp (-t) ∧ -(t + 1) * Real.exp (-t) ≤ 0 := by
              filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
              refine ⟨?_, ?_⟩
              · have hexp : t ^ 2 / 2 ≤ Real.exp t := by
                  have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t) 3
                  simp [Finset.sum_range_succ, Nat.factorial] at h; nlinarith
                rw [neg_div, show -(t + 1) * Real.exp (-t) = -((t + 1) * Real.exp (-t)) by ring,
                  neg_le_neg_iff, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
                nlinarith
              · have h1 : 0 < t + 1 := by linarith
                have h2 := Real.exp_pos (-t)
                nlinarith
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
              (tendsto_const_nhds.div_atTop tendsto_id) tendsto_const_nhds
              (hle'.mono fun _ h => h.1) (hle'.mono fun _ h => h.2)
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint_xexp htop
          rw [hftc, zero_sub, neg_mul, neg_neg, Real.exp_neg, Real.exp_log hn', div_eq_mul_inv]
        rw [← hval]
        exact setIntegral_mono_on (integrable_abs_mul_pA hM2).1.integrableOn hint_xexp measurableSet_Ioi
          fun x hx => by
            rw [abs_of_pos (lt_trans hR_pos hx.out)]
            exact mul_le_mul_of_nonneg_left (pA_le_exp_neg hM2 x) (le_of_lt (lt_trans hR_pos hx.out))
      -- Part 2: ∫_{x ≤ -R} |x| pA ≤ (R + 2) e^{-n/2}
      -- Bound |x| = R + (-x - R) on x ≤ -R, and use layer-cake on (-x - R) ≥ 0
      have h2 : ∫ x in Iic (-R), |x| * pA (M n) x ≤ (R + 2) * Real.exp (-(n : ℝ) / 2) := by
        have h_eq_split : ∫ x in Iic (-R), |x| * pA (M n) x =
            R * (∫ x in Iic (-R), pA (M n) x) + ∫ x in Iic (-R), (-x - R) * pA (M n) x := by
          rw [← integral_const_mul, ← integral_add ((integrable_pA hM2).integrableOn.const_mul R)
            (((integrable_abs_mul_pA hM2).1.integrableOn).sub ((integrable_pA hM2).integrableOn.const_mul R) |>.congr_fun
              (fun x hx => by simp only [Pi.sub_apply]; rw [abs_of_nonpos (by linarith [hx.out])]; ring) measurableSet_Iic)]
          refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
          rw [abs_of_nonpos (by linarith [hx.out])]; ring
        have h_term1 : R * (∫ x in Iic (-R), pA (M n) x) ≤ R * Real.exp (-(n : ℝ) / 2) := by
          have := (pA_tail_bounds hM2 (le_of_lt hR_pos)).2
          rw [Real.exp_log hn'] at this
          exact mul_le_mul_of_nonneg_left this (le_of_lt hR_pos)
        -- For the second term: (-x - R) ≤ 2 * e^{(-x - R)/2} is not needed; use |x| * pA on Iic (-R) via
        -- (-x - R) * pA (M n) x: by layer-cake, ∫_{x ≤ -R} (-x - R) pA = ∫_{t > 0} (∫_{x ≤ -(R+t)} pA) dt
        -- ≤ ∫_{t > 0} e^{-e^{R+t}/2} dt ≤ ∫_{t > 0} e^{-(n + t)/2} dt = 2 e^{-n/2} (since e^{R+t} = n e^t ≥ n (1 + t) ≥ n + t)!
        have h_term2 : ∫ x in Iic (-R), (-x - R) * pA (M n) x ≤ 2 * Real.exp (-(n : ℝ) / 2) := by
          have h_layer : ∫ x in Iic (-R), (-x - R) * pA (M n) x =
              ∫ t in Ioi (0 : ℝ), ∫ x in Iic (-(R + t)), pA (M n) x := by
            have h_prod : Integrable (fun z : ℝ × ℝ => if z.2 ≤ -(R + z.1) then pA (M n) z.2 else 0)
                ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (-R)))) := by
              have hdom : Integrable (fun z : ℝ × ℝ =>
                  (Ioc (0 : ℝ) (Real.log (M n : ℝ))).indicator (fun _ => (1 : ℝ)) z.1 * pA (M n) z.2)
                  ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (-R)))) := by
                have h1 : Integrable (fun t : ℝ => (Ioc (0 : ℝ) (Real.log (M n : ℝ))).indicator (fun _ => (1 : ℝ)) t)
                    (volume.restrict (Ioi (0 : ℝ))) := by
                  rw [integrable_indicator_iff measurableSet_Ioc]
                  exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
                exact h1.mul_prod (integrable_pA hM2).integrableOn
              refine hdom.mono' ?_ ?_
              · have hmeas : MeasurableSet {z : ℝ × ℝ | z.2 ≤ -(R + z.1)} :=
                  isClosed_le continuous_snd (continuous_const.add continuous_fst).neg |>.measurableSet
                have h_ind : (fun z : ℝ × ℝ => if z.2 ≤ -(R + z.1) then pA (M n) z.2 else 0) =
                    {z : ℝ × ℝ | z.2 ≤ -(R + z.1)}.indicator (fun z => pA (M n) z.2) := by
                  ext z; by_cases h : z.2 ≤ -(R + z.1) <;> simp [Set.indicator]
                rw [h_ind]; exact ((integrable_pA hM2).integrableOn.aestronglyMeasurable.comp_snd).indicator hmeas
              · have hae : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (-R)))),
                    z ∈ Ioi (0 : ℝ) ×ˢ Iic (-R) := by
                  rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Iic)
                filter_upwards [hae] with z hz
                by_cases h1 : z.2 ≤ -(R + z.1)
                · simp only [h1, ↓reduceIte, Real.norm_of_nonneg (pA_nonneg hM2 z.2)]
                  by_cases h2 : -Real.log (M n : ℝ) < z.2
                  · rw [Set.indicator_of_mem (show z.1 ∈ Ioc (0 : ℝ) (Real.log (M n : ℝ)) from ⟨hz.1, by linarith⟩), one_mul]
                  · unfold pA; simp only [h2, ↓reduceIte, mul_zero, le_rfl]
                · simp only [h1, ↓reduceIte, norm_zero]
                  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (pA_nonneg hM2 z.2)
            have hswap := MeasureTheory.integral_integral_swap (f := fun t x => if x ≤ -(R + t) then pA (M n) x else 0) h_prod
            have h_lhs_eq : ∫ x in Iic (-R), (-x - R) * pA (M n) x =
                ∫ x in Iic (-R), ∫ t in Ioi (0 : ℝ), (if x ≤ -(R + t) then pA (M n) x else 0) := by
              refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
              have h_ind : (fun t : ℝ => if x ≤ -(R + t) then pA (M n) x else 0) =
                  (Iic (-x - R)).indicator (fun _ => pA (M n) x) := by
                ext t; by_cases h : x ≤ -(R + t)
                · simp only [Set.indicator, Set.mem_Iic, h, ↓reduceIte, show t ≤ -x - R by linarith]
                · simp only [Set.indicator, Set.mem_Iic, h, ↓reduceIte, show ¬ t ≤ -x - R by linarith]
              rw [h_ind, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
                show Ioi (0 : ℝ) ∩ Iic (-x - R) = Ioc 0 (-x - R) by rfl,
                Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by linarith [hx.out])]
            have h_rhs_eq : ∫ t in Ioi (0 : ℝ), ∫ x in Iic (-R), (if x ≤ -(R + t) then pA (M n) x else 0) =
                ∫ t in Ioi (0 : ℝ), ∫ x in Iic (-(R + t)), pA (M n) x := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              have h_ind : (fun x : ℝ => if x ≤ -(R + t) then pA (M n) x else 0) =
                  (Iic (-(R + t))).indicator (pA (M n)) := by
                ext x; by_cases h : x ≤ -(R + t) <;> simp [Set.indicator]
              rw [h_ind, setIntegral_indicator measurableSet_Iic,
                Set.inter_eq_right.mpr (Iic_subset_Iic.mpr (by linarith [ht.out]))]
            rw [h_lhs_eq, ← hswap, h_rhs_eq]
          rw [h_layer]
          have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 0) volume :=
            (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
          have hpt : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Iic (-(R + t)), pA (M n) x ≤
              Real.exp (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * t) := fun t ht => by
            have h1 := (pA_tail_bounds hM2 (show 0 ≤ R + t by linarith [hR_pos, ht.out])).2
            rw [← Real.exp_add]
            refine h1.trans (Real.exp_le_exp.mpr ?_)
            have hexp : Real.exp (R + t) = (n : ℝ) * Real.exp t := by
              rw [Real.exp_add, Real.exp_log hn']
            have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have het : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
            rw [hexp]; nlinarith [ht.out]
          have hint_l : IntegrableOn (fun t : ℝ => ∫ x in Iic (-(R + t)), pA (M n) x) (Ioi 0) volume := by
            refine hdom.mono' ?_ ?_
            · have hcont : ContinuousOn (fun t : ℝ => ∫ x in Iic (-(R + t)), pA (M n) x) (Ioi 0) := by
                have hcont' : Continuous (fun t : ℝ => max (1 - Real.exp (R + t) / (M n : ℝ)) 0 ^ (M n - 1)) := by fun_prop
                refine hcont'.continuousOn.congr fun t _ => ?_
                dsimp only
                rw [integral_Iic_pA hM2, neg_neg]
                have hM' : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (by omega : 0 < M n)
                split_ifs with hlt
                · have h1 : Real.exp (R + t) / (M n : ℝ) < 1 := by
                    rw [div_lt_one hM', ← Real.exp_log hM']; exact Real.exp_lt_exp.mpr (by linarith)
                  rw [max_eq_left (by linarith)]
                · have h1 : 1 ≤ Real.exp (R + t) / (M n : ℝ) := by
                    rw [one_le_div hM', ← Real.exp_log hM']; exact Real.exp_le_exp.mpr (by linarith)
                  rw [max_eq_right (by linarith), zero_pow (by omega : M n - 1 ≠ 0)]
              exact hcont.aestronglyMeasurable measurableSet_Ioi
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Iic fun x _ => pA_nonneg hM2 x)]
              exact hpt t ht
          calc
            ∫ t in Ioi (0 : ℝ), ∫ x in Iic (-(R + t)), pA (M n) x
              ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * t) :=
                  setIntegral_mono_on hint_l hdom measurableSet_Ioi hpt
            _ = Real.exp (-(n : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t) := integral_const_mul _ _
            _ = 2 * Real.exp (-(n : ℝ) / 2) := by
                  rw [integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num; ring
        linarith
      linarith
    -- The RHS tends to 0
    have h_rhs0 : Tendsto (fun n : ℕ =>
        (Real.log (n : ℝ) + 1) / (n : ℝ) + (Real.log (n : ℝ) + 2) * Real.exp (-(n : ℝ) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have hle1 : ∀ᶠ n : ℕ in atTop, 0 ≤ (Real.log (n : ℝ) + 1) / (n : ℝ) ∧
            (Real.log (n : ℝ) + 1) / (n : ℝ) ≤ 3 / Real.sqrt (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn')
            rw [Real.log_sqrt (le_of_lt hn')] at h; linarith
          refine ⟨div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]) (le_of_lt hn'), ?_⟩
          rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hn')]
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hn
          nlinarith [Real.sq_sqrt (le_of_lt hn')]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
          (hle1.mono fun _ h => h.1) (hle1.mono fun _ h => h.2)
      have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 2) * Real.exp (-(n : ℝ) / 2)) atTop (𝓝 0) := by
        have hle2 : ∀ᶠ n : ℕ in atTop, 0 ≤ (Real.log (n : ℝ) + 2) * Real.exp (-(n : ℝ) / 2) ∧
            (Real.log (n : ℝ) + 2) * Real.exp (-(n : ℝ) / 2) ≤ 24 / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn').trans (by linarith)
          have hexp : ((n : ℝ) / 2) ^ 2 / 2 ≤ Real.exp ((n : ℝ) / 2) := by
            have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; nlinarith
          refine ⟨mul_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]) (le_of_lt (Real.exp_pos _)), ?_⟩
          rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) hn']
          nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          (hle2.mono fun _ h => h.1) (hle2.mono fun _ h => h.2)
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs0
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  -- Main ε-N proof combining MVT on [-ln n, ln n] and tail bounds outside
  rw [Metric.tendsto_atTop]
  intro η hη
  set M_abs : ℝ := |ℓ| + 5
  have hMabs_pos : 0 < M_abs := by positivity
  have h_dens_ev := h_dens (η / (4 * M_abs)) (by positivity)
  have hℓn_ev := hℓn_lim.eventually (Metric.ball_mem_nhds ℓ (lt_min one_pos (by positivity : 0 < η / (4 * kappa P ε))))
  have hEA_ev := hEA_lim.eventually (Metric.ball_mem_nhds Real.eulerMascheroniConstant (by positivity : 0 < η / (4 * kappa P ε)))
  have htp_ev := h_tail_prob.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / (8 * (kappa P ε * (|ℓ| + 1) + 1))))
  have hta_ev := h_tail_abs.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / (8 * (kappa P ε + 1))))
  have h_all := (eventually_ge_atTop 4).and ((hM_top.eventually (Filter.eventually_ge_atTop 2)).and
    (h_in_Ioo.and (h_dens_ev.and (hℓn_ev.and (hEA_ev.and (htp_ev.and hta_ev))))))
  rw [Filter.eventually_atTop] at h_all
  obtain ⟨N, hN⟩ := h_all
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn4, hMn, ⟨hj_pos, _⟩, hdn, hℓnk, hEAk, htpk, htak⟩ := hN n hn
  have hM2 : 2 ≤ M n := by exact_mod_cast hMn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  set R := Real.log (n : ℝ)
  have hR_pos : 0 < R := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- Rewrite √n (bar_e P n (M n) - ε) = ∫ x, √n (F_n(j_n + ℓn + x) - F_n(j_n)) * pA (M n) x
  have hFj : F_n P n (j_n P ε n) = ε := (F_n_j_n sph (P := P) hn4 hε.1 hε.2).2
  have hFn_bounds : ∀ x : ℝ, 0 ≤ F_n P n x ∧ F_n P n x ≤ 1 := by
    intro x
    unfold F_n
    split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · push Not at hx
      have hrm := r_n_mem_Ioo sph hn4 hx
      unfold F_S
      simp only [not_le.mpr hrm.1, not_le.mpr hrm.2, ↓reduceIte]
      unfold F_W
      refine ⟨setIntegral_nonneg measurableSet_Ioi fun h _ => mul_nonneg (Phi_nonneg _) (chiSqPDF_nonneg (by omega) h), ?_⟩
      rw [← integral_chiSqPDF_eq_one (k := n - 1) (by omega)]
      exact setIntegral_mono_on
        ((integrableOn_chiSqPDF (k := n - 1) (by omega)).mono'
          ((Phi_continuous.comp ((continuous_const.mul Real.continuous_sqrt).sub continuous_const)).aestronglyMeasurable.restrict |>.mul
            (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _; rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (chiSqPDF_nonneg (by omega) h))]; exact mul_le_of_le_one_left (chiSqPDF_nonneg (by omega) h) (Phi_le_one _)))
        (integrableOn_chiSqPDF (k := n - 1) (by omega)) measurableSet_Ioi fun h _ =>
          mul_le_of_le_one_left (chiSqPDF_nonneg (by omega) h) (Phi_le_one _)
  have hFn_mono : Monotone (F_n P n) := by
    intro x y hxy
    by_cases hx : x ≤ 0
    · unfold F_n; simp only [hx, ↓reduceIte]; exact (hFn_bounds y).1
    · push Not at hx
      exact (F_n_strictMonoOn sph (P := P) hn4).monotoneOn hx (lt_of_lt_of_le hx hxy) hxy
  have hFn_meas : Measurable (F_n P n) := hFn_mono.measurable
  have h_bar_diff : Real.sqrt (n : ℝ) * (bar_e P n (M n) - ε) =
      ∫ x, (Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n))) * pA (M n) x := by
    conv_lhs => rw [bar_e_eq_integral_pA sph hn4 hM2, ← hFj]
    have h1 : F_n P n (j_n P ε n) = ∫ x, F_n P n (j_n P ε n) * pA (M n) x := by
      rw [integral_const_mul, integral_pA_eq_one hM2, mul_one]
    have hFn_int : Integrable (fun x : ℝ => F_n P n (Real.log (M n : ℝ) + x) * pA (M n) x) volume := by
      refine (integrable_pA hM2).mono'
        ((hFn_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable.mul
          (integrable_pA hM2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hFn_bounds _).1 (pA_nonneg hM2 x))]
      exact mul_le_of_le_one_left (pA_nonneg hM2 x) (hFn_bounds _).2
    conv_lhs => rw [h1]
    rw [← integral_sub hFn_int ((integrable_pA hM2).const_mul _), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hlog_eq : Real.log (M n : ℝ) + x = j_n P ε n + ℓn n + x := by dsimp only [ℓn]; ring
    dsimp only; rw [hlog_eq]; ring
  -- Also write κ (ℓn + E[A_n]) = ∫ x, κ (ℓn + x) pA (M n) x
  have h_lin_int : Integrable (fun x : ℝ => kappa P ε * (ℓn n + x) * pA (M n) x) volume := by
    have h1 : Integrable (fun x : ℝ => x * pA (M n) x) volume :=
      (integrable_abs_mul_pA hM2).1.mono'
        (continuous_id.aestronglyMeasurable.mul (integrable_pA hM2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pA_nonneg hM2 x)])
    have h2 : (fun x : ℝ => kappa P ε * (ℓn n + x) * pA (M n) x) =
        fun x => (kappa P ε * ℓn n) * pA (M n) x + kappa P ε * (x * pA (M n) x) :=
      funext fun x => by ring
    rw [h2]; exact ((integrable_pA hM2).const_mul _).add (h1.const_mul _)
  have h_lin_val : ∫ x, kappa P ε * (ℓn n + x) * pA (M n) x =
      kappa P ε * (ℓn n + ∫ x, x * pA (M n) x) := by
    have h1 : Integrable (fun x : ℝ => x * pA (M n) x) volume :=
      (integrable_abs_mul_pA hM2).1.mono'
        (continuous_id.aestronglyMeasurable.mul (integrable_pA hM2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pA_nonneg hM2 x)])
    have h2 : (fun x : ℝ => kappa P ε * (ℓn n + x) * pA (M n) x) =
        fun x => (kappa P ε * ℓn n) * pA (M n) x + kappa P ε * (x * pA (M n) x) :=
      funext fun x => by ring
    rw [h2, integral_add ((integrable_pA hM2).const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul, integral_pA_eq_one hM2, mul_one]
    ring
  have h_diff_int : Integrable (fun x : ℝ =>
      (Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n))) * pA (M n) x) volume := by
    refine ((integrable_pA hM2).const_mul (Real.sqrt (n : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((aestronglyMeasurable_const.mul
        ((hFn_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable.sub aestronglyMeasurable_const))).mul
        (integrable_pA hM2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsqn_pos, abs_of_nonneg (pA_nonneg hM2 x)]
      have hbd1 : |F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hFn_bounds (j_n P ε n + ℓn n + x)).1,
          (hFn_bounds (j_n P ε n + ℓn n + x)).2, (hFn_bounds (j_n P ε n)).1, (hFn_bounds (j_n P ε n)).2]
      calc Real.sqrt (n : ℝ) * |F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)| * pA (M n) x
        ≤ Real.sqrt (n : ℝ) * 1 * pA (M n) x := by have := pA_nonneg hM2 x; gcongr
        _ = Real.sqrt (n : ℝ) * pA (M n) x := by ring
  -- Bound |∫ (√n(F_n - ε) - κ(ℓn + x)) pA| by splitting into Ioc (-R) R, Ioi R, Iic (-R)
  have hℓn_bd : |ℓn n| ≤ |ℓ| + 1 := by
    rw [Real.dist_eq] at hℓnk
    have h1 : |ℓn n - ℓ| < 1 := lt_of_lt_of_le hℓnk (min_le_left _ _)
    have h2 := abs_sub_abs_le_abs_sub (ℓn n) ℓ
    linarith
  have h_pt_mid : ∀ x ∈ Ioc (-R) R,
      |Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)) -
        kappa P ε * (ℓn n + x)| ≤ (η / (4 * M_abs)) * |ℓn n + x| := by
    intro x hx
    have hax : |x| ≤ R := abs_le.mpr ⟨le_of_lt hx.1, hx.2⟩
    have h_lx_le : |ℓn n + x| ≤ β n := by
      dsimp only [β]
      calc |ℓn n + x| ≤ |ℓn n| + |x| := abs_add_le _ _
        _ ≤ (|ℓ| + 1) + R := add_le_add hℓn_bd hax
        _ = R + |ℓ| + 1 := by ring
    -- MVT on F_n between j_n and j_n + (ℓn + x)
    have hmvt : ∃ b : ℝ, |b| ≤ β n ∧
        F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n) =
          (ℓn n + x) * deriv (F_n P n) (j_n P ε n + b) := by
      rw [show j_n P ε n + ℓn n + x = j_n P ε n + (ℓn n + x) by ring]
      rcases lt_trichotomy (ℓn n + x) 0 with hlt | heq | hgt
      · have hpos_l : 0 < j_n P ε n + (ℓn n + x) := by linarith [(abs_le.mp h_lx_le).1]
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (F_n P n) (deriv (F_n P n))
          (by linarith : j_n P ε n + (ℓn n + x) < j_n P ε n)
          (fun t ht => (hasDerivAt_F_n sph (P := P) hn4 (lt_of_lt_of_le hpos_l ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hasDerivAt_F_n sph (P := P) hn4 (lt_trans hpos_l ht.1)).differentiableAt.hasDerivAt)
        refine ⟨ξ - j_n P ε n, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, (abs_le.mp h_lx_le).1, hβ_nn n]
        · rw [show j_n P ε n + (ξ - j_n P ε n) = ξ by ring]
          have hsub : j_n P ε n - (j_n P ε n + (ℓn n + x)) = -(ℓn n + x) := by ring
          rw [hsub] at hslope
          have := (eq_div_iff (by linarith : -(ℓn n + x) ≠ 0)).mp hslope
          linarith
      · exact ⟨0, by simp [hβ_nn n], by rw [heq]; simp⟩
      · have hj_gt0 : 0 < j_n P ε n := (F_n_j_n sph (P := P) hn4 hε.1 hε.2).1
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (F_n P n) (deriv (F_n P n))
          (by linarith : j_n P ε n < j_n P ε n + (ℓn n + x))
          (fun t ht => (hasDerivAt_F_n sph (P := P) hn4 (lt_of_lt_of_le hj_gt0 ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hasDerivAt_F_n sph (P := P) hn4 (lt_trans hj_gt0 ht.1)).differentiableAt.hasDerivAt)
        refine ⟨ξ - j_n P ε n, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, (abs_le.mp h_lx_le).2, hβ_nn n]
        · rw [show j_n P ε n + (ξ - j_n P ε n) = ξ by ring]
          rw [add_sub_cancel_left] at hslope
          have := (eq_div_iff hgt.ne').mp hslope
          linarith
    obtain ⟨b, hb, hFn_eq⟩ := hmvt
    rw [hFn_eq,
      show Real.sqrt (n : ℝ) * ((ℓn n + x) * deriv (F_n P n) (j_n P ε n + b)) - kappa P ε * (ℓn n + x) =
        (Real.sqrt (n : ℝ) * deriv (F_n P n) (j_n P ε n + b) - kappa P ε) * (ℓn n + x) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (hdn b hb) (abs_nonneg _)
  -- Split integral of |diff| over ℝ = Iic (-R) ∪ Ioc (-R) R ∪ Ioi R
  set g_diff : ℝ → ℝ := fun x =>
    (Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)) -
      kappa P ε * (ℓn n + x)) * pA (M n) x
  have hg_int : Integrable g_diff volume := by
    have heq : g_diff = fun x =>
        (Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n))) * pA (M n) x -
          kappa P ε * (ℓn n + x) * pA (M n) x := funext fun x => by dsimp only [g_diff]; ring
    rw [heq]; exact h_diff_int.sub h_lin_int
  have h_int_eq : Real.sqrt (n : ℝ) * (bar_e P n (M n) - ε) - kappa P ε * (ℓn n + ∫ x, x * pA (M n) x) =
      ∫ x, g_diff x := by
    rw [h_bar_diff, ← h_lin_val, ← integral_sub h_diff_int h_lin_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [g_diff]; ring)
  have h_abs_int_le : |∫ x, g_diff x| ≤ η / 2 := by
    have h1 : |∫ x, g_diff x| ≤ ∫ x, |g_diff x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g_diff
    have hsplit : ∫ x, |g_diff x| =
        (∫ x in Iic (-R), |g_diff x|) + (∫ x in Ioc (-R) R, |g_diff x|) + (∫ x in Ioi R, |g_diff x|) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := R),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int.abs.integrableOn hg_int.abs.integrableOn,
        ← Set.Iic_union_Ioc_eq_Iic (by linarith : -R ≤ R),
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hg_int.abs.integrableOn hg_int.abs.integrableOn]
    -- Middle part ≤ η / 4
    have h_mid : ∫ x in Ioc (-R) R, |g_diff x| ≤ η / 4 := by
      have hint_rhs : Integrable (fun x : ℝ => (η / (4 * M_abs)) * ((|ℓ| + 1) * pA (M n) x + |x| * pA (M n) x)) volume :=
        (((integrable_pA hM2).const_mul _).add (integrable_abs_mul_pA hM2).1).const_mul _
      calc
        ∫ x in Ioc (-R) R, |g_diff x|
          ≤ ∫ x in Ioc (-R) R, (η / (4 * M_abs)) * ((|ℓ| + 1) * pA (M n) x + |x| * pA (M n) x) := by
              refine setIntegral_mono_on hg_int.abs.integrableOn hint_rhs.integrableOn measurableSet_Ioc fun x hx => ?_
              dsimp only [g_diff]
              rw [abs_mul, abs_of_nonneg (pA_nonneg hM2 x)]
              calc
                |Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)) -
                    kappa P ε * (ℓn n + x)| * pA (M n) x
                  ≤ (η / (4 * M_abs)) * |ℓn n + x| * pA (M n) x :=
                      mul_le_mul_of_nonneg_right (h_pt_mid x hx) (pA_nonneg hM2 x)
                _ ≤ (η / (4 * M_abs)) * ((|ℓ| + 1) + |x|) * pA (M n) x := by
                      have h1 : |ℓn n + x| ≤ (|ℓ| + 1) + |x| := (abs_add_le _ _).trans (by linarith)
                      have := pA_nonneg hM2 x
                      gcongr
                _ = (η / (4 * M_abs)) * ((|ℓ| + 1) * pA (M n) x + |x| * pA (M n) x) := by ring
        _ ≤ ∫ x, (η / (4 * M_abs)) * ((|ℓ| + 1) * pA (M n) x + |x| * pA (M n) x) :=
              setIntegral_le_integral hint_rhs (Filter.Eventually.of_forall fun x => by
                have := pA_nonneg hM2 x; positivity)
        _ = (η / (4 * M_abs)) * ((|ℓ| + 1) * (∫ x, pA (M n) x) + ∫ x, |x| * pA (M n) x) := by
              rw [integral_const_mul, integral_add ((integrable_pA hM2).const_mul _) (integrable_abs_mul_pA hM2).1,
                integral_const_mul]
        _ ≤ (η / (4 * M_abs)) * ((|ℓ| + 1) * 1 + 4) := by
              rw [integral_pA_eq_one hM2]
              gcongr
              exact (integrable_abs_mul_pA hM2).2
        _ = η / 4 := by
              have hM_eq : (|ℓ| + 1) * 1 + 4 = M_abs := by dsimp only [M_abs]; ring
              rw [hM_eq]; field_simp [hMabs_pos.ne']
    -- Outer parts ≤ η / 4
    have h_pt_out : ∀ x : ℝ, |g_diff x| ≤
        (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) * pA (M n) x + kappa P ε * (|x| * pA (M n) x) := by
      intro x
      dsimp only [g_diff]
      rw [abs_mul, abs_of_nonneg (pA_nonneg hM2 x)]
      have hbd1 : |F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hFn_bounds (j_n P ε n + ℓn n + x)).1,
          (hFn_bounds (j_n P ε n + ℓn n + x)).2, (hFn_bounds (j_n P ε n)).1, (hFn_bounds (j_n P ε n)).2]
      have h2 : |Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)) -
          kappa P ε * (ℓn n + x)| ≤
          Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1) + kappa P ε * |x| := by
        calc
          |Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)) -
              kappa P ε * (ℓn n + x)|
            ≤ |Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n))| +
              |kappa P ε * (ℓn n + x)| := abs_sub _ _
          _ = Real.sqrt (n : ℝ) * |F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)| +
              kappa P ε * |ℓn n + x| := by
              rw [abs_mul, abs_mul, abs_of_pos hsqn_pos, abs_of_pos hkappa_pos]
          _ ≤ Real.sqrt (n : ℝ) * 1 + kappa P ε * ((|ℓ| + 1) + |x|) := by
              have : |ℓn n + x| ≤ (|ℓ| + 1) + |x| := (abs_add_le _ _).trans (by linarith)
              gcongr
          _ = Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1) + kappa P ε * |x| := by ring
      calc
        |Real.sqrt (n : ℝ) * (F_n P n (j_n P ε n + ℓn n + x) - F_n P n (j_n P ε n)) -
            kappa P ε * (ℓn n + x)| * pA (M n) x
          ≤ (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1) + kappa P ε * |x|) * pA (M n) x :=
              mul_le_mul_of_nonneg_right h2 (pA_nonneg hM2 x)
        _ = (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) * pA (M n) x + kappa P ε * (|x| * pA (M n) x) := by ring
    have h_out : (∫ x in Iic (-R), |g_diff x|) + (∫ x in Ioi R, |g_diff x|) ≤ η / 4 := by
      have h_le_s : ∀ s : Set ℝ, MeasurableSet s →
          ∫ x in s, |g_diff x| ≤
            (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) * (∫ x in s, pA (M n) x) +
            kappa P ε * (∫ x in s, |x| * pA (M n) x) := by
        intro s hs
        have hdom_s : IntegrableOn (fun x => (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) * pA (M n) x +
            kappa P ε * (|x| * pA (M n) x)) s volume :=
          ((integrable_pA hM2).integrableOn.const_mul _).add ((integrable_abs_mul_pA hM2).1.integrableOn.const_mul _)
        calc
          ∫ x in s, |g_diff x|
            ≤ ∫ x in s, ((Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) * pA (M n) x +
                kappa P ε * (|x| * pA (M n) x)) :=
                setIntegral_mono_on hg_int.abs.integrableOn hdom_s hs fun x _ => h_pt_out x
          _ = (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) * (∫ x in s, pA (M n) x) +
              kappa P ε * (∫ x in s, |x| * pA (M n) x) := by
                rw [integral_add ((integrable_pA hM2).integrableOn.const_mul _)
                  ((integrable_abs_mul_pA hM2).1.integrableOn.const_mul _),
                  integral_const_mul, integral_const_mul]
      have h_l := h_le_s (Iic (-R)) measurableSet_Iic
      have h_r := h_le_s (Ioi R) measurableSet_Ioi
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
      have hcoef : Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1) ≤
          (kappa P ε * (|ℓ| + 1) + 1) * Real.sqrt (n : ℝ) := by
        have hnn : 0 ≤ kappa P ε * (|ℓ| + 1) := by positivity
        nlinarith [hsq_ge1, hnn]
      have hsum_p_nn : 0 ≤ (∫ x in Ioi R, pA (M n) x) + (∫ x in Iic (-R), pA (M n) x) :=
        add_nonneg (setIntegral_nonneg measurableSet_Ioi fun x _ => pA_nonneg hM2 x)
          (setIntegral_nonneg measurableSet_Iic fun x _ => pA_nonneg hM2 x)
      have hsum_a_nn : 0 ≤ (∫ x in Ioi R, |x| * pA (M n) x) + (∫ x in Iic (-R), |x| * pA (M n) x) :=
        add_nonneg (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (abs_nonneg _) (pA_nonneg hM2 x))
          (setIntegral_nonneg measurableSet_Iic fun x _ => mul_nonneg (abs_nonneg _) (pA_nonneg hM2 x))
      have h_t1 : (kappa P ε * (|ℓ| + 1) + 1) *
          (Real.sqrt (n : ℝ) * ((∫ x in Ioi R, pA (M n) x) + (∫ x in Iic (-R), pA (M n) x))) < η / 8 := by
        have hpos : 0 < kappa P ε * (|ℓ| + 1) + 1 := by positivity
        have := mul_lt_mul_of_pos_left htpk hpos
        have hcalc : (kappa P ε * (|ℓ| + 1) + 1) * (η / (8 * (kappa P ε * (|ℓ| + 1) + 1))) = η / 8 := by
          field_simp [hpos.ne']
        linarith
      have h_t2 : kappa P ε * ((∫ x in Ioi R, |x| * pA (M n) x) + (∫ x in Iic (-R), |x| * pA (M n) x)) < η / 8 := by
        have hpos : 0 < kappa P ε + 1 := by positivity
        have h1 : kappa P ε * ((∫ x in Ioi R, |x| * pA (M n) x) + (∫ x in Iic (-R), |x| * pA (M n) x)) ≤
            (kappa P ε + 1) * ((∫ x in Ioi R, |x| * pA (M n) x) + (∫ x in Iic (-R), |x| * pA (M n) x)) :=
          mul_le_mul_of_nonneg_right (by linarith) hsum_a_nn
        have h2 := mul_lt_mul_of_pos_left htak hpos
        have hcalc : (kappa P ε + 1) * (η / (8 * (kappa P ε + 1))) = η / 8 := by
          field_simp [hpos.ne']
        linarith
      have h_comb : (Real.sqrt (n : ℝ) + kappa P ε * (|ℓ| + 1)) *
          ((∫ x in Ioi R, pA (M n) x) + (∫ x in Iic (-R), pA (M n) x)) ≤
          (kappa P ε * (|ℓ| + 1) + 1) *
            (Real.sqrt (n : ℝ) * ((∫ x in Ioi R, pA (M n) x) + (∫ x in Iic (-R), pA (M n) x))) := by
        have := mul_le_mul_of_nonneg_right hcoef hsum_p_nn
        linarith
      linarith [h_l, h_r, h_comb, h_t1, h_t2]
    linarith [h1, hsplit, h_mid, h_out]
  -- Combine with |κ(ℓn + E[A_n]) - κ(ℓ + γ)| < η / 2
  rw [Real.dist_eq] at hℓnk hEAk ⊢
  have hℓn_err : |ℓn n - ℓ| < η / (4 * kappa P ε) := lt_of_lt_of_le hℓnk (min_le_right _ _)
  have h_lin_err : |kappa P ε * (ℓn n + ∫ x, x * pA (M n) x) -
      kappa P ε * (ℓ + Real.eulerMascheroniConstant)| < η / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hkappa_pos,
      show ℓn n + (∫ x, x * pA (M n) x) - (ℓ + Real.eulerMascheroniConstant) =
        (ℓn n - ℓ) + ((∫ x, x * pA (M n) x) - Real.eulerMascheroniConstant) by ring]
    have h1 : |(ℓn n - ℓ) + ((∫ x, x * pA (M n) x) - Real.eulerMascheroniConstant)| <
        η / (4 * kappa P ε) + η / (4 * kappa P ε) :=
      (abs_add_le _ _).trans_lt (add_lt_add hℓn_err hEAk)
    have h2 := mul_lt_mul_of_pos_left h1 hkappa_pos
    have hcalc : kappa P ε * (η / (4 * kappa P ε) + η / (4 * kappa P ε)) = η / 2 := by
      field_simp [hkappa_pos.ne']; ring
    linarith
  calc
    |Real.sqrt (n : ℝ) * (bar_e P n (M n) - ε) - kappa P ε * (ℓ + Real.eulerMascheroniConstant)|
      ≤ |Real.sqrt (n : ℝ) * (bar_e P n (M n) - ε) - kappa P ε * (ℓn n + ∫ x, x * pA (M n) x)| +
        |kappa P ε * (ℓn n + ∫ x, x * pA (M n) x) - kappa P ε * (ℓ + Real.eulerMascheroniConstant)| :=
          abs_sub_le _ _ _
    _ = |∫ x, g_diff x| +
        |kappa P ε * (ℓn n + ∫ x, x * pA (M n) x) - kappa P ε * (ℓ + Real.eulerMascheroniConstant)| := by
          rw [h_int_eq]
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt h_abs_int_le h_lin_err
    _ = η := by ring

/-- **Proposition 3 (second part, eventually form)**:
For every `δ > 0`, eventually `-γ - δ ≤ ln M_eq(n, ε, P) - j_n(P, ε)`. -/
theorem proposition3_achievability_eventually (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      -Real.eulerMascheroniConstant - δ ≤ Real.log (M_eq P ε n : ℝ) - j_n P ε n := by
  intro δ hδ
  set ℓ : ℝ := -Real.eulerMascheroniConstant - δ
  have hkappa_pos : 0 < kappa P ε := by
    unfold kappa; exact div_pos (phi_pos _) (Real.sqrt_pos.mpr (V_awgn_pos hP))
  have hlim_neg : kappa P ε * (ℓ + Real.eulerMascheroniConstant) < 0 := by
    dsimp only [ℓ]; nlinarith
  have h_rc := proposition3_random_coding_limit hF sph hP hε ℓ
  have h_ev_neg := h_rc.eventually (Iio_mem_nhds hlim_neg)
  filter_upwards [eventually_ge_atTop 4, h_ev_neg] with n hn hneg
  set M_n := Nat.ceil (Real.exp (j_n P ε n + ℓ))
  have hM_pos : 0 < M_n := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hbar_lt : bar_e P n M_n < ε := by
    have : bar_e P n M_n - ε < 0 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg (le_of_lt hsqn_pos) hge) hneg
    linarith
  obtain ⟨u, hu_s, hu_err⟩ := exists_random_code_proved sph hM_pos hP (by omega)
    (sph.random_code_mean hM_pos hP hn)
  have hhas : HasEqualPowerCodeAvg P ε n M_n := ⟨hM_pos, u, hu_s, hu_err.trans (le_of_lt hbar_lt)⟩
  have hbdd : BddAbove {M : ℕ | HasEqualPowerCodeAvg P ε n M} := by
    refine ⟨Nat.ceil (Real.exp (j_n P ε n)), fun M hM => ?_⟩
    have hlog := cone_bound_avg sph hP hn hε hM
    have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM.1
    have hle : (M : ℝ) ≤ Real.exp (j_n P ε n) := by
      rw [← Real.exp_log hM']; exact Real.exp_le_exp.mpr hlog
    exact_mod_cast (hle.trans (Nat.le_ceil _))
  have hM_le : M_n ≤ M_eq P ε n := le_csSup hbdd hhas
  have hlog_le : Real.log (M_n : ℝ) ≤ Real.log (M_eq P ε n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hM_pos) (by exact_mod_cast hM_le)
  have hceil_log : j_n P ε n + ℓ ≤ Real.log (M_n : ℝ) := by
    rw [← Real.log_exp (j_n P ε n + ℓ)]
    exact Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
  linarith

/-- **Proposition 3 (second part, real `liminf` form)**:
`-γ ≤ liminf_{n→∞} (ln M_eq(n, ε, P) - j_n(P, ε))`. -/
theorem proposition3_achievability (hF : FellerEdgeworthInput)
    (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    -Real.eulerMascheroniConstant ≤
      Filter.liminf (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n) atTop := by
  have h_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n) := by
    refine ⟨0, ?_⟩
    intro a ha
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hn4, hle⟩ := ((eventually_ge_atTop 4).and ha).exists
    have hcone := (M_eq_spec sph hP hn4 hε).2.2
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 : -Real.eulerMascheroniConstant - δ ≤
      Filter.liminf (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n) atTop :=
    Filter.le_liminf_of_le h_cobdd (proposition3_achievability_eventually hF sph hP hε δ hδ)
  linarith

/-- **Theorem 2 (real `limsup` form)**, combining Theorem 2 with Proposition 3's lower bound:
`limsup_{n→∞} (ln M_eq(n, ε, P) - j_n(P, ε)) ≤ -Δ[η]`. -/
theorem theorem2_converse_real (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {η : ℝ → ℝ} (hη : IsUncoveredProfile (c_star P) η) :
    Filter.limsup (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n) atTop ≤ -Delta_func η := by
  have h_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.log (M_eq P ε n : ℝ) - j_n P ε n) := by
    refine ⟨-Real.eulerMascheroniConstant - 1, ?_⟩
    intro a ha
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hlo, hhi⟩ := ((proposition3_achievability_eventually hF sph hP hε 1 one_pos).and ha).exists
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  exact Filter.limsup_le_of_le h_cobdd (theorem2_converse_eventually hF sph hP hε hη δ hδ)

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
