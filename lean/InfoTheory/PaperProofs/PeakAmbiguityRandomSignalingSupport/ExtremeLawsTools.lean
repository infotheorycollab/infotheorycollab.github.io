import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Comparison
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Extreme-Value Tools for Theorem 1 (`thm:main`) and Theorem 2 (`thm:free`)

This module provides the analytical and probabilistic building blocks for Theorems 1 and 2:
1. `integral_one_sub_pow_exp` (`∫_0^∞ (1 - (1 - e^{-u})^n) du = harmonic n`) and
   `gumbel_mean_eq_eulerMascheroni` (`∫_0^∞ (1 - exp(-exp(-x))) dx - ∫_0^∞ exp(-exp(x)) dx = γ_E`).
2. Reverse-shift pairing (`negShift`, `norm_ZField_negShift`), exceptional shift count (`≤ 3`),
   and `nonexcReps` cardinality bounds.
3. Exact product CDF of `T = max_{z ∈ G} |Z₁(B_z)|²` for any `G ⊆ nonexcReps kind N`
   (`prob_max_Z1_le`).
4. Gaussian union bound on the diagonal correction `D² = max_{z ∈ G} |R(B_z)|²`
   (`expect_max_RField_sq_le`) and `L¹` peak perturbation bound (`expect_abs_peak_diff_le`).
5. Aperiodic exceedance sum limit (`aperiodic_exceed_sum_tendsto`).
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Harmonic Integral and Euler–Mascheroni Identity -/

/-- For every `n : ℕ`, `∫ u in Set.Ioi 0, (1 - (1 - e^{-u})^n) = harmonic n`. -/
lemma integral_one_sub_pow_exp (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), (1 - (1 - Real.exp (-u)) ^ n) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    have hdiff : ∀ u : ℝ,
        1 - (1 - Real.exp (-u)) ^ (n + 1) =
          (1 - (1 - Real.exp (-u)) ^ n) + Real.exp (-u) * (1 - Real.exp (-u)) ^ n := by
      intro u; ring
    simp_rw [hdiff]
    have hint1 : IntegrableOn (fun u : ℝ => 1 - (1 - Real.exp (-u)) ^ n) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (n : ℝ) * Real.exp ((-1 : ℝ) * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
      have hcont : Continuous (fun u : ℝ => 1 - (1 - Real.exp (-u)) ^ n) :=
        continuous_const.sub ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he0 : 0 < Real.exp (-u) := Real.exp_pos _
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
      have hnn : 0 ≤ 1 - (1 - Real.exp (-u)) ^ n := by
        have h1 : (1 - Real.exp (-u)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, neg_one_mul]
      -- Bernoulli: 1 - (1 - x)^n ≤ n * x for x ∈ [0, 1]
      have hbern : 1 - (n : ℝ) * Real.exp (-u) ≤ (1 - Real.exp (-u)) ^ n := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -Real.exp (-u)) (by linarith) n
      linarith
    have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-u) * (1 - Real.exp (-u)) ^ n) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => Real.exp ((-1 : ℝ) * u)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have hcont : Continuous (fun u : ℝ => Real.exp (-u) * (1 - Real.exp (-u)) ^ n) :=
        (Real.continuous_exp.comp continuous_neg).mul
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he0 : 0 < Real.exp (-u) := Real.exp_pos _
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
      have hpow_nn : 0 ≤ (1 - Real.exp (-u)) ^ n := pow_nonneg (by linarith) n
      have hpow_le : (1 - Real.exp (-u)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he0.le hpow_nn), neg_one_mul]
      nlinarith
    rw [integral_add hint1 hint2, ih]
    -- Compute ∫_0^∞ e^{-u} (1 - e^{-u})^n du = 1 / (n + 1) via FTC on Ioi
    let F : ℝ → ℝ := fun u => (1 - Real.exp (-u)) ^ (n + 1) / ((n : ℝ) + 1)
    have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (Real.exp (-u) * (1 - Real.exp (-u)) ^ n) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
          have h := (Real.hasDerivAt_exp (-u)).comp u hneg
          simpa [Function.comp_def, mul_neg_one] using h
        simpa using hexp.const_sub (1 : ℝ)
      have h2 := (h1.pow (n + 1)).div_const ((n : ℝ) + 1)
      refine h2.congr_deriv ?_
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have hF_top : Tendsto F atTop (𝓝 (1 / ((n : ℝ) + 1))) := by
      have hexp0 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h1 : Tendsto (fun u : ℝ => (1 - Real.exp (-u)) ^ (n + 1)) atTop (𝓝 ((1 - 0) ^ (n + 1))) :=
        (tendsto_const_nhds.sub hexp0).pow (n + 1)
      simpa [F] using h1.div_const ((n : ℝ) + 1)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint2 hF_top
    have hF0 : F 0 = 0 := by simp [F]
    rw [hval, hF0, sub_zero, harmonic_succ]
    push_cast; ring

/-- Standard Gumbel mean identity:
`∫_{x > 0} (1 - exp(-exp(-x))) dx - ∫_{x > 0} exp(-exp(x)) dx = γ_E`. -/
lemma gumbel_mean_eq_eulerMascheroni :
    (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-Real.exp (-x)))) -
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.exp x)) =
      Real.eulerMascheroniConstant := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  -- Split ∫_0^∞ (1 - (1 - e^{-u})^n) du at u = log n for n ≥ 2
  let fR : ℕ → ℝ → ℝ := fun n x => 1 - (1 - Real.exp (-x) / (n : ℝ)) ^ n
  let fL : ℕ → ℝ → ℝ := fun n x =>
    if x < Real.log (n : ℝ) then (1 - Real.exp x / (n : ℝ)) ^ n else 0
  have hsplit_eq : ∀ n : ℕ, 2 ≤ n →
      (harmonic n : ℝ) - Real.log (n : ℝ) =
        (∫ x in Set.Ioi (0 : ℝ), fR n x) - (∫ x in Set.Ioi (0 : ℝ), fL n x) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [← integral_one_sub_pow_exp n]
    let g : ℝ → ℝ := fun u => 1 - (1 - Real.exp (-u)) ^ n
    have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (n : ℝ) * Real.exp ((-1 : ℝ) * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
      have hcont : Continuous g :=
        continuous_const.sub ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
      have hnn : 0 ≤ g u := by
        have : (1 - Real.exp (-u)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith [Real.exp_pos (-u)])
        dsimp [g]; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, neg_one_mul]
      have hbern : 1 - (n : ℝ) * Real.exp (-u) ≤ (1 - Real.exp (-u)) ^ n := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -Real.exp (-u)) (by linarith) n
      dsimp [g]; linarith
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.log (n : ℝ)) ∪ Set.Ioi (Real.log (n : ℝ)) :=
      (Set.Ioc_union_Ioi_eq_Ioi hlog_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (Real.log (n : ℝ))) (Set.Ioi (Real.log (n : ℝ))) :=
      Set.Ioc_disjoint_Ioi le_rfl
    have hsplit_g : ∫ u in Set.Ioi (0 : ℝ), g u =
        (∫ u in Set.Ioc (0 : ℝ) (Real.log (n : ℝ)), g u) +
        (∫ u in Set.Ioi (Real.log (n : ℝ)), g u) := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hlog_pos.le))]
    -- Right piece: ∫_{u > log n} g u = ∫_{x > 0} fR n x via u = x + log n
    have hR : ∫ u in Set.Ioi (Real.log (n : ℝ)), g u = ∫ x in Set.Ioi (0 : ℝ), fR n x := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self (Set.indicator (Set.Ioi (Real.log (n : ℝ))) g) (Real.log (n : ℝ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : 0 < x
      · have hx' : Real.log (n : ℝ) < x + Real.log (n : ℝ) := by linarith
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Set.indicator_of_mem (Set.mem_Ioi.mpr hx'), g, fR]
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (n : ℝ)), Real.exp_log hn_pos, div_eq_mul_inv]
      · have hx' : ¬ Real.log (n : ℝ) < x + Real.log (n : ℝ) := by linarith
        simp [Set.indicator_of_notMem, Set.mem_Ioi, hx, hx']
    -- Left piece: ∫_{0 < u ≤ log n} g u = log n - ∫_{x > 0} fL n x via u = log n - x
    have hL : ∫ u in Set.Ioc (0 : ℝ) (Real.log (n : ℝ)), g u =
        Real.log (n : ℝ) - ∫ x in Set.Ioi (0 : ℝ), fL n x := by
      have hsub1 : ∫ u in Set.Ioc (0 : ℝ) (Real.log (n : ℝ)), g u =
          Real.log (n : ℝ) - ∫ u in Set.Ioc (0 : ℝ) (Real.log (n : ℝ)), (1 - Real.exp (-u)) ^ n := by
        have hint_p : IntegrableOn (fun u : ℝ => (1 - Real.exp (-u)) ^ n)
            (Set.Ioc 0 (Real.log (n : ℝ))) volume :=
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hsub_eq := integral_sub ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hint_p
        simpa [g, setIntegral_const, Real.volume_real_Ioc_of_le hlog_pos.le] using hsub_eq
      rw [hsub1]
      congr 1
      -- ∫_{0}^{log n} (1 - e^{-u})^n du = ∫_{0}^{log n} (1 - e^x / n)^n dx = ∫_{x > 0} fL n x
      have hflip : ∫ u in Set.Ioc (0 : ℝ) (Real.log (n : ℝ)), (1 - Real.exp (-u)) ^ n =
          ∫ x in Set.Ioc (0 : ℝ) (Real.log (n : ℝ)), (1 - Real.exp x / (n : ℝ)) ^ n := by
        rw [← intervalIntegral.integral_of_le hlog_pos.le, ← intervalIntegral.integral_of_le hlog_pos.le]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 - Real.exp (-u)) ^ n)
          (Real.log (n : ℝ)) (a := (0 : ℝ)) (b := Real.log (n : ℝ))
        simp only [sub_self, sub_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [show -(Real.log (n : ℝ) - x) = x + -Real.log (n : ℝ) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]
      rw [hflip]
      have hunion2 : Set.Ioi (0 : ℝ) = Set.Ioo 0 (Real.log (n : ℝ)) ∪ Set.Ici (Real.log (n : ℝ)) :=
        (Set.Ioo_union_Ici_eq_Ioi hlog_pos).symm
      have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) (Real.log (n : ℝ))) (Set.Ici (Real.log (n : ℝ))) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge (Set.mem_Ici.mp hx2) hx1.2
      have hfL_Ioo : IntegrableOn (fL n) (Set.Ioo 0 (Real.log (n : ℝ))) volume := by
        have hcont : Continuous (fun x : ℝ => (1 - Real.exp x / (n : ℝ)) ^ n) :=
          (continuous_const.sub ((Real.continuous_exp).div_const _)).pow n
        have hint : IntegrableOn (fun x : ℝ => (1 - Real.exp x / (n : ℝ)) ^ n)
            (Set.Ioo 0 (Real.log (n : ℝ))) volume :=
          (hcont.continuousOn.integrableOn_Icc (μ := volume)).mono_set Set.Ioo_subset_Icc_self
        refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioo
        simp [fL, hx.2]
      have hfL_Ici : IntegrableOn (fL n) (Set.Ici (Real.log (n : ℝ))) volume := by
        refine (integrableOn_zero (μ := volume) (s := Set.Ici (Real.log (n : ℝ)))).congr_fun
          (fun x hx => ?_) measurableSet_Ici
        have hnot : ¬ x < Real.log (n : ℝ) := not_lt.mpr (Set.mem_Ici.mp hx)
        simp [fL, hnot]
      rw [hunion2, setIntegral_union hdisj2 measurableSet_Ici hfL_Ioo hfL_Ici]
      have hzero : ∫ x in Set.Ici (Real.log (n : ℝ)), fL n x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        have hnot : ¬ x < Real.log (n : ℝ) := not_lt.mpr (Set.mem_Ici.mp hx)
        simp [fL, hnot]
      rw [hzero, add_zero, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      simp [fL, hx.2]
    have hg_eq : (∫ u in Set.Ioi (0 : ℝ), (1 - (1 - Real.exp (-u)) ^ n)) = ∫ u in Set.Ioi (0 : ℝ), g u := rfl
    rw [hg_eq, hsplit_g, hR, hL]; ring
  -- DCT for fR → 1 - exp(-exp(-x)) and fL → exp(-exp(x))
  have hlim_pow : ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ => (1 - a / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-a))) := by
    intro a _
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-a)
  have hlimR : Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), fR n x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-Real.exp (-x))))) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) ?_
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0) ?_ ?_
    · intro n
      exact (continuous_const.sub ((continuous_const.sub
        ((Real.continuous_exp.comp continuous_neg).div_const _)).pow n)).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      by_cases hn0 : n = 0
      · subst hn0; simp [fR]; positivity
      · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        have he0 : 0 < Real.exp (-x) := Real.exp_pos _
        have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx])
        have hdiv_le1 : Real.exp (-x) / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hdiv_nn : 0 ≤ Real.exp (-x) / (n : ℝ) := by positivity
        have hnn : 0 ≤ fR n x := by
          dsimp [fR]
          have : (1 - Real.exp (-x) / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, neg_one_mul]
        have hbern : 1 - (n : ℝ) * (Real.exp (-x) / (n : ℝ)) ≤ (1 - Real.exp (-x) / (n : ℝ)) ^ n := by
          simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -(Real.exp (-x) / (n : ℝ))) (by linarith) n
        have hmul : (n : ℝ) * (Real.exp (-x) / (n : ℝ)) = Real.exp (-x) := mul_div_cancel₀ _ (by linarith)
        rw [hmul] at hbern
        dsimp [fR]; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact tendsto_const_nhds.sub (hlim_pow (Real.exp (-x)) (Real.exp_pos _).le)
  have hlimL : Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), fL n x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.exp x))) := by
    have hdom_int : IntegrableOn (fun x : ℝ => Real.exp (-Real.exp x)) (Set.Ioi 0) volume := by
      have hdom2 : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      refine hdom2.mono' (Real.continuous_exp.comp (Real.continuous_exp.neg)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul]
      exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp x])
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ => Real.exp (-Real.exp x)) ?_
        hdom_int ?_ ?_
    · intro n
      have hm1 : Measurable (fun x : ℝ => (1 - Real.exp x / (n : ℝ)) ^ n) :=
        ((continuous_const.sub (Real.continuous_exp.div_const _)).pow n).measurable
      exact (hm1.ite (measurableSet_Iio) measurable_const).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      dsimp [fL]
      split_ifs with hlt
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by
          by_contra hle; push Not at hle
          have hn0 : n = 0 := by
            have : (n : ℝ) ≤ 0 := hle
            have : (n : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg n)
            exact_mod_cast this
          subst hn0; simp at hlt
          have : 0 < x := by assumption
          linarith
        have hexp_le : Real.exp x ≤ (n : ℝ) := by
          have := (Real.exp_lt_exp.mpr hlt).le
          rwa [Real.exp_log hn_pos] at this
        have hdiv_le : Real.exp x / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hexp_le
        have hbase_nn : 0 ≤ 1 - Real.exp x / (n : ℝ) := by linarith
        rw [abs_of_nonneg (pow_nonneg hbase_nn n)]
        have h1 : 1 - Real.exp x / (n : ℝ) ≤ Real.exp (-(Real.exp x / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-(Real.exp x / (n : ℝ)))]
        calc (1 - Real.exp x / (n : ℝ)) ^ n
            ≤ (Real.exp (-(Real.exp x / (n : ℝ)))) ^ n := pow_le_pow_left₀ hbase_nn h1 n
          _ = Real.exp ((n : ℝ) * -(Real.exp x / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp (-Real.exp x) := by congr 1; field_simp [hn_pos.ne']
      · rw [abs_zero]; exact (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hev : ∀ᶠ n : ℕ in atTop, fL n x = (1 - Real.exp x / (n : ℝ)) ^ n := by
        have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        filter_upwards [hlog_top.eventually_gt_atTop x] with n hn
        simp [fL, hn]
      exact (hlim_pow (Real.exp x) (Real.exp_pos x).le).congr' (hev.mono fun _ h => h.symm)
  have hlim_sub : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 ((∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-Real.exp (-x)))) -
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.exp x)))) := by
    refine (hlimR.sub hlimL).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (hsplit_eq n hn).symm
  exact tendsto_nhds_unique hlim_sub h1

/-! ### 2. Reverse-Shift Pairing and Exceptional Shifts -/

/-- Exceptional shifts `z ∈ searchShifts kind N` with `2 z = 0` in `ℤ_N²`. -/
def excShifts (kind : SearchKind) {N : ℕ} (_hN : 0 < N) : Finset (Fin N × Fin N) :=
  match kind with
  | .aperiodicRanging => ∅
  | .periodicRanging => (searchShifts .periodicRanging N).filter fun z => negShift N z = z
  | .jointPeriodic => (searchShifts .jointPeriodic N).filter fun z => negShift N z = z

lemma card_excShifts_le_three (kind : SearchKind) {N : ℕ} (hN : 0 < N) :
    (excShifts kind hN).card ≤ 3 := by
  cases kind with
  | aperiodicRanging => simp [excShifts]
  | periodicRanging =>
    have hsub : excShifts .periodicRanging hN ⊆
        {(⟨N / 2, Nat.div_lt_self hN (by norm_num)⟩, ⟨0, hN⟩)} := by
      intro z hz
      simp only [excShifts, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨⟨hk0, hl0⟩, hneg⟩
      simp only [Finset.mem_singleton]
      have h1 : (N - z.1.val) % N = z.1.val := congrArg (fun p => p.1.val) hneg
      have hlt2 := z.1.isLt
      have hlt : N - z.1.val < N := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hl0)
    exact (Finset.card_le_card hsub).trans (by simp)
  | jointPeriodic =>
    let half : Fin N := ⟨N / 2, Nat.div_lt_self hN (by norm_num)⟩
    let zero : Fin N := ⟨0, hN⟩
    have hsub : excShifts .jointPeriodic hN ⊆ {(half, zero), (zero, half), (half, half)} := by
      intro z hz
      simp only [excShifts, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨h12, hneg⟩
      have h1 : (N - z.1.val) % N = z.1.val := congrArg (fun p => p.1.val) hneg
      have h2 : (N - z.2.val) % N = z.2.val := congrArg (fun p => p.2.val) hneg
      have hk : z.1.val = 0 ∨ z.1.val = N / 2 := by
        by_cases h0 : z.1.val = 0
        · exact Or.inl h0
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; exact Or.inr (by omega)
      have hl : z.2.val = 0 ∨ z.2.val = N / 2 := by
        by_cases h0 : z.2.val = 0
        · exact Or.inl h0
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; exact Or.inr (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hk with hk0 | hkh <;> rcases hl with hl0 | hlh
      · exact absurd (Or.elim h12 (fun h => h hk0) (fun h => h hl0)) id
      · exact Or.inr (Or.inl (Prod.ext (Fin.ext hk0) (Fin.ext hlh)))
      · exact Or.inl (Prod.ext (Fin.ext hkh) (Fin.ext hl0))
      · exact Or.inr (Or.inr (Prod.ext (Fin.ext hkh) (Fin.ext hlh)))
    calc (excShifts .jointPeriodic hN).card
        ≤ ({(half, zero), (zero, half), (half, half)} : Finset (Fin N × Fin N)).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          have h2 : ({(zero, half), (half, half)} : Finset (Fin N × Fin N)).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega

/-- `negShift N` is an involution on `Fin N × Fin N`. -/
lemma negShift_negShift (N : ℕ) (z : Fin N × Fin N) : negShift N (negShift N z) = z := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · simp only [negShift]
    by_cases h0 : z.1.val = 0
    · simp [h0]
    · have hlt := z.1.isLt
      have h1 : (N - z.1.val) % N = N - z.1.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show N - (N - z.1.val) = z.1.val by omega, Nat.mod_eq_of_lt hlt]
  · simp only [negShift]
    by_cases h0 : z.2.val = 0
    · simp [h0]
    · have hlt := z.2.isLt
      have h1 : (N - z.2.val) % N = N - z.2.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show N - (N - z.2.val) = z.2.val by omega, Nat.mod_eq_of_lt hlt]

/-- `ZField v N Bᴴ ω = star (ZField v N B ω)`. -/
lemma ZField_conjTranspose (v : ℝ) {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) :
    ZField v N Bᴴ ω = star (ZField v N B ω) := by
  have hgH : (gOffMatrix N ω)ᴴ = gOffMatrix N ω := by
    ext i j
    simp only [Matrix.conjTranspose_apply, gOffMatrix, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, not_lt.mpr hij.le, hij.ne', ↓reduceIte, Complex.star_def, map_div₀,
        map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    · simp
    · simp only [hji, not_lt.mpr hji.le, hji.ne', ↓reduceIte, Complex.star_def, map_div₀,
        map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  unfold ZField
  rw [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1; congr 1
  · have htr : Matrix.trace (gOffMatrix N ω * Bᴴ) = star (Matrix.trace (gOffMatrix N ω * B)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hgH, Matrix.trace_mul_comm]
    simpa [Complex.star_def] using htr
  · rw [map_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.star_def]

/-- For periodic searches, `‖Z(B_{-z})‖ = ‖Z(B_z)‖` pointwise. -/
lemma norm_ZField_negShift {v : ℝ} {N : ℕ} (hN : 0 < N) (kind : SearchKind)
    (hper : kind = .periodicRanging ∨ kind = .jointPeriodic)
    (U : Matrix (Fin N) (Fin N) ℂ) (z : Fin N × Fin N) (ω : GaussOmega N) :
    ‖ZField v N (modShiftMat kind N U (negShift N z)) ω‖ =
      ‖ZField v N (modShiftMat kind N U z) ω‖ := by
  let phase : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (z.1.val : ℂ) / (N : ℂ))
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp [phase]
    rw [show -2 * Real.pi * Complex.I * (z.2.val : ℂ) * (z.1.val : ℂ) / (N : ℂ) =
      ((-2 * Real.pi * (z.2.val : ℝ) * (z.1.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hshift_eq : shiftMat kind N (negShift N z) = phase • (shiftMat kind N z)ᴴ := by
    have hcyc : cyclicShiftMat N (negShift N z).1 (negShift N z).2 =
        phase • (cyclicShiftMat N z.1 z.2)ᴴ := by
      ext i j
      simp only [cyclicShiftMat, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        smul_eq_mul, negShift]
      have hcond : (i.val + (N - z.1.val) % N) % N = j.val ↔ (j.val + z.1.val) % N = i.val := by
        rw [Nat.add_mod_mod]
        constructor
        · intro h
          rw [← h, Nat.mod_add_mod, show i.val + (N - z.1.val) + z.1.val = i.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · intro h
          rw [← h, Nat.mod_add_mod, show j.val + z.1.val + (N - z.1.val) = j.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      by_cases hij : (j.val + z.1.val) % N = i.val
      · have hij' : (i.val + (N - z.1.val) % N) % N = j.val := hcond.mpr hij
        simp only [hij, hij', ↓reduceIte, Complex.star_def, ← Complex.exp_conj]
        have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (i.val : ℂ) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (z.2.val : ℂ) * (i.val : ℂ) / (N : ℂ) := by
          simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast]
          ring
        rw [hconj, ← Complex.exp_add]
        rw [Complex.exp_eq_exp_iff_exists_int]
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hz2 := z.2.isLt; have hjlt := j.isLt; have hz1 := z.1.isLt
        by_cases hl0 : z.2.val = 0
        · refine ⟨0, ?_⟩
          simp [hl0, phase]
        · have hl_mod : (N - z.2.val) % N = N - z.2.val := Nat.mod_eq_of_lt (by omega)
          have hlC : (((N - z.2.val) % N : ℕ) : ℂ) = (N : ℂ) - (z.2.val : ℂ) := by
            rw [hl_mod, Nat.cast_sub (by omega)]
          by_cases hlt : j.val + z.1.val < N
          · have hij_eq : j.val + z.1.val = i.val := by rwa [Nat.mod_eq_of_lt hlt] at hij
            have hjC : (j.val : ℂ) = (i.val : ℂ) - (z.1.val : ℂ) := by
              have h1 : (j.val : ℂ) + (z.1.val : ℂ) = (i.val : ℂ) := by exact_mod_cast hij_eq
              linear_combination h1
            refine ⟨-(j.val : ℤ), ?_⟩
            rw [hlC, Int.cast_neg, Int.cast_natCast, hjC]
            field_simp [hNne]; ring
          · have hij_eq : j.val + z.1.val - N = i.val := by
              have hsub : (j.val + z.1.val) % N = j.val + z.1.val - N := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            have hjC : (j.val : ℂ) = (i.val : ℂ) - (z.1.val : ℂ) + (N : ℂ) := by
              have h1 : (j.val : ℂ) + (z.1.val : ℂ) = (i.val : ℂ) + (N : ℂ) := by
                exact_mod_cast (show j.val + z.1.val = i.val + N by omega)
              linear_combination h1
            refine ⟨-(j.val : ℤ) + (z.2.val : ℤ), ?_⟩
            rw [hlC, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, hjC]
            field_simp [hNne]; ring
      · have hij' : (i.val + (N - z.1.val) % N) % N ≠ j.val := fun h => hij (hcond.mp h)
        simp only [hij, hij', ↓reduceIte, star_zero, mul_zero]
    rcases hper with rfl | rfl <;> exact hcyc
  have hmod_eq : modShiftMat kind N U (negShift N z) = phase • (modShiftMat kind N U z)ᴴ := by
    unfold modShiftMat
    rw [hshift_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hmod_eq]
  have hZ_smul : ZField v N (phase • (modShiftMat kind N U z)ᴴ) ω =
      phase * ZField v N (modShiftMat kind N U z)ᴴ ω := by
    unfold ZField
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hdiag : ∑ i : Fin N, (ω (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) *
        (phase • (modShiftMat kind N U z)ᴴ) i i =
        phase * ∑ i : Fin N, (ω (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) *
          (modShiftMat kind N U z)ᴴ i i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Matrix.smul_apply]; ring
    rw [hdiag]; ring
  rw [hZ_smul, norm_mul, hphase_norm, one_mul, ZField_conjTranspose, norm_star]

/-- Every non-exceptional shift in `searchShifts kind N` is either in `nonexcReps kind N`
or its `negShift` is in `nonexcReps kind N`. -/
lemma mem_nonexcReps_or_negShift {N : ℕ} (hN : 0 < N) (kind : SearchKind)
    {z : Fin N × Fin N} (hz : z ∈ searchShifts kind N) (hnot : z ∉ excShifts kind hN) :
    z ∈ nonexcReps kind N ∨ negShift N z ∈ nonexcReps kind N := by
  cases kind with
  | aperiodicRanging => exact Or.inl hz
  | periodicRanging =>
    have ⟨hk0, hl0⟩ := (Finset.mem_filter.mp hz).2
    have hne : negShift N z ≠ z := fun heq => hnot (Finset.mem_filter.mpr ⟨hz, heq⟩)
    have hval : (N - z.1.val) % N = N - z.1.val := Nat.mod_eq_of_lt (by omega)
    have h2ne : 2 * z.1.val ≠ N := by
      intro h2; apply hne
      exact Prod.ext (Fin.ext (by dsimp [negShift]; rw [hval]; omega))
        (Fin.ext (by dsimp [negShift]; simp [hl0]))
    by_cases hlt : 2 * z.1.val < N
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hlt⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩)
      · dsimp [negShift]; rw [hval]; omega
      · dsimp [negShift]; simp [hl0]
      · dsimp [negShift]; rw [hval]; omega
  | jointPeriodic =>
    have h12 := (Finset.mem_filter.mp hz).2
    have hne : negShift N z ≠ z := fun heq => hnot (Finset.mem_filter.mpr ⟨hz, heq⟩)
    let k' := (N - z.1.val) % N
    let l' := (N - z.2.val) % N
    have hneg_inv : negShift N (negShift N z) = z := negShift_negShift N z
    have hneg_mem : negShift N z ∈ searchShifts .jointPeriodic N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h12 with hk0 | hl0
      · left; dsimp [negShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · right; dsimp [negShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rcases lt_trichotomy z.1.val k' with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, Or.inl hlt⟩)
    · rcases lt_trichotomy z.2.val l' with hlt2 | heq2 | hgt2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hz, Or.inr ⟨heq, hlt2⟩⟩)
      · exact absurd (Prod.ext (Fin.ext heq.symm) (Fin.ext heq2.symm)) hne
      · refine Or.inr (Finset.mem_filter.mpr ⟨hneg_mem, Or.inr ⟨?_, ?_⟩⟩)
        · have h1 := congrArg (fun p => p.1.val) hneg_inv; dsimp [negShift] at h1 ⊢; omega
        · have h2 := congrArg (fun p => p.2.val) hneg_inv; dsimp [negShift] at h2 ⊢; omega
    · refine Or.inr (Finset.mem_filter.mpr ⟨hneg_mem, Or.inl ?_⟩)
      have h1 := congrArg (fun p => p.1.val) hneg_inv; dsimp [negShift] at h1 ⊢; omega

/-- Cardinality bounds on `nonexcReps kind N`. -/
lemma card_nonexcReps_periodic {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) / 2 - 1 ≤ ((nonexcReps .periodicRanging N).card : ℝ) ∧
      ((nonexcReps .periodicRanging N).card : ℝ) ≤ (N : ℝ) / 2 := by
  have hNpos : 0 < N := by omega
  have hcard : (nonexcReps .periodicRanging N).card = (N - 1) / 2 := by
    have heq : nonexcReps .periodicRanging N =
        (Finset.Ico 1 ((N + 1) / 2)).attach.image
          (fun k => (⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 (by omega)⟩, ⟨0, hNpos⟩)) := by
      ext ⟨k, l⟩
      simp only [nonexcReps, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hk0, hl0⟩, h2k⟩
        exact ⟨k.val, ⟨by omega, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext hl0.symm)⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, hmk⟩
        have hk : k.val = m := congrArg (fun p => p.1.val) hmk.symm
        have hl : l.val = 0 := congrArg (fun p => p.2.val) hmk.symm
        exact ⟨⟨by omega, hl⟩, by omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      simpa using congrArg (fun p => p.1.val) h)), Finset.card_attach, Nat.card_Ico]
    omega
  rw [hcard]
  have h1 : 2 * ((N - 1) / 2) ≤ N := by omega
  have h2 : N - 2 ≤ 2 * ((N - 1) / 2) := by omega
  constructor
  · have : (N : ℝ) - 2 ≤ 2 * (((N - 1) / 2 : ℕ) : ℝ) := by
      have : (N - 2 : ℕ) ≤ 2 * ((N - 1) / 2) := h2
      have hcast : ((N - 2 : ℕ) : ℝ) ≤ (2 * ((N - 1) / 2) : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub hN] at hcast; push_cast at hcast; linarith
    linarith
  · have : 2 * (((N - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith

lemma card_nonexcReps_joint {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 2 - 2 ≤ ((nonexcReps .jointPeriodic N).card : ℝ) ∧
      ((nonexcReps .jointPeriodic N).card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
  have hNpos : 0 < N := by omega
  let A := nonexcReps .jointPeriodic N
  let B := A.image (negShift N)
  let E := excShifts .jointPeriodic hNpos
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hzB
    have hneg_inv : negShift N (negShift N w) = w := negShift_negShift N w
    have h1 := (Finset.mem_filter.mp hwA).2
    have h2 := (Finset.mem_filter.mp hzA).2
    have hk1 := congrArg (fun p => p.1.val) hneg_inv
    have hl1 := congrArg (fun p => p.2.val) hneg_inv
    dsimp [negShift] at h1 h2 hk1 hl1
    omega
  have hdisjAE : Disjoint A E := by
    rw [Finset.disjoint_left]; intro z hzA hzE
    have h1 := (Finset.mem_filter.mp hzA).2
    have h2 := (Finset.mem_filter.mp hzE).2
    have hk := congrArg (fun p => p.1.val) h2
    have hl := congrArg (fun p => p.2.val) h2
    dsimp [negShift] at h1 hk hl; omega
  have hdisjBE : Disjoint B E := by
    rw [Finset.disjoint_left]; intro z hzB hzE
    obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hzB
    have h2 := (Finset.mem_filter.mp hzE).2
    have hneg_inv : negShift N (negShift N w) = w := negShift_negShift N w
    have hweq : negShift N w = w := by rw [hneg_inv] at h2; exact h2.symm
    have h1 := (Finset.mem_filter.mp hwA).2
    have hk := congrArg (fun p => p.1.val) hweq
    have hl := congrArg (fun p => p.2.val) hweq
    dsimp [negShift] at h1 hk hl; omega
  have hinj : Function.Injective (negShift N) := fun a b hab => by
    rw [← negShift_negShift N a, ← negShift_negShift N b, hab]
  have hcardB : B.card = A.card := Finset.card_image_of_injective A hinj
  have hunion : A ∪ B ∪ E = searchShifts .jointPeriodic N := by
    ext z; simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        have h12 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases h12 with hk0 | hl0
        · left; dsimp [negShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; dsimp [negShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · exact (Finset.mem_filter.mp h).1
    · intro hz
      by_cases hE : z ∈ E
      · exact Or.inr hE
      · rcases mem_nonexcReps_or_negShift hNpos .jointPeriodic hz hE with hA | hneg
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨negShift N z, hneg, negShift_negShift N z⟩))
  have hS_card : (searchShifts .jointPeriodic N).card = N * N - 1 := by
    have hcomp : searchShifts .jointPeriodic N = Finset.univ.erase (⟨0, hNpos⟩, ⟨0, hNpos⟩) := by
      ext ⟨k, l⟩
      simp only [searchShifts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ne_eq, Prod.mk.injEq, Fin.ext_iff]
      tauto
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
  have hsum_card : 2 * A.card + E.card = N * N - 1 := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAE, hdisjBE⟩)
    rw [Finset.card_union_of_disjoint hdisjAB, hcardB, hunion, hS_card] at h1
    omega
  have hE_le : E.card ≤ 3 := card_excShifts_le_three .jointPeriodic hNpos
  have h1 : (N * N - 4 : ℕ) ≤ 2 * A.card := by omega
  have h2 : 2 * A.card ≤ N * N := by omega
  have hN2 : 4 ≤ N * N := by nlinarith
  constructor
  · have hcast : ((N * N - 4 : ℕ) : ℝ) ≤ (2 * A.card : ℕ) := by exact_mod_cast h1
    rw [Nat.cast_sub hN2] at hcast; push_cast at hcast; nlinarith
  · have hcast : ((2 * A.card : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hcast
    dsimp only [A] at hcast
    have hsq : (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := sq (N : ℝ)
    linarith

/-! ### 3. Exact Product CDF of Independent Field `Z₁` -/

/-- Exact product CDF for `max_{z ∈ G} ‖Z₁(B_z)‖²` on any `G ⊆ nonexcReps kind N`. -/
lemma prob_max_Z1_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {G : Finset (Fin N × Fin N)} (hG : G ⊆ nonexcReps kind N) {u : ℝ} (hu : 0 ≤ u) :
    (gaussMeasure N).real
      {ω | G.fold max (0 : ℝ) (fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) ≤ u} =
      ∏ z ∈ G, (1 - Real.exp (-u / shiftWeight kind N z)) := by
  have ⟨hindep, hmarg, _⟩ := lemma2_structure_indep_and_tail hv0 hv1 hN kind hU
  -- Each z ∈ nonexcReps has w_z > 0
  have hw_pos : ∀ z ∈ nonexcReps kind N, 0 < shiftWeight kind N z := by
    intro z hz
    rw [shiftWeight_eq kind hN]
    cases kind with
    | periodicRanging => norm_num
    | jointPeriodic => norm_num
    | aperiodicRanging =>
      have hlt : (z.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr z.1.isLt
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have : (z.1.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hlt
      linarith
  -- For each z ∈ nonexcReps, ‖Z₁(B_z)‖² has exact CDF 1 - exp(-u / w_z)
  have hcdf_one : ∀ z ∈ nonexcReps kind N,
      (gaussMeasure N).real {ω | ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2 ≤ u} =
        1 - Real.exp (-u / shiftWeight kind N z) := by
    intro z hz
    have hw := hw_pos z hz
    let X : GaussOmega N → ℝ := fun ω => (Z1Field v N (modShiftMat kind N U z) ω).re
    let Y : GaussOmega N → ℝ := fun ω => (Z1Field v N (modShiftMat kind N U z) ω).im
    have hX_law := (hmarg z hz).1
    have hY_law := (hmarg z hz).2
    have hXY_ind : IndepFun X Y (gaussMeasure N) :=
      hindep.indepFun (i := (⟨z, hz⟩, true)) (j := (⟨z, hz⟩, false)) (by simp)
    have hX_meas : Measurable X := by
      dsimp [X]; simp_rw [Z1Field_re_eq_sum]
      exact Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
    have hY_meas : Measurable Y := by
      dsimp [Y]; simp_rw [Z1Field_im_eq_sum]
      exact Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
    let σ : ℝ := Real.sqrt (shiftWeight kind N z / 2)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    have hσ_sq : σ ^ 2 = shiftWeight kind N z / 2 := Real.sq_sqrt (by positivity)
    let X0 : GaussOmega N → ℝ := fun ω => X ω / σ
    let Y0 : GaussOmega N → ℝ := fun ω => Y ω / σ
    have hX0_law : Measure.map X0 (gaussMeasure N) = gaussianReal 0 1 := by
      have hm : Measurable (fun t : ℝ => σ⁻¹ * t) := measurable_const.mul measurable_id
      have hcomp : X0 = (fun t => σ⁻¹ * t) ∘ X := funext fun ω => by dsimp [X0]; ring
      rw [hcomp, ← Measure.map_map hm hX_meas, hX_law]
      have hgm := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := ⟨shiftWeight kind N z / 2, by positivity⟩) (c := σ⁻¹)
      rw [hgm]
      congr 1
      · simp
      · apply NNReal.eq
        change (σ⁻¹) ^ 2 * (shiftWeight kind N z / 2) = 1
        rw [inv_pow, hσ_sq]
        exact inv_mul_cancel₀ (by positivity)
    have hY0_law : Measure.map Y0 (gaussMeasure N) = gaussianReal 0 1 := by
      have hm : Measurable (fun t : ℝ => σ⁻¹ * t) := measurable_const.mul measurable_id
      have hcomp : Y0 = (fun t => σ⁻¹ * t) ∘ Y := funext fun ω => by dsimp [Y0]; ring
      rw [hcomp, ← Measure.map_map hm hY_meas, hY_law]
      have hgm := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := ⟨shiftWeight kind N z / 2, by positivity⟩) (c := σ⁻¹)
      rw [hgm]
      congr 1
      · simp
      · apply NNReal.eq
        change (σ⁻¹) ^ 2 * (shiftWeight kind N z / 2) = 1
        rw [inv_pow, hσ_sq]
        exact inv_mul_cancel₀ (by positivity)
    have hX0Y0_ind : IndepFun X0 Y0 (gaussMeasure N) :=
      hXY_ind.comp (measurable_id.div_const σ) (measurable_id.div_const σ)
    have hpair_law : Measure.map (fun ω => (X0 ω, Y0 ω)) (gaussMeasure N) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (hX_meas.div_const σ).aemeasurable
          (hY_meas.div_const σ).aemeasurable] at hX0Y0_ind
      rw [hX0Y0_ind, hX0_law, hY0_law]
    have htail : (gaussMeasure N).real
        {ω | (X0 ω ^ 2 + Y0 ω ^ 2) / 2 > u / shiftWeight kind N z} =
        Real.exp (-(u / shiftWeight kind N z)) := by
      have hms_p : MeasurableSet {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u / shiftWeight kind N z} :=
        measurableSet_lt measurable_const (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).div_const 2)
      have hmap_eq : (gaussMeasure N).real
          {ω | (X0 ω ^ 2 + Y0 ω ^ 2) / 2 > u / shiftWeight kind N z} =
          (Measure.map (fun ω => (X0 ω, Y0 ω)) (gaussMeasure N)).real
            {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u / shiftWeight kind N z} := by
        rw [Measure.real, Measure.real,
            Measure.map_apply ((hX_meas.div_const σ).prodMk (hY_meas.div_const σ)) hms_p]
        rfl
      rw [hmap_eq, hpair_law, prob_two_stdGauss_sq_gt (by positivity)]
    have hset_gt : {ω : GaussOmega N | ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2 > u} =
        {ω : GaussOmega N | (X0 ω ^ 2 + Y0 ω ^ 2) / 2 > u / shiftWeight kind N z} := by
      ext ω
      simp only [Set.mem_setOf_eq, X0, Y0, X, Y, div_pow, hσ_sq]
      rw [Complex.sq_norm, Complex.normSq_apply, ← add_div, div_div]
      have h1 : (Z1Field v N (modShiftMat kind N U z) ω).re * (Z1Field v N (modShiftMat kind N U z) ω).re +
          (Z1Field v N (modShiftMat kind N U z) ω).im * (Z1Field v N (modShiftMat kind N U z) ω).im =
          (Z1Field v N (modShiftMat kind N U z) ω).re ^ 2 + (Z1Field v N (modShiftMat kind N U z) ω).im ^ 2 := by ring
      have h2 : shiftWeight kind N z / 2 * 2 = shiftWeight kind N z := by ring
      rw [h1, h2, gt_iff_lt, gt_iff_lt, div_lt_div_iff_of_pos_right hw]
    have hcompl : {ω : GaussOmega N | ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2 ≤ u} =
        {ω : GaussOmega N | ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2 > u}ᶜ := by
      ext ω; simp
    have hms_gt : MeasurableSet {ω : GaussOmega N | ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2 > u} := by
      have hm : Measurable (fun ω : GaussOmega N => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) := by
        have hsq : (fun ω : GaussOmega N => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) =
            fun ω => X ω ^ 2 + Y ω ^ 2 := funext fun ω => by
          rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [X, Y]; ring
        rw [hsq]; exact (hX_meas.pow_const 2).add (hY_meas.pow_const 2)
      exact measurableSet_lt measurable_const hm
    rw [hcompl, probReal_compl_eq_one_sub hms_gt, hset_gt, htail, neg_div]
  -- Prove the product formula by induction on G using iIndepFun.indepFun_finset
  have hcoord_meas : ∀ p : {z // z ∈ nonexcReps kind N} × Bool,
      Measurable (fun ω : GaussOmega N =>
        if p.2 then (Z1Field v N (modShiftMat kind N U p.1.1) ω).re
        else (Z1Field v N (modShiftMat kind N U p.1.1) ω).im) := fun p => by
    cases p.2 with
    | true =>
      dsimp; simp_rw [Z1Field_re_eq_sum]
      exact Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
    | false =>
      dsimp; simp_rw [Z1Field_im_eq_sum]
      exact Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
  induction G using Finset.induction_on with
  | empty =>
    simp [hu]
  | insert a s ha ih =>
    have ha_mem : a ∈ nonexcReps kind N := hG (Finset.mem_insert_self a s)
    have hs_sub : s ⊆ nonexcReps kind N := fun z hz => hG (Finset.mem_insert_of_mem hz)
    let S : Finset ({z // z ∈ nonexcReps kind N} × Bool) := {(⟨a, ha_mem⟩, true), (⟨a, ha_mem⟩, false)}
    let T : Finset ({z // z ∈ nonexcReps kind N} × Bool) :=
      s.attach.biUnion fun w => {(⟨w.1, hs_sub w.2⟩, true), (⟨w.1, hs_sub w.2⟩, false)}
    have hdisjST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_attach, true_and] at hpS hpT
      obtain ⟨⟨w, hw⟩, hw_eq⟩ := hpT
      rcases hpS with rfl | rfl <;> rcases hw_eq with h | h <;>
        · have hwa : a = w := congrArg (fun x => x.1.1) h
          exact ha (hwa ▸ hw)
    have hind_ST := hindep.indepFun_finset S T hdisjST hcoord_meas
    let φ1 : (S → ℝ) → ℝ := fun f =>
      (f ⟨(⟨a, ha_mem⟩, true), by simp [S]⟩) ^ 2 + (f ⟨(⟨a, ha_mem⟩, false), by simp [S]⟩) ^ 2
    let φ2 : (T → ℝ) → ℝ := fun f =>
      s.attach.fold max (0 : ℝ) fun w =>
        (f ⟨(⟨w.1, hs_sub w.2⟩, true), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2 +
        (f ⟨(⟨w.1, hs_sub w.2⟩, false), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2
    have hφ1_meas : Measurable φ1 :=
      ((measurable_pi_apply (⟨(⟨a, ha_mem⟩, true), by simp [S]⟩ : S)).pow_const 2).add
        ((measurable_pi_apply (⟨(⟨a, ha_mem⟩, false), by simp [S]⟩ : S)).pow_const 2)
    have hφ2_meas : Measurable φ2 := by
      have hterm : ∀ w : {x // x ∈ s}, Measurable (fun f : T → ℝ =>
          (f ⟨(⟨w.1, hs_sub w.2⟩, true), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2 +
          (f ⟨(⟨w.1, hs_sub w.2⟩, false), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2) :=
        fun w => ((measurable_pi_apply (⟨(⟨w.1, hs_sub w.2⟩, true),
            Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩ : T)).pow_const 2).add
          ((measurable_pi_apply (⟨(⟨w.1, hs_sub w.2⟩, false),
            Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩ : T)).pow_const 2)
      have : ∀ t : Finset {x // x ∈ s}, Measurable (fun f : T → ℝ =>
          t.fold max (0 : ℝ) fun w =>
            (f ⟨(⟨w.1, hs_sub w.2⟩, true), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2 +
            (f ⟨(⟨w.1, hs_sub w.2⟩, false), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2) := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using measurable_const
        | insert b t' hb iht' =>
          have heq : (fun f : T → ℝ => (insert b t').fold max (0 : ℝ) fun w =>
              (f ⟨(⟨w.1, hs_sub w.2⟩, true), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2 +
              (f ⟨(⟨w.1, hs_sub w.2⟩, false), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2) =
              fun f => max ((f ⟨(⟨b.1, hs_sub b.2⟩, true), Finset.mem_biUnion.mpr ⟨b, Finset.mem_attach _ _, by simp⟩⟩) ^ 2 +
                (f ⟨(⟨b.1, hs_sub b.2⟩, false), Finset.mem_biUnion.mpr ⟨b, Finset.mem_attach _ _, by simp⟩⟩) ^ 2)
                (t'.fold max (0 : ℝ) fun w =>
                  (f ⟨(⟨w.1, hs_sub w.2⟩, true), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2 +
                  (f ⟨(⟨w.1, hs_sub w.2⟩, false), Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _, by simp⟩⟩) ^ 2) :=
            funext fun f => Finset.fold_insert hb
          rw [heq]; exact (hterm b).max iht'
      exact this s.attach
    have hind_val : IndepFun (fun ω => ‖Z1Field v N (modShiftMat kind N U a) ω‖ ^ 2)
        (fun ω => s.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) (gaussMeasure N) := by
      have hcomp := hind_ST.comp hφ1_meas hφ2_meas
      refine hcomp.congr (Filter.Eventually.of_forall fun ω => ?_) (Filter.Eventually.of_forall fun ω => ?_)
      · dsimp [φ1, Function.comp_def]
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      · dsimp [φ2, Function.comp_def]
        have hfold_att : ∀ ω, s.attach.fold max (0 : ℝ) (fun w => ‖Z1Field v N (modShiftMat kind N U w.1) ω‖ ^ 2) =
            s.fold max (0 : ℝ) (fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) := fun ω => by
          have hcomp : (fun w : {x // x ∈ s} => ‖Z1Field v N (modShiftMat kind N U w.1) ω‖ ^ 2) =
              (fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) ∘ Subtype.val := rfl
          rw [hcomp, ← Finset.fold_image (f := fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2)
              (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h), Finset.attach_image_val]
        rw [← hfold_att ω]
        congr 1; ext w
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hset_ins : {ω : GaussOmega N | (insert a s).fold max (0 : ℝ)
          (fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) ≤ u} =
        {ω | ‖Z1Field v N (modShiftMat kind N U a) ω‖ ^ 2 ≤ u} ∩
        {ω | s.fold max (0 : ℝ) (fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) ≤ u} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.fold_insert ha, max_le_iff]
    rw [hset_ins, Finset.prod_insert ha, ← ih hs_sub, ← hcdf_one a ha_mem]
    have hmul := hind_val.measure_inter_preimage_eq_mul (s := Set.Iic u) (t := Set.Iic u)
      measurableSet_Iic measurableSet_Iic
    have hmul_r : (gaussMeasure N).real
        ((fun ω => ‖Z1Field v N (modShiftMat kind N U a) ω‖ ^ 2) ⁻¹' Set.Iic u ∩
          (fun ω => s.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) ⁻¹' Set.Iic u) =
        (gaussMeasure N).real ((fun ω => ‖Z1Field v N (modShiftMat kind N U a) ω‖ ^ 2) ⁻¹' Set.Iic u) *
        (gaussMeasure N).real ((fun ω => s.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) ⁻¹' Set.Iic u) := by
      simp only [Measure.real, hmul, ENNReal.toReal_mul]
    simpa [Set.preimage, Set.mem_Iic] using hmul_r

/-! ### 4. Diagonal Correction Bound (`E[max_{z ∈ G} |R(B_z)|²]`) -/

/-- Gaussian tail bound for `‖R(B_z)‖²`: `P(|R(B_z)|² > t) ≤ 4 exp(-t / (4 δ))` when `d_z ≤ δ`. -/
lemma prob_RField_sq_gt_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (kind : SearchKind) (U : Matrix (Fin N) (Fin N) ℂ) (z : Fin N × Fin N)
    {δ t : ℝ} (hδ : 0 < δ) (hd : diagEnergy kind N U z ≤ δ) (ht : 0 ≤ t) :
    (gaussMeasure N).real {ω | ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2 > t} ≤
      4 * Real.exp (-t / (4 * δ)) := by
  let B := modShiftMat kind N U z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let aRe : GaussIdx N → ℝ := fun idx => match idx with
    | Sum.inr (Sum.inr (Sum.inr i)) => Real.sqrt (1 - v) * (B i i).re / Real.sqrt (N : ℝ)
    | _ => 0
  let aIm : GaussIdx N → ℝ := fun idx => match idx with
    | Sum.inr (Sum.inr (Sum.inr i)) => Real.sqrt (1 - v) * (B i i).im / Real.sqrt (N : ℝ)
    | _ => 0
  have hRe_eq : ∀ ω : GaussOmega N, (RField v N B ω).re = ∑ idx : GaussIdx N, aRe idx * ω idx := by
    intro ω
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [aRe, zero_mul, Finset.sum_const_zero, zero_add]
    unfold RField
    rw [Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]; ring
  have hIm_eq : ∀ ω : GaussOmega N, (RField v N B ω).im = ∑ idx : GaussIdx N, aIm idx * ω idx := by
    intro ω
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [aIm, zero_mul, Finset.sum_const_zero, zero_add]
    unfold RField
    rw [Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.im_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul]; ring
  have hvar_sum : (∑ idx : GaussIdx N, aRe idx ^ 2) + (∑ idx : GaussIdx N, aIm idx ^ 2) ≤ δ := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [aRe, aIm, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    have hsum_eq : ∑ i : Fin N, ((Real.sqrt (1 - v) * (B i i).re / Real.sqrt (N : ℝ)) ^ 2 +
        (Real.sqrt (1 - v) * (B i i).im / Real.sqrt (N : ℝ)) ^ 2) =
        (1 - v) * diagEnergy kind N U z := by
      unfold diagEnergy
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hNpos.le,
          Complex.sq_norm, Complex.normSq_apply]
      dsimp [B]; field_simp [hNpos.ne']
    rw [hsum_eq]
    have hd_nn : 0 ≤ diagEnergy kind N U z := by unfold diagEnergy; positivity
    calc (1 - v) * diagEnergy kind N U z ≤ 1 * diagEnergy kind N U z :=
          mul_le_mul_of_nonneg_right (by linarith) hd_nn
      _ = diagEnergy kind N U z := one_mul _
      _ ≤ δ := hd
  have hvarRe : ∑ idx : GaussIdx N, aRe idx ^ 2 ≤ δ := by
    have : 0 ≤ ∑ idx : GaussIdx N, aIm idx ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hvarIm : ∑ idx : GaussIdx N, aIm idx ^ 2 ≤ δ := by
    have : 0 ≤ ∑ idx : GaussIdx N, aRe idx ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- 1D Gaussian tail helper: for a linear functional ∑ c_i ω_i with ∑ c_i² ≤ δ, P(|∑ c_i ω_i| > r) ≤ 2 exp(-r²/(2δ))
  have hlin_tail : ∀ (c : GaussIdx N → ℝ), ∑ idx : GaussIdx N, c idx ^ 2 ≤ δ →
      ∀ r : ℝ, 0 ≤ r →
        (gaussMeasure N).real {ω | |∑ idx : GaussIdx N, c idx * ω idx| > r} ≤
          2 * Real.exp (-r ^ 2 / (2 * δ)) := by
    intro c hc r hr
    have hlaw := map_linearFunctional_stdGaussPi c
    let σsq : NNReal := ⟨∑ idx : GaussIdx N, c idx ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    have hmgf : ∀ s : ℝ, ∫ ω, Real.exp (s * ∑ idx : GaussIdx N, c idx * ω idx) ∂(gaussMeasure N) =
        Real.exp (s ^ 2 * (σsq : ℝ) / 2) := by
      intro s
      have hmeas_c : Measurable (fun ω : GaussOmega N => ∑ idx : GaussIdx N, c idx * ω idx) :=
        Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
      have hcomp := integral_map (μ := gaussMeasure N) (f := fun x : ℝ => Real.exp (s * x))
        hmeas_c.aemeasurable (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      have hlaw' : Measure.map (fun ω : GaussOmega N => ∑ idx : GaussIdx N, c idx * ω idx) (gaussMeasure N) =
          gaussianReal 0 σsq := hlaw
      rw [hlaw'] at hcomp
      rw [← hcomp]
      have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := σsq)) s
      simpa [mgf, mul_comm] using h
    have hone_side : ∀ (sgn : ℝ), |sgn| = 1 →
        (gaussMeasure N).real {ω | sgn * ∑ idx : GaussIdx N, c idx * ω idx > r} ≤
          Real.exp (-r ^ 2 / (2 * δ)) := by
      intro sgn hsgn
      let lam : ℝ := r / δ
      have hlam_nn : 0 ≤ lam := div_nonneg hr hδ.le
      have hmeas_f : Measurable (fun ω : GaussOmega N => Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx))) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx))))
      have hint_f : Integrable (fun ω : GaussOmega N => Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx)))
          (gaussMeasure N) := by
        have hmeas_c : Measurable (fun ω : GaussOmega N => ∑ idx : GaussIdx N, c idx * ω idx) :=
          Finset.measurable_sum Finset.univ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
        have h1 : Integrable (fun x : ℝ => Real.exp ((lam * sgn) * x)) (gaussianReal 0 σsq) :=
          integrable_exp_mul_gaussianReal (lam * sgn)
        rw [← hlaw] at h1
        have h2 := h1.comp_measurable hmeas_c
        refine h2.congr (Filter.Eventually.of_forall fun ω => by dsimp [Function.comp_def]; ring_nf)
      have hmarkov : Real.exp (lam * r) *
          (gaussMeasure N).real {ω | sgn * ∑ idx : GaussIdx N, c idx * ω idx > r} ≤
          ∫ ω, Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx)) ∂(gaussMeasure N) := by
        have hsub : {ω : GaussOmega N | sgn * ∑ idx : GaussIdx N, c idx * ω idx > r} ⊆
            {ω | Real.exp (lam * r) ≤ Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx))} := by
          intro ω hω
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hlam_nn)
        calc Real.exp (lam * r) * (gaussMeasure N).real {ω | sgn * ∑ idx : GaussIdx N, c idx * ω idx > r}
            ≤ Real.exp (lam * r) *
                (gaussMeasure N).real {ω | Real.exp (lam * r) ≤ Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx))} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
          _ ≤ ∫ ω, Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx)) ∂(gaussMeasure N) :=
              mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hint_f _
      have hint_eq : ∫ ω, Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx)) ∂(gaussMeasure N) =
          Real.exp ((lam * sgn) ^ 2 * (σsq : ℝ) / 2) := by
        have hrew : (fun ω : GaussOmega N => Real.exp (lam * (sgn * ∑ idx : GaussIdx N, c idx * ω idx))) =
            fun ω => Real.exp ((lam * sgn) * ∑ idx : GaussIdx N, c idx * ω idx) :=
          funext fun ω => by ring_nf
        rw [hrew, hmgf (lam * sgn)]
      rw [hint_eq] at hmarkov
      have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
      have hdiv := (le_div_iff₀' (Real.exp_pos (lam * r))).mpr hmarkov
      refine hdiv.trans ?_
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have hle_σ : (σsq : ℝ) ≤ δ := hc
      have hlam_sq : (lam * sgn) ^ 2 = lam ^ 2 := by rw [mul_pow, hsgn2, mul_one]
      rw [hlam_sq]
      calc lam ^ 2 * (σsq : ℝ) / 2 - lam * r
          ≤ lam ^ 2 * δ / 2 - lam * r := by gcongr
        _ = -r ^ 2 / (2 * δ) := by dsimp [lam]; field_simp [hδ.ne']; ring
    have hsub : {ω : GaussOmega N | |∑ idx : GaussIdx N, c idx * ω idx| > r} ⊆
        {ω | (1 : ℝ) * ∑ idx : GaussIdx N, c idx * ω idx > r} ∪
        {ω | (-1 : ℝ) * ∑ idx : GaussIdx N, c idx * ω idx > r} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_union, one_mul, neg_one_mul] at hω ⊢
      rcases lt_or_ge (∑ idx : GaussIdx N, c idx * ω idx) 0 with hneg | hnn
      · rw [abs_of_neg hneg] at hω; exact Or.inr hω
      · rw [abs_of_nonneg hnn] at hω; exact Or.inl hω
    calc (gaussMeasure N).real {ω | |∑ idx : GaussIdx N, c idx * ω idx| > r}
        ≤ (gaussMeasure N).real
            ({ω | (1 : ℝ) * ∑ idx : GaussIdx N, c idx * ω idx > r} ∪
             {ω | (-1 : ℝ) * ∑ idx : GaussIdx N, c idx * ω idx > r}) := measureReal_mono hsub
      _ ≤ (gaussMeasure N).real {ω | (1 : ℝ) * ∑ idx : GaussIdx N, c idx * ω idx > r} +
          (gaussMeasure N).real {ω | (-1 : ℝ) * ∑ idx : GaussIdx N, c idx * ω idx > r} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-r ^ 2 / (2 * δ)) + Real.exp (-r ^ 2 / (2 * δ)) :=
          add_le_add (hone_side 1 (by norm_num)) (hone_side (-1) (by norm_num))
      _ = 2 * Real.exp (-r ^ 2 / (2 * δ)) := by ring
  -- Union bound on |Re R| > √(t/2) or |Im R| > √(t/2)
  let r : ℝ := Real.sqrt (t / 2)
  have hsub : {ω : GaussOmega N | ‖RField v N B ω‖ ^ 2 > t} ⊆
      {ω | |∑ idx : GaussIdx N, aRe idx * ω idx| > r} ∪
      {ω | |∑ idx : GaussIdx N, aIm idx * ω idx| > r} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rw [← hRe_eq ω, ← hIm_eq ω]
    rw [Complex.sq_norm, Complex.normSq_apply] at hω
    have hor : (RField v N B ω).re ^ 2 > t / 2 ∨ (RField v N B ω).im ^ 2 > t / 2 := by
      by_contra hboth; push Not at hboth; nlinarith
    rcases hor with hre | him
    · left
      have habs : 0 < |(RField v N B ω).re| := abs_pos.mpr (sq_pos_iff.mp (lt_of_le_of_lt (by positivity) hre))
      exact (Real.sqrt_lt' habs).mpr (by simpa [sq_abs] using hre)
    · right
      have habs : 0 < |(RField v N B ω).im| := abs_pos.mpr (sq_pos_iff.mp (lt_of_le_of_lt (by positivity) him))
      exact (Real.sqrt_lt' habs).mpr (by simpa [sq_abs] using him)
  have hrsq : r ^ 2 = t / 2 := Real.sq_sqrt (by positivity)
  calc (gaussMeasure N).real {ω | ‖RField v N B ω‖ ^ 2 > t}
      ≤ (gaussMeasure N).real ({ω | |∑ idx, aRe idx * ω idx| > r} ∪ {ω | |∑ idx, aIm idx * ω idx| > r}) :=
        measureReal_mono hsub
    _ ≤ (gaussMeasure N).real {ω | |∑ idx, aRe idx * ω idx| > r} +
        (gaussMeasure N).real {ω | |∑ idx, aIm idx * ω idx| > r} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-r ^ 2 / (2 * δ)) + 2 * Real.exp (-r ^ 2 / (2 * δ)) :=
        add_le_add (hlin_tail aRe hvarRe r (Real.sqrt_nonneg _))
          (hlin_tail aIm hvarIm r (Real.sqrt_nonneg _))
    _ = 4 * Real.exp (-t / (4 * δ)) := by
        have heq : -r ^ 2 / (2 * δ) = -t / (4 * δ) := by rw [hrsq]; field_simp [hδ.ne']; ring
        rw [heq]; ring

/-- Expected squared maximum of the diagonal correction `R` over `G ⊆ searchShifts`:
`E[max_{z ∈ G} |R(B_z)|²] ≤ 4 δ (log(4 N² + 1) + 1)` whenever `d_z ≤ δ` on `G`. -/
lemma expect_max_RField_sq_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (kind : SearchKind) (U : Matrix (Fin N) (Fin N) ℂ)
    {G : Finset (Fin N × Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ z ∈ G, diagEnergy kind N U z ≤ δ) :
    let Dsq : GaussOmega N → ℝ := fun ω =>
      G.fold max (0 : ℝ) fun z => ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2
    Integrable Dsq (gaussMeasure N) ∧
      ∫ ω, Dsq ω ∂(gaussMeasure N) ≤ 4 * δ * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1) := by
  intro Dsq
  have hG_card : (G.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : G.card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ G
    have h2 : Fintype.card (Fin N × Fin N) = N * N := by simp
    exact_mod_cast (by rw [sq]; exact h1.trans_eq h2 : G.card ≤ N ^ 2)
  have htail : ∀ t : ℝ, 0 ≤ t →
      (gaussMeasure N).real {ω | Dsq ω > t} ≤ 4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ)) := by
    intro t ht
    have hsub : {ω : GaussOmega N | Dsq ω > t} ⊆
        ⋃ z ∈ G, {ω | ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2 > t} := by
      intro ω hω
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hno
      have hle : Dsq ω ≤ t := (Finset.fold_max_le t).mpr ⟨ht, hno⟩
      linarith [show t < Dsq ω from hω]
    have hbi : (gaussMeasure N).real
        (⋃ z ∈ G, {ω | ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2 > t}) ≤
        ∑ z ∈ G, (gaussMeasure N).real {ω | ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2 > t} := by
      simp_rw [Measure.real]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
        (measure_biUnion_finset_le _ _)
    calc (gaussMeasure N).real {ω | Dsq ω > t}
        ≤ (gaussMeasure N).real (⋃ z ∈ G, {ω | ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2 > t}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ z ∈ G, (gaussMeasure N).real {ω | ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2 > t} := hbi
      _ ≤ ∑ _z ∈ G, 4 * Real.exp (-t / (4 * δ)) :=
          Finset.sum_le_sum fun z hz => prob_RField_sq_gt_le hv0 hv1 hN kind U z hδ (hd z hz) ht
      _ = (G.card : ℝ) * (4 * Real.exp (-t / (4 * δ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * (4 * Real.exp (-t / (4 * δ))) := mul_le_mul_of_nonneg_right hG_card (by positivity)
      _ = 4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ)) := by ring
  have hD_cont : Continuous Dsq := by
    have hterm : ∀ z : Fin N × Fin N, Continuous (fun ω : GaussOmega N =>
        ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2) := fun z => by
      have hm : Continuous (fun ω : GaussOmega N => RField v N (modShiftMat kind N U z) ω) := by
        unfold RField
        refine (continuous_const.mul ?_).div_const _
        have : ∀ s : Finset (Fin N), Continuous (fun ω : GaussOmega N =>
            ∑ i ∈ s, (ω (Sum.inr (Sum.inr (Sum.inr i))) : ℂ) * modShiftMat kind N U z i i) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const).add ih
        exact this Finset.univ
      exact hm.norm.pow 2
    have : ∀ s : Finset (Fin N × Fin N), Continuous (fun ω : GaussOmega N =>
        s.fold max (0 : ℝ) fun z => ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun ω : GaussOmega N => (insert a s).fold max (0 : ℝ) fun z =>
            ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2) =
            fun ω => max (‖RField v N (modShiftMat kind N U a) ω‖ ^ 2)
              (s.fold max (0 : ℝ) fun z => ‖RField v N (modShiftMat kind N U z) ω‖ ^ 2) :=
          funext fun ω => Finset.fold_insert ha
        rw [heq]; exact (hterm a).max ih
    exact this G
  have hD_nn : ∀ ω, 0 ≤ Dsq ω := fun ω => zero_le_fold_max _ _
  have hD_int : Integrable Dsq (gaussMeasure N) := by
    refine ⟨hD_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (∫⁻ ω, ‖Dsq ω‖ₑ ∂(gaussMeasure N)) = ∫⁻ ω, ENNReal.ofReal (Dsq ω) ∂(gaussMeasure N) :=
      lintegral_congr fun ω => Real.eNorm_eq_ofReal (hD_nn ω)
    rw [hrew, MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N) (ae_of_all _ hD_nn)
        hD_cont.measurable.aemeasurable]
    calc ∫⁻ t in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | t < Dsq ω}
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussMeasure N) _)]
          exact ENNReal.ofReal_le_ofReal (htail t (le_of_lt ht))
      _ < ⊤ := by
          have hint : IntegrableOn (fun t : ℝ => 4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ))) (Set.Ioi 0) volume := by
            have hneg_lt : -(4 * δ)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
            have h1 := integrableOn_exp_mul_Ioi hneg_lt 0
            have h2 : (fun t : ℝ => 4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ))) =
                fun t => 4 * (N : ℝ) ^ 2 * Real.exp (-(4 * δ)⁻¹ * t) := funext fun t => by ring_nf
            rw [h2]; exact h1.const_mul _
          have hrew2 : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ)))) =
              ∫⁻ t in Set.Ioi (0 : ℝ), ‖4 * (N : ℝ) ^ 2 * Real.exp (-t / (4 * δ))‖ₑ :=
            lintegral_congr fun t => (Real.eNorm_eq_ofReal (by positivity)).symm
          rw [hrew2]; exact hint.2
  refine ⟨hD_int, ?_⟩
  rw [expect_eq_integral_tail hD_nn hD_int]
  let A : ℝ := 4 * δ * Real.log (4 * (N : ℝ) ^ 2 + 1)
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg (N : ℝ)]))
  have hf_int : IntegrableOn (fun t : ℝ => (gaussMeasure N).real {ω | t < Dsq ω}) (Set.Ioi 0) volume := by
    have hanti : Antitone (fun t : ℝ => (gaussMeasure N).real {ω | t < Dsq ω}) := fun a b hab =>
      measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N) (ae_of_all _ hD_nn)
      hD_cont.measurable.aemeasurable
    have heq : ∫⁻ t in Set.Ioi (0 : ℝ), ‖(gaussMeasure N).real {ω | t < Dsq ω}‖ₑ =
        ∫⁻ t in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | t < Dsq ω} :=
      lintegral_congr fun t => by rw [Real.eNorm_eq_ofReal measureReal_nonneg]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [heq, ← hlc]
    have hrew : (∫⁻ ω, ENNReal.ofReal (Dsq ω) ∂(gaussMeasure N)) = ∫⁻ ω, ‖Dsq ω‖ₑ ∂(gaussMeasure N) :=
      lintegral_congr fun ω => (Real.eNorm_eq_ofReal (hD_nn ω)).symm
    rw [hrew]; exact hD_int.2
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 A ∪ Set.Ioi A := (Set.Ioc_union_Ioi_eq_Ioi hA_nn).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) A) (Set.Ioi A) := Set.Ioc_disjoint_Ioi le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self) (hf_int.mono_set (Set.Ioi_subset_Ioi hA_nn))]
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) A, (gaussMeasure N).real {ω | t < Dsq ω} ≤ A := by
    calc ∫ t in Set.Ioc (0 : ℝ) A, (gaussMeasure N).real {ω | t < Dsq ω}
        ≤ ∫ _t in Set.Ioc (0 : ℝ) A, (1 : ℝ) :=
          setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun t _ => by
              rw [Measure.real, ← ENNReal.toReal_one]
              exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      _ = A := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hA_nn, sub_zero, smul_eq_mul, mul_one]
  have hpart2 : ∫ t in Set.Ioi A, (gaussMeasure N).real {ω | t < Dsq ω} ≤ 4 * δ := by
    have hdom_int : IntegrableOn (fun t : ℝ => 4 * (N : ℝ) ^ 2 * Real.exp (-(4 * δ)⁻¹ * t)) (Set.Ioi A) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : (0 : ℝ) < (4 * δ)⁻¹)) A).const_mul _
    calc ∫ t in Set.Ioi A, (gaussMeasure N).real {ω | t < Dsq ω}
        ≤ ∫ t in Set.Ioi A, 4 * (N : ℝ) ^ 2 * Real.exp (-(4 * δ)⁻¹ * t) := by
          refine setIntegral_mono_on (hf_int.mono_set (Set.Ioi_subset_Ioi hA_nn)) hdom_int
            measurableSet_Ioi fun t ht => ?_
          have h := htail t (hA_nn.trans (le_of_lt ht))
          have heq : -(4 * δ)⁻¹ * t = -t / (4 * δ) := by ring
          rwa [heq]
      _ = 4 * (N : ℝ) ^ 2 * (Real.exp (-(4 * δ)⁻¹ * A) / (4 * δ)⁻¹) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : (0 : ℝ) < (4 * δ)⁻¹)) A]
          ring
      _ = 4 * δ * (4 * (N : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2 + 1)) := by
          have hexp : Real.exp (-(4 * δ)⁻¹ * A) = (4 * (N : ℝ) ^ 2 + 1)⁻¹ := by
            dsimp [A]
            have h1 : -(4 * δ)⁻¹ * (4 * δ * Real.log (4 * (N : ℝ) ^ 2 + 1)) =
                -Real.log (4 * (N : ℝ) ^ 2 + 1) := by field_simp [hδ.ne']
            rw [h1, Real.exp_neg, Real.exp_log (by positivity)]
          rw [hexp, div_inv_eq_mul]; ring
      _ ≤ 4 * δ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_one (by positivity)).mpr (by linarith)
      _ = 4 * δ := mul_one _
  dsimp [A] at hpart1
  linarith

/-! ### 5. Aperiodic Exceedance Sum Limit -/

private lemma inv_eta_prod_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) :
    1 / ((1 - η / 2) * (1 - η / 4)) ≤ 1 + 3 * η := by
  rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg η]

private lemma eta_lower_ratio_ge {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) :
    1 - 4 * η ≤ (1 - η / 2) * (1 - η) ^ 2 / (1 + η / 2) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg η]

private lemma geom_sum_exp_neg {a : ℝ} (ha : 0 < a) {m : ℕ} (_hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, Real.exp (-a * (k : ℝ)) =
      Real.exp (-a) * (1 - Real.exp (-a * ((m - 1 : ℕ) : ℝ))) / (1 - Real.exp (-a)) := by
  have h1 : ∑ k ∈ Finset.Ico 1 m, Real.exp (-a * (k : ℝ)) =
      ∑ j ∈ Finset.range (m - 1), Real.exp (-a) * (Real.exp (-a)) ^ j := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [h1, ← Finset.mul_sum, geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith))),
      ← Real.exp_nat_mul]
  have hne : 1 - Real.exp (-a) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -a < 0)]
  have hne2 : Real.exp (-a) - 1 ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -a < 0)]
  field_simp [hne, hne2]; ring

private lemma inv_one_sub_le_of_le {y b : ℝ} (hy0 : 0 ≤ y) (hyb : y ≤ b) (hb1 : b < 1) :
    1 / (1 - y) ≤ 1 + y / (1 - b) := by
  have hden_pos : 0 < 1 - y := by linarith
  have h1 : 1 / (1 - y) = 1 + y / (1 - y) := by field_simp [hden_pos.ne']; ring
  rw [h1]
  exact add_le_add (le_refl 1) (div_le_div_of_nonneg_left hy0 (by linarith) (by linarith))

private lemma one_sub_exp_neg_ge {a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) :
    a * (1 - a / 2) ≤ 1 - Real.exp (-a) := by
  have hexp_ge : 1 + a + a ^ 2 / 2 ≤ Real.exp a := by
    have h := Real.sum_le_exp_of_nonneg ha0 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hinv : Real.exp (-a) ≤ 1 / (1 + a + a ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp_ge
  have hfrac : 1 / (1 + a + a ^ 2 / 2) ≤ 1 - a + a ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg a]
  linarith

private lemma aperiodic_exceed_sum_upper {N : ℕ} {x η L u : ℝ}
    (hN10 : 10 ≤ N) (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 4)
    (hL_pos : 0 < L) (hu_ge : (1 - η / 2) * L ≤ u)
    (huN_le : u / (N : ℝ) ≤ η / 2)
    (htl : L * Real.exp (-(η / 16) * L) < η)
    (hNbig : (16 : ℝ) / η ≤ (N : ℝ))
    (hNe_u : (N : ℝ) * Real.exp (-u) = L * Real.exp (-x)) :
    ∑ k ∈ Finset.Ico 1 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) ≤
      Real.exp (-x) * (1 + 4 * η) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hu_pos : 0 < u := by nlinarith
  let k0 : ℕ := Nat.floor (η * (N : ℝ) / 2)
  have hk0_ge1 : 1 ≤ k0 := by
    have : (1 : ℝ) ≤ η * (N : ℝ) / 2 := by
      have : 16 ≤ (N : ℝ) * η := (div_le_iff₀ hη_pos).mp hNbig
      linarith
    exact Nat.one_le_iff_ne_zero.mpr (by intro h; have := Nat.lt_floor_add_one (η * (N : ℝ) / 2); dsimp [k0] at h; rw [h] at this; norm_num at this; linarith)
  have hk0_lt_N : k0 < N := by
    have h1 : (k0 : ℝ) ≤ η * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2 : (k0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hk0_ge : η * (N : ℝ) / 4 ≤ (k0 : ℝ) := by
    have h1 : η * (N : ℝ) / 2 - 1 < (k0 : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 16 ≤ (N : ℝ) * η := (div_le_iff₀ hη_pos).mp hNbig
    linarith
  have hsplit : ∑ k ∈ Finset.Ico 1 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) =
      (∑ k ∈ Finset.Ico 1 k0, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ)))) +
      (∑ k ∈ Finset.Ico k0 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ)))) :=
    (Finset.sum_Ico_consecutive _ hk0_ge1 hk0_lt_N.le).symm
  have hup_main : ∑ k ∈ Finset.Ico 1 k0, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) ≤
      Real.exp (-u) / (1 - Real.exp (-(u / (N : ℝ)))) := by
    have hpt : ∀ k ∈ Finset.Ico 1 k0,
        Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) ≤ Real.exp (-u) * Real.exp (-(u / (N : ℝ)) * (k : ℝ)) := by
      intro k hk
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans (Finset.mem_Ico.mp hk).2 hk0_lt_N)
      have hden_pos : 0 < 1 - (k : ℝ) / (N : ℝ) := by
        have : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hNreal).mpr hk_lt
        linarith
      have h1 : 1 + (k : ℝ) / (N : ℝ) ≤ 1 / (1 - (k : ℝ) / (N : ℝ)) := by
        rw [le_div_iff₀ hden_pos]; nlinarith [sq_nonneg ((k : ℝ) / (N : ℝ))]
      have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
      have heq1 : u * (1 / (1 - (k : ℝ) / (N : ℝ))) = u / (1 - (k : ℝ) / (N : ℝ)) := by ring
      have heq2 : u * (1 + (k : ℝ) / (N : ℝ)) = u + u / (N : ℝ) * (k : ℝ) := by ring
      have h3 : u + u / (N : ℝ) * (k : ℝ) ≤ u / (1 - (k : ℝ) / (N : ℝ)) := by linarith
      rw [neg_div]; linarith
    calc ∑ k ∈ Finset.Ico 1 k0, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ)))
        ≤ ∑ k ∈ Finset.Ico 1 k0, Real.exp (-u) * Real.exp (-(u / (N : ℝ)) * (k : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = Real.exp (-u) * ∑ k ∈ Finset.Ico 1 k0, Real.exp (-(u / (N : ℝ)) * (k : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-u) * (1 / (1 - Real.exp (-(u / (N : ℝ))))) := by
          rw [geom_sum_exp_neg (div_pos hu_pos hNreal) hk0_ge1]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hneg : -(u / (N : ℝ)) < 0 := neg_lt_zero.mpr (div_pos hu_pos hNreal)
          have hden_pos : 0 < 1 - Real.exp (-(u / (N : ℝ))) := by linarith [Real.exp_lt_one_iff.mpr hneg]
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          have h1 : Real.exp (-(u / (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr hneg.le
          have h2 : 1 - Real.exp (-(u / (N : ℝ)) * ((k0 - 1 : ℕ) : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-(u / (N : ℝ)) * ((k0 - 1 : ℕ) : ℝ))]
          have h3 : 0 ≤ 1 - Real.exp (-(u / (N : ℝ)) * ((k0 - 1 : ℕ) : ℝ)) := by
            have : Real.exp (-(u / (N : ℝ)) * ((k0 - 1 : ℕ) : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [div_pos hu_pos hNreal])
            linarith
          nlinarith [Real.exp_pos (-(u / (N : ℝ)))]
      _ = Real.exp (-u) / (1 - Real.exp (-(u / (N : ℝ)))) := by ring
  have hup_tail : ∑ k ∈ Finset.Ico k0 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) ≤
      Real.exp (-x) * η := by
    have hpt : ∀ k ∈ Finset.Ico k0 N,
        Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) ≤ Real.exp (-u) * Real.exp (-(η / 16) * L) := by
      intro k hk
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk_ge : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
      have hden_pos : 0 < 1 - (k : ℝ) / (N : ℝ) := by
        have : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hNreal).mpr hk_lt
        linarith
      have h1 : 1 + (k : ℝ) / (N : ℝ) ≤ 1 / (1 - (k : ℝ) / (N : ℝ)) := by
        rw [le_div_iff₀ hden_pos]; nlinarith [sq_nonneg ((k : ℝ) / (N : ℝ))]
      have hkn : η / 4 ≤ (k : ℝ) / (N : ℝ) := (le_div_iff₀ hNreal).mpr (by linarith)
      have h2 : u * (1 + (k : ℝ) / (N : ℝ)) ≤ u / (1 - (k : ℝ) / (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1 hu_pos.le
        simpa [div_eq_mul_inv] using this
      have h3 : (η / 16) * L ≤ u * ((k : ℝ) / (N : ℝ)) := by
        have hu2 : L / 2 ≤ u := by nlinarith
        have hmul : (L / 2) * (η / 4) ≤ u * ((k : ℝ) / (N : ℝ)) :=
          mul_le_mul hu2 hkn (by positivity) hu_pos.le
        have hcmp : (η / 16) * L ≤ (L / 2) * (η / 4) := by nlinarith
        linarith
      rw [neg_div]; linarith
    calc ∑ k ∈ Finset.Ico k0 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ)))
        ≤ ∑ _k ∈ Finset.Ico k0 N, Real.exp (-u) * Real.exp (-(η / 16) * L) := Finset.sum_le_sum hpt
      _ = ((N - k0 : ℕ) : ℝ) * (Real.exp (-u) * Real.exp (-(η / 16) * L)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (Real.exp (-u) * Real.exp (-(η / 16) * L)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le N k0
      _ = Real.exp (-x) * (L * Real.exp (-(η / 16) * L)) := by rw [← mul_assoc, hNe_u]; ring
      _ ≤ Real.exp (-x) * η := mul_le_mul_of_nonneg_left htl.le (Real.exp_pos _).le
  rw [hsplit]
  have hden_ge : (u / (N : ℝ)) * (1 - η / 4) ≤ 1 - Real.exp (-(u / (N : ℝ))) := by
    have h1 := one_sub_exp_neg_ge (a := u / (N : ℝ)) (div_nonneg hu_pos.le hNreal.le) (by linarith)
    nlinarith [div_pos hu_pos hNreal]
  have hmain_le : Real.exp (-u) / (1 - Real.exp (-(u / (N : ℝ)))) ≤
      Real.exp (-x) / ((1 - η / 2) * (1 - η / 4)) := by
    have hden_pos1 : 0 < (u / (N : ℝ)) * (1 - η / 4) := mul_pos (div_pos hu_pos hNreal) (by linarith)
    have hden_pos2 : 0 < ((1 - η / 2) * L) * (1 - η / 4) := mul_pos (mul_pos (by linarith) hL_pos) (by linarith)
    calc Real.exp (-u) / (1 - Real.exp (-(u / (N : ℝ))))
        ≤ Real.exp (-u) / ((u / (N : ℝ)) * (1 - η / 4)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos1 hden_ge
      _ = ((N : ℝ) * Real.exp (-u)) / (u * (1 - η / 4)) := by field_simp [hNreal.ne']
      _ = (L * Real.exp (-x)) / (u * (1 - η / 4)) := by rw [hNe_u]
      _ ≤ (L * Real.exp (-x)) / (((1 - η / 2) * L) * (1 - η / 4)) :=
          div_le_div_of_nonneg_left (mul_nonneg hL_pos.le (Real.exp_pos _).le) hden_pos2 (by nlinarith)
      _ = Real.exp (-x) / ((1 - η / 2) * (1 - η / 4)) := by field_simp [hL_pos.ne']
  have hinv_le := inv_eta_prod_le hη_pos.le hη_le1
  have hmain_le2 : Real.exp (-u) / (1 - Real.exp (-(u / (N : ℝ)))) ≤ Real.exp (-x) * (1 + 3 * η) := by
    calc Real.exp (-u) / (1 - Real.exp (-(u / (N : ℝ))))
        ≤ Real.exp (-x) * (1 / ((1 - η / 2) * (1 - η / 4))) := by rw [← mul_div_assoc, mul_one]; exact hmain_le
      _ ≤ Real.exp (-x) * (1 + 3 * η) := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
  linarith

private lemma aperiodic_exceed_sum_lower {N : ℕ} {x η L u : ℝ}
    (hN10 : 10 ≤ N) (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 4)
    (hL_pos : 0 < L) (hu_ge : (1 - η / 2) * L ≤ u) (hu_le : u ≤ (1 + η / 2) * L)
    (huN_le : u / (N : ℝ) ≤ η / 2)
    (hLbig : (16 : ℝ) * (Real.log (1 / η) + 1) / η ≤ L)
    (hNbig : (16 : ℝ) / η ≤ (N : ℝ))
    (hNe_u : (N : ℝ) * Real.exp (-u) = L * Real.exp (-x)) :
    Real.exp (-x) * (1 - 4 * η) ≤
      ∑ k ∈ Finset.Ico 1 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hu_pos : 0 < u := by nlinarith
  let k0 : ℕ := Nat.floor (η * (N : ℝ) / 2)
  have hk0_ge1 : 1 ≤ k0 := by
    have : (1 : ℝ) ≤ η * (N : ℝ) / 2 := by
      have : 16 ≤ (N : ℝ) * η := (div_le_iff₀ hη_pos).mp hNbig
      linarith
    exact Nat.one_le_iff_ne_zero.mpr (by intro h; have := Nat.lt_floor_add_one (η * (N : ℝ) / 2); dsimp [k0] at h; rw [h] at this; norm_num at this; linarith)
  have hk0_lt_N : k0 < N := by
    have h1 : (k0 : ℝ) ≤ η * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2 : (k0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hk0_ge : η * (N : ℝ) / 4 ≤ (k0 : ℝ) := by
    have h1 : η * (N : ℝ) / 2 - 1 < (k0 : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 16 ≤ (N : ℝ) * η := (div_le_iff₀ hη_pos).mp hNbig
    linarith
  have hk0_le : (k0 : ℝ) ≤ η * (N : ℝ) / 2 := Nat.floor_le (by positivity)
  have hsplit : ∑ k ∈ Finset.Ico 1 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) =
      (∑ k ∈ Finset.Ico 1 k0, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ)))) +
      (∑ k ∈ Finset.Ico k0 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ)))) :=
    (Finset.sum_Ico_consecutive _ hk0_ge1 hk0_lt_N.le).symm
  let a_hi : ℝ := (u / (N : ℝ)) / (1 - η / 2)
  have hlo_main : Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) /
      (1 - Real.exp (-a_hi)) ≤ ∑ k ∈ Finset.Ico 1 k0, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) := by
    have hpt : ∀ k ∈ Finset.Ico 1 k0,
        Real.exp (-u) * Real.exp (-a_hi * (k : ℝ)) ≤ Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) := by
      intro k hk
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk_lt : (k : ℝ) < (k0 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
      have hkN : (k : ℝ) / (N : ℝ) ≤ η / 2 := (div_le_iff₀ hNreal).mpr (by linarith)
      have h1 : 1 / (1 - (k : ℝ) / (N : ℝ)) ≤ 1 + ((k : ℝ) / (N : ℝ)) / (1 - η / 2) :=
        inv_one_sub_le_of_le (by positivity) hkN (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
      have heq1 : u * (1 / (1 - (k : ℝ) / (N : ℝ))) = u / (1 - (k : ℝ) / (N : ℝ)) := by ring
      have heq2 : u * (1 + ((k : ℝ) / (N : ℝ)) / (1 - η / 2)) = u + a_hi * (k : ℝ) := by dsimp [a_hi]; ring
      rw [neg_div]; linarith
    calc Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) /
            (1 - Real.exp (-a_hi))
        = Real.exp (-u) * (Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) /
            (1 - Real.exp (-a_hi))) := by ring
      _ = Real.exp (-u) * ∑ k ∈ Finset.Ico 1 k0, Real.exp (-a_hi * (k : ℝ)) := by
          have ha_pos : 0 < a_hi := div_pos (div_pos hu_pos hNreal) (by linarith)
          rw [geom_sum_exp_neg ha_pos hk0_ge1]
      _ = ∑ k ∈ Finset.Ico 1 k0, Real.exp (-u) * Real.exp (-a_hi * (k : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 k0, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) := Finset.sum_le_sum hpt
  have htail_nn : 0 ≤ ∑ k ∈ Finset.Ico k0 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [hsplit]
  have ha_pos : 0 < a_hi := div_pos (div_pos hu_pos hNreal) (by linarith)
  have ha_le : a_hi ≤ η := by
    dsimp [a_hi]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hexp_a : 1 - η ≤ Real.exp (-a_hi) := by linarith [Real.add_one_le_exp (-a_hi)]
  have hk0m1 : a_hi * ((k0 - 1 : ℕ) : ℝ) ≥ η * L / 16 := by
    have hk1 : (k0 : ℝ) - 1 ≥ η * (N : ℝ) / 8 := by
      have : 16 ≤ (N : ℝ) * η := (div_le_iff₀ hη_pos).mp hNbig
      linarith
    have hcast : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := Nat.cast_sub hk0_ge1
    rw [hcast]
    have ha_ge : u / (N : ℝ) ≤ a_hi := by
      dsimp [a_hi]; exact le_div_iff₀ (by linarith) |>.mpr (by nlinarith [div_pos hu_pos hNreal])
    have hu_ge2 : L / 2 ≤ u := by nlinarith
    calc a_hi * ((k0 : ℝ) - 1) ≥ (u / (N : ℝ)) * (η * (N : ℝ) / 8) :=
          mul_le_mul ha_ge hk1 (by positivity) ha_pos.le
      _ = u * η / 8 := by field_simp [hNreal.ne']
      _ ≥ (L / 2) * η / 8 := by nlinarith
      _ = η * L / 16 := by ring
  have h1m_exp : 1 - η ≤ 1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ)) := by
    have h1 : Real.log (1 / η) ≤ η * L / 16 := by
      have h2 : 16 * (Real.log (1 / η) + 1) ≤ L * η := (div_le_iff₀ hη_pos).mp hLbig
      linarith
    have h2 : Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ)) ≤ η := by
      calc Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))
          ≤ Real.exp (-(Real.log (1 / η))) := Real.exp_le_exp.mpr (by linarith)
        _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    linarith
  have hden_le : 1 - Real.exp (-a_hi) ≤ a_hi := by linarith [Real.add_one_le_exp (-a_hi)]
  have hden_pos : 0 < 1 - Real.exp (-a_hi) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -a_hi < 0)]
  have hmain_ge : Real.exp (-x) * ((1 - η / 2) * (1 - η) ^ 2 / (1 + η / 2)) ≤
      Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) /
        (1 - Real.exp (-a_hi)) := by
    have hnum_ge : Real.exp (-u) * (1 - η) ^ 2 ≤
        Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) := by
      have hmul := mul_le_mul hexp_a h1m_exp (by linarith) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-u)).le
      linarith [show Real.exp (-u) * ((1 - η) * (1 - η)) = Real.exp (-u) * (1 - η) ^ 2 by ring,
        show Real.exp (-u) * (Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ)))) =
          Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) by ring]
    calc Real.exp (-x) * ((1 - η / 2) * (1 - η) ^ 2 / (1 + η / 2))
        = (L * Real.exp (-x)) * ((1 - η / 2) * (1 - η) ^ 2) / ((1 + η / 2) * L) := by
          field_simp [hL_pos.ne']
      _ = ((N : ℝ) * Real.exp (-u)) * ((1 - η / 2) * (1 - η) ^ 2) / ((1 + η / 2) * L) := by
          rw [hNe_u]
      _ ≤ ((N : ℝ) * Real.exp (-u)) * ((1 - η / 2) * (1 - η) ^ 2) / u :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hNreal.le (Real.exp_pos _).le) (mul_nonneg (by linarith) (sq_nonneg _)))
            hu_pos hu_le
      _ = Real.exp (-u) * (1 - η) ^ 2 / a_hi := by dsimp [a_hi]; field_simp [hNreal.ne', hu_pos.ne']
      _ ≤ Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) /
            (1 - Real.exp (-a_hi)) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by linarith))
            hnum_ge hden_pos hden_le
  have hcoeff_ge := eta_lower_ratio_ge hη_pos.le hη_le1
  have hmain_ge2 : Real.exp (-x) * (1 - 4 * η) ≤
      Real.exp (-u) * Real.exp (-a_hi) * (1 - Real.exp (-a_hi * ((k0 - 1 : ℕ) : ℝ))) /
        (1 - Real.exp (-a_hi)) :=
    le_trans (mul_le_mul_of_nonneg_left hcoeff_ge (Real.exp_pos _).le) hmain_ge
  linarith

/-- For aperiodic ranging with `b_N = log N - log(log N)` and fixed `x : ℝ`,
`∑_{k=1}^{N-1} exp(-(b_N + x) / (1 - k/N)) → exp(-x)`. -/
lemma aperiodic_exceed_sum_tendsto (x : ℝ) :
    Tendsto (fun N : ℕ =>
      ∑ z ∈ nonexcReps .aperiodicRanging N,
        Real.exp (-(Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)) + x) /
          shiftWeight .aperiodicRanging N z))
      atTop (𝓝 (Real.exp (-x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For any η ∈ (0, 1/4), show |S_N - exp(-x)| < ε for large N
  let η : ℝ := min (1 / 4) (ε / (4 * Real.exp (-x) + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hL_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- u_N / log N → 1
  have hu_ratio : Tendsto (fun N : ℕ =>
      (Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)) + x) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) :=
      hlog_div.comp hL_top
    have h2 : Tendsto (fun N : ℕ => x / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL_top
    have h3 : Tendsto (fun N : ℕ => 1 - Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) + x / Real.log (N : ℝ))
        atTop (𝓝 (1 - 0 + 0)) := (tendsto_const_nhds.sub h1).add h2
    simp only [sub_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hL_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    field_simp [hL_ne]
  -- u_N / N → 0
  have hu_div_N : Tendsto (fun N : ℕ =>
      (Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)) + x) / (N : ℝ)) atTop (𝓝 0) := by
    have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      exact h1.comp tendsto_natCast_atTop_atTop
    have hprod := hu_ratio.mul hlogN
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hL_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    field_simp [hL_ne]
  -- log N * exp(-η * log N / 16) → 0
  have htail_0 : Tendsto (fun N : ℕ => Real.log (N : ℝ) * Real.exp (-(η / 16) * Real.log (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y * Real.exp (-(η / 16) * y)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := (h0.comp (tendsto_id.const_mul_atTop (by positivity : 0 < η / 16))).const_mul (16 / η)
      simp only [mul_zero] at h2
      refine h2.congr fun y => ?_
      dsimp [Function.comp_def]; field_simp [hη_pos.ne']
    exact h1.comp hL_top
  -- Collect all eventual conditions
  have hev1 : ∀ᶠ N : ℕ in atTop, |(Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)) + x) / Real.log (N : ℝ) - 1| < η / 2 :=
    (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hu_ratio (η / 2) (by positivity))).mono
      fun _ h => by simpa [Real.dist_eq] using h
  have hev2 : ∀ᶠ N : ℕ in atTop, |(Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)) + x) / (N : ℝ)| < η / 2 :=
    (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hu_div_N (η / 2) (by positivity))).mono
      fun N h => by simpa [Real.dist_eq, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
  have hev3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) * Real.exp (-(η / 16) * Real.log (N : ℝ)) < η :=
    htail_0.eventually (Iio_mem_nhds hη_pos)
  have hev4 : ∀ᶠ N : ℕ in atTop, (16 : ℝ) * (Real.log (1 / η) + 1) / η ≤ Real.log (N : ℝ) :=
    hL_top.eventually_ge_atTop (16 * (Real.log (1 / η) + 1) / η)
  have hev5 : ∀ᶠ N : ℕ in atTop, (16 : ℝ) / η ≤ (N : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 / η)
  have hall := (Filter.eventually_ge_atTop (10 : ℕ)).and (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN10, hrat, huN, htl, hLbig, hNbig⟩ := hN₀ N hN
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let L : ℝ := Real.log (N : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let u : ℝ := L - Real.log L + x
  have hu_ge : (1 - η / 2) * L ≤ u := by
    have h1 := (abs_lt.mp hrat).1
    have h2 : 1 - η / 2 < u / L := by dsimp [u, L]; linarith
    exact le_of_lt ((lt_div_iff₀ hL_pos).mp h2)
  have hu_le : u ≤ (1 + η / 2) * L := by
    have h1 := (abs_lt.mp hrat).2
    have h2 : u / L < 1 + η / 2 := by dsimp [u, L]; linarith
    exact le_of_lt ((div_lt_iff₀ hL_pos).mp h2)
  have hu_pos : 0 < u := by nlinarith
  have huN_le : u / (N : ℝ) ≤ η / 2 := (abs_lt.mp huN).2.le
  -- Rewrite sum over nonexcReps .aperiodicRanging N as ∑_{k=1}^{N-1} exp(-u / (1 - k/N))
  have hsum_eq : ∑ z ∈ nonexcReps .aperiodicRanging N,
        Real.exp (-u / shiftWeight .aperiodicRanging N z) =
      ∑ k ∈ Finset.Ico 1 N, Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))) := by
    have hbij : nonexcReps .aperiodicRanging N =
        (Finset.Ico 1 N).attach.image (fun k => (⟨k.1, (Finset.mem_Ico.mp k.2).2⟩, ⟨0, hNpos⟩)) := by
      ext ⟨k, l⟩
      simp only [nonexcReps, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · rintro ⟨hk0, hl0⟩
        exact ⟨k.val, ⟨by omega, k.isLt⟩, Prod.ext (Fin.ext rfl) (Fin.ext hl0.symm)⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, hmk⟩
        have hk : k.val = m := congrArg (fun p => p.1.val) hmk.symm
        have hl : l.val = 0 := congrArg (fun p => p.2.val) hmk.symm
        exact ⟨by omega, hl⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => Subtype.ext (by simpa using congrArg (fun p => p.1.val) h))]
    have hrew : ∑ k ∈ (Finset.Ico 1 N).attach, Real.exp (-u / shiftWeight .aperiodicRanging N (⟨k.1, (Finset.mem_Ico.mp k.2).2⟩, ⟨0, hNpos⟩)) =
        ∑ k ∈ (Finset.Ico 1 N).attach, Real.exp (-u / (1 - (k.1 : ℝ) / (N : ℝ))) :=
      Finset.sum_congr rfl fun k _ => by rw [shiftWeight_eq .aperiodicRanging hNpos]
    rw [hrew, Finset.sum_attach (Finset.Ico 1 N) (fun k => Real.exp (-u / (1 - (k : ℝ) / (N : ℝ))))]
  rw [Real.dist_eq, hsum_eq]
  have hNe_u : (N : ℝ) * Real.exp (-u) = L * Real.exp (-x) := by
    dsimp [u]
    rw [show -(L - Real.log L + x) = -L + Real.log L + (-x) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hNreal, Real.exp_log hL_pos]
    field_simp [hNreal.ne']
  have hη_le1' : η ≤ 1 / 4 := min_le_left _ _
  have hup := aperiodic_exceed_sum_upper hN10 hη_pos hη_le1' hL_pos hu_ge huN_le htl hNbig hNe_u
  have hlo := aperiodic_exceed_sum_lower hN10 hη_pos hη_le1' hL_pos hu_ge hu_le huN_le hLbig hNbig hNe_u
  have h4η : Real.exp (-x) * (4 * η) < ε := by
    have hη_le2 : η ≤ ε / (4 * Real.exp (-x) + 1) := min_le_right _ _
    have h1 : η * (4 * Real.exp (-x) + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp hη_le2
    linarith [hη_pos]
  rw [abs_lt]
  constructor <;> linarith

/-! ### 6. Perturbation Bound for Squared Peaks -/

/-- Pointwise and integrated perturbation bound for squared peaks:
for `T = max_{z ∈ G} ‖f z‖²`, `T' = max_{z ∈ G} ‖f z + g z‖²`, `Dsq = max_{z ∈ G} ‖g z‖²`,
`|T' - T| ≤ 2 √(T · Dsq) + Dsq` and `E|T' - T| ≤ 2 √(E T · E Dsq) + E Dsq`. -/
lemma expect_abs_peak_diff_le {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    (G : Finset ι) (f g : Ω → ι → ℂ)
    (hT_int : Integrable (fun ω => G.fold max (0 : ℝ) (fun z => ‖f ω z‖ ^ 2)) μ)
    (_hT'_int : Integrable (fun ω => G.fold max (0 : ℝ) (fun z => ‖f ω z + g ω z‖ ^ 2)) μ)
    (hD_int : Integrable (fun ω => G.fold max (0 : ℝ) (fun z => ‖g ω z‖ ^ 2)) μ) :
    ∫ ω, |G.fold max (0 : ℝ) (fun z => ‖f ω z + g ω z‖ ^ 2) -
          G.fold max (0 : ℝ) (fun z => ‖f ω z‖ ^ 2)| ∂μ ≤
      2 * Real.sqrt ((∫ ω, G.fold max (0 : ℝ) (fun z => ‖f ω z‖ ^ 2) ∂μ) *
          (∫ ω, G.fold max (0 : ℝ) (fun z => ‖g ω z‖ ^ 2) ∂μ)) +
        ∫ ω, G.fold max (0 : ℝ) (fun z => ‖g ω z‖ ^ 2) ∂μ := by
  let T : Ω → ℝ := fun ω => G.fold max (0 : ℝ) (fun z => ‖f ω z‖ ^ 2)
  let T' : Ω → ℝ := fun ω => G.fold max (0 : ℝ) (fun z => ‖f ω z + g ω z‖ ^ 2)
  let D : Ω → ℝ := fun ω => G.fold max (0 : ℝ) (fun z => ‖g ω z‖ ^ 2)
  have hT_nn : ∀ ω, 0 ≤ T ω := fun ω => zero_le_fold_max _ _
  have hD_nn : ∀ ω, 0 ≤ D ω := fun ω => zero_le_fold_max _ _
  have hT'_nn : ∀ ω, 0 ≤ T' ω := fun ω => zero_le_fold_max _ _
  have hET_nn : 0 ≤ ∫ ω, T ω ∂μ := integral_nonneg hT_nn
  have hED_nn : 0 ≤ ∫ ω, D ω ∂μ := integral_nonneg hD_nn
  -- Pointwise bound: for any t > 0, |T' ω - T ω| ≤ t * T ω + (1 + 1 / t) * D ω
  have hpt : ∀ t : ℝ, 0 < t → ∀ ω, |T' ω - T ω| ≤ t * T ω + (1 + 1 / t) * D ω := by
    intro t ht ω
    have hfold_le : ∀ (h : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ z ∈ G, h z ≤ c) → G.fold max 0 h ≤ c := by
      intro h c hc hz
      exact (Finset.fold_max_le c).mpr ⟨hc, hz⟩
    have h2ab : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2 * a * b ≤ t * a ^ 2 + (1 / t) * b ^ 2 := by
      intro a b _ _
      have hsq0 : 0 ≤ (Real.sqrt t * a - (1 / Real.sqrt t) * b) ^ 2 := sq_nonneg _
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hprod : Real.sqrt t * (1 / Real.sqrt t) = 1 := by field_simp [hst_ne]
      have hinv : (1 / Real.sqrt t) ^ 2 = 1 / t := by rw [div_pow, one_pow, hsq]
      have hexp : (Real.sqrt t * a - (1 / Real.sqrt t) * b) ^ 2 =
          Real.sqrt t ^ 2 * a ^ 2 - 2 * (Real.sqrt t * (1 / Real.sqrt t)) * a * b +
          (1 / Real.sqrt t) ^ 2 * b ^ 2 := by ring
      rw [hsq, hprod, hinv] at hexp
      linarith
    rw [abs_le]
    constructor
    · suffices h : T ω ≤ T' ω + t * T ω + (1 + 1 / t) * D ω by linarith
      refine hfold_le _ _ (by have := hT'_nn ω; have := hT_nn ω; have := hD_nn ω; positivity) fun z hz => ?_
      have hfz : ‖f ω z‖ ^ 2 ≤ T ω := le_fold_max_of_mem hz _
      have hgz : ‖g ω z‖ ^ 2 ≤ D ω := le_fold_max_of_mem hz _
      have hfzg : ‖f ω z + g ω z‖ ^ 2 ≤ T' ω := le_fold_max_of_mem hz _
      have htri : ‖f ω z‖ - ‖f ω z + g ω z‖ ≤ ‖g ω z‖ := by
        have h2 := norm_add_le (f ω z + g ω z) (-g ω z)
        simp only [add_neg_cancel_right, norm_neg] at h2
        linarith
      have hdiff : ‖f ω z‖ ^ 2 - ‖f ω z + g ω z‖ ^ 2 ≤ 2 * ‖f ω z‖ * ‖g ω z‖ + ‖g ω z‖ ^ 2 := by
        by_cases hle : ‖f ω z‖ ≤ ‖f ω z + g ω z‖
        · nlinarith [norm_nonneg (f ω z), norm_nonneg (g ω z), norm_nonneg (f ω z + g ω z)]
        · push Not at hle
          have h1 : ‖f ω z‖ + ‖f ω z + g ω z‖ ≤ 2 * ‖f ω z‖ := by linarith
          nlinarith [norm_nonneg (f ω z), norm_nonneg (g ω z), norm_nonneg (f ω z + g ω z)]
      have h2 := h2ab ‖f ω z‖ ‖g ω z‖ (norm_nonneg _) (norm_nonneg _)
      nlinarith [one_div_pos.mpr ht]
    · suffices h : T' ω ≤ T ω + t * T ω + (1 + 1 / t) * D ω by linarith
      refine hfold_le _ _ (by have := hT_nn ω; have := hD_nn ω; positivity) fun z hz => ?_
      have hfz : ‖f ω z‖ ^ 2 ≤ T ω := le_fold_max_of_mem hz _
      have hgz : ‖g ω z‖ ^ 2 ≤ D ω := le_fold_max_of_mem hz _
      have htri : ‖f ω z + g ω z‖ ≤ ‖f ω z‖ + ‖g ω z‖ := norm_add_le _ _
      have hsq : ‖f ω z + g ω z‖ ^ 2 ≤ ‖f ω z‖ ^ 2 + 2 * ‖f ω z‖ * ‖g ω z‖ + ‖g ω z‖ ^ 2 := by
        nlinarith [norm_nonneg (f ω z + g ω z), norm_nonneg (f ω z), norm_nonneg (g ω z)]
      have h2 := h2ab ‖f ω z‖ ‖g ω z‖ (norm_nonneg _) (norm_nonneg _)
      nlinarith [one_div_pos.mpr ht]
  have hint_bound : ∀ t : ℝ, 0 < t →
      ∫ ω, |T' ω - T ω| ∂μ ≤ t * (∫ ω, T ω ∂μ) + (1 + 1 / t) * (∫ ω, D ω ∂μ) := by
    intro t ht
    calc ∫ ω, |T' ω - T ω| ∂μ
        ≤ ∫ ω, (t * T ω + (1 + 1 / t) * D ω) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
            ((hT_int.const_mul t).add (hD_int.const_mul (1 + 1 / t)))
            (Filter.Eventually.of_forall (hpt t ht))
      _ = t * (∫ ω, T ω ∂μ) + (1 + 1 / t) * (∫ ω, D ω ∂μ) := by
          rw [integral_add (hT_int.const_mul t) (hD_int.const_mul (1 + 1 / t)),
              integral_const_mul, integral_const_mul]
  -- Optimize over t > 0
  by_cases hED0 : ∫ ω, D ω ∂μ = 0
  · rw [hED0, mul_zero, Real.sqrt_zero, mul_zero, add_zero]
    by_contra hlt
    push Not at hlt
    let lhs := ∫ ω, |T' ω - T ω| ∂μ
    have hlhs : 0 < lhs := hlt
    let t : ℝ := lhs / (2 * (∫ ω, T ω ∂μ) + 1)
    have ht : 0 < t := div_pos hlhs (by linarith)
    have hb := hint_bound t ht
    rw [hED0, mul_zero, add_zero] at hb
    have hmul : t * (∫ ω, T ω ∂μ) < lhs := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · have hED_pos : 0 < ∫ ω, D ω ∂μ := lt_of_le_of_ne hED_nn (Ne.symm hED0)
    by_cases hET0 : ∫ ω, T ω ∂μ = 0
    · rw [hET0, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
      by_contra hlt
      push Not at hlt
      let δ := (∫ ω, |T' ω - T ω| ∂μ) - ∫ ω, D ω ∂μ
      have hδ : 0 < δ := by linarith
      let t : ℝ := 2 * (∫ ω, D ω ∂μ) / δ
      have ht : 0 < t := div_pos (by positivity) hδ
      have hb := hint_bound t ht
      rw [hET0, mul_zero, zero_add] at hb
      have h1 : (1 / t) * (∫ ω, D ω ∂μ) = δ / 2 := by dsimp [t]; field_simp [hδ.ne', hED_pos.ne']
      linarith [show (1 + 1 / t) * (∫ ω, D ω ∂μ) = (∫ ω, D ω ∂μ) + (1 / t) * (∫ ω, D ω ∂μ) by ring]
    · have hET_pos : 0 < ∫ ω, T ω ∂μ := lt_of_le_of_ne hET_nn (Ne.symm hET0)
      let t : ℝ := Real.sqrt ((∫ ω, D ω ∂μ) / (∫ ω, T ω ∂μ))
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hED_pos hET_pos)
      have hb := hint_bound t ht
      have hsq : t * (∫ ω, T ω ∂μ) = Real.sqrt ((∫ ω, T ω ∂μ) * (∫ ω, D ω ∂μ)) := by
        dsimp [t]
        rw [Real.sqrt_div hED_pos.le, Real.sqrt_mul hET_pos.le]
        have hst : Real.sqrt (∫ ω, T ω ∂μ) ^ 2 = ∫ ω, T ω ∂μ := Real.sq_sqrt hET_pos.le
        have hst_ne : Real.sqrt (∫ ω, T ω ∂μ) ≠ 0 := (Real.sqrt_pos.mpr hET_pos).ne'
        field_simp [hst_ne]; nlinarith [hst]
      have hsq2 : (1 / t) * (∫ ω, D ω ∂μ) = Real.sqrt ((∫ ω, T ω ∂μ) * (∫ ω, D ω ∂μ)) := by
        dsimp [t]
        rw [Real.sqrt_div hED_pos.le, Real.sqrt_mul hET_pos.le]
        have hsd : Real.sqrt (∫ ω, D ω ∂μ) ^ 2 = ∫ ω, D ω ∂μ := Real.sq_sqrt hED_pos.le
        have hsd_ne : Real.sqrt (∫ ω, D ω ∂μ) ≠ 0 := (Real.sqrt_pos.mpr hED_pos).ne'
        field_simp [hsd_ne]; nlinarith [hsd]
      linarith [show (1 + 1 / t) * (∫ ω, D ω ∂μ) = (∫ ω, D ω ∂μ) + (1 / t) * (∫ ω, D ω ∂μ) by ring]

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
