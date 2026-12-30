/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetIntegral

/-!
# Lemma 2 (Part 2): Exact Modified Digamma Relative Entropy `d(u) = e^{-u} - u E₁(u)`

Formalizes Part 2 of Lemma 2 (`lem:digamma-mix`, eqs. (8)–(9)) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Exponential integral `expIntE1 u = ∫_{u}^{∞} (e^{-t} / t) dt` and
   `digammaDualGap u = e^{-u} - u E₁(u)` (`u > 0`), `digammaDualGap 0 = 1`.
2. Sharp bounds `0 ≤ d(u) ≤ e^{-u}` for all `u ≥ 0`.
3. Exact Poisson harmonic expectation:
   `∑' y, p_u(y) H_y = ∫_0^u (1 - e^{-t}) / t dt`.
4. Exact Euler–Mascheroni / exponential-integral identity:
   `(∫_0^u (1 - e^{-t}) / t dt) - γ = log u + E₁(u)` for `u > 0`.
5. Exact identity (eq. (8)):
   `∑' y, p_u(y) log(p_u(y) / q(y)) = d(u)` for all `u ≥ 0`, and the KKT equivalence (eq. (9)).
-/

open scoped BigOperators Topology
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Exponential integral `E₁(u)` and `0 ≤ d(u) ≤ e^{-u}` -/

/-- Exponential integral `E₁(u) = ∫_u^∞ (e^{-t} / t) dt` for `u > 0`. -/
noncomputable def expIntE1 (u : ℝ) : ℝ :=
  ∫ t in Ioi u, Real.exp (-t) / t

/-- Exact modified digamma KL reference `d(u) = e^{-u} - u E₁(u)` (`u > 0`), `d(0) = 1`. -/
noncomputable def digammaDualGap (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.exp (-u) - u * expIntE1 u

lemma integrableOn_exp_neg_div_Ioi {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi u) volume := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) / u) (Ioi u) volume :=
    (integrableOn_exp_neg_Ioi u).div_const u
  refine hdom.mono' (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := lt_trans hu ht
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le ht_pos.le)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hu (le_of_lt ht)

lemma expIntE1_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ expIntE1 u := by
  unfold expIntE1
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    div_nonneg (Real.exp_pos _).le (le_of_lt (lt_trans hu ht))

lemma expIntE1_le {u : ℝ} (hu : 0 < u) : expIntE1 u ≤ Real.exp (-u) / u := by
  unfold expIntE1
  have hmono := setIntegral_mono_on (integrableOn_exp_neg_div_Ioi hu)
    ((integrableOn_exp_neg_Ioi u).div_const u) measurableSet_Ioi fun t ht =>
      div_le_div_of_nonneg_left (Real.exp_pos _).le hu (le_of_lt ht)
  rw [integral_div, integral_exp_neg_Ioi] at hmono
  exact hmono

theorem digammaDualGap_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ digammaDualGap u := by
  unfold digammaDualGap
  split_ifs with h0
  · norm_num
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hle := expIntE1_le hu_pos
    have hmul := mul_le_mul_of_nonneg_left hle hu_pos.le
    rw [mul_div_cancel₀ _ hu_pos.ne'] at hmul
    linarith

theorem digammaDualGap_le_exp_neg {u : ℝ} (hu : 0 ≤ u) : digammaDualGap u ≤ Real.exp (-u) := by
  unfold digammaDualGap
  split_ifs with h0
  · subst h0; simp
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hnn := expIntE1_nonneg hu_pos
    nlinarith

/-! ### Part 2: Exact Poisson harmonic expectation and Euler–Mascheroni identity -/

/-- Harmonic number integral representation: `(harmonic y : ℝ) = ∫ s in 0..1, ∑ k < y, s^k`. -/
lemma harmonic_eq_integral_geomSum (y : ℕ) :
    (harmonic y : ℝ) = ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.range y, s ^ k := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [harmonic_succ, Rat.cast_add, ih]
    simp_rw [Finset.sum_range_succ]
    have h1 : IntervalIntegrable (fun s : ℝ => ∑ k ∈ Finset.range y, s ^ k) volume 0 1 :=
      (by fun_prop : Continuous (fun s : ℝ => ∑ k ∈ Finset.range y, s ^ k)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s : ℝ => s ^ y) volume 0 1 :=
      (by fun_prop : Continuous (fun s : ℝ => s ^ y)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero y), sub_zero]
    push_cast
    ring

/-- Integrand `(1 - e^{-t}) / t` extended continuously at `t = 0` by `1`. -/
noncomputable def einIntegrand (t : ℝ) : ℝ :=
  if t = 0 then 1 else (1 - Real.exp (-t)) / t

lemma continuous_einIntegrand : Continuous einIntegrand := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    by_cases hs0 : s = 0
    · subst hs0; simp [einIntegrand, hε]
    · simp only [einIntegrand, hs0, ↓reduceIte, sub_zero] at hs ⊢
      -- `|1 - e^{-s} - s| ≤ s^2` for `|s| ≤ 1`!
      -- Indeed `e^{-s} ≥ 1 - s`, and `e^{-s} ≤ 1 - s + s^2` for `|s| ≤ 1` (since `e^x ≤ 1 + x + x^2` for `|x| ≤ 1`)!
      have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_left _ _))
      have hlo : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      have hhi : Real.exp (-s) ≤ 1 - s + s ^ 2 := by
        have h := Real.exp_bound (x := -s) (by rwa [abs_neg]) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
          div_one, Nat.cast_one, zero_add] at h
        rw [abs_le] at h
        have hpow : |-s| ^ 2 = s ^ 2 := by rw [abs_neg, sq_abs]
        rw [hpow] at h
        -- `(2 + 1) / (2! * 2) = 3/4 ≤ 1`
        have h34 : s ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ))) ≤ s ^ 2 := by
          norm_num; nlinarith [sq_nonneg s]
        linarith [h.2]
      have habs : |(1 - Real.exp (-s)) / s - 1| ≤ |s| := by
        have hcalc : (1 - Real.exp (-s)) / s - 1 = (1 - s - Real.exp (-s)) / s := by
          field_simp; ring
        rw [hcalc, abs_div]
        have hnum : |1 - s - Real.exp (-s)| ≤ s ^ 2 := by
          rw [abs_le]; constructor <;> linarith
        calc |1 - s - Real.exp (-s)| / |s|
            ≤ s ^ 2 / |s| := div_le_div_of_nonneg_right hnum (abs_nonneg s)
          _ = |s| := by rw [← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hs0)]
      exact lt_of_le_of_lt habs (lt_of_lt_of_le hs (min_le_right _ _))
  · have hcont : ContinuousAt (fun s : ℝ => (1 - Real.exp (-s)) / s) t := by
      have h1 : ContinuousAt (fun s : ℝ => 1 - Real.exp (-s)) t := by fun_prop
      exact h1.div continuousAt_id ht
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    simp [einIntegrand, hs]

/-- Exact Poisson harmonic expectation: for `u > 0`,
    `HasSum (fun y => poissonPmf u y * harmonic y) (∫ t in 0..u, einIntegrand t)`. -/
theorem hasSum_poissonPmf_mul_harmonic {u : ℝ} (hu : 0 < u) :
    HasSum (fun y : ℕ => poissonPmf u y * (harmonic y : ℝ))
      (∫ t in (0 : ℝ)..u, einIntegrand t) := by
  -- Step 1: By DCT on `Ioc 0 1`, `∑_{y < N} p_u(y) * (∑_{k < y} s^k) → (1 - e^{-u(1-s)}) / (1 - s)`
  have hdom_int : ∀ s ∈ Ioc (0 : ℝ) 1,
      HasSum (fun y : ℕ => poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k)
        (if s = 1 then u else (1 - Real.exp (-u * (1 - s))) / (1 - s)) := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
      exact poissonPmf_hasSum_mean hu.le
    · simp only [hs1, ↓reduceIte]
      have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
      have hgeom : ∀ y : ℕ, ∑ k ∈ Finset.range y, s ^ k = (1 - s ^ y) / (1 - s) := fun y => by
        have := geom_sum_mul s y
        have h1 : (∑ k ∈ Finset.range y, s ^ k) * (1 - s) = 1 - s ^ y := by linarith
        exact eq_div_of_mul_eq h1ms h1
      simp_rw [hgeom]
      have h1 := poissonPmf_hasSum_one hu.le
      have h2 : HasSum (fun y : ℕ => poissonPmf u y * s ^ y) (Real.exp (-u * (1 - s))) := by
        have hexp := (NormedSpace.expSeries_div_hasSum_exp (u * s)).mul_left (Real.exp (-u))
        have hval : Real.exp (-u) * NormedSpace.exp (u * s) = Real.exp (-u * (1 - s)) := by
          rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring
        rw [hval] at hexp
        refine hexp.congr_fun fun y => ?_
        unfold poissonPmf; rw [mul_pow]; ring
      have hsub := (h1.sub h2).div_const (1 - s)
      refine hsub.congr_fun fun y => ?_
      ring
  have htend : Tendsto (fun N : ℕ => ∫ s in Ioc (0 : ℝ) 1,
      ∑ y ∈ Finset.range N, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k)
      atTop (nhds (∫ s in Ioc (0 : ℝ) 1,
        (if s = 1 then u else (1 - Real.exp (-u * (1 - s))) / (1 - s)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => u) ?_ (integrableOn_const (by simp)) ?_ ?_
    · intro N
      exact (by fun_prop : Continuous (fun s : ℝ =>
        ∑ y ∈ Finset.range N, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k)).aestronglyMeasurable
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hnn : ∀ y : ℕ, 0 ≤ poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k := fun y =>
        mul_nonneg (poissonPmf_nonneg hu.le y)
          (Finset.sum_nonneg fun k _ => pow_nonneg (le_of_lt hs.1) k)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => hnn y)]
      calc ∑ y ∈ Finset.range N, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k
          ≤ ∑ y ∈ Finset.range N, poissonPmf u y * (y : ℝ) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (poissonPmf_nonneg hu.le y)
            calc ∑ k ∈ Finset.range y, s ^ k
                ≤ ∑ _k ∈ Finset.range y, (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ => pow_le_one₀ (le_of_lt hs.1) hs.2
              _ = (y : ℝ) := by simp
        _ ≤ ∑' y : ℕ, poissonPmf u y * (y : ℝ) :=
            (poissonPmf_hasSum_mean hu.le).summable.sum_le_tsum (Finset.range N)
              (fun y _ => mul_nonneg (poissonPmf_nonneg hu.le y) (Nat.cast_nonneg y))
        _ = u := (poissonPmf_hasSum_mean hu.le).tsum_eq
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hdom_int s hs).tendsto_sum_nat
  -- Simplify LHS partial sums
  have hLHS : ∀ N : ℕ,
      ∫ s in Ioc (0 : ℝ) 1, ∑ y ∈ Finset.range N, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k =
      ∑ y ∈ Finset.range N, poissonPmf u y * (harmonic y : ℝ) := by
    intro N
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hsum_int : ∀ (F : Finset ℕ),
        ∫ s in (0 : ℝ)..1, ∑ y ∈ F, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k =
        ∑ y ∈ F, ∫ s in (0 : ℝ)..1, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k := by
      intro F
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F ha ih =>
        simp only [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous (fun s : ℝ => poissonPmf u a * ∑ k ∈ Finset.range a, s ^ k)).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun s : ℝ => ∑ y ∈ F, poissonPmf u y * ∑ k ∈ Finset.range y, s ^ k)).intervalIntegrable _ _), ih]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [intervalIntegral.integral_const_mul, harmonic_eq_integral_geomSum]
  -- Simplify RHS integral via substitution `t = u * (1 - s)`
  have hRHS : ∫ s in Ioc (0 : ℝ) 1,
        (if s = 1 then u else (1 - Real.exp (-u * (1 - s))) / (1 - s)) =
      ∫ t in (0 : ℝ)..u, einIntegrand t := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ s in (0 : ℝ)..1,
        (if s = 1 then u else (1 - Real.exp (-u * (1 - s))) / (1 - s)) =
        ∫ s in (0 : ℝ)..1, u * einIntegrand (u * (1 - s)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      by_cases hs1 : s = 1
      · subst hs1; simp [einIntegrand]
      · have hus : u * (1 - s) ≠ 0 := mul_ne_zero hu.ne' (sub_ne_zero.mpr (Ne.symm hs1))
        simp only [hs1, ↓reduceIte, einIntegrand, hus]
        have hune : u ≠ 0 := hu.ne'
        have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
        rw [show -(u * (1 - s)) = -u * (1 - s) by ring]
        field_simp
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_mul_sub (f := einIntegrand) (a := (0 : ℝ)) (b := 1)
      (c := u) (d := u) hu.ne'
    -- Wait: let's substitute `s ↦ u - u * s = u * (1 - s)` directly via `integral_comp_sub_left` + `integral_comp_mul_left`!
    have h1 : ∫ s in (0 : ℝ)..1, u * einIntegrand (u * (1 - s)) =
        u * ∫ s in (0 : ℝ)..1, einIntegrand (u * (1 - s)) :=
      intervalIntegral.integral_const_mul u _
    have h2 : ∫ s in (0 : ℝ)..1, einIntegrand (u * (1 - s)) =
        ∫ r in (0 : ℝ)..1, einIntegrand (u * r) := by
      have := intervalIntegral.integral_comp_sub_left (fun r => einIntegrand (u * r)) (1 : ℝ) (a := 0) (b := 1)
      simpa using this
    have h3 : ∫ r in (0 : ℝ)..1, einIntegrand (u * r) = u⁻¹ * ∫ t in (0 : ℝ)..u, einIntegrand t := by
      have := intervalIntegral.integral_comp_mul_left (f := einIntegrand) (a := 0) (b := 1) hu.ne'
      simpa [smul_eq_mul, mul_zero, mul_one] using this
    rw [h1, h2, h3, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  simp_rw [hLHS, hRHS] at htend
  have hharm_nn : ∀ y : ℕ, (0 : ℝ) ≤ (harmonic y : ℝ) := fun y => by
    unfold harmonic
    push_cast
    exact Finset.sum_nonneg fun k _ => by positivity
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun y => mul_nonneg (poissonPmf_nonneg hu.le y) (hharm_nn y)) _).mpr htend

/-- Exact Euler–Mascheroni / exponential-integral identity: for all `u > 0`,
    `(∫ t in 0..u, einIntegrand t) - Real.eulerMascheroniConstant = Real.log u + expIntE1 u`. -/
theorem integral_einIntegrand_sub_eulerMascheroni {u : ℝ} (hu : 0 < u) :
    (∫ t in (0 : ℝ)..u, einIntegrand t) - Real.eulerMascheroniConstant =
      Real.log u + expIntE1 u := by
  -- Define `Φ(x) = (∫ t in 0..x, einIntegrand t) - log x - expIntE1 x` for `x > 0`.
  -- Step 1: `Φ` is constant on `Ioi 0` since `Φ'(x) = (1 - e^{-x})/x - 1/x - (-e^{-x}/x) = 0`.
  let Φ : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, einIntegrand t) - Real.log x - expIntE1 x
  have hΦ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hd1 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, einIntegrand t) (einIntegrand x) x :=
      intervalIntegral.integral_hasDerivAt_right (continuous_einIntegrand.intervalIntegrable _ _)
        (continuous_einIntegrand.stronglyMeasurableAtFilter volume (nhds x))
        continuous_einIntegrand.continuousAt
    have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    -- `expIntE1 y = expIntE1 x - ∫ t in x..y, exp(-t) / t` for `y > 0`!
    have hd3 : HasDerivAt expIntE1 (-(Real.exp (-x) / x)) x := by
      have hev : expIntE1 =ᶠ[nhds x] (fun y => expIntE1 x - ∫ t in x..y, Real.exp (-t) / t) := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        have hy_pos : 0 < y := hy
        rcases le_total x y with hxy | hyx
        · have hsplit : Ioi x = Ioc x y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hxy).symm
          have hdisj : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun t ht1 ht2 => by
            exact not_lt_of_ge ht1.2 ht2
          have hint_xy : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioc x y) volume :=
            (integrableOn_exp_neg_div_Ioi hx_pos).mono_set Ioc_subset_Ioi_self
          have hadd : expIntE1 x = (∫ t in Ioc x y, Real.exp (-t) / t) + expIntE1 y := by
            unfold expIntE1; rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_xy (integrableOn_exp_neg_div_Ioi hy_pos)]
          rw [intervalIntegral.integral_of_le hxy]; linarith
        · have hsplit : Ioi y = Ioc y x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hyx).symm
          have hdisj : Disjoint (Ioc y x) (Ioi x) := Set.disjoint_left.mpr fun t ht1 ht2 => by
            exact not_lt_of_ge ht1.2 ht2
          have hint_yx : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioc y x) volume :=
            (integrableOn_exp_neg_div_Ioi hy_pos).mono_set Ioc_subset_Ioi_self
          have hadd : expIntE1 y = (∫ t in Ioc y x, Real.exp (-t) / t) + expIntE1 x := by
            unfold expIntE1; rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_yx (integrableOn_exp_neg_div_Ioi hx_pos)]
          rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx]; linarith
      have hcont_f : ContinuousAt (fun t : ℝ => Real.exp (-t) / t) x :=
        ((Real.continuous_exp.comp continuous_neg).continuousAt).div continuousAt_id hx_pos.ne'
      have hmeas_f : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t) / t) (nhds x) volume :=
        (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).stronglyMeasurable.stronglyMeasurableAtFilter
      have hint_f : IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume x x :=
        IntervalIntegrable.refl
      have hd_int : HasDerivAt (fun y => ∫ t in x..y, Real.exp (-t) / t) (Real.exp (-x) / x) x :=
        intervalIntegral.integral_hasDerivAt_right hint_f hmeas_f hcont_f
      exact ((hasDerivAt_const x (expIntE1 x)).sub hd_int).congr_of_eventuallyEq hev |> fun h => by
        simpa using h
    have hcomb := (hd1.sub hd2).sub hd3
    convert hcomb using 1
    simp only [einIntegrand, hx_pos.ne', ↓reduceIte]
    have hxne : x ≠ 0 := hx_pos.ne'
    field_simp
    ring
  have hΦ_const : ∀ x > 0, Φ x = Φ 1 := by
    have hcont : ContinuousOn Φ (Ioi 0) := fun y hy => (hΦ_deriv y hy).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Ioi 0)) := fun y hy =>
      (hΦ_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn Φ (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont hdiff
      (fun y hy => by rw [(hΦ_deriv y (interior_subset hy)).deriv])
    have hanti : AntitoneOn Φ (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont hdiff
      (fun y hy => by rw [(hΦ_deriv y (interior_subset hy)).deriv])
    intro x hx
    have hx' : x ∈ Ioi (0 : ℝ) := hx
    have h1' : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr zero_lt_one
    rcases le_total x 1 with hx1 | h1x
    · exact le_antisymm (hmono hx' h1' hx1) (hanti hx' h1' hx1)
    · exact le_antisymm (hanti h1' hx' h1x) (hmono h1' hx' h1x)
  -- Step 2: Show `Tendsto (fun n : ℕ => Φ (n + 1)) atTop (nhds Real.eulerMascheroniConstant)`!
  -- Compare `∫_0^{n+1} einIntegrand t dt` with `harmonic (n + 1) = ∫_0^{n+1} (1 - (1 - t/(n+1))^{n+1}) / t dt`!
  have hΦ_lim : Tendsto (fun n : ℕ => Φ ((n + 1 : ℕ) : ℝ)) atTop (nhds Real.eulerMascheroniConstant) := by
    -- `harmonic (n + 1) - log (n + 1) → γ`
    have hharm_lim : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
        atTop (nhds Real.eulerMascheroniConstant) := by
      have h1 := Real.tendsto_harmonic_sub_log_add_one
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact (tendsto_inv_atTop_zero.comp ht).congr fun n => by simp [one_div]
      have hadd := h1.add h2
      simp only [add_zero] at hadd
      refine hadd.congr fun n => ?_
      rw [harmonic_succ, Rat.cast_add]; push_cast; ring
    -- `expIntE1 (n + 1) → 0`
    have hE1_lim : Tendsto (fun n : ℕ => expIntE1 ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero (fun n => expIntE1_nonneg (by positivity))
        (fun n => (expIntE1_le (by positivity)).trans (by
          have hexp : Real.exp (-((n + 1 : ℕ) : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
          exact div_le_div_of_nonneg_right hexp (by positivity))) ?_
      have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact (tendsto_inv_atTop_zero.comp ht).congr fun n => by simp [one_div]
    -- `harmonic (n + 1) - ∫_0^{n+1} einIntegrand t dt → 0` by DCT on `Ioi 0`!
    -- For `t ∈ (0, n+1]`, `0 ≤ e^{-t} - (1 - t/(n+1))^{n+1}` and `((e^{-t} - (1 - t/(n+1))^{n+1}) / t) ≤ min(1, e^{-t}/t) ∈ L^1(0, ∞)`!
    let f_diff : ℕ → ℝ → ℝ := fun n t =>
      if t ≤ ((n + 1 : ℕ) : ℝ) then
        (Real.exp (-t) - (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) / t
      else 0
    have hf_int_eq : ∀ n : ℕ,
        ∫ t in Ioi (0 : ℝ), f_diff n t =
          (harmonic (n + 1) : ℝ) - ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), einIntegrand t := by
      intro n
      set m : ℝ := ((n + 1 : ℕ) : ℝ)
      have hm : 0 < m := by positivity
      -- `∫_{Ioi 0} f_diff n t = ∫_{Ioc 0 m} (e^{-t} - (1 - t/m)^{n+1}) / t`
      have hsupp : ∫ t in Ioi (0 : ℝ), f_diff n t =
          ∫ t in Ioc (0 : ℝ) m, (Real.exp (-t) - (1 - t / m) ^ (n + 1)) / t := by
        have hsplit : Ioi (0 : ℝ) = Ioc 0 m ∪ Ioi m := (Ioc_union_Ioi_eq_Ioi hm.le).symm
        have hdisj : Disjoint (Ioc (0 : ℝ) m) (Ioi m) := Set.disjoint_left.mpr fun t ht1 ht2 =>
          not_lt_of_ge ht1.2 ht2
        have hint_1 : IntegrableOn (f_diff n) (Ioc 0 m) volume := by
          have hcont : ContinuousOn (fun t : ℝ =>
              ((∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) / m) - einIntegrand t) (Icc 0 m) :=
            Continuous.continuousOn (by
              have h1 : Continuous (fun t : ℝ => (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) / m) := by fun_prop
              exact h1.sub continuous_einIntegrand)
          have h1 := (hcont.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
          refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioc
          have ht0 : t ≠ 0 := ne_of_gt ht.1
          have htm : t ≤ ((n + 1 : ℕ) : ℝ) := ht.2
          simp only [f_diff, htm, ↓reduceIte, einIntegrand, ht0]
          have hgeom : (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) * (t / m) =
              1 - (1 - t / m) ^ (n + 1) := by
            have := geom_sum_mul (1 - t / m) (n + 1)
            linarith
          have hmne : m ≠ 0 := hm.ne'
          have hsum_eq : (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) / m =
              (1 - (1 - t / m) ^ (n + 1)) / t := by
            rw [div_eq_div_iff hmne ht0]
            have : (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) * t =
                ((∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) * (t / m)) * m := by field_simp
            rw [this, hgeom]
          rw [hsum_eq]; dsimp only [m]; field_simp; ring
        have hint_2 : IntegrableOn (f_diff n) (Ioi m) volume := by
          refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi m) volume).congr_fun
            (fun t ht => ?_) measurableSet_Ioi
          have hnot : ¬ (t ≤ ((n + 1 : ℕ) : ℝ)) := not_le.mpr ht
          dsimp only [f_diff]; rw [if_neg hnot]
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_1 hint_2]
        have hzero : ∫ t in Ioi m, f_diff n t = 0 := by
          have hcongr : ∫ t in Ioi m, f_diff n t = ∫ _t in Ioi m, (0 : ℝ) :=
            setIntegral_congr_fun measurableSet_Ioi fun t (ht : m < t) => by
              have hnot : ¬ (t ≤ ((n + 1 : ℕ) : ℝ)) := not_le.mpr ht
              dsimp only [f_diff]; rw [if_neg hnot]
          rw [hcongr, integral_zero]
        rw [hzero, add_zero]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
          have hle : t ≤ ((n + 1 : ℕ) : ℝ) := ht.2
          dsimp only [f_diff]; rw [if_pos hle]
      rw [hsupp, ← intervalIntegral.integral_of_le hm.le]
      -- On `(0, m]`, `(e^{-t} - (1 - t/m)^{n+1}) / t = (∑_{k < n+1} (1 - t/m)^k) / m - einIntegrand t`
      have hcongr_int : ∫ t in (0 : ℝ)..m, (Real.exp (-t) - (1 - t / m) ^ (n + 1)) / t =
          ∫ t in (0 : ℝ)..m, ((∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) / m - einIntegrand t) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hae0] with t ht0 _
        simp only [einIntegrand, ht0, ↓reduceIte]
        have hgeom : (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) * (t / m) =
            1 - (1 - t / m) ^ (n + 1) := by
          have := geom_sum_mul (1 - t / m) (n + 1); linarith
        have hmne : m ≠ 0 := hm.ne'
        have hsum_eq : (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) / m =
            (1 - (1 - t / m) ^ (n + 1)) / t := by
          rw [div_eq_div_iff hmne ht0]
          have : (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) * t =
              ((∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) * (t / m)) * m := by field_simp
          rw [this, hgeom]
        rw [hsum_eq]; ring
      rw [hcongr_int, intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun t : ℝ => (∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k) / m)).intervalIntegrable _ _)
        (continuous_einIntegrand.intervalIntegrable _ _)]
      congr 1
      -- Show `∫ t in 0..m, (∑ k < n+1, (1 - t/m)^k) / m = harmonic (n + 1)`
      rw [harmonic_eq_integral_geomSum (n + 1), intervalIntegral.integral_div]
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (1 - s) ^ k) (a := 0) (b := m) (inv_ne_zero hm.ne')
      have hsub1 : ∫ t in (0 : ℝ)..m, ∑ k ∈ Finset.range (n + 1), (1 - t / m) ^ k =
          m * ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1), (1 - s) ^ k := by
        simp only [smul_eq_mul, inv_inv, mul_zero, inv_mul_cancel₀ hm.ne'] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun t _ => by simp [div_eq_inv_mul]
      have hflip : ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1), (1 - s) ^ k =
          ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1), s ^ k := by
        simpa using intervalIntegral.integral_comp_sub_left
          (fun s : ℝ => ∑ k ∈ Finset.range (n + 1), s ^ k) (1 : ℝ) (a := 0) (b := 1)
      rw [hsub1, hflip, mul_div_cancel_left₀ _ hm.ne']
    -- Apply DCT to `f_diff n` on `Ioi 0` with bound `bound t = if t ≤ 1 then 1 else Real.exp (-t) / t`
    let bnd : ℝ → ℝ := fun t => if t ≤ 1 then 1 else Real.exp (-t) / t
    have hbnd_int : IntegrableOn bnd (Ioi 0) volume := by
      have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun t ht1 ht2 =>
        not_lt_of_ge ht1.2 ht2
      rw [hsplit, integrableOn_union]
      constructor
      · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
          (fun t ht => by dsimp only [bnd]; rw [if_pos ht.2]) measurableSet_Ioc
      · refine (integrableOn_exp_neg_div_Ioi zero_lt_one).congr_fun
          (fun t ht => by dsimp only [bnd]; rw [if_neg (not_le.mpr ht)]) measurableSet_Ioi
    have hdiff_lim : Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), f_diff n t) atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), f_diff n t) atTop
          (nhds (∫ _t in Ioi (0 : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence bnd ?_ hbnd_int ?_ ?_
        · intro n
          refine Measurable.aestronglyMeasurable ?_
          dsimp [f_diff]
          exact Measurable.ite (measurableSet_Iic) (by fun_prop) measurable_const
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          dsimp [f_diff, bnd]
          split_ifs with htm ht1 ht1
          · -- `t ≤ n + 1` and `t ≤ 1`: `0 ≤ (e^{-t} - (1 - t/(n+1))^{n+1}) / t ≤ 1`
            have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h1 : 0 ≤ 1 - t / ((n + 1 : ℕ) : ℝ) := by
              rw [sub_nonneg, div_le_one hm]; exact htm
            have h2 : (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp (-t) := by
              have ha := Real.add_one_le_exp (-t / ((n + 1 : ℕ) : ℝ))
              have hpow := pow_le_pow_left₀ h1 (by linarith [show 1 - t / ((n + 1 : ℕ) : ℝ) = -t / ((n + 1 : ℕ) : ℝ) + 1 by ring]) (n + 1)
              rw [← Real.exp_nat_mul] at hpow
              have hmul : ((n + 1 : ℕ) : ℝ) * (-t / ((n + 1 : ℕ) : ℝ)) = -t := by field_simp
              rwa [hmul] at hpow
            have hnn : 0 ≤ (Real.exp (-t) - (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) / t :=
              div_nonneg (sub_nonneg.mpr h2) ht_pos.le
            rw [abs_of_nonneg hnn, div_le_one ht_pos]
            -- `e^{-t} - (1 - t/(n+1))^{n+1} ≤ 1 - (1 - t) = t` (Bernoulli's inequality!)
            have hbern : 1 - t ≤ (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
              have h_b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(t / ((n + 1 : ℕ) : ℝ)) by
                have : t / ((n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hm).mpr htm
                linarith) (n + 1)
              have hcalc : 1 + ((n + 1 : ℕ) : ℝ) * -(t / ((n + 1 : ℕ) : ℝ)) = 1 - t := by field_simp; ring
              have hcalc2 : 1 + -(t / ((n + 1 : ℕ) : ℝ)) = 1 - t / ((n + 1 : ℕ) : ℝ) := by ring
              rw [hcalc, hcalc2] at h_b
              exact h_b
            have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            linarith
          · -- `t ≤ n + 1` and `1 < t`: `0 ≤ (e^{-t} - (1 - t/(n+1))^{n+1}) / t ≤ e^{-t} / t`
            have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h1 : 0 ≤ 1 - t / ((n + 1 : ℕ) : ℝ) := by
              rw [sub_nonneg, div_le_one hm]; exact htm
            have h2 : (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp (-t) := by
              have ha := Real.add_one_le_exp (-t / ((n + 1 : ℕ) : ℝ))
              have hpow := pow_le_pow_left₀ h1 (by linarith [show 1 - t / ((n + 1 : ℕ) : ℝ) = -t / ((n + 1 : ℕ) : ℝ) + 1 by ring]) (n + 1)
              rw [← Real.exp_nat_mul] at hpow
              have hmul : ((n + 1 : ℕ) : ℝ) * (-t / ((n + 1 : ℕ) : ℝ)) = -t := by field_simp
              rwa [hmul] at hpow
            have hnn : 0 ≤ (Real.exp (-t) - (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) / t :=
              div_nonneg (sub_nonneg.mpr h2) ht_pos.le
            rw [abs_of_nonneg hnn]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h1 (n + 1)]) ht_pos.le
          · simp
          · simp; exact div_nonneg (Real.exp_pos _).le ht_pos.le
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht_pos : 0 < t := ht
          -- `(1 - t / (n + 1))^{n + 1} → exp (-t)` via `log (1 - x) ∈ [-x - x^2, -x]` for `0 ≤ x ≤ 1/2`!
          have hexp_lim : Tendsto (fun n : ℕ => (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop (nhds (Real.exp (-t))) := by
            have hlog_lim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.log (1 - t / ((n + 1 : ℕ) : ℝ)))
                atTop (nhds (-t)) := by
              rw [← tendsto_sub_nhds_zero_iff]
              refine squeeze_zero_norm' (a := fun n : ℕ => 2 * t ^ 2 / ((n + 1 : ℕ) : ℝ)) ?_ ?_
              · filter_upwards [eventually_ge_atTop (Nat.ceil (2 * t))] with n hn
                have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
                have h2t : 2 * t ≤ ((n + 1 : ℕ) : ℝ) := by
                  have h1 : 2 * t ≤ (Nat.ceil (2 * t) : ℝ) := Nat.le_ceil _
                  have h2 : (Nat.ceil (2 * t) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  push_cast; linarith
                set x := t / ((n + 1 : ℕ) : ℝ)
                have hx0 : 0 < x := div_pos ht_pos hm
                have hx12 : x ≤ 1 / 2 := by dsimp [x]; rw [div_le_iff₀ hm]; linarith
                have h1mx : 1 / 2 ≤ 1 - x := by linarith
                have hup : Real.log (1 - x) ≤ -x := by
                  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)]
                have hlo : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
                  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - x by linarith))
                  rw [Real.log_inv] at hinv
                  -- `(1 - x)⁻¹ - 1 = x / (1 - x) ≤ x + 2 x^2` since `x / (1 - x) - x = x^2 / (1 - x) ≤ 2 x^2`!
                  have hfrac : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
                    have h1 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
                      have hne : 1 - x ≠ 0 := by linarith
                      field_simp; ring
                    rw [h1, div_le_iff₀ (show 0 < 1 - x by linarith)]
                    nlinarith
                  linarith
                rw [Real.norm_eq_abs, abs_le]
                have hmx : ((n + 1 : ℕ) : ℝ) * x = t := mul_div_cancel₀ t hm.ne'
                have hmx2 : ((n + 1 : ℕ) : ℝ) * (2 * x ^ 2) = 2 * t ^ 2 / ((n + 1 : ℕ) : ℝ) := by
                  dsimp [x]; field_simp
                constructor
                · nlinarith
                · nlinarith
              · have ht' : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
                  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
                have hinv := (tendsto_inv_atTop_zero.comp ht').const_mul (2 * t ^ 2)
                simp only [mul_zero] at hinv
                exact hinv.congr fun n => by simp [div_eq_mul_inv]
            refine (Real.continuous_exp.tendsto (-t) |>.comp hlog_lim).congr' ?_
            filter_upwards [eventually_ge_atTop (Nat.ceil (2 * t))] with n hn
            have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h2t : 2 * t ≤ ((n + 1 : ℕ) : ℝ) := by
              have h1 : 2 * t ≤ (Nat.ceil (2 * t) : ℝ) := Nat.le_ceil _
              have h2 : (Nat.ceil (2 * t) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              push_cast; linarith
            have h1mx : 0 < 1 - t / ((n + 1 : ℕ) : ℝ) := by
              rw [sub_pos, div_lt_one hm]; linarith
            simp only [Function.comp_apply]
            rw [← Real.log_pow, Real.exp_log (pow_pos h1mx _)]
          have hquot_lim : Tendsto (fun n : ℕ => (Real.exp (-t) - (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) / t)
              atTop (nhds 0) := by
            have h := ((tendsto_const_nhds (x := Real.exp (-t))).sub hexp_lim).div_const t
            simpa only [sub_self, zero_div] using h
          refine hquot_lim.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil t)] with n hn
          have htm : t ≤ ((n + 1 : ℕ) : ℝ) := by
            have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
            have h2 : (Nat.ceil t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            push_cast; linarith
          dsimp only [f_diff]; rw [if_pos htm]
      simpa using hlim
    -- Combine: `Φ (n + 1) = (harmonic (n + 1) - log (n + 1)) - (∫ f_diff n) - expIntE1 (n + 1) → γ`
    have hcomb := (hharm_lim.sub hdiff_lim).sub hE1_lim
    simp only [sub_zero] at hcomb
    refine hcomb.congr fun n => ?_
    rw [hf_int_eq n]
    dsimp [Φ]; ring
  have hΦ1 : Φ 1 = Real.eulerMascheroniConstant :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hΦ_const ((n + 1 : ℕ) : ℝ) (by positivity)).symm) hΦ_lim
  have hΦu := hΦ_const u hu
  rw [hΦ1] at hΦu
  dsimp [Φ] at hΦu
  linarith

/-! ### Part 3: Exact Modified Digamma KL Identity (Lemma 2, Part 2, eqs. (8)–(9)) -/

/-- **Lemma 2 (Part 2, eq. (8)):**
    For every `u > 0`,
    `HasSum (fun y : ℕ => poissonPmf u y * log (poissonPmf u y / digammaWeight y)) (digammaDualGap u)`. -/
theorem lemma2_part2_digamma_KL {u : ℝ} (hu : 0 < u) :
    HasSum (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / digammaWeight y))
      (digammaDualGap u) := by
  -- For `y = 0`: `p_u(0) log(p_u(0) / q(0)) = e^{-u} (1 - u)`.
  -- For `y = k + 1`: `log(p_u(k+1) / q(k+1)) = -u + (k+1) log u - (k+1) ψ(k+1) + (k+1)`
  --   `= -u + (k+1) (log u + 1 - (H_k - γ))`.
  -- Using `p_u(k+1) * (k+1) = u * p_u(k)`, the shifted sum over `k` is:
  --   `u * (log u + 1 + γ - ∑' k, p_u(k) H_k) = u * (log u + 1 + γ - (log u + E₁(u) + γ)) = u - u E₁(u)`!
  -- Plus `-u` from `∑' y, p_u(y) * (-u)` and `+ e^{-u}` from the `y = 0` term gives `e^{-u} - u E₁(u)`!
  have h1 : HasSum (fun y : ℕ => poissonPmf u y * (-u)) (-u) := by
    simpa using (poissonPmf_hasSum_one hu.le).mul_right (-u)
  have h2 : HasSum (fun y : ℕ => if y = 0 then Real.exp (-u) else 0) (Real.exp (-u)) :=
    hasSum_ite_eq 0 (Real.exp (-u))
  -- Shifted term for `y ≥ 1`: `p_u(y) * y * (log u + 1 + γ - H_{y-1})`
  have h3_shift : HasSum (fun k : ℕ => poissonPmf u k * (u * (Real.log u + 1 + Real.eulerMascheroniConstant - (harmonic k : ℝ))))
      (u * (1 - expIntE1 u)) := by
    have hconst : HasSum (fun k : ℕ => poissonPmf u k * (u * (Real.log u + 1 + Real.eulerMascheroniConstant)))
        (u * (Real.log u + 1 + Real.eulerMascheroniConstant)) := by
      simpa using (poissonPmf_hasSum_one hu.le).mul_right (u * (Real.log u + 1 + Real.eulerMascheroniConstant))
    have hharm := (hasSum_poissonPmf_mul_harmonic hu).mul_left u
    have hsub := hconst.sub hharm
    have hval : u * (Real.log u + 1 + Real.eulerMascheroniConstant) -
        u * ∫ t in (0 : ℝ)..u, einIntegrand t = u * (1 - expIntE1 u) := by
      have hid := integral_einIntegrand_sub_eulerMascheroni hu
      nlinarith [hid]
    rw [hval] at hsub
    refine hsub.congr_fun fun k => by ring
  have h3 : HasSum (fun y : ℕ =>
      if y = 0 then 0
      else poissonPmf u y * ((y : ℝ) * (Real.log u + 1 + Real.eulerMascheroniConstant - (harmonic (y - 1) : ℝ))))
      (u * (1 - expIntE1 u)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
    refine h3_shift.congr_fun fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    -- `poissonPmf u (k + 1) * (k + 1) = u * poissonPmf u k`
    have hshift : poissonPmf u (k + 1) * ((k + 1 : ℕ) : ℝ) = u * poissonPmf u k := by
      unfold poissonPmf
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    symm
    calc poissonPmf u k * (u * (Real.log u + 1 + Real.eulerMascheroniConstant - ↑(harmonic k)))
        = (u * poissonPmf u k) * (Real.log u + 1 + Real.eulerMascheroniConstant - ↑(harmonic k)) := by ring
      _ = (poissonPmf u (k + 1) * ((k + 1 : ℕ) : ℝ)) * (Real.log u + 1 + Real.eulerMascheroniConstant - ↑(harmonic k)) := by
          rw [← hshift]
      _ = poissonPmf u (k + 1) * (((k + 1 : ℕ) : ℝ) * (Real.log u + 1 + Real.eulerMascheroniConstant - ↑(harmonic k))) := by
          ring
  have htot := (h1.add h2).add h3
  have hval_tot : -u + Real.exp (-u) + u * (1 - expIntE1 u) = digammaDualGap u := by
    unfold digammaDualGap
    simp only [hu.ne', ↓reduceIte]
    ring
  rw [hval_tot] at htot
  refine htot.congr_fun fun y => ?_
  cases y with
  | zero =>
    simp only [↓reduceIte, add_zero, poissonPmf, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, digammaWeight]
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, Nat.add_sub_cancel]
    have hpsi : realDigamma ((k + 1 : ℕ) : ℝ) = (harmonic k : ℝ) - Real.eulerMascheroniConstant := by
      unfold realDigamma
      have hd := Complex.digamma_nat_add_one k
      have hcast : (((k + 1 : ℕ) : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      rw [hcast, hd]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.ratCast_re]
    unfold poissonPmf digammaWeight
    have hdiv : Real.exp (-u) * u ^ (k + 1) / ((k + 1).factorial : ℝ) /
        (Real.exp (((k + 1 : ℕ) : ℝ) * realDigamma ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) /
          ((k + 1).factorial : ℝ)) =
        Real.exp (-u) * u ^ (k + 1) /
          Real.exp (((k + 1 : ℕ) : ℝ) * realDigamma ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      exact div_div_div_cancel_right₀ hfac _ _
    rw [hdiv, Real.log_div (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hu _).ne', Real.log_exp, Real.log_exp,
      Real.log_pow, hpsi]
    ring

/-- At `u = 0`, `∑' y, p_0(y) log(p_0(y) / q(y)) = 1 = digammaDualGap 0`. -/
theorem lemma2_part2_digamma_KL_zero :
    HasSum (fun y : ℕ => poissonPmf 0 y * Real.log (poissonPmf 0 y / digammaWeight y))
      (digammaDualGap 0) := by
  have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have h0 : digammaDualGap 0 = 1 := by simp [digammaDualGap]
  rw [h0]
  refine h.congr_fun fun y => ?_
  cases y with
  | zero =>
    simp [poissonPmf_zero_zero, digammaWeight, Real.log_div, Real.log_exp]
  | succ k =>
    simp [poissonPmf_zero_succ]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
