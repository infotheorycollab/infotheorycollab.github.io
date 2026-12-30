import InfoTheory.PaperProofs.SibsonLargeOrderSupport.DualBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Theorem 1: Large-Order Sibson Capacity Expansion and Unique Input Selection (`thm:main`)

Implements Steps 3–5 of the proof of Theorem 1 (`thm:main`):

* `ValidSet.BAlpha_upper_for_convergent_feasible`: applying \eqref{eq:dual} to `b = q + ε`
  and sending `ε ↓ 0` yields `B_α(μ_α) ≤ -∫_K log q dτ + δ` eventually for any weakly
  convergent feasible family.
* `ValidSet.BAlpha_feasible_upper_uniform`: compactness of `feasibleSet K P` lifts this
  upper bound uniformly to any feasible family.
* `ValidSet.capacity_expansion` & `ValidSet.muStar_shortfall_zero` (Step 3):
  `C_α = L - (𝔼_0[k(Y_0)] / 2) (log α / α) + (L + D) / α + o(1 / α)` and
  `C_α - I_α(μ_*) = o(1 / α)`.
* `ValidSet.BAlpha_tendsto_of_shortfall_zero` (Step 4): `α (C_α - I_α(μ_α)) → 0`
  implies `B_α(μ_α) → -∫_K log q dτ`.
* `ValidSet.weak_selection_of_shortfall_zero` (Step 5): every feasible family `{μ_α}`
  with `α (C_α - I_α(μ_α)) → 0` converges weakly to `μ_*`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

/-! ### 1. Step 3 Helper: Upper Bound at `b = q + ε` and Compactness Lift -/

/-- Applying \eqref{eq:dual} to `b = q + ε` and sending `ε ↓ 0` gives
`B_α(μ_α) ≤ -∫_K log q dτ + δ` eventually for any weakly convergent feasible family `μ_α ⇒ μ`. -/
lemma BAlpha_upper_for_convergent_feasible (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ)) (hμ_feas : μ ∈ K.feasibleSet P) :
    ∀ δ > 0, ∀ᶠ i in l,
      K.BAlpha (α i) (μs i) ≤ -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) + δ := by
  intro δ hδ
  have hprops := K.optParams_props hn P hP
  have hq_nn : ∀ x : K.toSet, 0 ≤ K.qFun hn P hP x.1 := fun x =>
    add_nonneg hprops.1 (mul_nonneg hprops.2.1 (sq_nonneg _))
  have hq_cont : Continuous (fun x : K.toSet => K.qFun hn P hP x.1) := by
    unfold qFun; fun_prop
  rcases isCompact_univ.exists_isMaxOn ⟨⟨0, K.zero_mem⟩, trivial⟩ hq_cont.continuousOn with ⟨xmax, _, hmax⟩
  set qMax : ℝ := K.qFun hn P hP xmax.1
  have hq_le : ∀ x : K.toSet, K.qFun hn P hP x.1 ≤ qMax := fun x => hmax trivial
  have hqMax_nn : 0 ≤ qMax := hq_nn xmax
  -- `∫_K log(q + ε) dτ → ∫_K log q dτ` as `ε ↓ 0` by DCT!
  have hlog_lim : Tendsto (fun ε : ℝ => ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1 + ε) ∂K.tau)
      (𝓝[>] 0) (nhds (∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau)) := by
    have hq_pos_ae : ∀ᵐ x : K.toSet ∂K.tau, 0 < K.qFun hn P hP x.1 := by
      filter_upwards [compl_mem_ae_iff.mpr (K.tau_singleton_zero hn)] with x hx
      have hx0 : x.1 ≠ 0 := fun h0 => hx (Subtype.ext h0)
      exact hprops.2.2.2.2.1 x.1 hx0
    have hbound_int : Integrable (fun x : K.toSet =>
        |Real.log (K.qFun hn P hP x.1)| + |Real.log (qMax + 1)|) K.tau :=
      (K.integrable_log_qFun hn P hP).abs.add (integrable_const _)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : K.toSet => |Real.log (K.qFun hn P hP x.1)| + |Real.log (qMax + 1)|) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (Real.measurable_log.comp (hq_cont.measurable.add measurable_const)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [hq_pos_ae] with x hqx
      rw [Real.norm_eq_abs, abs_le]
      have hlo : Real.log (K.qFun hn P hP x.1) ≤ Real.log (K.qFun hn P hP x.1 + ε) :=
        Real.log_le_log hqx (by linarith [hε.1])
      have hhi : Real.log (K.qFun hn P hP x.1 + ε) ≤ Real.log (qMax + 1) :=
        Real.log_le_log (by linarith [hε.1]) (by linarith [hq_le x, hε.2])
      exact ⟨by linarith [neg_abs_le (Real.log (K.qFun hn P hP x.1)), abs_nonneg (Real.log (qMax + 1))],
        by linarith [le_abs_self (Real.log (qMax + 1)), abs_nonneg (Real.log (K.qFun hn P hP x.1))]⟩
    · filter_upwards [hq_pos_ae] with x hqx
      have hcont : ContinuousAt (fun ε : ℝ => Real.log (K.qFun hn P hP x.1 + ε)) 0 :=
        (Real.continuousAt_log (by simpa using hqx.ne')).comp
          (continuous_const.add continuous_id).continuousAt
      have h1 := hcont.continuousWithinAt (s := Ioi (0 : ℝ))
      simpa using h1.tendsto
  have hε_ex := ((hlog_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 3))).and
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 3))).exists
  rcases hε_ex with ⟨ε, hε_log, hε_pos, hε_lt⟩
  rw [Real.dist_eq, abs_lt] at hε_log
  have hdual := K.BAlpha_facewise_upper_bound hα_top hconv
    (b := fun x : K.toSet => K.qFun hn P hP x.1 + ε) (hq_cont.add continuous_const)
    (fun x => by linarith [hq_nn x]) (δ / 3) (by positivity)
  have hint_q : ∫ x : K.toSet, (K.qFun hn P hP x.1 + ε) ∂(μ : Measure K.toSet) ≤ K.envJ + ε := by
    have hint1 : Integrable (fun x : K.toSet => K.qFun hn P hP x.1) (μ : Measure K.toSet) :=
      hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hint1 (integrable_const ε), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith [K.integral_qFun_le hn P hP hμ_feas]
  filter_upwards [hdual] with i hi
  linarith

/-- Uniform upper bound on `B_α(μ_α)` for any eventually feasible family `{μ_α}` along `α → ∞`,
by compactness of `K.feasibleSet P`. -/
lemma BAlpha_feasible_upper_uniform (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} (hfeas : ∀ᶠ i in l, μs i ∈ K.feasibleSet P) :
    ∀ δ > 0, ∀ᶠ i in l,
      K.BAlpha (α i) (μs i) ≤ -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) + δ := by
  intro δ hδ
  by_contra hnot
  -- Let `S = {i | μs i ∈ feasibleSet P ∧ -∫ log q dτ + δ < B_α(μ_α)}`, which is `Frequently` in `l`
  let S : Set ι := {i | μs i ∈ K.feasibleSet P ∧
    -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) + δ < K.BAlpha (α i) (μs i)}
  have hS_freq : ∃ᶠ i in l, i ∈ S := by
    rw [Filter.frequently_iff]
    intro U hU
    by_contra hnone
    push Not at hnone
    apply hnot
    filter_upwards [hfeas, hU] with i hfi hiU
    by_contra hgt
    push Not at hgt
    exact hnone i hiU ⟨hfi, hgt⟩
  let lS : Filter ι := l ⊓ 𝓟 S
  haveI : lS.NeBot := Filter.frequently_iff_neBot.mp hS_freq
  have hmem_feas : ∀ᶠ i in lS, μs i ∈ K.feasibleSet P :=
    Filter.mem_inf_of_right (fun i hi => hi.1)
  rcases (K.isCompact_feasibleSet P).exists_clusterPt (f := Filter.map μs lS)
    (Filter.le_principal_iff.mpr hmem_feas) with ⟨μ, hμ_feas, hcl⟩
  -- Pull back to a `NeBot` filter `l' = lS ⊓ comap μs (nhds μ)` along which `μs ⇒ μ` and `α → ∞`!
  let l' : Filter ι := lS ⊓ Filter.comap μs (nhds μ)
  have : l'.NeBot := by
    rw [Filter.neBot_iff]; intro hbot
    rcases Filter.mem_inf_iff.mp (Filter.empty_mem_iff_bot.mpr hbot) with ⟨A, hA, B, hB, hAB⟩
    rcases Filter.mem_comap.mp hB with ⟨U, hU, hUB⟩
    have h1 : (U ∩ μs '' A).Nonempty :=
      hcl.nonempty_of_mem (Filter.inter_mem_inf hU (Filter.image_mem_map hA))
    rcases h1 with ⟨_, hyU, i, hiA, rfl⟩
    exact Set.notMem_empty i (hAB ▸ ⟨hiA, hUB hyU⟩)
  have hα_top' : Tendsto α l' atTop := hα_top.mono_left (inf_le_left.trans inf_le_left)
  have hconv' : Tendsto μs l' (nhds μ) := tendsto_comap.mono_left inf_le_right
  have hup := K.BAlpha_upper_for_convergent_feasible hn P hP hα_top' hconv' hμ_feas (δ / 2) (by positivity)
  have hlow : ∀ᶠ i in l', -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) + δ < K.BAlpha (α i) (μs i) :=
    Filter.mem_inf_of_left (Filter.mem_inf_of_right fun i hi => hi.2)
  rcases (hup.and hlow).exists with ⟨i, h1, h2⟩
  linarith

/-! ### 2. Step 3: Capacity Expansion \eqref{eq:expansion}–\eqref{eq:constant} and `o(1/α)` Optimality of `μ_*` -/

/-- Helper: from `B_α(ν_α) → -∫ log q dτ`, deduce the second-order expansion of `I_α(ν_α)`! -/
lemma IAlpha_expansion_of_BAlpha_tendsto (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {νs : ι → ProbabilityMeasure K.toSet}
    (hB : Tendsto (fun i => K.BAlpha (α i) (νs i)) l
      (nhds (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau)))) :
    Tendsto (fun i => α i * (K.IAlpha (α i) (νs i) -
        (K.maxLeakage - (K.meanDim / 2) * (Real.log (α i) / α i) +
          (K.maxLeakage + K.orderOneConst hn P hP) / α i))) l (nhds 0) := by
  have hJ_pos : 0 < K.envJ := K.envJ_pos
  -- Write `δ_i = F_α(ν_i) / J - 1`
  let δ : ι → ℝ := fun i => K.FAlpha (α i) (νs i) / K.envJ - 1
  -- Exact identity: `α i * δ i + (meanDim / 2) * log (α i) - D = J⁻¹ * (B_α(ν_i) + ∫ log q dτ) → 0`
  have hδ_asymp : Tendsto (fun i =>
      α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP) l (nhds 0) := by
    have hlim : Tendsto (fun i => K.envJ⁻¹ * (K.BAlpha (α i) (νs i) +
        ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau)) l (nhds 0) := by
      have h1 := (hB.add (tendsto_const_nhds (x := ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau))).const_mul K.envJ⁻¹
      simpa using h1
    refine hlim.congr' ?_
    filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hαpos
    have hsplit := K.integral_log_DAlpha_sub_log_q_eq hn P hP hαpos
    dsimp only [δ]
    have h1 : K.BAlpha (α i) (νs i) + ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau =
        α i * (K.FAlpha (α i) (νs i) - K.envJ) -
          K.envJ * (-(K.meanDim / 2) * Real.log (α i) + K.orderOneConst hn P hP) := by
      unfold BAlpha; linarith
    rw [h1]
    field_simp [hJ_pos.ne']
    ring
  -- Deduce `δ i → 0` and `α i * (δ i)^2 → 0`!
  have hlog_div : Tendsto (fun i => Real.log (α i) / α i) l (nhds 0) :=
    (show Tendsto (fun a : ℝ => Real.log a / a) atTop (nhds 0) by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hα_top
  have hinv_α : Tendsto (fun i => (1 : ℝ) / α i) l (nhds 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).comp hα_top
  have hδ_zero : Tendsto δ l (nhds 0) := by
    have h1 : Tendsto (fun i =>
        (α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP) * (1 / α i) -
        (K.meanDim / 2) * (Real.log (α i) / α i) + K.orderOneConst hn P hP * (1 / α i)) l (nhds 0) := by
      simpa using ((hδ_asymp.mul hinv_α).sub (hlog_div.const_mul (K.meanDim / 2))).add
        (hinv_α.const_mul (K.orderOneConst hn P hP))
    refine h1.congr' ?_
    filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hαpos
    field_simp [hαpos.ne']
    ring
  have hαδsq_zero : Tendsto (fun i => α i * (δ i) ^ 2) l (nhds 0) := by
    -- `α * δ^2 = (α * δ / log α)^2 * ((log α)^2 / α)` — even simpler:
    -- `α * δ = (α δ + (meanDim/2) log α - D) - (meanDim/2) log α + D`, so `|α δ| ≤ C (1 + log α)` eventually,
    -- hence `α δ^2 = (α δ)^2 / α ≤ 2 C^2 (1 + (log α)^2) / α → 0`!
    have hlog2_div : Tendsto (fun i => (1 + (Real.log (α i)) ^ 2) / α i) l (nhds 0) := by
      have h1 : Tendsto (fun a : ℝ => (1 : ℝ) / a) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
      have h2 : Tendsto (fun a : ℝ => (Real.log a) ^ 2 / a) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have h3 : Tendsto (fun a : ℝ => (1 + (Real.log a) ^ 2) / a) atTop (nhds 0) := by
        simpa [add_div] using h1.add h2
      exact h3.comp hα_top
    set C_δ : ℝ := 1 + |K.orderOneConst hn P hP| + |K.meanDim / 2|
    have hCδ_pos : 0 < C_δ := by positivity
    refine squeeze_zero' ?_ ?_ (by simpa using hlog2_div.const_mul (2 * C_δ ^ 2))
    · filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hαpos
      exact mul_nonneg hαpos.le (sq_nonneg _)
    · filter_upwards [hα_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hδ_asymp.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with i hi1 hball
      have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi1
      rw [Real.dist_eq, sub_zero] at hball
      have hlog_nn : 0 ≤ Real.log (α i) := Real.log_nonneg hi1
      have habs : |α i * δ i| ≤ C_δ * (1 + Real.log (α i)) := by
        have heq : α i * δ i = (α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP) +
            K.orderOneConst hn P hP - (K.meanDim / 2) * Real.log (α i) := by ring
        rw [heq]
        calc _ ≤ |(α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP) +
                K.orderOneConst hn P hP| + |(K.meanDim / 2) * Real.log (α i)| := abs_sub _ _
          _ ≤ (|α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP| +
                |K.orderOneConst hn P hP|) + |K.meanDim / 2| * Real.log (α i) := by
              rw [abs_mul, abs_of_nonneg hlog_nn]; gcongr; exact abs_add_le _ _
          _ ≤ (1 + |K.orderOneConst hn P hP|) + |K.meanDim / 2| * Real.log (α i) := by linarith
          _ ≤ C_δ * (1 + Real.log (α i)) := by
              dsimp only [C_δ]; nlinarith [abs_nonneg (K.orderOneConst hn P hP), abs_nonneg (K.meanDim / 2)]
      have hsq : (α i * δ i) ^ 2 ≤ 2 * C_δ ^ 2 * (1 + (Real.log (α i)) ^ 2) := by
        have h1 : (α i * δ i) ^ 2 ≤ (C_δ * (1 + Real.log (α i))) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (α i * δ i)]) habs
        have h2 : (1 + Real.log (α i)) ^ 2 ≤ 2 * (1 + (Real.log (α i)) ^ 2) := by
          nlinarith [sq_nonneg (1 - Real.log (α i))]
        nlinarith [sq_nonneg C_δ]
      calc α i * (δ i) ^ 2 = (α i * δ i) ^ 2 / α i := by field_simp [hαpos.ne']
        _ ≤ (2 * C_δ ^ 2 * (1 + (Real.log (α i)) ^ 2)) / α i := div_le_div_of_nonneg_right hsq hαpos.le
        _ = 2 * C_δ ^ 2 * ((1 + (Real.log (α i)) ^ 2) / α i) := by ring
  -- Also `α i * (log (1 + δ i) - δ i) → 0` since `|log(1 + t) - t| ≤ t^2` for `|t| ≤ 1/2`!
  have hlog_rem : Tendsto (fun i => α i * (Real.log (1 + δ i) - δ i)) l (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hαδsq_zero.const_mul 2)
    filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hδ_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with i hαpos hδhalf
    rw [Real.dist_eq, sub_zero, abs_lt] at hδhalf
    have h1pos : 0 < 1 + δ i := by linarith
    have hup : Real.log (1 + δ i) - δ i ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1pos]
    have hlo : -(2 * (δ i) ^ 2) ≤ Real.log (1 + δ i) - δ i := by
      have hinv : Real.log ((1 + δ i)⁻¹) ≤ (1 + δ i)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1pos)
      rw [Real.log_inv] at hinv
      have h1 : δ i / (1 + δ i) ≤ Real.log (1 + δ i) := by
        have : 1 - (1 + δ i)⁻¹ = δ i / (1 + δ i) := by field_simp [h1pos.ne']; ring
        linarith
      have h2 : δ i - δ i / (1 + δ i) = (δ i) ^ 2 / (1 + δ i) := by field_simp [h1pos.ne']; ring
      have h3 : (δ i) ^ 2 / (1 + δ i) ≤ 2 * (δ i) ^ 2 := by
        rw [div_le_iff₀ h1pos]; nlinarith [sq_nonneg (δ i)]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hαpos.le]
    have habs : |Real.log (1 + δ i) - δ i| ≤ 2 * (δ i) ^ 2 := by
      rw [abs_le]; exact ⟨hlo, by linarith [sq_nonneg (δ i)]⟩
    have hmul := mul_le_mul_of_nonneg_left habs hαpos.le
    linarith
  -- Now expand `α * (I_α(ν_i) - (L - (meanDim/2) (log α / α) + (L + D) / α))`:
  -- `I_α(ν_i) = (α / (α - 1)) * (L + log (1 + δ_i))`
  -- `α * (I_α - L + (meanDim/2) (log α / α) - (L + D) / α)`
  -- `= (α / (α - 1)) * (α * (log (1 + δ_i) - δ_i)) + (α / (α - 1)) * (α δ_i + (meanDim/2) log α - D)`
  --   `+ (1 / (α - 1)) * (L - (meanDim/2) log α + D)`!
  -- Wait: check that algebra!
  -- `α / (α - 1) * (L + log(1+δ)) - L = L / (α - 1) + (α / (α - 1)) * log(1+δ)`.
  -- Multiply by `α`:
  -- `α * (I_α - L) + (meanDim/2) log α - (L + D)`
  -- `= (α / (α - 1)) * L - L + (α / (α - 1)) * (α log(1+δ)) + (meanDim/2) log α - D`
  -- `= L / (α - 1) + (α / (α - 1)) * (α (log(1+δ) - δ)) + (α / (α - 1)) * (α δ + (meanDim/2) log α - D)`
  --   `- (1 / (α - 1)) * ((meanDim/2) log α - D)`!
  -- Every single term goes to `0`!!
  have hratio_one : Tendsto (fun i => α i / (α i - 1)) l (nhds 1) := by
    have h1 : Tendsto (fun a : ℝ => 1 + 1 / (a - 1)) atTop (nhds 1) := by
      have h0 : Tendsto (fun a : ℝ => (1 : ℝ) / (a - 1)) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine (h1.comp hα_top).congr' ?_
    filter_upwards [hα_top.eventually (eventually_gt_atTop (1 : ℝ))] with i hi
    simp only [Function.comp_apply]
    have hsub : α i - 1 ≠ 0 := sub_ne_zero.mpr hi.ne'
    field_simp [hsub]; ring
  have hinv_sub1 : Tendsto (fun i => (1 : ℝ) / (α i - 1)) l (nhds 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id.atTop_add tendsto_const_nhds)).comp hα_top
  have hlog_sub1 : Tendsto (fun i => Real.log (α i) / (α i - 1)) l (nhds 0) := by
    have h1 : Tendsto (fun i => (α i / (α i - 1)) * (Real.log (α i) / α i)) l (nhds 0) := by
      simpa using hratio_one.mul hlog_div
    refine h1.congr' ?_
    filter_upwards [hα_top.eventually (eventually_gt_atTop (1 : ℝ))] with i hi
    have hαpos : 0 < α i := lt_trans zero_lt_one hi
    field_simp [hαpos.ne']
  have htot : Tendsto (fun i =>
      K.maxLeakage * (1 / (α i - 1)) +
      (α i / (α i - 1)) * (α i * (Real.log (1 + δ i) - δ i)) +
      (α i / (α i - 1)) * (α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP) -
      (K.meanDim / 2) * (Real.log (α i) / (α i - 1)) +
      K.orderOneConst hn P hP * (1 / (α i - 1))) l (nhds 0) := by
    have t1 : Tendsto (fun i => K.maxLeakage * (1 / (α i - 1))) l (nhds 0) := by
      simpa using hinv_sub1.const_mul K.maxLeakage
    have t2 : Tendsto (fun i => (α i / (α i - 1)) * (α i * (Real.log (1 + δ i) - δ i))) l (nhds 0) := by
      simpa using hratio_one.mul hlog_rem
    have t3 : Tendsto (fun i => (α i / (α i - 1)) * (α i * δ i + (K.meanDim / 2) * Real.log (α i) - K.orderOneConst hn P hP)) l (nhds 0) := by
      simpa using hratio_one.mul hδ_asymp
    have t4 : Tendsto (fun i => (K.meanDim / 2) * (Real.log (α i) / (α i - 1))) l (nhds 0) := by
      simpa using hlog_sub1.const_mul (K.meanDim / 2)
    have t5 : Tendsto (fun i => K.orderOneConst hn P hP * (1 / (α i - 1))) l (nhds 0) := by
      simpa using hinv_sub1.const_mul (K.orderOneConst hn P hP)
    simpa using (((t1.add t2).add t3).sub t4).add t5
  refine htot.congr' ?_
  filter_upwards [hα_top.eventually (eventually_gt_atTop (1 : ℝ))] with i hi
  have hαpos : 0 < α i := lt_trans zero_lt_one hi
  have hsub : α i - 1 ≠ 0 := sub_ne_zero.mpr hi.ne'
  have hF_pos : 0 < K.FAlpha (α i) (νs i) := K.FAlpha_pos hαpos (νs i)
  have h2pi_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hI_eq : K.IAlpha (α i) (νs i) = (α i / (α i - 1)) * (K.maxLeakage + Real.log (1 + δ i)) := by
    unfold IAlpha maxLeakage
    have h1δ : 1 + δ i = K.FAlpha (α i) (νs i) / K.envJ := by dsimp only [δ]; ring
    rw [h1δ, ← Real.log_mul (div_pos hJ_pos h2pi_pos).ne' (div_pos hF_pos hJ_pos).ne']
    congr 2; field_simp [hJ_pos.ne', h2pi_pos.ne']
  rw [hI_eq]
  field_simp [hαpos.ne', hsub]
  ring

/-- **Theorem 1 (Capacity expansion \eqref{eq:expansion}–\eqref{eq:constant} and `o(1/α)` optimality of `μ_*`):**
1. `C_α = L - (𝔼_0[k(Y_0)] / 2) (log α / α) + (L + D) / α + o(1 / α)`.
2. `C_α - I_α(μ_*) = o(1 / α)`. -/
theorem capacity_expansion_and_muStar_shortfall (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    Tendsto (fun α : ℝ => α * (K.capacity P α -
      (K.maxLeakage - (K.meanDim / 2) * (Real.log α / α) +
        (K.maxLeakage + K.orderOneConst hn P hP) / α))) atTop (nhds 0) ∧
    Tendsto (fun α : ℝ => α * (K.capacity P α - K.IAlpha α (K.muStar hn P hP))) atTop (nhds 0) := by
  classical
  -- Choose a maximizer `μStar_α` for every `α > 1` (and `μ_*` for `α ≤ 1`)
  let μMax : ℝ → ProbabilityMeasure K.toSet := fun α =>
    if h : 1 < α then (K.exists_maximizer P h).choose else K.muStar hn P hP
  have hμMax_feas : ∀ α : ℝ, μMax α ∈ K.feasibleSet P := fun α => by
    dsimp only [μMax]; split_ifs with h
    · exact (K.exists_maximizer P h).choose_spec.1
    · exact K.muStar_mem_feasibleSet hn P hP
  have hμMax_cap : ∀ {α : ℝ}, 1 < α → K.IAlpha α (μMax α) = K.capacity P α := fun {α} h => by
    dsimp only [μMax]; rw [dif_pos h]; exact (K.exists_maximizer P h).choose_spec.2.1
  have hμMax_ge : ∀ {α : ℝ}, 1 < α → ∀ ν ∈ K.feasibleSet P, K.FAlpha α ν ≤ K.FAlpha α (μMax α) := by
    intro α hα ν hν
    have hI : K.IAlpha α ν ≤ K.IAlpha α (μMax α) := by
      dsimp only [μMax]; rw [dif_pos hα]; exact (K.exists_maximizer P hα).choose_spec.2.2 ν hν
    unfold IAlpha at hI
    have hfac : 0 < α / (α - 1) := div_pos (lt_trans zero_lt_one hα) (sub_pos.mpr hα)
    have hlog : Real.log (K.FAlpha α ν / (2 * Real.pi) ^ ((n : ℝ) / 2)) ≤
        Real.log (K.FAlpha α (μMax α) / (2 * Real.pi) ^ ((n : ℝ) / 2)) :=
      le_of_mul_le_mul_left hI hfac
    have hαpos : 0 < α := lt_trans zero_lt_one hα
    have hdiv := (Real.log_le_log_iff (div_pos (K.FAlpha_pos hαpos ν) (by positivity))
      (div_pos (K.FAlpha_pos hαpos _) (by positivity))).mp hlog
    exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2))).mp hdiv
  have hB_muStar_le : ∀ {α : ℝ}, 1 < α →
      K.BAlpha α (K.muStar hn P hP) ≤ K.BAlpha α (μMax α) := fun {α} hα => by
    unfold BAlpha
    have hαpos : 0 < α := lt_trans zero_lt_one hα
    have hF := hμMax_ge hα (K.muStar hn P hP) (K.muStar_mem_feasibleSet hn P hP)
    nlinarith
  -- Both `B_α(μ_*)` and `B_α(μMax α)` converge to `-∫ log q dτ`!
  have hB_muStar_lim : Tendsto (fun α : ℝ => K.BAlpha α (K.muStar hn P hP)) atTop
      (nhds (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlo := K.BAlpha_muStar_lower_liminf hn P hP (δ / 2) (by positivity)
    have hhi := K.BAlpha_feasible_upper_uniform hn P hP tendsto_id
      (Filter.Eventually.of_forall fun _ => K.muStar_mem_feasibleSet hn P hP) (δ / 2) (by positivity)
    filter_upwards [hlo, hhi] with α h1 h2
    dsimp only [id_eq] at h2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hB_max_lim : Tendsto (fun α : ℝ => K.BAlpha α (μMax α)) atTop
      (nhds (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlo := K.BAlpha_muStar_lower_liminf hn P hP (δ / 2) (by positivity)
    have hhi := K.BAlpha_feasible_upper_uniform hn P hP tendsto_id
      (Filter.Eventually.of_forall hμMax_feas) (δ / 2) (by positivity)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlo, hhi] with α hα1 h1 h2
    dsimp only [id_eq] at h2
    have hle := hB_muStar_le hα1
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hexp_max := K.IAlpha_expansion_of_BAlpha_tendsto hn P hP tendsto_id hB_max_lim
  have hexp_muStar := K.IAlpha_expansion_of_BAlpha_tendsto hn P hP tendsto_id hB_muStar_lim
  have hexp_cap : Tendsto (fun α : ℝ => α * (K.capacity P α -
      (K.maxLeakage - (K.meanDim / 2) * (Real.log α / α) +
        (K.maxLeakage + K.orderOneConst hn P hP) / α))) atTop (nhds 0) := by
    refine hexp_max.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα1
    dsimp only [id_eq]
    rw [hμMax_cap hα1]
  refine ⟨hexp_cap, ?_⟩
  have hdiff := hexp_cap.sub hexp_muStar
  rw [sub_self] at hdiff
  refine hdiff.congr (fun α => by dsimp only [Pi.sub_apply, id_eq]; ring)

/-! ### 3. Step 4: Converting `I_α`-Shortfall to `B_α`-Shortfall -/

/-- **Step 4:** If `μ_α ∈ M(K, P)` eventually and `α (C_α - I_α(μ_α)) → 0`, then
`B_α(μ_α) → -∫_K log q dτ`. -/
lemma BAlpha_tendsto_of_shortfall_zero (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet}
    (hfeas : ∀ᶠ i in l, μs i ∈ K.feasibleSet P)
    (hshort : Tendsto (fun i => α i * (K.capacity P (α i) - K.IAlpha (α i) (μs i))) l (nhds 0)) :
    Tendsto (fun i => K.BAlpha (α i) (μs i)) l
      (nhds (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau))) := by
  classical
  have hJ_pos : 0 < K.envJ := K.envJ_pos
  -- Upper bound from `BAlpha_feasible_upper_uniform`, lower bound from `B_α(μ_α^*) - B_α(μ_α) ≤ J * α * (C_α - I_α(μ_α))`!
  let μMax : ℝ → ProbabilityMeasure K.toSet := fun a =>
    if h : 1 < a then (K.exists_maximizer P h).choose else K.muStar hn P hP
  have hμMax_cap : ∀ {a : ℝ}, 1 < a → K.IAlpha a (μMax a) = K.capacity P a := fun {a} h => by
    dsimp only [μMax]; rw [dif_pos h]; exact (K.exists_maximizer P h).choose_spec.2.1
  have hμMax_ge : ∀ {a : ℝ}, 1 < a → ∀ ν ∈ K.feasibleSet P, K.FAlpha a ν ≤ K.FAlpha a (μMax a) := by
    intro a ha ν hν
    have hI : K.IAlpha a ν ≤ K.IAlpha a (μMax a) := by
      dsimp only [μMax]; rw [dif_pos ha]; exact (K.exists_maximizer P ha).choose_spec.2.2 ν hν
    unfold IAlpha at hI
    have hfac : 0 < a / (a - 1) := div_pos (lt_trans zero_lt_one ha) (sub_pos.mpr ha)
    have hlog := le_of_mul_le_mul_left hI hfac
    have hapos : 0 < a := lt_trans zero_lt_one ha
    have hdiv := (Real.log_le_log_iff (div_pos (K.FAlpha_pos hapos ν) (by positivity))
      (div_pos (K.FAlpha_pos hapos _) (by positivity))).mp hlog
    exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2))).mp hdiv
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hhi := K.BAlpha_feasible_upper_uniform hn P hP hα_top hfeas (δ / 2) (by positivity)
  have hlo_muStar := hα_top.eventually (K.BAlpha_muStar_lower_liminf hn P hP (δ / 4) (by positivity))
  have hshort_ev := hshort.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < δ / (4 * K.envJ)))
  filter_upwards [hα_top.eventually (eventually_gt_atTop (1 : ℝ)), hfeas, hhi, hlo_muStar, hshort_ev]
    with i hi1 hfi hup hmuS hsh
  have hαpos : 0 < α i := lt_trans zero_lt_one hi1
  -- `C_α - I_α(μ_α) ≥ (F_α(μ_α^*) - F_α(μ_α)) / J`
  have hF_le : K.FAlpha (α i) (μs i) ≤ K.FAlpha (α i) (μMax (α i)) := hμMax_ge hi1 (μs i) hfi
  have hF_max_le_J : K.FAlpha (α i) (μMax (α i)) ≤ K.envJ := K.FAlpha_le_envJ hαpos (μMax (α i))
  have hF_pos : 0 < K.FAlpha (α i) (μs i) := K.FAlpha_pos hαpos (μs i)
  have hF_max_pos : 0 < K.FAlpha (α i) (μMax (α i)) := K.FAlpha_pos hαpos (μMax (α i))
  have hshort_ge : (K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) / K.envJ ≤
      K.capacity P (α i) - K.IAlpha (α i) (μs i) := by
    rw [← hμMax_cap hi1]
    unfold IAlpha
    have h2pi_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hdiff_log : Real.log (K.FAlpha (α i) (μMax (α i)) / (2 * Real.pi) ^ ((n : ℝ) / 2)) -
        Real.log (K.FAlpha (α i) (μs i) / (2 * Real.pi) ^ ((n : ℝ) / 2)) =
        -Real.log (K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i))) := by
      rw [← Real.log_div (div_pos hF_max_pos h2pi_pos).ne' (div_pos hF_pos h2pi_pos).ne',
          div_div_div_cancel_right₀ h2pi_pos.ne', ← Real.log_inv, inv_div]
    have h1 : 1 - K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i)) ≤
        -Real.log (K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i))) := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hF_pos hF_max_pos)]
    have hfac_ge1 : 1 ≤ α i / (α i - 1) := by
      rw [one_le_div (sub_pos.mpr hi1)]; linarith
    have hdiff_eq : (K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) / K.FAlpha (α i) (μMax (α i)) =
        1 - K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i)) := by
      field_simp [hF_max_pos.ne']
    have hnn : 0 ≤ 1 - K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i)) := by
      rw [sub_nonneg, div_le_one hF_max_pos]; exact hF_le
    calc (K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) / K.envJ
        ≤ (K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) / K.FAlpha (α i) (μMax (α i)) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hF_le) hF_max_pos hF_max_le_J
      _ = 1 - K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i)) := hdiff_eq
      _ ≤ -Real.log (K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i))) := h1
      _ ≤ (α i / (α i - 1)) * (-Real.log (K.FAlpha (α i) (μs i) / K.FAlpha (α i) (μMax (α i)))) :=
          le_mul_of_one_le_left (le_trans hnn h1) hfac_ge1
      _ = _ := by rw [← hdiff_log]; ring
  have hB_gap : K.BAlpha (α i) (μMax (α i)) - K.BAlpha (α i) (μs i) ≤
      K.envJ * (α i * (K.capacity P (α i) - K.IAlpha (α i) (μs i))) := by
    have h1 : K.BAlpha (α i) (μMax (α i)) - K.BAlpha (α i) (μs i) =
        α i * (K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) := by
      unfold BAlpha; ring
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left hshort_ge (mul_nonneg hJ_pos.le hαpos.le)
    have hlhs : K.envJ * α i * ((K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) / K.envJ) =
        α i * (K.FAlpha (α i) (μMax (α i)) - K.FAlpha (α i) (μs i)) := by
      field_simp [hJ_pos.ne']
    linarith
  have hB_muS_le : K.BAlpha (α i) (K.muStar hn P hP) ≤ K.BAlpha (α i) (μMax (α i)) := by
    unfold BAlpha
    have := hμMax_ge hi1 (K.muStar hn P hP) (K.muStar_mem_feasibleSet hn P hP)
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_lt] at hsh
  have hgap_lt : K.envJ * (α i * (K.capacity P (α i) - K.IAlpha (α i) (μs i))) < δ / 4 := by
    have h1 := mul_lt_mul_of_pos_left hsh.2 hJ_pos
    have h2 : K.envJ * (δ / (4 * K.envJ)) = δ / 4 := by field_simp [hJ_pos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 4. Step 5: Variational Identification `μ = μ_*` and Weak Selection -/

/-- **Step 5a (Variational identification):** If `μ_α ⇒ μ ∈ M(K, P)` along `α → ∞` and
`B_α(μ_α) → -∫_K log q dτ`, then `μ = μ_*`. -/
lemma eq_muStar_of_BAlpha_tendsto (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ)) (hμ_feas : μ ∈ K.feasibleSet P)
    (hB : Tendsto (fun i => K.BAlpha (α i) (μs i)) l
      (nhds (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau)))) :
    μ = K.muStar hn P hP := by
  have hprops := K.optParams_props hn P hP
  have hq_nn : ∀ x : K.toSet, 0 ≤ K.qFun hn P hP x.1 := fun x =>
    add_nonneg hprops.1 (mul_nonneg hprops.2.1 (sq_nonneg _))
  have hq_cont : Continuous (fun x : K.toSet => K.qFun hn P hP x.1) := by unfold qFun; fun_prop
  rcases isCompact_univ.exists_isMaxOn ⟨⟨0, K.zero_mem⟩, trivial⟩ hq_cont.continuousOn with ⟨xmax, _, hmax⟩
  set qMax : ℝ := K.qFun hn P hP xmax.1
  have hq_le : ∀ x : K.toSet, K.qFun hn P hP x.1 ≤ qMax := fun x => hmax trivial
  have hq_pos_ae : ∀ᵐ x : K.toSet ∂K.tau, 0 < K.qFun hn P hP x.1 := by
    filter_upwards [compl_mem_ae_iff.mpr (K.tau_singleton_zero hn)] with x hx
    exact hprops.2.2.2.2.1 x.1 (fun h0 => hx (Subtype.ext h0))
  -- Step 5a.1: For every `φ ∈ C(K, ℝ)` and `t : ℝ`, `Ψ_φ(t) ≥ 0`!
  have hPsi_nonneg : ∀ (φ : BoundedContinuousFunction K.toSet ℝ) (t : ℝ),
      0 ≤ (∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet)) -
        K.envJ - t * (∫ x : K.toSet, φ x ∂K.tau) := by
    intro φ t
    -- Apply `BAlpha_facewise_upper_bound` to `b_ε(x) = (q(x) + ε) * exp(t * φ x)` and send `ε ↓ 0`!
    have hlog_lim : Tendsto (fun ε : ℝ => ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1 + ε) ∂K.tau)
        (𝓝[>] 0) (nhds (∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau)) := by
      have hbound_int : Integrable (fun x : K.toSet =>
          |Real.log (K.qFun hn P hP x.1)| + |Real.log (qMax + 1)|) K.tau :=
        (K.integrable_log_qFun hn P hP).abs.add (integrable_const _)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : K.toSet => |Real.log (K.qFun hn P hP x.1)| + |Real.log (qMax + 1)|) ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact (Real.measurable_log.comp (hq_cont.measurable.add measurable_const)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        filter_upwards [hq_pos_ae] with x hqx
        rw [Real.norm_eq_abs, abs_le]
        have hlo := Real.log_le_log hqx (by linarith [hε.1] : K.qFun hn P hP x.1 ≤ K.qFun hn P hP x.1 + ε)
        have hhi := Real.log_le_log (by linarith [hε.1] : 0 < K.qFun hn P hP x.1 + ε)
          (by linarith [hq_le x, hε.2] : K.qFun hn P hP x.1 + ε ≤ qMax + 1)
        exact ⟨by linarith [neg_abs_le (Real.log (K.qFun hn P hP x.1)), abs_nonneg (Real.log (qMax + 1))],
          by linarith [le_abs_self (Real.log (qMax + 1)), abs_nonneg (Real.log (K.qFun hn P hP x.1))]⟩
      · filter_upwards [hq_pos_ae] with x hqx
        have hcont : ContinuousAt (fun ε : ℝ => Real.log (K.qFun hn P hP x.1 + ε)) 0 :=
          (Real.continuousAt_log (by simpa using hqx.ne')).comp
            (continuous_const.add continuous_id).continuousAt
        have h1 := hcont.continuousWithinAt (s := Ioi (0 : ℝ))
        simpa using h1.tendsto
    have hmul_lim : Tendsto (fun ε : ℝ =>
        ∫ x : K.toSet, (K.qFun hn P hP x.1 + ε) * Real.exp (t * φ x) ∂(μ : Measure K.toSet))
        (𝓝[>] 0)
        (nhds (∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet))) := by
      have hint1 : Integrable (fun x : K.toSet => K.qFun hn P hP x.1 * Real.exp (t * φ x)) (μ : Measure K.toSet) :=
        (hq_cont.mul (Real.continuous_exp.comp (continuous_const.mul φ.continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x : K.toSet => Real.exp (t * φ x)) (μ : Measure K.toSet) :=
        (Real.continuous_exp.comp (continuous_const.mul φ.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hlin : Tendsto (fun ε : ℝ =>
          (∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet)) +
          ε * (∫ x : K.toSet, Real.exp (t * φ x) ∂(μ : Measure K.toSet)))
          (𝓝[>] 0)
          (nhds (∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet))) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0))).mul_const _)
      refine hlin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul ε)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    -- For every `ε > 0`, `0 ≤ (∫ (q + ε) e^{t φ} dμ) - J - t ∫ φ dτ + (∫ log q dτ - ∫ log(q + ε) dτ)`!
    have hfor_eps : ∀ ε > 0,
        0 ≤ (∫ x : K.toSet, (K.qFun hn P hP x.1 + ε) * Real.exp (t * φ x) ∂(μ : Measure K.toSet)) -
          K.envJ - t * (∫ x : K.toSet, φ x ∂K.tau) +
          ((∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) -
            (∫ x : K.toSet, Real.log (K.qFun hn P hP x.1 + ε) ∂K.tau)) := by
      intro ε hε
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hdual := K.BAlpha_facewise_upper_bound hα_top hconv
        (b := fun x : K.toSet => (K.qFun hn P hP x.1 + ε) * Real.exp (t * φ x))
        ((hq_cont.add continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul φ.continuous)))
        (fun x => mul_pos (by linarith [hq_nn x]) (Real.exp_pos _)) (δ / 2) (by positivity)
      have hB_ev := hB.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 2))
      rcases (hdual.and hB_ev).exists with ⟨i, hi_up, hi_B⟩
      rw [Real.dist_eq, abs_lt] at hi_B
      have hlog_split : ∫ x : K.toSet, Real.log ((K.qFun hn P hP x.1 + ε) * Real.exp (t * φ x)) ∂K.tau =
          (∫ x : K.toSet, Real.log (K.qFun hn P hP x.1 + ε) ∂K.tau) + t * (∫ x : K.toSet, φ x ∂K.tau) := by
        have hint_l1 : Integrable (fun x : K.toSet => Real.log (K.qFun hn P hP x.1 + ε)) K.tau :=
          ((hq_cont.add continuous_const).log (fun x => (by linarith [hq_nn x] : K.qFun hn P hP x.1 + ε ≠ 0))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_l2 : Integrable (fun x : K.toSet => t * φ x) K.tau :=
          (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_const_mul, ← integral_add hint_l1 hint_l2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.log_mul (by linarith [hq_nn x, hε] : K.qFun hn P hP x.1 + ε ≠ 0) (Real.exp_pos _).ne',
            Real.log_exp]
      rw [hlog_split] at hi_up
      linarith
    have hrhs_lim : Tendsto (fun ε : ℝ =>
        (∫ x : K.toSet, (K.qFun hn P hP x.1 + ε) * Real.exp (t * φ x) ∂(μ : Measure K.toSet)) -
          K.envJ - t * (∫ x : K.toSet, φ x ∂K.tau) +
          ((∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) -
            (∫ x : K.toSet, Real.log (K.qFun hn P hP x.1 + ε) ∂K.tau))) (𝓝[>] 0)
        (nhds ((∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet)) -
          K.envJ - t * (∫ x : K.toSet, φ x ∂K.tau))) := by
      have h1 := ((hmul_lim.sub (tendsto_const_nhds (x := K.envJ))).sub
        (tendsto_const_nhds (x := t * (∫ x : K.toSet, φ x ∂K.tau)))).add
        ((tendsto_const_nhds (x := ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau)).sub hlog_lim)
      simpa using h1
    exact ge_of_tendsto hrhs_lim (eventually_nhdsWithin_of_forall fun ε hε => hfor_eps ε hε)
  -- Step 5a.2: Differentiate `Ψ_φ(t)` at `t = 0` to get `∫ φ q dμ = ∫ φ dτ` for all `φ ∈ C_b(K)`!
  have hint_eq : ∀ φ : BoundedContinuousFunction K.toSet ℝ,
      ∫ x : K.toSet, φ x * K.qFun hn P hP x.1 ∂(μ : Measure K.toSet) = ∫ x : K.toSet, φ x ∂K.tau := by
    intro φ
    let Ψ : ℝ → ℝ := fun t =>
      (∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet)) -
        K.envJ - t * (∫ x : K.toSet, φ x ∂K.tau)
    have hmin0 : IsLocalMin Ψ 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h0 : Ψ 0 ≤ 0 := by
        dsimp only [Ψ]; simp only [zero_mul, Real.exp_zero, mul_one, sub_zero]
        linarith [K.integral_qFun_le hn P hP hμ_feas]
      exact le_trans h0 (hPsi_nonneg φ t)
    -- Differentiate `t ↦ ∫ q(x) exp(t φ(x)) dμ` at `t = 0`!
    have hderiv_int : HasDerivAt
        (fun t : ℝ => ∫ x : K.toSet, K.qFun hn P hP x.1 * Real.exp (t * φ x) ∂(μ : Measure K.toSet))
        (∫ x : K.toSet, K.qFun hn P hP x.1 * (φ x * Real.exp (0 * φ x)) ∂(μ : Measure K.toSet)) 0 := by
      set Mφ : ℝ := ‖φ‖
      have hMφ_nn : 0 ≤ Mφ := norm_nonneg φ
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t (x : K.toSet) => K.qFun hn P hP x.1 * Real.exp (t * φ x))
        (F' := fun t (x : K.toSet) => K.qFun hn P hP x.1 * (φ x * Real.exp (t * φ x)))
        (bound := fun _ : K.toSet => qMax * (Mφ * Real.exp Mφ))
        (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
        (Filter.Eventually.of_forall fun t =>
          (hq_cont.mul (Real.continuous_exp.comp (continuous_const.mul φ.continuous))).aestronglyMeasurable)
        ((hq_cont.mul (Real.continuous_exp.comp (continuous_const.mul φ.continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hq_cont.mul (φ.continuous.mul (Real.continuous_exp.comp (continuous_const.mul φ.continuous)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x t ht => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hq_nn x), abs_of_nonneg (Real.exp_pos _).le]
          have hφx : |φ x| ≤ Mφ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x
          have htx : t * φ x ≤ Mφ := by
            calc t * φ x ≤ |t * φ x| := le_abs_self _
              _ = |t| * |φ x| := abs_mul t (φ x)
              _ ≤ 1 * Mφ := mul_le_mul ht.le hφx (abs_nonneg _) zero_le_one
              _ = Mφ := one_mul Mφ
          have hexp : Real.exp (t * φ x) ≤ Real.exp Mφ := Real.exp_le_exp.mpr htx
          exact mul_le_mul (hq_le x) (mul_le_mul hφx hexp (Real.exp_pos _).le hMφ_nn)
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (le_trans (hq_nn x) (hq_le x)))
        (integrable_const (μ := (μ : Measure K.toSet)) _)
        (Filter.Eventually.of_forall fun x t _ => by
          have h1 : HasDerivAt (fun s : ℝ => s * φ x) (φ x) t := by simpa using (hasDerivAt_id t).mul_const (φ x)
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (s * φ x)) (Real.exp (t * φ x) * φ x) t := h1.exp
          simpa [mul_comm] using h2.const_mul (K.qFun hn P hP x.1))
      exact h.2
    have hderiv_Ψ : HasDerivAt Ψ
        ((∫ x : K.toSet, φ x * K.qFun hn P hP x.1 ∂(μ : Measure K.toSet)) - ∫ x : K.toSet, φ x ∂K.tau) 0 := by
      have h1 : HasDerivAt Ψ
          ((∫ x : K.toSet, K.qFun hn P hP x.1 * (φ x * Real.exp (0 * φ x)) ∂(μ : Measure K.toSet)) -
            ∫ x : K.toSet, φ x ∂K.tau) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => t * ∫ x : K.toSet, φ x ∂K.tau) (∫ x : K.toSet, φ x ∂K.tau) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∫ x : K.toSet, φ x ∂K.tau)
        exact (hderiv_int.sub_const K.envJ).sub hlin
      convert h1 using 1
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
    have hzero := hmin0.hasDerivAt_eq_zero hderiv_Ψ
    linarith
  -- Step 5a.3: Riesz uniqueness gives `μ.withDensity q = K.tau`!
  let ν : Measure K.toSet := (μ : Measure K.toSet).withDensity fun x => ENNReal.ofReal (K.qFun hn P hP x.1)
  haveI : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : (∫⁻ x : K.toSet, ENNReal.ofReal (K.qFun hn P hP x.1) ∂(μ : Measure K.toSet)) ≤
        ENNReal.ofReal qMax := by
      calc _ ≤ ∫⁻ _ : K.toSet, ENNReal.ofReal qMax ∂(μ : Measure K.toSet) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hq_le x)
        _ = ENNReal.ofReal qMax := by simp
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hν_eq_tau : ν = K.tau := by
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x : K.toSet => ENNReal.ofReal (K.qFun hn P hP x.1)) from
        ENNReal.measurable_ofReal.comp hq_cont.measurable)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : ∫ x : K.toSet, (ENNReal.ofReal (K.qFun hn P hP x.1)).toReal • φ x ∂(μ : Measure K.toSet) =
        ∫ x : K.toSet, φ x * K.qFun hn P hP x.1 ∂(μ : Measure K.toSet) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul, mul_comm]
    rw [heq, hint_eq φ]
  -- Step 5a.4: Recover `μ = K.muStar hn P hP` (handles both `c > 0` and `c = 0` uniformly!)
  apply Subtype.ext
  -- First show `μ E = μ_* E` for every measurable `E ⊆ {⟨0, K.zero_mem⟩}ᶜ`!
  have hmeas_zero : MeasurableSet ({(⟨0, K.zero_mem⟩ : K.toSet)} : Set K.toSet) := measurableSet_singleton _
  have heq_compl : ∀ E : Set K.toSet, MeasurableSet E → (⟨0, K.zero_mem⟩ : K.toSet) ∉ E →
      (μ : Measure K.toSet) E = (K.muStar hn P hP : Measure K.toSet) E := by
    intro E hE h0E
    -- On `E`, `q(x) > 0`, so `1_E = 1_E * q⁻¹ * q`!
    have h1 : (μ : Measure K.toSet) E =
        ∫⁻ x in E, ENNReal.ofReal (K.qFun hn P hP x.1)⁻¹ ∂ν := by
      dsimp only [ν]
      rw [restrict_withDensity hE,
          lintegral_withDensity_eq_lintegral_mul _
            (show Measurable (fun x : K.toSet => ENNReal.ofReal (K.qFun hn P hP x.1)) from
              ENNReal.measurable_ofReal.comp hq_cont.measurable)
            (show Measurable (fun x : K.toSet => ENNReal.ofReal (K.qFun hn P hP x.1)⁻¹) from
              ENNReal.measurable_ofReal.comp hq_cont.measurable.inv)]
      have hcongr : ∀ x ∈ E,
          ENNReal.ofReal (K.qFun hn P hP x.1) * ENNReal.ofReal (K.qFun hn P hP x.1)⁻¹ = 1 := by
        intro x hxE
        have hx0 : x.1 ≠ 0 := fun h0 => h0E (by
          have hsub : (⟨0, K.zero_mem⟩ : K.toSet) = x := Subtype.ext h0.symm
          rwa [hsub])
        have hqx : 0 < K.qFun hn P hP x.1 := hprops.2.2.2.2.1 x.1 hx0
        rw [← ENNReal.ofReal_mul hqx.le, mul_inv_cancel₀ hqx.ne', ENNReal.ofReal_one]
      symm
      rw [setLIntegral_congr_fun hE (g := fun _ => (1 : ENNReal))
            (fun x hx => by simp [Pi.mul_apply, hcongr x hx]),
          setLIntegral_one]
    have h2 : (K.muStar hn P hP : Measure K.toSet) E =
        ∫⁻ x in E, ENNReal.ofReal (K.qFun hn P hP x.1)⁻¹ ∂K.tau := by
      unfold ValidSet.muStar
      simp only [ProbabilityMeasure.coe_mk, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ hE, indicator_of_notMem h0E, smul_zero, add_zero]
      rw [withDensity_apply _ hE]
    rw [h1, hν_eq_tau, h2]
  -- Deduce `μ {0} = μ_* {0}` by probability normalization `μ(univ) = 1 = μ_*(univ)`!
  have heq_zero : (μ : Measure K.toSet) {⟨0, K.zero_mem⟩} =
      (K.muStar hn P hP : Measure K.toSet) {⟨0, K.zero_mem⟩} := by
    have hcompl_eq := heq_compl ({⟨0, K.zero_mem⟩}ᶜ) hmeas_zero.compl (by simp)
    have hsum1 : (μ : Measure K.toSet) {⟨0, K.zero_mem⟩} + (μ : Measure K.toSet) ({⟨0, K.zero_mem⟩}ᶜ) = 1 := by
      rw [measure_add_measure_compl hmeas_zero, measure_univ]
    have hsum2 : (K.muStar hn P hP : Measure K.toSet) {⟨0, K.zero_mem⟩} +
        (K.muStar hn P hP : Measure K.toSet) ({⟨0, K.zero_mem⟩}ᶜ) = 1 := by
      rw [measure_add_measure_compl hmeas_zero, measure_univ]
    rw [hcompl_eq] at hsum1
    have hfin : (K.muStar hn P hP : Measure K.toSet) ({⟨0, K.zero_mem⟩}ᶜ) ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.add_left_inj hfin).mp (hsum1.trans hsum2.symm)
  -- Conclude `μ = μ_*` on every measurable set `E` by splitting into `E \ {0}` and `E ∩ {0}`!
  ext E hE
  have hsplit : ∀ M : Measure K.toSet, M E = M (E \ {⟨0, K.zero_mem⟩}) + M (E ∩ {⟨0, K.zero_mem⟩}) := by
    intro M
    rw [← measure_union (Set.disjoint_sdiff_inter) (hE.inter hmeas_zero), Set.diff_union_inter]
  change (μ : Measure K.toSet) E = (K.muStar hn P hP : Measure K.toSet) E
  rw [hsplit (μ : Measure K.toSet), hsplit (K.muStar hn P hP : Measure K.toSet),
      heq_compl (E \ {⟨0, K.zero_mem⟩}) (hE.diff hmeas_zero) (by simp)]
  by_cases h0 : (⟨0, K.zero_mem⟩ : K.toSet) ∈ E
  · have hinter : E ∩ {⟨0, K.zero_mem⟩} = {⟨0, K.zero_mem⟩} := by
      ext x; simp only [mem_inter_iff, mem_singleton_iff]; exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
    rw [hinter, heq_zero]
  · have hinter : E ∩ {⟨0, K.zero_mem⟩} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hxeq; exact h0 (hxeq ▸ hx)
    rw [hinter, measure_empty, measure_empty]

/-- **Theorem 1 (Unique weak selection):** Every eventually feasible family `{μ_α}` with
`α (C_α - I_α(μ_α)) → 0` converges weakly to `μ_*`. -/
theorem weak_selection_of_shortfall_zero (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet}
    (hfeas : ∀ᶠ i in l, μs i ∈ K.feasibleSet P)
    (hshort : Tendsto (fun i => α i * (K.capacity P (α i) - K.IAlpha (α i) (μs i))) l (nhds 0)) :
    Tendsto μs l (nhds (K.muStar hn P hP)) := by
  have hB := K.BAlpha_tendsto_of_shortfall_zero hn P hP hα_top hfeas hshort
  -- By compactness of `K.feasibleSet P`, it suffices that every cluster point equals `μ_*`!
  rw [tendsto_nhds]
  intro U hU hμStar_U
  by_contra hnot
  let S : Set ι := {i | μs i ∈ K.feasibleSet P ∧ μs i ∉ U}
  have hS_freq : ∃ᶠ i in l, i ∈ S := by
    rw [Filter.frequently_iff]
    intro V hV
    by_contra hnone
    push Not at hnone
    apply hnot
    filter_upwards [hfeas, hV] with i hfi hiV
    by_contra hnotU
    exact hnone i hiV ⟨hfi, hnotU⟩
  let lS : Filter ι := l ⊓ 𝓟 S
  haveI : lS.NeBot := Filter.frequently_iff_neBot.mp hS_freq
  have hmem_feas : ∀ᶠ i in lS, μs i ∈ K.feasibleSet P :=
    Filter.mem_inf_of_right fun i hi => hi.1
  rcases (K.isCompact_feasibleSet P).exists_clusterPt (f := Filter.map μs lS)
    (Filter.le_principal_iff.mpr hmem_feas) with ⟨μ, hμ_feas, hcl⟩
  let l' : Filter ι := lS ⊓ Filter.comap μs (nhds μ)
  have : l'.NeBot := by
    rw [Filter.neBot_iff]; intro hbot
    rcases Filter.mem_inf_iff.mp (Filter.empty_mem_iff_bot.mpr hbot) with ⟨A, hA, B, hB, hAB⟩
    rcases Filter.mem_comap.mp hB with ⟨U, hU, hUB⟩
    have h1 : (U ∩ μs '' A).Nonempty :=
      hcl.nonempty_of_mem (Filter.inter_mem_inf hU (Filter.image_mem_map hA))
    rcases h1 with ⟨_, hyU, i, hiA, rfl⟩
    exact Set.notMem_empty i (hAB ▸ ⟨hiA, hUB hyU⟩)
  have hα_top' : Tendsto α l' atTop := hα_top.mono_left (inf_le_left.trans inf_le_left)
  have hconv' : Tendsto μs l' (nhds μ) := tendsto_comap.mono_left inf_le_right
  have hB' : Tendsto (fun i => K.BAlpha (α i) (μs i)) l'
      (nhds (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau))) :=
    hB.mono_left (inf_le_left.trans inf_le_left)
  have hμ_eq : μ = K.muStar hn P hP :=
    K.eq_muStar_of_BAlpha_tendsto hn P hP hα_top' hconv' hμ_feas hB'
  rw [hμ_eq] at hconv'
  have hev_U : ∀ᶠ i in l', μs i ∈ U := hconv'.eventually (hU.mem_nhds hμStar_U)
  have hev_notU : ∀ᶠ i in l', μs i ∉ U :=
    Filter.mem_inf_of_left (Filter.mem_inf_of_right fun i hi => hi.2)
  rcases (hev_U.and hev_notU).exists with ⟨i, h1, h2⟩
  exact h2 h1

/-! ### 5. Complete Packaged Statement of Theorem 1 (`thm:main`) -/

/-- **Theorem 1 (`thm:main`):** For any valid input set `K ⊂ ℝ^n` (centered closed ball `B_A`
or full-dimensional compact convex polytope containing `0` in its interior) and any power budget
`P ∈ (0, ∞]`, letting `μ_* = τ/q + m δ_0` and `q(x) = c + λ |x|^2` be given by Proposition 1:
1. The Sibson capacity `C_α` admits the second-order expansion \eqref{eq:expansion}–\eqref{eq:constant}:
   `C_α = L - (𝔼_0[k(Y_0)] / 2) (log α / α) + (L + D) / α + o(1 / α)`.
2. The constant choice `μ_*` itself attains `C_α - I_α(μ_*) = o(1 / α)`.
3. Every feasible family `{μ_α} ⊂ M(K, P)` with `C_α - I_α(μ_α) = o(1 / α)` converges weakly to `μ_*`. -/
theorem theorem_1_main (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    Tendsto (fun α : ℝ => α * (K.capacity P α -
      (K.maxLeakage - (K.meanDim / 2) * (Real.log α / α) +
        (K.maxLeakage + K.orderOneConst hn P hP) / α))) atTop (nhds 0) ∧
    Tendsto (fun α : ℝ => α * (K.capacity P α - K.IAlpha α (K.muStar hn P hP))) atTop (nhds 0) ∧
    ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {α : ι → ℝ}, Tendsto α l atTop →
      ∀ {μs : ι → ProbabilityMeasure K.toSet}, (∀ᶠ i in l, μs i ∈ K.feasibleSet P) →
      Tendsto (fun i => α i * (K.capacity P (α i) - K.IAlpha (α i) (μs i))) l (nhds 0) →
      Tendsto μs l (nhds (K.muStar hn P hP)) := by
  rcases K.capacity_expansion_and_muStar_shortfall hn P hP with ⟨h1, h2⟩
  exact ⟨h1, h2, fun {ι l} _ {α} hα_top {μs} hfeas hshort =>
    K.weak_selection_of_shortfall_zero hn P hP hα_top hfeas hshort⟩

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder
