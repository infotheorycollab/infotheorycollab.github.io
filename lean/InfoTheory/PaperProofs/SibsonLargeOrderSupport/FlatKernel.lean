import InfoTheory.PaperProofs.SibsonLargeOrderSupport.Params
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lemma 2: Flat-Face Kernel Estimates

This module formalizes Lemma 2 (`lem:flat`) of the manuscript for every flat face `F ∈ F`
(every polytope face, and the open interior ball `B_A^\circ` for `K = B_A`):
1. Uniform mass bound: `∫_{E_F} g(y) u_α(y; μ) dy ≤ 1` for all `α > 0` and `μ ∈ P(K)`.
2. Weak upper bound: if `μ_α ⇒ μ` in `P(K)` along `α → ∞`, then for every nonnegative
   `ψ ∈ C_c(F)`, `limsup_{α→∞} ∫_{E_F} ψ(π y) g(y) u_α(y; μ_α) dy ≤ ∫_F ψ dμ`.
3. Lower bound for `μ_*`: there exists `b_{0,F} > 0` such that `u_α(y; μ_*) ≥ b_{0,F}` on
   `E_F` for all `α ≥ 1`, and `liminf_{α→∞} u_α(y; μ_*) ≥ 1 / q(π y)` pointwise for every
   `y ∈ E_F` with `q(π y) > 0`.
-/

noncomputable section

open scoped Topology ENNReal NNReal Pointwise
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

/-! ### `k`-Dimensional Gaussian Integral and Smoothing Helpers -/

/-- Exact value of the `k`-dimensional Gaussian integral on `E k` for every `k : ℕ`
(including `k = 0`). -/
lemma integral_gaussian_euclidean (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ u : E k, Real.exp (-α * ‖u‖ ^ 2 / 2) = (2 * Real.pi / α) ^ ((k : ℝ) / 2) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
  simp only [MeasurableEquiv.symm_symm]
  have heq : (fun x : Fin k → ℝ => Real.exp (-α * ‖(MeasurableEquiv.toLp 2 (Fin k → ℝ)) x‖ ^ 2 / 2)) =
      fun x : Fin k → ℝ => ∏ i : Fin k, Real.exp (-(α / 2) * (x i) ^ 2) := by
    ext x
    rw [← Real.exp_sum]
    congr 1
    have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin k → ℝ)) x‖ ^ 2 = ∑ i : Fin k, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      congr 1; ext i; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← Finset.mul_sum]
    ring
  rw [heq]
  have hpi := integral_fintype_prod_volume_eq_pow (ι := Fin k)
    (f := fun t : ℝ => Real.exp (-(α / 2) * t ^ 2))
  rw [Fintype.card_fin] at hpi
  rw [hpi, integral_gaussian (α / 2)]
  have hpos : 0 < 2 * Real.pi / α := div_pos (by positivity) hα
  have hpi : Real.pi / (α / 2) = 2 * Real.pi / α := by ring
  rw [hpi, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  congr 1; ring

lemma integral_gaussian_normalized (k : ℕ) {α : ℝ} (hα : 0 < α) (w : E k) :
    ∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2) = 1 := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : E k => Real.exp (-α * ‖u‖ ^ 2 / 2)) w,
      integral_gaussian_euclidean k hα, ← Real.mul_rpow (by positivity) (by positivity)]
  have h1 : (α / (2 * Real.pi)) * (2 * Real.pi / α) = 1 := by field_simp
  rw [h1, Real.one_rpow]

/-- Gaussian tail integral outside a ball `‖u‖ ≥ δ` vanishes as `α → ∞`. -/
lemma tendsto_gaussian_tail_zero (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun α : ℝ =>
      ∫ u in {u : E k | δ ≤ ‖u‖}, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u‖ ^ 2 / 2)) atTop (nhds 0) := by
  by_cases hk : k = 0
  · subst hk
    have hemp : {u : E 0 | δ ≤ ‖u‖} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have : u = 0 := Subsingleton.elim u 0
      subst this; simpa using hδ
    simp [hemp]
  · -- Rescale `u = α^{-1/2} • ξ`: the tail becomes `∫_{‖ξ‖ ≥ δ √α} (2π)^{-k/2} exp(-‖ξ‖^2/2) dξ → 0`
    have heq : ∀ᶠ α : ℝ in atTop,
        (∫ u in {u : E k | δ ≤ ‖u‖}, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u‖ ^ 2 / 2)) =
        ∫ ξ : E k, (if δ * Real.sqrt α ≤ ‖ξ‖ then
          (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(‖ξ‖ ^ 2) / 2) else 0) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      set c := (Real.sqrt α)⁻¹
      have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hα)
      have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (E k)))
        (f := fun u : E k => if δ ≤ ‖u‖ then (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u‖ ^ 2 / 2) else 0) c (hR := hc.le)
      rw [← integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]
      have hind : (fun u : E k => {u : E k | δ ≤ ‖u‖}.indicator
          (fun u => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u‖ ^ 2 / 2)) u) =
          fun u : E k => if δ ≤ ‖u‖ then (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖u‖ ^ 2 / 2) else 0 := by
        ext u; by_cases hu : δ ≤ ‖u‖ <;> simp [hu]
      rw [hind]
      have hfin : Module.finrank ℝ (E k) = k := finrank_euclideanSpace_fin
      rw [hfin] at hscale
      -- `∫ f(c • ξ) dξ = c⁻¹^k * ∫ f(u) du`, so `∫ f(u) du = c^k * ∫ f(c • ξ) dξ`
      have hmul : ∫ u : E k, (if δ ≤ ‖u‖ then (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖u‖ ^ 2 / 2) else 0) =
          c ^ k * ∫ ξ : E k, (if δ ≤ ‖c • ξ‖ then (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖c • ξ‖ ^ 2 / 2) else 0) := by
        rw [hscale, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hc.ne'), one_mul]
      rw [hmul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hnorm : ‖c • ξ‖ = ‖ξ‖ / Real.sqrt α := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, div_eq_inv_mul]
      have hcond : (δ ≤ ‖c • ξ‖) ↔ (δ * Real.sqrt α ≤ ‖ξ‖) := by
        rw [hnorm, le_div_iff₀ (Real.sqrt_pos.mpr hα)]
      have hsq : α * ‖c • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [hnorm, div_pow, Real.sq_sqrt hα.le]
        field_simp [hα.ne']
      have hcoeff : c ^ k * (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) = (2 * Real.pi) ^ (-(k : ℝ) / 2) := by
        rw [← Real.rpow_natCast c k]
        have hc_rpow : c ^ (k : ℝ) = α ^ (-(k : ℝ) / 2) := by
          unfold c
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le, ← Real.rpow_mul hα.le]
          congr 1; ring
        rw [hc_rpow, Real.div_rpow hα.le (by positivity), ← mul_div_assoc,
            ← Real.rpow_add hα, show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero,
            one_div, ← Real.rpow_neg (by positivity)]
        congr 1; ring
      dsimp only
      by_cases h : δ ≤ ‖c • ξ‖
      · rw [if_pos h, if_pos (hcond.mp h), ← mul_assoc, hcoeff]
        congr 2; rw [neg_mul, hsq]
      · rw [if_neg h, if_neg (mt hcond.mpr h), mul_zero]
    rw [tendsto_congr' heq]
    have hdom : Integrable (fun ξ : E k => (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(‖ξ‖ ^ 2) / 2))
        (volume : Measure (E k)) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := k) (c := (1 / 2 : ℝ)) (by positivity)
      exact (h.congr (Filter.Eventually.of_forall fun ξ => by ring_nf)).const_mul _
    have hlim0 : Tendsto (fun α : ℝ =>
        ∫ ξ : E k, if δ * Real.sqrt α ≤ ‖ξ‖ then
          (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(‖ξ‖ ^ 2) / 2) else 0)
        atTop (nhds (∫ _ : E k, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ : E k => (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(‖ξ‖ ^ 2) / 2)) ?_ ?_ hdom ?_
      · filter_upwards with α
        exact (Measurable.ite (measurableSet_le measurable_const measurable_norm)
          (by fun_prop) measurable_const).aestronglyMeasurable
      · filter_upwards with α
        refine Filter.Eventually.of_forall fun ξ => ?_
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity
      · refine Filter.Eventually.of_forall fun ξ => ?_
        refine tendsto_const_nhds.congr' ?_
        have hlim : Tendsto (fun α : ℝ => δ * Real.sqrt α) atTop atTop :=
          Tendsto.const_mul_atTop hδ (Real.tendsto_sqrt_atTop.comp tendsto_id)
        filter_upwards [hlim.eventually (eventually_gt_atTop ‖ξ‖)] with α hα
        exact (if_neg (not_le.mpr hα)).symm
    simpa using hlim0

/-- Uniform convergence of Gaussian smoothing `G_α ψ̃ → ψ̃` for continuous compactly supported
`ψ̃ : E k → ℝ`. -/
lemma tendsto_uniform_gaussian_smoothing (k : ℕ) {ψ : E k → ℝ} (hcont : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    Tendsto (fun α : ℝ =>
      sSup (Set.range fun w : E k =>
        |(∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u) - ψ w|)) atTop (nhds 0) := by
  have huc : UniformContinuous ψ := hsupp.uniformContinuous_of_continuous hcont
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (ψ 0)) (by simpa [Real.norm_eq_abs] using hM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `δ > 0` such that `‖u - w‖ < δ → |ψ u - ψ w| < ε / 2`
  rcases Metric.uniformContinuous_iff.mp huc (ε / 2) (by linarith) with ⟨δ, hδ, hδ_uc⟩
  -- Pick `α₀ > 0` such that for `α ≥ α₀`, Gaussian tail outside `‖v‖ ≥ δ` is `< ε / (8 * (M + 1))`
  have htail := tendsto_gaussian_tail_zero k hδ
  rcases Metric.tendsto_atTop.mp htail (ε / (8 * (M + 1))) (by positivity) with ⟨α₀, hα₀⟩
  refine ⟨max α₀ 1, fun α hα => ?_⟩
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hα)
  have htail_lt : ∫ v in {v : E k | δ ≤ ‖v‖}, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
      Real.exp (-α * ‖v‖ ^ 2 / 2) < ε / (8 * (M + 1)) := by
    have h := hα₀ α (le_trans (le_max_left _ _) hα)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => by positivity)] at h
    exact h
  have hpt : ∀ w : E k,
      |(∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u) - ψ w| ≤ 3 * ε / 4 := by
    intro w
    have hgauss_int : Integrable (fun u : E k =>
        (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2))
        (volume : Measure (E k)) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := k) (c := α / 2) (by positivity)
      have h2 := h.comp_sub_right w
      exact (h2.congr (Filter.Eventually.of_forall fun u => by ring_nf)).const_mul _
    have hprod_int : Integrable (fun u : E k =>
        (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u)
        (volume : Measure (E k)) := by
      refine (hgauss_int.const_mul M).mono'
        ((by fun_prop : Continuous fun u : E k => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM u) (by positivity)
    have hsub : (∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u) - ψ w =
        ∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (ψ u - ψ w) := by
      have h1 : ψ w = ∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ w := by
        rw [integral_mul_const, integral_gaussian_normalized k hαpos w, one_mul]
      conv_lhs => rw [h1]
      rw [← integral_sub hprod_int (hgauss_int.mul_const (ψ w))]
      congr 1; ext u; ring
    rw [hsub]
    let T : Set (E k) := {u : E k | δ ≤ ‖u - w‖}
    have hTmeas : MeasurableSet T :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)) |>.measurableSet
    calc |∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (ψ u - ψ w)|
        ≤ ∫ u : E k, |(α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (ψ u - ψ w)| := abs_integral_le_integral_abs
      _ ≤ ∫ u : E k, ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (ε / 2) +
            T.indicator
              (fun u => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (2 * M)) u) := by
          have hsub_int : Integrable (fun u : E k => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (ψ u - ψ w)) := by
            refine (hprod_int.sub (hgauss_int.mul_const (ψ w))).congr
              (Filter.Eventually.of_forall fun u => by simp only [Pi.sub_apply]; ring)
          refine integral_mono hsub_int.abs
            ((hgauss_int.mul_const (ε / 2)).add ((hgauss_int.mul_const (2 * M)).indicator hTmeas))
            fun u => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          by_cases hu : u ∈ T
          · rw [indicator_of_mem hu]
            have hbound : |ψ u - ψ w| ≤ 2 * M := by
              calc |ψ u - ψ w| ≤ |ψ u| + |ψ w| := abs_sub _ _
                _ ≤ M + M := add_le_add (hM u) (hM w)
                _ = 2 * M := by ring
            have h1 : 0 ≤ (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2) * (ε / 2) := by
              positivity
            nlinarith [mul_le_mul_of_nonneg_left hbound (by positivity :
              0 ≤ (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2))]
          · rw [indicator_of_notMem hu, add_zero]
            have hu' : ‖u - w‖ < δ := not_le.mp hu
            have hlt := hδ_uc (by simpa [dist_eq_norm] using hu')
            rw [Real.dist_eq] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = ε / 2 + (2 * M) * ∫ v in {v : E k | δ ≤ ‖v‖}, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖v‖ ^ 2 / 2) := by
          have htr : ∫ u in T, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - w‖ ^ 2 / 2) =
              ∫ v in {v : E k | δ ≤ ‖v‖}, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖v‖ ^ 2 / 2) := by
            rw [← integral_indicator hTmeas,
                ← integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]
            exact integral_sub_right_eq_self
              (fun v : E k => {v : E k | δ ≤ ‖v‖}.indicator
                (fun v => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖v‖ ^ 2 / 2)) v) w
          rw [integral_add (hgauss_int.mul_const (ε / 2)) ((hgauss_int.mul_const (2 * M)).indicator hTmeas),
            integral_mul_const, integral_gaussian_normalized k hαpos w, one_mul,
            integral_indicator hTmeas, integral_mul_const, mul_comm _ (2 * M), htr]
      _ ≤ ε / 2 + (2 * M) * (ε / (8 * (M + 1))) := by gcongr
      _ ≤ 3 * ε / 4 := by
          have h1 : 2 * M * (ε / (8 * (M + 1))) ≤ ε / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
  have hnonneg : 0 ≤ sSup (Set.range fun w : E k =>
      |(∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u) - ψ w|) :=
    le_csSup_of_le ⟨3 * ε / 4, by rintro _ ⟨w, rfl⟩; exact hpt w⟩ ⟨0, rfl⟩ (abs_nonneg _)
  have hle : sSup (Set.range fun w : E k =>
      |(∫ u : E k, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - w‖ ^ 2 / 2) * ψ u) - ψ w|) ≤ 3 * ε / 4 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hpt w)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-! ### Flat-Face Fubini Factorization and Lemma 2 -/

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

/-- Orthogonal projection of `x - z₀` into tangential coordinates `E (dim T_F)`. -/
def flatCoordU (F : K.FaceIdx) (x : E n) : E (Module.finrank ℝ (K.tangent F)) :=
  (stdOrthonormalBasis ℝ (K.tangent F)).repr
    (Submodule.orthogonalProjection (K.tangent F) (x - K.basePoint F))

/-- Normal component `(x - z₀) - T_F(u_x) ∈ T_Fᗮ`. -/
def flatNormalVec (F : K.FaceIdx) (x : E n) : E n :=
  (x - K.basePoint F) - tangentMap (K.tangent F) (K.flatCoordU F x)

lemma flatNormalVec_mem_orthogonal (F : K.FaceIdx) (x : E n) :
    K.flatNormalVec F x ∈ (K.tangent F)ᗮ := by
  unfold flatNormalVec flatCoordU tangentMap
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp,
    Submodule.coe_subtypeₗᵢ, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  exact Submodule.sub_starProjection_mem_orthogonal (x - K.basePoint F)

lemma norm_flat_sub_sq (F : K.FaceIdx) (u : E (Module.finrank ℝ (K.tangent F))) (x : E n) :
    ‖(K.basePoint F + tangentMap (K.tangent F) u) - x‖ ^ 2 =
      ‖u - K.flatCoordU F x‖ ^ 2 + ‖K.flatNormalVec F x‖ ^ 2 := by
  have hdecomp : (K.basePoint F + tangentMap (K.tangent F) u) - x =
      tangentMap (K.tangent F) (u - K.flatCoordU F x) - K.flatNormalVec F x := by
    unfold flatNormalVec; rw [map_sub]; abel
  have horth : inner ℝ (tangentMap (K.tangent F) (u - K.flatCoordU F x)) (K.flatNormalVec F x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (tangentMap_mem _ _) (K.flatNormalVec_mem_orthogonal F x)
  rw [hdecomp, norm_sub_sq_real, horth, mul_zero, sub_zero, LinearIsometry.norm_map]

/-- Any function factored through `y ↦ K.faceOf (K.proj y)` is measurable. -/
lemma measurable_comp_faceOf_proj {β : Type*} [MeasurableSpace β] [AddCommMonoid β]
    [MeasurableAdd₂ β] (g : K.FaceIdx → β) :
    Measurable (fun y : E n => g (K.faceOf (K.proj y))) := by
  have heq : (fun y : E n => g (K.faceOf (K.proj y))) =
      fun y : E n => ∑ F : K.FaceIdx, (K.fiber F).indicator (fun _ => g F) y := by
    ext y
    rw [Finset.sum_eq_single (K.faceOf (K.proj y))]
    · rw [indicator_of_mem (show y ∈ K.fiber (K.faceOf (K.proj y)) from K.mem_face_faceOf (K.proj_mem y))]
    · intro F _ hne
      rw [indicator_of_notMem]
      intro hyF
      exact hne (K.faceOf_eq_of_mem hyF).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun F _ =>
    measurable_const.indicator (K.fiber_measurable F)

lemma measurable_dimAt : Measurable (fun y : E n => (K.dimAt y : ℝ)) :=
  K.measurable_comp_faceOf_proj (fun F => (K.faceDim F : ℝ))

lemma measurable_hFun : Measurable K.hFun := by
  cases K with
  | ball A hA hn2 =>
    unfold hFun
    exact Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      measurable_const
      (measurable_const.mul (show Measurable (fun y : E n => (A / ‖y‖) ^ (((n - 1 : ℕ) : ℝ) / 2)) from
        (measurable_const.div measurable_norm).pow measurable_const))
  | polytope P =>
    exact (ValidSet.polytope P).measurable_comp_faceOf_proj (ValidSet.polytope P).faceWeight

lemma measurable_DAlpha (α : ℝ) : Measurable (K.DAlpha α) := by
  unfold DAlpha
  exact (measurable_const.pow (K.measurable_dimAt.div_const 2)).mul K.measurable_hFun

lemma measurable_uAlpha (α : ℝ) (μ : ProbabilityMeasure K.toSet) :
    Measurable (fun y : E n => K.uAlpha α y μ) := by
  unfold uAlpha
  exact (K.continuous_fAlpha α μ).measurable.div
    ((K.measurable_envG.pow_const α).mul (K.measurable_DAlpha α))

/-- Flat-face test kernel `K_α(x; ψ)`. -/
def flatTestKernel (F : K.FaceIdx) (α : ℝ) (ψ : E n → ℝ) (x : E n) : ℝ :=
  Real.exp (-α * ‖K.flatNormalVec F x‖ ^ 2 / 2) *
    ∫ u in K.flatDomain F,
      (α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
      Real.exp (-α * ‖u - K.flatCoordU F x‖ ^ 2 / 2) *
      ψ (K.basePoint F + tangentMap (K.tangent F) u)

/-- Core flat-face Fubini bound \eqref{eq:flattest}:
`∫_{E_F} ψ(π y) g(y) u_α(y; μ) dy ≤ ∫_K K_α(x; ψ) dμ(x)` for any bounded measurable `ψ ≥ 0`. -/
lemma integral_fiber_flat_le {F : K.FaceIdx} (hF : K.isFlat F) {α : ℝ} (hα : 0 < α)
    (μ : ProbabilityMeasure K.toSet) {ψ : E n → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) {Mψ : ℝ} (hψ_bd : ∀ x, ψ x ≤ Mψ) :
    ∫ y in K.fiber F, ψ (K.proj y) * K.envG y * K.uAlpha α y μ ≤
      ∫ x : K.toSet, K.flatTestKernel F α ψ x.1 ∂(μ : Measure K.toSet) := by
  set k := Module.finrank ℝ (K.tangent F)
  set m := Module.finrank ℝ ((K.tangent F)ᗮ : Submodule ℝ (E n))
  set e : E k × E m → E n := fun p =>
    K.basePoint F + tangentMap (K.tangent F) p.1 + normalMap (K.tangent F) p.2
  have hmp : MeasurePreserving e ((volume : Measure (E k)).prod (volume : Measure (E m)))
      (volume : Measure (E n)) := measurePreserving_orthoSplit (K.tangent F) (K.basePoint F)
  have hemb : MeasurableEmbedding e := by
    have h2 : e = (fun y => K.basePoint F + y) ∘ (orthoSplitEquiv (K.tangent F)) ∘
        (prodEuclideanEquivSum k m) := by
      funext p
      simp only [Function.comp_apply, e, add_assoc]
      exact congr_arg (K.basePoint F + ·) (orthoSplitEquiv_comp_prod (K.tangent F) p).symm
    rw [h2]
    exact (measurableEmbedding_addLeft (K.basePoint F)).comp
      ((orthoSplitEquiv (K.tangent F)).toHomeomorph.measurableEmbedding.comp
        (prodEuclideanEquivSum k m).measurableEmbedding)
  have hpre : e ⁻¹' K.fiber F = K.flatDomain F ×ˢ K.flatNormalCoord F := by
    ext ⟨u, v⟩; exact K.mem_fiber_flat_iff hF u v
  -- Pull the integral on `E_F` back to `U_F × C_F`
  have hpull : ∫ y in K.fiber F, ψ (K.proj y) * K.envG y * K.uAlpha α y μ =
      ∫ p in K.flatDomain F ×ˢ K.flatNormalCoord F,
        ψ (K.proj (e p)) * K.envG (e p) * K.uAlpha α (e p) μ ∂(volume.prod volume) := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb hemb _ (K.fiber F)).symm
  rw [hpull]
  -- Bound the integrand on `U_F × C_F` using `Δ(e(u,v), x) ≥ ‖u - u_x‖^2 + ‖v_x‖^2`
  have hstep : ∀ p ∈ K.flatDomain F ×ˢ K.flatNormalCoord F,
      ψ (K.proj (e p)) * K.envG (e p) * K.uAlpha α (e p) μ ≤
      (K.faceWeight F)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2) *
        ∫ x : K.toSet,
          (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
          Real.exp (-α * ‖p.1 - K.flatCoordU F x.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) p.1) ∂(μ : Measure K.toSet) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hyF : e (u, v) ∈ K.fiber F := (K.mem_fiber_flat_iff hF u v).mpr ⟨hu, hv⟩
    have hpi : K.proj (e (u, v)) = K.basePoint F + tangentMap (K.tangent F) u :=
      K.proj_flat_coord hu hv
    have hg : K.envG (e (u, v)) = Real.exp (-(‖v‖ ^ 2) / 2) := by
      unfold envG
      rw [hpi]
      have : e (u, v) - (K.basePoint F + tangentMap (K.tangent F) u) = normalMap (K.tangent F) v := by
        simp [e]
      rw [this, LinearIsometry.norm_map]
    have hD : K.DAlpha α (e (u, v)) = (2 * Real.pi / α) ^ ((k : ℝ) / 2) * K.faceWeight F := by
      unfold DAlpha dimAt
      rw [K.faceOf_eq_of_mem hyF, K.faceDim_eq_finrank_tangent hF,
          K.hFun_eq_faceWeight_of_flat hF hyF]
    have hDinv : (K.DAlpha α (e (u, v)))⁻¹ =
        (K.faceWeight F)⁻¹ * (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) := by
      rw [hD, mul_inv, mul_comm, ← Real.inv_rpow (by positivity), inv_div]
    rw [K.uAlpha_eq_integral_deltaSq (e (u, v)) μ, hpi, hg, hDinv]
    have hpull_const : ψ (K.basePoint F + tangentMap (K.tangent F) u) * Real.exp (-(‖v‖ ^ 2) / 2) *
        ((K.faceWeight F)⁻¹ * (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          ∫ x : K.toSet, Real.exp (-α * K.deltaSq (e (u, v)) x.1 / 2) ∂(μ : Measure K.toSet)) =
        (K.faceWeight F)⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) *
          ∫ x : K.toSet, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * K.deltaSq (e (u, v)) x.1 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet) := by
      rw [integral_mul_const, integral_const_mul]; ring
    rw [hpull_const]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr (K.faceWeight_pos F).le) (Real.exp_pos _).le)
    refine integral_mono ?_ ?_ fun x => ?_
    · have hcont : Continuous fun x : K.toSet =>
        (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * K.deltaSq (e (u, v)) x.1 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) u) := by
        unfold deltaSq; fun_prop
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hcont : Continuous fun x : K.toSet =>
          (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) u) := by
        unfold flatNormalVec flatCoordU
        fun_prop
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hΔ : ‖u - K.flatCoordU F x.1‖ ^ 2 + ‖K.flatNormalVec F x.1‖ ^ 2 ≤ K.deltaSq (e (u, v)) x.1 := by
        rw [← K.norm_flat_sub_sq F u x.1, ← hpi]
        exact K.deltaSq_ge_norm_proj_sub_sq (e (u, v)) x.2
      have hexp : Real.exp (-α * K.deltaSq (e (u, v)) x.1 / 2) ≤
          Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hnonneg1 : 0 ≤ (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) := by positivity
      have hnonneg2 : 0 ≤ ψ (K.basePoint F + tangentMap (K.tangent F) u) := hψ_nn _
      calc (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * K.deltaSq (e (u, v)) x.1 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) u)
          ≤ (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              (Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
               Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u) := by gcongr
        _ = (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u) := by ring
  -- Now integrate both sides over `U_F × C_F` via Tonelli (`lintegral` → `integral`)!
  -- Using `ENNReal.ofReal` + `lintegral_prod` avoids proving joint Bochner integrability directly!
  have hMψ_nn : 0 ≤ Mψ := le_trans (hψ_nn 0) (hψ_bd 0)
  -- First show the RHS integrand is integrable on `U_F × C_F`
  have hrhs_int : IntegrableOn (fun p : E k × E m =>
      (K.faceWeight F)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2) *
        ∫ x : K.toSet,
          (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
          Real.exp (-α * ‖p.1 - K.flatCoordU F x.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) p.1) ∂(μ : Measure K.toSet))
      (K.flatDomain F ×ˢ K.flatNormalCoord F) (volume.prod volume) := by
    -- Evaluate via Tonelli on `lintegral`: total mass is ≤ Mψ < ⊤!
    have hmeas : Measurable (fun p : E k × E m =>
        (K.faceWeight F)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2) *
          ∫ x : K.toSet,
            (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
            Real.exp (-α * ‖p.1 - K.flatCoordU F x.1‖ ^ 2 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) p.1) ∂(μ : Measure K.toSet)) := by
      refine (measurable_const.mul (by fun_prop)).mul ?_
      have hjoint : Measurable (fun q : (E k × E m) × K.toSet =>
          (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖K.flatNormalVec F q.2.1‖ ^ 2 / 2) *
          Real.exp (-α * ‖q.1.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) q.1.1)) := by
        have h1 : Measurable (fun q : (E k × E m) × K.toSet =>
            (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖K.flatNormalVec F q.2.1‖ ^ 2 / 2) *
            Real.exp (-α * ‖q.1.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2)) := by
          unfold flatNormalVec flatCoordU; fun_prop
        exact h1.mul (hψ_meas.comp (measurable_const.add
          ((tangentMap (K.tangent F)).continuous.measurable.comp (measurable_fst.comp measurable_fst))))
      exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (K.faceWeight_pos F).le) (Real.exp_pos _).le)
        (integral_nonneg fun x => mul_nonneg (by positivity) (hψ_nn _)))]
    rw [← Measure.prod_restrict, lintegral_prod _
      (show AEMeasurable (fun p : E k × E m => ENNReal.ofReal ((K.faceWeight F)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2) *
        ∫ x : K.toSet,
          (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
          Real.exp (-α * ‖p.1 - K.flatCoordU F x.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) p.1) ∂(μ : Measure K.toSet))) _ from
        (ENNReal.measurable_ofReal.comp hmeas).aemeasurable)]
    -- Wait: let's just integrate `v` first (factors out `w_F`) and then `u` (factors out `≤ Mψ`)!
    have hlt : (∫⁻ u in K.flatDomain F, ∫⁻ v in K.flatNormalCoord F,
        ENNReal.ofReal ((K.faceWeight F)⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) *
          ∫ x : K.toSet,
            (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
            Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet))) < ⊤ := by
      have hfactor_v : ∀ u : E k,
          (∫⁻ v in K.flatNormalCoord F,
            ENNReal.ofReal ((K.faceWeight F)⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) *
              ∫ x : K.toSet,
                (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet))) =
          ENNReal.ofReal (∫ x : K.toSet,
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet)) := by
        intro u
        set Iu := ∫ x : K.toSet,
            (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
            Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet)
        have hIu : 0 ≤ Iu := integral_nonneg fun x => mul_nonneg (by positivity) (hψ_nn _)
        have hcongr : ∀ v : E m,
            ENNReal.ofReal ((K.faceWeight F)⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) * Iu) =
            ENNReal.ofReal ((K.faceWeight F)⁻¹ * Iu) * ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2) / 2)) := by
          intro v
          rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (K.faceWeight_pos F).le) hIu)]
          congr 1; ring
        simp_rw [hcongr]
        rw [lintegral_const_mul _ (show Measurable (fun v : E m => ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2) / 2))) from
              ENNReal.measurable_ofReal.comp (by fun_prop))]
        have hv_int : IntegrableOn (fun v : E m => Real.exp (-(‖v‖ ^ 2) / 2)) (K.flatNormalCoord F) := by
          have h := integrable_exp_neg_mul_norm_sq (n := m) (c := (1 / 2 : ℝ)) (by positivity)
          exact (h.congr (Filter.Eventually.of_forall fun v => by ring_nf)).integrableOn
        rw [← ofReal_integral_eq_lintegral_ofReal hv_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
            ← K.faceWeight_eq_integral_flatNormalCoord hF,
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (K.faceWeight_pos F).le) hIu),
            mul_comm ((K.faceWeight F)⁻¹) Iu, mul_assoc,
            inv_mul_cancel₀ (K.faceWeight_pos F).ne', mul_one]
      simp_rw [hfactor_v]
      -- Now swap `∫⁻ u` and `∫ x` using `lintegral_lintegral_swap`
      have hswap_le : (∫⁻ u in K.flatDomain F, ENNReal.ofReal (∫ x : K.toSet,
            (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
            Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet))) ≤
          ENNReal.ofReal Mψ := by
        have hpt_u : ∀ u : E k, ENNReal.ofReal (∫ x : K.toSet,
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet)) ≤
            ∫⁻ x : K.toSet, ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))) ∂(μ : Measure K.toSet) := by
          intro u
          have hintx : Integrable (fun x : K.toSet =>
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u)) (μ : Measure K.toSet) := by
            have hcont : Continuous fun x : K.toSet =>
                (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) u) := by
              unfold flatNormalVec flatCoordU; fun_prop
            exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [ofReal_integral_eq_lintegral_ofReal hintx
            (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (hψ_nn _))]
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          have hexp1 : Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖])
          calc (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) u)
              ≤ (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * 1 *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * Mψ := by
                have h1 : (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                    Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                    Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) ≤
                    (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * 1 *
                    Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) := by gcongr
                exact mul_le_mul h1 (hψ_bd _) (hψ_nn _) (by positivity)
            _ = Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)) := by ring
        calc (∫⁻ u in K.flatDomain F, _)
            ≤ ∫⁻ u in K.flatDomain F, ∫⁻ x : K.toSet,
                ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                  Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))) ∂(μ : Measure K.toSet) :=
              lintegral_mono hpt_u
          _ = ∫⁻ x : K.toSet, (∫⁻ u in K.flatDomain F,
                ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                  Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)))) ∂(μ : Measure K.toSet) := by
              refine lintegral_lintegral_swap ?_
              have hmeas2 : Measurable (fun q : E k × K.toSet =>
                  ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                    Real.exp (-α * ‖q.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2)))) :=
                ENNReal.measurable_ofReal.comp (by unfold flatCoordU; fun_prop)
              exact hmeas2.aemeasurable
          _ ≤ ∫⁻ _ : K.toSet, ENNReal.ofReal Mψ ∂(μ : Measure K.toSet) := by
              refine lintegral_mono fun x => ?_
              calc (∫⁻ u in K.flatDomain F,
                      ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                        Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))))
                  ≤ ∫⁻ u : E k, ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                      Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))) :=
                    setLIntegral_le_lintegral _ _
                _ = ENNReal.ofReal Mψ := by
                    have hint : Integrable (fun u : E k =>
                        Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))) := by
                      have h := (integrable_exp_neg_mul_norm_sq (n := k) (c := α / 2) (by positivity)).comp_sub_right
                        (K.flatCoordU F x.1)
                      exact ((h.congr (Filter.Eventually.of_forall fun u => by ring_nf)).const_mul _).const_mul _
                    rw [← ofReal_integral_eq_lintegral_ofReal hint
                          (Filter.Eventually.of_forall fun _ => by positivity),
                        integral_const_mul, integral_gaussian_normalized k hα, mul_one]
          _ = ENNReal.ofReal Mψ := by rw [lintegral_const, measure_univ, mul_one]
      exact lt_of_le_of_lt hswap_le ENNReal.ofReal_lt_top
    exact hlt
  -- Now compare the Bochner integrals on `U_F × C_F` and evaluate the RHS via Fubini!
  have hlhs_int : IntegrableOn (fun p : E k × E m =>
      ψ (K.proj (e p)) * K.envG (e p) * K.uAlpha α (e p) μ)
      (K.flatDomain F ×ˢ K.flatNormalCoord F) (volume.prod volume) := by
    refine hrhs_int.mono' ?_ ?_
    · exact (((hψ_meas.comp (K.measurable_proj.comp hemb.measurable)).mul
        (K.measurable_envG.comp hemb.measurable)).mul
        ((K.measurable_uAlpha α μ).comp hemb.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem ((K.flatDomain_isOpen hF).measurableSet.prod
        (K.flatNormalCoord_isClosed F).measurableSet)] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn _) (K.envG_pos _).le) (K.uAlpha_pos hα _ _).le)]
      exact hstep p hp
  calc ∫ p in K.flatDomain F ×ˢ K.flatNormalCoord F,
        ψ (K.proj (e p)) * K.envG (e p) * K.uAlpha α (e p) μ ∂(volume.prod volume)
      ≤ ∫ p in K.flatDomain F ×ˢ K.flatNormalCoord F,
          (K.faceWeight F)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2) *
          ∫ x : K.toSet,
            (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
            Real.exp (-α * ‖p.1 - K.flatCoordU F x.1‖ ^ 2 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) p.1) ∂(μ : Measure K.toSet) ∂(volume.prod volume) := by
        exact setIntegral_mono_on hlhs_int hrhs_int
          ((K.flatDomain_isOpen hF).measurableSet.prod (K.flatNormalCoord_isClosed F).measurableSet) hstep
    _ = ∫ x : K.toSet, K.flatTestKernel F α ψ x.1 ∂(μ : Measure K.toSet) := by
        -- Evaluate via Fubini: integrate `v` (canceling `w_F`), then swap `u` and `x`
        have hrhs_int' : Integrable (fun p : E k × E m =>
            (K.faceWeight F)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2) *
            ∫ x : K.toSet,
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖p.1 - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) p.1) ∂(μ : Measure K.toSet))
            ((volume.restrict (K.flatDomain F)).prod (volume.restrict (K.flatNormalCoord F))) := by
          rw [Measure.prod_restrict]
          exact hrhs_int
        rw [← Measure.prod_restrict, MeasureTheory.integral_prod _ hrhs_int']
        have hv_eval : ∀ u : E k,
            ∫ v in K.flatNormalCoord F,
              (K.faceWeight F)⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) *
              ∫ x : K.toSet,
                (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet) =
            ∫ x : K.toSet,
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet) := by
          intro u
          rw [integral_mul_const, integral_const_mul, ← K.faceWeight_eq_integral_flatNormalCoord hF,
              inv_mul_cancel₀ (K.faceWeight_pos F).ne', one_mul]
        have hstep_v :
            ∫ u in K.flatDomain F, ∫ v in K.flatNormalCoord F,
              (K.faceWeight F)⁻¹ * Real.exp (-(‖v‖ ^ 2) / 2) *
              ∫ x : K.toSet,
                (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet) =
            ∫ u in K.flatDomain F, ∫ x : K.toSet,
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) u) ∂(μ : Measure K.toSet) :=
          integral_congr_ae (Filter.Eventually.of_forall fun u => hv_eval u)
        rw [hstep_v]
        -- Swap `u ∈ U_F` and `x ∈ K` via `integral_integral_swap`
        rw [MeasureTheory.integral_integral_swap]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only [flatTestKernel]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (K.flatDomain_isOpen hF).measurableSet fun u _ => ?_
          ring
        · -- Joint integrability on `U_F × K`
          have hjoint_meas : Measurable (fun q : E k × K.toSet =>
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F q.2.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖q.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) q.1)) := by
            have h1 : Measurable (fun q : E k × K.toSet =>
                (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F q.2.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖q.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2)) := by
              unfold flatNormalVec flatCoordU; fun_prop
            exact h1.mul (hψ_meas.comp (measurable_const.add
              ((tangentMap (K.tangent F)).continuous.measurable.comp measurable_fst)))
          refine ⟨hjoint_meas.aestronglyMeasurable, ?_⟩
          change HasFiniteIntegral (fun q : E k × K.toSet =>
              (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
              Real.exp (-α * ‖K.flatNormalVec F q.2.1‖ ^ 2 / 2) *
              Real.exp (-α * ‖q.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2) *
              ψ (K.basePoint F + tangentMap (K.tangent F) q.1))
            ((volume.restrict (K.flatDomain F)).prod (μ : Measure K.toSet))
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q => mul_nonneg (by positivity) (hψ_nn _))]
          rw [lintegral_prod_symm _ (show AEMeasurable (fun q : E k × K.toSet =>
              ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F q.2.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖q.1 - K.flatCoordU F q.2.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) q.1))) _ from
            (ENNReal.measurable_ofReal.comp hjoint_meas).aemeasurable)]
          have hle_M : (∫⁻ x : K.toSet, (∫⁻ u in K.flatDomain F,
              ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
                Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
                ψ (K.basePoint F + tangentMap (K.tangent F) u))) ∂(μ : Measure K.toSet)) ≤
              ENNReal.ofReal Mψ := by
            calc _ ≤ ∫⁻ x : K.toSet, (∫⁻ u : E k,
                    ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                      Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)))) ∂(μ : Measure K.toSet) := by
                  refine lintegral_mono fun x => (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun u => ?_)
                  apply ENNReal.ofReal_le_ofReal
                  have hexp1 : Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖])
                  calc _ ≤ (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * 1 *
                          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * Mψ := by
                        gcongr; exact hψ_nn _; exact hψ_bd _
                    _ = _ := by ring
              _ = ENNReal.ofReal Mψ := by
                  have hinner : ∀ x : K.toSet, ∫⁻ u : E k,
                      ENNReal.ofReal (Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                        Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))) = ENNReal.ofReal Mψ := by
                    intro x
                    have hint : Integrable (fun u : E k =>
                        Mψ * ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2))) := by
                      have h := (integrable_exp_neg_mul_norm_sq (n := k) (c := α / 2) (by positivity)).comp_sub_right
                        (K.flatCoordU F x.1)
                      exact ((h.congr (Filter.Eventually.of_forall fun u => by ring_nf)).const_mul _).const_mul _
                    rw [← ofReal_integral_eq_lintegral_ofReal hint
                          (Filter.Eventually.of_forall fun _ => by positivity),
                        integral_const_mul, integral_gaussian_normalized k hα, mul_one]
                  simp_rw [hinner]
                  rw [lintegral_const, measure_univ, mul_one]
          exact lt_of_le_of_lt hle_M ENNReal.ofReal_lt_top

/-- **Lemma 2 (Part 1, mass bound):** `∫_{E_F} g(y) u_α(y; μ) dy ≤ 1` for all `α > 0`. -/
theorem flat_mass_bound {F : K.FaceIdx} (hF : K.isFlat F) {α : ℝ} (hα : 0 < α)
    (μ : ProbabilityMeasure K.toSet) :
    ∫ y in K.fiber F, K.envG y * K.uAlpha α y μ ≤ 1 := by
  have h1 := K.integral_fiber_flat_le hF hα μ (ψ := fun _ => (1 : ℝ)) measurable_const
    (fun _ => zero_le_one) (Mψ := 1) (fun _ => le_rfl)
  simp only [one_mul] at h1
  refine h1.trans ?_
  have hle : ∀ x : K.toSet, K.flatTestKernel F α (fun _ => 1) x.1 ≤ 1 := by
    intro x
    unfold flatTestKernel
    have hexp1 : Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖])
    have hint_le : ∫ u in K.flatDomain F,
        (α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
        Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * 1 ≤ 1 := by
      simp only [mul_one]
      have hint : Integrable (fun u : E (Module.finrank ℝ (K.tangent F)) =>
          (α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)) := by
        have h := (integrable_exp_neg_mul_norm_sq (n := Module.finrank ℝ (K.tangent F))
          (c := α / 2) (by positivity)).comp_sub_right (K.flatCoordU F x.1)
        exact (h.congr (Filter.Eventually.of_forall fun u => by ring_nf)).const_mul _
      calc ∫ u in K.flatDomain F, _ ≤ ∫ u, _ :=
            setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)
        _ = 1 := integral_gaussian_normalized _ hα _
    have hint_nn : 0 ≤ ∫ u in K.flatDomain F,
        (α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
        Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * 1 :=
      setIntegral_nonneg (K.flatDomain_isOpen hF).measurableSet fun _ _ => by positivity
    calc _ ≤ 1 * 1 := mul_le_mul hexp1 hint_le hint_nn zero_le_one
      _ = 1 := one_mul 1
  have hker_int : Integrable (fun x : K.toSet => K.flatTestKernel F α (fun _ => 1) x.1)
      (μ : Measure K.toSet) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · unfold flatTestKernel
      have h1 : Measurable (fun x : K.toSet => Real.exp (-α * ‖K.flatNormalVec F x.1‖ ^ 2 / 2)) := by
        unfold flatNormalVec flatCoordU; fun_prop
      have h2 : Measurable (fun x : K.toSet => ∫ u in K.flatDomain F,
          (α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
          Real.exp (-α * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * 1) := by
        have hjoint : Measurable (fun q : K.toSet × E (Module.finrank ℝ (K.tangent F)) =>
            (α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
            Real.exp (-α * ‖q.2 - K.flatCoordU F q.1.1‖ ^ 2 / 2) * 1) := by
          unfold flatCoordU; fun_prop
        exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
      exact (h1.mul h2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by
        unfold flatTestKernel
        exact mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg (K.flatDomain_isOpen hF).measurableSet
          fun _ _ => by positivity))]
      exact hle x
  calc ∫ x : K.toSet, K.flatTestKernel F α (fun _ => 1) x.1 ∂(μ : Measure K.toSet)
      ≤ ∫ _ : K.toSet, (1 : ℝ) ∂(μ : Measure K.toSet) := integral_mono hker_int (integrable_const 1) hle
    _ = 1 := by simp

lemma flatCoordU_spec {F : K.FaceIdx} (hF : K.isFlat F) {x : E n} (hx : x ∈ K.face F) :
    K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F x) = x := by
  have hdiffT : x - K.basePoint F ∈ K.tangent F := by
    cases K with
    | ball A hA hn2 => change F = false at hF; subst hF; simp [tangent]
    | polytope P => exact P.sub_mem_tangentSubspace hx ((ValidSet.polytope P).basePoint_mem F)
  unfold flatCoordU tangentMap
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp,
    Submodule.coe_subtypeₗᵢ, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  have hproj : (K.tangent F).subtype ((K.tangent F).orthogonalProjection (x - K.basePoint F)) =
      x - K.basePoint F :=
    congr_arg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self ⟨x - K.basePoint F, hdiffT⟩)
  rw [hproj, add_sub_cancel]

/-- **Lemma 2 (Part 2, weak upper bound):** If `μ_α ⇒ μ` in `P(K)` along `α → ∞`, then for
every nonnegative continuous `ψ : E n → ℝ` with compact support contained in `K.face F`,
`∫_{E_F} ψ(π y) g(y) u_α(y; μ_α) dy ≤ ∫_F ψ dμ + ε` eventually for every `ε > 0`. -/
theorem flat_weak_upper_bound {F : K.FaceIdx} (hF : K.isFlat F)
    {ι : Type*} {l : Filter ι} {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ))
    {ψ : E n → ℝ} (hψ_cont : ContinuousOn ψ (K.face F)) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {Cψ : Set (E n)} (hCψ_comp : IsCompact Cψ) (hCψ_sub : Cψ ⊆ K.face F)
    (hψ_zero : ∀ x ∉ Cψ, ψ x = 0) :
    ∀ ε > 0, ∀ᶠ i in l,
      ∫ y in K.fiber F, ψ (K.proj y) * K.envG y * K.uAlpha (α i) y (μs i) ≤
        (∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet)) + ε := by
  classical
  set k := Module.finrank ℝ (K.tangent F)
  let fT : E k → E n := fun u => K.basePoint F + tangentMap (K.tangent F) u
  have hfT_cont : Continuous fT := continuous_const.add (tangentMap (K.tangent F)).continuous
  have hfT_emb : Topology.IsClosedEmbedding fT := by
    have hisom : Isometry fT := (isometry_add_left (K.basePoint F)).comp (tangentMap (K.tangent F)).isometry
    exact hisom.isClosedEmbedding
  -- Pull `ψ` back to `ψ̃ : E k → ℝ` supported in `flatDomain F`
  let ψt : E k → ℝ := fun u =>
    if u ∈ K.flatDomain F then ψ (K.basePoint F + tangentMap (K.tangent F) u) else 0
  have hψt_eq : ∀ u : E k, ψt u = ψ (K.basePoint F + tangentMap (K.tangent F) u) := by
    intro u
    simp only [ψt]
    split_ifs with hu
    · rfl
    · symm; apply hψ_zero
      intro hmem
      exact hu (hCψ_sub hmem)
  have hψt_cont : Continuous ψt := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ K.flatDomain F
    · have hcont_on : ContinuousOn ψt (K.flatDomain F) :=
        (hψ_cont.comp hfT_cont.continuousOn (fun v hv => hv)).congr (fun v _ => hψt_eq v)
      exact hcont_on.continuousAt ((K.flatDomain_isOpen hF).mem_nhds hu)
    · have hu_not : u ∈ (fT ⁻¹' Cψ)ᶜ := fun hmem => hu (hCψ_sub hmem)
      have hopen_c : IsOpen (fT ⁻¹' Cψ)ᶜ := (hCψ_comp.isClosed.preimage hfT_cont).isOpen_compl
      have hcont_on : ContinuousOn ψt (fT ⁻¹' Cψ)ᶜ :=
        continuousOn_const.congr fun v hv => by rw [hψt_eq v, hψ_zero (fT v) hv]
      exact hcont_on.continuousAt (hopen_c.mem_nhds hu_not)
  have hψ_meas : Measurable ψ := by
    refine measurable_of_isOpen fun U hU => ?_
    have hcont_C : ContinuousOn ψ Cψ := hψ_cont.mono hCψ_sub
    have hopen_sub : IsOpen ((Subtype.val : Cψ → E n) ⁻¹' (ψ ⁻¹' U)) :=
      hU.preimage hcont_C.restrict
    rcases isOpen_induced_iff.mp hopen_sub with ⟨V, hV_open, hV_eq⟩
    have hinter : ψ ⁻¹' U ∩ Cψ = V ∩ Cψ := by
      ext x
      constructor
      · rintro ⟨hxU, hxC⟩
        have hx1 : (⟨x, hxC⟩ : Cψ) ∈ (Subtype.val : Cψ → E n) ⁻¹' V := by
          rw [hV_eq]; exact hxU
        exact ⟨hx1, hxC⟩
      · rintro ⟨hxV, hxC⟩
        have hx1 : (⟨x, hxC⟩ : Cψ) ∈ (Subtype.val : Cψ → E n) ⁻¹' (ψ ⁻¹' U) := by
          rw [← hV_eq]; exact hxV
        exact ⟨hx1, hxC⟩
    have hsplit : ψ ⁻¹' U = (V ∩ Cψ) ∪ (if (0 : ℝ) ∈ U then Cψᶜ else ∅) := by
      ext x
      by_cases hxC : x ∈ Cψ
      · simp [hxC, show (x ∈ ψ ⁻¹' U) ↔ (x ∈ V) from by
          have := Set.ext_iff.mp hinter x; simp [hxC] at this; exact this]
      · simp [hxC, hψ_zero x hxC]
    rw [hsplit]
    refine (hV_open.measurableSet.inter hCψ_comp.isClosed.measurableSet).union ?_
    split_ifs
    · exact hCψ_comp.isClosed.measurableSet.compl
    · exact MeasurableSet.empty
  -- Compact support of `ψt`
  have hψt_supp : HasCompactSupport ψt := by
    refine HasCompactSupport.of_support_subset_isCompact (hfT_emb.isCompact_preimage hCψ_comp) ?_
    intro u hu
    rw [Function.mem_support, hψt_eq] at hu
    by_contra hnot
    exact hu (hψ_zero _ hnot)
  obtain ⟨Mψ, hMψ⟩ := hψt_cont.bounded_above_of_compact_support hψt_supp
  have hMψ_nn : 0 ≤ Mψ := le_trans (abs_nonneg (ψt 0)) (hMψ 0)
  have hψ_bd : ∀ x : E n, ψ x ≤ Mψ := by
    intro x
    by_cases hx : x ∈ Cψ
    · have hxF : x ∈ K.face F := hCψ_sub hx
      have hx_eq : K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F x) = x :=
        K.flatCoordU_spec hF hxF
      calc ψ x = ψ (K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F x)) := by rw [hx_eq]
        _ = ψt (K.flatCoordU F x) := (hψt_eq _).symm
        _ ≤ |ψt (K.flatCoordU F x)| := le_abs_self _
        _ ≤ Mψ := hMψ _
    · rw [hψ_zero x hx]; exact hMψ_nn
  -- Fix `ε > 0`; first pick `a > 0` by dominated convergence on `μ`
  intro ε hε
  have hdom_a : Tendsto (fun a : ℝ =>
      ∫ x : K.toSet, Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * ψt (K.flatCoordU F x.1)
        ∂(μ : Measure K.toSet)) atTop
      (nhds (∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mψ) ?_ ?_ (integrable_const Mψ) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _
      have hcont : Continuous fun x : K.toSet =>
          Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * ψt (K.flatCoordU F x.1) := by
        have h1 : Continuous (fun x : K.toSet => K.flatNormalVec F x.1) := by
          unfold flatNormalVec flatCoordU; fun_prop
        have h2 : Continuous (fun x : K.toSet => K.flatCoordU F x.1) := by
          unfold flatCoordU; fun_prop
        exact (by fun_prop : Continuous fun x : K.toSet => Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2)).mul
          (hψt_cont.comp h2)
      exact hcont.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖])
      calc Real.exp _ * |ψt (K.flatCoordU F x.1)| ≤ 1 * Mψ :=
            mul_le_mul hexp1 (hMψ _) (abs_nonneg _) zero_le_one
        _ = Mψ := one_mul Mψ
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hvn : K.flatNormalVec F x.1 = 0
      · -- `x ∈ z₀ + T_F`, so `x = z₀ + T(u_x)`
        have hx_eq : K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F x.1) = x.1 := by
          unfold flatNormalVec at hvn
          have := sub_eq_zero.mp hvn
          rw [← this]; abel
        have hval : ψt (K.flatCoordU F x.1) = (K.face F).indicator ψ x.1 := by
          by_cases hxF : x.1 ∈ K.face F
          · rw [indicator_of_mem hxF, hψt_eq, hx_eq]
          · rw [indicator_of_notMem hxF, hψt_eq, hx_eq]
            exact hψ_zero x.1 (fun h => hxF (hCψ_sub h))
        simp [hvn, hval]
      · -- `x ∉ z₀ + T_F`, hence `x ∉ K.face F` and `exp(-a ‖v_x‖^2 / 2) → 0`
        have hx_notF : x.1 ∉ K.face F := by
          intro hxF
          apply hvn
          have hspec := K.flatCoordU_spec hF hxF
          unfold flatNormalVec
          rw [sub_eq_zero]
          have : K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F x.1) - K.basePoint F =
              x.1 - K.basePoint F := congr_arg (· - K.basePoint F) hspec
          simpa [add_sub_cancel_left] using this.symm
        rw [indicator_of_notMem hx_notF]
        have hpos : 0 < ‖K.flatNormalVec F x.1‖ ^ 2 / 2 :=
          div_pos (sq_pos_of_pos (norm_pos_iff.mpr hvn)) two_pos
        have hexp0 : Tendsto (fun a : ℝ => Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2)) atTop (nhds 0) := by
          have : (fun a : ℝ => Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2)) =
              fun a : ℝ => Real.exp (-(a * (‖K.flatNormalVec F x.1‖ ^ 2 / 2))) := by
            ext a; congr 1; ring
          rw [this]
          exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hpos))
        simpa using hexp0.mul_const (ψt (K.flatCoordU F x.1))
  -- Choose `a > 0` such that the `μ`-integral is within `ε / 3` of `∫_F ψ dμ`
  rcases (Filter.eventually_atTop.mp (hdom_a.eventually (gt_mem_nhds (by linarith :
      (∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet)) <
      (∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet)) + ε / 3)))) with ⟨a₀, ha₀⟩
  set a := max a₀ 1
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_bound : ∫ x : K.toSet, Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * ψt (K.flatCoordU F x.1)
      ∂(μ : Measure K.toSet) < (∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet)) + ε / 3 :=
    ha₀ a (le_max_left _ _)
  -- Weak convergence `μ_α ⇒ μ` on the continuous function `g_a(x) = exp(-a ‖v_x‖^2 / 2) ψ̃(u_x)`
  let ga : BoundedContinuousFunction K.toSet ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K.toSet =>
      Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * ψt (K.flatCoordU F x.1), by
        have h1 : Continuous (fun x : K.toSet => K.flatNormalVec F x.1) := by
          unfold flatNormalVec flatCoordU; fun_prop
        have h2 : Continuous (fun x : K.toSet => K.flatCoordU F x.1) := by
          unfold flatCoordU; fun_prop
        exact (by fun_prop : Continuous fun x : K.toSet => Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2)).mul
          (hψt_cont.comp h2)⟩
  have hweak_ga := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv ga).eventually
    (gt_mem_nhds (by linarith : (∫ x, ga x ∂μ) < (∫ x, ga x ∂μ) + ε / 3))
  -- Uniform Gaussian smoothing convergence `ε_α < ε / 3`
  have hsmooth := ((tendsto_uniform_gaussian_smoothing k hψt_cont hψt_supp).comp hα_top).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  filter_upwards [hα_top.eventually (eventually_ge_atTop a), hweak_ga, hsmooth] with i hαa hga hsm
  set αi := α i
  have hαpos : 0 < αi := lt_of_lt_of_le hapos hαa
  have hker_le : ∀ x : K.toSet, K.flatTestKernel F αi ψ x.1 ≤ ga x + ε / 3 := by
    intro x
    unfold flatTestKernel
    have heq_int : ∫ u in K.flatDomain F,
        (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
        ψ (K.basePoint F + tangentMap (K.tangent F) u) =
        ∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * ψt u := by
      rw [← integral_indicator (K.flatDomain_isOpen hF).measurableSet]
      congr 1; ext u
      by_cases hu : u ∈ K.flatDomain F
      · rw [indicator_of_mem hu]; simp [ψt, hu]
      · rw [indicator_of_notMem hu]; simp [ψt, hu]
    rw [heq_int]
    have hsm_pt : |(∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * ψt u) - ψt (K.flatCoordU F x.1)| ≤ ε / 3 := by
      have hbdd : BddAbove (Set.range fun w : E k =>
          |(∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-αi * ‖u - w‖ ^ 2 / 2) * ψt u) - ψt w|) := by
        refine ⟨2 * Mψ, ?_⟩
        rintro _ ⟨w, rfl⟩
        have hgauss_int : Integrable (fun u : E k =>
            (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-αi * ‖u - w‖ ^ 2 / 2)) := by
          have h := (integrable_exp_neg_mul_norm_sq (n := k) (c := αi / 2) (by positivity)).comp_sub_right w
          exact (h.congr (Filter.Eventually.of_forall fun u => by ring_nf)).const_mul _
        have h1 : |∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-αi * ‖u - w‖ ^ 2 / 2) * ψt u| ≤ Mψ := by
          calc |∫ u, _| ≤ ∫ u, |(αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                  Real.exp (-αi * ‖u - w‖ ^ 2 / 2) * ψt u| := abs_integral_le_integral_abs
            _ ≤ ∫ u, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                  Real.exp (-αi * ‖u - w‖ ^ 2 / 2) * Mψ := by
                refine integral_mono ?_ (hgauss_int.mul_const Mψ) fun u => ?_
                · refine (hgauss_int.mul_const Mψ).mono'
                    ((by fun_prop : Continuous fun u => (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                      Real.exp (-αi * ‖u - w‖ ^ 2 / 2)).mul hψt_cont |>.abs).aestronglyMeasurable
                    (Filter.Eventually.of_forall fun u => ?_)
                  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (hMψ u) (by positivity)
                · rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (hMψ u) (by positivity)
            _ = Mψ := by rw [integral_mul_const, integral_gaussian_normalized k hαpos w, one_mul]
        calc |(∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-αi * ‖u - w‖ ^ 2 / 2) * ψt u) - ψt w|
            ≤ |∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-αi * ‖u - w‖ ^ 2 / 2) * ψt u| + |ψt w| := abs_sub _ _
          _ ≤ Mψ + Mψ := add_le_add h1 (hMψ w)
          _ = 2 * Mψ := by ring
      exact le_trans (le_csSup hbdd ⟨K.flatCoordU F x.1, rfl⟩) hsm.le
    have hexp_le : Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤
        Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖]
    have hexp1 : Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖])
    have hψt_nn : 0 ≤ ψt (K.flatCoordU F x.1) := by rw [hψt_eq]; exact hψ_nn _
    have hsm_up : ∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * ψt u ≤ ψt (K.flatCoordU F x.1) + ε / 3 := by
      linarith [(abs_le.mp hsm_pt).2]
    calc Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) *
          ∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * ψt u
        ≤ Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * (ψt (K.flatCoordU F x.1) + ε / 3) := by
          gcongr
      _ = Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * ψt (K.flatCoordU F x.1) +
          Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * (ε / 3) := by ring
      _ ≤ Real.exp (-a * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) * ψt (K.flatCoordU F x.1) + 1 * (ε / 3) := by
          gcongr
      _ = ga x + ε / 3 := by simp [ga]
  have hker_int : Integrable (fun x : K.toSet => K.flatTestKernel F αi ψ x.1) (μs i : Measure K.toSet) := by
    refine (integrable_const Mψ).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · unfold flatTestKernel
      have h1 : Measurable (fun x : K.toSet => Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2)) := by
        unfold flatNormalVec flatCoordU; fun_prop
      have h2 : Measurable (fun x : K.toSet => ∫ u in K.flatDomain F,
          (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) u)) := by
        have hjoint : Measurable (fun q : K.toSet × E k =>
            (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
            Real.exp (-αi * ‖q.2 - K.flatCoordU F q.1.1‖ ^ 2 / 2) *
            ψ (K.basePoint F + tangentMap (K.tangent F) q.2)) := by
          have hA : Measurable (fun q : K.toSet × E k =>
              (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-αi * ‖q.2 - K.flatCoordU F q.1.1‖ ^ 2 / 2)) := by
            unfold flatCoordU; fun_prop
          exact hA.mul (hψ_meas.comp (measurable_const.add
            ((tangentMap (K.tangent F)).continuous.measurable.comp measurable_snd)))
        exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
      exact (h1.mul h2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by
        unfold flatTestKernel
        exact mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg (K.flatDomain_isOpen hF).measurableSet
          fun _ _ => mul_nonneg (by positivity) (hψ_nn _)))]
      unfold flatTestKernel
      have hexp1 : Real.exp (-αi * ‖K.flatNormalVec F x.1‖ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖K.flatNormalVec F x.1‖])
      have hgauss_int : Integrable (fun u : E k =>
          (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)) := by
        have h := (integrable_exp_neg_mul_norm_sq (n := k) (c := αi / 2) (by positivity)).comp_sub_right
          (K.flatCoordU F x.1)
        exact (h.congr (Filter.Eventually.of_forall fun u => by ring_nf)).const_mul _
      have hint_le : ∫ u in K.flatDomain F, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) *
          ψ (K.basePoint F + tangentMap (K.tangent F) u) ≤ Mψ := by
        calc _ ≤ ∫ u in K.flatDomain F, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * Mψ := by
              refine setIntegral_mono_on ?_ (hgauss_int.mul_const Mψ).integrableOn
                (K.flatDomain_isOpen hF).measurableSet fun u _ =>
                  mul_le_mul_of_nonneg_left (hψ_bd _) (by positivity)
              refine (hgauss_int.mul_const Mψ).integrableOn.mono'
                (((by fun_prop : Continuous fun u => (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                  Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2)).mul hψt_cont).aestronglyMeasurable.congr
                  (Filter.Eventually.of_forall fun u => by simp [Pi.mul_apply, hψt_eq u]))
                (Filter.Eventually.of_forall fun u => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hψ_nn _))]
              exact mul_le_mul_of_nonneg_left (hψ_bd _) (by positivity)
          _ ≤ ∫ u : E k, (αi / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
                Real.exp (-αi * ‖u - K.flatCoordU F x.1‖ ^ 2 / 2) * Mψ :=
              setIntegral_le_integral (hgauss_int.mul_const Mψ) (Filter.Eventually.of_forall fun _ => by positivity)
          _ = Mψ := by rw [integral_mul_const, integral_gaussian_normalized k hαpos _, one_mul]
      calc _ ≤ 1 * Mψ := mul_le_mul hexp1 hint_le (setIntegral_nonneg (K.flatDomain_isOpen hF).measurableSet
            fun _ _ => mul_nonneg (by positivity) (hψ_nn _)) zero_le_one
        _ = Mψ := one_mul Mψ
  have h1 := K.integral_fiber_flat_le hF hαpos (μs i) hψ_meas hψ_nn hψ_bd
  have h2 : ∫ x : K.toSet, K.flatTestKernel F αi ψ x.1 ∂(μs i : Measure K.toSet) ≤
      (∫ x : K.toSet, ga x ∂(μs i : Measure K.toSet)) + ε / 3 := by
    have hga_int : Integrable (fun x : K.toSet => ga x) (μs i : Measure K.toSet) :=
      ga.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc _ ≤ ∫ x : K.toSet, (ga x + ε / 3) ∂(μs i : Measure K.toSet) :=
          integral_mono hker_int (hga_int.add (integrable_const _)) hker_le
      _ = (∫ x : K.toSet, ga x ∂(μs i : Measure K.toSet)) + ε / 3 := by
          rw [integral_add hga_int (integrable_const _), integral_const]; simp
  have hga_mu : ∫ x : K.toSet, ga x ∂(μ : Measure K.toSet) <
      (∫ x : K.toSet, (K.face F).indicator ψ x.1 ∂(μ : Measure K.toSet)) + ε / 3 := ha_bound
  linarith

/-! ### Part 3: Flat-Face Lower Bound for `μ_*` -/

/-- Fubini formula for `τ` restricted to a flat face `F`:
`∫⁻_{x ∈ F} φ(x) dτ(x) = w_F * ∫⁻_{u ∈ U_F} φ(z₀ + T_F(u)) du`. -/
lemma lintegral_tau_indicator_flat {F : K.FaceIdx} (hF : K.isFlat F)
    (φ : E n → ENNReal) (hφ : Measurable φ) :
    ∫⁻ x : K.toSet, (K.face F).indicator φ x.1 ∂K.tau =
      ENNReal.ofReal (K.faceWeight F) *
        ∫⁻ u in K.flatDomain F, φ (K.basePoint F + tangentMap (K.tangent F) u) := by
  set k := Module.finrank ℝ (K.tangent F)
  set m := Module.finrank ℝ ((K.tangent F)ᗮ : Submodule ℝ (E n))
  set e : E k × E m → E n := fun p =>
    K.basePoint F + tangentMap (K.tangent F) p.1 + normalMap (K.tangent F) p.2
  have hmp : MeasurePreserving e ((volume : Measure (E k)).prod (volume : Measure (E m)))
      (volume : Measure (E n)) := measurePreserving_orthoSplit (K.tangent F) (K.basePoint F)
  have hemb : MeasurableEmbedding e := by
    have h2 : e = (fun y => K.basePoint F + y) ∘ (orthoSplitEquiv (K.tangent F)) ∘
        (prodEuclideanEquivSum k m) := by
      ext p; dsimp only [Function.comp_apply, e]; rw [orthoSplitEquiv_comp_prod, add_assoc]
    rw [h2]
    exact (measurableEmbedding_addLeft (K.basePoint F)).comp
      ((orthoSplitEquiv (K.tangent F)).toHomeomorph.measurableEmbedding.comp
        (prodEuclideanEquivSum k m).measurableEmbedding)
  unfold tau
  rw [lintegral_map (show Measurable (fun x : K.toSet => (K.face F).indicator φ x.1) from
    (hφ.indicator (K.face_measurable F)).comp measurable_subtype_coe) K.measurable_projSub]
  unfold envLeb
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun y => ENNReal.ofReal (K.envG y)) from
      ENNReal.measurable_ofReal.comp K.measurable_envG)
    (show Measurable (fun y => (K.face F).indicator φ (K.projSub y).1) from
      (hφ.indicator (K.face_measurable F)).comp K.measurable_proj)]
  rw [← hmp.lintegral_comp_emb hemb]
  have hpre : ∀ p : E k × E m,
      ENNReal.ofReal (K.envG (e p)) * (K.face F).indicator φ (K.proj (e p)) =
      (K.flatDomain F ×ˢ K.flatNormalCoord F).indicator
        (fun p => ENNReal.ofReal (Real.exp (-(‖p.2‖ ^ 2) / 2)) *
          φ (K.basePoint F + tangentMap (K.tangent F) p.1)) p := by
    rintro ⟨u, v⟩
    by_cases hp : (u, v) ∈ K.flatDomain F ×ˢ K.flatNormalCoord F
    · rw [indicator_of_mem hp]
      have hyF : e (u, v) ∈ K.fiber F := (K.mem_fiber_flat_iff hF u v).mpr hp
      have hpi := K.proj_flat_coord hp.1 hp.2
      have hg : K.envG (e (u, v)) = Real.exp (-(‖v‖ ^ 2) / 2) := by
        unfold envG; rw [hpi]
        have : e (u, v) - (K.basePoint F + tangentMap (K.tangent F) u) = normalMap (K.tangent F) v := by
          simp [e]
        rw [this, LinearIsometry.norm_map]
      have hface : K.basePoint F + tangentMap (K.tangent F) u ∈ K.face F := hp.1
      dsimp only
      rw [hg, hpi, indicator_of_mem hface]
    · rw [indicator_of_notMem hp]
      have hnot : e (u, v) ∉ K.fiber F := mt (K.mem_fiber_flat_iff hF u v).mp hp
      rw [indicator_of_notMem (show K.proj (e (u, v)) ∉ K.face F from hnot), mul_zero]
  simp only [Pi.mul_apply, projSub]
  simp_rw [hpre]
  rw [lintegral_indicator ((K.flatDomain_isOpen hF).measurableSet.prod (K.flatNormalCoord_isClosed F).measurableSet),
      ← Measure.prod_restrict,
      lintegral_prod _ (show AEMeasurable (fun p : E k × E m =>
        ENNReal.ofReal (Real.exp (-(‖p.2‖ ^ 2) / 2)) *
          φ (K.basePoint F + tangentMap (K.tangent F) p.1)) _ from
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (hφ.comp (measurable_const.add ((tangentMap _).continuous.measurable.comp measurable_fst)))).aemeasurable)]
  have hv_int : IntegrableOn (fun v : E m => Real.exp (-(‖v‖ ^ 2) / 2)) (K.flatNormalCoord F) := by
    have h := integrable_exp_neg_mul_norm_sq (n := m) (c := (1 / 2 : ℝ)) (by positivity)
    exact (h.congr (Filter.Eventually.of_forall fun v => by ring_nf)).integrableOn
  have hinner : ∀ u : E k,
      (∫⁻ v in K.flatNormalCoord F,
        ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2) / 2)) *
        φ (K.basePoint F + tangentMap (K.tangent F) u)) =
      ENNReal.ofReal (K.faceWeight F) * φ (K.basePoint F + tangentMap (K.tangent F) u) := by
    intro u
    rw [lintegral_mul_const _ (show Measurable (fun v : E m => ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2) / 2))) from
          ENNReal.measurable_ofReal.comp (by fun_prop)),
        ← ofReal_integral_eq_lintegral_ofReal hv_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
        ← K.faceWeight_eq_integral_flatNormalCoord hF]
  refine (lintegral_congr fun u => hinner u).trans ?_
  exact lintegral_const_mul _ (show Measurable (fun u : E k =>
      φ (K.basePoint F + tangentMap (K.tangent F) u)) from
    hφ.comp (measurable_const.add (tangentMap _).continuous.measurable))

/-- Integral lower bound \eqref{eq:flat-lower-int} on `u_α(y; μ_*)` for a flat face `F`. -/
lemma uAlpha_muStar_flat_ge (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {F : K.FaceIdx} (hF : K.isFlat F) {α : ℝ} (hα : 0 < α)
    {y : E n} (hy : y ∈ K.fiber F) :
    ∫⁻ u' in K.flatDomain F,
      ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((Module.finrank ℝ (K.tangent F) : ℝ) / 2) *
        Real.exp (-α * ‖K.flatCoordU F (K.proj y) - u'‖ ^ 2 / 2) *
        (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹) ≤
    ENNReal.ofReal (K.uAlpha α y (K.muStar hn P hP)) := by
  set k := Module.finrank ℝ (K.tangent F)
  have hD : K.DAlpha α y = (2 * Real.pi / α) ^ ((k : ℝ) / 2) * K.faceWeight F := by
    unfold DAlpha dimAt
    rw [K.faceOf_eq_of_mem hy, K.faceDim_eq_finrank_tangent hF,
        K.hFun_eq_faceWeight_of_flat hF hy]
  have hDinv : (K.DAlpha α y)⁻¹ = (K.faceWeight F)⁻¹ * (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) := by
    rw [hD, mul_inv, mul_comm, ← Real.inv_rpow (by positivity), inv_div]
  have hint_mu : Integrable (fun x : K.toSet => Real.exp (-α * K.deltaSq y x.1 / 2))
      (K.muStar hn P hP : Measure K.toSet) :=
    (by unfold deltaSq; fun_prop : Continuous fun x : K.toSet =>
      Real.exp (-α * K.deltaSq y x.1 / 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [K.uAlpha_eq_integral_deltaSq y (K.muStar hn P hP),
      ENNReal.ofReal_mul (inv_nonneg.mpr (K.DAlpha_pos hα y).le),
      ofReal_integral_eq_lintegral_ofReal hint_mu (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  -- Keep only the `τ / q` component of `μ_*` restricted to `K.face F`
  have hle1 : ∫⁻ x : K.toSet, (K.face F).indicator
      (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun hn P hP z)⁻¹)) x.1 ∂K.tau ≤
      ∫⁻ x : K.toSet, ENNReal.ofReal (Real.exp (-α * K.deltaSq y x.1 / 2)) ∂(K.muStar hn P hP : Measure K.toSet) := by
    unfold muStar
    simp only [ProbabilityMeasure.coe_mk, lintegral_add_measure]
    refine le_add_right ?_
    rw [lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun x : K.toSet => ENNReal.ofReal ((K.qFun hn P hP x.1)⁻¹)) from
        ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_const.mul
          ((measurable_norm.comp measurable_subtype_coe).pow_const 2))).inv))
      (show Measurable (fun x : K.toSet => ENNReal.ofReal (Real.exp (-α * K.deltaSq y x.1 / 2))) from
        ENNReal.measurable_ofReal.comp (by unfold deltaSq; fun_prop))]
    refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    by_cases hx : x.1 ∈ K.face F
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (by
        have hprops := K.optParams_props hn P hP
        exact inv_nonneg.mpr (add_nonneg hprops.1 (mul_nonneg hprops.2.1 (sq_nonneg _)))),
        mul_comm]
    · rw [indicator_of_notMem hx]; exact bot_le
  have hmul_le : ENNReal.ofReal (K.DAlpha α y)⁻¹ *
      ∫⁻ x : K.toSet, (K.face F).indicator
        (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun hn P hP z)⁻¹)) x.1 ∂K.tau ≤
      ENNReal.ofReal (K.DAlpha α y)⁻¹ *
      ∫⁻ x : K.toSet, ENNReal.ofReal (Real.exp (-α * K.deltaSq y x.1 / 2)) ∂(K.muStar hn P hP : Measure K.toSet) := by
    gcongr
  refine le_trans ?_ hmul_le
  rw [K.lintegral_tau_indicator_flat hF
    (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun hn P hP z)⁻¹))
    (show Measurable (fun z => ENNReal.ofReal (Real.exp (-α * K.deltaSq y z / 2) * (K.qFun hn P hP z)⁻¹)) from
      ENNReal.measurable_ofReal.comp (by unfold deltaSq qFun; fun_prop)),
    ← mul_assoc, hDinv]
  have hcancel : ((K.faceWeight F)⁻¹ * (α / (2 * Real.pi)) ^ ((k : ℝ) / 2)) * K.faceWeight F =
      (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) := by
    rw [mul_comm (K.faceWeight F)⁻¹, mul_assoc, inv_mul_cancel₀ (K.faceWeight_pos F).ne', mul_one]
  rw [show ENNReal.ofReal ((K.faceWeight F)⁻¹ * (α / (2 * Real.pi)) ^ ((k : ℝ) / 2)) *
        ENNReal.ofReal (K.faceWeight F) = ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2)) by
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (K.faceWeight_pos F).le) (by positivity)), hcancel],
    ← lintegral_const_mul _ (show Measurable (fun u' => ENNReal.ofReal
      (Real.exp (-α * K.deltaSq y (K.basePoint F + tangentMap (K.tangent F) u') / 2) *
        (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹)) from
      ENNReal.measurable_ofReal.comp (by unfold deltaSq qFun; fun_prop))]
  refine setLIntegral_mono' (K.flatDomain_isOpen hF).measurableSet fun u' hu' => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi_eq : K.proj y = K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F (K.proj y)) :=
    (K.flatCoordU_spec hF hy).symm
  have horth : y - K.proj y ∈ (K.tangent F)ᗮ := by
    cases K with
    | ball A hA hn2 =>
      change F = false at hF; subst hF
      have hball : y ∈ Metric.ball (0 : E n) A := by rwa [fiber_ball_interior hA hn2] at hy
      have hproj : (ValidSet.ball A hA hn2).proj y = y :=
        (ValidSet.ball A hA hn2).proj_eq_self (Metric.ball_subset_closedBall hball)
      rw [hproj, sub_self]; exact Submodule.zero_mem _
    | polytope P =>
      exact ((P.mem_normalCone_iff hy (y - (ValidSet.polytope P).proj y)).mpr
        (fun x hx => (ValidSet.polytope P).inner_sub_proj_le_zero y hx)).1
  have hΔ_eq : K.deltaSq y (K.basePoint F + tangentMap (K.tangent F) u') =
      ‖K.flatCoordU F (K.proj y) - u'‖ ^ 2 := by
    unfold deltaSq
    have hdiff : y - (K.basePoint F + tangentMap (K.tangent F) u') =
        (y - K.proj y) + tangentMap (K.tangent F) (K.flatCoordU F (K.proj y) - u') := by
      rw [map_sub]
      calc y - (K.basePoint F + tangentMap (K.tangent F) u')
          = (y - (K.basePoint F + tangentMap (K.tangent F) (K.flatCoordU F (K.proj y)))) +
              (tangentMap (K.tangent F) (K.flatCoordU F (K.proj y)) - tangentMap (K.tangent F) u') := by abel
        _ = (y - K.proj y) +
              (tangentMap (K.tangent F) (K.flatCoordU F (K.proj y)) - tangentMap (K.tangent F) u') := by
            rw [← hpi_eq]
    have hinner : inner ℝ (y - K.proj y) (tangentMap (K.tangent F) (K.flatCoordU F (K.proj y) - u')) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (tangentMap_mem _ _) horth
    rw [hdiff, norm_add_sq_real, hinner, mul_zero, add_zero, LinearIsometry.norm_map]
    ring
  rw [hΔ_eq, mul_assoc]

/-- **Lemma 2 (Part 3a, uniform floor for `μ_*` on flat face `F`):**
There exists `b_{0,F} > 0` such that `u_α(y; μ_*) ≥ b_{0,F}` for all `y ∈ E_F` and `α ≥ 1`. -/
theorem flat_lower_floor_muStar (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {F : K.FaceIdx} (hF : K.isFlat F) :
    ∃ b₀ > 0, ∀ α : ℝ, 1 ≤ α → ∀ y ∈ K.fiber F, b₀ ≤ K.uAlpha α y (K.muStar hn P hP) := by
  set k := Module.finrank ℝ (K.tangent F)
  rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
  have hprops := K.optParams_props hn P hP
  set qMax := (K.optParams hn P hP).1 + (K.optParams hn P hP).2.1 * R ^ 2
  have hqMax_pos : 0 < qMax := by
    have h1 := hprops.2.2.2.2.1 (R • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) (by
      intro h
      have := congr_arg (fun v : E n => v ⟨0, by omega⟩) h
      simp at this; linarith)
    have hnorm : ‖R • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hRpos.le, norm_single_one, mul_one]
    simpa [qMax, hnorm] using h1
  have hq_le_max : ∀ x ∈ K.toSet, K.qFun hn P hP x ≤ qMax := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxR
    unfold qFun; dsimp only [qMax]
    have hlam := hprops.2.1
    nlinarith
  -- Pick an intrinsic ball `Metric.closedBall x₀ ρ ⊆ K.flatDomain F` with `ρ > 0`
  rcases Metric.isOpen_iff.mp (K.flatDomain_isOpen hF) 0 (by simp [flatDomain, K.basePoint_mem F])
    with ⟨r, hr, hball⟩
  set ρ := r / 2
  have hρ : 0 < ρ := by positivity
  have hcl_sub : Metric.closedBall (0 : E k) ρ ⊆ K.flatDomain F :=
    (Metric.closedBall_subset_ball (show ρ < r by dsimp [ρ]; linarith)).trans hball
  -- Uniform floor constant `b₀ = (2π)^{-k/2} * volume.real (closedBall 0 ρ) * exp(-2 R^2) / qMax`
  have hvol_pos : 0 < (volume : Measure (E k)).real (Metric.closedBall (0 : E k) ρ) := by
    rw [Measure.real]
    have hlt : (volume : Measure (E k)) (Metric.closedBall (0 : E k) ρ) < ⊤ :=
      measure_closedBall_lt_top
    have hpos : 0 < (volume : Measure (E k)) (Metric.closedBall (0 : E k) ρ) :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hρ) (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  refine ⟨(2 * Real.pi) ^ (-(k : ℝ) / 2) * (volume : Measure (E k)).real (Metric.closedBall (0 : E k) ρ) *
      Real.exp (-2 * R ^ 2) * qMax⁻¹, by positivity, fun α hα y hy => ?_⟩
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hsqrt_ge : 1 ≤ Real.sqrt α := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα
  have hsqrt_pos : 0 < Real.sqrt α := lt_of_lt_of_le zero_lt_one hsqrt_ge
  set s := (Real.sqrt α)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hsqrt_pos
  have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
  set u := K.flatCoordU F (K.proj y)
  have hu_mem : u ∈ K.flatDomain F := by
    rw [flatDomain, mem_ofPred_eq, K.flatCoordU_spec hF hy]; exact hy
  -- Homothety ball `S = closedBall ((1 - s) • u) (s * ρ) ⊆ K.flatDomain F`
  let S : Set (E k) := Metric.closedBall ((1 - s) • u) (s * ρ)
  have hS_sub : S ⊆ K.flatDomain F := by
    intro u' hu'
    rw [Metric.mem_closedBall, dist_eq_norm] at hu'
    -- Write `u' = (1 - s) • u + s • w` with `w = s⁻¹ • (u' - (1 - s) • u) ∈ closedBall 0 ρ`
    let w : E k := s⁻¹ • (u' - (1 - s) • u)
    have hw_mem : w ∈ Metric.closedBall (0 : E k) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      calc s⁻¹ * ‖u' - (1 - s) • u‖ ≤ s⁻¹ * (s * ρ) := by gcongr
        _ = ρ := inv_mul_cancel_left₀ hs_pos.ne' ρ
    have hu'_eq : u' = (1 - s) • u + s • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hs_pos.ne']
    rw [hu'_eq]
    exact K.flatDomain_convex hF hu_mem (hcl_sub hw_mem) (by linarith) hs_pos.le (by ring)
  -- On `S`, `‖u - u'‖ ≤ 2 * s * R`
  have hS_dist : ∀ u' ∈ S, ‖u - u'‖ ≤ 2 * s * R := by
    intro u' hu'
    rw [Metric.mem_closedBall, dist_eq_norm] at hu'
    let w : E k := s⁻¹ • (u' - (1 - s) • u)
    have hw_mem : w ∈ K.flatDomain F := by
      apply hcl_sub
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      calc s⁻¹ * ‖u' - (1 - s) • u‖ ≤ s⁻¹ * (s * ρ) := by gcongr
        _ = ρ := inv_mul_cancel_left₀ hs_pos.ne' ρ
    have hdiff_eq : u - u' = s • (u - w) := by
      have hsw : s • w = u' - (1 - s) • u := by
        simp only [w, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      rw [smul_sub, hsw, sub_smul, one_smul]
      abel
    have hnorm_uw : ‖u - w‖ ≤ 2 * R := by
      have h1 : ‖K.basePoint F + tangentMap (K.tangent F) u‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR (K.face_subset F hu_mem)
      have h2 : ‖K.basePoint F + tangentMap (K.tangent F) w‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR (K.face_subset F hw_mem)
      calc ‖u - w‖ = ‖tangentMap (K.tangent F) (u - w)‖ := (LinearIsometry.norm_map _ _).symm
        _ = ‖(K.basePoint F + tangentMap (K.tangent F) u) -
              (K.basePoint F + tangentMap (K.tangent F) w)‖ := by rw [map_sub]; congr 1; abel
        _ ≤ ‖K.basePoint F + tangentMap (K.tangent F) u‖ +
            ‖K.basePoint F + tangentMap (K.tangent F) w‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hs_pos.le]
    nlinarith
  -- Compare `ENNReal.ofReal b₀` against `ENNReal.ofReal (uAlpha α y μ_*)`
  rw [← ENNReal.ofReal_le_ofReal_iff (K.uAlpha_pos hαpos y (K.muStar hn P hP)).le]
  refine le_trans ?_ (K.uAlpha_muStar_flat_ge hn P hP hF hαpos hy)
  -- Restrict to `S` and bound the integrand from below on `S`
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  refine le_trans ?_ (lintegral_mono_set hS_sub)
  have hvol_S : (volume : Measure (E k)) S =
      ENNReal.ofReal (s ^ k * (volume : Measure (E k)).real (Metric.closedBall (0 : E k) ρ)) := by
    have h1 : S = ((1 - s) • u) +ᵥ (s • Metric.closedBall (0 : E k) ρ) := by
      ext x; simp only [S, Set.mem_vadd_set, Set.mem_smul_set, Metric.mem_closedBall, dist_eq_norm,
        sub_zero, vadd_eq_add]
      constructor
      · intro hx
        refine ⟨x - (1 - s) • u, ⟨s⁻¹ • (x - (1 - s) • u), ?_, ?_⟩, by abel⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
          calc s⁻¹ * ‖x - (1 - s) • u‖ ≤ s⁻¹ * (s * ρ) := by gcongr
            _ = ρ := inv_mul_cancel_left₀ hs_pos.ne' ρ
        · simp [smul_smul, mul_inv_cancel₀ hs_pos.ne']
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_mul_of_nonneg_left hw hs_pos.le
    rw [h1, measure_vadd, Measure.addHaar_smul_of_nonneg volume hs_pos.le,
        finrank_euclideanSpace_fin, ENNReal.ofReal_mul (pow_nonneg hs_pos.le k)]
    congr 1
    rw [Measure.real, ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)]
  -- Show `q(z₀ + T(u')) > 0` for `volume`-a.e. `u' ∈ S`
  have hae_qpos : ∀ᵐ u' ∂(volume.restrict S),
      0 < K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u') := by
    by_cases hk0 : k = 0
    · -- If `k = 0`, `z₀ ≠ 0` because `0 ∈ interior K` has `dim = n ≥ 1`
      have hz0_ne : K.basePoint F ≠ 0 := by
        intro hz0
        have hzero_int : K.basePoint F ∈ interior K.toSet := hz0.symm ▸ K.zero_mem_interior
        cases K with
        | ball A hA hn2 =>
          change F = false at hF; subst hF
          have hdim : k = n := by
            change Module.finrank ℝ (⊤ : Submodule ℝ (E n)) = n
            rw [finrank_top, finrank_euclideanSpace_fin]
          omega
        | polytope P =>
          -- `0 ∈ interior P.toSet` implies `∀ i ∈ F.1, P.a i = 0`!
          have ha_zero : ∀ i ∈ F.1, P.a i = 0 := by
            intro i hi
            by_contra hai
            rcases Metric.isOpen_iff.mp isOpen_interior (0 : E n) P.zero_mem_interior with ⟨r', hr', hsub'⟩
            set v := (r' / (2 * ‖P.a i‖)) • P.a i
            have hv_norm : ‖v‖ < r' := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              have : r' / (2 * ‖P.a i‖) * ‖P.a i‖ = r' / 2 := by field_simp [norm_ne_zero_iff.mpr hai]
              linarith
            have hv_mem : v ∈ P.toSet := interior_subset (hsub' (by simpa [Metric.mem_ball, dist_zero_right] using hv_norm))
            have hle := hv_mem i
            have heq0 : P.b i = 0 := by
              have h := ((ValidSet.polytope P).basePoint_mem F).2.1 i hi
              rw [hz0, inner_zero_right] at h
              exact h.symm
            rw [heq0] at hle
            have hpos : 0 < inner ℝ (P.a i) v := by
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
              exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hai))
            linarith
          have hT_top : P.tangentSubspace F.1 = ⊤ := by
            rw [eq_top_iff]; intro w _
            rw [P.mem_tangentSubspace_iff]
            intro i hi; rw [ha_zero i hi, inner_zero_left]
          have hdim : k = n := by
            change Module.finrank ℝ (P.tangentSubspace F.1) = n
            rw [hT_top, finrank_top, finrank_euclideanSpace_fin]
          omega
      refine Filter.Eventually.of_forall fun u' => ?_
      have hu'0 : u' = 0 := by
        haveI : Subsingleton (E k) := by rw [hk0]; infer_instance
        exact Subsingleton.elim u' 0
      rw [hu'0, map_zero, add_zero]
      exact hprops.2.2.2.2.1 (K.basePoint F) hz0_ne
    · -- `k ≥ 1`: the preimage of `{0}` under the injective map `u' ↦ z₀ + T(u')` has at most 1 point, hence measure 0
      haveI : Nontrivial (E k) := by
        refine ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hk0⟩ 1, ?_⟩⟩
        intro h
        have := congr_arg (fun v : E k => v ⟨0, Nat.pos_of_ne_zero hk0⟩) h
        simp at this
      have hnull : (volume : Measure (E k)) {u' : E k | K.basePoint F + tangentMap (K.tangent F) u' = 0} = 0 := by
        by_cases hne : ({u' : E k | K.basePoint F + tangentMap (K.tangent F) u' = 0}).Nonempty
        · rcases hne with ⟨u₀, hu₀⟩
          have hsub : {u' : E k | K.basePoint F + tangentMap (K.tangent F) u' = 0} ⊆ {u₀} := by
            intro u' hu'
            rw [mem_singleton_iff]
            have h1 : tangentMap (K.tangent F) u' = tangentMap (K.tangent F) u₀ := by
              have hA : K.basePoint F + tangentMap (K.tangent F) u' =
                  K.basePoint F + tangentMap (K.tangent F) u₀ := hu'.trans hu₀.symm
              exact add_left_cancel hA
            exact (tangentMap (K.tangent F)).injective h1
          exact measure_mono_null hsub (measure_singleton u₀)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      have hae_ne : ∀ᵐ u' ∂(volume : Measure (E k)), K.basePoint F + tangentMap (K.tangent F) u' ≠ 0 := by
        rw [ae_iff]; simpa using hnull
      filter_upwards [ae_restrict_of_ae hae_ne] with u' hu'
      exact hprops.2.2.2.2.1 _ hu'
  have hpointwise : ∀ᵐ u' ∂(volume.restrict S),
      ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-2 * R ^ 2) * qMax⁻¹) ≤
      ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - u'‖ ^ 2 / 2) *
        (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹) := by
    filter_upwards [ae_restrict_mem hS_meas, hae_qpos] with u' hu' hqpos
    apply ENNReal.ofReal_le_ofReal
    have hdist : ‖u - u'‖ ≤ 2 * s * R := hS_dist u' hu'
    have hsq : α * ‖u - u'‖ ^ 2 / 2 ≤ 2 * R ^ 2 := by
      have h1 : ‖u - u'‖ ^ 2 ≤ (2 * s * R) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (u - u')]) hdist
      have hs2 : α * s ^ 2 = 1 := by
        unfold s; rw [inv_pow, Real.sq_sqrt hαpos.le, mul_inv_cancel₀ hαpos.ne']
      calc α * ‖u - u'‖ ^ 2 / 2 ≤ α * (2 * s * R) ^ 2 / 2 := by gcongr
        _ = 2 * (α * s ^ 2) * R ^ 2 := by ring
        _ = 2 * R ^ 2 := by rw [hs2]; ring
    have hexp : Real.exp (-2 * R ^ 2) ≤ Real.exp (-α * ‖u - u'‖ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hqinv : qMax⁻¹ ≤ (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹ :=
      inv_anti₀ hqpos (hq_le_max _ (K.face_subset F (hS_sub hu')))
    gcongr
  have hconst_int : ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-2 * R ^ 2) * qMax⁻¹) *
      (volume : Measure (E k)) S ≤
      ∫⁻ u' in S, ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - u'‖ ^ 2 / 2) *
        (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹) := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae hpointwise
  refine le_trans ?_ hconst_int
  rw [hvol_S, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * s ^ k = (2 * Real.pi) ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_natCast s k]
    have hs_rpow : s ^ (k : ℝ) = α ^ (-(k : ℝ) / 2) := by
      unfold s
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hαpos.le, ← Real.rpow_mul hαpos.le]
      congr 1; ring
    rw [hs_rpow, Real.div_rpow hαpos.le (by positivity), div_eq_mul_inv, mul_comm _ ((2 * Real.pi) ^ _)⁻¹,
        mul_assoc, ← Real.rpow_add hαpos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, mul_one, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have heq : (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-2 * R ^ 2) * qMax⁻¹ *
      (s ^ k * (volume : Measure (E k)).real (Metric.closedBall (0 : E k) ρ)) =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * (volume : Measure (E k)).real (Metric.closedBall (0 : E k) ρ) *
      Real.exp (-2 * R ^ 2) * qMax⁻¹ := by
    calc _ = ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * s ^ k) *
            (volume : Measure (E k)).real (Metric.closedBall (0 : E k) ρ) *
            Real.exp (-2 * R ^ 2) * qMax⁻¹ := by ring
      _ = _ := by rw [hcancel]
  exact heq.ge

/-- **Lemma 2 (Part 3b, pointwise `liminf` lower bound for `μ_*` on flat face `F`):**
For every `y ∈ E_F` with `q(π y) > 0` and every `ε > 0`, eventually
`u_α(y; μ_*) ≥ 1 / q(π y) - ε`. -/
theorem flat_lower_liminf_muStar (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {F : K.FaceIdx} (hF : K.isFlat F) {y : E n} (hy : y ∈ K.fiber F)
    (hqpos : 0 < K.qFun hn P hP (K.proj y)) :
    ∀ ε > 0, ∀ᶠ α : ℝ in atTop,
      (K.qFun hn P hP (K.proj y))⁻¹ - ε ≤ K.uAlpha α y (K.muStar hn P hP) := by
  intro ε hε
  set k := Module.finrank ℝ (K.tangent F)
  set u := K.flatCoordU F (K.proj y)
  have hpi_eq : K.basePoint F + tangentMap (K.tangent F) u = K.proj y :=
    K.flatCoordU_spec hF hy
  have hu_mem : u ∈ K.flatDomain F := by
    rw [flatDomain, mem_ofPred_eq, hpi_eq]; exact hy
  -- Pick `δ > 0` such that `ball u δ ⊆ U_F` and on `ball u δ`, `q(z₀ + T(u'))⁻¹ ≥ q(π y)⁻¹ - ε / 2`
  have hcont_qinv : ContinuousAt (fun u' : E k =>
      (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹) u := by
    refine ContinuousAt.inv₀ ?_ (by rw [hpi_eq]; exact hqpos.ne')
    have hcont : Continuous (fun u' : E k => K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u')) := by
      unfold qFun
      exact continuous_const.add (continuous_const.mul
        ((continuous_norm.comp (continuous_const.add (tangentMap (K.tangent F)).continuous)).pow 2))
    exact hcont.continuousAt
  have hnhds1 : K.flatDomain F ∈ 𝓝 u := (K.flatDomain_isOpen hF).mem_nhds hu_mem
  have hnhds2 : {u' : E k | (K.qFun hn P hP (K.proj y))⁻¹ - ε / 2 <
      (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹} ∈ 𝓝 u := by
    refine hcont_qinv.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds ?_)
    show (K.qFun hn P hP (K.proj y))⁻¹ - ε / 2 <
      (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u))⁻¹
    rw [hpi_eq]; linarith
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2) with ⟨δ, hδ, hδ_sub⟩
  -- Gaussian tail outside `ball u δ` is `< ε / (2 * (q(π y)⁻¹ + 1))` for large `α`
  set M₀ := max ((K.qFun hn P hP (K.proj y))⁻¹ - ε / 2) 0
  have htail := (tendsto_gaussian_tail_zero k hδ).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (2 * (M₀ + 1))))
  filter_upwards [eventually_gt_atTop (0 : ℝ), htail] with α hα htail_lt
  -- Compare `ENNReal.ofReal`
  by_cases hM₀_zero : (K.qFun hn P hP (K.proj y))⁻¹ - ε ≤ 0
  · exact le_trans hM₀_zero (K.uAlpha_pos hα y _).le
  · push Not at hM₀_zero
    rw [← ENNReal.ofReal_le_ofReal_iff (K.uAlpha_pos hα y _).le]
    refine le_trans ?_ (K.uAlpha_muStar_flat_ge hn P hP hF hα hy)
    have hball_sub : Metric.ball u δ ⊆ K.flatDomain F := fun u' hu' => (hδ_sub hu').1
    refine le_trans ?_ (lintegral_mono_set hball_sub)
    have hM₀_pos : 0 < (K.qFun hn P hP (K.proj y))⁻¹ - ε / 2 := by linarith
    have hpt : ∀ u' ∈ Metric.ball u δ,
        ENNReal.ofReal (((K.qFun hn P hP (K.proj y))⁻¹ - ε / 2) *
          ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - u'‖ ^ 2 / 2))) ≤
        ENNReal.ofReal ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - u'‖ ^ 2 / 2) *
          (K.qFun hn P hP (K.basePoint F + tangentMap (K.tangent F) u'))⁻¹) := by
      intro u' hu'
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm ((K.qFun hn P hP (K.proj y))⁻¹ - ε / 2)]
      exact mul_le_mul_of_nonneg_left (hδ_sub hu').2.le (by positivity)
    refine le_trans ?_ (setLIntegral_mono' measurableSet_ball hpt)
    have hgauss_int : Integrable (fun u' : E k =>
        ((K.qFun hn P hP (K.proj y))⁻¹ - ε / 2) *
          ((α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - u'‖ ^ 2 / 2))) := by
      have h := (integrable_exp_neg_mul_norm_sq (n := k) (c := α / 2) (by positivity)).comp_sub_left u
      exact ((h.congr (Filter.Eventually.of_forall fun u' => by ring_nf)).const_mul _).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hgauss_int.integrableOn
      (Filter.Eventually.of_forall fun _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    -- `∫_{ball u δ} G = 1 - ∫_{‖u - u'‖ ≥ δ} G = 1 - ∫_{‖v‖ ≥ δ} G`
    have hgauss_only : Integrable (fun u' : E k =>
        (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - u'‖ ^ 2 / 2)) := by
      have h := (integrable_exp_neg_mul_norm_sq (n := k) (c := α / 2) (by positivity)).comp_sub_left u
      exact (h.congr (Filter.Eventually.of_forall fun u' => by ring_nf)).const_mul _
    have hcompl : (Metric.ball u δ)ᶜ = {u' : E k | δ ≤ ‖u' - u‖} := by
      ext u'
      change u' ∉ Metric.ball u δ ↔ δ ≤ ‖u' - u‖
      simp [Metric.mem_ball, dist_eq_norm]
    have hsum1 : (∫ u' in Metric.ball u δ, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - u'‖ ^ 2 / 2)) +
      (∫ u' in (Metric.ball u δ)ᶜ, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - u'‖ ^ 2 / 2)) = 1 := by
      rw [integral_add_compl measurableSet_ball hgauss_only]
      have heq : (fun u' : E k => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u - u'‖ ^ 2 / 2)) =
          fun u' : E k => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖u' - u‖ ^ 2 / 2) := by
        ext u'; rw [norm_sub_rev]
      rw [heq]
      exact integral_gaussian_normalized k hα u
    have htail_eq : (∫ u' in (Metric.ball u δ)ᶜ, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
        Real.exp (-α * ‖u - u'‖ ^ 2 / 2)) =
        ∫ v in {v : E k | δ ≤ ‖v‖}, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖v‖ ^ 2 / 2) := by
      rw [hcompl]
      have heq : ∀ u' : E k, Real.exp (-α * ‖u - u'‖ ^ 2 / 2) = Real.exp (-α * ‖u' - u‖ ^ 2 / 2) :=
        fun u' => by rw [norm_sub_rev]
      simp_rw [heq]
      exact (measurePreserving_sub_right (volume : Measure (E k)) u).setIntegral_preimage_emb
        (measurableEmbedding_subRight u)
        (fun v : E k => (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) * Real.exp (-α * ‖v‖ ^ 2 / 2))
        {v : E k | δ ≤ ‖v‖}
    have hball_ge : 1 - ε / (2 * (M₀ + 1)) ≤
        ∫ u' in Metric.ball u δ, (α / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
          Real.exp (-α * ‖u - u'‖ ^ 2 / 2) := by
      linarith
    have hM₀_ge : (K.qFun hn P hP (K.proj y))⁻¹ - ε / 2 ≤ M₀ := le_max_left _ _
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    have hprod_err : ((K.qFun hn P hP (K.proj y))⁻¹ - ε / 2) * (ε / (2 * (M₀ + 1))) ≤ ε / 2 := by
      calc ((K.qFun hn P hP (K.proj y))⁻¹ - ε / 2) * (ε / (2 * (M₀ + 1)))
          ≤ M₀ * (ε / (2 * (M₀ + 1))) := by gcongr
        _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    nlinarith

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder

