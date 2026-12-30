import InfoTheory.PaperProofs.SibsonLargeOrderSupport.KernelCombine

/-!
# Centered Objective, Fatou Lower Bound, and Facewise Dual Upper Bound

Implements Steps 1–2 of the proof of Theorem 1 (`thm:main`):

* `ValidSet.meanDim`: `𝔼_0[k(Y_0)] = J⁻¹ ∫ g(y) k(y) dy`.
* `ValidSet.orderOneConst`: `D = 𝔼_0[log((2π)^{k(Y_0)/2} h(Y_0) / q(π Y_0))]`.
* `ValidSet.BAlpha`: `B_α(ν) = α (F_α(ν) - J) - ∫ g(y) log D_α(y) dy`.
* `ValidSet.BAlpha_muStar_lower_liminf` (Step 1): Fatou lower bound for `μ_*`:
  `∀ ε > 0, ∀ᶠ α, -∫_K log q dτ - ε ≤ B_α(μ_*)`.
* `ValidSet.BAlpha_facewise_upper_bound` (Step 2, equation \eqref{eq:dual}): for every
  weakly convergent family `μ_α ⇒ μ` along `α → ∞` and every continuous `b : K → (0, ∞)`,
  `∀ δ > 0, ∀ᶠ i in l, B_α(μ_α) ≤ ∫_K b dμ - J - ∫_K log b dτ + δ`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.SibsonLargeOrder

namespace ValidSet

variable {n : ℕ} (K : ValidSet n)

/-! ### 1. Elementary Analytic & Measure-Theoretic Helpers -/

/-- Tangent-line upper bound for `u ↦ α ((D u)^{1/α} - 1)` at `u₀ = 1/v`:
for `α ≥ 1`, `D > 0`, `v > 0`, `u > 0`,
`α ((D u)^{1/α} - 1) ≤ α ((D / v)^{1/α} - 1) + (D / v)^{1/α} (v u - 1)`. -/
lemma tangent_line_ineq {α D v u : ℝ} (hα : 1 ≤ α) (hD : 0 < D) (hv : 0 < v) (hu : 0 < u) :
    α * ((D * u) ^ (1 / α) - 1) ≤
      α * ((D / v) ^ (1 / α) - 1) + (D / v) ^ (1 / α) * (v * u - 1) := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hfac : (D * u) ^ (1 / α) = (D / v) ^ (1 / α) * (v * u) ^ (1 / α) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hv.ne']
  have ham : (v * u) ^ (1 / α) ≤ 1 + (1 / α) * (v * u - 1) := by
    have hw1 : 0 ≤ 1 / α := by positivity
    have hw2 : 0 ≤ 1 - 1 / α := by
      rw [sub_nonneg, div_le_one hαpos]; exact hα
    have hsum : 1 / α + (1 - 1 / α) = 1 := by ring
    have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (mul_pos hv hu).le zero_le_one hsum
    rw [Real.one_rpow] at h
    linarith
  have hDv_pos : 0 < (D / v) ^ (1 / α) := Real.rpow_pos_of_pos (div_pos hD hv) _
  rw [hfac]
  have h1 : α * ((D / v) ^ (1 / α) * (v * u) ^ (1 / α)) ≤
      α * ((D / v) ^ (1 / α) * (1 + (1 / α) * (v * u - 1))) := by gcongr
  have h2 : α * ((D / v) ^ (1 / α) * (1 + (1 / α) * (v * u - 1))) =
      α * (D / v) ^ (1 / α) + (D / v) ^ (1 / α) * (v * u - 1) := by
    field_simp [hαpos.ne']
  linarith

/-- Second-order Taylor bound for `e^t - 1 - t`:
for every `t : ℝ`, `0 ≤ e^t - 1 - t ≤ (1/2) t^2 e^{max(t, 0)}`. -/
lemma exp_sub_one_sub_le (t : ℝ) :
    0 ≤ Real.exp t - 1 - t ∧ Real.exp t - 1 - t ≤ (1 / 2) * t ^ 2 * Real.exp (max t 0) := by
  constructor
  · linarith [Real.add_one_le_exp t]
  · let M := Real.exp (max t 0)
    let φ : ℝ → ℝ := fun s => (1 / 2) * s ^ 2 * M - (Real.exp s - 1 - s)
    have hderiv : ∀ s : ℝ, HasDerivAt φ (s * M - (Real.exp s - 1)) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => (1 / 2) * x ^ 2 * M) (s * M) s := by
        have hp := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) |>.mul_const M
        convert hp using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
      exact h1.sub h2
    have hφ0 : φ 0 = 0 := by simp [φ]
    by_cases ht : 0 ≤ t
    · have hmono : MonotoneOn φ (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
          (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [(hderiv s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hst : s ≤ t := (interior_subset hs).2
        have h1 : Real.exp s - 1 ≤ s * Real.exp s := by
          have := Real.add_one_le_exp (-s)
          have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos s).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          linarith
        have h2 : s * Real.exp s ≤ s * M :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans hst (le_max_left t 0))) hs0
        linarith
      have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rw [hφ0] at hge
      dsimp [φ, M] at hge; linarith
    · push Not at ht
      have hM1 : M = 1 := by simp [M, max_eq_right ht.le]
      have hanti : AntitoneOn φ (Icc t 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
          (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt) fun s _ => ?_
        rw [(hderiv s).deriv, hM1, mul_one]
        linarith [Real.add_one_le_exp s]
      have hge := hanti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
      rw [hφ0] at hge
      dsimp [φ, M] at hge; linarith

private lemma ball_sphere_fiber_ae_eq {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) :
    ((ValidSet.ball A hA hn2).fiber true : Set (E n)) =ᵐ[volume] {y : E n | A < ‖y‖} := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ValidSet.fiber_ball_sphere hA hn2]
  have hdiff : ({y : E n | A ≤ ‖y‖} \ {y : E n | A < ‖y‖}) = Metric.sphere (0 : E n) A := by
    ext y
    simp only [Set.mem_sdiff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  have hsub : {y : E n | A < ‖y‖} ⊆ {y : E n | A ≤ ‖y‖} :=
    fun y (hy : A < ‖y‖) => show A ≤ ‖y‖ from le_of_lt hy
  rw [ae_eq_set]
  exact ⟨by rw [hdiff]; exact Measure.addHaar_sphere volume (0 : E n) A,
    by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩

private lemma measurable_of_continuousOn_compact_support {S C : Set (E n)} {f : E n → ℝ}
    (hf_cont : ContinuousOn f S) (hC_comp : IsCompact C) (hC_sub : C ⊆ S)
    (hf_zero : ∀ z ∉ C, f z = 0) : Measurable f := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hopen_sub : IsOpen ((Subtype.val : C → E n) ⁻¹' (f ⁻¹' U)) :=
    hU.preimage (hf_cont.mono hC_sub).restrict
  rcases isOpen_induced_iff.mp hopen_sub with ⟨V, hV_open, hV_eq⟩
  have hinter : f ⁻¹' U ∩ C = V ∩ C := by
    ext x; constructor
    · rintro ⟨hxU, hxC⟩
      have hx1 : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → E n) ⁻¹' V := by rw [hV_eq]; exact hxU
      exact ⟨hx1, hxC⟩
    · rintro ⟨hxV, hxC⟩
      have hx1 : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → E n) ⁻¹' (f ⁻¹' U) := by rw [← hV_eq]; exact hxV
      exact ⟨hx1, hxC⟩
  have hsplit : f ⁻¹' U = (V ∩ C) ∪ (if (0 : ℝ) ∈ U then Cᶜ else ∅) := by
    ext x
    by_cases hxC : x ∈ C
    · simp [hxC, show (x ∈ f ⁻¹' U) ↔ (x ∈ V) from by
        have := Set.ext_iff.mp hinter x; simp [hxC] at this; exact this]
    · simp [hxC, hf_zero x hxC]
  rw [hsplit]
  refine (hV_open.measurableSet.inter hC_comp.isClosed.measurableSet).union ?_
  split_ifs
  · exact hC_comp.isClosed.measurableSet.compl
  · exact MeasurableSet.empty

private lemma tendsto_rpow_inv_one {p c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => ((2 * Real.pi / a) ^ p * c) ^ (1 / a)) atTop (nhds 1) := by
  have hlog : Tendsto (fun a : ℝ => (1 / a) * Real.log ((2 * Real.pi / a) ^ p * c)) atTop (nhds 0) := by
    have h1 : Tendsto (fun a : ℝ =>
        Real.log ((2 * Real.pi) ^ p * c) / a - p * (Real.log a / a)) atTop (nhds 0) := by
      have ha : Tendsto (fun a : ℝ => Real.log ((2 * Real.pi) ^ p * c) / a) atTop (nhds 0) :=
        (tendsto_const_nhds (x := Real.log ((2 * Real.pi) ^ p * c))).div_atTop tendsto_id
      have hb := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul p
      simpa using ha.sub hb
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h2pi : 0 < (2 * Real.pi) ^ p := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.log_mul h2pi.ne' hc.ne', Real.log_rpow (by positivity),
        Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' hc.ne',
        Real.log_rpow (by positivity), Real.log_div (by positivity) ha.ne']
    ring
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) p) hc), mul_comm]

/-! ### 2. Integrability of `g * k`, `g * log h`, `g * log D_α`, `g * (log |y|)^2`, and `B_α` -/

lemma integrableOn_envG_mul_log_sq_ball {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) :
    IntegrableOn (fun y : E n => (ValidSet.ball A hA hn2).envG y * (Real.log (‖y‖ / A)) ^ 2)
      {y : E n | A < ‖y‖} := by
  let K := ValidSet.ball A hA hn2
  have hdom : IntegrableOn (fun y : E n => K.envG y * (‖y‖ ^ 2 / A ^ 2)) {y : E n | A < ‖y‖} := by
    have hmeas_dom : AEStronglyMeasurable (fun y : E n => K.envG y * (‖y‖ ^ 2 / A ^ 2))
        (volume.restrict {y : E n | A < ‖y‖}) :=
      (K.measurable_envG.mul ((measurable_norm.pow_const 2).div_const _)).aestronglyMeasurable
    refine ⟨hmeas_dom, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem
      (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ =>
        mul_nonneg (K.envG_pos y).le (by positivity))]
    have hgauss8 : Integrable (fun y : E n =>
        Real.exp (A ^ 2 / 2) * (8 / A ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) :=
      (integrable_exp_neg_mul_norm_sq (n := n) (c := 1 / 8) (by norm_num)).const_mul _
    have hpt : ∀ y ∈ {y : E n | A < ‖y‖},
        K.envG y * (‖y‖ ^ 2 / A ^ 2) ≤
          Real.exp (A ^ 2 / 2) * (8 / A ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
      intro y hy
      have hproj : K.proj y = (A / ‖y‖) • y := by
        rw [ValidSet.proj_ball hA hn2, if_neg (not_le.mpr hy)]
      have hg : K.envG y = Real.exp (-(‖y‖ - A) ^ 2 / 2) := by
        unfold ValidSet.envG
        have hypos : 0 < ‖y‖ := lt_trans hA hy
        rw [hproj, show y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y by rw [sub_smul, one_smul],
            norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hypos]; exact hy.le)]
        congr 2; field_simp
      rw [hg]
      have h1 : Real.exp (-(‖y‖ - A) ^ 2 / 2) ≤ Real.exp (A ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (‖y‖ - 2 * A)]
      have h2 : (‖y‖ ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) ≤ 1 := by
        have hle := Real.add_one_le_exp (‖y‖ ^ 2 / 8)
        have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(1 / 8 : ℝ) * ‖y‖ ^ 2)).le
        rw [← Real.exp_add, show ‖y‖ ^ 2 / 8 + -(1 / 8 : ℝ) * ‖y‖ ^ 2 = 0 by ring, Real.exp_zero] at hmul
        nlinarith [Real.exp_pos (-(1 / 8 : ℝ) * ‖y‖ ^ 2)]
      have hsplit : Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) =
          Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(‖y‖ - A) ^ 2 / 2) * (‖y‖ ^ 2 / A ^ 2)
          ≤ Real.exp (A ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) * (‖y‖ ^ 2 / A ^ 2) := by gcongr
        _ = Real.exp (A ^ 2 / 2) * (8 / A ^ 2) *
              ((‖y‖ ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
              Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by rw [hsplit]; ring
        _ ≤ Real.exp (A ^ 2 / 2) * (8 / A ^ 2) * 1 * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by gcongr
        _ = _ := by ring
    exact lt_of_le_of_lt
      (setLIntegral_mono' (isOpen_lt continuous_const continuous_norm).measurableSet fun y hy =>
        ENNReal.ofReal_le_ofReal (hpt y hy))
      (by
        have hfin := hgauss8.integrableOn (s := {y : E n | A < ‖y‖}) |>.2
        rwa [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem
          (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ => by positivity)] at hfin)
  refine hdom.mono' ?_ ?_
  · exact (K.measurable_envG.mul ((Real.measurable_log.comp (measurable_norm.div_const A)).pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
    have hlog_nn : 0 ≤ Real.log (‖y‖ / A) := Real.log_nonneg ((one_le_div hA).mpr hy.le)
    have hlog_le : Real.log (‖y‖ / A) ≤ ‖y‖ / A := by
      linarith [Real.log_le_sub_one_of_pos (div_pos (lt_trans hA hy) hA)]
    rw [Real.norm_of_nonneg (mul_nonneg (K.envG_pos y).le (sq_nonneg _))]
    have hsq : (Real.log (‖y‖ / A)) ^ 2 ≤ ‖y‖ ^ 2 / A ^ 2 := by
      rw [← div_pow]; exact sq_le_sq' (by linarith) hlog_le
    exact mul_le_mul_of_nonneg_left hsq (K.envG_pos y).le

lemma integrableOn_envG_mul_log_ball {A : ℝ} (hA : 0 < A) (hn2 : 2 ≤ n) :
    IntegrableOn (fun y : E n => (ValidSet.ball A hA hn2).envG y * Real.log (‖y‖ / A))
      {y : E n | A < ‖y‖} := by
  let K := ValidSet.ball A hA hn2
  refine (K.integrable_envG.integrableOn.add (integrableOn_envG_mul_log_sq_ball hA hn2)).mono' ?_ ?_
  · exact (K.measurable_envG.mul (Real.measurable_log.comp (measurable_norm.div_const A))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
    have hlog_nn : 0 ≤ Real.log (‖y‖ / A) := Real.log_nonneg ((one_le_div hA).mpr hy.le)
    rw [Real.norm_of_nonneg (mul_nonneg (K.envG_pos y).le hlog_nn)]
    have h1 : Real.log (‖y‖ / A) ≤ 1 + (Real.log (‖y‖ / A)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (‖y‖ / A) - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (K.envG_pos y).le
    dsimp; linarith

lemma integrable_envG_mul_dimAt : Integrable (fun y : E n => K.envG y * (K.dimAt y : ℝ)) := by
  refine (K.integrable_envG.mul_const (n : ℝ)).mono'
    (K.measurable_envG.mul K.measurable_dimAt).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (K.envG_pos y).le (Nat.cast_nonneg _))]
  have hle : K.dimAt y ≤ n := by
    unfold dimAt
    cases K with
    | ball A hA hn2 =>
      cases (ValidSet.ball A hA hn2).faceOf ((ValidSet.ball A hA hn2).proj y) <;> simp [faceDim]
    | polytope P =>
      have h1 := Submodule.finrank_le (P.tangentSubspace ((ValidSet.polytope P).faceOf ((ValidSet.polytope P).proj y)).1)
      rw [finrank_euclideanSpace_fin] at h1
      exact h1
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (K.envG_pos y).le

lemma integrable_envG_mul_log_hFun : Integrable (fun y : E n => K.envG y * Real.log (K.hFun y)) := by
  have hface : ∀ F : K.FaceIdx, IntegrableOn (fun y : E n => K.envG y * Real.log (K.hFun y)) (K.fiber F) := by
    intro F
    by_cases hflat : K.isFlat F
    · refine (K.integrable_envG.mul_const (Real.log (K.faceWeight F))).integrableOn.congr_fun
        (fun y hy => by rw [K.hFun_eq_faceWeight_of_flat hflat hy]) (K.fiber_measurable F)
    · cases K with
      | polytope P => exact absurd (by trivial) hflat
      | ball A hA hn2 =>
        cases F with
        | false => exact absurd rfl hflat
        | true =>
          rw [integrableOn_congr_set_ae (ball_sphere_fiber_ae_eq hA hn2)]
          set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
          have hW_pos : 0 < (ValidSet.ball A hA hn2).faceWeight true :=
            (ValidSet.ball A hA hn2).faceWeight_pos true
          have heq : EqOn (fun y : E n => (ValidSet.ball A hA hn2).envG y * Real.log ((ValidSet.ball A hA hn2).hFun y))
              (fun y : E n => (ValidSet.ball A hA hn2).envG y * Real.log ((ValidSet.ball A hA hn2).faceWeight true) -
                p * ((ValidSet.ball A hA hn2).envG y * Real.log (‖y‖ / A)))
              {y : E n | A < ‖y‖} := by
            intro y hy
            have hy' : A < ‖y‖ := hy
            have hypos : 0 < ‖y‖ := lt_trans hA hy'
            have hh : (ValidSet.ball A hA hn2).hFun y =
                (ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p := by
              simp only [ValidSet.hFun, ValidSet.faceWeight, if_neg (not_lt.mpr hy'.le), p]
            dsimp only
            rw [hh, Real.log_mul hW_pos.ne' (Real.rpow_pos_of_pos (div_pos hA hypos) p).ne',
                Real.log_rpow (div_pos hA hypos), show A / ‖y‖ = (‖y‖ / A)⁻¹ by rw [inv_div], Real.log_inv]
            ring
          refine (((ValidSet.ball A hA hn2).integrable_envG.mul_const _).integrableOn.sub
            ((integrableOn_envG_mul_log_ball hA hn2).const_mul p)).congr_fun heq.symm
            (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integrableOn_univ, ← K.iUnion_fiber, show (⋃ F : K.FaceIdx, K.fiber F) =
      ⋃ F ∈ (Finset.univ : Finset K.FaceIdx), K.fiber F by simp]
  exact integrableOn_finset_iUnion.mpr fun F _ => hface F

lemma integrable_envG_mul_log_DAlpha {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : E n => K.envG y * Real.log (K.DAlpha α y)) := by
  have heq : (fun y : E n => K.envG y * Real.log (K.DAlpha α y)) =
      fun y : E n => (Real.log (2 * Real.pi / α) / 2) * (K.envG y * (K.dimAt y : ℝ)) +
        K.envG y * Real.log (K.hFun y) := by
    ext y
    unfold DAlpha
    rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (K.hFun_pos y).ne',
        Real.log_rpow (by positivity)]
    ring
  rw [heq]
  exact (K.integrable_envG_mul_dimAt.const_mul _).add K.integrable_envG_mul_log_hFun

lemma integrable_envG_mul_log_qFun (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    Integrable (fun y : E n => K.envG y * Real.log (K.qFun hn P hP (K.proj y))) := by
  have htau := K.integrable_log_qFun hn P hP
  unfold tau envLeb at htau
  have hmeas_q : Measurable (fun x : K.toSet => Real.log (K.qFun hn P hP x.1)) := by
    unfold qFun; exact Real.measurable_log.comp (by fun_prop)
  have hcomp : Integrable (fun y : E n => Real.log (K.qFun hn P hP (K.proj y)))
      (volume.withDensity fun y => ENNReal.ofReal (K.envG y)) :=
    (integrable_map_measure hmeas_q.aestronglyMeasurable K.measurable_projSub.aemeasurable).mp htau
  rw [integrable_withDensity_iff
    (show Measurable (fun y : E n => ENNReal.ofReal (K.envG y)) from ENNReal.measurable_ofReal.comp K.measurable_envG)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hcomp
  refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (K.envG_pos y).le, mul_comm]

lemma integral_envG_mul_log_qFun_eq (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    ∫ y : E n, K.envG y * Real.log (K.qFun hn P hP (K.proj y)) =
      ∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau := by
  unfold tau envLeb
  have hmeas_q : Measurable (fun x : K.toSet => Real.log (K.qFun hn P hP x.1)) := by
    unfold qFun; exact Real.measurable_log.comp (by fun_prop)
  rw [integral_map K.measurable_projSub.aemeasurable hmeas_q.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun y : E n => ENNReal.ofReal (K.envG y)) from ENNReal.measurable_ofReal.comp K.measurable_envG)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [ValidSet.projSub, ENNReal.toReal_ofReal (K.envG_pos y).le, smul_eq_mul]

/-- Mean stratum dimension `𝔼_0[k(Y_0)] = J⁻¹ ∫ g(y) k(y) dy`. -/
def meanDim : ℝ :=
  K.envJ⁻¹ * ∫ y : E n, K.envG y * (K.dimAt y : ℝ)

/-- Order-`1/α` constant `D = 𝔼_0[log((2π)^{k(Y_0)/2} h(Y_0) / q(π Y_0))]`. -/
def orderOneConst (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) : ℝ :=
  K.envJ⁻¹ * ∫ y : E n,
    K.envG y * Real.log ((2 * Real.pi) ^ ((K.dimAt y : ℝ) / 2) * K.hFun y / K.qFun hn P hP (K.proj y))

/-- Helper: `q(π y) > 0` for `volume`-a.e. `y ∈ ℝ^n` (in fact for all `y ≠ 0`). -/
lemma qFun_proj_pos_ae (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    ∀ᵐ y : E n ∂volume, 0 < K.qFun hn P hP (K.proj y) := by
  have hzero_null : (volume : Measure (E n)) ({(0 : E n)} : Set (E n)) = 0 := by
    have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    exact measure_singleton (0 : E n)
  have hprops := K.optParams_props hn P hP
  filter_upwards [compl_mem_ae_iff.mpr hzero_null] with y hy
  have hy0 : y ≠ 0 := by simpa using hy
  have hproj0 : K.proj y ≠ 0 := by
    intro h0
    rcases K.exists_ball_subset with ⟨r₀, hr₀, hr₀_sub⟩
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hinner := K.inner_sub_proj_le_zero y (x := (r₀ / (2 * ‖y‖)) • y) (hr₀_sub (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hypos.ne']; linarith))
    rw [h0, sub_zero, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have hpos : 0 < r₀ / (2 * ‖y‖) * ‖y‖ ^ 2 := by positivity
    linarith
  exact hprops.2.2.2.2.1 _ hproj0

/-- Exact decomposition of `∫ g log D_α - ∫ log q dτ` in terms of `meanDim` and `orderOneConst`. -/
lemma integral_log_DAlpha_sub_log_q_eq (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P)
    {α : ℝ} (hα : 0 < α) :
    (∫ y : E n, K.envG y * Real.log (K.DAlpha α y)) -
        (∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) =
      K.envJ * (-(K.meanDim / 2) * Real.log α + K.orderOneConst hn P hP) := by
  have hJ_pos : 0 < K.envJ := K.envJ_pos
  have hq_pos_ae := K.qFun_proj_pos_ae hn P hP
  rw [← K.integral_envG_mul_log_qFun_eq hn P hP,
      ← integral_sub (K.integrable_envG_mul_log_DAlpha hα) (K.integrable_envG_mul_log_qFun hn P hP)]
  have hsplit_ae : (fun y : E n =>
      K.envG y * Real.log (K.DAlpha α y) - K.envG y * Real.log (K.qFun hn P hP (K.proj y))) =ᵐ[volume]
      fun y : E n => -(Real.log α / 2) * (K.envG y * (K.dimAt y : ℝ)) +
        K.envG y * Real.log ((2 * Real.pi) ^ ((K.dimAt y : ℝ) / 2) * K.hFun y / K.qFun hn P hP (K.proj y)) := by
    filter_upwards [hq_pos_ae] with y hqy
    unfold DAlpha
    have h2pi : 0 < (2 * Real.pi) ^ ((K.dimAt y : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (K.hFun_pos y).ne',
        Real.log_rpow (by positivity), Real.log_div (by positivity) hα.ne',
        Real.log_div (mul_pos h2pi (K.hFun_pos y)).ne' hqy.ne',
        Real.log_mul h2pi.ne' (K.hFun_pos y).ne', Real.log_rpow (by positivity)]
    ring
  have hint_D : Integrable (fun y : E n =>
      K.envG y * Real.log ((2 * Real.pi) ^ ((K.dimAt y : ℝ) / 2) * K.hFun y / K.qFun hn P hP (K.proj y))) := by
    have hae : (fun y : E n =>
        K.envG y * Real.log ((2 * Real.pi) ^ ((K.dimAt y : ℝ) / 2) * K.hFun y / K.qFun hn P hP (K.proj y))) =ᵐ[volume]
        fun y : E n => (Real.log (2 * Real.pi) / 2) * (K.envG y * (K.dimAt y : ℝ)) +
          K.envG y * Real.log (K.hFun y) - K.envG y * Real.log (K.qFun hn P hP (K.proj y)) := by
      filter_upwards [hq_pos_ae] with y hqy
      have h2pi : 0 < (2 * Real.pi) ^ ((K.dimAt y : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.log_div (mul_pos h2pi (K.hFun_pos y)).ne' hqy.ne',
          Real.log_mul h2pi.ne' (K.hFun_pos y).ne', Real.log_rpow (by positivity)]
      ring
    exact (((K.integrable_envG_mul_dimAt.const_mul _).add K.integrable_envG_mul_log_hFun).sub
      (K.integrable_envG_mul_log_qFun hn P hP)).congr hae.symm
  rw [integral_congr_ae hsplit_ae,
      integral_add (K.integrable_envG_mul_dimAt.const_mul _) hint_D, integral_const_mul]
  unfold meanDim orderOneConst
  field_simp [hJ_pos.ne']

/-- The centered objective `B_α(ν) = α (F_α(ν) - J) - ∫ g(y) log D_α(y) dy`. -/
def BAlpha (α : ℝ) (ν : ProbabilityMeasure K.toSet) : ℝ :=
  α * (K.FAlpha α ν - K.envJ) - ∫ y : E n, K.envG y * Real.log (K.DAlpha α y)

lemma fAlpha_rpow_eq_envG_mul_DAlpha_uAlpha {α : ℝ} (hα : 0 < α) (y : E n)
    (ν : ProbabilityMeasure K.toSet) :
    (K.fAlpha α y ν) ^ (1 / α) = K.envG y * (K.DAlpha α y * K.uAlpha α y ν) ^ (1 / α) := by
  unfold uAlpha
  have hD : 0 < K.DAlpha α y := K.DAlpha_pos hα y
  have hg : 0 < K.envG y := K.envG_pos y
  have hga : 0 < (K.envG y) ^ α := Real.rpow_pos_of_pos hg α
  have hcancel : K.DAlpha α y * (K.fAlpha α y ν / ((K.envG y) ^ α * K.DAlpha α y)) =
      K.fAlpha α y ν / (K.envG y) ^ α := by field_simp [hD.ne', hga.ne']
  rw [hcancel, Real.div_rpow (K.fAlpha_pos α y ν).le hga.le,
      ← Real.rpow_mul hg.le, mul_one_div_cancel hα.ne', Real.rpow_one,
      mul_div_cancel₀ _ hg.ne']

lemma BAlpha_eq_integral {α : ℝ} (hα : 0 < α) (ν : ProbabilityMeasure K.toSet) :
    K.BAlpha α ν =
      ∫ y : E n, K.envG y * (α * ((K.DAlpha α y * K.uAlpha α y ν) ^ (1 / α) - 1) -
        Real.log (K.DAlpha α y)) := by
  unfold BAlpha FAlpha envJ
  have h1 : Integrable (fun y : E n => α * ((K.fAlpha α y ν) ^ (1 / α) - K.envG y)) :=
    ((K.integrable_fAlpha_rpow hα ν).sub K.integrable_envG).const_mul α
  rw [← integral_sub (K.integrable_fAlpha_rpow hα ν) K.integrable_envG,
      ← integral_const_mul, ← integral_sub h1 (K.integrable_envG_mul_log_DAlpha hα)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [K.fAlpha_rpow_eq_envG_mul_DAlpha_uAlpha hα y ν]
  ring

lemma integrable_BAlpha_integrand {α : ℝ} (hα : 0 < α) (ν : ProbabilityMeasure K.toSet) :
    Integrable (fun y : E n =>
      K.envG y * (α * ((K.DAlpha α y * K.uAlpha α y ν) ^ (1 / α) - 1) -
        Real.log (K.DAlpha α y))) := by
  have heq : (fun y : E n =>
      K.envG y * (α * ((K.DAlpha α y * K.uAlpha α y ν) ^ (1 / α) - 1) -
        Real.log (K.DAlpha α y))) =
      fun y : E n => α * ((K.fAlpha α y ν) ^ (1 / α) - K.envG y) -
        K.envG y * Real.log (K.DAlpha α y) := by
    ext y; rw [K.fAlpha_rpow_eq_envG_mul_DAlpha_uAlpha hα y ν]; ring
  rw [heq]
  exact (((K.integrable_fAlpha_rpow hα ν).sub K.integrable_envG).const_mul α).sub
    (K.integrable_envG_mul_log_DAlpha hα)

/-! ### 3. Step 1: Fatou Lower Bound for `μ_*` -/

/-- **Step 1 (Lower bound for `μ_*`, \eqref{eq:lowerB}):**
For every `ε > 0`, eventually `-∫_K log q dτ - ε ≤ B_α(μ_*)` as `α → ∞`. -/
theorem BAlpha_muStar_lower_liminf (hn : 1 ≤ n) (P : ENNReal) (hP : 0 < P) :
    ∀ ε > 0, ∀ᶠ α : ℝ in atTop,
      -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - ε ≤
        K.BAlpha α (K.muStar hn P hP) := by
  intro ε hε
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  choose α hα_ge hα_lt using fun k : ℕ => hnot ((k : ℝ) + 1)
  have hα_top : Tendsto α atTop atTop :=
    tendsto_atTop_mono hα_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases K.kernel_lower_floor_muStar hn P hP with ⟨b₀_raw, hb₀_raw, α₀, hα₀_pos, hfloor_raw⟩
  rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
  have hprops := K.optParams_props hn P hP
  set qMax : ℝ := (K.optParams hn P hP).1 + (K.optParams hn P hP).2.1 * R ^ 2 + 1
  have hqMax_pos : 0 < qMax := by have := hprops.1; have := hprops.2.1; positivity
  set b₀ : ℝ := min b₀_raw qMax⁻¹
  have hb₀_pos : 0 < b₀ := lt_min hb₀_raw (inv_pos.mpr hqMax_pos)
  have hfloor : ∀ a ≥ α₀, ∀ y : E n, b₀ ≤ K.uAlpha a y (K.muStar hn P hP) :=
    fun a ha y => le_trans (min_le_left _ _) (hfloor_raw a ha y)
  have hq_lt_inv_b₀ : ∀ x ∈ K.toSet, K.qFun hn P hP x < b₀⁻¹ := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxR
    have h1 : K.qFun hn P hP x < qMax := by
      unfold qFun; dsimp only [qMax]; have hlam := hprops.2.1; nlinarith
    have h2 : qMax ≤ b₀⁻¹ := by rw [le_inv_comm₀ hqMax_pos hb₀_pos]; exact min_le_right _ _
    linarith
  have hq_pos_ae := K.qFun_proj_pos_ae hn P hP
  rcases Filter.eventually_atTop.mp (hα_top.eventually (eventually_ge_atTop α₀)) with ⟨k₀, hk₀⟩
  let β : ℕ → ℝ := fun k => α (k + k₀)
  have hβ_ge : ∀ k : ℕ, α₀ ≤ β k := fun k => hk₀ (k + k₀) (Nat.le_add_left k₀ k)
  have hβ_pos : ∀ k : ℕ, 0 < β k := fun k => lt_of_lt_of_le hα₀_pos (hβ_ge k)
  have hβ_top : Tendsto β atTop atTop := hα_top.comp (tendsto_add_atTop_nat k₀)
  let F : ℕ → E n → ENNReal := fun k y =>
    ENNReal.ofReal (K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀))
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.measurable_ofReal.comp (K.measurable_envG.mul
      ((Real.measurable_log.comp (K.measurable_uAlpha (β k) _)).sub measurable_const))
  have hliminf_pt : ∀ᵐ y : E n ∂volume,
      ENNReal.ofReal (K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) ≤
        liminf (fun k => F k y) atTop := by
    filter_upwards [hq_pos_ae] with y hqy
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
    have hval_lt : r.toReal < K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀) := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr
      have hpos_rhs : 0 < K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀) := by
        have hlt := hq_lt_inv_b₀ (K.proj y) (K.proj_mem y)
        have hlog_lt := Real.log_lt_log hqy hlt
        rw [Real.log_inv] at hlog_lt
        exact mul_pos (K.envG_pos y) (by linarith)
      rwa [ENNReal.toReal_ofReal hpos_rhs.le] at h1
    set δ : ℝ := (K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀) - r.toReal) / K.envG y
    have hδ_pos : 0 < δ := div_pos (by linarith) (K.envG_pos y)
    have hcont_log : ContinuousAt Real.log (K.qFun hn P hP (K.proj y))⁻¹ :=
      Real.continuousAt_log (inv_ne_zero hqy.ne')
    have hnhds := hcont_log.preimage_mem_nhds (Ioi_mem_nhds (show
      -Real.log (K.qFun hn P hP (K.proj y)) - δ < Real.log (K.qFun hn P hP (K.proj y))⁻¹ by
        rw [Real.log_inv]; linarith))
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨η, hη_pos, hη_sub⟩
    set η' : ℝ := min (η / 2) ((K.qFun hn P hP (K.proj y))⁻¹ / 2)
    have hη'_pos : 0 < η' := lt_min (by positivity) (by positivity)
    have hmem_ball : (K.qFun hn P hP (K.proj y))⁻¹ - η' ∈ Metric.ball (K.qFun hn P hP (K.proj y))⁻¹ η := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |(K.qFun hn P hP (K.proj y))⁻¹ - η' - (K.qFun hn P hP (K.proj y))⁻¹| = η' := by
        rw [show (K.qFun hn P hP (K.proj y))⁻¹ - η' - (K.qFun hn P hP (K.proj y))⁻¹ = -η' by ring,
            abs_neg, abs_of_pos hη'_pos]
      rw [this]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlog_ge : -Real.log (K.qFun hn P hP (K.proj y)) - δ <
        Real.log ((K.qFun hn P hP (K.proj y))⁻¹ - η') := hη_sub hmem_ball
    have hpos_arg : 0 < (K.qFun hn P hP (K.proj y))⁻¹ - η' := by
      have : η' ≤ (K.qFun hn P hP (K.proj y))⁻¹ / 2 := min_le_right _ _
      linarith [inv_pos.mpr hqy]
    have hev_u := hβ_top.eventually (K.kernel_lower_liminf_muStar hn P hP hqy η' hη'_pos)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_u] with k hk
    rw [← ENNReal.ofReal_toReal hr_ne_top]
    apply ENNReal.ofReal_le_ofReal
    have hlog_u := Real.log_le_log hpos_arg hk
    have hmul : K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - δ - Real.log b₀) = r.toReal := by
      dsimp only [δ]; field_simp [(K.envG_pos y).ne']; ring
    have hstep : K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - δ - Real.log b₀) ≤
        K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (K.envG_pos y).le
    linarith
  have hfatou : ∫⁻ y : E n, ENNReal.ofReal (K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) ≤
      liminf (fun k => ∫⁻ y : E n, F k y) atTop :=
    (lintegral_mono_ae hliminf_pt).trans (lintegral_liminf_le hF_meas)
  have hneg_q_int : Integrable (fun y : E n => -(K.envG y * Real.log (K.qFun hn P hP (K.proj y)))) :=
    (K.integrable_envG_mul_log_qFun hn P hP).neg
  have hLHS_int : Integrable (fun y : E n =>
      K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) := by
    have heq : (fun y : E n => K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) =
        fun y : E n => -(K.envG y * Real.log (K.qFun hn P hP (K.proj y))) - K.envG y * Real.log b₀ := by
      ext y; ring
    rw [heq]; exact hneg_q_int.sub (K.integrable_envG.mul_const _)
  have hLHS_nn : ∀ᵐ y : E n ∂volume,
      0 ≤ K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀) := by
    filter_upwards [hq_pos_ae] with y hqy
    have hlt := hq_lt_inv_b₀ (K.proj y) (K.proj_mem y)
    have hlog_lt := Real.log_lt_log hqy hlt
    rw [Real.log_inv] at hlog_lt
    exact mul_nonneg (K.envG_pos y).le (by linarith)
  have hLHS_val : ∫ y : E n, K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀) =
      -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - K.envJ * Real.log b₀ := by
    have heq : (fun y : E n => K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) =
        fun y : E n => -(K.envG y * Real.log (K.qFun hn P hP (K.proj y))) - K.envG y * Real.log b₀ := by
      ext y; ring
    rw [heq, integral_sub hneg_q_int (K.integrable_envG.mul_const _),
        integral_neg, integral_mul_const, K.integral_envG_mul_log_qFun_eq hn P hP]
    rfl
  have hLHS_eq : ∫⁻ y : E n, ENNReal.ofReal (K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) =
      ENNReal.ofReal (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - K.envJ * Real.log b₀) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_nn, hLHS_val]
  have hRHS_le : ∀ k : ℕ, ∫⁻ y : E n, F k y ≤
      ENNReal.ofReal (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - ε - K.envJ * Real.log b₀) := by
    intro k
    have hpt_k : ∀ y : E n,
        K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀) ≤
          K.envG y * (β k * ((K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) - 1) -
            Real.log (K.DAlpha (β k) y)) - K.envG y * Real.log b₀ := by
      intro y
      have hD : 0 < K.DAlpha (β k) y := K.DAlpha_pos (hβ_pos k) y
      have hu : 0 < K.uAlpha (β k) y (K.muStar hn P hP) := K.uAlpha_pos (hβ_pos k) y _
      have hexp := Real.add_one_le_exp ((β k)⁻¹ * Real.log (K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)))
      have hrpow : Real.exp ((β k)⁻¹ * Real.log (K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP))) =
          (K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) := by
        rw [Real.rpow_def_of_pos (mul_pos hD hu), one_div, mul_comm]
      rw [hrpow] at hexp
      have hlog_le : Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) ≤
          β k * ((K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) - 1) -
            Real.log (K.DAlpha (β k) y) := by
        have h1 : Real.log (K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ≤
            β k * ((K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) - 1) := by
          have hmul := mul_le_mul_of_nonneg_left (show (β k)⁻¹ *
            Real.log (K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ≤
            (K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) - 1 by linarith)
            (hβ_pos k).le
          rwa [mul_inv_cancel_left₀ (hβ_pos k).ne'] at hmul
        rw [Real.log_mul hD.ne' hu.ne'] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_le (K.envG_pos y).le
      linarith
    have hnn_k : ∀ y : E n, 0 ≤ K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀) :=
      fun y => mul_nonneg (K.envG_pos y).le (sub_nonneg.mpr (Real.log_le_log hb₀_pos (hfloor (β k) (hβ_ge k) y)))
    have hint_rhs : Integrable (fun y : E n =>
        K.envG y * (β k * ((K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) - 1) -
          Real.log (K.DAlpha (β k) y)) - K.envG y * Real.log b₀) :=
      (K.integrable_BAlpha_integrand (hβ_pos k) _).sub (K.integrable_envG.mul_const _)
    have hint_lhs : Integrable (fun y : E n =>
        K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀)) :=
      hint_rhs.mono'
        (K.measurable_envG.mul ((Real.measurable_log.comp (K.measurable_uAlpha (β k) _)).sub measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (hnn_k y)]
          exact hpt_k y)
    rw [show (∫⁻ y : E n, F k y) = ENNReal.ofReal (∫ y : E n,
        K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀)) from
      (ofReal_integral_eq_lintegral_ofReal hint_lhs (Filter.Eventually.of_forall hnn_k)).symm]
    apply ENNReal.ofReal_le_ofReal
    calc ∫ y : E n, K.envG y * (Real.log (K.uAlpha (β k) y (K.muStar hn P hP)) - Real.log b₀)
        ≤ ∫ y : E n, (K.envG y * (β k * ((K.DAlpha (β k) y * K.uAlpha (β k) y (K.muStar hn P hP)) ^ (1 / β k) - 1) -
            Real.log (K.DAlpha (β k) y)) - K.envG y * Real.log b₀) :=
          integral_mono hint_lhs hint_rhs hpt_k
      _ = K.BAlpha (β k) (K.muStar hn P hP) - K.envJ * Real.log b₀ := by
          rw [integral_sub (K.integrable_BAlpha_integrand (hβ_pos k) _) (K.integrable_envG.mul_const _),
              ← K.BAlpha_eq_integral (hβ_pos k), integral_mul_const]; rfl
      _ ≤ -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - ε - K.envJ * Real.log b₀ := by
          linarith [hα_lt (k + k₀)]
  have hliminf_le : liminf (fun k => ∫⁻ y : E n, F k y) atTop ≤
      ENNReal.ofReal (-(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - ε - K.envJ * Real.log b₀) :=
    liminf_le_of_le (by isBoundedDefault) fun b hb => by
      rcases hb.exists with ⟨k, hk⟩; exact le_trans hk (hRHS_le k)
  have hcontra := (hLHS_eq ▸ hfatou).trans hliminf_le
  have hLHS_pos : 0 < -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - K.envJ * Real.log b₀ := by
    rw [← hLHS_val, integral_pos_iff_support_of_nonneg_ae hLHS_nn hLHS_int]
    have hsupp : Function.support (fun y : E n =>
        K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀)) =ᵐ[volume] Set.univ := by
      filter_upwards [hq_pos_ae] with y hqy
      have hlt := hq_lt_inv_b₀ (K.proj y) (K.proj_mem y)
      have hlog_lt := Real.log_lt_log hqy hlt
      rw [Real.log_inv] at hlog_lt
      have hpos : 0 < K.envG y * (-Real.log (K.qFun hn P hP (K.proj y)) - Real.log b₀) :=
        mul_pos (K.envG_pos y) (by linarith)
      exact ⟨fun _ => trivial, fun _ => hpos.ne'⟩
    rw [measure_congr hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  have hreal_le : -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - K.envJ * Real.log b₀ ≤
      -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - ε - K.envJ * Real.log b₀ := by
    by_cases hneg : -(∫ x : K.toSet, Real.log (K.qFun hn P hP x.1) ∂K.tau) - ε - K.envJ * Real.log b₀ ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hneg, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hcontra
      linarith
    · push Not at hneg
      exact (ENNReal.ofReal_le_ofReal_iff hneg.le).mp hcontra
  linarith

/-! ### 4. Step 2: Compact Exhaustion & Facewise Dual Upper Bound \eqref{eq:dual} -/

/-- Every face `F : K.FaceIdx` admits a compactly supported continuous exhaustion `χ_j ↑ 1`
on `K.face F`. -/
lemma exists_compact_exhaustion_face (F : K.FaceIdx) :
    ∃ (χ : ℕ → E n → ℝ) (C : ℕ → Set (E n)),
      (∀ j, ContinuousOn (χ j) (K.face F)) ∧
      (∀ j z, 0 ≤ χ j z ∧ χ j z ≤ 1) ∧
      (∀ j, IsCompact (C j) ∧ C j ⊆ K.face F ∧ ∀ z ∉ C j, χ j z = 0) ∧
      (∀ z ∈ K.face F, Tendsto (fun j => χ j z) atTop (nhds 1)) := by
  classical
  cases K with
  | ball A hA hn2 =>
    cases F with
    | true =>
      refine ⟨fun _ z => if z ∈ Metric.sphere (0 : E n) A then 1 else 0,
        fun _ => Metric.sphere (0 : E n) A, ?_, ?_, ?_, ?_⟩
      · intro _; exact continuousOn_const.congr fun z hz => if_pos hz
      · intro _ z; dsimp; split_ifs <;> constructor <;> norm_num
      · intro _; exact ⟨isCompact_sphere 0 A, Subset.rfl, fun z hz => if_neg hz⟩
      · intro z hz; exact tendsto_const_nhds.congr fun _ => (if_pos hz).symm
    | false =>
      let χ : ℕ → E n → ℝ := fun j z =>
        if ‖z‖ < A then min 1 (max 0 (2 * ((j : ℝ) + 1) * (A - ‖z‖) / A - 1)) else 0
      let C : ℕ → Set (E n) := fun j => Metric.closedBall (0 : E n) (A * (1 - 1 / (2 * ((j : ℝ) + 1))))
      refine ⟨χ, C, ?_, ?_, ?_, ?_⟩
      · intro j
        refine (by fun_prop : Continuous fun z : E n =>
          min 1 (max 0 (2 * ((j : ℝ) + 1) * (A - ‖z‖) / A - 1))).continuousOn.congr fun z hz => ?_
        have hlt : ‖z‖ < A := by simpa [ValidSet.face, Metric.mem_ball, dist_zero_right] using hz
        exact if_pos hlt
      · intro j z
        dsimp only [χ]; split_ifs
        · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · intro j
        refine ⟨isCompact_closedBall _ _, ?_, ?_⟩
        · intro z hz
          simp only [C, Metric.mem_closedBall, dist_zero_right] at hz
          simp only [ValidSet.face, Metric.mem_ball, dist_zero_right]
          have hpos : 0 < 1 / (2 * ((j : ℝ) + 1)) := by positivity
          nlinarith
        · intro z hz
          dsimp only [χ]; split_ifs with hlt
          · simp only [C, Metric.mem_closedBall, dist_zero_right, not_le] at hz
            have hle0 : 2 * ((j : ℝ) + 1) * (A - ‖z‖) / A - 1 ≤ 0 := by
              rw [sub_nonpos, div_le_one hA]
              have h1 : 1 / (2 * ((j : ℝ) + 1)) * (2 * ((j : ℝ) + 1)) = 1 := by field_simp
              nlinarith
            rw [max_eq_left hle0, min_eq_right zero_le_one]
          · rfl
      · intro z hz
        have hlt : ‖z‖ < A := by simpa [ValidSet.face, Metric.mem_ball, dist_zero_right] using hz
        have hgap : 0 < (A - ‖z‖) / A := div_pos (by linarith) hA
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil (A / (A - ‖z‖)))] with j hj
        have hj' : A / (A - ‖z‖) ≤ (j : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hj)
        have hge1 : 1 ≤ 2 * ((j : ℝ) + 1) * (A - ‖z‖) / A - 1 := by
          have h1 : 1 ≤ (j : ℝ) * ((A - ‖z‖) / A) := by
            rw [div_le_iff₀ (by linarith : 0 < A - ‖z‖)] at hj'
            rw [mul_div_assoc', one_le_div hA]; linarith
          have h2 : 2 * ((j : ℝ) + 1) * (A - ‖z‖) / A = 2 * ((j : ℝ) * ((A - ‖z‖) / A)) + 2 * ((A - ‖z‖) / A) := by
            ring
          linarith
        dsimp only [χ]
        rw [if_pos hlt, max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
  | polytope P =>
    let K := ValidSet.polytope P
    have hF : K.isFlat F := by trivial
    set k := Module.finrank ℝ (K.tangent F)
    let U : Set (E k) := K.flatDomain F
    let fT : E k → E n := fun u => K.basePoint F + tangentMap (K.tangent F) u
    have hfT_cont : Continuous fT := continuous_const.add (tangentMap (K.tangent F)).continuous
    have hU_open : IsOpen U := K.flatDomain_isOpen hF
    have hface_sub : K.face F ⊆ K.toSet := fun x hx => by
      rw [← K.iUnion_face]; exact mem_iUnion.mpr ⟨F, hx⟩
    have hU_bdd : Bornology.IsBounded U := by
      rcases K.exists_subset_closedBall with ⟨R, hRpos, hR⟩
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R + ‖K.basePoint F‖, fun u hu => ?_⟩
      have hmem : fT u ∈ K.toSet := hface_sub hu
      have h1 : ‖fT u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have h2 : ‖u‖ = ‖fT u - K.basePoint F‖ := by
        dsimp only [fT]; rw [add_sub_cancel_left, (tangentMap (K.tangent F)).norm_map]
      rw [Metric.mem_closedBall, dist_zero_right, h2]
      exact le_trans (norm_sub_le _ _) (by linarith)
    by_cases hUc : Uᶜ.Nonempty
    · let φ : ℕ → E k → ℝ := fun j u =>
        min 1 (max 0 (2 * ((j : ℝ) + 1) * Metric.infDist u Uᶜ - 1))
      let χ : ℕ → E n → ℝ := fun j z => if z ∈ K.face F then φ j (K.flatCoordU F z) else 0
      let D : ℕ → Set (E k) := fun j => {u : E k | 1 / (2 * ((j : ℝ) + 1)) ≤ Metric.infDist u Uᶜ}
      let C : ℕ → Set (E n) := fun j => fT '' D j
      have hD_sub : ∀ j, D j ⊆ U := by
        intro j u hu
        have hpos : 0 < Metric.infDist u Uᶜ := lt_of_lt_of_le (by positivity) hu
        by_contra hnot
        have : Metric.infDist u Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
        linarith
      refine ⟨χ, C, ?_, ?_, ?_, ?_⟩
      · intro j
        have hcont : Continuous (fun z : E n => φ j (K.flatCoordU F z)) := by
          have h1 : Continuous (fun u : E k => Metric.infDist u Uᶜ) := Metric.continuous_infDist_pt Uᶜ
          have h2 : Continuous (fun z : E n => K.flatCoordU F z) := by unfold flatCoordU; fun_prop
          exact continuous_const.min (continuous_const.max
            ((continuous_const.mul (h1.comp h2)).sub continuous_const))
        exact hcont.continuousOn.congr fun z hz => if_pos hz
      · intro j z
        dsimp only [χ, φ]; split_ifs
        · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · intro j
        have hD_closed : IsClosed (D j) := isClosed_Ici.preimage (Metric.continuous_infDist_pt Uᶜ)
        have hD_comp : IsCompact (D j) :=
          Metric.isCompact_of_isClosed_isBounded hD_closed (hU_bdd.subset (hD_sub j))
        refine ⟨hD_comp.image hfT_cont, ?_, ?_⟩
        · rintro _ ⟨u, hu, rfl⟩; exact hD_sub j hu
        · intro z hz
          dsimp only [χ]; split_ifs with hzF
          · have hu_not : K.flatCoordU F z ∉ D j := fun huD =>
              hz ⟨K.flatCoordU F z, huD, K.flatCoordU_spec hF hzF⟩
            have hlt : Metric.infDist (K.flatCoordU F z) Uᶜ < 1 / (2 * ((j : ℝ) + 1)) := not_le.mp hu_not
            have hle0 : 2 * ((j : ℝ) + 1) * Metric.infDist (K.flatCoordU F z) Uᶜ - 1 ≤ 0 := by
              rw [lt_div_iff₀ (by positivity)] at hlt; linarith
            dsimp only [φ]
            rw [max_eq_left hle0, min_eq_right zero_le_one]
          · rfl
      · intro z hzF
        have hu_mem : K.flatCoordU F z ∈ U := by
          change fT (K.flatCoordU F z) ∈ K.face F
          dsimp only [fT]; rw [K.flatCoordU_spec hF hzF]; exact hzF
        have hd_pos : 0 < Metric.infDist (K.flatCoordU F z) Uᶜ :=
          (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not.mpr hu_mem)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil (1 / Metric.infDist (K.flatCoordU F z) Uᶜ))] with j hj
        have hj' : 1 / Metric.infDist (K.flatCoordU F z) Uᶜ ≤ (j : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hj)
        have hge1 : 1 ≤ 2 * ((j : ℝ) + 1) * Metric.infDist (K.flatCoordU F z) Uᶜ - 1 := by
          rw [div_le_iff₀ hd_pos] at hj'; nlinarith
        dsimp only [χ, φ]
        rw [if_pos hzF, max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
      have hF_eq : K.face F = fT '' Set.univ := by
        ext z; constructor
        · intro hz; exact ⟨K.flatCoordU F z, trivial, K.flatCoordU_spec hF hz⟩
        · rintro ⟨u, _, rfl⟩; have : u ∈ U := by rw [hUc]; trivial
          exact this
      have hF_comp : IsCompact (K.face F) := by
        rw [hF_eq]
        exact (Metric.isCompact_of_isClosed_isBounded (hUc ▸ isClosed_univ) (hUc ▸ hU_bdd)).image hfT_cont
      refine ⟨fun _ z => if z ∈ K.face F then 1 else 0, fun _ => K.face F, ?_, ?_, ?_, ?_⟩
      · intro _; exact continuousOn_const.congr fun z hz => if_pos hz
      · intro _ z; dsimp; split_ifs <;> constructor <;> norm_num
      · intro _; exact ⟨hF_comp, Subset.rfl, fun z hz => if_neg hz⟩
      · intro z hz; exact tendsto_const_nhds.congr fun _ => (if_pos hz).symm

lemma setIntegral_fiber_envG_mul_eq_tau (F : K.FaceIdx) {φ : E n → ℝ}
    (hφ_meas : Measurable φ) :
    ∫ y in K.fiber F, K.envG y * φ (K.proj y) =
      ∫ x : K.toSet, (K.face F).indicator φ x.1 ∂K.tau := by
  unfold tau envLeb
  have hmeas_ind : Measurable (fun x : K.toSet => (K.face F).indicator φ x.1) :=
    (hφ_meas.indicator (K.face_measurable F)).comp measurable_subtype_coe
  rw [integral_map K.measurable_projSub.aemeasurable hmeas_ind.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun y : E n => ENNReal.ofReal (K.envG y)) from ENNReal.measurable_ofReal.comp K.measurable_envG)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_indicator (K.fiber_measurable F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ValidSet.projSub, ENNReal.toReal_ofReal (K.envG_pos y).le, smul_eq_mul]
  by_cases hy : y ∈ K.fiber F
  · rw [indicator_of_mem hy, indicator_of_mem (show K.proj y ∈ K.face F from hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (show K.proj y ∉ K.face F from hy), mul_zero]

lemma tau_face_toReal_eq (F : K.FaceIdx) :
    (K.tau (Subtype.val ⁻¹' K.face F)).toReal = ∫ y in K.fiber F, K.envG y := by
  have h1 := K.setIntegral_fiber_envG_mul_eq_tau F (φ := fun _ => (1 : ℝ)) measurable_const
  simp only [mul_one] at h1
  rw [h1]
  have heq : (fun x : K.toSet => (K.face F).indicator (fun _ => (1 : ℝ)) x.1) =
      (Subtype.val ⁻¹' K.face F : Set K.toSet).indicator 1 := by
    ext x; by_cases hx : x.1 ∈ K.face F <;> simp [hx]
  rw [heq, integral_indicator_one ((K.face_measurable F).preimage measurable_subtype_coe)]
  rfl

/-- `g(y) * u_α(y; ν)` is integrable on `K.fiber F` for every `α > 0` and `ν ∈ P(K)`. -/
lemma integrableOn_envG_mul_uAlpha (F : K.FaceIdx) {α : ℝ} (hα : 0 < α)
    (ν : ProbabilityMeasure K.toSet) :
    IntegrableOn (fun y : E n => K.envG y * K.uAlpha α y ν) (K.fiber F) := by
  by_cases hflat : K.isFlat F
  · set cD : ℝ := ((2 * Real.pi / α) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F)⁻¹
    refine (K.integrable_envG.mul_const cD).integrableOn.mono'
      (K.measurable_envG.mul (K.measurable_uAlpha α ν)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (K.fiber_measurable F)] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (K.envG_pos y).le (K.uAlpha_pos hα y _).le)]
    have hdim : K.dimAt y = K.faceDim F := by
      unfold dimAt; rw [K.faceOf_eq_of_mem (show K.proj y ∈ K.face F from hy)]
    have hh : K.hFun y = K.faceWeight F := K.hFun_eq_faceWeight_of_flat hflat hy
    have hD : K.DAlpha α y = cD⁻¹ := by unfold DAlpha; rw [hdim, hh, inv_inv]
    have hu_le : K.uAlpha α y ν ≤ cD := by
      unfold uAlpha; rw [hD]
      have h1 := K.fAlpha_le_envG_rpow hα y ν
      have hga : 0 < (K.envG y) ^ α := Real.rpow_pos_of_pos (K.envG_pos y) _
      have hcD : 0 < cD := by have := K.faceWeight_pos F; positivity
      rw [div_le_iff₀ (mul_pos hga (inv_pos.mpr hcD))]
      calc K.fAlpha α y ν ≤ (K.envG y) ^ α := h1
        _ = cD * ((K.envG y) ^ α * cD⁻¹) := by field_simp [hcD.ne']
    exact mul_le_mul_of_nonneg_left hu_le (K.envG_pos y).le
  · cases K with
    | polytope P => exact absurd (by trivial) hflat
    | ball A hA hn2 =>
      cases F with
      | false => exact absurd rfl hflat
      | true =>
        rw [integrableOn_congr_set_ae (ball_sphere_fiber_ae_eq hA hn2)]
        set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
        set cD : ℝ := ((2 * Real.pi / α) ^ p * (ValidSet.ball A hA hn2).faceWeight true)⁻¹
        have hcD : 0 < cD := by have := (ValidSet.ball A hA hn2).faceWeight_pos true; positivity
        rcases exists_bound_rpow_mul_exp_neg_sq (p := p) (c := 1 / 4) (a := A) (r₀ := A)
          (by positivity) (by norm_num) hA with ⟨C_p, hCp_pos, hCp⟩
        have hdom_g : Integrable (fun y : E n =>
            cD * A ^ (-p) * C_p * Real.exp (A ^ 2 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) :=
          (integrable_exp_neg_mul_norm_sq (n := n) (c := 1 / 8) (by norm_num)).const_mul _
        refine hdom_g.integrableOn.mono'
          ((ValidSet.ball A hA hn2).measurable_envG.mul ((ValidSet.ball A hA hn2).measurable_uAlpha α ν)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
        have hy' : A < ‖y‖ := hy
        have hypos : 0 < ‖y‖ := lt_trans hA hy'
        have hyF : y ∈ (ValidSet.ball A hA hn2).fiber true := by
          rw [ValidSet.fiber_ball_sphere hA hn2]; exact hy'.le
        rw [Real.norm_of_nonneg (mul_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le
          ((ValidSet.ball A hA hn2).uAlpha_pos hα y _).le)]
        have hproj : (ValidSet.ball A hA hn2).proj y = (A / ‖y‖) • y := by
          rw [ValidSet.proj_ball hA hn2, if_neg (not_le.mpr hy')]
        have hg : (ValidSet.ball A hA hn2).envG y = Real.exp (-(‖y‖ - A) ^ 2 / 2) := by
          unfold ValidSet.envG
          rw [hproj, show y - (A / ‖y‖) • y = (1 - A / ‖y‖) • y by rw [sub_smul, one_smul],
              norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hypos]; exact hy'.le)]
          congr 2; field_simp
        have hdim : (ValidSet.ball A hA hn2).dimAt y = n - 1 := by
          unfold dimAt
          rw [(ValidSet.ball A hA hn2).faceOf_eq_of_mem (F := true) (by simpa [ValidSet.fiber] using hyF)]; rfl
        have hh : (ValidSet.ball A hA hn2).hFun y =
            (ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p := by
          simp only [ValidSet.hFun, ValidSet.faceWeight, if_neg (not_lt.mpr hy'.le), p]
        have hu_le : (ValidSet.ball A hA hn2).uAlpha α y ν ≤ cD * (‖y‖ / A) ^ p := by
          unfold uAlpha DAlpha; rw [hdim, hh, show ((n - 1 : ℕ) : ℝ) / 2 = p from rfl]
          have h1 := (ValidSet.ball A hA hn2).fAlpha_le_envG_rpow hα y ν
          have hga : 0 < ((ValidSet.ball A hA hn2).envG y) ^ α := Real.rpow_pos_of_pos ((ValidSet.ball A hA hn2).envG_pos y) _
          have h2pi : 0 < (2 * Real.pi / α) ^ p := Real.rpow_pos_of_pos (by positivity) _
          have hw : 0 < (ValidSet.ball A hA hn2).faceWeight true := (ValidSet.ball A hA hn2).faceWeight_pos true
          have hAr : 0 < (A / ‖y‖) ^ p := Real.rpow_pos_of_pos (div_pos hA hypos) p
          have hinv : ((A / ‖y‖) ^ p)⁻¹ = (‖y‖ / A) ^ p := by rw [← Real.inv_rpow (by positivity), inv_div]
          rw [div_le_iff₀ (mul_pos hga (mul_pos h2pi (mul_pos hw hAr)))]
          calc (ValidSet.ball A hA hn2).fAlpha α y ν ≤ ((ValidSet.ball A hA hn2).envG y) ^ α := h1
            _ = cD * (‖y‖ / A) ^ p * (((ValidSet.ball A hA hn2).envG y) ^ α *
                  ((2 * Real.pi / α) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p))) := by
                rw [← hinv]; dsimp only [cD]; field_simp [h2pi.ne', hw.ne', hAr.ne']
        have hexp_le : Real.exp (-(‖y‖ - A) ^ 2 / 4) ≤ Real.exp (A ^ 2 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (‖y‖ - 2 * A)]
        calc (ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha α y ν
            ≤ Real.exp (-(‖y‖ - A) ^ 2 / 2) * (cD * (‖y‖ / A) ^ p) := by
              rw [← hg]; exact mul_le_mul_of_nonneg_left hu_le ((ValidSet.ball A hA hn2).envG_pos y).le
          _ = cD * A ^ (-p) * ((‖y‖ ^ p * Real.exp (-(1 / 4 : ℝ) * (‖y‖ - A) ^ 2)) * Real.exp (-(‖y‖ - A) ^ 2 / 4)) := by
              rw [Real.div_rpow hypos.le hA.le, Real.rpow_neg hA.le, div_eq_mul_inv,
                  mul_assoc, mul_assoc, ← Real.exp_add]
              have hexp : -(1 / 4 : ℝ) * (‖y‖ - A) ^ 2 + -(‖y‖ - A) ^ 2 / 4 = -(‖y‖ - A) ^ 2 / 2 := by ring
              rw [hexp]; ring
          _ ≤ cD * A ^ (-p) * (C_p * Real.exp (-(‖y‖ - A) ^ 2 / 4)) := by gcongr; exact hCp ‖y‖ hy'.le
          _ ≤ cD * A ^ (-p) * (C_p * (Real.exp (A ^ 2 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) := by gcongr
          _ = _ := by ring

/-- Helper: `L^2` bound on `log(D_α(y) / v(π y))` on `K.fiber F` for `α ≥ 1` and bounded `v ∈ [ε, V]`. -/
lemma face_log_Dv_sq_bound (F : K.FaceIdx) {v : E n → ℝ} (hv_meas : Measurable v)
    {ε V : ℝ} (hε : 0 < ε) (hv_ge : ∀ z, ε ≤ v z) (hv_le : ∀ z, v z ≤ V) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ {a : ℝ}, 1 ≤ a →
      IntegrableOn (fun y : E n => K.envG y * (Real.log (K.DAlpha a y / v (K.proj y))) ^ 2) (K.fiber F) ∧
      ∫ y in K.fiber F, K.envG y * (Real.log (K.DAlpha a y / v (K.proj y))) ^ 2 ≤
        C_L * (1 + (Real.log a) ^ 2) := by
  have hv_pos : ∀ z, 0 < v z := fun z => lt_of_lt_of_le hε (hv_ge z)
  set Bv : ℝ := max |Real.log ε| |Real.log V|
  have habs_v : ∀ z, |Real.log (v z)| ≤ Bv := fun z => by
    have hlo := Real.log_le_log hε (hv_ge z)
    have hhi := Real.log_le_log (hv_pos z) (hv_le z)
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlo),
      le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))⟩
  by_cases hflat : K.isFlat F
  · set C0 : ℝ := |Real.log ((2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F)| + Bv
    set C1 : ℝ := (K.faceDim F : ℝ) / 2
    refine ⟨2 * (C0 ^ 2 + C1 ^ 2) * K.envJ, by have := K.envJ_pos; positivity, fun {a} ha => ?_⟩
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hpt : ∀ y ∈ K.fiber F,
        K.envG y * (Real.log (K.DAlpha a y / v (K.proj y))) ^ 2 ≤
          K.envG y * (2 * (C0 ^ 2 + C1 ^ 2) * (1 + (Real.log a) ^ 2)) := by
      intro y hy
      have hdim : K.dimAt y = K.faceDim F := by
        unfold dimAt; rw [K.faceOf_eq_of_mem (show K.proj y ∈ K.face F from hy)]
      have hh : K.hFun y = K.faceWeight F := K.hFun_eq_faceWeight_of_flat hflat hy
      have hlog_eq : Real.log (K.DAlpha a y / v (K.proj y)) =
          Real.log ((2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F) -
            Real.log (v (K.proj y)) - C1 * Real.log a := by
        unfold DAlpha; rw [hdim, hh]
        have h2pi : 0 < (2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
        have hw : 0 < K.faceWeight F := K.faceWeight_pos F
        rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hw).ne' (hv_pos _).ne',
            Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' hw.ne',
            Real.log_rpow (by positivity), Real.log_div (by positivity) ha_pos.ne',
            Real.log_mul h2pi.ne' hw.ne', Real.log_rpow (by positivity)]
        dsimp only [C1]; ring
      have habs_L : |Real.log (K.DAlpha a y / v (K.proj y))| ≤ C0 + C1 * Real.log a := by
        rw [hlog_eq]
        have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha
        calc _ ≤ |Real.log ((2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F) -
                Real.log (v (K.proj y))| + |C1 * Real.log a| := abs_sub _ _
          _ ≤ (|Real.log ((2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F)| +
                |Real.log (v (K.proj y))|) + C1 * Real.log a := by
              rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)]; gcongr; exact abs_sub _ _
          _ ≤ C0 + C1 * Real.log a := by dsimp only [C0]; linarith [habs_v (K.proj y)]
      have hsq : (Real.log (K.DAlpha a y / v (K.proj y))) ^ 2 ≤
          2 * (C0 ^ 2 + C1 ^ 2) * (1 + (Real.log a) ^ 2) := by
        have h1 : (Real.log (K.DAlpha a y / v (K.proj y))) ^ 2 ≤ (C0 + C1 * Real.log a) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (Real.log (K.DAlpha a y / v (K.proj y)))]) habs_L
        nlinarith [sq_nonneg (C0 - C1 * Real.log a), sq_nonneg (C0 * Real.log a), sq_nonneg C1]
      exact mul_le_mul_of_nonneg_left hsq (K.envG_pos y).le
    have hint_rhs : IntegrableOn (fun y : E n =>
        K.envG y * (2 * (C0 ^ 2 + C1 ^ 2) * (1 + (Real.log a) ^ 2))) (K.fiber F) :=
      (K.integrable_envG.mul_const _).integrableOn
    have hint_lhs : IntegrableOn (fun y : E n =>
        K.envG y * (Real.log (K.DAlpha a y / v (K.proj y))) ^ 2) (K.fiber F) := by
      refine hint_rhs.mono' (K.measurable_envG.mul ((Real.measurable_log.comp
        ((K.measurable_DAlpha a).div (hv_meas.comp K.measurable_proj))).pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (K.fiber_measurable F)] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (K.envG_pos y).le (sq_nonneg _))]
      exact hpt y hy
    refine ⟨hint_lhs, ?_⟩
    calc ∫ y in K.fiber F, _
        ≤ ∫ y in K.fiber F, K.envG y * (2 * (C0 ^ 2 + C1 ^ 2) * (1 + (Real.log a) ^ 2)) :=
          setIntegral_mono_on hint_lhs hint_rhs (K.fiber_measurable F) hpt
      _ = (∫ y in K.fiber F, K.envG y) * (2 * (C0 ^ 2 + C1 ^ 2) * (1 + (Real.log a) ^ 2)) := integral_mul_const _ _
      _ ≤ K.envJ * (2 * (C0 ^ 2 + C1 ^ 2) * (1 + (Real.log a) ^ 2)) := by
          gcongr; exact setIntegral_le_integral K.integrable_envG (Filter.Eventually.of_forall fun y => (K.envG_pos y).le)
      _ = 2 * (C0 ^ 2 + C1 ^ 2) * K.envJ * (1 + (Real.log a) ^ 2) := by ring
  · cases K with
    | polytope P => exact absurd (by trivial) hflat
    | ball A hA hn2 =>
      cases F with
      | false => exact absurd rfl hflat
      | true =>
        set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
        set C0 : ℝ := |Real.log ((2 * Real.pi) ^ p * (ValidSet.ball A hA hn2).faceWeight true)| + Bv
        set Ilog2 : ℝ := ∫ y in {y : E n | A < ‖y‖},
          (ValidSet.ball A hA hn2).envG y * (Real.log (‖y‖ / A)) ^ 2
        have hIlog2_nn : 0 ≤ Ilog2 :=
          setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ =>
            mul_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le (sq_nonneg _)
        refine ⟨3 * (C0 ^ 2 + p ^ 2) * (ValidSet.ball A hA hn2).envJ + 3 * p ^ 2 * Ilog2,
          by have := (ValidSet.ball A hA hn2).envJ_pos; positivity, fun {a} ha => ?_⟩
        have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
        have hpt : ∀ y ∈ {y : E n | A < ‖y‖},
            (ValidSet.ball A hA hn2).envG y *
              (Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y))) ^ 2 ≤
            (ValidSet.ball A hA hn2).envG y * (3 * (C0 ^ 2 + p ^ 2) * (1 + (Real.log a) ^ 2)) +
              3 * p ^ 2 * ((ValidSet.ball A hA hn2).envG y * (Real.log (‖y‖ / A)) ^ 2) := by
          intro y hy
          have hy' : A < ‖y‖ := hy
          have hypos : 0 < ‖y‖ := lt_trans hA hy'
          have hyF : y ∈ (ValidSet.ball A hA hn2).fiber true := by
            rw [ValidSet.fiber_ball_sphere hA hn2]; exact hy'.le
          have hdim : (ValidSet.ball A hA hn2).dimAt y = n - 1 := by
            unfold dimAt
            rw [(ValidSet.ball A hA hn2).faceOf_eq_of_mem (F := true) (by simpa [ValidSet.fiber] using hyF)]; rfl
          have hh : (ValidSet.ball A hA hn2).hFun y =
              (ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p := by
            simp only [ValidSet.hFun, ValidSet.faceWeight, if_neg (not_lt.mpr hy'.le), p]
          have hlog_eq : Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y)) =
              Real.log ((2 * Real.pi) ^ p * (ValidSet.ball A hA hn2).faceWeight true) -
                Real.log (v ((ValidSet.ball A hA hn2).proj y)) - p * Real.log a - p * Real.log (‖y‖ / A) := by
            unfold DAlpha; rw [hdim, hh]
            have h2pi : 0 < (2 * Real.pi) ^ p := Real.rpow_pos_of_pos (by positivity) _
            have hw : 0 < (ValidSet.ball A hA hn2).faceWeight true := (ValidSet.ball A hA hn2).faceWeight_pos true
            have hAr : 0 < (A / ‖y‖) ^ p := Real.rpow_pos_of_pos (div_pos hA hypos) p
            rw [show ((n - 1 : ℕ) : ℝ) / 2 = p from rfl,
                Real.log_div (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (mul_pos hw hAr)).ne' (hv_pos _).ne',
                Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (mul_pos hw hAr).ne',
                Real.log_mul hw.ne' hAr.ne', Real.log_rpow (by positivity),
                Real.log_div (by positivity) ha_pos.ne', Real.log_rpow (div_pos hA hypos),
                show A / ‖y‖ = (‖y‖ / A)⁻¹ by rw [inv_div], Real.log_inv,
                Real.log_mul h2pi.ne' hw.ne', Real.log_rpow (by positivity)]
            ring
          have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg ha
          have hlog_r_nn : 0 ≤ Real.log (‖y‖ / A) := Real.log_nonneg ((one_le_div hA).mpr hy'.le)
          have habs_L : |Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y))| ≤
              C0 + p * Real.log a + p * Real.log (‖y‖ / A) := by
            rw [hlog_eq]
            calc _ ≤ |Real.log ((2 * Real.pi) ^ p * (ValidSet.ball A hA hn2).faceWeight true) -
                    Real.log (v ((ValidSet.ball A hA hn2).proj y)) - p * Real.log a| +
                    |p * Real.log (‖y‖ / A)| := abs_sub _ _
              _ ≤ (|Real.log ((2 * Real.pi) ^ p * (ValidSet.ball A hA hn2).faceWeight true) -
                    Real.log (v ((ValidSet.ball A hA hn2).proj y))| + |p * Real.log a|) +
                    p * Real.log (‖y‖ / A) := by
                  rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_r_nn)]; gcongr; exact abs_sub _ _
              _ ≤ (|Real.log ((2 * Real.pi) ^ p * (ValidSet.ball A hA hn2).faceWeight true)| +
                    |Real.log (v ((ValidSet.ball A hA hn2).proj y))| + p * Real.log a) +
                    p * Real.log (‖y‖ / A) := by
                  rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_a_nn)]; gcongr; exact abs_sub _ _
              _ ≤ C0 + p * Real.log a + p * Real.log (‖y‖ / A) := by
                  dsimp only [C0]; linarith [habs_v ((ValidSet.ball A hA hn2).proj y)]
          have hsq : (Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y))) ^ 2 ≤
              3 * (C0 ^ 2 + p ^ 2) * (1 + (Real.log a) ^ 2) + 3 * p ^ 2 * (Real.log (‖y‖ / A)) ^ 2 := by
            have h1 : (Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y))) ^ 2 ≤
                (C0 + p * Real.log a + p * Real.log (‖y‖ / A)) ^ 2 := by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y)))]) habs_L
            have h3 : (C0 + p * Real.log a + p * Real.log (‖y‖ / A)) ^ 2 ≤
                3 * (C0 ^ 2 + (p * Real.log a) ^ 2 + (p * Real.log (‖y‖ / A)) ^ 2) := by
              nlinarith [sq_nonneg (C0 - p * Real.log a), sq_nonneg (C0 - p * Real.log (‖y‖ / A)),
                sq_nonneg (p * Real.log a - p * Real.log (‖y‖ / A))]
            nlinarith [sq_nonneg (C0 * Real.log a), sq_nonneg p]
          have hmul := mul_le_mul_of_nonneg_left hsq ((ValidSet.ball A hA hn2).envG_pos y).le
          linarith
        have hint_rhs : IntegrableOn (fun y : E n =>
            (ValidSet.ball A hA hn2).envG y * (3 * (C0 ^ 2 + p ^ 2) * (1 + (Real.log a) ^ 2)) +
              3 * p ^ 2 * ((ValidSet.ball A hA hn2).envG y * (Real.log (‖y‖ / A)) ^ 2))
            {y : E n | A < ‖y‖} :=
          ((ValidSet.ball A hA hn2).integrable_envG.mul_const _).integrableOn.add
            ((integrableOn_envG_mul_log_sq_ball hA hn2).const_mul _)
        have hint_lhs : IntegrableOn (fun y : E n =>
            (ValidSet.ball A hA hn2).envG y *
              (Real.log ((ValidSet.ball A hA hn2).DAlpha a y / v ((ValidSet.ball A hA hn2).proj y))) ^ 2)
            {y : E n | A < ‖y‖} := by
          refine hint_rhs.mono' ((ValidSet.ball A hA hn2).measurable_envG.mul ((Real.measurable_log.comp
            (((ValidSet.ball A hA hn2).measurable_DAlpha a).div
              (hv_meas.comp (ValidSet.ball A hA hn2).measurable_proj))).pow_const 2)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le (sq_nonneg _))]
          exact hpt y hy
        refine ⟨(integrableOn_congr_set_ae (ball_sphere_fiber_ae_eq hA hn2)).mpr hint_lhs, ?_⟩
        rw [setIntegral_congr_set (ball_sphere_fiber_ae_eq hA hn2)]
        calc ∫ y in {y : E n | A < ‖y‖}, _
            ≤ ∫ y in {y : E n | A < ‖y‖},
                ((ValidSet.ball A hA hn2).envG y * (3 * (C0 ^ 2 + p ^ 2) * (1 + (Real.log a) ^ 2)) +
                  3 * p ^ 2 * ((ValidSet.ball A hA hn2).envG y * (Real.log (‖y‖ / A)) ^ 2)) :=
              setIntegral_mono_on hint_lhs hint_rhs
                (isOpen_lt continuous_const continuous_norm).measurableSet hpt
          _ = (∫ y in {y : E n | A < ‖y‖}, (ValidSet.ball A hA hn2).envG y) *
                (3 * (C0 ^ 2 + p ^ 2) * (1 + (Real.log a) ^ 2)) + 3 * p ^ 2 * Ilog2 := by
              rw [integral_add ((ValidSet.ball A hA hn2).integrable_envG.mul_const _).integrableOn
                ((integrableOn_envG_mul_log_sq_ball hA hn2).const_mul _),
                integral_mul_const, integral_const_mul]
          _ ≤ (ValidSet.ball A hA hn2).envJ * (3 * (C0 ^ 2 + p ^ 2) * (1 + (Real.log a) ^ 2)) +
                3 * p ^ 2 * Ilog2 * (1 + (Real.log a) ^ 2) := by
              have hJ : ∫ y in {y : E n | A < ‖y‖}, (ValidSet.ball A hA hn2).envG y ≤
                  (ValidSet.ball A hA hn2).envJ :=
                setIntegral_le_integral (ValidSet.ball A hA hn2).integrable_envG
                  (Filter.Eventually.of_forall fun y => ((ValidSet.ball A hA hn2).envG_pos y).le)
              have h1 : 1 ≤ 1 + (Real.log a) ^ 2 := by nlinarith [sq_nonneg (Real.log a)]
              nlinarith [mul_nonneg (by positivity : 0 ≤ 3 * (C0 ^ 2 + p ^ 2)) (by positivity : 0 ≤ 1 + (Real.log a) ^ 2),
                mul_nonneg (by positivity : 0 ≤ 3 * p ^ 2) hIlog2_nn]
          _ = (3 * (C0 ^ 2 + p ^ 2) * (ValidSet.ball A hA hn2).envJ + 3 * p ^ 2 * Ilog2) *
                (1 + (Real.log a) ^ 2) := by ring

set_option maxHeartbeats 600000 in
/-- Facewise tangent-line upper bound for a fixed cutoff `χ ∈ C_c(F)` and `ε > 0`. -/
lemma face_upper_bound_fixed_chi (F : K.FaceIdx)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ))
    {b : K.toSet → ℝ} (hb_cont : Continuous b) (hb_pos : ∀ x, 0 < b x)
    {χ : E n → ℝ} (hχ_cont : ContinuousOn χ (K.face F)) (hχ_range : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {Cχ : Set (E n)} (hCχ_comp : IsCompact Cχ) (hCχ_sub : Cχ ⊆ K.face F)
    (hχ_zero : ∀ z ∉ Cχ, χ z = 0)
    {ε : ℝ} (hε : 0 < ε)
    {C_F : ℝ} (hCF_pos : 0 < C_F) {α₀ : ℝ} (hα₀_pos : 0 < α₀)
    (hmass : ∀ a ≥ α₀, ∀ ν : ProbabilityMeasure K.toSet,
      ∫ y in K.fiber F, K.envG y * K.uAlpha a y ν ≤ C_F) :
    ∀ δ > 0, ∀ᶠ i in l,
      (∫ y in K.fiber F,
        K.envG y * (α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) -
          Real.log (K.DAlpha (α i) y))) ≤
      -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (ε + χ z * b (K.projSub z))) x.1 ∂K.tau) -
        (K.tau (Subtype.val ⁻¹' K.face F)).toReal +
        (∫ x : K.toSet, (K.face F).indicator (fun z => χ z * b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) +
        ε * C_F + δ := by
  rcases isCompact_univ.exists_isMaxOn ⟨⟨0, K.zero_mem⟩, trivial⟩ hb_cont.continuousOn with ⟨xmax, _, hmax⟩
  set bMax : ℝ := b xmax
  have hbMax_pos : 0 < bMax := hb_pos xmax
  have hb_le : ∀ x : K.toSet, b x ≤ bMax := fun x => hmax trivial
  let v : E n → ℝ := fun z => ε + χ z * b (K.projSub z)
  have hv_ge : ∀ z : E n, ε ≤ v z := fun z => by
    dsimp only [v]; linarith [mul_nonneg (hχ_range z).1 (hb_pos (K.projSub z)).le]
  have hv_le : ∀ z : E n, v z ≤ ε + bMax := fun z => by
    dsimp only [v]
    have : χ z * b (K.projSub z) ≤ 1 * bMax :=
      mul_le_mul (hχ_range z).2 (hb_le _) (hb_pos (K.projSub z)).le zero_le_one
    linarith
  have hv_pos : ∀ z : E n, 0 < v z := fun z => lt_of_lt_of_le hε (hv_ge z)
  have hχ_meas : Measurable χ :=
    measurable_of_continuousOn_compact_support hχ_cont hCχ_comp hCχ_sub hχ_zero
  have hv_meas : Measurable v := measurable_const.add (hχ_meas.mul (hb_cont.measurable.comp K.measurable_projSub))
  let I1 : ι → ℝ := fun i => ∫ y in K.fiber F,
    K.envG y * (α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) - Real.log (K.DAlpha (α i) y))
  let I2 : ι → ℝ := fun i => ∫ y in K.fiber F,
    K.envG y * (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) * (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1)
  let I2t : ι → ℝ := fun i => ∫ y in K.fiber F,
    K.envG y * (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1)
  set M_D : ℝ := (2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F / ε
  have hM_D_pos : 0 < M_D := by have := K.faceWeight_pos F; positivity
  have hDv_le : ∀ {a : ℝ}, 1 ≤ a → ∀ y ∈ K.fiber F, K.DAlpha a y / v (K.proj y) ≤ M_D := by
    intro a ha y hy
    have hdim : K.dimAt y = K.faceDim F := by
      unfold dimAt; rw [K.faceOf_eq_of_mem (show K.proj y ∈ K.face F from hy)]
    have hh : K.hFun y ≤ K.faceWeight F := K.hFun_le_faceWeight F hy
    have hD_le : K.DAlpha a y ≤ (2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F := by
      unfold DAlpha; rw [hdim]
      have h1 : (2 * Real.pi / a) ^ ((K.faceDim F : ℝ) / 2) ≤ (2 * Real.pi) ^ ((K.faceDim F : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) ha) (by positivity)
      exact mul_le_mul h1 hh (K.hFun_pos y).le (by positivity)
    exact div_le_div₀ (by have := K.faceWeight_pos F; positivity) hD_le hε (hv_ge _)
  have hDv_rpow_le : ∀ {a : ℝ}, 1 ≤ a → ∀ y ∈ K.fiber F,
      (K.DAlpha a y / v (K.proj y)) ^ (1 / a) ≤ max 1 M_D := by
    intro a ha y hy
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hDv : 0 < K.DAlpha a y / v (K.proj y) := div_pos (K.DAlpha_pos ha_pos y) (hv_pos _)
    calc (K.DAlpha a y / v (K.proj y)) ^ (1 / a)
        ≤ (max 1 M_D) ^ (1 / a) :=
          Real.rpow_le_rpow hDv.le (le_trans (hDv_le ha y hy) (le_max_right _ _)) (by positivity)
      _ ≤ (max 1 M_D) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M_D) (div_le_one_of_le₀ ha ha_pos.le)
      _ = max 1 M_D := Real.rpow_one _
  have hu_int : ∀ {i : ι}, α₀ ≤ α i →
      IntegrableOn (fun y : E n => K.envG y * K.uAlpha (α i) y (μs i)) (K.fiber F) :=
    fun hi => K.integrableOn_envG_mul_uAlpha F (lt_of_lt_of_le hα₀_pos hi) (μs _)
  have hint_I1_fn : ∀ {i : ι}, 1 ≤ α i →
      IntegrableOn (fun y : E n =>
        K.envG y * (α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) -
          Real.log (K.DAlpha (α i) y))) (K.fiber F) := by
    intro i hi1
    have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi1
    have h1 : IntegrableOn (fun y : E n =>
        K.envG y * (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i)) (K.fiber F) := by
      refine (K.integrable_envG.mul_const (max 1 M_D)).integrableOn.mono'
        (K.measurable_envG.mul (((K.measurable_DAlpha (α i)).div
          (hv_meas.comp K.measurable_proj)).pow_const _)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (K.fiber_measurable F)] with y hy
      have hDv : 0 < K.DAlpha (α i) y / v (K.proj y) := div_pos (K.DAlpha_pos hαpos y) (hv_pos _)
      rw [Real.norm_of_nonneg (mul_nonneg (K.envG_pos y).le (Real.rpow_nonneg hDv.le _))]
      exact mul_le_mul_of_nonneg_left (hDv_rpow_le hi1 y hy) (K.envG_pos y).le
    have heq : (fun y : E n => K.envG y * (α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) -
        Real.log (K.DAlpha (α i) y))) =
        fun y : E n => α i * (K.envG y * (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - K.envG y) -
          K.envG y * Real.log (K.DAlpha (α i) y) := by ext y; ring
    rw [heq]
    exact ((h1.sub K.integrable_envG.integrableOn).const_mul (α i)).sub
      (K.integrable_envG_mul_log_DAlpha hαpos).integrableOn
  have hint_I2t_fn : ∀ {i : ι}, α₀ ≤ α i →
      IntegrableOn (fun y : E n => K.envG y * (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1)) (K.fiber F) := by
    intro i hi0
    have hαpos : 0 < α i := lt_of_lt_of_le hα₀_pos hi0
    refine (((hu_int hi0).const_mul (ε + bMax)).add K.integrable_envG.integrableOn).mono'
      (K.measurable_envG.mul (((hv_meas.comp K.measurable_proj).mul
        (K.measurable_uAlpha (α i) (μs i))).sub measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.envG_pos y).le]
    have h1 : |v (K.proj y) * K.uAlpha (α i) y (μs i) - 1| ≤ (ε + bMax) * K.uAlpha (α i) y (μs i) + 1 := by
      calc _ ≤ |v (K.proj y) * K.uAlpha (α i) y (μs i)| + |1| := abs_sub _ _
        _ = v (K.proj y) * K.uAlpha (α i) y (μs i) + 1 := by
            rw [abs_of_nonneg (mul_nonneg (hv_pos _).le (K.uAlpha_pos hαpos y _).le), abs_one]
        _ ≤ (ε + bMax) * K.uAlpha (α i) y (μs i) + 1 :=
            add_le_add (mul_le_mul_of_nonneg_right (hv_le _) (K.uAlpha_pos hαpos y _).le) le_rfl
    have h2 := mul_le_mul_of_nonneg_left h1 (K.envG_pos y).le
    dsimp; linarith
  have hint_I2_fn : ∀ {i : ι}, 1 ≤ α i → α₀ ≤ α i →
      IntegrableOn (fun y : E n => K.envG y * (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) *
        (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1)) (K.fiber F) := by
    intro i hi1 hi0
    have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi1
    refine ((((hu_int hi0).const_mul (ε + bMax)).add K.integrable_envG.integrableOn).const_mul (max 1 M_D)).mono'
      ((K.measurable_envG.mul (((K.measurable_DAlpha (α i)).div
        (hv_meas.comp K.measurable_proj)).pow_const _)).mul
      (((hv_meas.comp K.measurable_proj).mul (K.measurable_uAlpha (α i) (μs i))).sub measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (K.fiber_measurable F)] with y hy
    have hDv : 0 < K.DAlpha (α i) y / v (K.proj y) := div_pos (K.DAlpha_pos hαpos y) (hv_pos _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.envG_pos y).le,
        abs_of_nonneg (Real.rpow_nonneg hDv.le _)]
    have h1 : |v (K.proj y) * K.uAlpha (α i) y (μs i) - 1| ≤ (ε + bMax) * K.uAlpha (α i) y (μs i) + 1 := by
      calc _ ≤ |v (K.proj y) * K.uAlpha (α i) y (μs i)| + |1| := abs_sub _ _
        _ = v (K.proj y) * K.uAlpha (α i) y (μs i) + 1 := by
            rw [abs_of_nonneg (mul_nonneg (hv_pos _).le (K.uAlpha_pos hαpos y _).le), abs_one]
        _ ≤ (ε + bMax) * K.uAlpha (α i) y (μs i) + 1 :=
            add_le_add (mul_le_mul_of_nonneg_right (hv_le _) (K.uAlpha_pos hαpos y _).le) le_rfl
    have := mul_le_mul (mul_le_mul_of_nonneg_left (hDv_rpow_le hi1 y hy) (K.envG_pos y).le) h1 (abs_nonneg _)
      (mul_nonneg (K.envG_pos y).le (le_trans zero_le_one (le_max_left _ _)))
    dsimp; linarith
  -- Step A: `I₁(i) → -∫_F log v dτ`
  have hI1_lim : Tendsto I1 l
      (nhds (-(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (v z)) x.1 ∂K.tau))) := by
    have hlogv_int : IntegrableOn (fun y : E n => K.envG y * Real.log (v (K.proj y))) (K.fiber F) := by
      set Bv : ℝ := max |Real.log ε| |Real.log (ε + bMax)|
      refine (K.integrable_envG.mul_const Bv).integrableOn.mono'
        (K.measurable_envG.mul (Real.measurable_log.comp (hv_meas.comp K.measurable_proj))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.envG_pos y).le]
      refine mul_le_mul_of_nonneg_left ?_ (K.envG_pos y).le
      have hlo := Real.log_le_log hε (hv_ge (K.proj y))
      have hhi := Real.log_le_log (hv_pos _) (hv_le (K.proj y))
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlo),
        le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))⟩
    have hlogv_eq : ∫ y in K.fiber F, K.envG y * Real.log (v (K.proj y)) =
        ∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (v z)) x.1 ∂K.tau :=
      K.setIntegral_fiber_envG_mul_eq_tau F (Real.measurable_log.comp hv_meas)
    rcases K.face_log_Dv_sq_bound F hv_meas hε hv_ge hv_le with ⟨C_L, hCL_nn, hLsq⟩
    have hrem_lim : Tendsto (fun i =>
        Real.exp (max (Real.log M_D) 0) / (2 * α i) * (C_L * (1 + (Real.log (α i)) ^ 2))) l (nhds 0) := by
      have h1 : Tendsto (fun a : ℝ => (1 + (Real.log a) ^ 2) / a) atTop (nhds 0) := by
        have hinv : Tendsto (fun a : ℝ => (1 : ℝ) / a) atTop (nhds 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
        have hlog2 : Tendsto (fun a : ℝ => (Real.log a) ^ 2 / a) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
        simpa [add_div] using hinv.add hlog2
      have h2 := (h1.const_mul (Real.exp (max (Real.log M_D) 0) * C_L / 2)).comp hα_top
      have heq : (fun i => Real.exp (max (Real.log M_D) 0) * C_L / 2 * ((1 + (Real.log (α i)) ^ 2) / α i)) =
          fun i => Real.exp (max (Real.log M_D) 0) / (2 * α i) * (C_L * (1 + (Real.log (α i)) ^ 2)) := by
        ext i; ring
      rw [← heq]; simpa [Function.comp_def] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hrem_lim) ?_ ?_
    · filter_upwards [hα_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
      have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi
      rw [← hlogv_eq, ← integral_neg]
      refine setIntegral_mono_on hlogv_int.neg (hint_I1_fn hi) (K.fiber_measurable F) fun y _ => ?_
      have hDv : 0 < K.DAlpha (α i) y / v (K.proj y) := div_pos (K.DAlpha_pos hαpos y) (hv_pos _)
      have ht := (exp_sub_one_sub_le (Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i)).1
      have hrpow : Real.exp (Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i) =
          (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) := by
        rw [Real.rpow_def_of_pos hDv, div_eq_mul_inv, one_div]
      rw [hrpow] at ht
      have hmul := mul_le_mul_of_nonneg_left ht hαpos.le
      have hsimp : α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1 -
          Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i) =
          α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) -
            Real.log (K.DAlpha (α i) y) + Real.log (v (K.proj y)) := by
        rw [Real.log_div (K.DAlpha_pos hαpos y).ne' (hv_pos _).ne']
        field_simp [hαpos.ne']; ring
      rw [hsimp] at hmul
      have := mul_le_mul_of_nonneg_left hmul (K.envG_pos y).le
      linarith
    · filter_upwards [hα_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
      have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi
      rcases hLsq hi with ⟨hint_Lsq, hLsq_le⟩
      have hpt : ∀ y ∈ K.fiber F,
          K.envG y * (α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) -
            Real.log (K.DAlpha (α i) y)) ≤
          -(K.envG y * Real.log (v (K.proj y))) +
            Real.exp (max (Real.log M_D) 0) / (2 * α i) *
              (K.envG y * (Real.log (K.DAlpha (α i) y / v (K.proj y))) ^ 2) := by
        intro y hy
        have hDv : 0 < K.DAlpha (α i) y / v (K.proj y) := div_pos (K.DAlpha_pos hαpos y) (hv_pos _)
        have ht := (exp_sub_one_sub_le (Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i)).2
        have hrpow : Real.exp (Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i) =
            (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) := by
          rw [Real.rpow_def_of_pos hDv, div_eq_mul_inv, one_div]
        rw [hrpow] at ht
        have hexp_le : Real.exp (max (Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i) 0) ≤
            Real.exp (max (Real.log M_D) 0) := by
          apply Real.exp_le_exp.mpr
          refine max_le ?_ (le_max_right _ _)
          have hlog_le : Real.log (K.DAlpha (α i) y / v (K.proj y)) ≤ Real.log M_D :=
            Real.log_le_log hDv (hDv_le hi y hy)
          by_cases hpos : 0 ≤ Real.log M_D
          · exact le_trans (div_le_of_le_mul₀ hαpos.le hpos (by nlinarith)) (le_max_left _ _)
          · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hαpos.le) (le_max_right _ _)
        have h1 : α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) -
            Real.log (K.DAlpha (α i) y) + Real.log (v (K.proj y)) ≤
            Real.exp (max (Real.log M_D) 0) / (2 * α i) *
              (Real.log (K.DAlpha (α i) y / v (K.proj y))) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left ht hαpos.le
          have hsimp : α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1 -
              Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i) =
              α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) -
                Real.log (K.DAlpha (α i) y) + Real.log (v (K.proj y)) := by
            rw [Real.log_div (K.DAlpha_pos hαpos y).ne' (hv_pos _).ne']
            field_simp [hαpos.ne']; ring
          rw [hsimp] at hmul
          calc _ ≤ α i * ((1 / 2) * (Real.log (K.DAlpha (α i) y / v (K.proj y)) / α i) ^ 2 *
                  Real.exp (max (Real.log M_D) 0)) := le_trans hmul (by gcongr)
            _ = _ := by field_simp [hαpos.ne']
        have hmul := mul_le_mul_of_nonneg_left h1 (K.envG_pos y).le
        linarith
      have hneg_logv : IntegrableOn (fun y : E n => -(K.envG y * Real.log (v (K.proj y)))) (K.fiber F) :=
        hlogv_int.neg
      calc I1 i
          ≤ ∫ y in K.fiber F, (-(K.envG y * Real.log (v (K.proj y))) +
              Real.exp (max (Real.log M_D) 0) / (2 * α i) *
                (K.envG y * (Real.log (K.DAlpha (α i) y / v (K.proj y))) ^ 2)) :=
            setIntegral_mono_on (hint_I1_fn hi) (hneg_logv.add (hint_Lsq.const_mul _))
              (K.fiber_measurable F) hpt
        _ = -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (v z)) x.1 ∂K.tau) +
              Real.exp (max (Real.log M_D) 0) / (2 * α i) *
                ∫ y in K.fiber F, K.envG y * (Real.log (K.DAlpha (α i) y / v (K.proj y))) ^ 2 := by
            rw [integral_add hneg_logv (hint_Lsq.const_mul _), integral_neg, hlogv_eq, integral_const_mul]
        _ ≤ -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (v z)) x.1 ∂K.tau) +
              Real.exp (max (Real.log M_D) 0) / (2 * α i) * (C_L * (1 + (Real.log (α i)) ^ 2)) := by
            gcongr
  -- Step B: `|I₂(i) - I₂t(i)| → 0`
  have hI2_diff : Tendsto (fun i => |I2 i - I2t i|) l (nhds 0) := by
    set K0 : ℝ := 1 + max 1 M_D
    have hK0_pos : 0 < K0 := by positivity
    have hfac_bd : ∀ {a : ℝ}, 1 ≤ a → ∀ y ∈ K.fiber F,
        |(K.DAlpha a y / v (K.proj y)) ^ (1 / a) - 1| ≤ K0 := by
      intro a ha y hy
      have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
      have hDv : 0 < K.DAlpha a y / v (K.proj y) := div_pos (K.DAlpha_pos ha_pos y) (hv_pos _)
      have hrp := hDv_rpow_le ha y hy
      rw [abs_le]
      exact ⟨by linarith [Real.rpow_nonneg hDv.le (1 / a), le_max_left (1 : ℝ) M_D], by linarith⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    by_cases hflat : K.isFlat F
    · have hlo_lim := tendsto_rpow_inv_one (p := (K.faceDim F : ℝ) / 2)
        (c := K.faceWeight F / (ε + bMax)) (by have := K.faceWeight_pos F; positivity)
      have hhi_lim := tendsto_rpow_inv_one (p := (K.faceDim F : ℝ) / 2)
        (c := K.faceWeight F / ε) (by have := K.faceWeight_pos F; positivity)
      set η : ℝ := δ / (2 * ((ε + bMax) * C_F + K.envJ + 1))
      have hη_pos : 0 < η := by have := K.envJ_pos; positivity
      filter_upwards [hα_top.eventually (eventually_ge_atTop (max 1 α₀)),
        (hlo_lim.comp hα_top).eventually (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)),
        (hhi_lim.comp hα_top).eventually (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η))]
        with i hi hlo hhi
      have hi1 : 1 ≤ α i := le_trans (le_max_left _ _) hi
      have hi0 : α₀ ≤ α i := le_trans (le_max_right _ _) hi
      have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi1
      have hI2_int := hint_I2_fn hi1 hi0
      have hI2t_int := hint_I2t_fn hi0
      rw [Real.dist_eq, sub_zero, abs_abs]
      have hdiff_eq : I2 i - I2t i = ∫ y in K.fiber F,
          K.envG y * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) *
            (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1) := by
        dsimp only [I2, I2t]
        rw [← integral_sub hI2_int hI2t_int]
        refine setIntegral_congr_fun (K.fiber_measurable F) fun y _ => by ring
      rw [hdiff_eq]
      have hdom_η := (((hu_int hi0).const_mul (ε + bMax)).add K.integrable_envG.integrableOn).const_mul η
      have habs_int : IntegrableOn (fun y : E n =>
          |K.envG y * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) *
            (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1)|) (K.fiber F) :=
        (hI2_int.sub hI2t_int).norm.congr (Filter.Eventually.of_forall fun y => by
          simp only [Real.norm_eq_abs, Pi.sub_apply]; congr 1; ring)
      calc |∫ y in K.fiber F, _|
          ≤ ∫ y in K.fiber F, |_| := abs_integral_le_integral_abs
        _ ≤ ∫ y in K.fiber F, η * ((ε + bMax) * (K.envG y * K.uAlpha (α i) y (μs i)) + K.envG y) := by
            refine setIntegral_mono_on habs_int hdom_η (K.fiber_measurable F) fun y hy => ?_
            have hdim : K.dimAt y = K.faceDim F := by
              unfold dimAt; rw [K.faceOf_eq_of_mem (show K.proj y ∈ K.face F from hy)]
            have hh : K.hFun y = K.faceWeight F := K.hFun_eq_faceWeight_of_flat hflat hy
            have hD_eq : K.DAlpha (α i) y = (2 * Real.pi / α i) ^ ((K.faceDim F : ℝ) / 2) * K.faceWeight F := by
              unfold DAlpha; rw [hdim, hh]
            have hDv_lo : (2 * Real.pi / α i) ^ ((K.faceDim F : ℝ) / 2) * (K.faceWeight F / (ε + bMax)) ≤
                K.DAlpha (α i) y / v (K.proj y) := by
              rw [hD_eq, ← mul_div_assoc]
              exact div_le_div_of_nonneg_left (by have := K.faceWeight_pos F; positivity) (hv_pos _) (hv_le _)
            have hDv_hi : K.DAlpha (α i) y / v (K.proj y) ≤
                (2 * Real.pi / α i) ^ ((K.faceDim F : ℝ) / 2) * (K.faceWeight F / ε) := by
              rw [hD_eq, ← mul_div_assoc]
              exact div_le_div_of_nonneg_left (by have := K.faceWeight_pos F; positivity) hε (hv_ge _)
            have hrp_lo := Real.rpow_le_rpow (by have := K.faceWeight_pos F; positivity) hDv_lo (by positivity : 0 ≤ 1 / α i)
            have hrp_hi := Real.rpow_le_rpow (div_pos (K.DAlpha_pos hαpos y) (hv_pos _)).le hDv_hi (by positivity : 0 ≤ 1 / α i)
            have hlo' : 1 - η < ((2 * Real.pi / α i) ^ ((K.faceDim F : ℝ) / 2) * (K.faceWeight F / (ε + bMax))) ^ (1 / α i) := hlo.1
            have hhi' : ((2 * Real.pi / α i) ^ ((K.faceDim F : ℝ) / 2) * (K.faceWeight F / ε)) ^ (1 / α i) < 1 + η := hhi.2
            have hfac_η : |(K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1| ≤ η := by
              rw [abs_le]; exact ⟨by linarith, by linarith⟩
            have h1 : |v (K.proj y) * K.uAlpha (α i) y (μs i) - 1| ≤ (ε + bMax) * K.uAlpha (α i) y (μs i) + 1 := by
              calc _ ≤ |v (K.proj y) * K.uAlpha (α i) y (μs i)| + |1| := abs_sub _ _
                _ = v (K.proj y) * K.uAlpha (α i) y (μs i) + 1 := by
                    rw [abs_of_nonneg (mul_nonneg (hv_pos _).le (K.uAlpha_pos hαpos y _).le), abs_one]
                _ ≤ (ε + bMax) * K.uAlpha (α i) y (μs i) + 1 :=
                    add_le_add (mul_le_mul_of_nonneg_right (hv_le _) (K.uAlpha_pos hαpos y _).le) le_rfl
            rw [abs_mul, abs_mul, abs_of_nonneg (K.envG_pos y).le]
            have := mul_le_mul (mul_le_mul_of_nonneg_left hfac_η (K.envG_pos y).le) h1 (abs_nonneg _)
              (mul_nonneg (K.envG_pos y).le hη_pos.le)
            linarith
        _ = η * ((ε + bMax) * (∫ y in K.fiber F, K.envG y * K.uAlpha (α i) y (μs i)) +
              ∫ y in K.fiber F, K.envG y) := by
            rw [integral_const_mul, integral_add ((hu_int hi0).const_mul _) K.integrable_envG.integrableOn,
                integral_const_mul]
        _ ≤ η * ((ε + bMax) * C_F + K.envJ) := by
            gcongr
            · exact hmass (α i) hi0 (μs i)
            · exact setIntegral_le_integral K.integrable_envG (Filter.Eventually.of_forall fun y => (K.envG_pos y).le)
        _ < δ := by
            dsimp only [η]
            have hJ := K.envJ_pos
            have hden : 0 < (ε + bMax) * C_F + K.envJ + 1 := by positivity
            calc δ / (2 * ((ε + bMax) * C_F + K.envJ + 1)) * ((ε + bMax) * C_F + K.envJ)
                ≤ δ / (2 * ((ε + bMax) * C_F + K.envJ + 1)) * ((ε + bMax) * C_F + K.envJ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = δ / 2 := by field_simp [hden.ne']
              _ < δ := by linarith
    · cases K with
      | polytope P => exact absurd (by trivial) hflat
      | ball A hA hn2 =>
        cases F with
        | false => exact absurd rfl hflat
        | true =>
          set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
          rcases sphere_tail_bound hn2 hA with ⟨M_sph, hMsph_pos, α_s, hαs_pos, htail_bd⟩
          have htail_g : Tendsto (fun R : ℝ => ∫ y in {y : E n | R < ‖y‖}, (ValidSet.ball A hA hn2).envG y)
              atTop (nhds 0) := by
            have heq : ∀ R : ℝ, (∫ y in {y : E n | R < ‖y‖}, (ValidSet.ball A hA hn2).envG y) =
                ∫ y : E n, {y : E n | R < ‖y‖}.indicator (ValidSet.ball A hA hn2).envG y := fun R =>
              (integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet).symm
            simp_rw [heq]
            simpa using tendsto_integral_filter_of_dominated_convergence
              (F := fun R y => {y : E n | R < ‖y‖}.indicator (ValidSet.ball A hA hn2).envG y)
              (f := fun _ => (0 : ℝ)) (bound := (ValidSet.ball A hA hn2).envG) (l := atTop)
              (Filter.Eventually.of_forall fun R =>
                ((ValidSet.ball A hA hn2).measurable_envG.indicator
                  (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun y => by
                by_cases hy : R < ‖y‖
                · rw [indicator_of_mem (show y ∈ {y : E n | R < ‖y‖} from hy),
                      Real.norm_of_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le]
                · rw [indicator_of_notMem (show y ∉ {y : E n | R < ‖y‖} from hy), norm_zero]
                  exact ((ValidSet.ball A hA hn2).envG_pos y).le)
              (ValidSet.ball A hA hn2).integrable_envG
              (Filter.Eventually.of_forall fun y => by
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [eventually_ge_atTop ‖y‖] with R hR
                rw [indicator_of_notMem (show y ∉ {z : E n | R < ‖z‖} from not_lt.mpr hR)])
          have hR_ex := (htail_g.eventually (gt_mem_nhds (by positivity :
            (0 : ℝ) < δ / (2 * (K0 * ((ε + bMax) * M_sph + 1)))))).and (eventually_ge_atTop A)
          rcases hR_ex.exists with ⟨R, hR_tail, hRA⟩
          have hRpos : 0 < R := lt_of_lt_of_le hA hRA
          set c_lo : ℝ := (ValidSet.ball A hA hn2).faceWeight true * (A / R) ^ p / (ε + bMax)
          set c_hi : ℝ := (ValidSet.ball A hA hn2).faceWeight true / ε
          have hclo_pos : 0 < c_lo := by have := (ValidSet.ball A hA hn2).faceWeight_pos true; positivity
          have hchi_pos : 0 < c_hi := by have := (ValidSet.ball A hA hn2).faceWeight_pos true; positivity
          set η : ℝ := δ / (4 * ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ + 1))
          have hη_pos : 0 < η := by have := (ValidSet.ball A hA hn2).envJ_pos; positivity
          filter_upwards [hα_top.eventually (eventually_ge_atTop (max (max 1 α₀) α_s)),
            ((tendsto_rpow_inv_one (p := p) hclo_pos).comp hα_top).eventually
              (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)),
            ((tendsto_rpow_inv_one (p := p) hchi_pos).comp hα_top).eventually
              (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η))]
            with i hi hlo hhi
          have hi1 : 1 ≤ α i := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hi)
          have hi0 : α₀ ≤ α i := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hi)
          have his : α_s ≤ α i := le_trans (le_max_right _ _) hi
          have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi1
          have hI2_int := hint_I2_fn hi1 hi0
          have hI2t_int := hint_I2t_fn hi0
          rw [Real.dist_eq, sub_zero, abs_abs]
          have hdiff_eq : I2 i - I2t i = ∫ y in (ValidSet.ball A hA hn2).fiber true,
              (ValidSet.ball A hA hn2).envG y *
                (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
                (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1) := by
            dsimp only [I2, I2t]
            rw [← integral_sub hI2_int hI2t_int]
            refine setIntegral_congr_fun ((ValidSet.ball A hA hn2).fiber_measurable true) fun y _ => by ring
          rw [hdiff_eq]
          let S_in : Set (E n) := {y : E n | A ≤ ‖y‖} ∩ {y : E n | ‖y‖ ≤ R}
          let S_out : Set (E n) := {y : E n | R < ‖y‖}
          have hS_in_m : MeasurableSet S_in :=
            (isClosed_le continuous_const continuous_norm).measurableSet.inter
              (isClosed_le continuous_norm continuous_const).measurableSet
          have hS_out_m : MeasurableSet S_out := (isOpen_lt continuous_const continuous_norm).measurableSet
          have hdisj : Disjoint S_in S_out := by
            rw [Set.disjoint_left]; intro y hy1 hy2; exact not_lt.mpr hy1.2 (show R < ‖y‖ from hy2)
          have hunion : S_in ∪ S_out = (ValidSet.ball A hA hn2).fiber true := by
            rw [ValidSet.fiber_ball_sphere hA hn2]
            ext y; simp only [S_in, S_out, mem_union, mem_inter_iff, mem_ofPred_eq]
            constructor
            · rintro (⟨h1, _⟩ | h2); exact h1; exact le_trans hRA h2.le
            · intro h1; by_cases hR : ‖y‖ ≤ R; exact Or.inl ⟨h1, hR⟩; exact Or.inr (not_le.mp hR)
          have hint_abs : IntegrableOn (fun y : E n =>
              |(ValidSet.ball A hA hn2).envG y *
                (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
                (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1)|)
              ((ValidSet.ball A hA hn2).fiber true) :=
            (hI2_int.sub hI2t_int).norm.congr (Filter.Eventually.of_forall fun y => by
              simp only [Real.norm_eq_abs, Pi.sub_apply]; congr 1; ring)
          have hsplit : ∫ y in (ValidSet.ball A hA hn2).fiber true,
              |(ValidSet.ball A hA hn2).envG y *
                (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
                (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1)| =
              (∫ y in S_in, |(ValidSet.ball A hA hn2).envG y *
                (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
                (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1)|) +
              (∫ y in S_out, |(ValidSet.ball A hA hn2).envG y *
                (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
                (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1)|) := by
            rw [← hunion]
            exact setIntegral_union hdisj hS_out_m
              (hint_abs.mono_set (by rw [← hunion]; exact subset_union_left))
              (hint_abs.mono_set (by rw [← hunion]; exact subset_union_right))
          have hin_le : ∫ y in S_in, |(ValidSet.ball A hA hn2).envG y *
              (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
              (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1)| ≤
              η * ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ) := by
            have hdom_in : IntegrableOn (fun y : E n =>
                η * ((ε + bMax) * ((ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) +
                  (ValidSet.ball A hA hn2).envG y)) S_in :=
              ((((hu_int hi0).mono_set (by rw [← hunion]; exact subset_union_left)).const_mul (ε + bMax)).add
                (ValidSet.ball A hA hn2).integrable_envG.integrableOn).const_mul η
            calc _ ≤ ∫ y in S_in, η * ((ε + bMax) * ((ValidSet.ball A hA hn2).envG y *
                    (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) + (ValidSet.ball A hA hn2).envG y) := by
                  refine setIntegral_mono_on (hint_abs.mono_set (by rw [← hunion]; exact subset_union_left))
                    hdom_in hS_in_m fun y hy => ?_
                  have hyA : A ≤ ‖y‖ := hy.1
                  have hyR : ‖y‖ ≤ R := hy.2
                  have hypos : 0 < ‖y‖ := lt_of_lt_of_le hA hyA
                  have hyF : y ∈ (ValidSet.ball A hA hn2).fiber true := by
                    rw [ValidSet.fiber_ball_sphere hA hn2]; exact hyA
                  have hdim : (ValidSet.ball A hA hn2).dimAt y = n - 1 := by
                    unfold dimAt
                    rw [(ValidSet.ball A hA hn2).faceOf_eq_of_mem (F := true) (by simpa [ValidSet.fiber] using hyF)]; rfl
                  have hh : (ValidSet.ball A hA hn2).hFun y =
                      (ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p := by
                    simp only [ValidSet.hFun, ValidSet.faceWeight, if_neg (not_lt.mpr hyA), p]
                  have hD_eq : (ValidSet.ball A hA hn2).DAlpha (α i) y =
                      (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p) := by
                    unfold DAlpha; rw [hdim, hh, show ((n - 1 : ℕ) : ℝ) / 2 = p from rfl]
                  have hAr_lo : (A / R) ^ p ≤ (A / ‖y‖) ^ p :=
                    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hA.le hypos hyR) (by positivity)
                  have hAr_hi : (A / ‖y‖) ^ p ≤ 1 := by
                    calc (A / ‖y‖) ^ p ≤ 1 ^ p := Real.rpow_le_rpow (by positivity) ((div_le_one hypos).mpr hyA) (by positivity)
                      _ = 1 := Real.one_rpow p
                  have hDv_lo : (2 * Real.pi / α i) ^ p * c_lo ≤
                      (ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y) := by
                    rw [hD_eq]; dsimp only [c_lo]
                    have hw := (ValidSet.ball A hA hn2).faceWeight_pos true
                    have h1 : (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / R) ^ p) ≤
                        (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p) := by gcongr
                    calc (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / R) ^ p / (ε + bMax))
                        = (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / R) ^ p) / (ε + bMax) := by ring
                      _ ≤ (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p) /
                            v ((ValidSet.ball A hA hn2).proj y) :=
                          div_le_div₀ (by positivity) h1 (hv_pos _) (hv_le _)
                  have hDv_hi : (ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y) ≤
                      (2 * Real.pi / α i) ^ p * c_hi := by
                    rw [hD_eq]; dsimp only [c_hi]
                    have hw := (ValidSet.ball A hA hn2).faceWeight_pos true
                    have h1 : (2 * Real.pi / α i) ^ p * ((ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p) ≤
                        (2 * Real.pi / α i) ^ p * (ValidSet.ball A hA hn2).faceWeight true := by
                      have : (ValidSet.ball A hA hn2).faceWeight true * (A / ‖y‖) ^ p ≤
                          (ValidSet.ball A hA hn2).faceWeight true * 1 := by gcongr
                      nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi / α i) p]
                    calc _ ≤ (2 * Real.pi / α i) ^ p * (ValidSet.ball A hA hn2).faceWeight true / ε :=
                          div_le_div₀ (by positivity) h1 hε (hv_ge _)
                      _ = _ := by ring
                  have hrp_lo := Real.rpow_le_rpow (by positivity) hDv_lo (by positivity : 0 ≤ 1 / α i)
                  have hrp_hi := Real.rpow_le_rpow (div_pos ((ValidSet.ball A hA hn2).DAlpha_pos hαpos y) (hv_pos _)).le
                    hDv_hi (by positivity : 0 ≤ 1 / α i)
                  have hlo' : 1 - η < ((2 * Real.pi / α i) ^ p * c_lo) ^ (1 / α i) := hlo.1
                  have hhi' : ((2 * Real.pi / α i) ^ p * c_hi) ^ (1 / α i) < 1 + η := hhi.2
                  have hfac_η : |((ValidSet.ball A hA hn2).DAlpha (α i) y /
                      v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1| ≤ η := by
                    rw [abs_le]; exact ⟨by linarith, by linarith⟩
                  have h1 : |v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1| ≤
                      (ε + bMax) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) + 1 := by
                    calc _ ≤ |v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)| + |1| := abs_sub _ _
                      _ = v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) + 1 := by
                          rw [abs_of_nonneg (mul_nonneg (hv_pos _).le ((ValidSet.ball A hA hn2).uAlpha_pos hαpos y _).le), abs_one]
                      _ ≤ (ε + bMax) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) + 1 :=
                          add_le_add (mul_le_mul_of_nonneg_right (hv_le _) ((ValidSet.ball A hA hn2).uAlpha_pos hαpos y _).le) le_rfl
                  rw [abs_mul, abs_mul, abs_of_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le]
                  have := mul_le_mul (mul_le_mul_of_nonneg_left hfac_η ((ValidSet.ball A hA hn2).envG_pos y).le) h1 (abs_nonneg _)
                    (mul_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le hη_pos.le)
                  linarith
              _ = η * ((ε + bMax) * (∫ y in S_in, (ValidSet.ball A hA hn2).envG y *
                    (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) +
                    ∫ y in S_in, (ValidSet.ball A hA hn2).envG y) := by
                  rw [integral_const_mul, integral_add (((hu_int hi0).mono_set (by rw [← hunion]; exact subset_union_left)).const_mul _)
                    (ValidSet.ball A hA hn2).integrable_envG.integrableOn, integral_const_mul]
              _ ≤ η * ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ) := by
                  gcongr
                  · calc ∫ y in S_in, (ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)
                        ≤ ∫ y in (ValidSet.ball A hA hn2).fiber true,
                            (ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) :=
                          setIntegral_mono_set (hu_int hi0)
                            (Filter.Eventually.of_forall fun y =>
                              mul_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le ((ValidSet.ball A hA hn2).uAlpha_pos hαpos y _).le)
                            (Filter.Eventually.of_forall fun y hy => by rw [← hunion]; exact Or.inl hy)
                      _ ≤ C_F := hmass (α i) hi0 (μs i)
                  · exact setIntegral_le_integral (ValidSet.ball A hA hn2).integrable_envG
                      (Filter.Eventually.of_forall fun y => ((ValidSet.ball A hA hn2).envG_pos y).le)
          have hout_le : ∫ y in S_out, |(ValidSet.ball A hA hn2).envG y *
              (((ValidSet.ball A hA hn2).DAlpha (α i) y / v ((ValidSet.ball A hA hn2).proj y)) ^ (1 / α i) - 1) *
              (v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1)| ≤
              K0 * ((ε + bMax) * M_sph + 1) * ∫ y in S_out, (ValidSet.ball A hA hn2).envG y := by
            have hdom_out : IntegrableOn (fun y : E n =>
                K0 * ((ε + bMax) * ((ValidSet.ball A hA hn2).envG y * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) +
                  (ValidSet.ball A hA hn2).envG y)) S_out :=
              ((((hu_int hi0).mono_set (by rw [← hunion]; exact subset_union_right)).const_mul (ε + bMax)).add
                (ValidSet.ball A hA hn2).integrable_envG.integrableOn).const_mul K0
            calc _ ≤ ∫ y in S_out, K0 * ((ε + bMax) * ((ValidSet.ball A hA hn2).envG y *
                    (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) + (ValidSet.ball A hA hn2).envG y) := by
                  refine setIntegral_mono_on (hint_abs.mono_set (by rw [← hunion]; exact subset_union_right))
                    hdom_out hS_out_m fun y hy => ?_
                  have hyF : y ∈ (ValidSet.ball A hA hn2).fiber true := by
                    rw [← hunion]; exact Or.inr hy
                  have hfac := hfac_bd hi1 y hyF
                  have h1 : |v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) - 1| ≤
                      (ε + bMax) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) + 1 := by
                    calc _ ≤ |v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)| + |1| := abs_sub _ _
                      _ = v ((ValidSet.ball A hA hn2).proj y) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) + 1 := by
                          rw [abs_of_nonneg (mul_nonneg (hv_pos _).le ((ValidSet.ball A hA hn2).uAlpha_pos hαpos y _).le), abs_one]
                      _ ≤ (ε + bMax) * (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i) + 1 :=
                          add_le_add (mul_le_mul_of_nonneg_right (hv_le _) ((ValidSet.ball A hA hn2).uAlpha_pos hαpos y _).le) le_rfl
                  rw [abs_mul, abs_mul, abs_of_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le]
                  have := mul_le_mul (mul_le_mul_of_nonneg_left hfac ((ValidSet.ball A hA hn2).envG_pos y).le) h1 (abs_nonneg _)
                    (mul_nonneg ((ValidSet.ball A hA hn2).envG_pos y).le hK0_pos.le)
                  linarith
              _ = K0 * ((ε + bMax) * (∫ y in S_out, (ValidSet.ball A hA hn2).envG y *
                    (ValidSet.ball A hA hn2).uAlpha (α i) y (μs i)) +
                    ∫ y in S_out, (ValidSet.ball A hA hn2).envG y) := by
                  rw [integral_const_mul, integral_add (((hu_int hi0).mono_set (by rw [← hunion]; exact subset_union_right)).const_mul _)
                    (ValidSet.ball A hA hn2).integrable_envG.integrableOn, integral_const_mul]
              _ ≤ K0 * ((ε + bMax) * (M_sph * ∫ y in S_out, (ValidSet.ball A hA hn2).envG y) +
                    ∫ y in S_out, (ValidSet.ball A hA hn2).envG y) := by
                  gcongr; exact htail_bd (α i) his (μs i) R hRA
              _ = K0 * ((ε + bMax) * M_sph + 1) * ∫ y in S_out, (ValidSet.ball A hA hn2).envG y := by ring
          have hin_lt : η * ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ) < δ / 2 := by
            dsimp only [η]
            have hJ := (ValidSet.ball A hA hn2).envJ_pos
            have hden : 0 < (ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ + 1 := by positivity
            calc δ / (4 * ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ + 1)) *
                    ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ)
                ≤ δ / (4 * ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ + 1)) *
                    ((ε + bMax) * C_F + (ValidSet.ball A hA hn2).envJ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = δ / 4 := by field_simp [hden.ne']
              _ < δ / 2 := by linarith
          have hout_lt : K0 * ((ε + bMax) * M_sph + 1) * ∫ y in S_out, (ValidSet.ball A hA hn2).envG y < δ / 2 := by
            have hfac_pos : 0 < K0 * ((ε + bMax) * M_sph + 1) := by positivity
            have h1 := mul_lt_mul_of_pos_left hR_tail hfac_pos
            have h2 : K0 * ((ε + bMax) * M_sph + 1) * (δ / (2 * (K0 * ((ε + bMax) * M_sph + 1)))) = δ / 2 := by
              field_simp [hfac_pos.ne']
            linarith
          calc |∫ y in (ValidSet.ball A hA hn2).fiber true, _|
              ≤ ∫ y in (ValidSet.ball A hA hn2).fiber true, |_| := abs_integral_le_integral_abs
            _ = _ + _ := hsplit
            _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hin_le hin_lt) (lt_of_le_of_lt hout_le hout_lt)
            _ = δ := by ring
  -- Step C: Combine Step A, Step B, and Lemma 1(1)–(2)!
  have hψ_cont : ContinuousOn (fun z : E n => χ z * b (K.projSub z)) (K.face F) :=
    hχ_cont.mul (hb_cont.comp K.continuous_projSub).continuousOn
  have hψ_nn : ∀ z : E n, 0 ≤ χ z * b (K.projSub z) :=
    fun z => mul_nonneg (hχ_range z).1 (hb_pos (K.projSub z)).le
  have hψ_zero : ∀ z ∉ Cχ, χ z * b (K.projSub z) = 0 :=
    fun z hz => by rw [hχ_zero z hz, zero_mul]
  have hweak := K.kernel_weak_upper_bound F hα_top hconv hψ_cont hψ_nn hCχ_comp hCχ_sub hψ_zero
  intro δ hδ
  have hI1_ev := hI1_lim.eventually (gt_mem_nhds (by linarith :
    -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (v z)) x.1 ∂K.tau) <
    -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (v z)) x.1 ∂K.tau) + δ / 3))
  have hI2_ev := hI2_diff.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
  have hweak_ev : ∀ᶠ i in l,
      (∫ y in K.fiber F, (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)) <
      (∫ x : K.toSet, (K.face F).indicator (fun z => χ z * b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) + δ / 3 := by
    have hbd_above : IsBoundedUnder (· ≤ ·) l (fun i =>
        ∫ y in K.fiber F, (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)) := by
      refine isBoundedUnder_of_eventually_le (a := bMax * C_F) ?_
      filter_upwards [hα_top.eventually (eventually_ge_atTop (max 1 α₀))] with i hi
      have hi0 : α₀ ≤ α i := le_trans (le_max_right _ _) hi
      have hαpos : 0 < α i := lt_of_lt_of_le hα₀_pos hi0
      have hint_lhs : IntegrableOn (fun y : E n =>
          (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)) (K.fiber F) := by
        refine ((hu_int hi0).const_mul bMax).mono'
          ((((hχ_meas.comp K.measurable_proj).mul (hb_cont.measurable.comp (K.measurable_projSub.comp K.measurable_proj))).mul
            K.measurable_envG).mul (K.measurable_uAlpha (α i) (μs i))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
        have hχb : χ (K.proj y) * b (K.projSub (K.proj y)) ≤ bMax := by
          calc _ ≤ 1 * bMax := mul_le_mul (hχ_range _).2 (hb_le _) (hb_pos _).le zero_le_one
            _ = bMax := one_mul _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn _) (K.envG_pos y).le) (K.uAlpha_pos hαpos y (μs i)).le)]
        have := mul_le_mul_of_nonneg_right hχb (mul_nonneg (K.envG_pos y).le (K.uAlpha_pos hαpos y (μs i)).le)
        linarith
      calc ∫ y in K.fiber F, (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)
          ≤ ∫ y in K.fiber F, bMax * (K.envG y * K.uAlpha (α i) y (μs i)) :=
            setIntegral_mono_on hint_lhs ((hu_int hi0).const_mul bMax) (K.fiber_measurable F) fun y _ => by
              have hχb : χ (K.proj y) * b (K.projSub (K.proj y)) ≤ bMax := by
                calc _ ≤ 1 * bMax := mul_le_mul (hχ_range _).2 (hb_le _) (hb_pos (K.projSub (K.proj y))).le zero_le_one
                  _ = bMax := one_mul _
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hχb (mul_nonneg (K.envG_pos y).le (K.uAlpha_pos hαpos y _).le)
        _ = bMax * ∫ y in K.fiber F, K.envG y * K.uAlpha (α i) y (μs i) := integral_const_mul _ _
        _ ≤ bMax * C_F := by gcongr; exact hmass (α i) hi0 (μs i)
    exact eventually_lt_of_limsup_lt (lt_of_le_of_lt hweak (by linarith)) hbd_above
  filter_upwards [hα_top.eventually (eventually_ge_atTop (max 1 α₀)), hI1_ev, hI2_ev, hweak_ev]
    with i hi h1 h2 h3
  have hi1 : 1 ≤ α i := le_trans (le_max_left _ _) hi
  have hi0 : α₀ ≤ α i := le_trans (le_max_right _ _) hi
  have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one hi1
  have htan_int : (∫ y in K.fiber F,
      K.envG y * (α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) -
        Real.log (K.DAlpha (α i) y))) ≤ I1 i + I2 i := by
    dsimp only [I1, I2]
    rw [← integral_add (hint_I1_fn hi1) (hint_I2_fn hi1 hi0)]
    refine setIntegral_mono_on (K.integrable_BAlpha_integrand hαpos (μs i)).integrableOn
      ((hint_I1_fn hi1).add (hint_I2_fn hi1 hi0)) (K.fiber_measurable F) fun y _ => ?_
    have ht := tangent_line_ineq hi1 (K.DAlpha_pos hαpos y) (hv_pos (K.proj y)) (K.uAlpha_pos hαpos y (μs i))
    have hmul := mul_le_mul_of_nonneg_left (show
      α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) - Real.log (K.DAlpha (α i) y) ≤
      (α i * ((K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) - 1) - Real.log (K.DAlpha (α i) y)) +
      (K.DAlpha (α i) y / v (K.proj y)) ^ (1 / α i) * (v (K.proj y) * K.uAlpha (α i) y (μs i) - 1) by linarith)
      (K.envG_pos y).le
    linarith
  have hproj_idem : ∀ y : E n, K.projSub (K.proj y) = K.projSub y := fun y =>
    Subtype.ext (K.proj_eq_self (K.proj_mem y))
  have hI2t_eq : I2t i = ε * (∫ y in K.fiber F, K.envG y * K.uAlpha (α i) y (μs i)) +
      (∫ y in K.fiber F, (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)) -
      (K.tau (Subtype.val ⁻¹' K.face F)).toReal := by
    dsimp only [I2t, v]
    rw [K.tau_face_toReal_eq F]
    have hint_ψu : IntegrableOn (fun y : E n =>
        (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)) (K.fiber F) := by
      refine ((hu_int hi0).const_mul bMax).mono'
        ((((hχ_meas.comp K.measurable_proj).mul (hb_cont.measurable.comp (K.measurable_projSub.comp K.measurable_proj))).mul
          K.measurable_envG).mul (K.measurable_uAlpha (α i) (μs i))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have hχb : χ (K.proj y) * b (K.projSub (K.proj y)) ≤ bMax := by
        calc _ ≤ 1 * bMax := mul_le_mul (hχ_range _).2 (hb_le _) (hb_pos _).le zero_le_one
          _ = bMax := one_mul _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn _) (K.envG_pos y).le) (K.uAlpha_pos hαpos y (μs i)).le)]
      have := mul_le_mul_of_nonneg_right hχb (mul_nonneg (K.envG_pos y).le (K.uAlpha_pos hαpos y (μs i)).le)
      linarith
    have hint_sum : IntegrableOn (fun y : E n =>
        ε * (K.envG y * K.uAlpha (α i) y (μs i)) +
          (χ (K.proj y) * b (K.projSub (K.proj y))) * K.envG y * K.uAlpha (α i) y (μs i)) (K.fiber F) :=
      ((hu_int hi0).const_mul ε).add hint_ψu
    rw [← integral_const_mul, ← integral_add ((hu_int hi0).const_mul ε) hint_ψu,
        ← integral_sub hint_sum K.integrable_envG.integrableOn]
    refine setIntegral_congr_fun (K.fiber_measurable F) fun y _ => by rw [hproj_idem y]; ring
  have hI2t_le : I2t i ≤ ε * C_F +
      (∫ x : K.toSet, (K.face F).indicator (fun z => χ z * b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) +
      δ / 3 - (K.tau (Subtype.val ⁻¹' K.face F)).toReal := by
    rw [hI2t_eq]; nlinarith [hmass (α i) hi0 (μs i)]
  have hI2_le : I2 i ≤ I2t i + δ / 3 := by linarith [(abs_le.mp h2.le).2]
  linarith

/-- Facewise upper bound after sending `χ_j ↑ 1` on `F` and then `ε ↓ 0`. -/
lemma face_upper_bound (F : K.FaceIdx)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ))
    {b : K.toSet → ℝ} (hb_cont : Continuous b) (hb_pos : ∀ x, 0 < b x) :
    ∀ δ > 0, ∀ᶠ i in l,
      (∫ y in K.fiber F,
        K.envG y * (α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) -
          Real.log (K.DAlpha (α i) y))) ≤
      -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) -
        (K.tau (Subtype.val ⁻¹' K.face F)).toReal +
        (∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) + δ := by
  intro δ hδ
  rcases K.kernel_mass_bound F with ⟨C_F, hCF_pos, α₀, hα₀_pos, hmass⟩
  rcases K.exists_compact_exhaustion_face F with ⟨χ, C, hχ_cont, hχ_range, hC_spec, hχ_lim⟩
  rcases isCompact_univ.exists_isMinOn ⟨⟨0, K.zero_mem⟩, trivial⟩ hb_cont.continuousOn with ⟨xmin, _, hmin⟩
  rcases isCompact_univ.exists_isMaxOn ⟨⟨0, K.zero_mem⟩, trivial⟩ hb_cont.continuousOn with ⟨xmax, _, hmax⟩
  set bMin : ℝ := b xmin
  set bMax : ℝ := b xmax
  have hbMin_pos : 0 < bMin := hb_pos xmin
  have hbMax_pos : 0 < bMax := hb_pos xmax
  have hb_ge : ∀ x : K.toSet, bMin ≤ b x := fun x => hmin trivial
  have hb_le : ∀ x : K.toSet, b x ≤ bMax := fun x => hmax trivial
  have hlog_eps_lim : Tendsto (fun ε : ℝ =>
      ∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (ε + b (K.projSub z))) x.1 ∂K.tau)
      (𝓝[>] 0)
      (nhds (∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau)) := by
    set B : ℝ := max |Real.log bMin| |Real.log (1 + bMax)|
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const B) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (((Real.measurable_log.comp (measurable_const.add (hb_cont.measurable.comp K.measurable_projSub))).indicator
        (K.face_measurable F)).comp measurable_subtype_coe).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x.1 ∈ K.face F
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_le]
        have hlo : Real.log bMin ≤ Real.log (ε + b (K.projSub x.1)) :=
          Real.log_le_log hbMin_pos (by linarith [hb_ge (K.projSub x.1), hε.1])
        have hhi : Real.log (ε + b (K.projSub x.1)) ≤ Real.log (1 + bMax) :=
          Real.log_le_log (by linarith [hb_pos (K.projSub x.1), hε.1]) (by linarith [hb_le (K.projSub x.1), hε.2])
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlo),
          le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x.1 ∈ K.face F
      · simp_rw [indicator_of_mem hx]
        have hcont : ContinuousAt (fun ε : ℝ => Real.log (ε + b (K.projSub x.1))) 0 :=
          (Real.continuousAt_log (by simpa using (hb_pos (K.projSub x.1)).ne')).comp
            (continuous_id.add continuous_const).continuousAt
        have h1 := hcont.continuousWithinAt (s := Ioi (0 : ℝ))
        simpa using h1.tendsto
      · simp_rw [indicator_of_notMem hx]; exact tendsto_const_nhds
  have hε_ex := ((hlog_eps_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 6))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (δ / (6 * C_F)) by positivity))).exists
  rcases hε_ex with ⟨ε, hε_log, hε_pos, hε_lt⟩
  have hε_CF : ε * C_F < δ / 6 := by
    have h1 : ε < δ / (6 * C_F) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  have hε_log_diff : -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (ε + b (K.projSub z))) x.1 ∂K.tau) <
      -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) + δ / 6 := by
    rw [Real.dist_eq, abs_lt] at hε_log; linarith
  have hχ_meas : ∀ j, Measurable (χ j) := fun j =>
    measurable_of_continuousOn_compact_support (hχ_cont j) (hC_spec j).1 (hC_spec j).2.1 (hC_spec j).2.2
  have hlog_j_lim : Tendsto (fun j : ℕ =>
      ∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (ε + χ j z * b (K.projSub z))) x.1 ∂K.tau)
      atTop
      (nhds (∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (ε + b (K.projSub z))) x.1 ∂K.tau)) := by
    set B : ℝ := max |Real.log ε| |Real.log (ε + bMax)|
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
    · intro j
      exact (((Real.measurable_log.comp (measurable_const.add ((hχ_meas j).mul
        (hb_cont.measurable.comp K.measurable_projSub)))).indicator (K.face_measurable F)).comp
        measurable_subtype_coe).aestronglyMeasurable
    · intro j
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x.1 ∈ K.face F
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_le]
        have hlo : Real.log ε ≤ Real.log (ε + χ j x.1 * b (K.projSub x.1)) :=
          Real.log_le_log hε_pos (by linarith [mul_nonneg (hχ_range j x.1).1 (hb_pos (K.projSub x.1)).le])
        have hhi : Real.log (ε + χ j x.1 * b (K.projSub x.1)) ≤ Real.log (ε + bMax) :=
          Real.log_le_log (by linarith [mul_nonneg (hχ_range j x.1).1 (hb_pos (K.projSub x.1)).le])
            (by nlinarith [(hχ_range j x.1).2, hb_le (K.projSub x.1), hb_pos (K.projSub x.1)])
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlo),
          le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x.1 ∈ K.face F
      · simp_rw [indicator_of_mem hx]
        have h1 : Tendsto (fun j : ℕ => ε + χ j x.1 * b (K.projSub x.1)) atTop
            (nhds (ε + b (K.projSub x.1))) := by
          simpa using tendsto_const_nhds.add ((hχ_lim x.1 hx).mul_const (b (K.projSub x.1)))
        exact (Real.continuousAt_log (by linarith [hb_pos (K.projSub x.1)])).tendsto.comp h1
      · simp_rw [indicator_of_notMem hx]; exact tendsto_const_nhds
  have hmu_j_lim : Tendsto (fun j : ℕ =>
      ∫ x : K.toSet, (K.face F).indicator (fun z => χ j z * b (K.projSub z)) x.1 ∂(μ : Measure K.toSet))
      atTop
      (nhds (∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => bMax) ?_ (integrable_const bMax) ?_ ?_
    · intro j
      exact ((((hχ_meas j).mul (hb_cont.measurable.comp K.measurable_projSub)).indicator
        (K.face_measurable F)).comp measurable_subtype_coe).aestronglyMeasurable
    · intro j
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x.1 ∈ K.face F
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (hχ_range j x.1).1 (hb_pos (K.projSub x.1)).le)]
        calc χ j x.1 * b (K.projSub x.1) ≤ 1 * bMax :=
              mul_le_mul (hχ_range j x.1).2 (hb_le _) (hb_pos (K.projSub x.1)).le zero_le_one
          _ = bMax := one_mul _
      · rw [indicator_of_notMem hx, norm_zero]; exact hbMax_pos.le
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x.1 ∈ K.face F
      · simp_rw [indicator_of_mem hx]
        simpa using (hχ_lim x.1 hx).mul_const (b (K.projSub x.1))
      · simp_rw [indicator_of_notMem hx]; exact tendsto_const_nhds
  have hj_ex := ((hlog_j_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 6))).and
    (hmu_j_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 6)))).exists
  rcases hj_ex with ⟨j, hj_log, hj_mu⟩
  rw [Real.dist_eq, abs_lt] at hj_log hj_mu
  have hfixed := K.face_upper_bound_fixed_chi F hα_top hconv hb_cont hb_pos
    (hχ_cont j) (hχ_range j) (hC_spec j).1 (hC_spec j).2.1 (hC_spec j).2.2
    hε_pos hCF_pos hα₀_pos hmass (δ / 3) (by positivity)
  filter_upwards [hfixed] with i hi
  linarith

/-- **Step 2 (Facewise variational upper bound, \eqref{eq:dual}):**
If `μ_α ⇒ μ` in `P(K)` along `α → ∞`, then for every continuous `b : K → (0, ∞)` and `δ > 0`,
eventually `B_α(μ_α) ≤ ∫_K b dμ - J - ∫_K log b dτ + δ`. -/
theorem BAlpha_facewise_upper_bound
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ι → ℝ} (hα_top : Tendsto α l atTop)
    {μs : ι → ProbabilityMeasure K.toSet} {μ : ProbabilityMeasure K.toSet}
    (hconv : Tendsto μs l (nhds μ))
    {b : K.toSet → ℝ} (hb_cont : Continuous b) (hb_pos : ∀ x, 0 < b x) :
    ∀ δ > 0, ∀ᶠ i in l,
      K.BAlpha (α i) (μs i) ≤
        (∫ x : K.toSet, b x ∂(μ : Measure K.toSet)) - K.envJ -
          (∫ x : K.toSet, Real.log (b x) ∂K.tau) + δ := by
  intro δ hδ
  have : Nonempty K.FaceIdx := ⟨K.faceOf 0⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card K.FaceIdx : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hall : ∀ F : K.FaceIdx, ∀ᶠ i in l,
      (∫ y in K.fiber F,
        K.envG y * (α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) -
          Real.log (K.DAlpha (α i) y))) ≤
      -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) -
        (K.tau (Subtype.val ⁻¹' K.face F)).toReal +
        (∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) +
        δ / (Fintype.card K.FaceIdx : ℝ) :=
    fun F => K.face_upper_bound F hα_top hconv hb_cont hb_pos (δ / (Fintype.card K.FaceIdx : ℝ)) (by positivity)
  have hfin_ev : ∀ᶠ i in l, ∀ F : K.FaceIdx,
      (∫ y in K.fiber F,
        K.envG y * (α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) -
          Real.log (K.DAlpha (α i) y))) ≤
      -(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) -
        (K.tau (Subtype.val ⁻¹' K.face F)).toReal +
        (∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) +
        δ / (Fintype.card K.FaceIdx : ℝ) :=
    eventually_all.mpr hall
  have hproj_sub : ∀ x : K.toSet, K.projSub x.1 = x := fun x => Subtype.ext (K.proj_eq_self x.2)
  have hsum_log : ∑ F : K.FaceIdx,
      (∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) =
      ∫ x : K.toSet, Real.log (b x) ∂K.tau := by
    have hint_F : ∀ F : K.FaceIdx, Integrable
        (fun x : K.toSet => (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1) K.tau := fun F => by
      have hcont_log : Continuous (fun x : K.toSet => Real.log (b x)) :=
        hb_cont.log (fun x => (hb_pos x).ne')
      have hint_full : Integrable (fun x : K.toSet => Real.log (b x)) K.tau :=
        hcont_log.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have heq : (fun x : K.toSet => (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1) =
          (Subtype.val ⁻¹' K.face F : Set K.toSet).indicator (fun x : K.toSet => Real.log (b x)) := by
        ext x; by_cases hx : x.1 ∈ K.face F <;> simp [hx, hproj_sub x]
      rw [heq]
      exact hint_full.indicator ((K.face_measurable F).preimage measurable_subtype_coe)
    have hint_sum_eq : ∀ s : Finset K.FaceIdx,
        Integrable (fun x : K.toSet => ∑ F ∈ s, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1) K.tau ∧
        ∑ F ∈ s, ∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau =
        ∫ x : K.toSet, (∑ F ∈ s, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1) ∂K.tau := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using integrable_zero _ _ _, by simp⟩
      | @insert a s ha ih =>
        have hsum_int : Integrable (fun x : K.toSet =>
            ∑ F ∈ insert a s, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1) K.tau :=
          ((hint_F a).add ih.1).congr (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
        refine ⟨hsum_int, ?_⟩
        rw [Finset.sum_insert ha, ih.2, ← integral_add (hint_F a) ih.1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
    rw [(hint_sum_eq Finset.univ).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Finset.sum_eq_single (K.faceOf x.1)]
    · rw [indicator_of_mem (K.mem_face_faceOf x.2), hproj_sub x]
    · intro F _ hne
      rw [indicator_of_notMem]; intro hxF; exact hne (K.faceOf_eq_of_mem hxF).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_mu : ∑ F : K.FaceIdx,
      (∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) =
      ∫ x : K.toSet, b x ∂(μ : Measure K.toSet) := by
    have hint_F : ∀ F : K.FaceIdx, Integrable
        (fun x : K.toSet => (K.face F).indicator (fun z => b (K.projSub z)) x.1) (μ : Measure K.toSet) := fun F => by
      have hint_full : Integrable b (μ : Measure K.toSet) :=
        hb_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have heq : (fun x : K.toSet => (K.face F).indicator (fun z => b (K.projSub z)) x.1) =
          (Subtype.val ⁻¹' K.face F : Set K.toSet).indicator b := by
        ext x; by_cases hx : x.1 ∈ K.face F <;> simp [hx, hproj_sub x]
      rw [heq]
      exact hint_full.indicator ((K.face_measurable F).preimage measurable_subtype_coe)
    have hint_sum_eq : ∀ s : Finset K.FaceIdx,
        Integrable (fun x : K.toSet => ∑ F ∈ s, (K.face F).indicator (fun z => b (K.projSub z)) x.1) (μ : Measure K.toSet) ∧
        ∑ F ∈ s, ∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet) =
        ∫ x : K.toSet, (∑ F ∈ s, (K.face F).indicator (fun z => b (K.projSub z)) x.1) ∂(μ : Measure K.toSet) := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨by simpa using integrable_zero _ _ _, by simp⟩
      | @insert a s ha ih =>
        have hsum_int : Integrable (fun x : K.toSet =>
            ∑ F ∈ insert a s, (K.face F).indicator (fun z => b (K.projSub z)) x.1) (μ : Measure K.toSet) :=
          ((hint_F a).add ih.1).congr (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
        refine ⟨hsum_int, ?_⟩
        rw [Finset.sum_insert ha, ih.2, ← integral_add (hint_F a) ih.1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
    rw [(hint_sum_eq Finset.univ).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Finset.sum_eq_single (K.faceOf x.1)]
    · rw [indicator_of_mem (K.mem_face_faceOf x.2), hproj_sub x]
    · intro F _ hne
      rw [indicator_of_notMem]; intro hxF; exact hne (K.faceOf_eq_of_mem hxF).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_tau : ∑ F : K.FaceIdx, (K.tau (Subtype.val ⁻¹' K.face F)).toReal = K.envJ := by
    simp_rw [K.tau_face_toReal_eq]
    rw [← integral_biUnion_finset Finset.univ (fun F _ => K.fiber_measurable F)
      (fun F₁ _ F₂ _ h => K.fiber_pairwiseDisjoint h) (fun F _ => K.integrable_envG.integrableOn)]
    have hunion : (⋃ F ∈ (Finset.univ : Finset K.FaceIdx), K.fiber F) = Set.univ := by
      simpa using K.iUnion_fiber
    rw [hunion, setIntegral_univ]; rfl
  filter_upwards [hα_top.eventually (eventually_gt_atTop (0 : ℝ)), hfin_ev] with i hαpos hF_le
  have hB_sum : K.BAlpha (α i) (μs i) = ∑ F : K.FaceIdx,
      ∫ y in K.fiber F,
        K.envG y * (α i * ((K.DAlpha (α i) y * K.uAlpha (α i) y (μs i)) ^ (1 / α i) - 1) -
          Real.log (K.DAlpha (α i) y)) := by
    rw [K.BAlpha_eq_integral hαpos (μs i),
        ← integral_biUnion_finset Finset.univ (fun F _ => K.fiber_measurable F)
          (fun F₁ _ F₂ _ h => K.fiber_pairwiseDisjoint h)
          (fun F _ => (K.integrable_BAlpha_integrand hαpos (μs i)).integrableOn)]
    have hunion : (⋃ F ∈ (Finset.univ : Finset K.FaceIdx), K.fiber F) = Set.univ := by
      simpa using K.iUnion_fiber
    rw [hunion, setIntegral_univ]
  rw [hB_sum]
  calc ∑ F : K.FaceIdx, _
      ≤ ∑ F : K.FaceIdx,
          (-(∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) -
            (K.tau (Subtype.val ⁻¹' K.face F)).toReal +
            (∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) +
            δ / (Fintype.card K.FaceIdx : ℝ)) :=
        Finset.sum_le_sum fun F _ => hF_le F
    _ = -(∑ F : K.FaceIdx, ∫ x : K.toSet, (K.face F).indicator (fun z => Real.log (b (K.projSub z))) x.1 ∂K.tau) -
          (∑ F : K.FaceIdx, (K.tau (Subtype.val ⁻¹' K.face F)).toReal) +
          (∑ F : K.FaceIdx, ∫ x : K.toSet, (K.face F).indicator (fun z => b (K.projSub z)) x.1 ∂(μ : Measure K.toSet)) +
          ∑ _ : K.FaceIdx, δ / (Fintype.card K.FaceIdx : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    _ = (∫ x : K.toSet, b x ∂(μ : Measure K.toSet)) - K.envJ -
          (∫ x : K.toSet, Real.log (b x) ∂K.tau) + δ := by
        rw [hsum_log, hsum_tau, hsum_mu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ hcard_pos.ne']
        ring

end ValidSet

end InfoTheory.PaperProofs.SibsonLargeOrder
