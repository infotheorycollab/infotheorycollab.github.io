import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Lemma 2 (`lem:convexity`): Strict Convexity of the Configuration-Model Exponent

Formalizes `lem:convexity` from Appendix D (`app:expanders`):
for the natural-logarithm binary entropy `hnat(x) = -x ln x - (1 - x) ln(1 - x)` and
`f_{d1, d2, δ}(α) = hnat(α) + (d1/d2) hnat(y) + d1 y hnat(α/y) - d1 hnat(α)`
with `y(α) = (1 - δ) d2 α`, we prove:
1. Exact first and second derivatives on `(0, γ]`, in particular
   `f''(α) = (1 / α) * ((d1 - 1) / (1 - α) - (1 - δ) d1 / (1 - y(α)))`.
2. `StrictConvexOn ℝ (Set.Icc 0 γ) f` whenever `d1 - 1 > (1 - δ) d1 / (1 - y(γ))`.
3. `Tendsto f (𝓝[>] 0) (𝓝 0)`, `Tendsto f' (𝓝[>] 0) atBot` (when `δ d1 > 1`), and
   `∀ α ∈ (0, γ], f(α) < 0` whenever `f(γ) < 0` and `d1 - 1 > (1 - δ) d1 / (1 - y(γ))`.
-/

noncomputable section

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity

/-- Natural-logarithm binary entropy `h_nat(x) = -x ln x - (1 - x) ln(1 - x)`. -/
def hnat (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Configuration-model exponent `f_{d1, d2, δ}(α)` from eq. (20) (`eq:f-exp`). -/
def fExp (d1 d2 δ α : ℝ) : ℝ :=
  let y := (1 - δ) * d2 * α
  hnat α + (d1 / d2) * hnat y + d1 * y * hnat (α / y) - d1 * hnat α

lemma hnat_zero : hnat 0 = 0 := by
  simp [hnat]

lemma fExp_zero (d1 d2 δ : ℝ) : fExp d1 d2 δ 0 = 0 := by
  simp [fExp, hnat]

lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  simpa using (hasDerivAt_id x).const_sub (1 : ℝ)

lemma hasDerivAt_hnat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt hnat (Real.log (1 - x) - Real.log x) x := by
  unfold hnat
  have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-1 * Real.log x + (-x) * x⁻¹) x :=
    (hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hx0.ne')
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := by
    have hsub := hasDerivAt_one_sub x
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log (sub_pos.mpr hx1).ne').comp x hsub
    exact hsub.mul hlog
  have h3 := h1.sub h2
  convert h3 using 1
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  field_simp [hxne, h1xne]
  ring

lemma hasDerivAt_hnat_deriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => Real.log (1 - t) - Real.log t) (-(1 / (1 - x)) - 1 / x) x := by
  have hsub := hasDerivAt_one_sub x
  have h1 : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log (sub_pos.mpr hx1).ne').comp x hsub
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  convert h1.sub h2 using 1
  ring

/-- On `α > 0`, the ratio `α / y(α) = 1 / ((1 - δ) d2)` is constant, so the third term of
`fExp` is linear in `α`. -/
lemma fExp_eq_linear_form {d1 d2 δ α : ℝ} (hd2 : 0 < d2) (hδ : δ < 1) (hα : 0 < α) :
    fExp d1 d2 δ α =
      (1 - d1) * hnat α + (d1 / d2) * hnat ((1 - δ) * d2 * α) +
        (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * α := by
  dsimp only [fExp]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hdiv : α / ((1 - δ) * d2 * α) = 1 / ((1 - δ) * d2) := by
    field_simp [hα.ne', h1δ.ne', hd2.ne']
  rw [hdiv]
  ring

/-- First derivative of `fExp d1 d2 δ` on `(0, γ]`. -/
def fExpDeriv (d1 d2 δ α : ℝ) : ℝ :=
  (1 - d1) * (Real.log (1 - α) - Real.log α) +
    (1 - δ) * d1 * (Real.log (1 - (1 - δ) * d2 * α) - Real.log ((1 - δ) * d2 * α)) +
    d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))

/-- Exact second derivative formula from Lemma 2 (`lem:convexity`):
`f''(α) = (1 / α) * ((d1 - 1) / (1 - α) - (1 - δ) d1 / (1 - y(α)))`. -/
def fExpDeriv2 (d1 d2 δ α : ℝ) : ℝ :=
  (1 / α) * ((d1 - 1) / (1 - α) - (1 - δ) * d1 / (1 - (1 - δ) * d2 * α))

lemma hasDerivAt_fExp {d1 d2 δ α : ℝ}
    (hd2 : 0 < d2) (hδ : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hy1 : (1 - δ) * d2 * α < 1) :
    HasDerivAt (fExp d1 d2 δ) (fExpDeriv d1 d2 δ α) α := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hy0 : 0 < (1 - δ) * d2 * α := by positivity
  have h_eq : fExp d1 d2 δ =ᶠ[𝓝 α]
      fun t => (1 - d1) * hnat t + (d1 / d2) * hnat ((1 - δ) * d2 * t) +
        (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * t := by
    filter_upwards [eventually_gt_nhds hα0] with t ht
    exact fExp_eq_linear_form hd2 hδ ht
  have h1 : HasDerivAt (fun t => (1 - d1) * hnat t)
      ((1 - d1) * (Real.log (1 - α) - Real.log α)) α :=
    (hasDerivAt_hnat hα0 hα1).const_mul (1 - d1)
  have hlin : HasDerivAt (fun t : ℝ => (1 - δ) * d2 * t) ((1 - δ) * d2) α := by
    simpa using (hasDerivAt_id α).const_mul ((1 - δ) * d2)
  have h2 : HasDerivAt (fun t => (d1 / d2) * hnat ((1 - δ) * d2 * t))
      ((d1 / d2) * ((Real.log (1 - (1 - δ) * d2 * α) - Real.log ((1 - δ) * d2 * α)) *
        ((1 - δ) * d2))) α :=
    ((hasDerivAt_hnat hy0 hy1).comp α hlin).const_mul (d1 / d2)
  have h3 : HasDerivAt (fun t => (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * t)
      (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) α := by
    simpa using (hasDerivAt_id α).const_mul (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2)))
  have hsum : HasDerivAt (fun t => (1 - d1) * hnat t + (d1 / d2) * hnat ((1 - δ) * d2 * t) +
        (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * t) (fExpDeriv d1 d2 δ α) α := by
    convert (h1.add h2).add h3 using 1
    unfold fExpDeriv
    field_simp [hd2.ne']
  exact hsum.congr_of_eventuallyEq h_eq

lemma hasDerivAt_fExpDeriv {d1 d2 δ α : ℝ}
    (hd2 : 0 < d2) (hδ : δ < 1)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hy1 : (1 - δ) * d2 * α < 1) :
    HasDerivAt (fExpDeriv d1 d2 δ) (fExpDeriv2 d1 d2 δ α) α := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hy0 : 0 < (1 - δ) * d2 * α := by positivity
  unfold fExpDeriv
  have h1 : HasDerivAt (fun t => (1 - d1) * (Real.log (1 - t) - Real.log t))
      ((1 - d1) * (-(1 / (1 - α)) - 1 / α)) α :=
    (hasDerivAt_hnat_deriv hα0 hα1).const_mul (1 - d1)
  have hlin : HasDerivAt (fun t : ℝ => (1 - δ) * d2 * t) ((1 - δ) * d2) α := by
    simpa using (hasDerivAt_id α).const_mul ((1 - δ) * d2)
  have h2 : HasDerivAt (fun t => (1 - δ) * d1 *
        (Real.log (1 - (1 - δ) * d2 * t) - Real.log ((1 - δ) * d2 * t)))
      ((1 - δ) * d1 * ((-(1 / (1 - (1 - δ) * d2 * α)) - 1 / ((1 - δ) * d2 * α)) *
        ((1 - δ) * d2))) α :=
    ((hasDerivAt_hnat_deriv hy0 hy1).comp α hlin).const_mul ((1 - δ) * d1)
  have h3 : HasDerivAt (fun _ : ℝ => d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) 0 α :=
    hasDerivAt_const α _
  convert (h1.add h2).add h3 using 1
  unfold fExpDeriv2
  set y : ℝ := (1 - δ) * d2 * α
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  have hy_ne : y ≠ 0 := hy0.ne'
  have hc_ne : (1 - δ) * d2 ≠ 0 := (mul_pos h1δ hd2).ne'
  have hterm1 : (1 - d1) * (-(1 / (1 - α)) - 1 / α) = (1 / α) * ((d1 - 1) / (1 - α)) := by
    field_simp [hα0.ne', h1α]; ring
  have hterm2 : (1 - δ) * d1 * ((-(1 / (1 - y)) - 1 / y) * ((1 - δ) * d2)) =
      -(1 / α) * ((1 - δ) * d1 / (1 - y)) := by
    have hy_eq : (1 - δ) * d2 = y / α := by simp only [y]; field_simp [hα0.ne']
    rw [hy_eq]
    field_simp [hα0.ne', hy_ne, h1y]
    ring
  rw [hterm1, hterm2]; ring

/-- Continuity of `hnat` at `0` from the right: `hnat(x) → 0` as `x → 0⁺`. -/
lemma tendsto_hnat_zero_right : Tendsto hnat (𝓝[>] 0) (𝓝 0) := by
  unfold hnat
  have h1 : Tendsto (fun x : ℝ => -x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt Real.negMulLog 0 := Real.continuous_negMulLog.continuousAt
    have h0 : Tendsto Real.negMulLog (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.negMulLog] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact h0.congr fun x => by simp [Real.negMulLog]
  have h2 : Tendsto (fun x : ℝ => (1 - x) * Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) 0 := by
      refine (continuousAt_const.sub continuousAt_id).mul ?_
      exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id)
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  simpa using h1.sub h2

/-- Limit `lim_{α → 0⁺} f_{d1, d2, δ}(α) = 0`. -/
lemma tendsto_fExp_zero_right {d1 d2 δ : ℝ} (hd2 : 0 < d2) (hδ : δ < 1) :
    Tendsto (fExp d1 d2 δ) (𝓝[>] 0) (𝓝 0) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h_eq : fExp d1 d2 δ =ᶠ[𝓝[>] 0]
      fun t => (1 - d1) * hnat t + (d1 / d2) * hnat ((1 - δ) * d2 * t) +
        (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fExp_eq_linear_form hd2 hδ ht
  rw [tendsto_congr' h_eq]
  have h1 : Tendsto (fun t => (1 - d1) * hnat t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_hnat_zero_right.const_mul (1 - d1)
  have hlin : Tendsto (fun t : ℝ => (1 - δ) * d2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : ContinuousAt (fun t : ℝ => (1 - δ) * d2 * t) 0 :=
        continuousAt_const.mul continuousAt_id
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos (mul_pos h1δ hd2) ht
  have h2 : Tendsto (fun t => (d1 / d2) * hnat ((1 - δ) * d2 * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_hnat_zero_right.comp hlin).const_mul (d1 / d2)
  have h3 : Tendsto (fun t => (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * t)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun t : ℝ => (d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) * t) 0 :=
      continuousAt_const.mul continuousAt_id
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using (h1.add h2).add h3

/-- `f'(α) → -∞` as `α → 0⁺` whenever `δ * d1 > 1` (Lemma 2). -/
lemma tendsto_fExpDeriv_zero_right {d1 d2 δ : ℝ}
    (hd2 : 0 < d2) (hδ : δ < 1) (hδd1 : 1 < δ * d1) :
    Tendsto (fExpDeriv d1 d2 δ) (𝓝[>] 0) atBot := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hc_pos : 0 < (1 - δ) * d2 := mul_pos h1δ hd2
  have h_eq : fExpDeriv d1 d2 δ =ᶠ[𝓝[>] 0] fun t =>
      (δ * d1 - 1) * Real.log t +
      ((1 - d1) * Real.log (1 - t) +
       (1 - δ) * d1 * (Real.log (1 - (1 - δ) * d2 * t) - Real.log ((1 - δ) * d2)) +
       d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold fExpDeriv
    rw [Real.log_mul hc_pos.ne' ht.ne']
    ring
  rw [tendsto_congr' h_eq]
  have hlog : Tendsto (fun t => (δ * d1 - 1) * Real.log t) (𝓝[>] 0) atBot :=
    Filter.Tendsto.const_mul_atBot (sub_pos.mpr hδd1) Real.tendsto_log_nhdsGT_zero
  have hrest_cont : ContinuousAt (fun t : ℝ =>
      (1 - d1) * Real.log (1 - t) +
      (1 - δ) * d1 * (Real.log (1 - (1 - δ) * d2 * t) - Real.log ((1 - δ) * d2)) +
      d1 * (1 - δ) * d2 * hnat (1 / ((1 - δ) * d2))) 0 := by
    refine ((continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
      (continuousAt_const.sub continuousAt_id))).add ?_).add continuousAt_const
    refine continuousAt_const.mul (((Real.continuousAt_log (by norm_num)).comp
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).sub continuousAt_const)
  exact Filter.Tendsto.atBot_add hlog
    (hrest_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))

/-- **Lemma 2 (`lem:convexity`, Strict Convexity of the Configuration-Model Exponent):**
Whenever `0 < γ < 1`, `y_max = (1 - δ) d2 γ < 1`, `d1 - 1 > (1 - δ) d1 / (1 - y_max)`,
and `f_{d1, d2, δ}(γ) < 0`:
1. `f''(α) > 0` for all `α ∈ (0, γ]`,
2. `f` is strictly convex on `[0, γ]`,
3. `f(α) < 0` for every `α ∈ (0, γ]`. -/
theorem lem_convexity {d1 d2 δ γ : ℝ}
    (hd1 : 0 ≤ d1) (hd2 : 0 < d2) (hδ : δ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hymax : (1 - δ) * d2 * γ < 1)
    (hconv : (1 - δ) * d1 / (1 - (1 - δ) * d2 * γ) < d1 - 1)
    (hfγ : fExp d1 d2 δ γ < 0) :
    (∀ α ∈ Set.Ioc 0 γ, HasDerivAt (fExpDeriv d1 d2 δ) (fExpDeriv2 d1 d2 δ α) α ∧
      0 < fExpDeriv2 d1 d2 δ α) ∧
    StrictConvexOn ℝ (Set.Icc 0 γ) (fExp d1 d2 δ) ∧
    (∀ α ∈ Set.Ioc 0 γ, fExp d1 d2 δ α < 0) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hpos2 : ∀ α ∈ Set.Ioc 0 γ, 0 < fExpDeriv2 d1 d2 δ α := by
    intro α ⟨hα0, hαγ⟩
    have hα1 : α < 1 := lt_of_le_of_lt hαγ hγ1
    have hyα : (1 - δ) * d2 * α ≤ (1 - δ) * d2 * γ :=
      mul_le_mul_of_nonneg_left hαγ (mul_nonneg h1δ.le hd2.le)
    have h1y_le : 1 - (1 - δ) * d2 * γ ≤ 1 - (1 - δ) * d2 * α := by linarith
    have h1y_pos : 0 < 1 - (1 - δ) * d2 * γ := sub_pos.mpr hymax
    have hfrac1 : (1 - δ) * d1 / (1 - (1 - δ) * d2 * α) ≤
        (1 - δ) * d1 / (1 - (1 - δ) * d2 * γ) :=
      div_le_div_of_nonneg_left (mul_nonneg h1δ.le hd1) h1y_pos h1y_le
    have hd1_gt1 : 1 < d1 := by
      have hnn : 0 ≤ (1 - δ) * d1 / (1 - (1 - δ) * d2 * γ) :=
        div_nonneg (mul_nonneg h1δ.le hd1) h1y_pos.le
      linarith
    have hfrac2 : d1 - 1 < (d1 - 1) / (1 - α) := by
      rw [lt_div_iff₀ (sub_pos.mpr hα1)]
      nlinarith
    unfold fExpDeriv2
    exact mul_pos (one_div_pos.mpr hα0) (by linarith)
  have hderiv2 : ∀ α ∈ Set.Ioc 0 γ,
      HasDerivAt (fExpDeriv d1 d2 δ) (fExpDeriv2 d1 d2 δ α) α ∧ 0 < fExpDeriv2 d1 d2 δ α := by
    intro α hα
    have hα1 : α < 1 := lt_of_le_of_lt hα.2 hγ1
    have hy1 : (1 - δ) * d2 * α < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hα.2 (mul_nonneg h1δ.le hd2.le)) hymax
    exact ⟨hasDerivAt_fExpDeriv hd2 hδ hα.1 hα1 hy1, hpos2 α hα⟩
  have hmono_deriv : StrictMonoOn (fExpDeriv d1 d2 δ) (Set.Ioo 0 γ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 γ)
    · intro α hα
      exact (hderiv2 α ⟨hα.1, hα.2.le⟩).1.continuousAt.continuousWithinAt
    · intro α hα
      rw [interior_Ioo] at hα
      have hd := (hderiv2 α ⟨hα.1, hα.2.le⟩).1
      rw [hd.deriv]
      exact (hderiv2 α ⟨hα.1, hα.2.le⟩).2
  have hcont : ContinuousOn (fExp d1 d2 δ) (Set.Icc 0 γ) := by
    intro α hα
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · rw [ContinuousWithinAt, fExp_zero]
      have hnhds : 𝓝[Set.Icc 0 γ] (0 : ℝ) ≤ 𝓝[>] 0 ⊔ pure 0 := by
        intro s hs
        rw [Filter.mem_sup] at hs
        rcases hs with ⟨hs1, hs2⟩
        rw [mem_nhdsWithin] at hs1 ⊢
        rcases hs1 with ⟨u, hu_open, hu0, hus⟩
        refine ⟨u, hu_open, hu0, fun x hx => ?_⟩
        rcases eq_or_lt_of_le hx.2.1 with rfl | hx0
        · exact hs2
        · exact hus ⟨hx.1, hx0⟩
      refine (tendsto_sup.mpr ⟨tendsto_fExp_zero_right hd2 hδ, ?_⟩).mono_left hnhds
      rw [tendsto_pure_left]
      intro s hs
      simpa [fExp_zero] using mem_of_mem_nhds hs
    · have hα1 : α < 1 := lt_of_le_of_lt hα.2 hγ1
      have hy1 : (1 - δ) * d2 * α < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hα.2 (mul_nonneg h1δ.le hd2.le)) hymax
      exact (hasDerivAt_fExp hd2 hδ hα0 hα1 hy1).continuousAt.continuousWithinAt
  -- Prove StrictConvexOn directly from MVT + StrictMonoOn of fExpDeriv
  have hstrict : StrictConvexOn ℝ (Set.Icc 0 γ) (fExp d1 d2 δ) := by
    refine ⟨convex_Icc 0 γ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    wlog hlt : x < y generalizing x y a b
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm
      have := this hy hx hxy.symm hb ha (by linarith) hyx
      simpa [add_comm] using this
    set z : ℝ := a • x + b • y
    have ha_eq : a = 1 - b := by linarith
    have hb_eq : b = 1 - a := by linarith
    have hzx_eq : z - x = b * (y - x) := by simp only [z, smul_eq_mul, ha_eq]; ring
    have hyz_eq : y - z = a * (y - x) := by simp only [z, smul_eq_mul, hb_eq]; ring
    have hyx_pos : 0 < y - x := sub_pos.mpr hlt
    have hxz : x < z := by linarith [mul_pos hb hyx_pos]
    have hzy : z < y := by linarith [mul_pos ha hyx_pos]
    have hhas : ∀ t ∈ Set.Ioo 0 γ, HasDerivAt (fExp d1 d2 δ) (fExpDeriv d1 d2 δ t) t := by
      intro t ht
      exact hasDerivAt_fExp hd2 hδ ht.1 (lt_of_le_of_lt ht.2.le hγ1)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg h1δ.le hd2.le)) hymax)
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope (fExp d1 d2 δ) (fExpDeriv d1 d2 δ) hxz
      (hcont.mono (Set.Icc_subset_Icc hx.1 (le_trans hzy.le hy.2)))
      (fun t ht => hhas t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 (le_trans hzy.le hy.2)⟩)
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope (fExp d1 d2 δ) (fExpDeriv d1 d2 δ) hzy
      (hcont.mono (Set.Icc_subset_Icc (le_trans hx.1 hxz.le) hy.2))
      (fun t ht => hhas t ⟨lt_of_le_of_lt (le_trans hx.1 hxz.le) ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
    have hc1_mem : c1 ∈ Set.Ioo 0 γ := ⟨lt_of_le_of_lt hx.1 hc1.1, lt_of_lt_of_le hc1.2 (le_trans hzy.le hy.2)⟩
    have hc2_mem : c2 ∈ Set.Ioo 0 γ := ⟨lt_of_le_of_lt (le_trans hx.1 hxz.le) hc2.1, lt_of_lt_of_le hc2.2 hy.2⟩
    have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
    have hlt_slope : (fExp d1 d2 δ z - fExp d1 d2 δ x) / (z - x) <
        (fExp d1 d2 δ y - fExp d1 d2 δ z) / (y - z) := by
      rw [← hslope1, ← hslope2]
      exact hmono_deriv hc1_mem hc2_mem hc12
    rw [hzx_eq, hyz_eq, div_lt_div_iff₀ (mul_pos hb hyx_pos) (mul_pos ha hyx_pos)] at hlt_slope
    have hcancel : (fExp d1 d2 δ z - fExp d1 d2 δ x) * a < (fExp d1 d2 δ y - fExp d1 d2 δ z) * b := by
      have hfac : (fExp d1 d2 δ z - fExp d1 d2 δ x) * a * (y - x) <
          (fExp d1 d2 δ y - fExp d1 d2 δ z) * b * (y - x) := by linarith
      exact lt_of_mul_lt_mul_right hfac hyx_pos.le
    simp only [smul_eq_mul]
    have : fExp d1 d2 δ z * (a + b) < a * fExp d1 d2 δ x + b * fExp d1 d2 δ y := by linarith
    rw [hab, mul_one] at this
    exact this
  have hneg : ∀ α ∈ Set.Ioc 0 γ, fExp d1 d2 δ α < 0 := by
    intro α ⟨hα0, hαγ⟩
    rcases eq_or_lt_of_le hαγ with rfl | hαlt
    · exact hfγ
    · have h0mem : (0 : ℝ) ∈ Set.Icc 0 γ := ⟨le_refl 0, hγ0.le⟩
      have hγmem : γ ∈ Set.Icc 0 γ := ⟨hγ0.le, le_refl γ⟩
      set t : ℝ := α / γ
      have ht0 : 0 < t := div_pos hα0 hγ0
      have ht1 : t < 1 := (div_lt_one hγ0).mpr hαlt
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      have hcomb : (1 - t) • (0 : ℝ) + t • γ = α := by
        simp [t, smul_eq_mul]; field_simp [hγ0.ne']
      have hlt := hstrict.2 h0mem hγmem hγ0.ne h1mt ht0 (by ring : (1 - t) + t = 1)
      rw [hcomb, fExp_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hlt
      exact lt_of_lt_of_le hlt (mul_nonpos_of_nonneg_of_nonpos ht0.le hfγ.le)
  exact ⟨hderiv2, hstrict, hneg⟩

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity
