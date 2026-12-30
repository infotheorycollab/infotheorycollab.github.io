import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.NonAdaptiveTV
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.RectangularPhase

/-! Theorem 2 (Step 2 + Main Theorem) and Corollary 1 (End-to-End Indistinguishability):
1. Elementary Pinsker's inequality from a positive likelihood ratio `L`.
2. Orthogonal Gaussian split via characteristic functions (`gaussVec_ortho_split`).
3. Gram--Schmidt orthogonalization and `AdaptiveProtocol` (adaptive linear queries followed by
   a transcript-chosen polynomial batch of sum of degrees at most `D`, plus revealed `(g, v)`).
4. Exact Gaussian rollout equivalence (`rollout_law_eq`).
5. Null-to-planted prefix TV bound `≤ (1/2) √(q λ / p)` via shifted Gaussian likelihood ratio,
   `shift_cov_contraction`, and Pinsker.
6. Hybrid TV bound `≤ C_poly D M` via affine polynomial substitution and `theorem2_step1_nonadaptive`.
7. Full Theorem 2 (`theorem2_main_tv`) and Corollary 1 (`corollary1_indistinguishability`). -/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

private theorem integrable_sum_mtv {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private theorem integral_sum_mtv {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      integrable_sum_mtv s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ### Part 1: Elementary Pinsker's Inequality -/

/-- Pointwise Pinsker inequality: `3 (x - 1)^2 ≤ (4 x + 2) (x - 1 - log x)` for all `x > 0`. -/
theorem pinsker_pointwise {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ (4 * x + 2) * (x - 1 - Real.log x) := by
  let g : ℝ → ℝ := fun t => (4 * t + 2) * (t - 1 - Real.log t) - 3 * (t - 1) ^ 2
  let g' : ℝ → ℝ := fun t => 2 * t - 4 * Real.log t - 2 * t⁻¹
  have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 4 * t + 2) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).add_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t - 1 - Real.log t) (1 - t⁻¹) t := by
      have h2a : HasDerivAt (fun t : ℝ => t - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact h2a.sub (Real.hasDerivAt_log ht.ne')
    have h3 : HasDerivAt (fun t : ℝ => 3 * (t - 1) ^ 2) (6 * (t - 1)) t := by
      have h3a : HasDerivAt (fun t : ℝ => t - 1) 1 t := (hasDerivAt_id t).sub_const 1
      convert ((h3a.pow 2).const_mul 3) using 1; ring
    convert (h1.mul h2).sub h3 using 1
    dsimp only [g']
    field_simp [ht.ne']
    ring
  have hg'_deriv : ∀ t > 0, HasDerivAt g' (2 * (1 - t⁻¹) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => 4 * Real.log t) (4 * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul 4
    have h3 : HasDerivAt (fun t : ℝ => 2 * t⁻¹) (2 * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht.ne').const_mul 2
    convert (h1.sub h2).sub h3 using 1
    field_simp [ht.ne']
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hg'_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hg'_deriv t ht).deriv]
      positivity
  have hg'1 : g' 1 = 0 := by simp [g']
  have hg1 : g 1 = 0 := by simp [g]
  have hge : 0 ≤ g x := by
    rcases le_or_gt 1 x with hx1 | hx1
    · have hg_mono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Ici] at ht
          exact (hg_deriv t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hg_deriv t (lt_trans zero_lt_one ht)).deriv]
          rw [← hg'1]
          exact hg'_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (lt_trans zero_lt_one ht)) ht.le
      rw [← hg1]
      exact hg_mono Set.self_mem_Ici hx1 hx1
    · have hg_anti : AntitoneOn g (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t ht.1).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Ioc] at ht
          exact (hg_deriv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hg_deriv t ht.1).deriv]
          rw [← hg'1]
          exact hg'_mono (Set.mem_Ioi.mpr ht.1) (Set.mem_Ioi.mpr zero_lt_one) ht.2.le
      rw [← hg1]
      exact hg_anti ⟨hx, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1.le
  dsimp only [g] at hge
  linarith

/-- Elementary Pinsker's inequality for a probability density `L > 0` with `∫ L dμ = 1`
and `∫ (-log L) dμ ≤ B`: for every measurable set `s`, `|∫_s L dμ - μ(s)| ≤ √(B / 2)`. -/
theorem pinsker_of_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ) (hL_pos : ∀ ω, 0 < L ω) (hL_int : Integrable L μ) (hL_one : ∫ ω, L ω ∂μ = 1)
    (hlog_int : Integrable (fun ω => Real.log (L ω)) μ)
    {B : ℝ} (hB_nn : 0 ≤ B) (hKL : ∫ ω, -Real.log (L ω) ∂μ ≤ B)
    (s : Set Ω) (hs : MeasurableSet s) :
    |∫ ω in s, L ω ∂μ - μ.real s| ≤ Real.sqrt (B / 2) := by
  have hsub_int : Integrable (fun ω => L ω - 1) μ := hL_int.sub (integrable_const 1)
  -- `2 * |∫_s (L - 1)| ≤ ∫ |L - 1|`
  have h2_le : 2 * |∫ ω in s, L ω ∂μ - μ.real s| ≤ ∫ ω, |L ω - 1| ∂μ := by
    have hs_eq : ∫ ω in s, L ω ∂μ - μ.real s = ∫ ω in s, (L ω - 1) ∂μ := by
      rw [integral_sub hL_int.integrableOn (integrable_const 1).integrableOn, setIntegral_const,
        smul_eq_mul, mul_one]
    have hsc_eq : -(∫ ω in s, (L ω - 1) ∂μ) = ∫ ω in sᶜ, (L ω - 1) ∂μ := by
      have htot : (∫ ω in s, (L ω - 1) ∂μ) + (∫ ω in sᶜ, (L ω - 1) ∂μ) = ∫ ω, (L ω - 1) ∂μ :=
        integral_add_compl hs hsub_int
      have hzero : ∫ ω, (L ω - 1) ∂μ = 0 := by
        rw [integral_sub hL_int (integrable_const 1), hL_one, integral_const]; simp
      linarith
    have h1 : |∫ ω in s, (L ω - 1) ∂μ| ≤ ∫ ω in s, |L ω - 1| ∂μ := abs_integral_le_integral_abs
    have h2 : |∫ ω in s, (L ω - 1) ∂μ| ≤ ∫ ω in sᶜ, |L ω - 1| ∂μ := by
      rw [← abs_neg, hsc_eq]; exact abs_integral_le_integral_abs
    have hsum : (∫ ω in s, |L ω - 1| ∂μ) + (∫ ω in sᶜ, |L ω - 1| ∂μ) = ∫ ω, |L ω - 1| ∂μ :=
      integral_add_compl hs hsub_int.abs
    rw [hs_eq]; linarith
  -- For every `t > 0`, `∫ |L - 1| ≤ 1/t + t B / 2`
  have ht_bound : ∀ t > 0, ∫ ω, |L ω - 1| ∂μ ≤ 1 / t + t * B / 2 := by
    intro t ht
    have hrhs_int : Integrable (fun ω =>
        (1 / (2 * t)) * ((4 * L ω + 2) / 3) + (t / 2) * (L ω - 1 - Real.log (L ω))) μ :=
      ((((hL_int.const_mul 4).add (integrable_const 2)).div_const 3).const_mul _).add
        ((hsub_int.sub hlog_int).const_mul _)
    have hpt : ∀ ω, |L ω - 1| ≤
        (1 / (2 * t)) * ((4 * L ω + 2) / 3) + (t / 2) * (L ω - 1 - Real.log (L ω)) := by
      intro ω
      set A := (4 * L ω + 2) / 3
      set C := L ω - 1 - Real.log (L ω)
      have hA : 0 ≤ A := by dsimp only [A]; linarith [hL_pos ω]
      have hC : 0 ≤ C := by
        dsimp only [C]
        have := Real.log_le_sub_one_of_pos (hL_pos ω)
        linarith
      have hsq : |L ω - 1| ^ 2 ≤ A * C := by
        rw [sq_abs]
        have := pinsker_pointwise (hL_pos ω)
        dsimp only [A, C]; linarith
      have hrhs_nn : 0 ≤ (1 / (2 * t)) * A + (t / 2) * C := by positivity
      have hsq2 : |L ω - 1| ^ 2 ≤ ((1 / (2 * t)) * A + (t / 2) * C) ^ 2 := by
        have hid : ((1 / (2 * t)) * A + (t / 2) * C) ^ 2 - A * C =
            ((1 / (2 * t)) * A - (t / 2) * C) ^ 2 := by field_simp [ht.ne']; ring
        nlinarith [sq_nonneg ((1 / (2 * t)) * A - (t / 2) * C)]
      nlinarith [abs_nonneg (L ω - 1)]
    have hmono : ∫ ω, |L ω - 1| ∂μ ≤
        ∫ ω, ((1 / (2 * t)) * ((4 * L ω + 2) / 3) + (t / 2) * (L ω - 1 - Real.log (L ω))) ∂μ :=
      integral_mono hsub_int.abs hrhs_int hpt
    have heval : ∫ ω, ((1 / (2 * t)) * ((4 * L ω + 2) / 3) + (t / 2) * (L ω - 1 - Real.log (L ω))) ∂μ ≤
        1 / t + t * B / 2 := by
      have hi1 : Integrable (fun ω => (1 / (2 * t)) * ((4 * L ω + 2) / 3)) μ :=
        (((hL_int.const_mul 4).add (integrable_const 2)).div_const 3).const_mul (1 / (2 * t))
      have hi2 : Integrable (fun ω => (t / 2) * (L ω - 1 - Real.log (L ω))) μ :=
        (hsub_int.sub hlog_int).const_mul (t / 2)
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_div,
        integral_add (hL_int.const_mul 4) (integrable_const 2), integral_const_mul, integral_const,
        hL_one, integral_sub hsub_int hlog_int, integral_sub hL_int (integrable_const 1),
        hL_one, integral_const]
      simp only [probReal_univ, one_smul]
      have hneg : ∫ ω, -Real.log (L ω) ∂μ = -(∫ ω, Real.log (L ω) ∂μ) := integral_neg _
      have h1t : (1 / (2 * t)) * ((4 * 1 + 2) / 3) = 1 / t := by field_simp [ht.ne']; ring
      nlinarith
    exact hmono.trans heval
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · rw [zero_div, Real.sqrt_zero]
    by_contra hlt
    push_neg at hlt
    have h1 := ht_bound (1 / |∫ ω in s, L ω ∂μ - μ.real s|) (by positivity)
    rw [one_div_one_div, mul_zero, zero_div, add_zero] at h1
    linarith
  · have ht_pos : 0 < Real.sqrt (2 / B) := Real.sqrt_pos.mpr (by positivity)
    have h1 := ht_bound (Real.sqrt (2 / B)) ht_pos
    have hval : 1 / Real.sqrt (2 / B) + Real.sqrt (2 / B) * B / 2 = 2 * Real.sqrt (B / 2) := by
      have hsq1 : Real.sqrt (2 / B) * Real.sqrt (B / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity), show (2 / B) * (B / 2) = 1 by field_simp [hB_pos.ne'],
          Real.sqrt_one]
      have hsq2 : Real.sqrt (2 / B) * B / 2 = Real.sqrt (B / 2) := by
        have hpos2 : 0 < Real.sqrt (B / 2) := Real.sqrt_pos.mpr (by positivity)
        have hmul : (Real.sqrt (2 / B) * B / 2) * Real.sqrt (B / 2) = Real.sqrt (B / 2) * Real.sqrt (B / 2) := by
          calc (Real.sqrt (2 / B) * B / 2) * Real.sqrt (B / 2)
              = (Real.sqrt (2 / B) * Real.sqrt (B / 2)) * (B / 2) := by ring
            _ = B / 2 := by rw [hsq1, one_mul]
            _ = Real.sqrt (B / 2) * Real.sqrt (B / 2) := (Real.mul_self_sqrt (by positivity)).symm
        exact mul_right_cancel₀ hpos2.ne' hmul
      have hinv : 1 / Real.sqrt (2 / B) = Real.sqrt (B / 2) := by
        rw [div_eq_iff ht_pos.ne']; linarith [hsq1]
      linarith
    linarith

/-! ### Part 2: Orthogonal Gaussian Split via Characteristic Functions -/

/-- One-step orthogonal projection `z ↦ z - ⟨a, z⟩ a`. -/
def projOrtho1 {m : ℕ} (a z : Fin m → ℝ) : Fin m → ℝ :=
  z - (∑ b : Fin m, a b * z b) • a

/-- A vector `a : Fin m → ℝ` is either unit-norm or zero. -/
def isUnitOrZero {m : ℕ} (a : Fin m → ℝ) : Prop :=
  (∑ b : Fin m, (a b) ^ 2 = 1) ∨ (a = 0)

/-- Scale `1` if `a ≠ 0`, else `0`. -/
def dirScale {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  if a = 0 then 0 else 1

theorem isUnitOrZero_normSq_le_one {m : ℕ} {a : Fin m → ℝ} (ha : isUnitOrZero a) :
    ∑ b : Fin m, (a b) ^ 2 ≤ 1 := by
  rcases ha with h1 | rfl
  · linarith
  · simp

theorem dirScale_mul_inner {m : ℕ} (a x : Fin m → ℝ) :
    dirScale a * (∑ b : Fin m, a b * x b) = ∑ b : Fin m, a b * x b := by
  by_cases h : a = 0
  · subst h; simp [dirScale]
  · simp [dirScale, h]

/-- Characteristic function of a 1D standard normal at `c : ℝ`. -/
private theorem charFun_stdNormal (c : ℝ) :
    ∫ x : ℝ, Complex.exp ((c * x : ℝ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-(c ^ 2 / 2 : ℝ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub] at h
  convert h using 2
  · ext x; congr 1; push_cast; ring
  · push_cast; ring

/-- **Gaussian Orthogonal Split:** For any unit or zero vector `a ∈ ℝ^m`,
`(⟨a, Z⟩, Z - ⟨a, Z⟩ a)` under `Z ~ N(0, I_m)` has the exact same law as
`(dirScale a * W, Z' - ⟨a, Z'⟩ a)` under `(W, Z') ~ N(0, 1) ⊗ N(0, I_m)`. -/
theorem gaussVec_ortho_split {m : ℕ} (a : Fin m → ℝ) (ha : isUnitOrZero a) :
    (gaussVec m).map (fun z : Fin m → ℝ => (∑ b : Fin m, a b * z b, projOrtho1 a z)) =
      ((gaussianReal 0 1).prod (gaussVec m)).map
        (fun p : ℝ × (Fin m → ℝ) => (dirScale a * p.1, projOrtho1 a p.2)) := by
  have hm_lhs : Measurable (fun z : Fin m → ℝ => (∑ b : Fin m, a b * z b, projOrtho1 a z)) := by
    refine (Finset.measurable_sum Finset.univ fun b _ => measurable_const.mul (measurable_pi_apply b)).prodMk ?_
    refine Measurable.of_eval fun i => (measurable_pi_apply i).sub ?_
    exact (Finset.measurable_sum Finset.univ fun b _ => measurable_const.mul (measurable_pi_apply b)).mul measurable_const
  have hm_rhs : Measurable (fun p : ℝ × (Fin m → ℝ) => (dirScale a * p.1, projOrtho1 a p.2)) := by
    refine (measurable_const.mul measurable_fst).prodMk ?_
    refine Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).sub ?_
    exact (Finset.measurable_sum Finset.univ fun b _ =>
      measurable_const.mul ((measurable_pi_apply b).comp measurable_snd)).mul measurable_const
  rcases ha with ha1 | rfl
  · have ha_ne : a ≠ 0 := by
      intro h; subst h; simp at ha1
    have hsc : dirScale a = 1 := by simp [dirScale, ha_ne]
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hm_lhs.aemeasurable (by fun_prop),
      integral_map hm_rhs.aemeasurable (by fun_prop)]
    set c : ℝ := L (1, 0)
    set v : Fin m → ℝ := fun b => L (0, Pi.single b 1)
    set va : ℝ := ∑ b : Fin m, v b * a b
    set vperp : Fin m → ℝ := fun b => v b - va * a b
    have hL_eval : ∀ (u : ℝ) (z : Fin m → ℝ), L (u, z) = c * u + ∑ b : Fin m, v b * z b := by
      intro u z
      have hdecomp : (u, z) = u • ((1 : ℝ), (0 : Fin m → ℝ)) +
          ∑ b : Fin m, z b • ((0 : ℝ), Pi.single b (1 : ℝ)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · ext b; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_sum, smul_eq_mul, mul_comm u c]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm (z b) (v b)]
    have hL_proj : ∀ z : Fin m → ℝ, ∑ b : Fin m, v b * projOrtho1 a z b = ∑ b : Fin m, vperp b * z b := by
      intro z
      simp only [projOrtho1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vperp]
      calc ∑ b : Fin m, v b * (z b - (∑ j : Fin m, a j * z j) * a b)
          = (∑ b : Fin m, v b * z b) - (∑ j : Fin m, a j * z j) * (∑ b : Fin m, v b * a b) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ b : Fin m, (v b - va * a b) * z b := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            congr 1; dsimp only [va]; rw [mul_comm (∑ j : Fin m, a j * z j), Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
    -- Compute LHS charFunDual
    let L1 : StrongDual ℝ (Fin m → ℝ) := dotL (fun b => c * a b + vperp b)
    have hlhs : ∫ z : Fin m → ℝ, Complex.exp ((L (∑ b, a b * z b, projOrtho1 a z) : ℝ) * Complex.I)
          ∂(gaussVec m) =
        Complex.exp (-((∑ b : Fin m, (c * a b + vperp b) ^ 2) / 2 : ℝ)) := by
      have heq : ∀ z : Fin m → ℝ, L (∑ b, a b * z b, projOrtho1 a z) = L1 z := by
        intro z
        rw [hL_eval, hL_proj]
        simp only [L1, dotL_apply, add_mul, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [heq]
      change charFunDual (gaussVec m) L1 = _
      rw [gaussVec_eq_gaussOn, charFunDual_gaussOn]
      congr 2
      have hL1_single : ∀ b : Fin m, L1 (Pi.single b 1) = c * a b + vperp b := by
        intro b; simp [L1, dotL_apply, Pi.single_apply]
      simp_rw [hL1_single]; push_cast; ring
    -- Compute RHS charFunDual
    let L2 : StrongDual ℝ (Fin m → ℝ) := dotL vperp
    have hrhs : ∫ p : ℝ × (Fin m → ℝ),
          Complex.exp ((L (dirScale a * p.1, projOrtho1 a p.2) : ℝ) * Complex.I)
          ∂((gaussianReal 0 1).prod (gaussVec m)) =
        Complex.exp (-((c ^ 2 + ∑ b : Fin m, (vperp b) ^ 2) / 2 : ℝ)) := by
      have heq : ∀ p : ℝ × (Fin m → ℝ),
          Complex.exp ((L (dirScale a * p.1, projOrtho1 a p.2) : ℝ) * Complex.I) =
          Complex.exp ((c * p.1 : ℝ) * Complex.I) * Complex.exp ((L2 p.2 : ℝ) * Complex.I) := by
        intro p
        rw [hL_eval, hL_proj, hsc, one_mul, ← Complex.exp_add]
        congr 1; simp only [L2, dotL_apply]; push_cast; ring
      simp_rw [heq]
      rw [integral_prod_mul (f := fun x : ℝ => Complex.exp ((c * x : ℝ) * Complex.I))
        (g := fun z : Fin m → ℝ => Complex.exp ((L2 z : ℝ) * Complex.I)), charFun_stdNormal]
      have h2 : ∫ z : Fin m → ℝ, Complex.exp ((L2 z : ℝ) * Complex.I) ∂(gaussVec m) =
          Complex.exp (-((∑ b : Fin m, (vperp b) ^ 2) / 2 : ℝ)) := by
        change charFunDual (gaussVec m) L2 = _
        rw [gaussVec_eq_gaussOn, charFunDual_gaussOn]
        congr 2
        have hL2_single : ∀ b : Fin m, L2 (Pi.single b 1) = vperp b := by
          intro b; simp [L2, dotL_apply, Pi.single_apply]
        simp_rw [hL2_single]; push_cast; ring
      rw [h2, ← Complex.exp_add]
      congr 1; push_cast; ring
    -- Show `∑ (c a_b + vperp_b)^2 = c^2 + ∑ vperp_b^2`
    have hpyth : ∑ b : Fin m, (c * a b + vperp b) ^ 2 = c ^ 2 + ∑ b : Fin m, (vperp b) ^ 2 := by
      have hortho : ∑ b : Fin m, a b * vperp b = 0 := by
        simp only [vperp, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ b : Fin m, a b * v b = va := Finset.sum_congr rfl fun b _ => mul_comm _ _
        have h2 : ∑ b : Fin m, a b * (va * a b) = va * ∑ b : Fin m, (a b) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1, h2, ha1, mul_one, sub_self]
      calc ∑ b : Fin m, (c * a b + vperp b) ^ 2
          = c ^ 2 * (∑ b : Fin m, (a b) ^ 2) + 2 * c * (∑ b : Fin m, a b * vperp b) +
              ∑ b : Fin m, (vperp b) ^ 2 := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = c ^ 2 + ∑ b : Fin m, (vperp b) ^ 2 := by rw [ha1, hortho]; ring
    change ∫ z, Complex.exp ((L (∑ b, a b * z b, projOrtho1 a z) : ℝ) * Complex.I) ∂(gaussVec m) =
      ∫ p, Complex.exp ((L (dirScale a * p.1, projOrtho1 a p.2) : ℝ) * Complex.I)
        ∂((gaussianReal 0 1).prod (gaussVec m))
    rw [hlhs, hrhs, hpyth]
  · -- Case `a = 0`: both sides push to `(gaussVec m).map (fun z => (0, z))`
    have h1 : (fun z : Fin m → ℝ => (∑ b : Fin m, (0 : Fin m → ℝ) b * z b, projOrtho1 0 z)) =
        fun z => ((0 : ℝ), z) := by
      ext z <;> simp [projOrtho1]
    have h2 : (fun p : ℝ × (Fin m → ℝ) => (dirScale (0 : Fin m → ℝ) * p.1, projOrtho1 0 p.2)) =
        (fun z : Fin m → ℝ => ((0 : ℝ), z)) ∘ Prod.snd := by
      ext p <;> simp [dirScale, projOrtho1]
    rw [h1, h2, ← Measure.map_map (f := Prod.snd) (g := fun z : Fin m → ℝ => ((0 : ℝ), z))
        (measurable_const.prodMk measurable_id) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]

/-! ### Part 3: Gram--Schmidt Orthogonalization & Linear Projections -/

/-- Orthogonal projection onto the complement of a finite list of vectors `es : Fin t → Fin m → ℝ`. -/
def projOrthoSeq {m t : ℕ} (es : Fin t → Fin m → ℝ) (z : Fin m → ℝ) : Fin m → ℝ :=
  z - ∑ i : Fin t, (∑ b : Fin m, es i b * z b) • es i

/-- Linear map version of `projOrthoSeq`. -/
def projOrthoSeqLinear {m t : ℕ} (es : Fin t → Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := projOrthoSeq es
  map_add' x y := by
    ext b
    simp only [projOrthoSeq, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, add_mul]
    ring
  map_smul' c x := by
    ext b
    simp only [projOrthoSeq, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    have : ∀ i : Fin t, (∑ j : Fin m, es i j * (c * x j)) * es i b =
        c * ((∑ j : Fin m, es i j * x j) * es i b) := by
      intro i
      rw [show (∑ j : Fin m, es i j * (c * x j)) = c * ∑ j : Fin m, es i j * x j by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      ring
    simp_rw [this, ← Finset.mul_sum]; ring

/-- Orthonormal-or-zero invariant for a sequence of basis vectors `es : Fin t → Fin m → ℝ`. -/
def IsOrthoSeq {m t : ℕ} (es : Fin t → Fin m → ℝ) : Prop :=
  (∀ i : Fin t, isUnitOrZero (es i)) ∧
  (∀ i j : Fin t, i ≠ j → ∑ b : Fin m, es i b * es j b = 0)

theorem isOrthoSeq_empty {m : ℕ} : IsOrthoSeq (m := m) (t := 0) Fin.elim0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem projOrthoSeq_inner_zero {m t : ℕ} {es : Fin t → Fin m → ℝ} (hes : IsOrthoSeq es)
    (i : Fin t) (z : Fin m → ℝ) :
    ∑ b : Fin m, es i b * projOrthoSeq es z b = 0 := by
  simp only [projOrthoSeq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ b : Fin m, es i b * ∑ j : Fin t, (∑ c : Fin m, es j c * z c) * es j b =
      ∑ j : Fin t, (∑ c : Fin m, es j c * z c) * (∑ b : Fin m, es i b * es j b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h2, Finset.sum_eq_single i]
  · rcases hes.1 i with h1 | h0
    · have hsq : ∑ b : Fin m, es i b * es i b = 1 := by simpa [sq] using h1
      rw [hsq, mul_one, sub_self]
    · simp [h0]
  · intro j _ hji; rw [hes.2 i j hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem projOrthoSeq_idem {m t : ℕ} {es : Fin t → Fin m → ℝ} (hes : IsOrthoSeq es)
    (z : Fin m → ℝ) :
    projOrthoSeq es (projOrthoSeq es z) = projOrthoSeq es z := by
  ext b
  have h0 : ∀ i : Fin t, ∑ c : Fin m, es i c * projOrthoSeq es z c = 0 :=
    fun i => projOrthoSeq_inner_zero hes i z
  have h1 : projOrthoSeq es (projOrthoSeq es z) b =
      projOrthoSeq es z b - ∑ i : Fin t, (∑ c : Fin m, es i c * projOrthoSeq es z c) * es i b := by
    simp [projOrthoSeq]
  rw [h1]; simp [h0]

theorem projOrthoSeq_isLinearContraction {m t : ℕ} {es : Fin t → Fin m → ℝ} (hes : IsOrthoSeq es) :
    IsLinearContraction (projOrthoSeqLinear es) := by
  intro z
  change ∑ b : Fin m, (projOrthoSeq es z b) ^ 2 ≤ ∑ b : Fin m, (z b) ^ 2
  have hpyth : ∑ b : Fin m, (z b) ^ 2 =
      (∑ b : Fin m, (projOrthoSeq es z b) ^ 2) +
      ∑ i : Fin t, (∑ b : Fin m, es i b * z b) ^ 2 := by
    have hsplit : ∀ b : Fin m, z b = projOrthoSeq es z b +
        ∑ i : Fin t, (∑ c : Fin m, es i c * z c) * es i b := by
      intro b; simp [projOrthoSeq]
    have hcross : ∑ b : Fin m, projOrthoSeq es z b *
        (∑ i : Fin t, (∑ c : Fin m, es i c * z c) * es i b) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ b : Fin m, projOrthoSeq es z b * ((∑ c : Fin m, es i c * z c) * es i b) =
          (∑ c : Fin m, es i c * z c) * ∑ b : Fin m, es i b * projOrthoSeq es z b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [this, projOrthoSeq_inner_zero hes i z, mul_zero]
    have hpar : ∑ b : Fin m, (∑ i : Fin t, (∑ c : Fin m, es i c * z c) * es i b) ^ 2 =
        ∑ i : Fin t, (∑ c : Fin m, es i c * z c) ^ 2 := by
      let α : Fin t → ℝ := fun i => ∑ c : Fin m, es i c * z c
      change ∑ b : Fin m, (∑ i : Fin t, α i * es i b) ^ 2 = ∑ i : Fin t, (α i) ^ 2
      have hsq : ∀ b : Fin m, (∑ i : Fin t, α i * es i b) ^ 2 =
          ∑ i : Fin t, ∑ j : Fin t, (α i * α j) * (es i b * es j b) := by
        intro b
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · rw [← Finset.mul_sum]
        rcases hes.1 i with h1 | h0
        · have h1' : ∑ b : Fin m, es i b * es i b = 1 := by simpa [sq] using h1
          rw [h1', mul_one, sq]
        · simp [α, h0]
      · intro j _ hji
        rw [← Finset.mul_sum, hes.2 i j hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc ∑ b : Fin m, (z b) ^ 2
        = ∑ b : Fin m, (projOrthoSeq es z b +
            ∑ i : Fin t, (∑ c : Fin m, es i c * z c) * es i b) ^ 2 :=
          Finset.sum_congr rfl fun b _ => by rw [← hsplit b]
      _ = (∑ b : Fin m, (projOrthoSeq es z b) ^ 2) +
          2 * (∑ b : Fin m, projOrthoSeq es z b *
            (∑ i : Fin t, (∑ c : Fin m, es i c * z c) * es i b)) +
          ∑ b : Fin m, (∑ i : Fin t, (∑ c : Fin m, es i c * z c) * es i b) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ b : Fin m, (projOrthoSeq es z b) ^ 2) +
          ∑ i : Fin t, (∑ b : Fin m, es i b * z b) ^ 2 := by rw [hcross, hpar]; ring
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg (∑ b : Fin m, es i b * z b)]

theorem projOrthoSeq_snoc {m t : ℕ} (es : Fin t → Fin m → ℝ) (a z : Fin m → ℝ)
    (ha_ortho : ∀ i : Fin t, ∑ b : Fin m, es i b * a b = 0) :
    projOrthoSeq (Fin.snoc es a) z = projOrthoSeq es (projOrtho1 a z) := by
  ext b
  simp only [projOrthoSeq, projOrtho1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply]
  have hterm : ∀ i : Fin t,
      ∑ c : Fin m, es i c * (z c - (∑ j : Fin m, a j * z j) * a c) =
      ∑ c : Fin m, es i c * z c := by
    intro i
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have : ∑ c : Fin m, es i c * ((∑ j : Fin m, a j * z j) * a c) =
        (∑ j : Fin m, a j * z j) * ∑ c : Fin m, es i c * a c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [this, ha_ortho i, mul_zero, sub_zero]
  simp_rw [hterm]
  ring

/-- Gram--Schmidt normalization of `u` orthogonal to `es`. -/
def gsDir {m t : ℕ} (es : Fin t → Fin m → ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  let up := projOrthoSeq es u
  let n2 := ∑ b : Fin m, (up b) ^ 2
  if n2 = 0 then 0 else (Real.sqrt n2)⁻¹ • up

/-- Norm of the orthogonal component `‖projOrthoSeq es u‖₂`. -/
def gsNorm {m t : ℕ} (es : Fin t → Fin m → ℝ) (u : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ b : Fin m, (projOrthoSeq es u b) ^ 2)

theorem gsDir_isUnitOrZero {m t : ℕ} (es : Fin t → Fin m → ℝ) (u : Fin m → ℝ) :
    isUnitOrZero (gsDir es u) := by
  unfold gsDir
  dsimp only
  split_ifs with h0
  · exact Or.inr rfl
  · left
    have hpos : 0 < ∑ b : Fin m, (projOrthoSeq es u b) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'

theorem gsDir_ortho {m t : ℕ} {es : Fin t → Fin m → ℝ} (hes : IsOrthoSeq es)
    (u : Fin m → ℝ) (i : Fin t) :
    ∑ b : Fin m, es i b * gsDir es u b = 0 := by
  unfold gsDir
  split_ifs
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ b : Fin m, es i b * ((Real.sqrt _)⁻¹ * projOrthoSeq es u b) =
        (Real.sqrt _)⁻¹ * ∑ b : Fin m, es i b * projOrthoSeq es u b by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring]
    rw [projOrthoSeq_inner_zero hes i u, mul_zero]

theorem isOrthoSeq_snoc_gsDir {m t : ℕ} {es : Fin t → Fin m → ℝ} (hes : IsOrthoSeq es)
    (u : Fin m → ℝ) :
    IsOrthoSeq (Fin.snoc es (gsDir es u)) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ ?_ i
    · simpa using gsDir_isUnitOrZero es u
    · intro k; simpa using hes.1 k
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases (fun h => absurd rfl h) (fun k _ => ?_) j
      simpa [mul_comm] using gsDir_ortho hes u k
    · refine Fin.lastCases (fun _ => ?_) (fun l hkl => ?_) j
      · simpa using gsDir_ortho hes u k
      · have : k ≠ l := fun h => hkl (by rw [h])
        simpa using hes.2 k l this

theorem gsDir_reconstruct {m t : ℕ} (es : Fin t → Fin m → ℝ) (u : Fin m → ℝ) :
    u = (∑ i : Fin t, (∑ b : Fin m, es i b * u b) • es i) + gsNorm es u • gsDir es u := by
  ext b
  unfold gsNorm gsDir projOrthoSeq
  dsimp only
  split_ifs with h0
  · have hup0 : projOrthoSeq es u b = 0 := by
      have hle : (projOrthoSeq es u b) ^ 2 ≤ ∑ c : Fin m, (projOrthoSeq es u c) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have hsq : (projOrthoSeq es u b) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    simp only [projOrthoSeq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hup0
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, add_zero]
    linarith
  · have hpos : 0 < ∑ c : Fin m, (projOrthoSeq es u c) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    have hsq_ne : Real.sqrt (∑ c : Fin m, (u c - ∑ i : Fin t, (∑ j : Fin m, es i j * u j) * es i c) ^ 2) ≠ 0 := by
      have hpos' : 0 < ∑ c : Fin m, (u c - ∑ i : Fin t, (∑ j : Fin m, es i j * u j) * es i c) ^ 2 := by
        simpa [projOrthoSeq] using hpos
      exact (Real.sqrt_pos.mpr hpos').ne'
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
    ring

theorem gsDir_inner_reconstruct {m t : ℕ} (es : Fin t → Fin m → ℝ) (u x : Fin m → ℝ) :
    ∑ b : Fin m, u b * x b =
      (∑ i : Fin t, (∑ b : Fin m, es i b * u b) * (∑ b : Fin m, es i b * x b)) +
      gsNorm es u * (∑ b : Fin m, gsDir es u b * x b) := by
  have hrec := gsDir_reconstruct es u
  conv_lhs => rw [hrec]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  · refine Finset.sum_congr rfl fun b _ => by ring

/-- Flattening linear isometry `(Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin (n * p) → ℝ)`. -/
def flattenLinear (n p : ℕ) : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin (n * p) → ℝ) where
  toFun x b := x (finProdFinEquiv.symm b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flattenLinear_normSq (n p : ℕ) (x : Fin n × Fin p → ℝ) :
    ∑ b : Fin (n * p), (flattenLinear n p x b) ^ 2 = ∑ ia : Fin n × Fin p, (x ia) ^ 2 := by
  exact Equiv.sum_comp finProdFinEquiv.symm (fun ia => (x ia) ^ 2)

theorem flattenLinear_isLinearContraction (n p : ℕ) :
    IsLinearContraction (flattenLinear n p) :=
  fun x => (flattenLinear_normSq n p x).le

theorem flattenLinear_measurable (n p : ℕ) : Measurable (flattenLinear n p) :=
  Measurable.of_eval fun b => measurable_pi_apply (finProdFinEquiv.symm b)

private theorem projOrthoSeq_comp_meas {α : Type*} [MeasurableSpace α] {m t : ℕ}
    {es : α → Fin t → Fin m → ℝ} {z : α → Fin m → ℝ}
    (hes : Measurable es) (hz : Measurable z) :
    Measurable (fun a => projOrthoSeq (es a) (z a)) := by
  refine Measurable.of_eval fun b => ?_
  have heq : (fun a => projOrthoSeq (es a) (z a) b) =
      fun a => z a b - ∑ i : Fin t, (∑ c : Fin m, es a i c * z a c) * es a i b := by
    ext a; simp [projOrthoSeq]
  rw [heq]
  refine ((measurable_pi_apply b).comp hz).sub ?_
  refine Finset.measurable_sum (Finset.univ : Finset (Fin t)) fun i _ => ?_
  refine (Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun c _ => ?_).mul
    ((measurable_pi_apply b).comp ((measurable_pi_apply i).comp hes))
  exact ((measurable_pi_apply c).comp ((measurable_pi_apply i).comp hes)).mul
    ((measurable_pi_apply c).comp hz)

private theorem gsDir_comp_meas {α : Type*} [MeasurableSpace α] {m t : ℕ}
    {es : α → Fin t → Fin m → ℝ} {u : α → Fin m → ℝ}
    (hes : Measurable es) (hu : Measurable u) :
    Measurable (fun a => gsDir (es a) (u a)) := by
  have hup := projOrthoSeq_comp_meas hes hu
  have hn2 : Measurable (fun a => ∑ b : Fin m, (projOrthoSeq (es a) (u a) b) ^ 2) :=
    Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun b _ =>
      ((measurable_pi_apply b).comp hup).pow_const 2
  exact Measurable.ite (hn2 (measurableSet_singleton (0 : ℝ))) measurable_const
    ((Real.continuous_sqrt.measurable.comp hn2).inv.smul hup)

/-! ### Part 4: Adaptive Linear + Polynomial-Batch Protocol & Exact Gaussian Rollout -/

/-- An adaptive `(q, D)` linear-plus-polynomial protocol on `X ∈ ℝ^{n × p}` (flattened to `ℝ^{np}`)
with internal randomness space `Ξ`. -/
structure AdaptiveProtocol (n p q r D : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  seedLaw : Measure Ξ
  seedLaw_prob : IsProbabilityMeasure seedLaw
  queryDir : (t : Fin q) → Ξ → (Fin t → ℝ) → Fin (n * p) → ℝ
  queryDir_meas : ∀ t : Fin q, Measurable (fun a : Ξ × (Fin t → ℝ) => queryDir t a.1 a.2)
  polyBatch : Ξ → (Fin q → ℝ) → Fin r → MvPolynomial (Fin (n * p)) ℝ
  polyBatch_deg : ∀ ξ y, ∑ j : Fin r, (polyBatch ξ y j).totalDegree ≤ D
  polyBatch_eval_meas :
    Measurable (fun a : (Ξ × (Fin q → ℝ)) × (Fin (n * p) → ℝ) =>
      fun j : Fin r => MvPolynomial.eval a.2 (polyBatch a.1.1 a.1.2 j))

attribute [instance] AdaptiveProtocol.seedLaw_prob

/-- Execute the first `t ≤ q` adaptive linear queries on input `x : Fin (n * p) → ℝ`. -/
def runPrefixStep {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (x : Fin (n * p) → ℝ) :
    (t : ℕ) → t ≤ q → (Fin t → ℝ)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let prev := runPrefixStep P ξ x t (Nat.le_of_succ_le ht)
      let u := P.queryDir ⟨t, ht⟩ ξ prev
      Fin.snoc prev (∑ b : Fin (n * p), u b * x b)

/-- Full `q`-round adaptive linear prefix transcript `y ∈ ℝ^q`. -/
def runPrefix {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (x : Fin (n * p) → ℝ) : Fin q → ℝ :=
  runPrefixStep P ξ x q le_rfl

private theorem measurable_snoc_na {α : Type*} [MeasurableSpace α] {t : ℕ}
    {f : α → Fin t → ℝ} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => Fin.snoc (α := fun _ => ℝ) (f a) (g a)) :=
  measurable_pi_iff.mpr fun i =>
    Fin.lastCases (by simp only [Fin.snoc_last]; exact hg)
      (fun j => by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hf) i

theorem runPrefixStep_meas {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Measurable (fun a : Ξ × (Fin (n * p) → ℝ) => runPrefixStep P a.1 a.2 t ht)
  | 0, _ => Measurable.of_eval fun i => Fin.elim0 i
  | t + 1, ht => by
      have hprev := runPrefixStep_meas P t (Nat.le_of_succ_le ht)
      have hu : Measurable (fun a : Ξ × (Fin (n * p) → ℝ) =>
          P.queryDir ⟨t, ht⟩ a.1 (runPrefixStep P a.1 a.2 t (Nat.le_of_succ_le ht))) :=
        (P.queryDir_meas ⟨t, ht⟩).comp (measurable_fst.prodMk hprev)
      have hdot : Measurable (fun a : Ξ × (Fin (n * p) → ℝ) =>
          ∑ b : Fin (n * p), P.queryDir ⟨t, ht⟩ a.1
            (runPrefixStep P a.1 a.2 t (Nat.le_of_succ_le ht)) b * a.2 b) :=
        Finset.measurable_sum Finset.univ fun b _ =>
          ((measurable_pi_apply b).comp hu).mul ((measurable_pi_apply b).comp measurable_snd)
      exact measurable_snoc_na hprev hdot

theorem runPrefix_meas {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) :
    Measurable (fun a : Ξ × (Fin (n * p) → ℝ) => runPrefix P a.1 a.2) :=
  runPrefixStep_meas P q le_rfl

/-- Null joint law `P_0^𝒜` of `((ξ, y_1..y_q), (F_{T_q}(Z), (g, v)))`. -/
def protocolLaw0 {n p k q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hkp : k ≤ p) (P : AdaptiveProtocol n p q r D Ξ) :
    Measure ((Ξ × (Fin q → ℝ)) × ((Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k))) :=
  ((P.seedLaw.prod (gaussVec (n * p))).prod (shiftLaw n p k hkp)).map
    (fun a =>
      let y := runPrefix P a.1.1 a.1.2
      ((a.1.1, y), (fun j => MvPolynomial.eval a.1.2 (P.polyBatch a.1.1 y j), a.2)))

/-- Planted joint law `P_1^𝒜` of `((ξ, y_1..y_q), (F_{T_q}(Z + S), (g, v)))`. -/
def protocolLaw1 {n p k q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hkp : k ≤ p) (lam : ℝ) (P : AdaptiveProtocol n p q r D Ξ) :
    Measure ((Ξ × (Fin q → ℝ)) × ((Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k))) :=
  ((P.seedLaw.prod (gaussVec (n * p))).prod (shiftLaw n p k hkp)).map
    (fun a =>
      let x := a.1.2 + flattenLinear n p (shiftMat lam a.2.1 a.2.2)
      let y := runPrefix P a.1.1 x
      ((a.1.1, y), (fun j => MvPolynomial.eval x (P.polyBatch a.1.1 y j), a.2)))

instance protocolLaw0_prob {n p k q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hkp : k ≤ p) (P : AdaptiveProtocol n p q r D Ξ) :
    IsProbabilityMeasure (protocolLaw0 hkp P) := by
  have hx : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) => a.1.2) :=
    measurable_snd.comp measurable_fst
  have hy : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
      runPrefix P a.1.1 a.1.2) :=
    (runPrefix_meas P).comp ((measurable_fst.comp measurable_fst).prodMk hx)
  have hm : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
      let y := runPrefix P a.1.1 a.1.2
      ((a.1.1, y), (fun j => MvPolynomial.eval a.1.2 (P.polyBatch a.1.1 y j), a.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk hy).prodMk
      ((P.polyBatch_eval_meas.comp (((measurable_fst.comp measurable_fst).prodMk hy).prodMk hx)).prodMk measurable_snd)
  exact ⟨by unfold protocolLaw0; rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

instance protocolLaw1_prob {n p k q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hkp : k ≤ p) (lam : ℝ) (P : AdaptiveProtocol n p q r D Ξ) :
    IsProbabilityMeasure (protocolLaw1 hkp lam P) := by
  have hshift : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      flattenLinear n p (shiftMat lam gv.1 gv.2)) :=
    (flattenLinear_measurable n p).comp (Measurable.of_eval fun ia =>
      (measurable_const.mul ((measurable_pi_apply ia.1).comp measurable_fst)).mul
        ((measurable_of_countable fun v : SpikeIndex p k => spikeVector v ia.2).comp measurable_snd))
  have hx : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
      a.1.2 + flattenLinear n p (shiftMat lam a.2.1 a.2.2)) :=
    (measurable_snd.comp measurable_fst).add (hshift.comp measurable_snd)
  have hy : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
      runPrefix P a.1.1 (a.1.2 + flattenLinear n p (shiftMat lam a.2.1 a.2.2))) :=
    (runPrefix_meas P).comp ((measurable_fst.comp measurable_fst).prodMk hx)
  have hm : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
      let x := a.1.2 + flattenLinear n p (shiftMat lam a.2.1 a.2.2)
      let y := runPrefix P a.1.1 x
      ((a.1.1, y), (fun j => MvPolynomial.eval x (P.polyBatch a.1.1 y j), a.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk hy).prodMk
      ((P.polyBatch_eval_meas.comp (((measurable_fst.comp measurable_fst).prodMk hy).prodMk hx)).prodMk measurable_snd)
  exact ⟨by unfold protocolLaw1; rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Inductive rollout state `(y, es, x_par)` after `t ≤ q` steps using fresh coordinates `w : Fin t → ℝ`
and shift `s : Fin (n * p) → ℝ`. -/
def rolloutState {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    (t : ℕ) → t ≤ q → (Fin t → ℝ) →
      (Fin t → ℝ) × (Fin t → Fin (n * p) → ℝ) × (Fin (n * p) → ℝ)
  | 0, _, _ => (Fin.elim0, Fin.elim0, 0)
  | t + 1, ht, w =>
      let prev := rolloutState P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      let y_prev := prev.1
      let es_prev := prev.2.1
      let xpar_prev := prev.2.2
      let u := P.queryDir ⟨t, ht⟩ ξ y_prev
      let a := gsDir es_prev u
      let y_new := (∑ b : Fin (n * p), u b * xpar_prev b) +
        gsNorm es_prev u * (dirScale a * w (Fin.last t) + ∑ b : Fin (n * p), a b * s b)
      let xpar_new := xpar_prev + (dirScale a * w (Fin.last t) + ∑ b : Fin (n * p), a b * s b) • a
      (Fin.snoc y_prev y_new, Fin.snoc es_prev a, xpar_new)

theorem rolloutState_isOrthoSeq {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q) (w : Fin t → ℝ), IsOrthoSeq (rolloutState P ξ s t ht w).2.1
  | 0, _, _ => isOrthoSeq_empty
  | t + 1, ht, w =>
      isOrthoSeq_snoc_gsDir (rolloutState_isOrthoSeq P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)) _

theorem rolloutState_xpar_in_span {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q) (w : Fin t → ℝ),
      projOrthoSeq (rolloutState P ξ s t ht w).2.1 (rolloutState P ξ s t ht w).2.2 = 0
  | 0, _, _ => by
      ext b
      simp only [rolloutState, projOrthoSeq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Pi.zero_apply]
  | t + 1, ht, w => by
      have ih := rolloutState_xpar_in_span P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      have hes := rolloutState_isOrthoSeq P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      set prev := rolloutState P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      set a := gsDir prev.2.1 (P.queryDir ⟨t, ht⟩ ξ prev.1)
      set c := dirScale a * w (Fin.last t) + ∑ b : Fin (n * p), a b * s b
      change projOrthoSeq (Fin.snoc prev.2.1 a) (prev.2.2 + c • a) = 0
      rw [projOrthoSeq_snoc prev.2.1 a _ (gsDir_ortho hes _)]
      have h1 : projOrtho1 a (prev.2.2 + c • a) = projOrtho1 a prev.2.2 := by
        ext b
        simp only [projOrtho1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases gsDir_isUnitOrZero prev.2.1 (P.queryDir ⟨t, ht⟩ ξ prev.1) with ha1 | ha0
        · have hdot : ∑ j : Fin (n * p), a j * (prev.2.2 j + c * a j) =
              (∑ j : Fin (n * p), a j * prev.2.2 j) + c := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            rw [show ∑ j : Fin (n * p), a j * (c * a j) = c * ∑ j : Fin (n * p), (a j) ^ 2 by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring, ha1, mul_one]
          rw [hdot]; ring
        · have ha0' : a = 0 := ha0
          simp only [ha0', Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
      rw [h1]
      -- `projOrthoSeq prev.2.1 (projOrtho1 a prev.2.2) = projOrtho1 a (projOrthoSeq prev.2.1 prev.2.2) = 0`
      have hcomm : projOrthoSeq prev.2.1 (projOrtho1 a prev.2.2) =
          projOrtho1 a (projOrthoSeq prev.2.1 prev.2.2) := by
        ext b
        simp only [projOrthoSeq, projOrtho1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hdot1 : ∀ i : Fin t,
            ∑ j : Fin (n * p), prev.2.1 i j * (prev.2.2 j - (∑ d, a d * prev.2.2 d) * a j) =
            ∑ j : Fin (n * p), prev.2.1 i j * prev.2.2 j := by
          intro i
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [show ∑ j, prev.2.1 i j * ((∑ d, a d * prev.2.2 d) * a j) =
              (∑ d, a d * prev.2.2 d) * ∑ j, prev.2.1 i j * a j by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring,
            gsDir_ortho hes _ i, mul_zero, sub_zero]
        have hdot2 : ∑ j : Fin (n * p), a j * (prev.2.2 j -
              ∑ i : Fin t, (∑ d, prev.2.1 i d * prev.2.2 d) * prev.2.1 i j) =
            ∑ j : Fin (n * p), a j * prev.2.2 j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have : ∑ j, a j * ∑ i : Fin t, (∑ d, prev.2.1 i d * prev.2.2 d) * prev.2.1 i j = 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [show ∑ j, a j * ((∑ d, prev.2.1 i d * prev.2.2 d) * prev.2.1 i j) =
                (∑ d, prev.2.1 i d * prev.2.2 d) * ∑ j, prev.2.1 i j * a j by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring,
              gsDir_ortho hes _ i, mul_zero]
          rw [this, sub_zero]
        simp_rw [hdot1, hdot2]; ring
      rw [hcomm, ih]; simp [projOrtho1]

/-- Measurability of `rolloutState` in `(ξ, s, w)`. -/
theorem rolloutState_meas {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin t → ℝ) =>
        rolloutState P a.1.1 a.1.2 t ht a.2)
  | 0, _ =>
      (Measurable.of_eval fun i => Fin.elim0 i).prodMk
        ((Measurable.of_eval fun i => Fin.elim0 i).prodMk measurable_const)
  | t + 1, ht => by
      have hinit : Measurable (fun w : Fin (t + 1) → ℝ => Fin.init w) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      have hprev := (rolloutState_meas P t (Nat.le_of_succ_le ht)).comp
        (measurable_fst.prodMk (hinit.comp measurable_snd))
      have hy_prev : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) :=
        measurable_fst.comp hprev
      have hes_prev : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1) :=
        measurable_fst.comp (measurable_snd.comp hprev)
      have hxpar_prev : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.2) :=
        measurable_snd.comp (measurable_snd.comp hprev)
      have hu : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          P.queryDir ⟨t, ht⟩ a.1.1
            (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) :=
        (P.queryDir_meas ⟨t, ht⟩).comp ((measurable_fst.comp measurable_fst).prodMk hy_prev)
      have hup := projOrthoSeq_comp_meas hes_prev hu
      have hn2 : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          ∑ b : Fin (n * p), (projOrthoSeq
            (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) b) ^ 2) :=
        Finset.measurable_sum Finset.univ fun b _ => ((measurable_pi_apply b).comp hup).pow_const 2
      have ha := gsDir_comp_meas hes_prev hu
      have hsc : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          dirScale (gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1))) :=
        Measurable.ite (ha (measurableSet_singleton (0 : Fin (n * p) → ℝ)))
          measurable_const measurable_const
      have hc : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          dirScale (gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1)) *
            a.2 (Fin.last t) +
          ∑ b : Fin (n * p),
            gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
              (P.queryDir ⟨t, ht⟩ a.1.1
                (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) b *
              a.1.2 b) :=
        (hsc.mul ((measurable_pi_apply (Fin.last t)).comp measurable_snd)).add
          (Finset.measurable_sum Finset.univ fun b _ =>
            ((measurable_pi_apply b).comp ha).mul ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst)))
      have hy_new : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          (∑ b : Fin (n * p), P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1 b *
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.2 b) +
          gsNorm (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) *
            (dirScale (gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
              (P.queryDir ⟨t, ht⟩ a.1.1
                (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1)) *
              a.2 (Fin.last t) +
            ∑ b : Fin (n * p),
              gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
                (P.queryDir ⟨t, ht⟩ a.1.1
                  (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) b *
                a.1.2 b)) :=
        (Finset.measurable_sum Finset.univ fun b _ =>
          ((measurable_pi_apply b).comp hu).mul ((measurable_pi_apply b).comp hxpar_prev)).add
          ((Real.continuous_sqrt.measurable.comp hn2).mul hc)
      have hxpar_new : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.2 +
          (dirScale (gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1)) *
            a.2 (Fin.last t) +
          ∑ b : Fin (n * p),
            gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
              (P.queryDir ⟨t, ht⟩ a.1.1
                (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) b *
              a.1.2 b) •
          gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (P.queryDir ⟨t, ht⟩ a.1.1
              (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1)) :=
        hxpar_prev.add (hc.smul ha)
      have hes_new : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          Fin.snoc (α := fun _ => Fin (n * p) → ℝ)
            (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
            (gsDir (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
              (P.queryDir ⟨t, ht⟩ a.1.1
                (rolloutState P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1))) :=
        measurable_pi_iff.mpr fun i =>
          Fin.lastCases (by simp only [Fin.snoc_last]; exact ha)
            (fun j => by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hes_prev) i
      exact (measurable_snoc_na hy_prev hy_new).prodMk (hes_new.prodMk hxpar_new)

/-- Measure-preserving equivalence `Fin.snoc : (Fin t → ℝ) × ℝ → (Fin (t + 1) → ℝ)` for `gaussVec`. -/
private theorem measurePreserving_snoc_gaussVec (t : ℕ) :
    MeasurePreserving (fun p : (Fin t → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2)
      ((gaussVec t).prod (gaussianReal 0 1)) (gaussVec (t + 1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => gaussianReal 0 1) (Fin.last t)).symm
  have hswap := Measure.measurePreserving_swap (μ := gaussVec t) (ν := gaussianReal 0 1)
  have hcomp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => ℝ) (Fin.last t)).symm ∘ Prod.swap)
      ((gaussVec t).prod (gaussianReal 0 1)) (gaussVec (t + 1)) := h.comp hswap
  convert hcomp using 1
  ext ⟨w, x⟩ i
  refine Fin.lastCases ?_ ?_ i
  · simp [MeasurableEquiv.piFinSuccAbove]
  · intro j; simp [MeasurableEquiv.piFinSuccAbove]

theorem rolloutState_meas_fixed {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) (t : ℕ) (ht : t ≤ q) :
    Measurable (fun w : Fin t → ℝ => rolloutState P ξ s t ht w) :=
  (rolloutState_meas P t ht).comp ((measurable_const (a := (ξ, s))).prodMk measurable_id)

set_option maxHeartbeats 400000 in
/-- **Exact Gaussian Rollout Equivalence:** For every fixed `(ξ, s)` and `t ≤ q`,
the joint law of `(runPrefixStep P ξ (z + s) t, z + s)` under `z ~ N(0, I_{np})`
equals the joint law of `(y_t, x_par + projOrthoSeq es_t (z' + s))` under `(w, z') ~ N(0, I_t) ⊗ N(0, I_{np})`. -/
theorem rollout_law_eq {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      (gaussVec (n * p)).map (fun z => (runPrefixStep P ξ (z + s) t ht, z + s)) =
      ((gaussVec t).prod (gaussVec (n * p))).map (fun p =>
        let st := rolloutState P ξ s t ht p.1
        (st.1, st.2.2 + projOrthoSeq st.2.1 (p.2 + s))) := by
  intro t
  induction t with
  | zero =>
      intro _
      have h1 : (fun pq : (Fin 0 → ℝ) × (Fin (n * p) → ℝ) =>
          let st := rolloutState P ξ s 0 (Nat.zero_le q) pq.1
          (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) =
          (fun z : Fin (n * p) → ℝ => (Fin.elim0, z + s)) ∘ Prod.snd := by
        ext ⟨w, z⟩ <;> simp [rolloutState, projOrthoSeq]
      rw [h1, ← Measure.map_map (f := Prod.snd) (g := fun z : Fin (n * p) → ℝ => (Fin.elim0, z + s))
        ((measurable_pi_iff.mpr fun i => Fin.elim0 i).prodMk
        (measurable_id.add measurable_const)) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      rfl
  | succ t ih_fn =>
      intro ht
      have ih := ih_fn (Nat.le_of_succ_le ht)
      let stepMap : (Fin t → ℝ) × (Fin (n * p) → ℝ) → (Fin (t + 1) → ℝ) × (Fin (n * p) → ℝ) :=
        fun pq => (Fin.snoc pq.1 (∑ b : Fin (n * p), P.queryDir ⟨t, ht⟩ ξ pq.1 b * pq.2 b), pq.2)
      have hstep_meas : Measurable stepMap := by
        have hu : Measurable (fun pq : (Fin t → ℝ) × (Fin (n * p) → ℝ) => P.queryDir ⟨t, ht⟩ ξ pq.1) :=
          (P.queryDir_meas ⟨t, ht⟩).comp (measurable_const.prodMk measurable_fst)
        refine (measurable_snoc_na measurable_fst
          (Finset.measurable_sum Finset.univ fun b _ =>
            ((measurable_pi_apply b).comp hu).mul ((measurable_pi_apply b).comp measurable_snd))).prodMk
          measurable_snd
      have hm_pre : Measurable (fun z : Fin (n * p) → ℝ => (runPrefixStep P ξ (z + s) t (Nat.le_of_succ_le ht), z + s)) :=
        ((runPrefixStep_meas P t (Nat.le_of_succ_le ht)).comp
          (measurable_const.prodMk (measurable_id.add measurable_const))).prodMk
          (measurable_id.add measurable_const)
      have hlhs : (gaussVec (n * p)).map (fun z => (runPrefixStep P ξ (z + s) (t + 1) ht, z + s)) =
          ((gaussVec (n * p)).map (fun z => (runPrefixStep P ξ (z + s) t (Nat.le_of_succ_le ht), z + s))).map stepMap := by
        rw [Measure.map_map hstep_meas hm_pre]; rfl
      rw [hlhs, ih]
      -- Push `stepMap` through the IH rollout map
      have hm_ih : Measurable (fun pq : (Fin t → ℝ) × (Fin (n * p) → ℝ) =>
          let st := rolloutState P ξ s t (Nat.le_of_succ_le ht) pq.1
          (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) := by
        have hst : Measurable (fun pq : (Fin t → ℝ) × (Fin (n * p) → ℝ) =>
            rolloutState P ξ s t (Nat.le_of_succ_le ht) pq.1) :=
          (rolloutState_meas P t (Nat.le_of_succ_le ht)).comp
            ((measurable_const (a := (ξ, s))).prodMk measurable_fst)
        exact (measurable_fst.comp hst).prodMk
          ((measurable_snd.comp (measurable_snd.comp hst)).add
            (projOrthoSeq_comp_meas (measurable_fst.comp (measurable_snd.comp hst))
              (measurable_snd.add measurable_const)))
      rw [Measure.map_map hstep_meas hm_ih]
      -- Now compare the two maps on `((gaussVec t).prod (gaussVec (n * p)))` vs
      -- `((gaussVec (t + 1)).prod (gaussVec (n * p)))` via `Measure.ext` + Fubini + `gaussVec_ortho_split`!
      have hm_rhs_full : Measurable (fun pq : (Fin (t + 1) → ℝ) × (Fin (n * p) → ℝ) =>
          let st := rolloutState P ξ s (t + 1) ht pq.1
          (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) := by
        have hst : Measurable (fun pq : (Fin (t + 1) → ℝ) × (Fin (n * p) → ℝ) =>
            rolloutState P ξ s (t + 1) ht pq.1) :=
          (rolloutState_meas_fixed P ξ s (t + 1) ht).comp measurable_fst
        exact (measurable_fst.comp hst).prodMk
          ((measurable_snd.comp (measurable_snd.comp hst)).add
            (projOrthoSeq_comp_meas (measurable_fst.comp (measurable_snd.comp hst))
              (measurable_snd.add measurable_const)))
      -- Rewrite RHS using `measurePreserving_snoc_gaussVec t`
      have hmp_snoc := (measurePreserving_snoc_gaussVec t).prod (MeasurePreserving.id (gaussVec (n * p)))
      have hrhs_snoc : ((gaussVec (t + 1)).prod (gaussVec (n * p))).map (fun pq =>
            let st := rolloutState P ξ s (t + 1) ht pq.1
            (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) =
          (((gaussVec t).prod (gaussianReal 0 1)).prod (gaussVec (n * p))).map (fun pq =>
            let st := rolloutState P ξ s (t + 1) ht (Fin.snoc pq.1.1 pq.1.2)
            (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) := by
        rw [← hmp_snoc.map_eq, Measure.map_map hm_rhs_full hmp_snoc.measurable]; rfl
      rw [hrhs_snoc]
      -- Reassociate `((gaussVec t).prod (gaussianReal 0 1)).prod (gaussVec (n * p))` to
      -- `(gaussVec t).prod ((gaussianReal 0 1).prod (gaussVec (n * p)))`
      have hassoc := measurePreserving_prodAssoc (gaussVec t) (gaussianReal 0 1) (gaussVec (n * p))
      -- Compare on every measurable set `E` by `Measure.prod_apply`!
      have hm_rhs_snoc : Measurable (fun pq : ((Fin t → ℝ) × ℝ) × (Fin (n * p) → ℝ) =>
          let st := rolloutState P ξ s (t + 1) ht (Fin.snoc pq.1.1 pq.1.2)
          (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) := by
        have hst_snoc : Measurable (fun pq : ((Fin t → ℝ) × ℝ) × (Fin (n * p) → ℝ) =>
            rolloutState P ξ s (t + 1) ht (Fin.snoc pq.1.1 pq.1.2)) :=
          (rolloutState_meas_fixed P ξ s (t + 1) ht).comp
            (measurable_snoc_na (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
        exact (measurable_fst.comp hst_snoc).prodMk
          ((measurable_snd.comp (measurable_snd.comp hst_snoc)).add
            (projOrthoSeq_comp_meas (measurable_fst.comp (measurable_snd.comp hst_snoc))
              (measurable_snd.add measurable_const)))
      ext E hE
      rw [Measure.map_apply (hstep_meas.comp hm_ih) hE,
        Measure.map_apply hm_rhs_snoc hE,
        Measure.prod_apply ((hstep_meas.comp hm_ih) hE)]
      have hrhs_set : (((gaussVec t).prod (gaussianReal 0 1)).prod (gaussVec (n * p)))
          ((fun p : ((Fin t → ℝ) × ℝ) × (Fin (n * p) → ℝ) =>
            let st := rolloutState P ξ s (t + 1) ht (Fin.snoc p.1.1 p.1.2)
            (st.1, st.2.2 + projOrthoSeq st.2.1 (p.2 + s))) ⁻¹' E) =
          ∫⁻ w : Fin t → ℝ,
            ((gaussianReal 0 1).prod (gaussVec (n * p)))
              ((fun q : ℝ × (Fin (n * p) → ℝ) =>
                let st := rolloutState P ξ s (t + 1) ht (Fin.snoc w q.1)
                (st.1, st.2.2 + projOrthoSeq st.2.1 (q.2 + s))) ⁻¹' E) ∂(gaussVec t) := by
        have hpre_eq : ((fun p : ((Fin t → ℝ) × ℝ) × (Fin (n * p) → ℝ) =>
            let st := rolloutState P ξ s (t + 1) ht (Fin.snoc p.1.1 p.1.2)
            (st.1, st.2.2 + projOrthoSeq st.2.1 (p.2 + s))) ⁻¹' E) =
            MeasurableEquiv.prodAssoc ⁻¹'
              ((fun p : (Fin t → ℝ) × (ℝ × (Fin (n * p) → ℝ)) =>
                let st := rolloutState P ξ s (t + 1) ht (Fin.snoc p.1 p.2.1)
                (st.1, st.2.2 + projOrthoSeq st.2.1 (p.2.2 + s))) ⁻¹' E) := rfl
        have hm_assoc : Measurable (fun p : (Fin t → ℝ) × (ℝ × (Fin (n * p) → ℝ)) =>
            let st := rolloutState P ξ s (t + 1) ht (Fin.snoc p.1 p.2.1)
            (st.1, st.2.2 + projOrthoSeq st.2.1 (p.2.2 + s))) := by
          have hst_a : Measurable (fun p : (Fin t → ℝ) × (ℝ × (Fin (n * p) → ℝ)) =>
              rolloutState P ξ s (t + 1) ht (Fin.snoc p.1 p.2.1)) :=
            (rolloutState_meas_fixed P ξ s (t + 1) ht).comp
              (measurable_snoc_na measurable_fst (measurable_fst.comp measurable_snd))
          exact (measurable_fst.comp hst_a).prodMk
            ((measurable_snd.comp (measurable_snd.comp hst_a)).add
              (projOrthoSeq_comp_meas (measurable_fst.comp (measurable_snd.comp hst_a))
                ((measurable_snd.comp measurable_snd).add measurable_const)))
        rw [hpre_eq, ← Measure.map_apply hassoc.measurable (hm_assoc hE),
          hassoc.map_eq, Measure.prod_apply (hm_assoc hE)]
        rfl
      rw [hrhs_set]
      -- For each fixed `w : Fin t → ℝ`, both inner measures equal the pushforward of `gaussVec_ortho_split a`!
      refine lintegral_congr fun w => ?_
      set st := rolloutState P ξ s t (Nat.le_of_succ_le ht) w
      have hes : IsOrthoSeq st.2.1 := rolloutState_isOrthoSeq P ξ s t (Nat.le_of_succ_le ht) w
      set u := P.queryDir ⟨t, ht⟩ ξ st.1
      set a := gsDir st.2.1 u
      have ha_unit : isUnitOrZero a := gsDir_isUnitOrZero st.2.1 u
      have ha_ortho : ∀ i : Fin t, ∑ b : Fin (n * p), st.2.1 i b * a b = 0 := gsDir_ortho hes u
      let G : ℝ × (Fin (n * p) → ℝ) → (Fin (t + 1) → ℝ) × (Fin (n * p) → ℝ) := fun q =>
        let y_new := (∑ b : Fin (n * p), u b * st.2.2 b) +
          gsNorm st.2.1 u * (q.1 + ∑ b : Fin (n * p), a b * s b)
        let xpar_new := st.2.2 + (q.1 + ∑ b : Fin (n * p), a b * s b) • a
        (Fin.snoc st.1 y_new, xpar_new + projOrthoSeq st.2.1 (q.2 + projOrtho1 a s))
      have hG_meas : Measurable G := by
        have hy_m : Measurable (fun q : ℝ × (Fin (n * p) → ℝ) =>
            (∑ b : Fin (n * p), u b * st.2.2 b) +
              gsNorm st.2.1 u * (q.1 + ∑ b : Fin (n * p), a b * s b)) :=
          measurable_const.add (measurable_const.mul (measurable_fst.add measurable_const))
        have hx_m : Measurable (fun q : ℝ × (Fin (n * p) → ℝ) =>
            st.2.2 + (q.1 + ∑ b : Fin (n * p), a b * s b) • a +
              projOrthoSeq st.2.1 (q.2 + projOrtho1 a s)) :=
          (measurable_const.add ((measurable_fst.add measurable_const).smul measurable_const)).add
            (projOrthoSeq_comp_meas measurable_const (measurable_snd.add measurable_const))
        exact (measurable_snoc_na measurable_const hy_m).prodMk hx_m
      -- Check that LHS inner map is `G ∘ (fun z => (⟨a, z⟩, projOrtho1 a z))`
      have hL_eq : ∀ z : Fin (n * p) → ℝ,
          stepMap (st.1, st.2.2 + projOrthoSeq st.2.1 (z + s)) =
            G (∑ b : Fin (n * p), a b * z b, projOrtho1 a z) := by
        intro z
        refine Prod.ext ?_ ?_
        · dsimp only [stepMap, G]
          congr 1
          have hdot_proj : ∑ b : Fin (n * p), u b * projOrthoSeq st.2.1 (z + s) b =
              gsNorm st.2.1 u * ((∑ b : Fin (n * p), a b * z b) + ∑ b : Fin (n * p), a b * s b) := by
            rw [gsDir_inner_reconstruct st.2.1 u (projOrthoSeq st.2.1 (z + s))]
            have h0 : ∀ i : Fin t, ∑ b : Fin (n * p), st.2.1 i b * projOrthoSeq st.2.1 (z + s) b = 0 :=
              fun i => projOrthoSeq_inner_zero hes i (z + s)
            simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
            congr 1
            change ∑ b : Fin (n * p), a b * projOrthoSeq st.2.1 (z + s) b = _
            simp only [projOrthoSeq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              mul_sub, Finset.sum_sub_distrib]
            have hkill : ∑ b : Fin (n * p), a b * ∑ i : Fin t, (∑ c, st.2.1 i c * (z + s) c) * st.2.1 i b = 0 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [show ∑ b, a b * ((∑ c, st.2.1 i c * (z + s) c) * st.2.1 i b) =
                  (∑ c, st.2.1 i c * (z + s) c) * ∑ b, st.2.1 i b * a b by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring,
                ha_ortho i, mul_zero]
            rw [hkill, sub_zero]
            simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          exact congrArg (_ + ·) (hdot_proj.trans (mul_add _ _ _))
        · dsimp only [stepMap, G]
          have hlin : projOrthoSeq st.2.1 (projOrtho1 a z + projOrtho1 a s) =
              projOrthoSeq st.2.1 (z + s) - ((∑ b, a b * z b) + ∑ b, a b * s b) • a := by
            have hadd : projOrtho1 a z + projOrtho1 a s = projOrtho1 a (z + s) := by
              ext b; simp only [projOrtho1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                mul_add, Finset.sum_add_distrib]; ring
            rw [hadd, ← projOrthoSeq_snoc st.2.1 a (z + s) ha_ortho]
            ext b
            simp only [projOrthoSeq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, mul_add,
              Finset.sum_add_distrib]
            ring
          rw [hlin]; abel
      -- Check that RHS inner map is `G ∘ (fun q => (dirScale a * q.1, projOrtho1 a q.2))`
      have hR_eq : ∀ q : ℝ × (Fin (n * p) → ℝ),
          (let st1 := rolloutState P ξ s (t + 1) ht (Fin.snoc w q.1)
           (st1.1, st1.2.2 + projOrthoSeq st1.2.1 (q.2 + s))) =
            G (dirScale a * q.1, projOrtho1 a q.2) := by
        intro q
        have hinit : Fin.init (Fin.snoc (α := fun _ => ℝ) w q.1) = w := by simp
        have hlast : Fin.snoc (α := fun _ => ℝ) w q.1 (Fin.last t) = q.1 := by simp
        dsimp only [rolloutState, G]
        rw [hinit, hlast]
        refine Prod.ext rfl ?_
        have hproj_eq : projOrthoSeq (Fin.snoc st.2.1 a) (q.2 + s) =
            projOrthoSeq st.2.1 (projOrtho1 a q.2 + projOrtho1 a s) := by
          rw [projOrthoSeq_snoc st.2.1 a (q.2 + s) ha_ortho]
          congr 1; ext c
          simp only [projOrtho1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib]
          ring
        change st.2.2 + (dirScale a * q.1 + ∑ b, a b * s b) • a + projOrthoSeq (Fin.snoc st.2.1 a) (q.2 + s) = _
        rw [hproj_eq]
      have hsplit := gaussVec_ortho_split a ha_unit
      have hmap_eq : ((gaussVec (n * p)).map (fun z => (∑ b, a b * z b, projOrtho1 a z))).map G E =
          (((gaussianReal 0 1).prod (gaussVec (n * p))).map
            (fun q => (dirScale a * q.1, projOrtho1 a q.2))).map G E := by
        rw [hsplit]
      have hm1 : Measurable (fun z : Fin (n * p) → ℝ => (∑ b, a b * z b, projOrtho1 a z)) :=
        (Finset.measurable_sum Finset.univ fun b _ => measurable_const.mul (measurable_pi_apply b)).prodMk
          (measurable_id.sub
            ((Finset.measurable_sum Finset.univ fun b _ => measurable_const.mul (measurable_pi_apply b)).smul
              measurable_const))
      have hm2 : Measurable (fun q : ℝ × (Fin (n * p) → ℝ) => (dirScale a * q.1, projOrtho1 a q.2)) :=
        (measurable_const.mul measurable_fst).prodMk
          (measurable_snd.sub
            ((Finset.measurable_sum Finset.univ fun b _ =>
              measurable_const.mul ((measurable_pi_apply b).comp measurable_snd)).smul measurable_const))
      rw [Measure.map_map hG_meas hm1, Measure.map_map hG_meas hm2,
        Measure.map_apply (hG_meas.comp hm1) hE, Measure.map_apply (hG_meas.comp hm2) hE] at hmap_eq
      convert hmap_eq using 2
      · ext z; simp only [Set.mem_preimage, Function.comp_apply, ← hL_eq z]; rfl
      · ext q; simp only [Set.mem_preimage, Function.comp_apply, ← hR_eq q]

/-! ### Part 5: Shifted Gaussian Rollout Likelihood Ratio & Prefix TV Bound -/

/-- The adaptive shift vector `μ(ξ, w, s) : Fin q → ℝ` evaluated along the null rollout trajectory `w`:
at step `t`, `μ_t = ⟨a_t(ξ, w_{<t}), s⟩` where `a_t` is the `t`-th Gram--Schmidt direction. -/
def rolloutShift {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) (w : Fin q → ℝ)
    (t : Fin q) : ℝ :=
  let st := rolloutState P ξ 0 t.1 (Nat.le_of_lt t.2) (fun i : Fin t.1 => w ⟨i.1, lt_trans i.2 t.2⟩)
  let a := gsDir st.2.1 (P.queryDir t ξ st.1)
  ∑ b : Fin (n * p), a b * s b

/-- Forward triangular shift map `w ↦ w'` such that `rolloutState P ξ s t ht w = rolloutState P ξ 0 t ht w'`. -/
def rolloutShiftMap {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    (t : ℕ) → t ≤ q → (Fin t → ℝ) → (Fin t → ℝ)
  | 0, _, _ => Fin.elim0
  | t + 1, ht, w =>
      let w_prev := rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      let st := rolloutState P ξ 0 t (Nat.le_of_succ_le ht) w_prev
      let a := gsDir st.2.1 (P.queryDir ⟨t, ht⟩ ξ st.1)
      Fin.snoc w_prev (w (Fin.last t) + ∑ b : Fin (n * p), a b * s b)

theorem rolloutState_eq_null_shiftMap {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q) (w : Fin t → ℝ),
      rolloutState P ξ s t ht w = rolloutState P ξ 0 t ht (rolloutShiftMap P ξ s t ht w)
  | 0, _, _ => rfl
  | t + 1, ht, w => by
      have ih := rolloutState_eq_null_shiftMap P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      unfold rolloutState rolloutShiftMap
      simp only [Fin.init_snoc, Fin.snoc_last, ← ih]
      set prev := rolloutState P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)
      set u := P.queryDir ⟨t, ht⟩ ξ prev.1
      set a := gsDir prev.2.1 u
      have hsc : dirScale a * (w (Fin.last t) + ∑ b : Fin (n * p), a b * s b) +
          ∑ b : Fin (n * p), a b * (0 : Fin (n * p) → ℝ) b =
          dirScale a * w (Fin.last t) + ∑ b : Fin (n * p), a b * s b := by
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_add, dirScale_mul_inner]
      rw [hsc]

/-- Likelihood ratio `L(ξ, s, w) = ∏_{i < t} exp(μ_i w_i - μ_i^2 / 2)` for the triangular shift. -/
def rolloutLR {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    (t : ℕ) → t ≤ q → (Fin t → ℝ) → ℝ
  | 0, _, _ => 1
  | t + 1, ht, w =>
      let st := rolloutState P ξ 0 t (Nat.le_of_succ_le ht) (Fin.init w)
      let a := gsDir st.2.1 (P.queryDir ⟨t, ht⟩ ξ st.1)
      let μ := ∑ b : Fin (n * p), a b * s b
      rolloutLR P ξ s t (Nat.le_of_succ_le ht) (Fin.init w) *
        Real.exp (μ * w (Fin.last t) - μ ^ 2 / 2)

theorem rolloutLR_pos {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q) (w : Fin t → ℝ), 0 < rolloutLR P ξ s t ht w
  | 0, _, _ => zero_lt_one
  | t + 1, ht, w =>
      mul_pos (rolloutLR_pos P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)) (Real.exp_pos _)

/-- Measurability of `rolloutLR` in `((ξ, s), w)`. -/
theorem rolloutLR_meas {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin t → ℝ) =>
        rolloutLR P a.1.1 a.1.2 t ht a.2)
  | 0, _ => measurable_const
  | t + 1, ht => by
      have hinit : Measurable (fun w : Fin (t + 1) → ℝ => Fin.init w) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      have hlr := (rolloutLR_meas P t (Nat.le_of_succ_le ht)).comp
        (measurable_fst.prodMk (hinit.comp measurable_snd))
      have hst : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          rolloutState P a.1.1 0 t (Nat.le_of_succ_le ht) (Fin.init a.2)) :=
        (rolloutState_meas P t (Nat.le_of_succ_le ht)).comp
          (((measurable_fst.comp measurable_fst).prodMk (measurable_const (a := (0 : Fin (n * p) → ℝ)))).prodMk
            (hinit.comp measurable_snd))
      have hy := measurable_fst.comp hst
      have hes := measurable_fst.comp (measurable_snd.comp hst)
      have hu := (P.queryDir_meas ⟨t, ht⟩).comp ((measurable_fst.comp measurable_fst).prodMk hy)
      have ha := gsDir_comp_meas hes hu
      have hμ : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          ∑ b : Fin (n * p),
            gsDir (rolloutState P a.1.1 0 t (Nat.le_of_succ_le ht) (Fin.init a.2)).2.1
              (P.queryDir ⟨t, ht⟩ a.1.1
                (rolloutState P a.1.1 0 t (Nat.le_of_succ_le ht) (Fin.init a.2)).1) b *
              a.1.2 b) :=
        Finset.measurable_sum Finset.univ fun b _ =>
          ((measurable_pi_apply b).comp ha).mul ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst))
      exact hlr.mul (Real.measurable_exp.comp
        ((hμ.mul ((measurable_pi_apply (Fin.last t)).comp measurable_snd)).sub ((hμ.pow_const 2).div_const 2)))

/-- Measurability of `rolloutShiftMap` in `((ξ, s), w)`. -/
theorem rolloutShiftMap_meas {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin t → ℝ) =>
        rolloutShiftMap P a.1.1 a.1.2 t ht a.2)
  | 0, _ => Measurable.of_eval fun i => Fin.elim0 i
  | t + 1, ht => by
      have hinit : Measurable (fun w : Fin (t + 1) → ℝ => Fin.init w) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      have hprev := (rolloutShiftMap_meas P t (Nat.le_of_succ_le ht)).comp
        (measurable_fst.prodMk (hinit.comp measurable_snd))
      have hst : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          rolloutState P a.1.1 0 t (Nat.le_of_succ_le ht)
            (rolloutShiftMap P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2))) :=
        (rolloutState_meas P t (Nat.le_of_succ_le ht)).comp
          (((measurable_fst.comp measurable_fst).prodMk (measurable_const (a := (0 : Fin (n * p) → ℝ)))).prodMk hprev)
      have hy := measurable_fst.comp hst
      have hes := measurable_fst.comp (measurable_snd.comp hst)
      have hu := (P.queryDir_meas ⟨t, ht⟩).comp ((measurable_fst.comp measurable_fst).prodMk hy)
      have ha := gsDir_comp_meas hes hu
      have hμ : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × (Fin (t + 1) → ℝ) =>
          ∑ b : Fin (n * p),
            gsDir (rolloutState P a.1.1 0 t (Nat.le_of_succ_le ht)
                (rolloutShiftMap P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2))).2.1
              (P.queryDir ⟨t, ht⟩ a.1.1
                (rolloutState P a.1.1 0 t (Nat.le_of_succ_le ht)
                  (rolloutShiftMap P a.1.1 a.1.2 t (Nat.le_of_succ_le ht) (Fin.init a.2))).1) b *
              a.1.2 b) :=
        Finset.measurable_sum Finset.univ fun b _ =>
          ((measurable_pi_apply b).comp ha).mul ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst))
      exact measurable_snoc_na hprev (((measurable_pi_apply (Fin.last t)).comp measurable_snd).add hμ)

/-- 1D Gaussian shift density: `(gaussianReal 0 1).map (· + μ) = (gaussianReal 0 1).withDensity (fun x => ofReal (exp(μ x - μ^2/2)))`. -/
private theorem gaussianReal_shift_withDensity (μ : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ => x + μ) =
      (gaussianReal 0 1).withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2))) := by
  rw [gaussianReal_map_add_const, zero_add,
    gaussianReal_of_var_ne_zero μ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  ext E hE
  have hm_exp : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_id).sub measurable_const))
  rw [withDensity_apply _ hE, withDensity_apply _ hE,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1) hm_exp hE]
  refine setLIntegral_congr_fun hE (fun x _ => ?_)
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem rolloutShiftMap_meas_fixed {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) (t : ℕ) (ht : t ≤ q) :
    Measurable (rolloutShiftMap P ξ s t ht) :=
  (rolloutShiftMap_meas P t ht).comp ((measurable_const (a := (ξ, s))).prodMk measurable_id)

theorem rolloutLR_meas_fixed {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) (t : ℕ) (ht : t ≤ q) :
    Measurable (rolloutLR P ξ s t ht) :=
  (rolloutLR_meas P t ht).comp ((measurable_const (a := (ξ, s))).prodMk measurable_id)

/-- The pushforward of `gaussVec t` under `rolloutShiftMap P ξ s t ht` has exact density `rolloutLR P ξ s t ht`. -/
theorem rolloutShiftMap_withDensity {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      (gaussVec t).map (rolloutShiftMap P ξ s t ht) =
      (gaussVec t).withDensity (fun w => ENNReal.ofReal (rolloutLR P ξ s t ht w)) := by
  intro t
  induction t with
  | zero =>
      intro _
      have h1 : rolloutShiftMap P ξ s 0 (Nat.zero_le q) = id := by
        ext w i; exact Fin.elim0 i
      simp [h1, rolloutLR]
  | succ t ih_fn =>
      intro ht
      have ih := ih_fn (Nat.le_of_succ_le ht)
      have hmp := measurePreserving_snoc_gaussVec t
      ext E hE
      classical
      have hm_sh : Measurable (rolloutShiftMap P ξ s (t + 1) ht) :=
        rolloutShiftMap_meas_fixed P ξ s (t + 1) ht
      have hm_lr : Measurable (fun w : Fin (t + 1) → ℝ =>
          ENNReal.ofReal (rolloutLR P ξ s (t + 1) ht w)) :=
        ENNReal.measurable_ofReal.comp (rolloutLR_meas_fixed P ξ s (t + 1) ht)
      rw [Measure.map_apply hm_sh hE, withDensity_apply _ hE, ← hmp.map_eq,
        Measure.map_apply hmp.measurable (hm_sh hE),
        setLIntegral_map hE hm_lr hmp.measurable]
      -- Compute LHS via `Measure.prod_apply` and `ih`
      let μ_fn : (Fin t → ℝ) → ℝ := fun w0 =>
        let st := rolloutState P ξ 0 t (Nat.le_of_succ_le ht) w0
        ∑ b : Fin (n * p), gsDir st.2.1 (P.queryDir ⟨t, ht⟩ ξ st.1) b * s b
      have hμ_meas : Measurable μ_fn := by
        have hst : Measurable (fun w0 : Fin t → ℝ => rolloutState P ξ 0 t (Nat.le_of_succ_le ht) w0) :=
          (rolloutState_meas P t (Nat.le_of_succ_le ht)).comp
            ((measurable_const (a := (ξ, (0 : Fin (n * p) → ℝ)))).prodMk measurable_id)
        have ha := gsDir_comp_meas (measurable_fst.comp (measurable_snd.comp hst))
          ((P.queryDir_meas ⟨t, ht⟩).comp ((measurable_const (a := ξ)).prodMk (measurable_fst.comp hst)))
        exact Finset.measurable_sum Finset.univ fun b _ => ((measurable_pi_apply b).comp ha).mul measurable_const
      -- LHS = ∫⁻ w0, (gaussianReal 0 1) {x | snoc (shiftMap w0) (x + μ(shiftMap w0)) ∈ E}
      have hlhs : ((gaussVec t).prod (gaussianReal 0 1))
          ((fun p : (Fin t → ℝ) × ℝ => Fin.snoc p.1 p.2) ⁻¹' (rolloutShiftMap P ξ s (t + 1) ht ⁻¹' E)) =
          ∫⁻ w0 : Fin t → ℝ,
            ((gaussianReal 0 1).map (fun x => x + μ_fn (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) w0)))
              {x : ℝ | Fin.snoc (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) w0) x ∈ E} ∂(gaussVec t) := by
        rw [Measure.prod_apply (hmp.measurable (hm_sh hE))]
        refine lintegral_congr fun w0 => ?_
        have hsec_m : MeasurableSet {x : ℝ | Fin.snoc (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) w0) x ∈ E} :=
          (measurable_snoc_na measurable_const measurable_id) hE
        have hadd_m : Measurable (fun x : ℝ => x + μ_fn (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) w0)) :=
          measurable_id.add measurable_const
        rw [Measure.map_apply hadd_m hsec_m]
        congr 1; ext x
        simp [rolloutShiftMap, Fin.init_snoc, Fin.snoc_last, μ_fn]
      rw [hlhs]
      -- Apply `ih` to pull `rolloutShiftMap P ξ s t` into `rolloutLR P ξ s t`
      have hm_sh_prev : Measurable (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht)) :=
        rolloutShiftMap_meas_fixed P ξ s t (Nat.le_of_succ_le ht)
      let g_outer : (Fin t → ℝ) → ℝ≥0∞ := fun w0 =>
        ((gaussianReal 0 1).map (fun x => x + μ_fn w0)) {x : ℝ | Fin.snoc w0 x ∈ E}
      have hg_eq : ∀ w0 : Fin t → ℝ, g_outer w0 =
          ∫⁻ x : ℝ, (if Fin.snoc w0 x ∈ E then ENNReal.ofReal (Real.exp (μ_fn w0 * x - (μ_fn w0) ^ 2 / 2)) else 0)
            ∂(gaussianReal 0 1) := by
        intro w0
        dsimp only [g_outer]
        have hsec_m : MeasurableSet {x : ℝ | Fin.snoc w0 x ∈ E} :=
          (measurable_snoc_na measurable_const measurable_id) hE
        rw [gaussianReal_shift_withDensity (μ_fn w0),
          withDensity_apply _ hsec_m, ← lintegral_indicator hsec_m]
        refine lintegral_congr fun x => by by_cases hx : Fin.snoc w0 x ∈ E <;> simp [hx]
      have hg_meas : Measurable g_outer := by
        have hfun : g_outer = fun w0 =>
            ∫⁻ x : ℝ, (if Fin.snoc w0 x ∈ E then
              ENNReal.ofReal (Real.exp (μ_fn w0 * x - (μ_fn w0) ^ 2 / 2)) else 0) ∂(gaussianReal 0 1) :=
          funext hg_eq
        rw [hfun]
        have hm_pair : Measurable (fun p : (Fin t → ℝ) × ℝ =>
            if Fin.snoc p.1 p.2 ∈ E then
              ENNReal.ofReal (Real.exp (μ_fn p.1 * p.2 - (μ_fn p.1) ^ 2 / 2)) else 0) :=
          Measurable.ite (hmp.measurable hE)
            (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (((hμ_meas.comp measurable_fst).mul measurable_snd).sub
                (((hμ_meas.comp measurable_fst).pow_const 2).div_const 2))))
            measurable_const
        exact Measurable.lintegral_prod_right' hm_pair
      have hchange : ∫⁻ w0 : Fin t → ℝ, g_outer (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) w0) ∂(gaussVec t) =
          ∫⁻ w0 : Fin t → ℝ, g_outer w0 * ENNReal.ofReal (rolloutLR P ξ s t (Nat.le_of_succ_le ht) w0) ∂(gaussVec t) := by
        have hm_lr_prev : Measurable (fun w : Fin t → ℝ =>
            ENNReal.ofReal (rolloutLR P ξ s t (Nat.le_of_succ_le ht) w)) :=
          ENNReal.measurable_ofReal.comp (rolloutLR_meas_fixed P ξ s t (Nat.le_of_succ_le ht))
        rw [← lintegral_map hg_meas hm_sh_prev, ih,
          lintegral_withDensity_eq_lintegral_mul _ hm_lr_prev hg_meas]
        refine lintegral_congr fun w0 => mul_comm _ _
      change ∫⁻ w0, g_outer (rolloutShiftMap P ξ s t (Nat.le_of_succ_le ht) w0) ∂(gaussVec t) = _
      rw [hchange]
      -- Compute RHS via `lintegral_prod`
      rw [← lintegral_indicator (hmp.measurable hE),
        lintegral_prod (fun x : (Fin t → ℝ) × ℝ =>
          ((fun p : (Fin t → ℝ) × ℝ => Fin.snoc p.1 p.2) ⁻¹' E).indicator
            (fun x => ENNReal.ofReal (rolloutLR P ξ s (t + 1) ht (Fin.snoc x.1 x.2))) x)
          ((hm_lr.comp hmp.measurable).indicator (hmp.measurable hE)).aemeasurable]
      refine lintegral_congr fun w0 => ?_
      rw [hg_eq w0, ← lintegral_mul_const _ (by
        exact Measurable.ite ((measurable_snoc_na measurable_const measurable_id) hE)
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            ((measurable_const.mul measurable_id).sub measurable_const))) measurable_const)]
      refine lintegral_congr fun x => ?_
      by_cases hx : Fin.snoc w0 x ∈ E
      · simp [hx, rolloutLR, Fin.init_snoc, Fin.snoc_last, μ_fn,
          ENNReal.ofReal_mul (rolloutLR_pos P ξ s t (Nat.le_of_succ_le ht) w0).le, mul_comm]
      · simp [hx, Set.indicator_of_notMem (show (w0, x) ∉ (fun p : (Fin t → ℝ) × ℝ => Fin.snoc p.1 p.2) ⁻¹' E from hx)]

/-- Exact KL expectation of `-log (rolloutLR)` over `w ~ gaussVec t`:
`∫ w, -log (rolloutLR P ξ s t ht w) ∂(gaussVec t) = (1/2) * ∑_{i < t} E[μ_i^2]`. -/
theorem rolloutLR_neg_log_integral {n p q r D : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : AdaptiveProtocol n p q r D Ξ) (ξ : Ξ) (s : Fin (n * p) → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Integrable (fun w : Fin t → ℝ => Real.log (rolloutLR P ξ s t ht w)) (gaussVec t) ∧
      ∫ w : Fin t → ℝ, -Real.log (rolloutLR P ξ s t ht w) ∂(gaussVec t) =
        (1 / 2 : ℝ) * ∑ i : Fin t,
          ∫ w : Fin t → ℝ,
            (∑ b : Fin (n * p),
              gsDir (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 ht))
                (fun j : Fin i.1 => w ⟨j.1, lt_trans j.2 i.2⟩)).2.1
                (P.queryDir ⟨i.1, lt_of_lt_of_le i.2 ht⟩ ξ
                  (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 ht))
                    (fun j : Fin i.1 => w ⟨j.1, lt_trans j.2 i.2⟩)).1) b * s b) ^ 2 ∂(gaussVec t) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨by simp [rolloutLR], by simp [rolloutLR]⟩
  | succ t ih_fn =>
      intro ht
      obtain ⟨ih_int, ih_eq⟩ := ih_fn (Nat.le_of_succ_le ht)
      have hmp := measurePreserving_snoc_gaussVec t
      let μ_fn : (Fin t → ℝ) → ℝ := fun w0 =>
        let st := rolloutState P ξ 0 t (Nat.le_of_succ_le ht) w0
        ∑ b : Fin (n * p), gsDir st.2.1 (P.queryDir ⟨t, ht⟩ ξ st.1) b * s b
      -- `|μ_fn w0| ≤ ‖s‖₂` by Cauchy--Schwarz and `‖a‖₂ ≤ 1`!
      have hμ_bdd : ∀ w0 : Fin t → ℝ, |μ_fn w0| ≤ Real.sqrt (∑ b : Fin (n * p), (s b) ^ 2) := by
        intro w0
        set st := rolloutState P ξ 0 t (Nat.le_of_succ_le ht) w0
        set a := gsDir st.2.1 (P.queryDir ⟨t, ht⟩ ξ st.1)
        have ha1 : ∑ b : Fin (n * p), (a b) ^ 2 ≤ 1 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero _ _)
        have hcs : (∑ b : Fin (n * p), a b * s b) ^ 2 ≤
            (∑ b : Fin (n * p), (a b) ^ 2) * (∑ b : Fin (n * p), (s b) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a s
        have hsq : (μ_fn w0) ^ 2 ≤ ∑ b : Fin (n * p), (s b) ^ 2 := by
          dsimp only [μ_fn]
          calc (∑ b, a b * s b) ^ 2 ≤ (∑ b, (a b) ^ 2) * (∑ b, (s b) ^ 2) := hcs
            _ ≤ 1 * (∑ b, (s b) ^ 2) :=
                mul_le_mul_of_nonneg_right ha1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∑ b, (s b) ^ 2 := one_mul _
        exact Real.abs_le_sqrt hsq
      have hμ_meas : Measurable μ_fn := by
        have hst : Measurable (fun w0 : Fin t → ℝ => rolloutState P ξ 0 t (Nat.le_of_succ_le ht) w0) :=
          (rolloutState_meas P t (Nat.le_of_succ_le ht)).comp
            ((measurable_const (a := (ξ, (0 : Fin (n * p) → ℝ)))).prodMk measurable_id)
        have ha := gsDir_comp_meas (measurable_fst.comp (measurable_snd.comp hst))
          ((P.queryDir_meas ⟨t, ht⟩).comp ((measurable_const (a := ξ)).prodMk (measurable_fst.comp hst)))
        exact Finset.measurable_sum Finset.univ fun b _ => ((measurable_pi_apply b).comp ha).mul measurable_const
      -- Pull back to `(gaussVec t).prod (gaussianReal 0 1)` via `hmp`
      have hlog_eq : ∀ p : (Fin t → ℝ) × ℝ,
          Real.log (rolloutLR P ξ s (t + 1) ht (Fin.snoc p.1 p.2)) =
          Real.log (rolloutLR P ξ s t (Nat.le_of_succ_le ht) p.1) +
            (μ_fn p.1 * p.2 - (μ_fn p.1) ^ 2 / 2) := by
        intro p
        simp only [rolloutLR, Fin.init_snoc, Fin.snoc_last, μ_fn]
        rw [Real.log_mul (rolloutLR_pos P ξ s t (Nat.le_of_succ_le ht) p.1).ne' (Real.exp_pos _).ne',
          Real.log_exp]
      have hμ_int : Integrable μ_fn (gaussVec t) :=
        Integrable.of_bound hμ_meas.aestronglyMeasurable (Real.sqrt (∑ b, (s b) ^ 2))
          (Filter.Eventually.of_forall fun w0 => by rw [Real.norm_eq_abs]; exact hμ_bdd w0)
      have hμ2_int : Integrable (fun w0 => (μ_fn w0) ^ 2 / 2) (gaussVec t) :=
        Integrable.of_bound ((hμ_meas.pow_const 2).div_const 2).aestronglyMeasurable
          ((∑ b, (s b) ^ 2) / 2)
          (Filter.Eventually.of_forall fun w0 => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hμ_bdd w0) 2
            rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
            linarith)
      have hx_int : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      have hprod_int : Integrable (fun p : (Fin t → ℝ) × ℝ =>
          Real.log (rolloutLR P ξ s (t + 1) ht (Fin.snoc p.1 p.2)))
          ((gaussVec t).prod (gaussianReal 0 1)) := by
        simp_rw [hlog_eq]
        exact (ih_int.comp_fst _).add ((hμ_int.mul_prod hx_int).sub (hμ2_int.comp_fst _))
      have hfull_int : Integrable (fun w : Fin (t + 1) → ℝ => Real.log (rolloutLR P ξ s (t + 1) ht w))
          (gaussVec (t + 1)) := by
        rw [← hmp.map_eq]
        have hm_log : Measurable (fun w : Fin (t + 1) → ℝ => Real.log (rolloutLR P ξ s (t + 1) ht w)) :=
          Real.measurable_log.comp (rolloutLR_meas_fixed P ξ s (t + 1) ht)
        exact (integrable_map_measure hm_log.aestronglyMeasurable hmp.measurable.aemeasurable).mpr hprod_int
      refine ⟨hfull_int, ?_⟩
      -- Compute the integral via `hmp` and `integral_prod`
      have hlhs : ∫ w : Fin (t + 1) → ℝ, -Real.log (rolloutLR P ξ s (t + 1) ht w) ∂(gaussVec (t + 1)) =
          ∫ p : (Fin t → ℝ) × ℝ, -Real.log (rolloutLR P ξ s (t + 1) ht (Fin.snoc p.1 p.2))
            ∂((gaussVec t).prod (gaussianReal 0 1)) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hfull_int.neg.aestronglyMeasurable)]
      rw [hlhs]
      simp_rw [hlog_eq, neg_add, neg_sub]
      have h_a : Integrable (fun p : (Fin t → ℝ) × ℝ =>
          -Real.log (rolloutLR P ξ s t (Nat.le_of_succ_le ht) p.1)) ((gaussVec t).prod (gaussianReal 0 1)) :=
        ih_int.neg.comp_fst _
      have h_b1 : Integrable (fun p : (Fin t → ℝ) × ℝ => (μ_fn p.1) ^ 2 / 2)
          ((gaussVec t).prod (gaussianReal 0 1)) := hμ2_int.comp_fst _
      have h_b2 : Integrable (fun p : (Fin t → ℝ) × ℝ => μ_fn p.1 * p.2)
          ((gaussVec t).prod (gaussianReal 0 1)) := hμ_int.mul_prod hx_int
      have h_b : Integrable (fun p : (Fin t → ℝ) × ℝ => (μ_fn p.1) ^ 2 / 2 - μ_fn p.1 * p.2)
          ((gaussVec t).prod (gaussianReal 0 1)) := h_b1.sub h_b2
      rw [integral_add h_a h_b, integral_sub h_b1 h_b2,
        integral_prod_mul (f := μ_fn) (g := fun x : ℝ => x)]
      have hmean0 : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by simp
      rw [hmean0, mul_zero, sub_zero]
      have h1 : ∫ p : (Fin t → ℝ) × ℝ, -Real.log (rolloutLR P ξ s t (Nat.le_of_succ_le ht) p.1)
          ∂((gaussVec t).prod (gaussianReal 0 1)) =
          ∫ w0 : Fin t → ℝ, -Real.log (rolloutLR P ξ s t (Nat.le_of_succ_le ht) w0) ∂(gaussVec t) := by
        rw [integral_prod _ h_a]; simp
      have h2 : ∫ p : (Fin t → ℝ) × ℝ, (μ_fn p.1) ^ 2 / 2 ∂((gaussVec t).prod (gaussianReal 0 1)) =
          (1 / 2 : ℝ) * ∫ w0 : Fin t → ℝ, (μ_fn w0) ^ 2 ∂(gaussVec t) := by
        rw [integral_prod _ (hμ2_int.comp_fst _)]
        simp only [integral_const, probReal_univ, one_smul]
        rw [show (fun w0 => (μ_fn w0) ^ 2 / 2) = fun w0 => (1 / 2 : ℝ) * (μ_fn w0) ^ 2 by ext; ring,
          integral_const_mul]
      rw [h1, h2, ih_eq, ← mul_add, Fin.sum_univ_castSucc]
      congr 1
      -- Match each `i : Fin t` and `Fin.last t` under `gaussVec (t + 1)` vs `gaussVec t`
      have hpull_t : ∀ (f0 : (Fin t → ℝ) → ℝ), Measurable f0 →
          (∃ K, ∀ w0, |f0 w0| ≤ K) →
          ∫ w0 : Fin t → ℝ, f0 w0 ∂(gaussVec t) =
          ∫ w : Fin (t + 1) → ℝ, f0 (Fin.init w) ∂(gaussVec (t + 1)) := by
        intro f0 hf0 ⟨K, hK⟩
        have hinit_m : Measurable (fun w : Fin (t + 1) → ℝ => Fin.init w) :=
          Measurable.of_eval fun i => measurable_pi_apply i.castSucc
        have hf0_init : Measurable (fun w : Fin (t + 1) → ℝ => f0 (Fin.init w)) := hf0.comp hinit_m
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf0_init.aestronglyMeasurable]
        have hint : Integrable (fun p : (Fin t → ℝ) × ℝ => f0 p.1) ((gaussVec t).prod (gaussianReal 0 1)) :=
          Integrable.of_bound (hf0.comp measurable_fst).aestronglyMeasurable (max K 0)
            (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact (hK p.1).trans (le_max_left _ _))
        simp_rw [Fin.init_snoc]
        rw [integral_prod _ hint]; simp
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        let gi : (Fin t → ℝ) → ℝ := fun w0 =>
          (∑ b : Fin (n * p),
            gsDir (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
              (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
              (P.queryDir ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩ ξ
                (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
                  (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)).1) b * s b) ^ 2
        have hgi_m : Measurable gi := by
          have hproj : Measurable (fun w0 : Fin t → ℝ => fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩) :=
            Measurable.of_eval fun j => measurable_pi_apply _
          have hst : Measurable (fun w0 : Fin t → ℝ =>
              rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
                (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)) :=
            (rolloutState_meas P i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))).comp
              ((measurable_const (a := (ξ, (0 : Fin (n * p) → ℝ)))).prodMk hproj)
          have ha := gsDir_comp_meas (measurable_fst.comp (measurable_snd.comp hst))
            ((P.queryDir_meas ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩).comp
              ((measurable_const (a := ξ)).prodMk (measurable_fst.comp hst)))
          exact (Finset.measurable_sum Finset.univ fun b _ =>
            ((measurable_pi_apply b).comp ha).mul measurable_const).pow_const 2
        have hgi_bdd : ∃ K, ∀ w0, |gi w0| ≤ K := by
          refine ⟨∑ b : Fin (n * p), (s b) ^ 2, fun w0 => ?_⟩
          rw [abs_of_nonneg (sq_nonneg _)]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (gsDir (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
              (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
              (P.queryDir ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩ ξ
                (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
                  (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)).1)) s
          have ha1 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero
            (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
              (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
            (P.queryDir ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)⟩ ξ
              (rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_succ_le ht)))
                (fun j : Fin i.1 => w0 ⟨j.1, lt_trans j.2 i.2⟩)).1))
          exact hcs.trans ((mul_le_mul_of_nonneg_right ha1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _))
        exact hpull_t gi hgi_m hgi_bdd
      · exact hpull_t (fun w0 => (μ_fn w0) ^ 2) (hμ_meas.pow_const 2)
          ⟨∑ b : Fin (n * p), (s b) ^ 2, fun w0 => by
            rw [abs_of_nonneg (sq_nonneg _)]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hμ_bdd w0) 2
            rwa [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1⟩

/-- **Prefix TV Bound (Eq. (20)):** The total variation distance between the raw null rollout
`((ξ, W), (g, v))` and the shifted rollout `((ξ, rolloutShiftMap P ξ S q W), (g, v))` is at most
`(1 / 2) √(q λ / p)`. -/
theorem prefix_raw_tv_bound {n p k q r D : ℕ} {lam : ℝ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlam : 0 ≤ lam)
    (P : AdaptiveProtocol n p q r D Ξ) :
    tvDist
      ((P.seedLaw.prod (gaussVec q)).prod (shiftLaw n p k hkp))
      (((P.seedLaw.prod (gaussVec q)).prod (shiftLaw n p k hkp)).map
        (fun a => ((a.1.1, rolloutShiftMap P a.1.1 (flattenLinear n p (shiftMat lam a.2.1 a.2.2)) q le_rfl a.1.2), a.2))) ≤
      (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * lam / (p : ℝ)) := by
  let μ0 := (P.seedLaw.prod (gaussVec q)).prod (shiftLaw n p k hkp)
  let shiftFn : (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) →
      (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) :=
    fun a => ((a.1.1, rolloutShiftMap P a.1.1 (flattenLinear n p (shiftMat lam a.2.1 a.2.2)) q le_rfl a.1.2), a.2)
  let L : (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) → ℝ :=
    fun a => rolloutLR P a.1.1 (flattenLinear n p (shiftMat lam a.2.1 a.2.2)) q le_rfl a.1.2
  have hshift_mat_m : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      flattenLinear n p (shiftMat lam gv.1 gv.2)) :=
    (flattenLinear_measurable n p).comp (Measurable.of_eval fun ia =>
      ((measurable_const.mul ((measurable_pi_apply ia.1).comp measurable_fst)).mul
        ((measurable_of_countable fun v : SpikeIndex p k => spikeVector v ia.2).comp measurable_snd)))
  have hsh_meas : Measurable shiftFn := by
    refine ((measurable_fst.comp measurable_fst).prodMk ?_).prodMk measurable_snd
    exact (rolloutShiftMap_meas P q le_rfl).comp
      (((measurable_fst.comp measurable_fst).prodMk (hshift_mat_m.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
  have hL_meas : Measurable L :=
    (rolloutLR_meas P q le_rfl).comp
      (((measurable_fst.comp measurable_fst).prodMk (hshift_mat_m.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
  have hL_pos : ∀ a, 0 < L a := fun a => rolloutLR_pos P _ _ q le_rfl _
  -- Step 1: `μ0.map shiftFn = μ0.withDensity (fun a => ENNReal.ofReal (L a))`
  have hwd : μ0.map shiftFn = μ0.withDensity (fun a => ENNReal.ofReal (L a)) := by
    ext E hE
    rw [Measure.map_apply hsh_meas hE, withDensity_apply _ hE]
    -- Use `Measure.prod_apply_symm` (integrate over `gv`, then `ξ`, then `w`)
    rw [Measure.prod_apply_symm (hsh_meas hE), ← lintegral_indicator hE]
    dsimp only [μ0]
    rw [lintegral_prod_symm (fun a => E.indicator (fun a => ENNReal.ofReal (L a)) a)
      ((ENNReal.measurable_ofReal.comp hL_meas).indicator hE).aemeasurable]
    refine lintegral_congr fun gv => ?_
    set s := flattenLinear n p (shiftMat lam gv.1 gv.2)
    have hE_gv : MeasurableSet {p1 : Ξ × (Fin q → ℝ) | (p1, gv) ∈ E} :=
      (measurable_id.prodMk measurable_const) hE
    have hpre_gv : (fun p1 : Ξ × (Fin q → ℝ) => (p1, gv)) ⁻¹' (shiftFn ⁻¹' E) =
        {p1 : Ξ × (Fin q → ℝ) | ((p1.1, rolloutShiftMap P p1.1 s q le_rfl p1.2), gv) ∈ E} := rfl
    have hset_m : MeasurableSet {p1 : Ξ × (Fin q → ℝ) | ((p1.1, rolloutShiftMap P p1.1 s q le_rfl p1.2), gv) ∈ E} :=
      (measurable_fst.prodMk ((rolloutShiftMap_meas P q le_rfl).comp
        ((measurable_fst.prodMk (measurable_const (a := s))).prodMk measurable_snd))) hE_gv
    rw [hpre_gv, Measure.prod_apply hset_m,
      lintegral_prod (fun x : Ξ × (Fin q → ℝ) => E.indicator (fun a => ENNReal.ofReal (L a)) (x, gv))
        (((ENNReal.measurable_ofReal.comp hL_meas).indicator hE).comp
          (measurable_id.prodMk (measurable_const (a := gv)))).aemeasurable]
    refine lintegral_congr fun ξ => ?_
    have hE_ξ : MeasurableSet {w : Fin q → ℝ | ((ξ, w), gv) ∈ E} :=
      ((measurable_const.prodMk measurable_id).prodMk measurable_const) hE
    have h1 := congrArg (fun m : Measure (Fin q → ℝ) => m {w | ((ξ, w), gv) ∈ E})
      (rolloutShiftMap_withDensity P ξ s q le_rfl)
    rw [Measure.map_apply (rolloutShiftMap_meas_fixed P ξ s q le_rfl) hE_ξ,
      withDensity_apply _ hE_ξ, ← lintegral_indicator hE_ξ] at h1
    refine Eq.trans rfl (h1.trans ?_)
    refine lintegral_congr fun w => ?_
    by_cases hw : ((ξ, w), gv) ∈ E
    · simp only [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ {w | ((ξ, w), gv) ∈ E} from hw), L, s]
    · simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ {w | ((ξ, w), gv) ∈ E} from hw)]
  -- Step 2: `L` is integrable with `∫ L dμ0 = 1`
  have hL_lint : ∫⁻ a, ENNReal.ofReal (L a) ∂μ0 = 1 := by
    have h := congrArg (fun m => m Set.univ) hwd
    rw [Measure.map_apply hsh_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    exact h.symm
  have hL_int : Integrable L μ0 := by
    refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun a => (hL_pos a).le), hL_lint]
    exact ENNReal.one_lt_top
  have hL_one : ∫ a, L a ∂μ0 = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => (hL_pos a).le)
      hL_meas.aestronglyMeasurable, hL_lint]
    simp
  -- Step 3: `log L` is integrable and `∫ (-log L) dμ0 ≤ q * lam / (2 * p)`
  have hlog_int_and_bd : Integrable (fun a => Real.log (L a)) μ0 ∧
      ∫ a, -Real.log (L a) ∂μ0 ≤ (q : ℝ) * lam / (2 * (p : ℝ)) := by
    -- Express `-log (L a) = ∑ i : Fin q, ((1/2) * μ_i^2 - μ_i * w_i)`
    let μ_i : Fin q → (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) → ℝ := fun i a =>
      rolloutShift P a.1.1 (flattenLinear n p (shiftMat lam a.2.1 a.2.2)) a.1.2 i
    have hlog_sum : ∀ (t : ℕ) (ht : t ≤ q) (ξ : Ξ) (s : Fin (n * p) → ℝ) (w : Fin t → ℝ),
        Real.log (rolloutLR P ξ s t ht w) =
          ∑ i : Fin t,
            let st := rolloutState P ξ 0 i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 ht))
              (fun j : Fin i.1 => w ⟨j.1, lt_trans j.2 i.2⟩)
            let μi := ∑ b : Fin (n * p), gsDir st.2.1 (P.queryDir ⟨i.1, lt_of_lt_of_le i.2 ht⟩ ξ st.1) b * s b
            μi * w i - μi ^ 2 / 2 := by
      intro t
      induction t with
      | zero => intro _ _ _ _; simp [rolloutLR]
      | succ t ih =>
        intro ht ξ s w
        simp only [rolloutLR, Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc]
        rw [Real.log_mul (rolloutLR_pos P ξ s t (Nat.le_of_succ_le ht) (Fin.init w)).ne' (Real.exp_pos _).ne',
          Real.log_exp, ih (Nat.le_of_succ_le ht) ξ s (Fin.init w)]
        rfl
    have hμi_meas : ∀ i : Fin q, Measurable (μ_i i) := by
      intro i
      have hproj : Measurable (fun a : (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
          fun j : Fin i.1 => a.1.2 ⟨j.1, lt_trans j.2 i.2⟩) :=
        Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
      have hst : Measurable (fun a : (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
          rolloutState P a.1.1 0 i.1 (Nat.le_of_lt i.2) (fun j : Fin i.1 => a.1.2 ⟨j.1, lt_trans j.2 i.2⟩)) :=
        (rolloutState_meas P i.1 (Nat.le_of_lt i.2)).comp
          (((measurable_fst.comp measurable_fst).prodMk (measurable_const (a := (0 : Fin (n * p) → ℝ)))).prodMk hproj)
      have hy := measurable_fst.comp hst
      have hes := measurable_fst.comp (measurable_snd.comp hst)
      have hu := (P.queryDir_meas i).comp ((measurable_fst.comp measurable_fst).prodMk hy)
      have ha := gsDir_comp_meas hes hu
      exact Finset.measurable_sum Finset.univ fun b _ =>
        ((measurable_pi_apply b).comp ha).mul ((measurable_pi_apply b).comp (hshift_mat_m.comp measurable_snd))
    -- `‖S‖₂² = lam * ∑ g_i^2` is integrable under `shiftLaw`!
    have hS2_int : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
        ∑ b : Fin (n * p), (flattenLinear n p (shiftMat lam gv.1 gv.2) b) ^ 2) (shiftLaw n p k hkp) := by
      have hle : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
          ∑ b : Fin (n * p), (flattenLinear n p (shiftMat lam gv.1 gv.2) b) ^ 2 =
          lam * ∑ i : Fin n, (gv.1 i) ^ 2 := by
        intro gv
        rw [flattenLinear_normSq]
        simp only [shiftMat, Fintype.sum_prod_type]
        have hv_norm : ∑ a : Fin p, (spikeVector gv.2 a) ^ 2 = 1 := by
          have h := congrArg (fun x : ℝ => x ^ 2) (spikeVector_norm hk gv.2)
          simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h
        calc ∑ i : Fin n, ∑ a : Fin p, (Real.sqrt lam * gv.1 i * spikeVector gv.2 a) ^ 2
            = ∑ i : Fin n, (lam * (gv.1 i) ^ 2) * ∑ a : Fin p, (spikeVector gv.2 a) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [mul_pow, mul_pow, Real.sq_sqrt hlam]
          _ = lam * ∑ i : Fin n, (gv.1 i) ^ 2 := by
              rw [hv_norm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hle]
      have hg_sq : Integrable (fun g : Fin n → ℝ => ∑ i : Fin n, (g i) ^ 2) (gaussVec n) := by
        have h1 : ∀ i : Fin n, Integrable (fun g : Fin n → ℝ => (g i) ^ 2) (gaussVec n) := by
          intro i
          have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
          exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).integrable_sq
        exact integrable_sum_mtv Finset.univ (fun i _ => h1 i)
      exact (hg_sq.const_mul lam).comp_fst (uniformSpike p k hkp)
    have hμi2_int : ∀ i : Fin q, Integrable (fun a => (μ_i i a) ^ 2) μ0 := by
      intro i
      refine (hS2_int.comp_snd (P.seedLaw.prod (gaussVec q))).mono'
        ((hμi_meas i).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (gsDir (rolloutState P a.1.1 0 i.1 (Nat.le_of_lt i.2)
          (fun j : Fin i.1 => a.1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
          (P.queryDir i a.1.1 (rolloutState P a.1.1 0 i.1 (Nat.le_of_lt i.2)
            (fun j : Fin i.1 => a.1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1))
        (flattenLinear n p (shiftMat lam a.2.1 a.2.2))
      have ha1 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero
        (rolloutState P a.1.1 0 i.1 (Nat.le_of_lt i.2)
          (fun j : Fin i.1 => a.1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
        (P.queryDir i a.1.1 (rolloutState P a.1.1 0 i.1 (Nat.le_of_lt i.2)
          (fun j : Fin i.1 => a.1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1))
      exact hcs.trans ((mul_le_mul_of_nonneg_right ha1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _))
    have hwi2_int : ∀ i : Fin q, Integrable (fun a : (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
        (a.1.2 i) ^ 2) μ0 := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin q => gaussianReal 0 1) i
      have h1 : Integrable (fun w : Fin q → ℝ => (w i) ^ 2) (gaussVec q) :=
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).integrable_sq
      exact (h1.comp_snd P.seedLaw).comp_fst (shiftLaw n p k hkp)
    have hterm_int : ∀ i : Fin q, Integrable (fun a => μ_i i a * a.1.2 i - (μ_i i a) ^ 2 / 2) μ0 := by
      intro i
      refine Integrable.sub ?_ ((hμi2_int i).div_const 2)
      refine ((hμi2_int i).add (hwi2_int i)).mono'
        ((hμi_meas i).mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun a => ?_)
      change |μ_i i a * a.1.2 i| ≤ (μ_i i a) ^ 2 + (a.1.2 i) ^ 2
      rw [abs_mul]
      nlinarith [sq_nonneg (|μ_i i a| - |a.1.2 i|), sq_abs (μ_i i a), sq_abs (a.1.2 i)]
    have hlog_int : Integrable (fun a => Real.log (L a)) μ0 := by
      have heq : (fun a => Real.log (L a)) = fun a => ∑ i : Fin q, (μ_i i a * a.1.2 i - (μ_i i a) ^ 2 / 2) := by
        ext a; exact hlog_sum q le_rfl a.1.1 (flattenLinear n p (shiftMat lam a.2.1 a.2.2)) a.1.2
      rw [heq]
      exact integrable_sum_mtv Finset.univ (fun i _ => hterm_int i)
    refine ⟨hlog_int, ?_⟩
    -- Compute `∫ (-log L) dμ0` by Fubini (integrate over `w` first via `rolloutLR_neg_log_integral`, then `gv` via `shift_cov_contraction`)
    dsimp only [μ0]
    rw [integral_prod_symm (fun a => -Real.log (L a)) hlog_int.neg]
    have hinner : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
        ∫ p1 : Ξ × (Fin q → ℝ), -Real.log (L (p1, gv)) ∂(P.seedLaw.prod (gaussVec q)) =
        (1 / 2 : ℝ) * ∑ i : Fin q,
          ∫ p1 : Ξ × (Fin q → ℝ), (μ_i i (p1, gv)) ^ 2 ∂(P.seedLaw.prod (gaussVec q)) := by
      intro gv
      set s := flattenLinear n p (shiftMat lam gv.1 gv.2)
      have hp1_int : Integrable (fun p1 : Ξ × (Fin q → ℝ) => -Real.log (L (p1, gv)))
          (P.seedLaw.prod (gaussVec q)) := by
        have heq : (fun p1 : Ξ × (Fin q → ℝ) => -Real.log (L (p1, gv))) =
            fun p1 => ∑ i : Fin q, ((μ_i i (p1, gv)) ^ 2 / 2 - μ_i i (p1, gv) * p1.2 i) := by
          ext p1
          rw [hlog_sum q le_rfl p1.1 s p1.2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [μ_i, rolloutShift, s]; ring
        rw [heq]
        refine integrable_sum_mtv Finset.univ fun i _ => ?_
        have hμ_le : ∀ p1, |μ_i i (p1, gv)| ≤ Real.sqrt (∑ b, (s b) ^ 2) := by
          intro p1
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (gsDir (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
              (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
              (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1)) s
          have ha1 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero
            (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
              (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
            (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
              (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1))
          exact Real.abs_le_sqrt (hcs.trans ((mul_le_mul_of_nonneg_right ha1
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _)))
        have hμ_m : Measurable (fun p1 => μ_i i (p1, gv)) :=
          (hμi_meas i).comp (measurable_id.prodMk measurable_const)
        have h1 : Integrable (fun p1 : Ξ × (Fin q → ℝ) => (μ_i i (p1, gv)) ^ 2 / 2)
            (P.seedLaw.prod (gaussVec q)) :=
          Integrable.of_bound ((hμ_m.pow_const 2).div_const 2).aestronglyMeasurable
            ((∑ b, (s b) ^ 2) / 2) (Filter.Eventually.of_forall fun p1 => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have := pow_le_pow_left₀ (abs_nonneg _) (hμ_le p1) 2
              rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
              linarith)
        have h2 : Integrable (fun p1 : Ξ × (Fin q → ℝ) => μ_i i (p1, gv) * p1.2 i)
            (P.seedLaw.prod (gaussVec q)) := by
          have hw : Integrable (fun p1 : Ξ × (Fin q → ℝ) => |p1.2 i|) (P.seedLaw.prod (gaussVec q)) := by
            have hmp := measurePreserving_eval (fun _ : Fin q => gaussianReal 0 1) i
            exact (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).comp_measurePreserving hmp).integrable le_rfl).abs.comp_snd P.seedLaw
          refine (hw.const_mul (Real.sqrt (∑ b, (s b) ^ 2))).mono'
            (hμ_m.mul ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p1 => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hμ_le p1) (abs_nonneg _))
        exact h1.sub h2
      rw [integral_prod _ hp1_int]
      have hξ_eq : ∀ ξ : Ξ, ∫ w : Fin q → ℝ, -Real.log (L ((ξ, w), gv)) ∂(gaussVec q) =
          (1 / 2 : ℝ) * ∑ i : Fin q, ∫ w : Fin q → ℝ, (μ_i i ((ξ, w), gv)) ^ 2 ∂(gaussVec q) :=
        fun ξ => (rolloutLR_neg_log_integral P ξ s q le_rfl).2
      simp_rw [hξ_eq]
      rw [integral_const_mul, integral_sum_mtv Finset.univ fun i _ => ?_]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi_int : Integrable (fun p1 : Ξ × (Fin q → ℝ) => (μ_i i (p1, gv)) ^ 2)
            (P.seedLaw.prod (gaussVec q)) :=
          Integrable.of_bound (((hμi_meas i).comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
            (∑ b, (s b) ^ 2) (Filter.Eventually.of_forall fun p1 => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (gsDir (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                  (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
                  (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                    (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1)) s
              have ha1 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero
                (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                  (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
                (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                  (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1))
              exact hcs.trans ((mul_le_mul_of_nonneg_right ha1
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _)))
        exact (integral_prod _ hi_int).symm
      · have hi_int : Integrable (fun p1 : Ξ × (Fin q → ℝ) => (μ_i i (p1, gv)) ^ 2)
            (P.seedLaw.prod (gaussVec q)) :=
          Integrable.of_bound (((hμi_meas i).comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
            (∑ b, (s b) ^ 2) (Filter.Eventually.of_forall fun p1 => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (gsDir (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                  (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
                  (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                    (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1)) s
              have ha1 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero
                (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                  (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
                (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                  (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1))
              exact hcs.trans ((mul_le_mul_of_nonneg_right ha1
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _)))
        exact hi_int.integral_prod_left
    simp_rw [hinner]
    rw [integral_const_mul, integral_sum_mtv Finset.univ fun i _ => (hμi2_int i).integral_prod_right]
    -- Swap integral order for each `i : Fin q` and apply `shift_cov_contraction`!
    have hcov_i : ∀ i : Fin q,
        ∫ gv : (Fin n → ℝ) × SpikeIndex p k,
          (∫ p1 : Ξ × (Fin q → ℝ), (μ_i i (p1, gv)) ^ 2 ∂(P.seedLaw.prod (gaussVec q)))
          ∂(shiftLaw n p k hkp) ≤ lam / (p : ℝ) := by
      intro i
      rw [← integral_prod_symm _ (hμi2_int i), integral_prod _ (hμi2_int i)]
      calc ∫ p1 : Ξ × (Fin q → ℝ),
            (∫ gv : (Fin n → ℝ) × SpikeIndex p k, (μ_i i (p1, gv)) ^ 2 ∂(shiftLaw n p k hkp))
            ∂(P.seedLaw.prod (gaussVec q))
          ≤ ∫ _p1 : Ξ × (Fin q → ℝ), (lam / (p : ℝ)) ∂(P.seedLaw.prod (gaussVec q)) := by
            refine integral_mono (hμi2_int i).integral_prod_left (integrable_const _) fun p1 => ?_
            set a := gsDir (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
              (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
              (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1)
            have h1 := shift_cov_contraction hk hkp hlam (flattenLinear n p)
              (flattenLinear_isLinearContraction n p) a
            have h2 := isUnitOrZero_normSq_le_one (gsDir_isUnitOrZero
              (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).2.1
              (P.queryDir i p1.1 (rolloutState P p1.1 0 i.1 (Nat.le_of_lt i.2)
                (fun j : Fin i.1 => p1.2 ⟨j.1, lt_trans j.2 i.2⟩)).1))
            exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _))
        _ = lam / (p : ℝ) := by simp
    calc (1 / 2 : ℝ) * ∑ i : Fin q,
          ∫ gv, (∫ p1, (μ_i i (p1, gv)) ^ 2 ∂(P.seedLaw.prod (gaussVec q))) ∂(shiftLaw n p k hkp)
        ≤ (1 / 2 : ℝ) * ∑ _i : Fin q, (lam / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcov_i i) (by norm_num)
      _ = (q : ℝ) * lam / (2 * (p : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Step 4: Apply `pinsker_of_density`!
  rw [tvDist_le_iff (by positivity)]
  intro E hE
  have hmap_real : (μ0.map shiftFn).real E = ∫ a in E, L a ∂μ0 := by
    rw [hwd, measureReal_def, withDensity_apply _ hE,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => (hL_pos a).le)
        hL_meas.aestronglyMeasurable.restrict]
  rw [hmap_real, abs_sub_comm]
  have hp := pinsker_of_density μ0 L hL_pos hL_int hL_one hlog_int_and_bd.1
    (by positivity) hlog_int_and_bd.2 E hE
  have hsqrt_eq : Real.sqrt (((q : ℝ) * lam / (2 * (p : ℝ))) / 2) =
      (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * lam / (p : ℝ)) := by
    rw [show ((q : ℝ) * lam / (2 * (p : ℝ))) / 2 = (1 / 2 : ℝ) ^ 2 * ((q : ℝ) * lam / (p : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rwa [hsqrt_eq] at hp

/-! ### Part 6: Affine Polynomial Substitution, Theorem 2, and Corollary 1 -/

/-- Substitute an affine map `z ↦ x0 + L z` into a multivariate polynomial `f : MvPolynomial (Fin m) ℝ`. -/
def affineSubst {m : ℕ} (x0 : Fin m → ℝ) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (fun a : Fin m =>
    MvPolynomial.C (x0 a) + ∑ b : Fin m, MvPolynomial.C (L (Pi.single b 1) a) * MvPolynomial.X b) f

theorem eval_affineSubst {m : ℕ} (x0 : Fin m → ℝ) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    MvPolynomial.eval z (affineSubst x0 L f) = MvPolynomial.eval (x0 + L z) f := by
  unfold affineSubst
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f1 f2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  | mul_X f1 a ih =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih, map_add, map_sum,
      MvPolynomial.eval_C, Pi.add_apply]
    congr 2
    have hz : z = ∑ b : Fin m, z b • Pi.single b (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem totalDegree_affineSubst_le {m : ℕ} (x0 : Fin m → ℝ) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : MvPolynomial (Fin m) ℝ) :
    (affineSubst x0 L f).totalDegree ≤ f.totalDegree := by
  have hsum_deg : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (h : ι → MvPolynomial (Fin m) ℝ) (d : ℕ),
      (∀ i ∈ s, (h i).totalDegree ≤ d) → (∑ i ∈ s, h i).totalDegree ≤ d := by
    intro ι _ s h d hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hh a (Finset.mem_insert_self a s)) (ih fun i hi => hh i (Finset.mem_insert_of_mem hi)))
  have hprod_deg : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (h : ι → MvPolynomial (Fin m) ℝ),
      (∏ i ∈ s, h i).totalDegree ≤ ∑ i ∈ s, (h i).totalDegree := by
    intro ι _ s h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  unfold affineSubst
  let g : Fin m → MvPolynomial (Fin m) ℝ := fun a =>
    MvPolynomial.C (x0 a) + ∑ b : Fin m, MvPolynomial.C (L (Pi.single b 1) a) * MvPolynomial.X b
  have hg_deg : ∀ a : Fin m, (g a).totalDegree ≤ 1 := by
    intro a
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    · refine hsum_deg (Finset.univ : Finset (Fin m)) _ 1 fun b _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hsum_deg f.support _ f.totalDegree fun s hs => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (hprod_deg Finset.univ (fun a => g a ^ s a)).trans ?_
  calc ∑ a : Fin m, (g a ^ s a).totalDegree
      ≤ ∑ a : Fin m, s a * (g a).totalDegree :=
        Finset.sum_le_sum fun a _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ a : Fin m, s a * 1 :=
        Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hg_deg a)
    _ = ∑ a : Fin m, s a := by simp
    _ = ∑ a ∈ s.support, s a :=
        (Finset.sum_subset (Finset.subset_univ s.support) fun a _ ha => by
          simpa using Finsupp.notMem_support_iff.mp ha).symm
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs

set_option maxHeartbeats 600000 in
/-- **Theorem 2 (Unconditional Rectangular Adaptive-Linear + Polynomial-Batch TV Bound, Eq. (8)):**
Let `1 ≤ k`, `k^2 < p`, `λ > 0`, `D ≤ n`, and `λ / p ≤ M^3`. For any adaptive `(q, D)`
linear-plus-polynomial protocol `P`,
`TV(P_0^𝒜, P_1^𝒜) ≤ (1 / 2) √(q λ / p) + C_poly D M`,
where `C_poly < 1.76 × 10^8` is a universal constant. -/
theorem theorem2_main_tv {n p k q r D : ℕ} {lam : ℝ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hk : 1 ≤ k) (hkp : k ^ 2 < p) (hlam : 0 < lam)
    (hDn : D ≤ n) (hlam_M : lam / (p : ℝ) ≤ (paramM n p k lam) ^ 3)
    (P : AdaptiveProtocol n p q r D Ξ) :
    tvDist (protocolLaw0 (le_trans (Nat.le_self_pow (by norm_num) k) hkp.le) P)
      (protocolLaw1 (le_trans (Nat.le_self_pow (by norm_num) k) hkp.le) lam P) ≤
      (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * lam / (p : ℝ)) +
        C_poly * (D : ℝ) * paramM n p k lam := by
  have hkp' : k ≤ p := le_trans (Nat.le_self_pow (by norm_num) k) hkp.le
  -- Introduce the rollout base measure `base := ((seedLaw × gaussVec q) × shiftLaw) × gaussVec (n * p)`
  let base0 := (P.seedLaw.prod (gaussVec q)).prod (shiftLaw n p k hkp')
  let base := base0.prod (gaussVec (n * p))
  -- Common post-map `Φ((ξ, w), gv, z')` evaluating the null rollout + planted residual `z' + S` (or null `z'`)
  let shiftS : (Fin n → ℝ) × SpikeIndex p k → Fin (n * p) → ℝ :=
    fun gv => flattenLinear n p (shiftMat lam gv.1 gv.2)
  have hshiftS_meas : Measurable shiftS :=
    (flattenLinear_measurable n p).comp (Measurable.of_eval fun ia =>
      (measurable_const.mul ((measurable_pi_apply ia.1).comp measurable_fst)).mul
        ((measurable_of_countable fun v : SpikeIndex p k => spikeVector v ia.2).comp measurable_snd))
  let postMap : Bool → ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin (n * p) → ℝ) →
      (Ξ × (Fin q → ℝ)) × ((Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) :=
    fun planted a =>
      let ξ := a.1.1.1
      let w := a.1.1.2
      let gv := a.1.2
      let z' := a.2
      let st := rolloutState P ξ 0 q le_rfl w
      let x := st.2.2 + projOrthoSeq st.2.1 (if planted then z' + shiftS gv else z')
      ((ξ, st.1), (fun j => MvPolynomial.eval x (P.polyBatch ξ st.1 j), gv))
  have hpost_meas : ∀ b : Bool, Measurable (postMap b) := by
    intro b
    have hst : Measurable (fun a : ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin (n * p) → ℝ) =>
        rolloutState P a.1.1.1 0 q le_rfl a.1.1.2) :=
      (rolloutState_meas P q le_rfl).comp
        (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const (a := (0 : Fin (n * p) → ℝ)))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    have hy := measurable_fst.comp hst
    have hes := measurable_fst.comp (measurable_snd.comp hst)
    have hxpar := measurable_snd.comp (measurable_snd.comp hst)
    have hres_arg : Measurable (fun a : ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin (n * p) → ℝ) =>
        if b then a.2 + shiftS a.1.2 else a.2) := by
      cases b
      · exact measurable_snd
      · exact measurable_snd.add (hshiftS_meas.comp (measurable_snd.comp measurable_fst))
    have hx : Measurable (fun a : ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin (n * p) → ℝ) =>
        (rolloutState P a.1.1.1 0 q le_rfl a.1.1.2).2.2 +
          projOrthoSeq (rolloutState P a.1.1.1 0 q le_rfl a.1.1.2).2.1
            (if b then a.2 + shiftS a.1.2 else a.2)) :=
      hxpar.add (projOrthoSeq_comp_meas hes hres_arg)
    refine ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hy).prodMk ?_
    refine (P.polyBatch_eval_meas.comp
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hy).prodMk hx)).prodMk
      (measurable_snd.comp measurable_fst)
  -- Express `protocolLaw0` and `protocolLaw1` via `postMap` using `rollout_law_eq`!
  let shiftFn : (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) →
      (Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) :=
    fun a => ((a.1.1, rolloutShiftMap P a.1.1 (shiftS a.2) q le_rfl a.1.2), a.2)
  have hsh_meas : Measurable shiftFn :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((rolloutShiftMap_meas P q le_rfl).comp
        (((measurable_fst.comp measurable_fst).prodMk (hshiftS_meas.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)))).prodMk measurable_snd
  have hlaw_gen : ∀ (planted : Bool),
      (if planted then protocolLaw1 hkp' lam P else protocolLaw0 hkp' P) =
      (if planted then (base0.map shiftFn).prod (gaussVec (n * p)) else base).map (postMap planted) := by
    intro planted
    ext E hE
    -- Both sides integrate over `(ξ, gv)` and apply `rollout_law_eq P ξ s q le_rfl`!
    have hmap_src : ∀ (b : Bool),
        Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
          let x := if b then a.1.2 + shiftS a.2 else a.1.2
          let y := runPrefix P a.1.1 x
          ((a.1.1, y), (fun j => MvPolynomial.eval x (P.polyBatch a.1.1 y j), a.2))) := by
      intro b
      have hx : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
          if b then a.1.2 + shiftS a.2 else a.1.2) := by
        cases b
        · exact measurable_snd.comp measurable_fst
        · exact (measurable_snd.comp measurable_fst).add (hshiftS_meas.comp measurable_snd)
      have hy : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
          runPrefix P a.1.1 (if b then a.1.2 + shiftS a.2 else a.1.2)) :=
        (runPrefix_meas P).comp ((measurable_fst.comp measurable_fst).prodMk hx)
      exact ((measurable_fst.comp measurable_fst).prodMk hy).prodMk
        ((P.polyBatch_eval_meas.comp (((measurable_fst.comp measurable_fst).prodMk hy).prodMk hx)).prodMk measurable_snd)
    -- Rewrite LHS by `Measure.prod_apply_symm` (outer `gv`, middle `ξ`, inner `z`)
    have hlhs : (if planted then protocolLaw1 hkp' lam P else protocolLaw0 hkp' P) E =
        ∫⁻ gv : (Fin n → ℝ) × SpikeIndex p k,
          ∫⁻ ξ : Ξ,
            ((gaussVec (n * p)).map (fun z =>
              let s := if planted then shiftS gv else 0
              (runPrefixStep P ξ (z + s) q le_rfl, z + s)))
              {yx | ((ξ, yx.1), (fun j => MvPolynomial.eval yx.2 (P.polyBatch ξ yx.1 j), gv)) ∈ E}
            ∂P.seedLaw ∂(shiftLaw n p k hkp') := by
      cases planted
      · simp only [Bool.false_eq_true, ↓reduceIte, protocolLaw0]
        have hm0 : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
            let y := runPrefix P a.1.1 a.1.2
            ((a.1.1, y), (fun j => MvPolynomial.eval a.1.2 (P.polyBatch a.1.1 y j), a.2))) := by
          simpa using hmap_src false
        rw [Measure.map_apply hm0 hE, Measure.prod_apply_symm (hm0 hE)]
        refine lintegral_congr fun gv => ?_
        have hE1 : MeasurableSet ((fun x : Ξ × (Fin (n * p) → ℝ) => (x, gv)) ⁻¹'
            ((fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
              let y := runPrefix P a.1.1 a.1.2
              ((a.1.1, y), (fun j => MvPolynomial.eval a.1.2 (P.polyBatch a.1.1 y j), a.2))) ⁻¹' E)) :=
          (measurable_id.prodMk (measurable_const (a := gv))) (hm0 hE)
        rw [Measure.prod_apply hE1]
        refine lintegral_congr fun ξ => ?_
        have hE2 : MeasurableSet {yx : (Fin q → ℝ) × (Fin (n * p) → ℝ) |
            ((ξ, yx.1), (fun j => MvPolynomial.eval yx.2 (P.polyBatch ξ yx.1 j), gv)) ∈ E} :=
          (((measurable_const.prodMk measurable_fst).prodMk
            ((P.polyBatch_eval_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).prodMk
              measurable_const))) hE
        have hm_z0 : Measurable (fun z : Fin (n * p) → ℝ => (runPrefixStep P ξ (z + 0) q le_rfl, z + 0)) :=
          ((runPrefixStep_meas P q le_rfl).comp
            ((measurable_const (a := ξ)).prodMk (measurable_id.add (measurable_const (a := 0))))).prodMk
            (measurable_id.add (measurable_const (a := 0)))
        rw [Measure.map_apply hm_z0 hE2]
        congr 1; ext z; simp [runPrefix]
      · simp only [↓reduceIte, protocolLaw1]
        have hm1 : Measurable (fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
            let x := a.1.2 + flattenLinear n p (shiftMat lam a.2.1 a.2.2)
            let y := runPrefix P a.1.1 x
            ((a.1.1, y), (fun j => MvPolynomial.eval x (P.polyBatch a.1.1 y j), a.2))) := by
          simpa [shiftS] using hmap_src true
        rw [Measure.map_apply hm1 hE, Measure.prod_apply_symm (hm1 hE)]
        refine lintegral_congr fun gv => ?_
        have hE1 : MeasurableSet ((fun x : Ξ × (Fin (n * p) → ℝ) => (x, gv)) ⁻¹'
            ((fun a : (Ξ × (Fin (n * p) → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k) =>
              let x := a.1.2 + flattenLinear n p (shiftMat lam a.2.1 a.2.2)
              let y := runPrefix P a.1.1 x
              ((a.1.1, y), (fun j => MvPolynomial.eval x (P.polyBatch a.1.1 y j), a.2))) ⁻¹' E)) :=
          (measurable_id.prodMk (measurable_const (a := gv))) (hm1 hE)
        rw [Measure.prod_apply hE1]
        refine lintegral_congr fun ξ => ?_
        have hE2 : MeasurableSet {yx : (Fin q → ℝ) × (Fin (n * p) → ℝ) |
            ((ξ, yx.1), (fun j => MvPolynomial.eval yx.2 (P.polyBatch ξ yx.1 j), gv)) ∈ E} :=
          (((measurable_const.prodMk measurable_fst).prodMk
            ((P.polyBatch_eval_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).prodMk
              measurable_const))) hE
        have hm_z1 : Measurable (fun z : Fin (n * p) → ℝ =>
            (runPrefixStep P ξ (z + shiftS gv) q le_rfl, z + shiftS gv)) :=
          ((runPrefixStep_meas P q le_rfl).comp
            ((measurable_const (a := ξ)).prodMk (measurable_id.add (measurable_const (a := shiftS gv))))).prodMk
            (measurable_id.add (measurable_const (a := shiftS gv)))
        rw [Measure.map_apply hm_z1 hE2]
        rfl
    rw [hlhs]
    -- Rewrite RHS by `Measure.prod_apply` (outer `gv`, middle `ξ`, inner `(w, z')`)
    have hrhs : ((if planted then (base0.map shiftFn).prod (gaussVec (n * p)) else base).map (postMap planted)) E =
        ∫⁻ gv : (Fin n → ℝ) × SpikeIndex p k,
          ∫⁻ ξ : Ξ,
            (((gaussVec q).prod (gaussVec (n * p))).map (fun p =>
              let s := if planted then shiftS gv else 0
              let st := rolloutState P ξ s q le_rfl p.1
              (st.1, st.2.2 + projOrthoSeq st.2.1 (p.2 + s))))
              {yx | ((ξ, yx.1), (fun j => MvPolynomial.eval yx.2 (P.polyBatch ξ yx.1 j), gv)) ∈ E}
            ∂P.seedLaw ∂(shiftLaw n p k hkp') := by
      have hpost_shift : ∀ b : Bool,
          ((if b then (base0.map shiftFn).prod (gaussVec (n * p)) else base).map (postMap b)) E =
          base ((fun a => postMap b (if b then shiftFn a.1 else a.1, a.2)) ⁻¹' E) := by
        intro b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Measure.map_apply (hpost_meas false) hE]
        · simp only [↓reduceIte]
          have hmp := (⟨hsh_meas, rfl⟩ : MeasurePreserving shiftFn base0 (base0.map shiftFn)).prod
            (MeasurePreserving.id (gaussVec (n * p)))
          rw [← hmp.map_eq, Measure.map_map (hpost_meas true) hmp.measurable,
            Measure.map_apply ((hpost_meas true).comp hmp.measurable) hE]; rfl
      rw [hpost_shift planted]
      have hm_comp : Measurable (fun a : ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin (n * p) → ℝ) =>
          postMap planted (if planted then shiftFn a.1 else a.1, a.2)) := by
        cases planted
        · exact hpost_meas false
        · exact (hpost_meas true).comp ((hsh_meas.comp measurable_fst).prodMk measurable_snd)
      -- Reorder `(((Ξ × Fin q → ℝ) × gv) × z')` to `gv`, then `ξ`, then `(w, z')`
      rw [Measure.prod_apply (hm_comp hE), lintegral_prod_symm _
        ((measurable_measure_prodMk_left (hm_comp hE)).aemeasurable)]
      refine lintegral_congr fun gv => ?_
      have hm_gv : Measurable (fun x : Ξ × (Fin q → ℝ) =>
          (gaussVec (n * p)) (Prod.mk (x, gv) ⁻¹'
            ((fun a : ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)) × (Fin (n * p) → ℝ) =>
              postMap planted (if planted then shiftFn a.1 else a.1, a.2)) ⁻¹' E))) :=
        (measurable_measure_prodMk_left (hm_comp hE)).comp (measurable_id.prodMk (measurable_const (a := gv)))
      rw [lintegral_prod _ hm_gv.aemeasurable]
      refine lintegral_congr fun ξ => ?_
      set s := if planted then shiftS gv else 0
      have hE2 : MeasurableSet {yx : (Fin q → ℝ) × (Fin (n * p) → ℝ) |
          ((ξ, yx.1), (fun j => MvPolynomial.eval yx.2 (P.polyBatch ξ yx.1 j), gv)) ∈ E} :=
        (((measurable_const.prodMk measurable_fst).prodMk
          ((P.polyBatch_eval_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).prodMk
            measurable_const))) hE
      have hm_roll : Measurable (fun pq : (Fin q → ℝ) × (Fin (n * p) → ℝ) =>
          let st := rolloutState P ξ s q le_rfl pq.1
          (st.1, st.2.2 + projOrthoSeq st.2.1 (pq.2 + s))) := by
        have hst : Measurable (fun pq : (Fin q → ℝ) × (Fin (n * p) → ℝ) => rolloutState P ξ s q le_rfl pq.1) :=
          (rolloutState_meas P q le_rfl).comp ((measurable_const (a := (ξ, s))).prodMk measurable_fst)
        exact (measurable_fst.comp hst).prodMk
          ((measurable_snd.comp (measurable_snd.comp hst)).add
            (projOrthoSeq_comp_meas (measurable_fst.comp (measurable_snd.comp hst))
              (measurable_snd.add measurable_const)))
      rw [Measure.map_apply hm_roll hE2, Measure.prod_apply (hm_roll hE2)]
      refine lintegral_congr fun w => ?_
      congr 1; ext z'
      cases planted
      · simp [postMap, s]
      · simp only [Set.mem_preimage, Set.mem_setOf_eq, postMap, shiftFn, s, ↓reduceIte]
        rw [← rolloutState_eq_null_shiftMap P ξ (shiftS gv) q le_rfl w]
    rw [hrhs]
    refine lintegral_congr fun gv => lintegral_congr fun ξ => ?_
    rw [rollout_law_eq P ξ (if planted then shiftS gv else 0) q le_rfl]
  have hlaw0 := hlaw_gen false
  have hlaw1 := hlaw_gen true
  simp only [Bool.false_eq_true, ↓reduceIte] at hlaw0
  simp only [↓reduceIte] at hlaw1
  -- Introduce hybrid measure `P_hyb := base.map (postMap true)`
  let P_hyb := base.map (postMap true)
  -- Bound 1: `tvDist P_hyb protocolLaw1 ≤ (1/2) √(q λ / p)` via `tvDist_map_le` + `prefix_raw_tv_bound`
  have htv_pre : tvDist P_hyb (protocolLaw1 hkp' lam P) ≤
      (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * lam / (p : ℝ)) := by
    rw [hlaw1]
    have h1 := tvDist_map_le (μ := base) (ν := (base0.map shiftFn).prod (gaussVec (n * p)))
      (hpost_meas true)
    have h2 : tvDist base ((base0.map shiftFn).prod (gaussVec (n * p))) ≤
        tvDist base0 (base0.map shiftFn) := by
      haveI : IsProbabilityMeasure (base0.map shiftFn) :=
        ⟨by rw [Measure.map_apply hsh_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      rw [tvDist_le_iff (tvDist_nonneg base0 (base0.map shiftFn))]
      intro E hE
      have hreal : ∀ (μ : Measure ((Ξ × (Fin q → ℝ)) × ((Fin n → ℝ) × SpikeIndex p k)))
          [IsProbabilityMeasure μ],
          (μ.prod (gaussVec (n * p))).real E =
          ∫ z' : Fin (n * p) → ℝ, μ.real {a | (a, z') ∈ E} ∂(gaussVec (n * p)) := by
        intro μ _
        have hm_sec : Measurable (fun z' : Fin (n * p) → ℝ => μ.real {a | (a, z') ∈ E}) :=
          ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE)
        have hint_sec : Integrable (fun z' : Fin (n * p) → ℝ => μ.real {a | (a, z') ∈ E}) (gaussVec (n * p)) :=
          Integrable.of_bound hm_sec.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z' => by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        rw [measureReal_def, Measure.prod_apply_symm hE,
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
            hm_sec.aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun z' => ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
      rw [hreal base0, hreal (base0.map shiftFn)]
      have hint0 : Integrable (fun z' => base0.real {a | (a, z') ∈ E}) (gaussVec (n * p)) :=
        Integrable.of_bound (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE)).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      have hint1 : Integrable (fun z' => (base0.map shiftFn).real {a | (a, z') ∈ E}) (gaussVec (n * p)) :=
        Integrable.of_bound (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE)).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      rw [← integral_sub hint0 hint1]
      calc |∫ z', (base0.real {a | (a, z') ∈ E} - (base0.map shiftFn).real {a | (a, z') ∈ E}) ∂(gaussVec (n * p))|
          ≤ ∫ z', |base0.real {a | (a, z') ∈ E} - (base0.map shiftFn).real {a | (a, z') ∈ E}| ∂(gaussVec (n * p)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z', tvDist base0 (base0.map shiftFn) ∂(gaussVec (n * p)) := by
            refine integral_mono (hint0.sub hint1).abs (integrable_const _) fun z' => ?_
            have hbdd : BddAbove {x : ℝ | ∃ s, MeasurableSet s ∧ x = |base0.real s - (base0.map shiftFn).real s|} := by
              refine ⟨1, ?_⟩
              rintro _ ⟨s, _, rfl⟩
              exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := base0) (s := s),
                  measureReal_le_one (μ := base0.map shiftFn) (s := s)],
                by linarith [measureReal_le_one (μ := base0) (s := s),
                  measureReal_nonneg (μ := base0.map shiftFn) (s := s)]⟩
            exact le_csSup hbdd ⟨{a | (a, z') ∈ E}, (measurable_id.prodMk measurable_const) hE, rfl⟩
        _ = tvDist base0 (base0.map shiftFn) := by simp
    exact (h1.trans h2).trans (prefix_raw_tv_bound hk hkp' hlam.le P)
  -- Bound 2: `tvDist protocolLaw0 P_hyb ≤ C_poly * D * M` via `theorem2_step1_nonadaptive`!
  have htv_poly : tvDist (protocolLaw0 hkp' P) P_hyb ≤ C_poly * (D : ℝ) * paramM n p k lam := by
    rw [hlaw0]
    have hM_nn : 0 ≤ paramM n p k lam := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · unfold paramM; simp
      · exact (paramM_pos hn1 hk hkp hlam).le
    have hC_pos := C_poly_pos
    rw [tvDist_le_iff (by positivity)]
    intro E hE
    -- Express both `(base.map (postMap b)).real E` as `∫ (ξ, w), μ_{ξ,w}.real E_{ξ,w}`
    have hsec_eq : ∀ (b : Bool),
        (base.map (postMap b)).real E =
        ∫ p1 : Ξ × (Fin q → ℝ),
          (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
            let st := rolloutState P p1.1 0 q le_rfl p1.2
            let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
            let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
              affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
            (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))).real
            {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E}
          ∂(P.seedLaw.prod (gaussVec q)) := by
      intro b
      -- First prove the equality on `ENNReal` via `Measure.prod_apply`, then take `.toReal`
      have hsec_m : Measurable (fun p1 : Ξ × (Fin q → ℝ) =>
          ((shiftLaw n p k hkp').prod (gaussVec (n * p)))
            {q' | postMap b ((p1, q'.1), q'.2) ∈ E}) := by
        have hperm : Measurable (fun a : (Ξ × (Fin q → ℝ)) × (((Fin n → ℝ) × SpikeIndex p k) × (Fin (n * p) → ℝ)) =>
            postMap b ((a.1, a.2.1), a.2.2)) :=
          (hpost_meas b).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))
        exact measurable_measure_prodMk_left (hperm hE)
      have henn : (base.map (postMap b)) E =
          ∫⁻ p1 : Ξ × (Fin q → ℝ),
            (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
              let st := rolloutState P p1.1 0 q le_rfl p1.2
              let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
              let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
                affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
              (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2)))
              {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E}
            ∂(P.seedLaw.prod (gaussVec q)) := by
        rw [Measure.map_apply (hpost_meas b) hE]
        -- Reassociate `base = ((seed × gaussVec q) × shiftLaw) × gaussVec (n * p)`
        have hassoc := measurePreserving_prodAssoc (P.seedLaw.prod (gaussVec q))
          (shiftLaw n p k hkp') (gaussVec (n * p))
        have hperm_m : Measurable (fun a : (Ξ × (Fin q → ℝ)) × (((Fin n → ℝ) × SpikeIndex p k) × (Fin (n * p) → ℝ)) =>
            postMap b ((a.1, a.2.1), a.2.2)) :=
          (hpost_meas b).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))
        have h1 : base (postMap b ⁻¹' E) =
            ((P.seedLaw.prod (gaussVec q)).prod ((shiftLaw n p k hkp').prod (gaussVec (n * p))))
              ((fun a : (Ξ × (Fin q → ℝ)) × (((Fin n → ℝ) × SpikeIndex p k) × (Fin (n * p) → ℝ)) =>
                postMap b ((a.1, a.2.1), a.2.2)) ⁻¹' E) := by
          rw [← hassoc.map_eq, Measure.map_apply hassoc.measurable (hperm_m hE)]; rfl
        rw [h1, Measure.prod_apply (hperm_m hE)]
        refine lintegral_congr fun p1 => ?_
        set st := rolloutState P p1.1 0 q le_rfl p1.2
        have hes : IsOrthoSeq st.2.1 := rolloutState_isOrthoSeq P p1.1 0 q le_rfl p1.2
        let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
        let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
          affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
        have hswap := Measure.measurePreserving_swap (μ := shiftLaw n p k hkp') (ν := gaussVec (n * p))
        have hE_p1 : MeasurableSet {y_gv : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) |
            ((p1.1, st.1), y_gv) ∈ E} :=
          (measurable_const.prodMk measurable_id) hE
        have hft_meas : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2)) := by
          have harg : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
              if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) := by
            cases b
            · exact measurable_fst
            · exact measurable_fst.add (projOrthoSeq_comp_meas measurable_const (hshiftS_meas.comp measurable_snd))
          exact (Measurable.of_eval fun j => (MvPolynomial.continuous_eval (ftilde j)).measurable.comp harg).prodMk
            measurable_snd
        rw [Measure.map_apply hft_meas hE_p1, ← hswap.map_eq,
          Measure.map_apply hswap.measurable (hft_meas hE_p1)]
        congr 1; ext ⟨gv, z'⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Prod.swap_prod_mk, postMap]
        have heval_eq : ∀ j : Fin r,
            MvPolynomial.eval (if b then z' + P0 (shiftMat lam gv.1 gv.2) else z') (ftilde j) =
            MvPolynomial.eval (st.2.2 + projOrthoSeq st.2.1 (if b then z' + shiftS gv else z'))
              (P.polyBatch p1.1 st.1 j) := by
          intro j
          rw [eval_affineSubst]
          congr 1
          cases b
          · rfl
          · simp only [↓reduceIte, P0, LinearMap.comp_apply, map_add]
            congr 1
            change st.2.2 + (projOrthoSeq st.2.1 z' + projOrthoSeq st.2.1 (projOrthoSeq st.2.1 (shiftS gv))) =
              st.2.2 + projOrthoSeq st.2.1 (z' + shiftS gv)
            rw [projOrthoSeq_idem hes]
            exact congrArg (st.2.2 + ·) ((projOrthoSeqLinear st.2.1).map_add z' (shiftS gv)).symm
        simp_rw [heval_eq]; rfl
      have hreal_meas : Measurable (fun p1 : Ξ × (Fin q → ℝ) =>
          (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
            let st := rolloutState P p1.1 0 q le_rfl p1.2
            let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
            let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
              affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
            (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))).real
            {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E}) := by
        have hfn_eq : (fun p1 : Ξ × (Fin q → ℝ) =>
            (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
              let st := rolloutState P p1.1 0 q le_rfl p1.2
              let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
              let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
                affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
              (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))).real
              {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E}) =
            fun p1 => (((shiftLaw n p k hkp').prod (gaussVec (n * p)))
              {q' | postMap b ((p1, q'.1), q'.2) ∈ E}).toReal := by
          ext p1
          rw [measureReal_def]
          congr 1
          -- same pointwise identity as in `henn`
          set st := rolloutState P p1.1 0 q le_rfl p1.2
          have hes : IsOrthoSeq st.2.1 := rolloutState_isOrthoSeq P p1.1 0 q le_rfl p1.2
          let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
          let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
            affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
          have hswap := Measure.measurePreserving_swap (μ := shiftLaw n p k hkp') (ν := gaussVec (n * p))
          have hE_p1 : MeasurableSet {y_gv : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) |
              ((p1.1, st.1), y_gv) ∈ E} :=
            (measurable_const.prodMk measurable_id) hE
          have hft_meas : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
              (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2)) := by
            have harg : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
                if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) := by
              cases b
              · exact measurable_fst
              · exact measurable_fst.add (projOrthoSeq_comp_meas measurable_const (hshiftS_meas.comp measurable_snd))
            exact (Measurable.of_eval fun j => (MvPolynomial.continuous_eval (ftilde j)).measurable.comp harg).prodMk
              measurable_snd
          rw [Measure.map_apply hft_meas hE_p1, ← hswap.map_eq,
            Measure.map_apply hswap.measurable (hft_meas hE_p1)]
          congr 1; ext ⟨gv, z'⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Prod.swap_prod_mk, postMap]
          have heval_eq : ∀ j : Fin r,
              MvPolynomial.eval (if b then z' + P0 (shiftMat lam gv.1 gv.2) else z') (ftilde j) =
              MvPolynomial.eval (st.2.2 + projOrthoSeq st.2.1 (if b then z' + shiftS gv else z'))
                (P.polyBatch p1.1 st.1 j) := by
            intro j; rw [eval_affineSubst]; congr 1
            cases b
            · rfl
            · simp only [↓reduceIte, P0, LinearMap.comp_apply, map_add]
              congr 1
              change st.2.2 + (projOrthoSeq st.2.1 z' + projOrthoSeq st.2.1 (projOrthoSeq st.2.1 (shiftS gv))) =
                st.2.2 + projOrthoSeq st.2.1 (z' + shiftS gv)
              rw [projOrthoSeq_idem hes]
              exact congrArg (st.2.2 + ·) ((projOrthoSeqLinear st.2.1).map_add z' (shiftS gv)).symm
          simp_rw [heval_eq]; rfl
        rw [hfn_eq]
        exact ENNReal.measurable_toReal.comp hsec_m
      rw [measureReal_def, henn,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
          hreal_meas.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun p1 => ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hsec_eq false, hsec_eq true]
    -- Apply `theorem2_step1_nonadaptive` for every fixed `p1 = (ξ, w)`!
    have hint_b : ∀ b : Bool, Integrable (fun p1 : Ξ × (Fin q → ℝ) =>
        (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
          let st := rolloutState P p1.1 0 q le_rfl p1.2
          let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
          let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
            affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
          (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))).real
          {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E})
        (P.seedLaw.prod (gaussVec q)) := by
      intro b
      have hsec_m : Measurable (fun p1 : Ξ × (Fin q → ℝ) =>
          ((shiftLaw n p k hkp').prod (gaussVec (n * p)))
            {q' | postMap b ((p1, q'.1), q'.2) ∈ E}) := by
        have hperm : Measurable (fun a : (Ξ × (Fin q → ℝ)) × (((Fin n → ℝ) × SpikeIndex p k) × (Fin (n * p) → ℝ)) =>
            postMap b ((a.1, a.2.1), a.2.2)) :=
          (hpost_meas b).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))
        exact measurable_measure_prodMk_left (hperm hE)
      have hmeas_b : Measurable (fun p1 : Ξ × (Fin q → ℝ) =>
          (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
            let st := rolloutState P p1.1 0 q le_rfl p1.2
            let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
            let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
              affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
            (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))).real
            {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E}) := by
        have hfn_eq : (fun p1 : Ξ × (Fin q → ℝ) =>
            (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map (fun q' =>
              let st := rolloutState P p1.1 0 q le_rfl p1.2
              let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
              let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
                affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
              (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))).real
              {y_gv | ((p1.1, (rolloutState P p1.1 0 q le_rfl p1.2).1), y_gv) ∈ E}) =
            fun p1 => (((shiftLaw n p k hkp').prod (gaussVec (n * p)))
              {q' | postMap b ((p1, q'.1), q'.2) ∈ E}).toReal := by
          ext p1; rw [measureReal_def]; congr 1
          set st := rolloutState P p1.1 0 q le_rfl p1.2
          have hes : IsOrthoSeq st.2.1 := rolloutState_isOrthoSeq P p1.1 0 q le_rfl p1.2
          let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
          let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
            affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
          have hswap := Measure.measurePreserving_swap (μ := shiftLaw n p k hkp') (ν := gaussVec (n * p))
          have hE_p1 : MeasurableSet {y_gv : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) |
              ((p1.1, st.1), y_gv) ∈ E} := (measurable_const.prodMk measurable_id) hE
          have hft_meas : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
              (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2)) := by
            have harg : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
                if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) := by
              cases b
              · exact measurable_fst
              · exact measurable_fst.add (projOrthoSeq_comp_meas measurable_const (hshiftS_meas.comp measurable_snd))
            exact (Measurable.of_eval fun j => (MvPolynomial.continuous_eval (ftilde j)).measurable.comp harg).prodMk
              measurable_snd
          rw [Measure.map_apply hft_meas hE_p1, ← hswap.map_eq,
            Measure.map_apply hswap.measurable (hft_meas hE_p1)]
          congr 1; ext ⟨gv, z'⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Prod.swap_prod_mk, postMap]
          have heval_eq : ∀ j : Fin r,
              MvPolynomial.eval (if b then z' + P0 (shiftMat lam gv.1 gv.2) else z') (ftilde j) =
              MvPolynomial.eval (st.2.2 + projOrthoSeq st.2.1 (if b then z' + shiftS gv else z'))
                (P.polyBatch p1.1 st.1 j) := by
            intro j; rw [eval_affineSubst]; congr 1
            cases b
            · rfl
            · simp only [↓reduceIte, P0, LinearMap.comp_apply, map_add]
              congr 1
              change st.2.2 + (projOrthoSeq st.2.1 z' + projOrthoSeq st.2.1 (projOrthoSeq st.2.1 (shiftS gv))) =
                st.2.2 + projOrthoSeq st.2.1 (z' + shiftS gv)
              rw [projOrthoSeq_idem hes]
              exact congrArg (st.2.2 + ·) ((projOrthoSeqLinear st.2.1).map_add z' (shiftS gv)).symm
          simp_rw [heval_eq]; rfl
        rw [hfn_eq]
        exact ENNReal.measurable_toReal.comp hsec_m
      exact Integrable.of_bound hmeas_b.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p1 => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        -- Each mapped measure is a probability measure so `.real ≤ 1`
        set st := rolloutState P p1.1 0 q le_rfl p1.2
        let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
        let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
          affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
        have hft_meas : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2)) := by
          have harg : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
              if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) := by
            cases b
            · exact measurable_fst
            · exact measurable_fst.add (projOrthoSeq_comp_meas measurable_const (hshiftS_meas.comp measurable_snd))
          exact (Measurable.of_eval fun j => (MvPolynomial.continuous_eval (ftilde j)).measurable.comp harg).prodMk
            measurable_snd
        have : IsProbabilityMeasure (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
            (fun q' => (fun j => MvPolynomial.eval (if b then q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2) else q'.1) (ftilde j), q'.2))) :=
          ⟨by rw [Measure.map_apply hft_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        exact measureReal_le_one)
    rw [← integral_sub (hint_b false) (hint_b true)]
    calc |∫ p1, (_ - _) ∂(P.seedLaw.prod (gaussVec q))|
        ≤ ∫ p1, |_ - _| ∂(P.seedLaw.prod (gaussVec q)) := abs_integral_le_integral_abs
      _ ≤ ∫ _p1, (C_poly * (D : ℝ) * paramM n p k lam) ∂(P.seedLaw.prod (gaussVec q)) := by
          refine integral_mono ((hint_b false).sub (hint_b true)).abs (integrable_const _) fun p1 => ?_
          set st := rolloutState P p1.1 0 q le_rfl p1.2
          have hes : IsOrthoSeq st.2.1 := rolloutState_isOrthoSeq P p1.1 0 q le_rfl p1.2
          let P0 := (projOrthoSeqLinear st.2.1).comp (flattenLinear n p)
          have hP0 : IsLinearContraction P0 := by
            intro x
            exact (projOrthoSeq_isLinearContraction hes (flattenLinear n p x)).trans
              (flattenLinear_isLinearContraction n p x)
          let ftilde : Fin r → MvPolynomial (Fin (n * p)) ℝ := fun j =>
            affineSubst st.2.2 (projOrthoSeqLinear st.2.1) (P.polyBatch p1.1 st.1 j)
          have hdeg : ∑ j : Fin r, (ftilde j).totalDegree ≤ D :=
            (Finset.sum_le_sum fun j _ => totalDegree_affineSubst_le _ _ _).trans
              (P.polyBatch_deg p1.1 st.1)
          have hstep1 := theorem2_step1_nonadaptive hk hkp hlam hDn hlam_M P0 hP0 ftilde hdeg
          have hE_p1 : MeasurableSet {y_gv : (Fin r → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) |
              ((p1.1, st.1), y_gv) ∈ E} := (measurable_const.prodMk measurable_id) hE
          have hle_tv : |((((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
                (fun q' => (fun j => MvPolynomial.eval q'.1 (ftilde j), q'.2))).real
                {y_gv | ((p1.1, st.1), y_gv) ∈ E}) -
              ((((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
                (fun q' => (fun j => MvPolynomial.eval (q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2)) (ftilde j), q'.2))).real
                {y_gv | ((p1.1, st.1), y_gv) ∈ E})| ≤
              tvDist (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
                (fun q' => (fun j => MvPolynomial.eval q'.1 (ftilde j), q'.2)))
                (((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
                (fun q' => (fun j => MvPolynomial.eval (q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2)) (ftilde j), q'.2))) := by
            refine le_csSup ?_ ⟨{y_gv | ((p1.1, st.1), y_gv) ∈ E}, hE_p1, rfl⟩
            let μ0 := ((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
                (fun q' => (fun j => MvPolynomial.eval q'.1 (ftilde j), q'.2))
            let μ1 := ((gaussVec (n * p)).prod (shiftLaw n p k hkp')).map
                (fun q' => (fun j => MvPolynomial.eval (q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2)) (ftilde j), q'.2))
            have hprob0 : IsProbabilityMeasure μ0 := by
              have hm : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
                  (fun j => MvPolynomial.eval q'.1 (ftilde j), q'.2)) :=
                (Measurable.of_eval fun j => (MvPolynomial.continuous_eval (ftilde j)).measurable.comp measurable_fst).prodMk
                  measurable_snd
              exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
            have hprob1 : IsProbabilityMeasure μ1 := by
              have hm : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
                  (fun j => MvPolynomial.eval (q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2)) (ftilde j), q'.2)) := by
                have harg : Measurable (fun q' : (Fin (n * p) → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
                    q'.1 + P0 (shiftMat lam q'.2.1 q'.2.2)) :=
                  measurable_fst.add (projOrthoSeq_comp_meas measurable_const (hshiftS_meas.comp measurable_snd))
                exact (Measurable.of_eval fun j => (MvPolynomial.continuous_eval (ftilde j)).measurable.comp harg).prodMk
                  measurable_snd
              exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
            haveI : IsProbabilityMeasure μ0 := hprob0
            haveI : IsProbabilityMeasure μ1 := hprob1
            refine ⟨1, ?_⟩
            rintro _ ⟨s, _, rfl⟩
            have h0a : 0 ≤ μ0.real s := measureReal_nonneg
            have h0b : μ0.real s ≤ 1 := measureReal_le_one
            have h1a : 0 ≤ μ1.real s := measureReal_nonneg
            have h1b : μ1.real s ≤ 1 := measureReal_le_one
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          simpa only [Bool.false_eq_true, ↓reduceIte] using hle_tv.trans hstep1
      _ = C_poly * (D : ℝ) * paramM n p k lam := by rw [integral_const, probReal_univ, one_smul]
  -- Combine via `tvDist_triangle`!
  have : IsProbabilityMeasure P_hyb :=
    ⟨by rw [Measure.map_apply (hpost_meas true) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (tvDist_triangle (protocolLaw0 hkp' P) P_hyb (protocolLaw1 hkp' lam P)).trans
    (by linarith [htv_poly, htv_pre])

/-- **Corollary 1 (Rectangular Hard-Phase Indistinguishability, End-to-End):**
In the rectangular hard phase (`0 < α < 1/2`, `β > 0`, `αβ < 1`, `1/2 - αβ < γ < (1 - αβ)/2`),
for any sequence of adaptive `(q_n, D_n)` protocols with `q_n = o(p_n / λ_n)` and `D_n = o(M_n⁻¹)`,
the total variation distance between `P_0^𝒜` and `P_1^𝒜` tends to `0` as `n → ∞`. -/
theorem corollary1_indistinguishability {α β γ : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ : 0 < β) (hαβ : α * β < 1)
    (hγ_lo : 1 / 2 - α * β < γ) (hγ_hi : γ < (1 - α * β) / 2)
    (q r D : ℕ → ℕ)
    (hq : (fun n : ℕ => (q n : ℝ)) =o[atTop]
      (fun n : ℕ => (ambientDimension β n : ℝ) / (signalStrength γ n : ℝ)))
    (hD : (fun n : ℕ => (D n : ℝ)) =o[atTop]
      (fun n : ℕ => (paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))⁻¹))
    (Ξ : ℕ → Type*) [∀ n, MeasurableSpace (Ξ n)]
    (P : ∀ n, AdaptiveProtocol n (ambientDimension β n) (q n) (r n) (D n) (Ξ n)) :
    Tendsto (fun n : ℕ =>
      if hkp : spikeSparsity α β n ≤ ambientDimension β n then
        tvDist (protocolLaw0 hkp (P n)) (protocolLaw1 hkp (signalStrength γ n) (P n))
      else 0) atTop (𝓝 0) := by
  have hdims := rectangular_dims_eventually hα0 hα hβ
  have hlam_M := corollary1_lambda_div_p_le_M_cube hα0 hα hβ hγ_hi
  have ⟨hDn, htv_zero⟩ := corollary1_tv_bound_tendsto_zero (C := C_poly) hα0 hα hβ hαβ hγ_lo hγ_hi q D hq hD
  refine squeeze_zero' ?_ ?_ htv_zero
  · exact Filter.Eventually.of_forall fun n => by
      split_ifs with hkp
      · exact tvDist_nonneg _ _
      · exact le_rfl
  · filter_upwards [hdims, hlam_M, hDn] with n ⟨hn2, _, hk1, hkp⟩ hlam_M_n hDn_n
    have hkp' : spikeSparsity α β n ≤ ambientDimension β n :=
      le_trans (Nat.le_self_pow (by norm_num) _) hkp.le
    rw [dite_eq_left hkp']
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
    exact theorem2_main_tv hk1 hkp hlam hDn_n hlam_M_n (P n)

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
