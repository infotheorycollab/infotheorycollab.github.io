import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryCompleteness
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Airy Dirichlet and Free Heat Kernels (Lemma 1(3))

This module proves Lemma 1(3) of the paper:
for all `ε > 0` and `t > 0`, the diagonal remainder
`R(ε, t) := K_free(ε; t, t) - K_Dir(ε; t, t)` satisfies
`0 ≤ R(ε, t) ≤ (2 * √(π * ε))⁻¹ * exp (-t² / ε + ε³ / 12)`.

The proof uses:
1. Classical parabolic maximum principle on `[0, T] × [0, M]` for `∂_ε - ∂_t² + t`.
2. Smooth test functions `f ∈ C_c^∞((0, ∞))` (`f ≥ 0`), comparing `u_free`, `u_Dir`, and `u_refl`
   (using `airyEig_expansion_smooth` at `ε = 0` and uniform spatial decay as `t → ∞`).
3. `ContDiffBump` approximations of `δ_r` to pass from integrated inequalities to pointwise bounds
   `0 ≤ K_free ε t r - K_Dir ε t r ≤ K_free ε (-t) r`, then specializing to `r = t`.
-/

open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace ContDiff

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Part 1: Definitions of `K_Dir`, `K_free`, and `airyHeatRem` -/

/-- The Dirichlet Airy heat kernel `K_Dir(ε; t, r) = ∑_{k=0}^∞ (e^{ε a_k} / Ai'(a_k)²) Ai(t + a_k) Ai(r + a_k)`. -/
noncomputable def K_Dir (ε t r : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 * Ai (t + airyZero k) * Ai (r + airyZero k)

/-- The free Airy heat kernel
`K_free(ε; t, r) = (2 √(πε))⁻¹ exp(-(t - r)² / (4ε) - ε(t + r)/2 + ε³/12)`. -/
noncomputable def K_free (ε t r : ℝ) : ℝ :=
  (2 * Real.sqrt (Real.pi * ε))⁻¹ *
    Real.exp (-(t - r) ^ 2 / (4 * ε) - ε / 2 * (t + r) + ε ^ 3 / 12)

/-- The diagonal heat-kernel remainder `R(ε, t) := K_free(ε; t, t) - K_Dir(ε; t, t)`. -/
noncomputable def airyHeatRem (ε t : ℝ) : ℝ :=
  K_free ε t t - K_Dir ε t t

lemma K_Dir_eq_tsum_airyEig (ε t r : ℝ) :
    K_Dir ε t r = ∑' k : ℕ, Real.exp (ε * airyZero k) * airyEig k t * airyEig k r := by
  unfold K_Dir airyEig
  congr 1; ext k
  have hne : Ai' (airyZero k) ≠ 0 := Ai'_airyZero_ne_zero k
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc]
  have hsq : |Ai' (airyZero k)| ^ 2 = Ai' (airyZero k) ^ 2 := sq_abs _
  field_simp [hne, abs_ne_zero.mpr hne]
  rw [hsq]; ring

lemma K_free_pos {ε : ℝ} (hε : 0 < ε) (t r : ℝ) : 0 < K_free ε t r := by
  unfold K_free
  exact mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)

lemma K_free_refl_diag {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    K_free ε (-t) t = (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-t ^ 2 / ε + ε ^ 3 / 12) := by
  unfold K_free
  congr 2
  ring

/-! ### Part 2: Classical parabolic maximum principle on `[0, T] × [0, M]` -/

/-- Classical parabolic maximum principle for `∂_ε - ∂_t² + t` on `[0, T] × [0, M]`:
if `v` is continuous on `[0, T] × [0, M]`, satisfies `∂_ε v - ∂_t² v + t v ≥ 0` on `(0, T] × (0, M)`,
and `v ≥ -η` (with `η ≥ 0`) on the parabolic boundary `({0} × [0, M]) ∪ ([0, T] × {0, M})`,
then `v ≥ -η` on all of `[0, T] × [0, M]`. -/
lemma parabolic_max_principle {T M η : ℝ} (hT : 0 < T) (hM : 0 < M) (hη : 0 ≤ η)
    {v vt vx vxx : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 T ×ˢ Icc 0 M))
    (hvt : ∀ ε ∈ Ioc 0 T, ∀ t ∈ Ioo 0 M, HasDerivAt (fun s => v s t) (vt ε t) ε)
    (hvx : ∀ ε ∈ Ioc 0 T, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => v ε x) (vx ε t) t)
    (hvxx : ∀ ε ∈ Ioc 0 T, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => vx ε x) (vxx ε t) t)
    (hpde : ∀ ε ∈ Ioc 0 T, ∀ t ∈ Ioo 0 M, 0 ≤ vt ε t - vxx ε t + t * v ε t)
    (hinit : ∀ t ∈ Icc 0 M, -η ≤ v 0 t)
    (hleft : ∀ ε ∈ Icc 0 T, -η ≤ v ε 0)
    (hright : ∀ ε ∈ Icc 0 T, -η ≤ v ε M) :
    ∀ ε ∈ Icc 0 T, ∀ t ∈ Icc 0 M, -η ≤ v ε t := by
  intro ε hε t ht
  -- Show `-η - δ * ε ≤ v ε t` for every `δ > 0`, then let `δ ↓ 0`.
  suffices hδ : ∀ δ > (0 : ℝ), -η - δ * ε ≤ v ε t by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (-η - v ε t) / (T + 1) := div_pos (by linarith) (by linarith)
    have h1 := hδ ((-η - v ε t) / (T + 1)) hpos
    have h2 : (-η - v ε t) / (T + 1) * ε ≤ (-η - v ε t) / (T + 1) * T :=
      mul_le_mul_of_nonneg_left hε.2 hpos.le
    have h3 : (-η - v ε t) / (T + 1) * T < -η - v ε t := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < T + 1)]
      nlinarith
    linarith
  intro δ hδ
  let w : ℝ × ℝ → ℝ := fun p => v p.1 p.2 + δ * p.1 + η
  have hw_cont : ContinuousOn w (Icc 0 T ×ˢ Icc 0 M) :=
    (hv_cont.add (continuousOn_const.mul continuous_fst.continuousOn)).add continuousOn_const
  have hcomp : IsCompact (Icc 0 T ×ˢ Icc 0 M) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 T ×ˢ Icc 0 M).Nonempty := ⟨(0, 0), ⟨⟨le_refl 0, hT.le⟩, ⟨le_refl 0, hM.le⟩⟩⟩
  obtain ⟨⟨ε₀, t₀⟩, hmem₀, hmin₀⟩ := hcomp.exists_isMinOn hne hw_cont
  suffices hw_nn : 0 ≤ w (ε₀, t₀) by
    have hle : w (ε₀, t₀) ≤ w (ε, t) := hmin₀ (⟨hε, ht⟩ : (ε, t) ∈ Icc 0 T ×ˢ Icc 0 M)
    change 0 ≤ v ε₀ t₀ + δ * ε₀ + η at hw_nn
    change v ε₀ t₀ + δ * ε₀ + η ≤ v ε t + δ * ε + η at hle
    linarith
  by_contra hw_neg
  push Not at hw_neg
  have hε₀_pos : 0 < ε₀ := by
    rcases eq_or_lt_of_le hmem₀.1.1 with h0 | hpos
    · exfalso
      have h0' : ε₀ = 0 := h0.symm
      have := hinit t₀ hmem₀.2
      change v ε₀ t₀ + δ * ε₀ + η < 0 at hw_neg
      rw [h0', mul_zero, add_zero] at hw_neg; linarith
    · exact hpos
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le hmem₀.2.1 with h0 | hpos
    · exfalso
      have h0' : t₀ = 0 := h0.symm
      have := hleft ε₀ hmem₀.1
      change v ε₀ t₀ + δ * ε₀ + η < 0 at hw_neg
      rw [h0'] at hw_neg; nlinarith [hmem₀.1.1]
    · exact hpos
  have ht₀_lt : t₀ < M := by
    rcases eq_or_lt_of_le hmem₀.2.2 with hM_eq | hlt
    · exfalso
      have hM_eq' : t₀ = M := hM_eq
      have := hright ε₀ hmem₀.1
      change v ε₀ t₀ + δ * ε₀ + η < 0 at hw_neg
      rw [hM_eq'] at hw_neg; nlinarith [hmem₀.1.1]
    · exact hlt
  have hε₀_mem : ε₀ ∈ Ioc 0 T := ⟨hε₀_pos, hmem₀.1.2⟩
  have ht₀_mem : t₀ ∈ Ioo 0 M := ⟨ht₀_pos, ht₀_lt⟩
  -- 1. `vt ε₀ t₀ + δ ≤ 0` (left-sided derivative at minimum in `ε`!).
  have hvt_le : vt ε₀ t₀ + δ ≤ 0 := by
    have hd : HasDerivAt (fun s => w (s, t₀)) (vt ε₀ t₀ + δ) ε₀ := by
      have h1 := ((hvt ε₀ hε₀_mem t₀ ht₀_mem).add ((hasDerivAt_id ε₀).const_mul δ)).add_const η
      exact h1.congr_deriv (by ring)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have hleft_tend : Tendsto (slope (fun s => w (s, t₀)) ε₀) (nhdsWithin ε₀ (Iio ε₀)) (nhds (vt ε₀ t₀ + δ)) :=
      hslope.mono_left (nhdsWithin_mono ε₀ (fun s hs => ne_of_lt hs))
    refine le_of_tendsto hleft_tend ?_
    filter_upwards [inter_mem_nhdsWithin (Iio ε₀) (Ioi_mem_nhds hε₀_pos)] with s hs
    have hs_lt : s < ε₀ := hs.1
    have hs_pos : 0 < s := hs.2
    have hs_mem : (s, t₀) ∈ Icc 0 T ×ˢ Icc 0 M :=
      ⟨⟨hs_pos.le, le_trans hs_lt.le hmem₀.1.2⟩, hmem₀.2⟩
    have hge : w (ε₀, t₀) ≤ w (s, t₀) := hmin₀ hs_mem
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  -- 2. `vx ε₀ t₀ = 0` (interior minimum in `t`).
  have hvx_eq : vx ε₀ t₀ = 0 := by
    have hloc : IsLocalMin (fun x => w (ε₀, x)) t₀ := by
      filter_upwards [Ioo_mem_nhds ht₀_pos ht₀_lt] with x hx
      exact hmin₀ ⟨hmem₀.1, ⟨hx.1.le, hx.2.le⟩⟩
    have hd : HasDerivAt (fun x => w (ε₀, x)) (vx ε₀ t₀) t₀ :=
      ((hvx ε₀ hε₀_mem t₀ ht₀_mem).add_const (δ * ε₀)).add_const η
    exact hloc.hasDerivAt_eq_zero hd
  -- 3. `0 ≤ vxx ε₀ t₀` (second derivative at interior minimum in `t`).
  have hvxx_nn : 0 ≤ vxx ε₀ t₀ := by
    by_contra hneg
    push Not at hneg
    -- Since `vx ε₀ t₀ = 0` and `(vx ε₀)' t₀ = vxx ε₀ t₀ < 0`, `vx ε₀ x < 0` on `(t₀, t₀ + r)`!
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hvxx ε₀ hε₀_mem t₀ ht₀_mem)
    have hright_tend : Tendsto (slope (vx ε₀) t₀) (nhdsWithin t₀ (Ioi t₀)) (nhds (vxx ε₀ t₀)) :=
      hslope.mono_left (nhdsWithin_mono t₀ (fun x hx => ne_of_gt hx))
    have hev_neg : ∀ᶠ x in nhdsWithin t₀ (Ioi t₀), vx ε₀ x < 0 := by
      filter_upwards [hright_tend.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with x hx hgt
      rw [slope_def_field, hvx_eq, sub_zero] at hx
      have hgt' : t₀ < x := hgt
      have hpos : 0 < x - t₀ := by linarith
      exact (div_neg_iff.mp hx).resolve_left (by intro h; linarith) |>.1
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
    obtain ⟨r, hr_pos, hr⟩ := hev_neg
    let r' : ℝ := min (r / 2) ((M - t₀) / 2)
    have hr'_pos : 0 < r' := lt_min (by positivity) (by linarith)
    have ht1_mem : t₀ + r' ∈ Ioo 0 M := ⟨by linarith, by linarith [min_le_right (r / 2) ((M - t₀) / 2)]⟩
    -- By MVT on `[t₀, t₀ + r']`, `w(ε₀, t₀ + r') < w(ε₀, t₀)`, contradiction!
    obtain ⟨c, hc, hslope_w⟩ := exists_hasDerivAt_eq_slope (fun x => w (ε₀, x)) (vx ε₀) (by linarith : t₀ < t₀ + r')
      (fun x hx => (((hvx ε₀ hε₀_mem x ⟨by linarith [hx.1], by linarith [hx.2, ht1_mem.2]⟩).add_const (δ * ε₀)).add_const η).continuousAt.continuousWithinAt)
      (fun x hx => ((hvx ε₀ hε₀_mem x ⟨by linarith [hx.1], by linarith [hx.2, ht1_mem.2]⟩).add_const (δ * ε₀)).add_const η)
    have hc_neg : vx ε₀ c < 0 := hr (by rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]; linarith [hc.2, min_le_left (r / 2) ((M - t₀) / 2)]) hc.1
    have hw_lt : w (ε₀, t₀ + r') < w (ε₀, t₀) := by
      have : (w (ε₀, t₀ + r') - w (ε₀, t₀)) / (t₀ + r' - t₀) < 0 := by rw [← hslope_w]; exact hc_neg
      have hden : 0 < t₀ + r' - t₀ := by linarith
      have := (div_neg_iff.mp this).resolve_left (by intro h; linarith) |>.1
      linarith
    have hge : w (ε₀, t₀) ≤ w (ε₀, t₀ + r') := hmin₀ ⟨hmem₀.1, ⟨ht1_mem.1.le, ht1_mem.2.le⟩⟩
    linarith
  -- 4. Combine with PDE at `(ε₀, t₀)`!
  have hv_neg : v ε₀ t₀ < 0 := by
    dsimp only [w] at hw_neg
    nlinarith [hmem₀.1.1, hη]
  have hp := hpde ε₀ hε₀_mem t₀ ht₀_mem
  nlinarith

/-! ### Part 3: PDE and regularity for `K_free` -/

/-- Exact PDE `(∂_ε - ∂_t² + t) K_free(ε; t, r) = 0` for `ε > 0`. -/
lemma K_free_pde {ε : ℝ} (hε : 0 < ε) (t r : ℝ) :
    let E := -(t - r) ^ 2 / (4 * ε) - ε / 2 * (t + r) + ε ^ 3 / 12
    let Kt := (-(t - r) / (2 * ε) - ε / 2) * K_free ε t r
    let Ktt := ((-(t - r) / (2 * ε) - ε / 2) ^ 2 - 1 / (2 * ε)) * K_free ε t r
    let Kε := (-1 / (2 * ε) + (t - r) ^ 2 / (4 * ε ^ 2) - (t + r) / 2 + ε ^ 2 / 4) * K_free ε t r
    HasDerivAt (fun s => K_free s t r) Kε ε ∧
    HasDerivAt (fun x => K_free ε x r) Kt t ∧
    HasDerivAt (fun x => (-(x - r) / (2 * ε) - ε / 2) * K_free ε x r) Ktt t ∧
    Kε - Ktt + t * K_free ε t r = 0 := by
  intro E Kt Ktt Kε
  have hpi : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have hsq : 0 < Real.sqrt (Real.pi * ε) := Real.sqrt_pos.mpr hpi
  -- 1. `HasDerivAt` in `ε`:
  have h1 : HasDerivAt (fun s => K_free s t r) Kε ε := by
    have hpref : HasDerivAt (fun s => (2 * Real.sqrt (Real.pi * s))⁻¹)
        ((-1 / (2 * ε)) * (2 * Real.sqrt (Real.pi * ε))⁻¹) ε := by
      have hd_sqrt : HasDerivAt (fun s => Real.sqrt (Real.pi * s))
          (Real.pi / (2 * Real.sqrt (Real.pi * ε))) ε := by
        have h := ((hasDerivAt_id ε).const_mul Real.pi).sqrt hpi.ne'
        exact h.congr_deriv (by change Real.pi * 1 / (2 * Real.sqrt (Real.pi * ε)) = _; field_simp [hsq.ne'])
      have hd_mul : HasDerivAt (fun s => 2 * Real.sqrt (Real.pi * s))
          (2 * (Real.pi / (2 * Real.sqrt (Real.pi * ε)))) ε := hd_sqrt.const_mul 2
      have hd_inv := hd_mul.inv (by positivity)
      refine hd_inv.congr_deriv ?_
      have hsq2 : Real.sqrt (Real.pi * ε) ^ 2 = Real.pi * ε := Real.sq_sqrt hpi.le
      field_simp [hsq.ne', hε.ne', Real.pi_pos.ne']
      nlinarith [hsq2]
    have hexp_arg : HasDerivAt (fun s => -(t - r) ^ 2 / (4 * s) - s / 2 * (t + r) + s ^ 3 / 12)
        ((t - r) ^ 2 / (4 * ε ^ 2) - (t + r) / 2 + ε ^ 2 / 4) ε := by
      have ha : HasDerivAt (fun s => -(t - r) ^ 2 / (4 * s)) ((t - r) ^ 2 / (4 * ε ^ 2)) ε := by
        have h := ((hasDerivAt_id ε).const_mul 4).inv (show (4 : ℝ) * id ε ≠ 0 by change 4 * ε ≠ 0; positivity)
        have h2 := h.const_mul (-(t - r) ^ 2)
        have h3 : (fun s => -(t - r) ^ 2 / (4 * s)) = fun s => -(t - r) ^ 2 * (4 * s)⁻¹ := by
          ext s; ring
        rw [h3]; exact h2.congr_deriv (by change -(t - r) ^ 2 * (-(4 * 1) / (4 * ε) ^ 2) = _; field_simp [hε.ne'])
      have hb : HasDerivAt (fun s => s / 2 * (t + r)) ((t + r) / 2) ε := by
        have h := ((hasDerivAt_id ε).div_const 2).mul_const (t + r)
        exact h.congr_deriv (by ring)
      have hc : HasDerivAt (fun s => s ^ 3 / 12) (ε ^ 2 / 4) ε := by
        have h := ((hasDerivAt_id ε).pow 3).div_const 12
        exact h.congr_deriv (by change (3 * ε ^ 2 * 1) / 12 = _; ring)
      exact (ha.sub hb).add hc
    have hprod := hpref.mul hexp_arg.exp
    refine hprod.congr_deriv ?_
    unfold Kε K_free; ring
  -- 2. `HasDerivAt` in `t`:
  have h2 : HasDerivAt (fun x => K_free ε x r) Kt t := by
    have hexp_arg : HasDerivAt (fun x => -(x - r) ^ 2 / (4 * ε) - ε / 2 * (x + r) + ε ^ 3 / 12)
        (-(t - r) / (2 * ε) - ε / 2) t := by
      have ha : HasDerivAt (fun x => -(x - r) ^ 2 / (4 * ε)) (-(t - r) / (2 * ε)) t := by
        have h := (((hasDerivAt_id t).sub_const r).pow 2).neg.div_const (4 * ε)
        exact h.congr_deriv (by change -(2 * (t - r) ^ 1 * 1) / (4 * ε) = _; field_simp [hε.ne']; ring)
      have hb : HasDerivAt (fun x => ε / 2 * (x + r)) (ε / 2) t := by
        have h := ((hasDerivAt_id t).add_const r).const_mul (ε / 2)
        exact h.congr_deriv (by ring)
      exact ((ha.sub hb).add_const _).congr_deriv (by ring)
    have hprod := hexp_arg.exp.const_mul (2 * Real.sqrt (Real.pi * ε))⁻¹
    refine hprod.congr_deriv ?_
    unfold Kt K_free; ring
  -- 3. Second derivative in `t`:
  have h3 : HasDerivAt (fun x => (-(x - r) / (2 * ε) - ε / 2) * K_free ε x r) Ktt t := by
    have hf : HasDerivAt (fun x => -(x - r) / (2 * ε) - ε / 2) (-1 / (2 * ε)) t := by
      have h := ((((hasDerivAt_id t).sub_const r).neg).div_const (2 * ε)).sub_const (ε / 2)
      exact h.congr_deriv (by ring)
    have hprod := hf.mul h2
    refine hprod.congr_deriv ?_
    unfold Ktt Kt; ring
  -- 4. Pure algebraic cancellation!
  have h4 : Kε - Ktt + t * K_free ε t r = 0 := by
    unfold Kε Ktt
    field_simp [hε.ne']
    ring
  exact ⟨h1, h2, h3, h4⟩

/-! ### Part 4: Integrated comparison via smooth test functions `f ∈ C_c^∞((0, ∞))` -/

set_option maxHeartbeats 2400000 in
/-- For every nonnegative `f ∈ C_c^∞((0, ∞))` and every `ε > 0, t > 0`,
`0 ≤ ∫_0^∞ (K_free(ε; t, r) - K_Dir(ε; t, r)) f(r) dr ≤ ∫_0^∞ K_free(ε; -t, r) f(r) dr`. -/
lemma integral_airyHeat_comparison {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi 0)
    (hf_nn : ∀ r, 0 ≤ f r) {ε₀ t₀ : ℝ} (hε₀ : 0 < ε₀) (ht₀ : 0 < t₀) :
    (0 ≤ (∫ r in Ioi (0 : ℝ), K_free ε₀ t₀ r * f r) - ∫ r in Ioi (0 : ℝ), K_Dir ε₀ t₀ r * f r) ∧
    ((∫ r in Ioi (0 : ℝ), K_free ε₀ t₀ r * f r) - ∫ r in Ioi (0 : ℝ), K_Dir ε₀ t₀ r * f r ≤
      ∫ r in Ioi (0 : ℝ), K_free ε₀ (-t₀) r * f r) := by
  -- Find `0 < a < b` such that `tsupport f ⊆ Ioo a b`, and bound `|f| ≤ F_max`.
  have hts_bdd : ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport f ⊆ Ioo a b := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨x_min, hx_min, hmin⟩ := hsupp.exists_isMinOn hne continuousOn_id
      obtain ⟨x_max, hx_max, hmax⟩ := hsupp.exists_isMaxOn hne continuousOn_id
      have hx_min_pos : 0 < x_min := hpos hx_min
      have hmin_le : ∀ x ∈ tsupport f, x_min ≤ x := fun x hx => hmin hx
      have hmax_ge : ∀ x ∈ tsupport f, x ≤ x_max := fun x hx => hmax hx
      refine ⟨x_min / 2, x_max + 1, by linarith, by linarith [hmin_le x_max hx_max], fun x hx => ?_⟩
      exact ⟨by linarith [hmin_le x hx], by linarith [hmax_ge x hx]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, 2, zero_lt_one, one_lt_two, by rw [hne]; exact empty_subset _⟩
  obtain ⟨a, b, ha, hab, hsub⟩ := hts_bdd
  have hf_zero_outside : ∀ r, r ∉ Ioo a b → f r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hr (hsub hmem))
  obtain ⟨F_max, hF_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn : ContinuousOn f (Icc a b))
  have hF_le : ∀ r, f r ≤ max F_max 1 := by
    intro r
    by_cases hr : r ∈ Ioo a b
    · have h1 := hF_max r ⟨hr.1.le, hr.2.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn r)] at h1
      exact le_trans h1 (le_max_left _ _)
    · rw [hf_zero_outside r hr]; exact le_trans zero_le_one (le_max_right _ _)
  let F₀ : ℝ := max F_max 1
  have hF₀_pos : 0 < F₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Spectral coefficients `c k := ∫_0^∞ f(r) ψ_k(r) dr`, with rapid decay!
  let c : ℕ → ℝ := fun k => ∫ r in Ioi (0 : ℝ), f r * airyEig k r
  obtain ⟨M_eig, hM_eig_pos, hM_eig⟩ := exists_airyEig_uniform_bound
  obtain ⟨C5, hC5_nn, hC5⟩ := airyEig_coeff_rapid_decay hf hsupp hpos 5
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := airyZero_growth
  have hsum_p2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine (h.comp_injective Nat.succ_injective).congr fun k => ?_
    simp [Nat.cast_succ]
  -- Summability of `|a_k|^2 * |c k|` (which dominates `|c k|`, `|a_k * c k|`, and `|a_k^2 * c k|`!):
  have hsum_ak2_c : Summable (fun k : ℕ => (-airyZero k) ^ 2 * |c k|) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hsum_p2.mul_left (C5 / c₁ ^ 3))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 := hC5 k
    have hak_pos : 0 < -airyZero k := by linarith [airyZero_neg k]
    have h2 : (-airyZero k) ^ 2 * |c k| ≤ C5 / (-airyZero k) ^ 3 := by
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (-airyZero k))
      have h4 : (-airyZero k) ^ 2 * (C5 / (-airyZero k) ^ 5) = C5 / (-airyZero k) ^ 3 := by
        field_simp [hak_pos.ne']
      linarith
    have hpow : c₁ ^ 3 * ((k : ℝ) + 1) ^ 2 ≤ (-airyZero k) ^ 3 := by
      have hp := pow_le_pow_left₀ (by positivity) (hc₁ k) 3
      have hpeq : (c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 = c₁ ^ 3 * ((k : ℝ) + 1) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hk_pos.le]; norm_num
      linarith
    have hdiv : C5 / (-airyZero k) ^ 3 ≤ C5 / (c₁ ^ 3 * ((k : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_left hC5_nn (by positivity) hpow
    calc (-airyZero k) ^ 2 * |c k| ≤ C5 / (-airyZero k) ^ 3 := h2
      _ ≤ C5 / (c₁ ^ 3 * ((k : ℝ) + 1) ^ 2) := hdiv
      _ = (C5 / c₁ ^ 3) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
  have hsum_c : Summable (fun k : ℕ => |c k|) := by
    have hmin_ak : 0 < -airyZero 0 := by linarith [airyZero_neg 0]
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hsum_ak2_c.mul_left ((-airyZero 0) ^ 2)⁻¹)
    have hge : -airyZero 0 ≤ -airyZero k := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hlt
      · exact le_refl _
      · linarith [airyZero_strictAnti hlt]
    have hsq : (-airyZero 0) ^ 2 ≤ (-airyZero k) ^ 2 := pow_le_pow_left₀ hmin_ak.le hge 2
    rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hmin_ak)]
    nlinarith [abs_nonneg (c k)]
  have hsum_ak_c : Summable (fun k : ℕ => (-airyZero k) * |c k|) := by
    have hmin_ak : 0 < -airyZero 0 := by linarith [airyZero_neg 0]
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by linarith [airyZero_neg k]) (abs_nonneg _))
      (fun k => ?_) (hsum_ak2_c.mul_left (-airyZero 0)⁻¹)
    have hge : -airyZero 0 ≤ -airyZero k := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hlt
      · exact le_refl _
      · linarith [airyZero_strictAnti hlt]
    rw [inv_mul_eq_div, le_div_iff₀ hmin_ak]
    have h1 := mul_le_mul_of_nonneg_right hge (show 0 ≤ (-airyZero k) * |c k| from mul_nonneg (by linarith [airyZero_neg k]) (abs_nonneg _))
    linarith [show (-airyZero k) * ((-airyZero k) * |c k|) = (-airyZero k) ^ 2 * |c k| by ring]
  -- Define `u_Dir`, `u_free`, `u_refl`!
  let u_Dir : ℝ → ℝ → ℝ := fun ε t => ∑' k : ℕ, Real.exp (ε * airyZero k) * c k * airyEig k t
  let u_free : ℝ → ℝ → ℝ := fun ε t => if ε ≤ 0 then f t else ∫ r in Ioi (0 : ℝ), K_free ε t r * f r
  let u_refl : ℝ → ℝ → ℝ := fun ε t => if ε ≤ 0 then 0 else ∫ r in Ioi (0 : ℝ), K_free ε (-t) r * f r
  -- Note `u_Dir ε₀ t₀ = ∫_0^∞ K_Dir ε₀ t₀ r * f r dr` by Fubini/dominated convergence!
  have huDir_eq_int : u_Dir ε₀ t₀ = ∫ r in Ioi (0 : ℝ), K_Dir ε₀ t₀ r * f r := by
    have hrew : ∀ r, K_Dir ε₀ t₀ r * f r = ∑' k : ℕ, Real.exp (ε₀ * airyZero k) * airyEig k t₀ * (f r * airyEig k r) := by
      intro r
      rw [K_Dir_eq_tsum_airyEig, ← tsum_mul_right]
      exact tsum_congr fun k => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hrew)]
    have htsum := integral_tsum (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun k r => Real.exp (ε₀ * airyZero k) * airyEig k t₀ * (f r * airyEig k r))
      (fun k => (continuous_const.mul (hf.continuous.mul ((continuous_Ai.comp (continuous_id.add continuous_const)).div_const _))).aestronglyMeasurable)
      (by
        -- `∑' k, ∫⁻ r in Ioi 0, ‖e^{ε₀ a_k} ψ_k(t₀) (f r ψ_k(r))‖ₑ ≠ ⊤`
        have hterm_le : ∀ k : ℕ, ∫⁻ r in Ioi (0 : ℝ), ‖Real.exp (ε₀ * airyZero k) * airyEig k t₀ * (f r * airyEig k r)‖ₑ ≤
            ENNReal.ofReal (Real.exp (ε₀ * airyZero k) * M_eig ^ 2 * F₀ * (b - a)) := by
          intro k
          have hsupp_eq : ∫⁻ r in Ioi (0 : ℝ), ‖Real.exp (ε₀ * airyZero k) * airyEig k t₀ * (f r * airyEig k r)‖ₑ =
              ∫⁻ r in Icc a b, ‖Real.exp (ε₀ * airyZero k) * airyEig k t₀ * (f r * airyEig k r)‖ₑ := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
            congr 1; ext r
            by_cases hr : r ∈ Ioo a b
            · have hr1 : r ∈ Ioi (0 : ℝ) := lt_trans ha hr.1
              have hr2 : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
              simp [hr1, hr2]
            · have hfr : f r = 0 := hf_zero_outside r hr
              by_cases hr1 : r ∈ Ioi (0 : ℝ) <;> by_cases hr2 : r ∈ Icc a b <;> simp [hr1, hr2, hfr]
          rw [hsupp_eq]
          calc ∫⁻ r in Icc a b, ‖Real.exp (ε₀ * airyZero k) * airyEig k t₀ * (f r * airyEig k r)‖ₑ
              ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (Real.exp (ε₀ * airyZero k) * M_eig ^ 2 * F₀) := by
                refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
                filter_upwards with r hr
                rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hf_nn r)]
                have h1 : |airyEig k t₀| ≤ M_eig := hM_eig k t₀ ht₀.le
                have h2 : |airyEig k r| ≤ M_eig := hM_eig k r (le_trans ha.le hr.1)
                have h3 : f r ≤ F₀ := hF_le r
                have hp1 : |airyEig k t₀| * |airyEig k r| ≤ M_eig ^ 2 := by
                  rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hM_eig_pos.le
                have hp2 : Real.exp (ε₀ * airyZero k) * |airyEig k t₀| * (f r * |airyEig k r|) =
                    Real.exp (ε₀ * airyZero k) * (|airyEig k t₀| * |airyEig k r|) * f r := by ring
                rw [hp2]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Real.exp_pos _).le) h3 (hf_nn r) (by positivity)
            _ = ENNReal.ofReal (Real.exp (ε₀ * airyZero k) * M_eig ^ 2 * F₀) * volume (Icc a b) := by
                rw [setLIntegral_const]
            _ = ENNReal.ofReal (Real.exp (ε₀ * airyZero k) * M_eig ^ 2 * F₀ * (b - a)) := by
                rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        have hsum_exp : Summable (fun k : ℕ => Real.exp (ε₀ * airyZero k)) := by
          refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) (hsum_p2.mul_left (6 / (ε₀ * c₁) ^ 3))
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hpos_x : 0 < ε₀ * (-airyZero k) := mul_pos hε₀ (by linarith [airyZero_neg k])
          have hexp_ge : (ε₀ * (-airyZero k)) ^ 3 / 6 ≤ Real.exp (ε₀ * (-airyZero k)) := by
            have := Real.sum_le_exp_of_nonneg hpos_x.le 4
            simp [Finset.sum_range_succ, Nat.factorial] at this
            rw [show ε₀ * -airyZero k = -(ε₀ * airyZero k) by ring]
            nlinarith [sq_nonneg (ε₀ * airyZero k), show 0 < -(ε₀ * airyZero k) by linarith]
          have h1 : Real.exp (ε₀ * airyZero k) ≤ 6 / (ε₀ * (-airyZero k)) ^ 3 := by
            rw [show ε₀ * airyZero k = -(ε₀ * (-airyZero k)) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hpos_x 3)]
            rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
            linarith
          have hpow : (ε₀ * c₁) ^ 3 * ((k : ℝ) + 1) ^ 2 ≤ (ε₀ * (-airyZero k)) ^ 3 := by
            have hge : ε₀ * c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ ε₀ * (-airyZero k) := by
              have := mul_le_mul_of_nonneg_left (hc₁ k) hε₀.le; linarith
            have hp := pow_le_pow_left₀ (by positivity) hge 3
            have hpeq : (ε₀ * c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 = (ε₀ * c₁) ^ 3 * ((k : ℝ) + 1) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hk_pos.le]; norm_num
            linarith
          calc Real.exp (ε₀ * airyZero k) ≤ 6 / (ε₀ * (-airyZero k)) ^ 3 := h1
            _ ≤ 6 / ((ε₀ * c₁) ^ 3 * ((k : ℝ) + 1) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
            _ = (6 / (ε₀ * c₁) ^ 3) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
        refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) ?_)
        have hsum_rhs : Summable (fun k : ℕ => Real.exp (ε₀ * airyZero k) * M_eig ^ 2 * F₀ * (b - a)) :=
          ((hsum_exp.mul_right (M_eig ^ 2)).mul_right F₀).mul_right (b - a)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (by linarith)) hsum_rhs]
        exact ENNReal.ofReal_lt_top)
    rw [htsum]
    unfold u_Dir c
    exact tsum_congr fun k => by rw [integral_const_mul]; ring
  -- Now set `T := ε₀` and show `0 ≤ u_free ε₀ t₀ - u_Dir ε₀ t₀ ≤ u_refl ε₀ t₀` by applying
  -- `parabolic_max_principle` on `[0, ε₀] × [0, M]` for arbitrarily large `M > max t₀ b`!
  -- First, rewrite `u_free` and `u_refl` as interval integrals over `a..b` for `ε > 0`.
  have hufree_ab : ∀ ε > (0 : ℝ), ∀ t, u_free ε t = ∫ r in a..b, K_free ε t r * f r := by
    intro ε hε t
    unfold u_free; rw [if_neg (not_le.mpr hε), intervalIntegral.integral_of_le hab.le]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases hr : r ∈ Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha hr.1), Set.mem_Ioc.mpr ⟨hr.1, hr.2.le⟩]
    · have hfr : f r = 0 := hf_zero_outside r hr
      by_cases h1 : r ∈ Ioi (0 : ℝ) <;> by_cases h2 : r ∈ Ioc a b <;> simp [h1, h2, hfr]
  have hurefl_ab : ∀ ε > (0 : ℝ), ∀ t, u_refl ε t = ∫ r in a..b, K_free ε (-t) r * f r := by
    intro ε hε t
    unfold u_refl; rw [if_neg (not_le.mpr hε), intervalIntegral.integral_of_le hab.le]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases hr : r ∈ Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha hr.1), Set.mem_Ioc.mpr ⟨hr.1, hr.2.le⟩]
    · have hfr : f r = 0 := hf_zero_outside r hr
      by_cases h1 : r ∈ Ioi (0 : ℝ) <;> by_cases h2 : r ∈ Ioc a b <;> simp [h1, h2, hfr]
  -- Helper: Gaussian decay `sup_{0 < ε ≤ ε₀} (2√(πε))⁻¹ exp(-d²/(4ε)) ≤ C_d` and `→ 0` as `d → ∞`!
  have hgauss_bound : ∀ (ε d : ℝ), 0 < ε → 0 < d →
      (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-d ^ 2 / (4 * ε)) ≤ 2 / (Real.sqrt Real.pi * d) := by
    intro ε d hε hd
    -- `exp(-d²/(4ε)) ≤ 1 / (1 + d²/(4ε)) ≤ 4ε / d²`? Wait: `√(4ε/d²) = 2√ε / d`, and `x e^{-x²} ≤ 1`!
    -- Specifically, `e^{x²} ≥ x` for `x > 0` (`e^u ≥ u` for `u = x²`, wait: `e^{x²} ≥ 1 + x² ≥ 2x`? No, `1 + x² ≥ 2x` ALWAYS!).
    -- So `x * e^{-x²} ≤ 1/2` for ALL `x > 0`!
    -- Apply with `x = d / (2√ε)`: `(d / (2√ε)) * exp(-d²/(4ε)) ≤ 1/2`, so `(2√ε)⁻¹ exp(-d²/(4ε)) ≤ 1 / (2d)`!
    let x : ℝ := d / (2 * Real.sqrt ε)
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = d ^ 2 / (4 * ε) := by
      unfold x; rw [div_pow, mul_pow, Real.sq_sqrt hε.le]; ring
    have hexp_le : Real.exp (-d ^ 2 / (4 * ε)) ≤ 1 / (2 * x) := by
      rw [show -d ^ 2 / (4 * ε) = -(x ^ 2) by rw [hx_sq]; ring, Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
      nlinarith [sq_nonneg (x - 1)]
    have hmul : (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-d ^ 2 / (4 * ε)) ≤
        (2 * Real.sqrt (Real.pi * ε))⁻¹ * (1 / (2 * x)) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hsimp : (2 * Real.sqrt (Real.pi * ε))⁻¹ * (1 / (2 * x)) = 1 / (2 * Real.sqrt Real.pi * d) := by
      unfold x
      rw [Real.sqrt_mul Real.pi_pos.le]
      field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne', Real.sqrt_pos.mpr hε |>.ne', hd.ne']
    rw [hsimp] at hmul
    have hle : 1 / (2 * Real.sqrt Real.pi * d) ≤ 2 / (Real.sqrt Real.pi * d) := by
      have hden : 0 < Real.sqrt Real.pi * d := by positivity
      rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
    linarith
  -- Even better: `x^3 * exp(-x^2) ≤ 2` gives `O(ε / d^3)` decay for `u_refl` as `ε ↓ 0`!
  have hgauss_eps_bound : ∀ (ε d : ℝ), 0 < ε → 0 < d →
      (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-d ^ 2 / (4 * ε)) ≤ 8 * ε / (Real.sqrt Real.pi * d ^ 3) := by
    intro ε d hε hd
    let x : ℝ := d / (2 * Real.sqrt ε)
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = d ^ 2 / (4 * ε) := by
      unfold x; rw [div_pow, mul_pow, Real.sq_sqrt hε.le]; ring
    have hexp_le : Real.exp (-d ^ 2 / (4 * ε)) ≤ 2 / x ^ 3 := by
      rw [show -d ^ 2 / (4 * ε) = -(x ^ 2) by rw [hx_sq]; ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx_pos 3)]
      have h1 : 1 + x ^ 2 + (x ^ 2) ^ 2 / 2 ≤ Real.exp (x ^ 2) := by
        have := Real.sum_le_exp_of_nonneg (sq_nonneg x) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      nlinarith [sq_nonneg (x ^ 2 - x)]
    have hmul : (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-d ^ 2 / (4 * ε)) ≤
        (2 * Real.sqrt (Real.pi * ε))⁻¹ * (2 / x ^ 3) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hsimp : (2 * Real.sqrt (Real.pi * ε))⁻¹ * (2 / x ^ 3) = 8 * ε / (Real.sqrt Real.pi * d ^ 3) := by
      unfold x
      rw [Real.sqrt_mul Real.pi_pos.le]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne', Real.sqrt_pos.mpr hε |>.ne', hd.ne']
      nlinarith [hsq]
    linarith
  -- Now prove continuity, PDE, and boundary conditions of `u_Dir`, `u_free`, `u_refl` on `[0, ε₀] × [0, M]`
  -- for any `M > max t₀ b`, and apply `parabolic_max_principle`!
  -- Actually, let's prove `∀ η > 0, -η ≤ u_free ε₀ t₀ - u_Dir ε₀ t₀ ∧ u_free ε₀ t₀ - u_Dir ε₀ t₀ ≤ u_refl ε₀ t₀ + η`!
  suffices hη_both : ∀ η > (0 : ℝ),
      -η ≤ u_free ε₀ t₀ - u_Dir ε₀ t₀ ∧ u_free ε₀ t₀ - u_Dir ε₀ t₀ ≤ u_refl ε₀ t₀ + η by
    have h1 : 0 ≤ u_free ε₀ t₀ - u_Dir ε₀ t₀ := by
      by_contra hlt; push Not at hlt
      have := (hη_both (-(u_free ε₀ t₀ - u_Dir ε₀ t₀) / 2) (by linarith)).1; linarith
    have h2 : u_free ε₀ t₀ - u_Dir ε₀ t₀ ≤ u_refl ε₀ t₀ := by
      by_contra hlt; push Not at hlt
      have := (hη_both ((u_free ε₀ t₀ - u_Dir ε₀ t₀ - u_refl ε₀ t₀) / 2) (by linarith)).2; linarith
    rw [← huDir_eq_int]
    unfold u_free at h1
    unfold u_free u_refl at h2
    simp only [not_le.mpr hε₀, ↓reduceIte] at h1 h2
    exact ⟨h1, h2⟩
  intro η hη
  let B₀ : ℝ := max t₀ (b + 1 + 4 * Real.exp (ε₀ ^ 3 / 12) * F₀ * (b - a) / (Real.sqrt Real.pi * η))
  -- Choose `M > B₀` large enough that `|u_Dir ε M| ≤ η / 2` and `0 ≤ u_free ε M ≤ η / 2` for all `ε ∈ [0, ε₀]`!
  have huDir_decay : ∃ M > B₀, ∀ ε ∈ Icc 0 ε₀, |u_Dir ε M| ≤ η / 2 := by
    -- Pick `N` so that `∑_{k ≥ N} |c k| * M_eig < η / 4`.
    have htail : Tendsto (fun N => ∑' k, |c (k + N)| * M_eig) atTop (nhds 0) := by
      have htend := (hsum_c.mul_right M_eig).hasSum.tendsto_sum_nat
      have hsub : Tendsto (fun N => (∑' k, |c k| * M_eig) - ∑ k ∈ Finset.range N, |c k| * M_eig) atTop
          (nhds ((∑' k, |c k| * M_eig) - ∑' k, |c k| * M_eig)) := tendsto_const_nhds.sub htend
      rw [sub_self] at hsub
      refine hsub.congr fun N => ?_
      linarith [(hsum_c.mul_right M_eig).sum_add_tsum_nat_add N]
    obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.mp htail) (η / 4) (by positivity)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by positivity)] at hN
    -- For the finite sum `k < N`, each `airyEig k t → 0` as `t → ∞`, so pick `M > B₀` large enough!
    have hfin_tend_all : ∀ m : ℕ, Tendsto (fun t => ∑ k ∈ Finset.range m, |c k| * |airyEig k t|) atTop (nhds 0) := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        have hterm : Tendsto (fun t => |c n| * |airyEig n t|) atTop (nhds 0) := by
          have h1 : Tendsto (fun t => |airyEig n t|) atTop (nhds 0) := by
            unfold airyEig
            have hAi : Tendsto (fun t => Ai (t + airyZero n)) atTop (nhds 0) :=
              tendsto_Ai_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
            simpa using (hAi.div_const |Ai' (airyZero n)|).abs
          simpa using tendsto_const_nhds.mul h1
        simpa using ih.add hterm
    have hfin_tend := hfin_tend_all N
    obtain ⟨M, hM_gt, hM_lt⟩ :=
      ((eventually_gt_atTop B₀).and ((Metric.tendsto_nhds.mp hfin_tend) (η / 4) (by positivity))).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)] at hM_lt
    refine ⟨M, hM_gt, fun ε hε => ?_⟩
    have hM_pos : 0 ≤ M := le_trans (le_trans ht₀.le (le_max_left _ _)) hM_gt.le
    have hsum_term : Summable (fun k : ℕ => Real.exp (ε * airyZero k) * c k * airyEig k M) := by
      refine Summable.of_norm_bounded (hsum_c.mul_right M_eig) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1 (airyZero_neg k).le)
      have h1 := hM_eig k M hM_pos
      have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
      exact mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k))
    unfold u_Dir
    rw [← hsum_term.sum_add_tsum_nat_add N]
    calc |∑ k ∈ Finset.range N, Real.exp (ε * airyZero k) * c k * airyEig k M +
            ∑' k, Real.exp (ε * airyZero (k + N)) * c (k + N) * airyEig (k + N) M|
        ≤ |∑ k ∈ Finset.range N, Real.exp (ε * airyZero k) * c k * airyEig k M| +
          |∑' k, Real.exp (ε * airyZero (k + N)) * c (k + N) * airyEig (k + N) M| := abs_add_le _ _
      _ ≤ (∑ k ∈ Finset.range N, |c k| * |airyEig k M|) + ∑' k, |c (k + N)| * M_eig := by
          gcongr
          · calc |∑ k ∈ Finset.range N, Real.exp (ε * airyZero k) * c k * airyEig k M|
                ≤ ∑ k ∈ Finset.range N, |Real.exp (ε * airyZero k) * c k * airyEig k M| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ Finset.range N, |c k| * |airyEig k M| := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1 (airyZero_neg k).le)
                  have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
                  exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
          · have hsh : Summable (fun k => Real.exp (ε * airyZero (k + N)) * c (k + N) * airyEig (k + N) M) :=
              hsum_term.comp_injective (add_left_injective N)
            calc |∑' k, Real.exp (ε * airyZero (k + N)) * c (k + N) * airyEig (k + N) M|
                ≤ ∑' k, |Real.exp (ε * airyZero (k + N)) * c (k + N) * airyEig (k + N) M| := by
                  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsh.norm
              _ ≤ ∑' k, |c (k + N)| * M_eig := by
                  refine Summable.tsum_le_tsum (fun k => ?_) hsh.abs
                    ((hsum_c.mul_right M_eig).comp_injective (add_left_injective N))
                  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hexp : Real.exp (ε * airyZero (k + N)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1 (airyZero_neg (k + N)).le)
                  have h1 := hM_eig (k + N) M hM_pos
                  have hm1 : Real.exp (ε * airyZero (k + N)) * |c (k + N)| ≤ |c (k + N)| := by nlinarith [abs_nonneg (c (k + N))]
                  exact mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg _)
      _ ≤ η / 2 := by linarith
  obtain ⟨M, hM_gt, hM_uDir⟩ := huDir_decay
  have hM_pos : 0 < M := lt_of_lt_of_le ht₀ (le_trans (le_max_left _ _) hM_gt.le)
  have ht₀_le_M : t₀ ≤ M := le_trans (le_max_left _ _) hM_gt.le
  have hM_uFree : ∀ ε ∈ Icc 0 ε₀, 0 ≤ u_free ε M ∧ u_free ε M ≤ η / 2 := by
    intro ε hε
    have hM' : b + 1 + 4 * Real.exp (ε₀ ^ 3 / 12) * F₀ * (b - a) / (Real.sqrt Real.pi * η) ≤ M :=
      le_trans (le_max_right _ _) hM_gt.le
    by_cases hε_pos : 0 < ε
    · rw [hufree_ab ε hε_pos M, intervalIntegral.integral_of_le hab.le]
      have hnn : 0 ≤ ∫ r in Ioc a b, K_free ε M r * f r :=
        setIntegral_nonneg measurableSet_Ioc fun r _ => mul_nonneg (K_free_pos hε_pos M r).le (hf_nn r)
      refine ⟨hnn, ?_⟩
      have hd_pos : 0 < M - b := by
        have : 0 < 4 * Real.exp (ε₀ ^ 3 / 12) * F₀ * (b - a) / (Real.sqrt Real.pi * η) := by positivity
        linarith
      have hK_le : ∀ r ∈ Ioc a b, K_free ε M r * f r ≤
          (2 / (Real.sqrt Real.pi * (M - b))) * Real.exp (ε₀ ^ 3 / 12) * F₀ := by
        intro r hr
        have hM_r : M - b ≤ M - r := by linarith [hr.2]
        have hsq_ge : (M - b) ^ 2 ≤ (M - r) ^ 2 := pow_le_pow_left₀ hd_pos.le hM_r 2
        have h1 : K_free ε M r ≤ (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(M - b) ^ 2 / (4 * ε)) * Real.exp (ε₀ ^ 3 / 12) := by
          unfold K_free
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsum_pos : 0 ≤ M + r := by linarith [ha, hr.1]
          have hdiv_le : -(M - r) ^ 2 / (4 * ε) ≤ -(M - b) ^ 2 / (4 * ε) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hcub_le : ε ^ 3 / 12 ≤ ε₀ ^ 3 / 12 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.1 hε.2 3) (by norm_num)
          nlinarith [hε.1, hsum_pos]
        have h2 := hgauss_bound ε (M - b) hε_pos hd_pos
        have h3 : K_free ε M r ≤ (2 / (Real.sqrt Real.pi * (M - b))) * Real.exp (ε₀ ^ 3 / 12) := by
          nlinarith [Real.exp_pos (ε₀ ^ 3 / 12)]
        exact mul_le_mul h3 (hF_le r) (hf_nn r) (by positivity)
      have hint_K : IntegrableOn (fun r => K_free ε M r * f r) (Ioc a b) volume := by
        have hc : Continuous (fun r => K_free ε M r * f r) := by
          unfold K_free
          exact (continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
              (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).mul hf.continuous
        exact hc.integrableOn_Ioc
      have hbound := setIntegral_mono_on hint_K (integrableOn_const (by simp)) measurableSet_Ioc hK_le
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hbound
      have hfinal : (b - a) * ((2 / (Real.sqrt Real.pi * (M - b))) * Real.exp (ε₀ ^ 3 / 12) * F₀) ≤ η / 2 := by
        have hden : 4 * Real.exp (ε₀ ^ 3 / 12) * F₀ * (b - a) / (Real.sqrt Real.pi * η) ≤ M - b := by linarith
        rw [div_le_iff₀ (by positivity)] at hden
        have h2 : (b - a) * ((2 / (Real.sqrt Real.pi * (M - b))) * Real.exp (ε₀ ^ 3 / 12) * F₀) =
            (2 * Real.exp (ε₀ ^ 3 / 12) * F₀ * (b - a)) / (Real.sqrt Real.pi * (M - b)) := by ring
        rw [h2, div_le_iff₀ (by positivity)]
        linarith
      linarith
    · have hε0 : ε = 0 := le_antisymm (not_lt.mp hε_pos) hε.1
      subst hε0
      unfold u_free; rw [if_pos (le_refl 0)]
      have hM_not : M ∉ Ioo a b := by
        intro hmem
        have : 0 < 4 * Real.exp (ε₀ ^ 3 / 12) * F₀ * (b - a) / (Real.sqrt Real.pi * η) := by positivity
        linarith [hmem.2]
      rw [hf_zero_outside M hM_not]
      exact ⟨le_refl 0, by positivity⟩
  -- Uniform bound on `|ψ_k'(t)| ≤ 1` for all `k : ℕ, t ≥ 0`:
  have hψ'_le_one : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → abs (Ai' (t + airyZero k) / |Ai' (airyZero k)|) ≤ 1 := by
    intro k t ht
    have hAk_pos : 0 < |Ai' (airyZero k)| := abs_pos.mpr (Ai'_airyZero_ne_zero k)
    rw [abs_div, abs_abs, div_le_one hAk_pos]
    let s : ℝ := t + airyZero k
    change |Ai' s| ≤ |Ai' (airyZero k)|
    by_cases hs : s ≤ 0
    · have hE_le : airyEnergy s ≤ airyEnergy (airyZero k) := airyEnergy_antitone (by dsimp only [s]; linarith)
      have hE_ak : airyEnergy (airyZero k) = Ai' (airyZero k) ^ 2 := by
        unfold airyEnergy; rw [Ai_airyZero k]; ring
      have hsq : Ai' s ^ 2 ≤ Ai' (airyZero k) ^ 2 := by
        rw [hE_ak] at hE_le
        unfold airyEnergy at hE_le; nlinarith [sq_nonneg (Ai s)]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at this
    · push Not at hs
      have hAi'_neg : Ai' s < 0 := Ai'_neg_of_nonneg hs.le
      have hAi'_mono : MonotoneOn Ai' (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_Ai'.continuousOn
          (fun x _ => (hasDerivAt_Ai' x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 ≤ x := interior_subset hx
            rw [(hasDerivAt_Ai' x).deriv]
            exact mul_nonneg hx0 (Ai_pos_of_nonneg hx0).le)
      have hAi'_ge : Ai' 0 ≤ Ai' s := hAi'_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hs.le) hs.le
      have habs_le : |Ai' s| ≤ |Ai' 0| := by
        rw [abs_of_neg hAi'_neg, abs_of_neg (Ai'_neg_of_nonneg (le_refl 0))]; linarith
      have h0_le : |Ai' 0| ≤ |Ai' (airyZero k)| := by
        have := Real.sqrt_le_sqrt (Ai'_airyZero_sq_ge k)
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at this
      exact le_trans habs_le h0_le
  -- Regularity & PDE for `u_Dir`:
  have huDir_cont : ContinuousOn (fun p : ℝ × ℝ => u_Dir p.1 p.2) (Icc 0 ε₀ ×ˢ Icc 0 M) := by
    refine continuousOn_tsum (u := fun k => |c k| * M_eig) ?_ (hsum_c.mul_right M_eig) ?_
    · intro k
      exact (((Real.continuous_exp.comp (continuous_fst.mul continuous_const)).mul continuous_const).mul
        ((continuous_Ai.comp (continuous_snd.add continuous_const)).div_const _)).continuousOn
    · intro k p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (p.1 * airyZero k) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp.1.1 (airyZero_neg k).le)
      have h1 := hM_eig k p.2 hp.2.1
      have hm1 : Real.exp (p.1 * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
      exact mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k))
  let uDir_t : ℝ → ℝ → ℝ := fun ε t => ∑' k : ℕ, airyZero k * Real.exp (ε * airyZero k) * c k * airyEig k t
  let uDir_x : ℝ → ℝ → ℝ := fun ε t => ∑' k : ℕ, Real.exp (ε * airyZero k) * c k * (Ai' (t + airyZero k) / |Ai' (airyZero k)|)
  let uDir_xx : ℝ → ℝ → ℝ := fun ε t => ∑' k : ℕ, Real.exp (ε * airyZero k) * c k * ((t + airyZero k) * airyEig k t)
  have huDir_dt : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun s => u_Dir s t) (uDir_t ε t) ε := by
    intro ε hε t ht
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun k s => Real.exp (s * airyZero k) * c k * airyEig k t)
      (g' := fun k s => airyZero k * Real.exp (s * airyZero k) * c k * airyEig k t)
      (u := fun k => (-airyZero k) * |c k| * M_eig)
      (t := Ioi 0) (y₀ := ε) (hsum_ak_c.mul_right M_eig) isOpen_Ioi isPreconnected_Ioi
      (fun k s _ => by
        have h1 : HasDerivAt (fun x => Real.exp (x * airyZero k)) (airyZero k * Real.exp (s * airyZero k)) s := by
          have := ((hasDerivAt_id s).mul_const (airyZero k)).exp
          exact this.congr_deriv (by change Real.exp (s * airyZero k) * (1 * airyZero k) = _; ring)
        exact ((h1.mul_const (c k)).mul_const (airyEig k t)).congr_deriv (by ring))
      (fun k s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_neg (airyZero_neg k), abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (s * airyZero k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.mp hs).le (airyZero_neg k).le)
        have h1 := hM_eig k t ht.1.le
        have hm1 : (-airyZero k) * Real.exp (s * airyZero k) * |c k| ≤ (-airyZero k) * |c k| := by
          have hpos : 0 ≤ (-airyZero k) * |c k| := mul_nonneg (by linarith [airyZero_neg k]) (abs_nonneg _)
          have : (-airyZero k) * Real.exp (s * airyZero k) * |c k| = Real.exp (s * airyZero k) * ((-airyZero k) * |c k|) := by ring
          rw [this]; nlinarith
        exact mul_le_mul hm1 h1 (abs_nonneg _) (mul_nonneg (by linarith [airyZero_neg k]) (abs_nonneg _)))
      hε.1
      (Summable.of_norm_bounded (hsum_c.mul_right M_eig) fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
        have h1 := hM_eig k t ht.1.le
        have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
        exact mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k)))
      hε.1
  have huDir_dx : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => u_Dir ε x) (uDir_x ε t) t := by
    intro ε hε t ht
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun k x => Real.exp (ε * airyZero k) * c k * airyEig k x)
      (g' := fun k x => Real.exp (ε * airyZero k) * c k * (Ai' (x + airyZero k) / |Ai' (airyZero k)|))
      (u := fun k => |c k|)
      (t := Ioo 0 M) (y₀ := t) hsum_c isOpen_Ioo isPreconnected_Ioo
      (fun k x _ => by
        have h1 := ((hasDerivAt_Ai (x + airyZero k)).comp_add_const x (airyZero k)).div_const |Ai' (airyZero k)|
        exact (h1.const_mul (Real.exp (ε * airyZero k) * c k)).congr_deriv (by ring))
      (fun k x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
        have h1 := hψ'_le_one k x hx.1.le
        have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
        simpa [mul_one] using mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k)))
      ht
      (Summable.of_norm_bounded (hsum_c.mul_right M_eig) fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
        have h1 := hM_eig k t ht.1.le
        have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
        exact mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k)))
      ht
  have huDir_dxx : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => uDir_x ε x) (uDir_xx ε t) t := by
    intro ε hε t ht
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun k x => Real.exp (ε * airyZero k) * c k * (Ai' (x + airyZero k) / |Ai' (airyZero k)|))
      (g' := fun k x => Real.exp (ε * airyZero k) * c k * ((x + airyZero k) * airyEig k x))
      (u := fun k => (M * |c k| + (-airyZero k) * |c k|) * M_eig)
      (t := Ioo 0 M) (y₀ := t) (((hsum_c.mul_left M).add hsum_ak_c).mul_right M_eig)
      isOpen_Ioo isPreconnected_Ioo
      (fun k x _ => by
        have h1 := ((hasDerivAt_Ai' (x + airyZero k)).comp_add_const x (airyZero k)).div_const |Ai' (airyZero k)|
        exact (h1.const_mul (Real.exp (ε * airyZero k) * c k)).congr_deriv (by unfold airyEig; ring))
      (fun k x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
        have h1 := hM_eig k x hx.1.le
        have hxa : |x + airyZero k| ≤ M + (-airyZero k) := by
          calc |x + airyZero k| ≤ |x| + |airyZero k| := abs_add_le _ _
            _ = x + (-airyZero k) := by rw [abs_of_pos hx.1, abs_of_neg (airyZero_neg k)]
            _ ≤ M + (-airyZero k) := by linarith [hx.2]
        have hmul1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
        have hmul2 : |x + airyZero k| * |airyEig k x| ≤ (M + (-airyZero k)) * M_eig :=
          mul_le_mul hxa h1 (abs_nonneg _) (by linarith [hM_pos, airyZero_neg k])
        have hmul3 := mul_le_mul hmul1 hmul2 (by positivity) (abs_nonneg (c k))
        linarith)
      ht
      (Summable.of_norm_bounded hsum_c fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
        have h1 := hψ'_le_one k t ht.1.le
        have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
        simpa [mul_one] using mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k)))
      ht
  have huDir_pde : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, uDir_t ε t - uDir_xx ε t + t * u_Dir ε t = 0 := by
    intro ε hε t ht
    have hs1 : Summable (fun k => airyZero k * Real.exp (ε * airyZero k) * c k * airyEig k t) := by
      refine Summable.of_norm_bounded (hsum_ak_c.mul_right M_eig) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_neg (airyZero_neg k), abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
      have h1 := hM_eig k t ht.1.le
      have hm1 : (-airyZero k) * Real.exp (ε * airyZero k) * |c k| ≤ (-airyZero k) * |c k| := by
        have hpos : 0 ≤ (-airyZero k) * |c k| := mul_nonneg (by linarith [airyZero_neg k]) (abs_nonneg _)
        have : (-airyZero k) * Real.exp (ε * airyZero k) * |c k| = Real.exp (ε * airyZero k) * ((-airyZero k) * |c k|) := by ring
        rw [this]; nlinarith
      exact mul_le_mul hm1 h1 (abs_nonneg _) (mul_nonneg (by linarith [airyZero_neg k]) (abs_nonneg _))
    have hs2 : Summable (fun k => Real.exp (ε * airyZero k) * c k * ((t + airyZero k) * airyEig k t)) := by
      refine Summable.of_norm_bounded (((hsum_c.mul_left M).add hsum_ak_c).mul_right M_eig) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
      have h1 := hM_eig k t ht.1.le
      have hxa : |t + airyZero k| ≤ M + (-airyZero k) := by
        calc |t + airyZero k| ≤ |t| + |airyZero k| := abs_add_le _ _
          _ = t + (-airyZero k) := by rw [abs_of_pos ht.1, abs_of_neg (airyZero_neg k)]
          _ ≤ M + (-airyZero k) := by linarith [ht.2]
      have hmul1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
      have hmul2 : |t + airyZero k| * |airyEig k t| ≤ (M + (-airyZero k)) * M_eig :=
        mul_le_mul hxa h1 (abs_nonneg _) (by linarith [hM_pos, airyZero_neg k])
      linarith [mul_le_mul hmul1 hmul2 (by positivity) (abs_nonneg (c k))]
    have hs3 : Summable (fun k => Real.exp (ε * airyZero k) * c k * airyEig k t) := by
      refine Summable.of_norm_bounded (hsum_c.mul_right M_eig) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (ε * airyZero k) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.1.le (airyZero_neg k).le)
      have h1 := hM_eig k t ht.1.le
      have hm1 : Real.exp (ε * airyZero k) * |c k| ≤ |c k| := by nlinarith [abs_nonneg (c k)]
      exact mul_le_mul hm1 h1 (abs_nonneg _) (abs_nonneg (c k))
    unfold uDir_t uDir_xx u_Dir
    rw [← hs1.tsum_sub hs2, ← tsum_mul_left, ← (hs1.sub hs2).tsum_add (hs3.mul_left t)]
    convert tsum_zero with k
    ring
  -- Regularity & PDE for `u_free` and `u_refl`:
  -- Helper: Gaussian integral `∫_ℝ (2√(πε))⁻¹ exp(-(s - r)²/(4ε)) dr = 1`!
  have hgauss_one : ∀ (ε s : ℝ), 0 < ε →
      ∫ r : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(s - r) ^ 2 / (4 * ε)) = 1 := by
    intro ε s hε
    rw [integral_const_mul]
    have hshift : ∫ r : ℝ, Real.exp (-(s - r) ^ 2 / (4 * ε)) = ∫ x : ℝ, Real.exp (-(1 / (4 * ε)) * x ^ 2) := by
      have h1 : (fun r => Real.exp (-(s - r) ^ 2 / (4 * ε))) = fun r => Real.exp (-(1 / (4 * ε)) * (r - s) ^ 2) := by
        ext r; congr 1; ring
      rw [h1, integral_sub_right_eq_self (f := fun x => Real.exp (-(1 / (4 * ε)) * x ^ 2)) s]
    rw [hshift, integral_gaussian]
    have hsimp : Real.sqrt (Real.pi / (1 / (4 * ε))) = 2 * Real.sqrt (Real.pi * ε) := by
      rw [div_div_eq_mul_div, div_one, show Real.pi * (4 * ε) = 4 * (Real.pi * ε) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    rw [hsimp, inv_mul_cancel₀ (by positivity)]
  have hgauss_sqrt2 : ∀ (ε s : ℝ), 0 < ε →
      ∫ r : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(s - r) ^ 2 / (8 * ε)) = Real.sqrt 2 := by
    intro ε s hε
    rw [integral_const_mul]
    have hshift : ∫ r : ℝ, Real.exp (-(s - r) ^ 2 / (8 * ε)) = ∫ x : ℝ, Real.exp (-(1 / (8 * ε)) * x ^ 2) := by
      have h1 : (fun r => Real.exp (-(s - r) ^ 2 / (8 * ε))) = fun r => Real.exp (-(1 / (8 * ε)) * (r - s) ^ 2) := by
        ext r; congr 1; ring
      rw [h1, integral_sub_right_eq_self (f := fun x => Real.exp (-(1 / (8 * ε)) * x ^ 2)) s]
    rw [hshift, integral_gaussian]
    have hsimp : Real.sqrt (Real.pi / (1 / (8 * ε))) = 2 * Real.sqrt (Real.pi * ε) * Real.sqrt 2 := by
      rw [div_div_eq_mul_div, div_one, show Real.pi * (8 * ε) = 4 * (Real.pi * ε) * 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    rw [hsimp, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- Continuity of `u_free` on `[0, ε₀] × [0, M]`:
  have huFree_cont : ContinuousOn (fun p : ℝ × ℝ => u_free p.1 p.2) (Icc 0 ε₀ ×ˢ Icc 0 M) := by
    intro ⟨ε, t⟩ hp
    by_cases hε_pos : 0 < ε
    · -- Interior `ε > 0`: dominated convergence on `Ioc a b`!
      have hcont_at : ContinuousAt (fun p : ℝ × ℝ => ∫ r in Ioc a b, K_free p.1 p.2 r * f r) (ε, t) := by
        refine continuousAt_of_dominated (bound := fun _ => (2 * Real.sqrt (Real.pi * (ε / 2)))⁻¹ *
            Real.exp (ε₀ * (M + 2 + b) + (2 * ε₀) ^ 3 / 12) * F₀) ?_ ?_ (integrableOn_const (by simp)) ?_
        · filter_upwards [prod_mem_nhds (Ioi_mem_nhds (by linarith : ε / 2 < ε)) Filter.univ_mem] with p _
          unfold K_free
          exact ((continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
              (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).mul hf.continuous).aestronglyMeasurable
        · have hnhds : Ioo (ε / 2) (2 * ε₀) ×ˢ Ioo (-1 : ℝ) (M + 1) ∈ nhds (ε, t) :=
            prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith [hp.1.2]))
              (Ioo_mem_nhds (by linarith [hp.2.1]) (by linarith [hp.2.2]))
          filter_upwards [hnhds] with p hp'
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_free_pos (by linarith [hp'.1.1]) p.2 r),
            abs_of_nonneg (hf_nn r)]
          refine mul_le_mul ?_ (hF_le r) (hf_nn r) (by positivity)
          unfold K_free
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp'.1.1.le Real.pi_pos.le)) zero_le_two)
          · have hsq_np : -(p.2 - r) ^ 2 / (4 * p.1) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith [hp'.1.1])
            have hlin : -p.1 / 2 * (p.2 + r) ≤ ε₀ * (M + 2 + b) := by
              have h1 : -(M + 2 + b) ≤ p.2 + r := by linarith [hp'.2.1, ha, hr.1, hM_pos, hab]
              have h2 : p.1 / 2 ≤ ε₀ := by linarith [hp'.1.2]
              nlinarith [hp'.1.1, hε₀]
            have hcub : p.1 ^ 3 / 12 ≤ (2 * ε₀) ^ 3 / 12 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [hp'.1.1]) hp'.1.2.le 3) (by norm_num)
            linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
          unfold K_free
          have h1 : ContinuousAt (fun p : ℝ × ℝ => (2 * Real.sqrt (Real.pi * p.1))⁻¹) (ε, t) :=
            (((continuous_const.mul continuous_fst).sqrt.const_mul 2).continuousAt).inv₀
              (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε_pos))).ne'
          have h2 : ContinuousAt (fun p : ℝ × ℝ => -(p.2 - r) ^ 2 / (4 * p.1) - p.1 / 2 * (p.2 + r) + p.1 ^ 3 / 12) (ε, t) := by
            have ha' : ContinuousAt (fun p : ℝ × ℝ => -(p.2 - r) ^ 2 / (4 * p.1)) (ε, t) :=
              (((continuous_snd.sub continuous_const).pow 2).neg.continuousAt).div
                ((continuous_const.mul continuous_fst).continuousAt) (mul_pos (by norm_num : (0 : ℝ) < 4) hε_pos).ne'
            exact (ha'.sub (((continuous_fst.div_const 2).mul (continuous_snd.add continuous_const)).continuousAt)).add
              (((continuous_fst.pow 3).div_const 12).continuousAt)
          exact ((h1.mul (Real.continuous_exp.continuousAt.comp h2)).mul continuousAt_const)
      refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hopen : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ nhds (ε, t) :=
          prod_mem_nhds (Ioi_mem_nhds hε_pos) Filter.univ_mem
        filter_upwards [nhdsWithin_le_nhds hopen] with p hp'
        rw [hufree_ab p.1 hp'.1 p.2, intervalIntegral.integral_of_le hab.le]
      · rw [hufree_ab ε hε_pos t, intervalIntegral.integral_of_le hab.le]
    · -- Boundary `ε = 0`: Gaussian approximation to the identity!
      have hε0 : ε = 0 := le_antisymm (not_lt.mp hε_pos) hp.1.1
      subst hε0
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      -- Pick `ρ > 0` so `|f r - f t| < δ / 4` whenever `|r - t| < ρ`.
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hf.continuous.continuousAt (δ / 4) (by positivity)
      -- Pick `ε₁ > 0` small enough for the exponential factor `exp(-ε'(s+r)/2 + ε'^3/12)` and the Gaussian tail!
      let C_big : ℝ := (Real.exp (ε₀ ^ 3 / 12) + 1) * F₀
      have hC_big_pos : 0 < C_big := by positivity
      -- Since `exp(-ρ² / (32 ε')) → 0` and `|exp(-ε'(s+r)/2 + ε'^3/12) - 1| → 0` as `ε' ↓ 0`:
      have htail_lim : Tendsto (fun ε' : ℝ => Real.sqrt 2 * Real.exp (-ρ ^ 2 / (32 * ε')) * C_big)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hinv : Tendsto (fun ε' : ℝ => -ρ ^ 2 / (32 * ε')) (nhdsWithin 0 (Ioi 0)) atBot := by
          have h32 : Tendsto (fun ε' : ℝ => (32 : ℝ) * ε') (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by
                have h := (tendsto_const_nhds (x := (32 : ℝ)) (f := nhdsWithin (0 : ℝ) (Ioi 0))).mul
                  (tendsto_id.mono_left nhdsWithin_le_nhds)
                rwa [mul_zero] at h)
              (by filter_upwards [self_mem_nhdsWithin] with x hx; exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (Set.mem_Ioi.mp hx)))
          have h1 : Tendsto (fun ε' : ℝ => (32 * ε')⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
            tendsto_inv_nhdsGT_zero.comp h32
          have h2 : Tendsto (fun ε' : ℝ => (-ρ ^ 2) * (32 * ε')⁻¹) (nhdsWithin 0 (Ioi 0)) atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hρ_pos)) h1
          exact h2.congr (fun x => by ring)
        have hexp := Real.tendsto_exp_atBot.comp hinv
        simpa using (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
      have hev_tail : ∀ᶠ ε' in nhdsWithin (0 : ℝ) (Ioi 0),
          Real.sqrt 2 * Real.exp (-ρ ^ 2 / (32 * ε')) * C_big < δ / 4 :=
        htail_lim.eventually (Iio_mem_nhds (by positivity))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_tail
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hev_tail
      -- Also pick `ε₂ > 0` so `|exp(u) - 1| * F₀ < δ / 4` whenever `|u| ≤ ε₂ * (M + b + 1) + ε₂^3 / 12`!
      obtain ⟨r_exp, hr_exp_pos, hr_exp⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_exp.continuousAt (x := (0 : ℝ))) (δ / (4 * F₀)) (by positivity)
      let ε₂ : ℝ := min 1 (r_exp / (2 * (M + b + 2)))
      have hε₂_pos : 0 < ε₂ := lt_min zero_lt_one (div_pos hr_exp_pos (by linarith [hM_pos, ha, hab]))
      let r_ball : ℝ := min (min (ρ / 2) ε₁) ε₂
      have hr_ball_pos : 0 < r_ball := lt_min (lt_min (by positivity) hε₁_pos) hε₂_pos
      refine ⟨r_ball, hr_ball_pos, fun ⟨ε', s⟩ hmem hdist => ?_⟩
      have hε'_lt_ε₁ : ε' < ε₁ := lt_of_le_of_lt (le_trans (le_abs_self ε') (by
        have := le_trans (le_max_left (dist ε' 0) (dist s t)) (show max (dist ε' 0) (dist s t) = dist (ε', s) (0, t) from rfl).le
        rw [Real.dist_eq, sub_zero] at this; linarith)) (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _)))
      have hε'_lt_ε₂ : ε' < ε₂ := lt_of_le_of_lt (le_trans (le_abs_self ε') (by
        have := le_trans (le_max_left (dist ε' 0) (dist s t)) (show max (dist ε' 0) (dist s t) = dist (ε', s) (0, t) from rfl).le
        rw [Real.dist_eq, sub_zero] at this; linarith)) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hs_dist : |s - t| < ρ / 2 := lt_of_le_of_lt (by
        have := le_trans (le_max_right (dist ε' 0) (dist s t)) (show max (dist ε' 0) (dist s t) = dist (ε', s) (0, t) from rfl).le
        rwa [Real.dist_eq] at this) (lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _)))
      rw [Real.dist_eq]
      change |u_free ε' s - u_free 0 t| < δ
      have hu0 : u_free 0 t = f t := by unfold u_free; rw [if_pos (le_refl 0)]
      rw [hu0]
      by_cases hε'_pos : 0 < ε'
      · -- Rewrite `u_free ε' s - f t = ∫_ℝ G_{ε'}(s - r) * (E_{ε'}(s, r) * f r - f t) dr`!
        let G : ℝ → ℝ := fun r => (2 * Real.sqrt (Real.pi * ε'))⁻¹ * Real.exp (-(s - r) ^ 2 / (4 * ε'))
        let E : ℝ → ℝ := fun r => Real.exp (-ε' / 2 * (s + r) + ε' ^ 3 / 12)
        have huf_eq : u_free ε' s = ∫ r : ℝ, G r * (E r * f r) := by
          unfold u_free; rw [if_neg (not_le.mpr hε'_pos)]
          rw [← integral_indicator measurableSet_Ioi]
          congr 1; ext r
          by_cases hr : 0 < r
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
            unfold K_free G E
            rw [mul_assoc, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
            congr 3; ring
          · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
            have hfr : f r = 0 := hf_zero_outside r (fun hmem' => hr (lt_trans ha hmem'.1))
            rw [hfr, mul_zero, mul_zero]
        have hG_int : Integrable G volume := by
          have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / (4 * ε')) * x ^ 2)) volume :=
            integrable_exp_neg_mul_sq (by positivity)
          have h2 : Integrable (fun r : ℝ => Real.exp (-(s - r) ^ 2 / (4 * ε'))) volume := by
            have hrew : (fun r : ℝ => Real.exp (-(s - r) ^ 2 / (4 * ε'))) =
                fun r => Real.exp (-(1 / (4 * ε')) * (r - s) ^ 2) := by ext r; congr 1; ring
            rw [hrew]; exact h1.comp_sub_right s
          exact h2.const_mul _
        have hGf_int : Integrable (fun r => G r * (E r * f r)) volume := by
          refine (hG_int.mul_const (Real.exp (ε₀ ^ 3 / 12) * F₀)).mono'
            ((hG_int.aestronglyMeasurable.mul (((Real.continuous_exp.comp
              (((continuous_const.mul (continuous_const.add continuous_id)).add continuous_const))).mul
                hf.continuous).aestronglyMeasurable))) ?_
          filter_upwards with r
          have hG_pos : 0 < G r := by unfold G; positivity
          have hE_pos : 0 < E r := by unfold E; exact Real.exp_pos _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG_pos.le (mul_nonneg hE_pos.le (hf_nn r)))]
          by_cases hr : r ∈ Ioo a b
          · have hE_le : E r ≤ Real.exp (ε₀ ^ 3 / 12) := by
              unfold E
              refine Real.exp_le_exp.mpr ?_
              have hsr : 0 ≤ s + r := by linarith [hmem.2.1, ha, hr.1]
              have hcub : ε' ^ 3 / 12 ≤ ε₀ ^ 3 / 12 :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ hε'_pos.le hmem.1.2 3) (by norm_num)
              nlinarith
            have h1 : E r * f r ≤ Real.exp (ε₀ ^ 3 / 12) * F₀ :=
              mul_le_mul hE_le (hF_le r) (hf_nn r) (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_left h1 hG_pos.le
            linarith
          · rw [hf_zero_outside r hr, mul_zero, mul_zero]
            have hprod_nn : 0 ≤ G r * (Real.exp (ε₀ ^ 3 / 12) * F₀) :=
              mul_nonneg hG_pos.le (mul_nonneg (Real.exp_pos _).le hF₀_pos.le)
            linarith
        have hdiff_eq : u_free ε' s - f t = ∫ r : ℝ, G r * (E r * f r - f t) := by
          have hft : f t = ∫ r : ℝ, G r * f t := by
            rw [integral_mul_const, hgauss_one ε' s hε'_pos, one_mul]
          calc u_free ε' s - f t
              = (∫ r : ℝ, G r * (E r * f r)) - ∫ r : ℝ, G r * f t := by rw [huf_eq, ← hft]
            _ = ∫ r : ℝ, (G r * (E r * f r) - G r * f t) := (integral_sub hGf_int (hG_int.mul_const (f t))).symm
            _ = ∫ r : ℝ, G r * (E r * f r - f t) := by congr 1; ext r; ring
        rw [hdiff_eq]
        -- Pointwise bound on `|G r * (E r * f r - f t)|`:
        -- For `|r - t| < ρ`: `≤ G r * (δ / 2)`.
        -- For `|r - t| ≥ ρ`: `|s - r| ≥ ρ / 2`, so `G r * |E r * f r - f t| ≤ G₂ r * exp(-ρ²/(32 ε')) * C_big`!
        let G₂ : ℝ → ℝ := fun r => (2 * Real.sqrt (Real.pi * ε'))⁻¹ * Real.exp (-(s - r) ^ 2 / (8 * ε'))
        have hG₂_int : Integrable G₂ volume := by
          have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / (8 * ε')) * x ^ 2)) volume :=
            integrable_exp_neg_mul_sq (by positivity)
          have h2 : Integrable (fun r : ℝ => Real.exp (-(s - r) ^ 2 / (8 * ε'))) volume := by
            have hrew : (fun r : ℝ => Real.exp (-(s - r) ^ 2 / (8 * ε'))) =
                fun r => Real.exp (-(1 / (8 * ε')) * (r - s) ^ 2) := by ext r; congr 1; ring
            rw [hrew]; exact h1.comp_sub_right s
          exact h2.const_mul _
        have hpt : ∀ r : ℝ, |G r * (E r * f r - f t)| ≤
            G r * (δ / 2) + G₂ r * (Real.exp (-ρ ^ 2 / (32 * ε')) * C_big) := by
          intro r
          have hG_nn : 0 ≤ G r := by unfold G; positivity
          have hG₂_nn : 0 ≤ G₂ r := by unfold G₂; positivity
          by_cases hnear : |r - t| < ρ
          · -- Near `t`: `|E r * f r - f t| ≤ |E r - 1| * f r + |f r - f t| < δ / 4 + δ / 4 = δ / 2`!
            have hf_close : |f r - f t| < δ / 4 := by
              have := hρ (by rwa [Real.dist_eq])
              rwa [Real.dist_eq] at this
            have hEf_close : |E r * f r - f r| ≤ δ / 4 := by
              by_cases hr_ab : r ∈ Ioo a b
              · have hu_small : |-ε' / 2 * (s + r) + ε' ^ 3 / 12| < r_exp := by
                  have h1 : |-ε' / 2 * (s + r) + ε' ^ 3 / 12| ≤ ε' / 2 * (M + b) + ε' ^ 3 / 12 := by
                    calc |-ε' / 2 * (s + r) + ε' ^ 3 / 12|
                        ≤ |-ε' / 2 * (s + r)| + |ε' ^ 3 / 12| := abs_add_le _ _
                      _ = ε' / 2 * (s + r) + ε' ^ 3 / 12 := by
                          rw [abs_mul, abs_div, abs_neg, abs_of_pos hε'_pos, abs_of_pos zero_lt_two,
                            abs_of_nonneg (by linarith [hmem.2.1, ha, hr_ab.1]),
                            abs_of_pos (by positivity)]
                      _ ≤ ε' / 2 * (M + b) + ε' ^ 3 / 12 := by nlinarith [hmem.2.2, hr_ab.2, hε'_pos]
                  have hε'_le1 : ε' ≤ 1 := le_trans hε'_lt_ε₂.le (min_le_left _ _)
                  have hcub_le : ε' ^ 3 / 12 ≤ ε' := by nlinarith [sq_nonneg ε']
                  have hε'_lt_r : ε' < r_exp / (2 * (M + b + 2)) := lt_of_lt_of_le hε'_lt_ε₂ (min_le_right _ _)
                  have h2 : ε' * (M + b + 2) < r_exp / 2 := by
                    rw [lt_div_iff₀ (by linarith [hM_pos, ha, hab])] at hε'_lt_r; linarith
                  nlinarith [hM_pos, ha, hab, hr_exp_pos]
                have hE_close : |E r - 1| < δ / (4 * F₀) := by
                  have := hr_exp (by rw [Real.dist_eq, sub_zero]; exact hu_small)
                  rwa [Real.dist_eq, Real.exp_zero] at this
                calc |E r * f r - f r| = |E r - 1| * f r := by
                      rw [show E r * f r - f r = (E r - 1) * f r by ring, abs_mul, abs_of_nonneg (hf_nn r)]
                  _ ≤ (δ / (4 * F₀)) * F₀ := mul_le_mul hE_close.le (hF_le r) (hf_nn r) (by positivity)
                  _ = δ / 4 := by field_simp [hF₀_pos.ne']
              · rw [hf_zero_outside r hr_ab, mul_zero, sub_self, abs_zero]; positivity
            have hcomb : |E r * f r - f t| ≤ δ / 2 := by
              calc |E r * f r - f t| = |(E r * f r - f r) + (f r - f t)| := by ring_nf
                _ ≤ |E r * f r - f r| + |f r - f t| := abs_add_le _ _
                _ ≤ δ / 2 := by linarith
            rw [abs_mul, abs_of_nonneg hG_nn]
            have h1 := mul_le_mul_of_nonneg_left hcomb hG_nn
            have h2 : 0 ≤ G₂ r * (Real.exp (-ρ ^ 2 / (32 * ε')) * C_big) := by positivity
            linarith
          · -- Far from `t`: `|s - r| ≥ ρ / 2`!
            push Not at hnear
            have hsr : ρ / 2 ≤ |s - r| := by
              have htri : |r - t| ≤ |r - s| + |s - t| := by
                have : r - t = (r - s) + (s - t) := by ring
                rw [this]; exact abs_add_le _ _
              rw [abs_sub_comm r s] at htri
              linarith
            have hG_le : G r ≤ G₂ r * Real.exp (-ρ ^ 2 / (32 * ε')) := by
              unfold G G₂
              rw [mul_assoc, ← Real.exp_add]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hsq : (ρ / 2) ^ 2 ≤ (s - r) ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hsr 2; rwa [sq_abs] at this
              have hdiv : -(s - r) ^ 2 / (8 * ε') ≤ -ρ ^ 2 / (32 * ε') := by
                have h1 : -(s - r) ^ 2 / (8 * ε') = (-(s - r) ^ 2 * 4) / (32 * ε') := by ring
                rw [h1, div_le_div_iff_of_pos_right (by positivity)]
                nlinarith
              have hhalf : -(s - r) ^ 2 / (4 * ε') = -(s - r) ^ 2 / (8 * ε') + -(s - r) ^ 2 / (8 * ε') := by ring
              linarith
            have hEf_le : |E r * f r - f t| ≤ C_big := by
              calc |E r * f r - f t| ≤ |E r * f r| + |f t| := abs_sub _ _
                _ = E r * f r + f t := by
                    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hf_nn r), abs_of_nonneg (hf_nn t)]
                _ ≤ Real.exp (ε₀ ^ 3 / 12) * F₀ + F₀ := by
                    refine add_le_add ?_ (hF_le t)
                    by_cases hr_ab : r ∈ Ioo a b
                    · have hE_le : E r ≤ Real.exp (ε₀ ^ 3 / 12) := by
                        unfold E; refine Real.exp_le_exp.mpr ?_
                        have h1 : 0 ≤ s + r := by linarith [hmem.2.1, ha, hr_ab.1]
                        have hcub : ε' ^ 3 / 12 ≤ ε₀ ^ 3 / 12 :=
                          div_le_div_of_nonneg_right (pow_le_pow_left₀ hε'_pos.le hmem.1.2 3) (by norm_num)
                        nlinarith
                      exact mul_le_mul hE_le (hF_le r) (hf_nn r) (Real.exp_pos _).le
                    · rw [hf_zero_outside r hr_ab, mul_zero]; positivity
                _ = C_big := by unfold C_big; ring
            rw [abs_mul, abs_of_nonneg hG_nn]
            have h1 := mul_le_mul hG_le hEf_le (abs_nonneg _) (by positivity)
            have h2 : 0 ≤ G r * (δ / 2) := by positivity
            linarith
        have hdiff_int : Integrable (fun r => G r * (E r * f r - f t)) volume :=
          (hGf_int.sub (hG_int.mul_const (f t))).congr
            (Filter.Eventually.of_forall fun r => (mul_sub (G r) (E r * f r) (f t)).symm)
        calc |∫ r : ℝ, G r * (E r * f r - f t)|
            ≤ ∫ r : ℝ, |G r * (E r * f r - f t)| := abs_integral_le_integral_abs
          _ ≤ ∫ r : ℝ, (G r * (δ / 2) + G₂ r * (Real.exp (-ρ ^ 2 / (32 * ε')) * C_big)) :=
              integral_mono hdiff_int.abs ((hG_int.mul_const _).add (hG₂_int.mul_const _)) hpt
          _ = (∫ r : ℝ, G r * (δ / 2)) + ∫ r : ℝ, G₂ r * (Real.exp (-ρ ^ 2 / (32 * ε')) * C_big) :=
              integral_add (hG_int.mul_const _) (hG₂_int.mul_const _)
          _ = δ / 2 + Real.sqrt 2 * Real.exp (-ρ ^ 2 / (32 * ε')) * C_big := by
              rw [integral_mul_const, integral_mul_const, hgauss_one ε' s hε'_pos, hgauss_sqrt2 ε' s hε'_pos]; ring
          _ < δ := by
              have htail_lt := hε₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε'_pos]; exact hε'_lt_ε₁) hε'_pos
              linarith
      · have hε'0 : ε' = 0 := le_antisymm (not_lt.mp hε'_pos) hmem.1.1
        subst hε'0
        unfold u_free; rw [if_pos (le_refl 0)]
        have := hρ (by rw [Real.dist_eq]; linarith)
        rw [Real.dist_eq] at this; linarith
  -- Continuity of `u_refl` on `[0, ε₀] × [0, M]`:
  have huRefl_cont : ContinuousOn (fun p : ℝ × ℝ => u_refl p.1 p.2) (Icc 0 ε₀ ×ˢ Icc 0 M) := by
    intro ⟨ε, t⟩ hp
    by_cases hε_pos : 0 < ε
    · have hcont_at : ContinuousAt (fun p : ℝ × ℝ => ∫ r in Ioc a b, K_free p.1 (-p.2) r * f r) (ε, t) := by
        refine continuousAt_of_dominated (bound := fun _ => (2 * Real.sqrt (Real.pi * (ε / 2)))⁻¹ *
            Real.exp (ε₀ * (M + 2 + b) + (2 * ε₀) ^ 3 / 12) * F₀) ?_ ?_ (integrableOn_const (by simp)) ?_
        · filter_upwards [prod_mem_nhds (Ioi_mem_nhds (by linarith : ε / 2 < ε)) Filter.univ_mem] with p _
          unfold K_free
          exact ((continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
              (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).mul hf.continuous).aestronglyMeasurable
        · have hnhds : Ioo (ε / 2) (2 * ε₀) ×ˢ Ioo (-1 : ℝ) (M + 1) ∈ nhds (ε, t) :=
            prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith [hp.1.2]))
              (Ioo_mem_nhds (by linarith [hp.2.1]) (by linarith [hp.2.2]))
          filter_upwards [hnhds] with p hp'
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_free_pos (by linarith [hp'.1.1]) (-p.2) r),
            abs_of_nonneg (hf_nn r)]
          refine mul_le_mul ?_ (hF_le r) (hf_nn r) (by positivity)
          unfold K_free
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp'.1.1.le Real.pi_pos.le)) zero_le_two)
          · have hsq_np : -(-p.2 - r) ^ 2 / (4 * p.1) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith [hp'.1.1])
            have hlin : -p.1 / 2 * (-p.2 + r) ≤ ε₀ * (M + 2 + b) := by
              have h1 : -(M + 2 + b) ≤ -p.2 + r := by linarith [hp'.2.2, ha, hr.1, hM_pos, hab]
              nlinarith [hp'.1.1, hp'.1.2, hε₀]
            have hcub : p.1 ^ 3 / 12 ≤ (2 * ε₀) ^ 3 / 12 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [hp'.1.1]) hp'.1.2.le 3) (by norm_num)
            linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
          unfold K_free
          have h1 : ContinuousAt (fun p : ℝ × ℝ => (2 * Real.sqrt (Real.pi * p.1))⁻¹) (ε, t) :=
            (((continuous_const.mul continuous_fst).sqrt.const_mul 2).continuousAt).inv₀
              (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε_pos))).ne'
          have h2 : ContinuousAt (fun p : ℝ × ℝ => -(-p.2 - r) ^ 2 / (4 * p.1) - p.1 / 2 * (-p.2 + r) + p.1 ^ 3 / 12) (ε, t) := by
            have ha' : ContinuousAt (fun p : ℝ × ℝ => -(-p.2 - r) ^ 2 / (4 * p.1)) (ε, t) :=
              ((((continuous_snd.neg.sub continuous_const).pow 2).neg).continuousAt).div
                ((continuous_const.mul continuous_fst).continuousAt) (mul_pos (by norm_num : (0 : ℝ) < 4) hε_pos).ne'
            exact (ha'.sub (((continuous_fst.div_const 2).mul (continuous_snd.neg.add continuous_const)).continuousAt)).add
              (((continuous_fst.pow 3).div_const 12).continuousAt)
          exact ((h1.mul (Real.continuous_exp.continuousAt.comp h2)).mul continuousAt_const)
      refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hopen : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ nhds (ε, t) :=
          prod_mem_nhds (Ioi_mem_nhds hε_pos) Filter.univ_mem
        filter_upwards [nhdsWithin_le_nhds hopen] with p hp'
        rw [hurefl_ab p.1 hp'.1 p.2, intervalIntegral.integral_of_le hab.le]
      · rw [hurefl_ab ε hε_pos t, intervalIntegral.integral_of_le hab.le]
    · -- Boundary `ε = 0`: `0 ≤ u_refl ε' s ≤ C * ε' → 0` uniformly on `[0, M]`!
      have hε0 : ε = 0 := le_antisymm (not_lt.mp hε_pos) hp.1.1
      subst hε0
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      let C_refl : ℝ := (8 / (Real.sqrt Real.pi * a ^ 3)) * Real.exp (ε₀ * M / 2 + ε₀ ^ 3 / 12) * F₀ * (b - a)
      have hC_refl_pos : 0 < C_refl := by positivity
      refine ⟨δ / (C_refl + 1), by positivity, fun ⟨ε', s⟩ hmem hdist => ?_⟩
      rw [Real.dist_eq]
      change |u_refl ε' s - u_refl 0 t| < δ
      have hu0 : u_refl 0 t = 0 := by unfold u_refl; rw [if_pos (le_refl 0)]
      rw [hu0, sub_zero]
      by_cases hε'_pos : 0 < ε'
      · rw [hurefl_ab ε' hε'_pos s, intervalIntegral.integral_of_le hab.le]
        have hnn : 0 ≤ ∫ r in Ioc a b, K_free ε' (-s) r * f r :=
          setIntegral_nonneg measurableSet_Ioc fun r _ => mul_nonneg (K_free_pos hε'_pos (-s) r).le (hf_nn r)
        rw [abs_of_nonneg hnn]
        have hK_le : ∀ r ∈ Ioc a b, K_free ε' (-s) r * f r ≤
            (8 * ε' / (Real.sqrt Real.pi * a ^ 3)) * Real.exp (ε₀ * M / 2 + ε₀ ^ 3 / 12) * F₀ := by
          intro r hr
          have ha_le : a ≤ s + r := by linarith [hmem.2.1, hr.1]
          have hsq : a ^ 2 ≤ (-s - r) ^ 2 := by
            have := pow_le_pow_left₀ ha.le ha_le 2; nlinarith
          have h1 : K_free ε' (-s) r ≤
              (2 * Real.sqrt (Real.pi * ε'))⁻¹ * Real.exp (-a ^ 2 / (4 * ε')) * Real.exp (ε₀ * M / 2 + ε₀ ^ 3 / 12) := by
            unfold K_free
            rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hdiv : -(-s - r) ^ 2 / (4 * ε') ≤ -a ^ 2 / (4 * ε') :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hlin : -ε' / 2 * (-s + r) ≤ ε₀ * M / 2 := by nlinarith [hmem.1.1, hmem.1.2, hmem.2.2, ha, hr.1]
            have hcub : ε' ^ 3 / 12 ≤ ε₀ ^ 3 / 12 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hε'_pos.le hmem.1.2 3) (by norm_num)
            linarith
          have h2 := hgauss_eps_bound ε' a hε'_pos ha
          have h3 : K_free ε' (-s) r ≤ (8 * ε' / (Real.sqrt Real.pi * a ^ 3)) * Real.exp (ε₀ * M / 2 + ε₀ ^ 3 / 12) := by
            nlinarith [Real.exp_pos (ε₀ * M / 2 + ε₀ ^ 3 / 12)]
          exact mul_le_mul h3 (hF_le r) (hf_nn r) (by positivity)
        have hint : IntegrableOn (fun r => K_free ε' (-s) r * f r) (Ioc a b) volume := by
          unfold K_free
          exact ((continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
              (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).mul hf.continuous).integrableOn_Ioc
        have hbound := setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc hK_le
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hbound
        have hε'_lt : ε' < δ / (C_refl + 1) := lt_of_le_of_lt (le_trans (le_abs_self ε') (by
          have := le_trans (le_max_left (dist ε' 0) (dist s t)) (show max (dist ε' 0) (dist s t) = dist (ε', s) (0, t) from rfl).le
          rwa [Real.dist_eq, sub_zero] at this)) hdist
        have hsimp : (b - a) * ((8 * ε' / (Real.sqrt Real.pi * a ^ 3)) * Real.exp (ε₀ * M / 2 + ε₀ ^ 3 / 12) * F₀) = C_refl * ε' := by
          unfold C_refl; ring
        rw [hsimp] at hbound
        have hlt : C_refl * ε' < δ := by
          have h1 : C_refl * ε' < C_refl * (δ / (C_refl + 1)) := mul_lt_mul_of_pos_left hε'_lt hC_refl_pos
          have h2 : C_refl * (δ / (C_refl + 1)) < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
          linarith
        linarith
      · have hε'0 : ε' = 0 := le_antisymm (not_lt.mp hε'_pos) hmem.1.1
        subst hε'0; unfold u_refl; rw [if_pos (le_refl 0), abs_zero]; exact hδ
  -- Differentiability under the integral sign for `u_free` and `u_refl` on `(0, ε₀] × (0, M)`:
  let Kε_fn : ℝ → ℝ → ℝ → ℝ := fun ε t r =>
    (-1 / (2 * ε) + (t - r) ^ 2 / (4 * ε ^ 2) - (t + r) / 2 + ε ^ 2 / 4) * K_free ε t r
  let Kt_fn : ℝ → ℝ → ℝ → ℝ := fun ε t r => (-(t - r) / (2 * ε) - ε / 2) * K_free ε t r
  let Ktt_fn : ℝ → ℝ → ℝ → ℝ := fun ε t r =>
    ((-(t - r) / (2 * ε) - ε / 2) ^ 2 - 1 / (2 * ε)) * K_free ε t r
  let uFree_t : ℝ → ℝ → ℝ := fun ε t => ∫ r in Ioc a b, Kε_fn ε t r * f r
  let uFree_x : ℝ → ℝ → ℝ := fun ε t => ∫ r in Ioc a b, Kt_fn ε t r * f r
  let uFree_xx : ℝ → ℝ → ℝ := fun ε t => ∫ r in Ioc a b, Ktt_fn ε t r * f r
  let uRefl_t : ℝ → ℝ → ℝ := fun ε t => ∫ r in Ioc a b, Kε_fn ε (-t) r * f r
  let uRefl_x : ℝ → ℝ → ℝ := fun ε t => ∫ r in Ioc a b, (-Kt_fn ε (-t) r) * f r
  let uRefl_xx : ℝ → ℝ → ℝ := fun ε t => ∫ r in Ioc a b, Ktt_fn ε (-t) r * f r
  -- Helper: differentiating `∫ r in Ioc a b, F x r` when `F, F'` are jointly continuous on `Ioo (x₀ - δ) (x₀ + δ) × [a, b]`!
  have hleibniz : ∀ {x₀ δ : ℝ} (_hδ : 0 < δ) {F F' : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc a b) →
      ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc a b) →
      (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ∀ r ∈ Ioc a b, HasDerivAt (fun y => F y r) (F' x r) x) →
      HasDerivAt (fun x => ∫ r in Ioc a b, F x r) (∫ r in Ioc a b, F' x₀ r) x₀ := by
    intro x₀ δ hδ F F' hF hF' hderiv
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc a b))
      (F := F) (F' := F') (x₀ := x₀) (s := Ioo (x₀ - δ) (x₀ + δ)) (bound := fun _ => max B 0)
      (Ioo_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ (integrableOn_const (by simp)) ?_).2
    · exact hmain
    · filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)] with x hx
      exact (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun r (hr : r ∈ Ioc a b) =>
        ⟨⟨hx.1.le, hx.2.le⟩, ⟨hr.1.le, hr.2⟩⟩)).aestronglyMeasurable measurableSet_Ioc
    · exact (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun r (hr : r ∈ Icc a b) =>
        ⟨⟨by linarith, by linarith⟩, hr⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (hF'.comp (continuousOn_const.prodMk continuousOn_id) (fun r (hr : r ∈ Ioc a b) =>
        ⟨⟨by linarith, by linarith⟩, ⟨hr.1.le, hr.2⟩⟩)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr x hx
      exact le_trans (hB (x, r) ⟨⟨hx.1.le, hx.2.le⟩, ⟨hr.1.le, hr.2⟩⟩) (le_max_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr x hx
      exact hderiv x hx r hr
  -- Joint continuity of `K_free, Kε_fn, Kt_fn, Ktt_fn` on `[ε/2, 2ε₀] × [-M-1, M+1] × [a, b]`:
  have hK_cont_ε : ∀ (ε t : ℝ), 0 < ε →
      ContinuousOn (fun p : ℝ × ℝ => K_free p.1 t p.2 * f p.2) (Icc (ε / 2) (ε + ε / 2) ×ˢ Icc a b) := by
    intro ε t hε
    refine ContinuousOn.mul ?_ (hf.continuous.comp continuous_snd).continuousOn
    dsimp only [K_free]
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn ?_)
    · exact (((continuousOn_const.mul continuousOn_fst).sqrt.const_mul 2)).inv₀ fun p hp =>
        (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (lt_of_lt_of_le (by linarith) hp.1.1)))).ne'
    · refine (ContinuousOn.sub ?_ ?_).add ((continuousOn_fst.pow 3).div_const 12)
      · exact (((continuousOn_const.sub continuousOn_snd).pow 2).neg).div (continuousOn_const.mul continuousOn_fst)
          fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 4) (lt_of_lt_of_le (by linarith) hp.1.1)).ne'
      · exact (continuousOn_fst.div_const 2).mul (continuousOn_const.add continuousOn_snd)
  have hKε_cont_ε : ∀ (ε t : ℝ), 0 < ε →
      ContinuousOn (fun p : ℝ × ℝ => Kε_fn p.1 t p.2 * f p.2) (Icc (ε / 2) (ε + ε / 2) ×ˢ Icc a b) := by
    intro ε t hε
    have hmul : ContinuousOn (fun p : ℝ × ℝ =>
        (-1 / (2 * p.1) + (t - p.2) ^ 2 / (4 * p.1 ^ 2) - (t + p.2) / 2 + p.1 ^ 2 / 4))
        (Icc (ε / 2) (ε + ε / 2) ×ˢ Icc a b) := by
      refine ((ContinuousOn.add ?_ ?_).sub ?_).add ((continuousOn_fst.pow 2).div_const 4)
      · exact continuousOn_const.div (continuousOn_const.mul continuousOn_fst)
          fun p hp => ne_of_gt (mul_pos zero_lt_two (lt_of_lt_of_le (by linarith) hp.1.1))
      · exact ((continuousOn_const.sub continuousOn_snd).pow 2).div (continuousOn_const.mul (continuousOn_fst.pow 2))
          fun p hp => ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos (lt_of_lt_of_le (by linarith) hp.1.1)))
      · exact (continuousOn_const.add continuousOn_snd).div_const 2
    have hrew : (fun p : ℝ × ℝ => Kε_fn p.1 t p.2 * f p.2) =
        fun p => (-1 / (2 * p.1) + (t - p.2) ^ 2 / (4 * p.1 ^ 2) - (t + p.2) / 2 + p.1 ^ 2 / 4) *
          (K_free p.1 t p.2 * f p.2) := by ext p; unfold Kε_fn; ring
    rw [hrew]; exact hmul.mul (hK_cont_ε ε t hε)
  have hK_cont_x : ∀ (ε t : ℝ), 0 < ε →
      ContinuousOn (fun p : ℝ × ℝ => K_free ε p.1 p.2 * f p.2) (Icc (t - 1) (t + 1) ×ˢ Icc a b) := by
    intro ε t hε
    unfold K_free
    exact ((continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).pow 2).neg.div_const _ |>.sub
        (continuous_const.mul (continuous_fst.add continuous_snd))).add continuous_const))).mul
          (hf.continuous.comp continuous_snd)).continuousOn
  have hKt_cont_x : ∀ (ε t : ℝ), 0 < ε →
      ContinuousOn (fun p : ℝ × ℝ => Kt_fn ε p.1 p.2 * f p.2) (Icc (t - 1) (t + 1) ×ˢ Icc a b) := by
    intro ε t hε
    have hrew : (fun p : ℝ × ℝ => Kt_fn ε p.1 p.2 * f p.2) =
        fun p => (-(p.1 - p.2) / (2 * ε) - ε / 2) * (K_free ε p.1 p.2 * f p.2) := by ext p; unfold Kt_fn; ring
    rw [hrew]
    exact (((((continuous_fst.sub continuous_snd).neg.div_const _).sub continuous_const)).continuousOn).mul (hK_cont_x ε t hε)
  have hKtt_cont_x : ∀ (ε t : ℝ), 0 < ε →
      ContinuousOn (fun p : ℝ × ℝ => Ktt_fn ε p.1 p.2 * f p.2) (Icc (t - 1) (t + 1) ×ˢ Icc a b) := by
    intro ε t hε
    have hrew : (fun p : ℝ × ℝ => Ktt_fn ε p.1 p.2 * f p.2) =
        fun p => ((-(p.1 - p.2) / (2 * ε) - ε / 2) ^ 2 - 1 / (2 * ε)) * (K_free ε p.1 p.2 * f p.2) := by
      ext p; unfold Ktt_fn; ring
    rw [hrew]
    exact ((((((continuous_fst.sub continuous_snd).neg.div_const _).sub continuous_const).pow 2).sub continuous_const).continuousOn).mul (hK_cont_x ε t hε)
  -- Derivatives of `u_free`:
  have huFree_dt : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun s => u_free s t) (uFree_t ε t) ε := by
    intro ε hε t _
    have h1 := hleibniz (x₀ := ε) (δ := ε / 2) (by linarith [hε.1])
      (by convert hK_cont_ε ε t hε.1 using 2; ring_nf)
      (by convert hKε_cont_ε ε t hε.1 using 2; ring_nf)
      (fun s hs r _ => ((K_free_pde (by linarith [hs.1, hε.1]) t r).1).mul_const (f r))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hε.1] with s hs
    exact (hufree_ab s hs t).trans (intervalIntegral.integral_of_le hab.le)
  have huFree_dx : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => u_free ε x) (uFree_x ε t) t := by
    intro ε hε t _
    have h1 := hleibniz (x₀ := t) (δ := 1) zero_lt_one (hK_cont_x ε t hε.1) (hKt_cont_x ε t hε.1)
      (fun x _ r _ => ((K_free_pde hε.1 x r).2.1).mul_const (f r))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    exact (hufree_ab ε hε.1 x).trans (intervalIntegral.integral_of_le hab.le)
  have huFree_dxx : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => uFree_x ε x) (uFree_xx ε t) t := by
    intro ε hε t _
    exact hleibniz (x₀ := t) (δ := 1) zero_lt_one (hKt_cont_x ε t hε.1) (hKtt_cont_x ε t hε.1)
      (fun x _ r _ => ((K_free_pde hε.1 x r).2.2.1).mul_const (f r))
  have huFree_pde : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, uFree_t ε t - uFree_xx ε t + t * u_free ε t = 0 := by
    intro ε hε t _
    rw [hufree_ab ε hε.1 t, intervalIntegral.integral_of_le hab.le]
    unfold uFree_t uFree_xx
    have hi1 : IntegrableOn (fun r => Kε_fn ε t r * f r) (Ioc a b) volume :=
      ((hKε_cont_ε ε t hε.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨⟨by linarith [hε.1], by linarith [hε.1]⟩, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun r => Ktt_fn ε t r * f r) (Ioc a b) volume :=
      ((hKtt_cont_x ε t hε.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨⟨by linarith, by linarith⟩, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi3 : IntegrableOn (fun r => K_free ε t r * f r) (Ioc a b) volume :=
      ((hK_cont_x ε t hε.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨⟨by linarith, by linarith⟩, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi12 : IntegrableOn (fun r => Kε_fn ε t r * f r - Ktt_fn ε t r * f r) (Ioc a b) volume := hi1.sub hi2
    have hsub := (integral_sub hi1 hi2).symm
    have hadd := (integral_add hi12 (hi3.const_mul t)).symm
    rw [← integral_const_mul, hsub, hadd]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r _ => ?_
    have hp := (K_free_pde hε.1 t r).2.2.2
    change Kε_fn ε t r * f r - Ktt_fn ε t r * f r + t * (K_free ε t r * f r) = 0
    have hfac : Kε_fn ε t r * f r - Ktt_fn ε t r * f r + t * (K_free ε t r * f r) =
        (Kε_fn ε t r - Ktt_fn ε t r + t * K_free ε t r) * f r := by ring
    rw [hfac]; unfold Kε_fn Ktt_fn; rw [hp, zero_mul]
  -- Derivatives & supersolution inequality for `u_refl`:
  have huRefl_dt : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun s => u_refl s t) (uRefl_t ε t) ε := by
    intro ε hε t _
    have h1 := hleibniz (x₀ := ε) (δ := ε / 2) (by linarith [hε.1])
      (by convert hK_cont_ε ε (-t) hε.1 using 2; ring_nf)
      (by convert hKε_cont_ε ε (-t) hε.1 using 2; ring_nf)
      (fun s hs r _ => ((K_free_pde (by linarith [hs.1, hε.1]) (-t) r).1).mul_const (f r))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hε.1] with s hs
    exact (hurefl_ab s hs t).trans (intervalIntegral.integral_of_le hab.le)
  have huRefl_dx : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => u_refl ε x) (uRefl_x ε t) t := by
    intro ε hε t _
    have h1 := (hleibniz (x₀ := -t) (δ := 1) zero_lt_one (hK_cont_x ε (-t) hε.1) (hKt_cont_x ε (-t) hε.1)
      (fun x _ r _ => ((K_free_pde hε.1 x r).2.1).mul_const (f r))).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun x => ∫ r in Ioc a b, K_free ε (-x) r * f r) (uRefl_x ε t) t := by
      refine h1.congr_deriv ?_
      unfold uRefl_x
      have hneg := integral_neg (μ := volume.restrict (Ioc a b)) (f := fun r => Kt_fn ε (-t) r * f r)
      have hrew : (fun r => (-Kt_fn ε (-t) r) * f r) = fun r => -(Kt_fn ε (-t) r * f r) := by ext r; ring
      rw [hrew, hneg]; ring
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    exact (hurefl_ab ε hε.1 x).trans (intervalIntegral.integral_of_le hab.le)
  have huRefl_dxx : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, HasDerivAt (fun x => uRefl_x ε x) (uRefl_xx ε t) t := by
    intro ε hε t _
    have h1 := (hleibniz (x₀ := -t) (δ := 1) zero_lt_one (hKt_cont_x ε (-t) hε.1) (hKtt_cont_x ε (-t) hε.1)
      (fun x _ r _ => ((K_free_pde hε.1 x r).2.2.1).mul_const (f r))).comp t (hasDerivAt_neg t)
    have h2 := h1.neg
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv (by unfold uRefl_xx; ring)
    unfold uRefl_x
    have hneg := integral_neg (μ := volume.restrict (Ioc a b)) (f := fun r => Kt_fn ε (-x) r * f r)
    have hrew : (fun r => (-Kt_fn ε (-x) r) * f r) = fun r => -(Kt_fn ε (-x) r * f r) := by ext r; ring
    rw [hrew, hneg]; rfl
  have huRefl_pde : ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 M, 0 ≤ uRefl_t ε t - uRefl_xx ε t + t * u_refl ε t := by
    intro ε hε t ht
    rw [hurefl_ab ε hε.1 t, intervalIntegral.integral_of_le hab.le]
    unfold uRefl_t uRefl_xx
    have hi1 : IntegrableOn (fun r => Kε_fn ε (-t) r * f r) (Ioc a b) volume :=
      ((hKε_cont_ε ε (-t) hε.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨⟨by linarith [hε.1], by linarith [hε.1]⟩, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun r => Ktt_fn ε (-t) r * f r) (Ioc a b) volume :=
      ((hKtt_cont_x ε (-t) hε.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨⟨by linarith, by linarith⟩, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi3 : IntegrableOn (fun r => K_free ε (-t) r * f r) (Ioc a b) volume :=
      ((hK_cont_x ε (-t) hε.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨⟨by linarith, by linarith⟩, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi12 : IntegrableOn (fun r => Kε_fn ε (-t) r * f r - Ktt_fn ε (-t) r * f r) (Ioc a b) volume := hi1.sub hi2
    have hsub := (integral_sub hi1 hi2).symm
    have hadd := (integral_add hi12 (hi3.const_mul t)).symm
    rw [← integral_const_mul, hsub, hadd]
    refine setIntegral_nonneg measurableSet_Ioc fun r _ => ?_
    have hp := (K_free_pde hε.1 (-t) r).2.2.2
    have heq : Kε_fn ε (-t) r * f r - Ktt_fn ε (-t) r * f r + t * (K_free ε (-t) r * f r) =
        ((Kε_fn ε (-t) r - Ktt_fn ε (-t) r + (-t) * K_free ε (-t) r) + 2 * t * K_free ε (-t) r) * f r := by ring
    rw [heq]; unfold Kε_fn Ktt_fn; rw [hp, zero_add]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1.le) (K_free_pos hε.1 (-t) r).le) (hf_nn r)
  -- Initial & boundary values of `u_Dir`, `u_free`, `u_refl`:
  have huDir_init : ∀ t ∈ Icc 0 M, u_Dir 0 t = f t := by
    intro t ht
    unfold u_Dir
    simp only [zero_mul, Real.exp_zero, one_mul]
    exact (airyEig_expansion_smooth hf hsupp hpos t ht.1).tsum_eq
  have huDir_left : ∀ ε ∈ Icc 0 ε₀, u_Dir ε 0 = 0 := by
    intro ε _
    unfold u_Dir
    convert tsum_zero with k
    unfold airyEig; rw [zero_add, Ai_airyZero k, zero_div, mul_zero]
  have huFree_left_nn : ∀ ε ∈ Icc 0 ε₀, 0 ≤ u_free ε 0 := by
    intro ε hε
    by_cases hε_pos : 0 < ε
    · unfold u_free; rw [if_neg (not_le.mpr hε_pos)]
      exact setIntegral_nonneg measurableSet_Ioi fun r _ => mul_nonneg (K_free_pos hε_pos 0 r).le (hf_nn r)
    · have h0 : ε = 0 := le_antisymm (not_lt.mp hε_pos) hε.1
      subst h0; unfold u_free; rw [if_pos (le_refl 0)]; exact hf_nn 0
  have huRefl_left : ∀ ε ∈ Icc 0 ε₀, u_refl ε 0 = u_free ε 0 := by
    intro ε hε
    by_cases hε_pos : 0 < ε
    · unfold u_refl u_free; rw [if_neg (not_le.mpr hε_pos), if_neg (not_le.mpr hε_pos), neg_zero]
    · have h0 : ε = 0 := le_antisymm (not_lt.mp hε_pos) hε.1
      subst h0; unfold u_refl u_free; rw [if_pos (le_refl 0), if_pos (le_refl 0)]
      exact (hf_zero_outside 0 (fun h => by linarith [h.1])).symm
  have huRefl_nn : ∀ ε ∈ Icc 0 ε₀, ∀ t ∈ Icc 0 M, 0 ≤ u_refl ε t := by
    intro ε _ t _
    by_cases hε_pos : 0 < ε
    · unfold u_refl; rw [if_neg (not_le.mpr hε_pos)]
      exact setIntegral_nonneg measurableSet_Ioi fun r _ => mul_nonneg (K_free_pos hε_pos (-t) r).le (hf_nn r)
    · unfold u_refl; rw [if_pos (not_lt.mp hε_pos)]
  -- Apply `parabolic_max_principle` to `v₁ = u_free - u_Dir` and `v₂ = u_refl - (u_free - u_Dir)`!
  have hv1 := parabolic_max_principle hε₀ hM_pos hη.le
    (v := fun ε t => u_free ε t - u_Dir ε t)
    (vt := fun ε t => uFree_t ε t - uDir_t ε t)
    (vx := fun ε t => uFree_x ε t - uDir_x ε t)
    (vxx := fun ε t => uFree_xx ε t - uDir_xx ε t)
    (huFree_cont.sub huDir_cont)
    (fun ε hε t ht => (huFree_dt ε hε t ht).sub (huDir_dt ε hε t ht))
    (fun ε hε t ht => (huFree_dx ε hε t ht).sub (huDir_dx ε hε t ht))
    (fun ε hε t ht => (huFree_dxx ε hε t ht).sub (huDir_dxx ε hε t ht))
    (fun ε hε t ht => by
      have h1 := huFree_pde ε hε t ht
      have h2 := huDir_pde ε hε t ht
      linarith)
    (fun t ht => by
      rw [huDir_init t ht]; unfold u_free; rw [if_pos (le_refl 0), sub_self]; linarith)
    (fun ε hε => by rw [huDir_left ε hε, sub_zero]; linarith [huFree_left_nn ε hε])
    (fun ε hε => by
      have h1 := (abs_le.mp (hM_uDir ε hε)).2
      have h2 := (hM_uFree ε hε).1
      linarith)
    ε₀ ⟨hε₀.le, le_refl ε₀⟩ t₀ ⟨ht₀.le, ht₀_le_M⟩
  have hv2 := parabolic_max_principle hε₀ hM_pos hη.le
    (v := fun ε t => u_refl ε t - (u_free ε t - u_Dir ε t))
    (vt := fun ε t => uRefl_t ε t - (uFree_t ε t - uDir_t ε t))
    (vx := fun ε t => uRefl_x ε t - (uFree_x ε t - uDir_x ε t))
    (vxx := fun ε t => uRefl_xx ε t - (uFree_xx ε t - uDir_xx ε t))
    (huRefl_cont.sub (huFree_cont.sub huDir_cont))
    (fun ε hε t ht => (huRefl_dt ε hε t ht).sub ((huFree_dt ε hε t ht).sub (huDir_dt ε hε t ht)))
    (fun ε hε t ht => (huRefl_dx ε hε t ht).sub ((huFree_dx ε hε t ht).sub (huDir_dx ε hε t ht)))
    (fun ε hε t ht => (huRefl_dxx ε hε t ht).sub ((huFree_dxx ε hε t ht).sub (huDir_dxx ε hε t ht)))
    (fun ε hε t ht => by
      have h1 := huRefl_pde ε hε t ht
      have h2 := huFree_pde ε hε t ht
      have h3 := huDir_pde ε hε t ht
      linarith)
    (fun t ht => by
      rw [huDir_init t ht]; unfold u_free u_refl; rw [if_pos (le_refl 0), if_pos (le_refl 0)]; linarith)
    (fun ε hε => by rw [huDir_left ε hε, huRefl_left ε hε]; linarith)
    (fun ε hε => by
      have h1 := (abs_le.mp (hM_uDir ε hε)).1
      have h2 := (hM_uFree ε hε).2
      have h3 := huRefl_nn ε hε M ⟨hM_pos.le, le_refl M⟩
      linarith)
    ε₀ ⟨hε₀.le, le_refl ε₀⟩ t₀ ⟨ht₀.le, ht₀_le_M⟩
  exact ⟨hv1, by linarith⟩

/-! ### Part 5: Pointwise heat-kernel comparison and Lemma 1(3) -/

/-- Continuity of `r ↦ K_Dir ε t r` on `[0, ∞)` for fixed `ε > 0, t ≥ 0`. -/
lemma continuousOn_K_Dir_right {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    ContinuousOn (fun r => K_Dir ε t r) (Ici 0) := by
  obtain ⟨M_eig, hM_eig_pos, hM_eig⟩ := exists_airyEig_uniform_bound
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := airyZero_growth
  have hsum_p2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine (h.comp_injective Nat.succ_injective).congr fun k => ?_
    simp [Nat.cast_succ]
  have hsum_exp : Summable (fun k : ℕ => Real.exp (ε * airyZero k)) := by
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) (hsum_p2.mul_left (6 / (ε * c₁) ^ 3))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos_x : 0 < ε * (-airyZero k) := mul_pos hε (by linarith [airyZero_neg k])
    have hexp_ge : (ε * (-airyZero k)) ^ 3 / 6 ≤ Real.exp (ε * (-airyZero k)) := by
      have := Real.sum_le_exp_of_nonneg hpos_x.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      rw [show ε * -airyZero k = -(ε * airyZero k) by ring]
      nlinarith [sq_nonneg (ε * airyZero k), show 0 < -(ε * airyZero k) by linarith]
    have h1 : Real.exp (ε * airyZero k) ≤ 6 / (ε * (-airyZero k)) ^ 3 := by
      rw [show ε * airyZero k = -(ε * (-airyZero k)) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hpos_x 3)]
      rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hpow : (ε * c₁) ^ 3 * ((k : ℝ) + 1) ^ 2 ≤ (ε * (-airyZero k)) ^ 3 := by
      have hge : ε * c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ ε * (-airyZero k) := by
        have := mul_le_mul_of_nonneg_left (hc₁ k) hε.le; linarith
      have hp := pow_le_pow_left₀ (by positivity) hge 3
      have hpeq : (ε * c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 = (ε * c₁) ^ 3 * ((k : ℝ) + 1) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hk_pos.le]; norm_num
      linarith
    calc Real.exp (ε * airyZero k) ≤ 6 / (ε * (-airyZero k)) ^ 3 := h1
      _ ≤ 6 / ((ε * c₁) ^ 3 * ((k : ℝ) + 1) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ = (6 / (ε * c₁) ^ 3) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
  have hrew : (fun r => K_Dir ε t r) = fun r => ∑' k : ℕ, Real.exp (ε * airyZero k) * airyEig k t * airyEig k r := by
    ext r; exact K_Dir_eq_tsum_airyEig ε t r
  rw [hrew]
  refine continuousOn_tsum (u := fun k => Real.exp (ε * airyZero k) * M_eig ^ 2) ?_ (hsum_exp.mul_right _) ?_
  · intro k
    exact (continuous_const.mul ((continuous_Ai.comp (continuous_id.add continuous_const)).div_const _)).continuousOn
  · intro k r hr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := hM_eig k t ht
    have h2 := hM_eig k r hr
    have hprod : |airyEig k t| * |airyEig k r| ≤ M_eig ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hM_eig_pos.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le

/-- Pointwise off-diagonal heat-kernel comparison:
for all `ε > 0`, `t > 0`, `r > 0`, `0 ≤ K_free(ε; t, r) - K_Dir(ε; t, r) ≤ K_free(ε; -t, r)`. -/
theorem airy_heat_kernel_pointwise {ε t r : ℝ} (hε : 0 < ε) (ht : 0 < t) (hr : 0 < r) :
    0 ≤ K_free ε t r - K_Dir ε t r ∧ K_free ε t r - K_Dir ε t r ≤ K_free ε (-t) r := by
  -- Helper: if `g` is continuous on `Ioi 0` and `0 ≤ ∫_0^∞ g(x) f(x) dx` for all `f ∈ C_c^∞((0, ∞))`, `f ≥ 0`, then `0 ≤ g r`!
  have hpos_of_int : ∀ g : ℝ → ℝ, ContinuousOn g (Ioi 0) →
      (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioi 0 → (∀ x, 0 ≤ f x) →
        0 ≤ ∫ x in Ioi (0 : ℝ), g x * f x) → 0 ≤ g r := by
    intro g hg_cont hg_int
    by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (Ioi_mem_nhds hr)) (-g r / 2) (by linarith)
    let ρ : ℝ := min (δ / 2) (r / 2)
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
    let φ : ContDiffBump r := ⟨ρ / 2, ρ, by positivity, by linarith⟩
    have hball_sub : Metric.closedBall r ρ ⊆ Ioi 0 := fun x hx => by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      exact Set.mem_Ioi.mpr (by linarith [min_le_right (δ / 2) (r / 2)])
    have hsupp_sub : tsupport φ ⊆ Ioi 0 := by
      rw [φ.tsupport_eq]; exact hball_sub
    have hge0 := hg_int φ φ.contDiff φ.hasCompactSupport hsupp_sub (fun _ => φ.nonneg)
    have hg_neg_on : ∀ x ∈ Metric.closedBall r ρ, g x ≤ g r / 2 := by
      intro x hx
      have hdist : dist x r < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith [min_le_left (δ / 2) (r / 2)])
      have h1 := hδ hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have hball_eq : Metric.closedBall r ρ = Icc (r - ρ) (r + ρ) := Real.closedBall_eq_Icc
    have hinner_eq : Metric.closedBall r (ρ / 2) = Icc (r - ρ / 2) (r + ρ / 2) := Real.closedBall_eq_Icc
    -- Rewrite `∫_{Ioi 0} g φ = ∫_{closedBall r ρ} g φ ≤ ∫_{closedBall r (ρ / 2)} (g r / 2) < 0`!
    have hint_eq : ∫ x in Ioi (0 : ℝ), g x * φ x = ∫ x in Metric.closedBall r ρ, g x * φ x := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ Metric.closedBall r ρ
      · simp [hx, hball_sub hx]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [φ.tsupport_eq])
        by_cases hx' : x ∈ Ioi (0 : ℝ) <;> simp [hx, hx', hφ0]
    have hint_ball : IntegrableOn (fun x => g x * φ x) (Metric.closedBall r ρ) volume := by
      rw [hball_eq]
      exact ((hg_cont.mono (hball_eq ▸ hball_sub)).mul φ.continuous.continuousOn).integrableOn_Icc
    have hle_inner : ∫ x in Metric.closedBall r ρ, g x * φ x ≤
        ∫ x in Metric.closedBall r (ρ / 2), (g r / 2) := by
      have hint_ind : IntegrableOn ((Metric.closedBall r (ρ / 2)).indicator (fun _ : ℝ => g r / 2))
          (Metric.closedBall r ρ) volume := by
        refine (integrableOn_const (by rw [hball_eq, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator
          Metric.isClosed_closedBall.measurableSet
      have hmono := setIntegral_mono_on hint_ball hint_ind Metric.isClosed_closedBall.measurableSet fun x hx => ?_
      · have hrew : ∫ x in Metric.closedBall r ρ, (Metric.closedBall r (ρ / 2)).indicator (fun _ : ℝ => g r / 2) x =
            ∫ x in Metric.closedBall r (ρ / 2), (g r / 2) := by
          rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet,
            inter_eq_right.mpr (Metric.closedBall_subset_closedBall (by linarith))]
        rwa [hrew] at hmono
      · by_cases hxin : x ∈ Metric.closedBall r (ρ / 2)
        · rw [Set.indicator_of_mem hxin, φ.one_of_mem_closedBall hxin, mul_one]
          exact hg_neg_on x hx
        · rw [Set.indicator_of_notMem hxin]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg_neg_on x hx]) φ.nonneg
    have hval_inner : ∫ _ in Metric.closedBall r (ρ / 2), (g r / 2) = ρ * (g r / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hinner_eq, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hint_eq] at hge0
    nlinarith
  have hKfree_cont : ∀ s : ℝ, ContinuousOn (fun x => K_free ε s x) (Ioi 0) := fun s => by
    unfold K_free
    exact (continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
        (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).continuousOn
  have hKDir_cont : ContinuousOn (fun x => K_Dir ε t x) (Ioi 0) :=
    (continuousOn_K_Dir_right hε ht.le).mono Ioi_subset_Ici_self
  have h1 : 0 ≤ K_free ε t r - K_Dir ε t r := by
    refine hpos_of_int (fun x => K_free ε t x - K_Dir ε t x) ((hKfree_cont t).sub hKDir_cont)
      fun f hf hsupp hpos hf_nn => ?_
    have hcomp := (integral_airyHeat_comparison hf hsupp hpos hf_nn hε ht).1
    have hint1 : IntegrableOn (fun x => K_free ε t x * f x) (Ioi 0) volume := by
      have hcs : HasCompactSupport (fun x => K_free ε t x * f x) := hsupp.mul_left
      exact ((continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
          (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).mul
            hf.continuous).integrable_of_hasCompactSupport hcs |>.integrableOn
    have hint2 : IntegrableOn (fun x => K_Dir ε t x * f x) (Ioi 0) volume := by
      have hzero_ext : ∀ x ∉ tsupport f, K_Dir ε t x * f x = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      have hcont_all : Continuous (fun x => K_Dir ε t x * f x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : 0 < x
        · exact ((hKDir_cont.continuousAt (Ioi_mem_nhds hx)).mul hf.continuous.continuousAt)
        · have hnt : x ∉ tsupport f := fun hm => hx (hpos hm)
          have hev : (fun y => K_Dir ε t y * f y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnt] with y hy
            exact hzero_ext y hy
          exact continuousAt_const.congr hev.symm
      exact (hcont_all.integrable_of_hasCompactSupport hsupp.mul_left (μ := volume)).integrableOn
    have hrew : ∫ x in Ioi (0 : ℝ), (K_free ε t x - K_Dir ε t x) * f x =
        (∫ x in Ioi (0 : ℝ), K_free ε t x * f x) - ∫ x in Ioi (0 : ℝ), K_Dir ε t x * f x := by
      rw [← integral_sub hint1 hint2]; congr 1; ext x; ring
    linarith
  have h2 : 0 ≤ K_free ε (-t) r - (K_free ε t r - K_Dir ε t r) := by
    refine hpos_of_int (fun x => K_free ε (-t) x - (K_free ε t x - K_Dir ε t x))
      ((hKfree_cont (-t)).sub ((hKfree_cont t).sub hKDir_cont))
      fun f hf hsupp hpos hf_nn => ?_
    have hcomp := (integral_airyHeat_comparison hf hsupp hpos hf_nn hε ht).2
    have hint_free : ∀ s : ℝ, IntegrableOn (fun x => K_free ε s x * f x) (Ioi 0) volume := fun s =>
      (((continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).pow 2).neg.div_const _ |>.sub
          (continuous_const.mul (continuous_const.add continuous_id))).add continuous_const))).mul
            hf.continuous).integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
    have hint_Dir : IntegrableOn (fun x => K_Dir ε t x * f x) (Ioi 0) volume := by
      have hzero_ext : ∀ x ∉ tsupport f, K_Dir ε t x * f x = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      have hcont_all : Continuous (fun x => K_Dir ε t x * f x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : 0 < x
        · exact ((hKDir_cont.continuousAt (Ioi_mem_nhds hx)).mul hf.continuous.continuousAt)
        · have hnt : x ∉ tsupport f := fun hm => hx (hpos hm)
          have hev : (fun y => K_Dir ε t y * f y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnt] with y hy
            exact hzero_ext y hy
          exact continuousAt_const.congr hev.symm
      exact (hcont_all.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
    have hrew : ∫ x in Ioi (0 : ℝ), (K_free ε (-t) x - (K_free ε t x - K_Dir ε t x)) * f x =
        (∫ x in Ioi (0 : ℝ), K_free ε (-t) x * f x) -
          ((∫ x in Ioi (0 : ℝ), K_free ε t x * f x) - ∫ x in Ioi (0 : ℝ), K_Dir ε t x * f x) := by
      have h1 : (∫ x in Ioi (0 : ℝ), K_free ε t x * f x) - ∫ x in Ioi (0 : ℝ), K_Dir ε t x * f x =
          ∫ x in Ioi (0 : ℝ), (K_free ε t x * f x - K_Dir ε t x * f x) :=
        (integral_sub (hint_free t) hint_Dir).symm
      have h2 : (∫ x in Ioi (0 : ℝ), K_free ε (-t) x * f x) -
            ∫ x in Ioi (0 : ℝ), (K_free ε t x * f x - K_Dir ε t x * f x) =
          ∫ x in Ioi (0 : ℝ), (K_free ε (-t) x * f x - (K_free ε t x * f x - K_Dir ε t x * f x)) :=
        (integral_sub (hint_free (-t)) ((hint_free t).sub hint_Dir)).symm
      rw [h1, h2]
      congr 1; ext x; ring
    linarith
  exact ⟨h1, by linarith⟩

/-- **Lemma 1(3) (Dirichlet and Free Airy Heat-Kernel Comparison Bound):**
For all `ε > 0` and `t > 0`, the diagonal remainder `R(ε, t) = K_free(ε; t, t) - K_Dir(ε; t, t)`
satisfies `0 ≤ R(ε, t) ≤ (2 √(πε))⁻¹ exp(-t² / ε + ε³ / 12)`. -/
theorem airy_heat_kernel_bound {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    0 ≤ airyHeatRem ε t ∧
      airyHeatRem ε t ≤ (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-t ^ 2 / ε + ε ^ 3 / 12) := by
  have h := airy_heat_kernel_pointwise hε ht ht
  rw [K_free_refl_diag hε t] at h
  exact h

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder