import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.DelsarteLP
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.EllipticPotential
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.SubharmonicPerron

/-!
# Hypothesis 1, Parity-Projected Exponential Polynomials, and Fixed-Line Benchmark

This module formalizes:
1. **Hypothesis 1 (`hyp:salmon`)** (`SalmonLocalPotentialHyp`): Salmon's local binary obstacle
   potential identity `V_{r(s)}(z) = Re F_s(z)` on `{Re z > 0, ‖z‖ < ρ_I}` for `s ≠ 2/π`,
   and its automatic continuity extension to `s = 2/π` (`salmonLocalPotential_full`).
2. **Parity-projected exponential polynomial** `evenExpPoly n b z` and its Perron obstacle bound
   `‖H^{(n)}(z)‖ ≤ exp(n V_{r(s_n)}(z))` (`norm_evenExpPoly_le_exp_perronEnvelope`).
3. **Fourier inversion on `[-π/4, π/4]`** for the normalized even coefficients `c_{n,i}` and
   their first differences `c_{n,i} - c_{n,i+2}`.
4. **Proposition 2 (`prop:fixedline`)** (`fixed_line_benchmark`): the fixed-vertical-line
   Fourier triangle-inequality lower bound
   `liminf_{n → ∞} (ln LP(n, ⌈δ n⌉) - n r(s)) / n^{1/3} ≥ r'(s) (2 a(s))^{1/3} ln √(3π / (2e))`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped Real BigOperators

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### 1. Hypothesis 1 (`hyp:salmon`) and Automatic Extension to `s = 2/π` -/

/-- **Hypothesis 1 (`hyp:salmon`, Local Binary Obstacle Potential [Salmon 2026]):**
For every compact subinterval `[s_min, s_max] ⊂ (0, 1)`, there exists `ρ_I > 0` such that
for all `s ∈ [s_min, s_max] \ {2 / π}` and all `z : ℂ` with `0 < z.re` and `‖z‖ < ρ_I`,
`perronEnvelope (salmonRate s) z = (Fs s z).re`. -/
def SalmonLocalPotentialHyp : Prop :=
  ∀ s_min s_max : ℝ, 0 < s_min → s_max < 1 → s_min ≤ s_max →
    ∃ ρ_I > 0, ∀ s ∈ Set.Icc s_min s_max, s ≠ 2 / Real.pi →
      ∀ z : ℂ, 0 < z.re → ‖z‖ < ρ_I →
        perronEnvelope (salmonRate s) z = (Fs s z).re

set_option maxHeartbeats 400000 in
/-- Joint continuity of `s ↦ Fs s z` at `s₀ ∈ (0, 1)` for `‖z‖ < min (1/2) (salmonC s₀ / 16)`. -/
lemma continuousAt_Fs_param {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) {z : ℂ}
    (hz : ‖z‖ < min (1 / 2) (salmonC s₀ / 16)) :
    ContinuousAt (fun s : ℝ => Fs s z) s₀ := by
  have hc0 : 0 < salmonC s₀ := salmonC_pos hs₀0 hs₀1
  have hcontC : ContinuousAt salmonC s₀ :=
    continuousOn_salmonC.continuousAt (Ioo_mem_nhds hs₀0 hs₀1)
  have hev_c : ∀ᶠ s in nhds s₀,
      (s ∈ Ioo (0 : ℝ) 1) ∧ salmonC s₀ / 2 < salmonC s ∧ salmonC s < 2 * salmonC s₀ :=
    Filter.Eventually.and (Ioo_mem_nhds hs₀0 hs₀1)
      ((hcontC.eventually (Ioi_mem_nhds (by linarith))).and
        (hcontC.eventually (Iio_mem_nhds (by linarith))))
  let c_lo : ℝ := salmonC s₀ / 2
  let c_hi : ℝ := 2 * salmonC s₀
  have hclo : 0 < c_lo := by positivity
  let boundU : ℝ → ℝ := fun u => 2 * c_hi / (u ^ 2 + (3 / 16 : ℝ) * c_lo ^ 2)
  have hboundU_int : IntegrableOn boundU (Ioi 0) volume := by
    have ha : 0 < Real.sqrt ((3 / 16 : ℝ) * c_lo ^ 2) := by positivity
    have h1 := integrable_inv_one_add_sq.comp_div ha.ne'
    have h2 : Integrable (fun u : ℝ => 2 * c_hi / ((3 / 16 : ℝ) * c_lo ^ 2) *
        (1 + (u / Real.sqrt ((3 / 16 : ℝ) * c_lo ^ 2)) ^ 2)⁻¹) volume := h1.const_mul _
    refine h2.integrableOn.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only [boundU]
    have hsq : Real.sqrt ((3 / 16 : ℝ) * c_lo ^ 2) ^ 2 = (3 / 16 : ℝ) * c_lo ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hdiv_sq : (u / Real.sqrt ((3 / 16 : ℝ) * c_lo ^ 2)) ^ 2 = u ^ 2 / ((3 / 16 : ℝ) * c_lo ^ 2) := by
      rw [div_pow, hsq]
    rw [hdiv_sq]
    field_simp [show (3 / 16 : ℝ) * c_lo ^ 2 ≠ 0 by positivity,
      show u ^ 2 + 3 / 16 * c_lo ^ 2 ≠ 0 by positivity]
    ring
  have h_integrand_bound : ∀ {s : ℝ} {w : ℂ},
      salmonC s₀ / 2 < salmonC s → salmonC s < 2 * salmonC s₀ →
      ‖w‖ ≤ min (1 / 2) (salmonC s₀ / 16) →
      ∀ u : ℝ, 0 < u →
        ‖Lc (salmonC s) w * (fWeight (salmonC s) u : ℂ) /
          ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2))‖ ≤
          boundU u := by
    intro s w hs_lo hs_hi hw_norm u _
    have hcs : 0 < salmonC s := lt_trans hclo hs_lo
    have hw_half : ‖w‖ ≤ 1 / 2 := le_trans hw_norm (min_le_left _ _)
    have hw_sinh : ‖Complex.sinh (2 * w)‖ ≤ 4 * ‖w‖ := (norm_sinh_two_le hw_half).1
    have hsinh_sq : ‖Complex.sinh (2 * w) ^ 2‖ ≤ salmonC s ^ 2 / 4 := by
      rw [norm_pow]
      have hw16 : ‖w‖ ≤ salmonC s₀ / 16 := le_trans hw_norm (min_le_right _ _)
      have h1 : ‖Complex.sinh (2 * w)‖ ≤ salmonC s / 2 := by linarith
      nlinarith [norm_nonneg (Complex.sinh (2 * w))]
    have hbd := cpow_half_bounds hcs (w := Complex.sinh (2 * w) ^ 2) hsinh_sq
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fWeight_nonneg _ _)]
    have hL_le : ‖Lc (salmonC s) w‖ ≤ 2 * c_hi := by
      have hsub : ‖Lc (salmonC s) w - (salmonC s : ℂ)‖ ≤ ‖Complex.sinh (2 * w) ^ 2‖ / salmonC s := hbd.2.2.2
      have h1 : ‖Lc (salmonC s) w‖ ≤ ‖(salmonC s : ℂ)‖ + ‖Lc (salmonC s) w - (salmonC s : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (salmonC s : ℂ) (Lc (salmonC s) w - (salmonC s : ℂ))
      have h2 : ‖Complex.sinh (2 * w) ^ 2‖ / salmonC s ≤ salmonC s / 4 := by
        rw [div_le_iff₀ hcs]; nlinarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs] at h1
      dsimp only [c_hi]; linarith
    have hden_ge : u ^ 2 + (3 / 16 : ℝ) * c_lo ^ 2 ≤
        ‖(u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)‖ := by
      have hre : u ^ 2 + (3 / 16 : ℝ) * c_lo ^ 2 ≤
          ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)).re := by
        have := abs_le.mp (Complex.abs_re_le_norm (Complex.sinh (2 * w) ^ 2))
        have hcre : ((salmonC s : ℂ) ^ 2).re = salmonC s ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have hure : ((u : ℂ) ^ 2).re = u ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [Complex.add_re, Complex.add_re, hcre, hure]
        have hcs_ge : c_lo ≤ salmonC s := hs_lo.le
        nlinarith [sq_nonneg u]
      exact le_trans hre (Complex.re_le_norm _)
    have hden_pos : 0 < u ^ 2 + (3 / 16 : ℝ) * c_lo ^ 2 := by positivity
    calc ‖Lc (salmonC s) w‖ * fWeight (salmonC s) u /
          ‖(u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)‖
        ≤ (2 * c_hi * 1) / (u ^ 2 + (3 / 16 : ℝ) * c_lo ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul hL_le (fWeight_le_one _ _) (fWeight_nonneg _ _) (by positivity))
            hden_pos hden_ge
      _ = boundU u := by simp [boundU]
  have hcont_FsDeriv : ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => FsDeriv s ((t : ℂ) * z)) s₀ := by
    intro t ht
    set w : ℂ := (t : ℂ) * z
    have hw_norm : ‖w‖ ≤ min (1 / 2) (salmonC s₀ / 16) := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz.le
    unfold FsDeriv FsDerivC
    refine continuousAt_const.mul ?_
    rw [ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence boundU ?_ ?_ hboundU_int ?_
    · filter_upwards [hev_c] with s hs
      have hcs : 0 < salmonC s := lt_trans hclo hs.2.1
      have hnum : Continuous (fun u : ℝ => Lc (salmonC s) w * (fWeight (salmonC s) u : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fWeight hcs))
      have hden : Continuous (fun u : ℝ => (u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)) :=
        (Complex.continuous_ofReal.pow 2).add continuous_const
      have hcont_u : ContinuousOn (fun u : ℝ =>
          Lc (salmonC s) w * (fWeight (salmonC s) u : ℂ) /
            ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2))) (Ioi 0) :=
        hnum.continuousOn.div hden.continuousOn fun u _ => by
          intro h0
          have hw_half : ‖w‖ ≤ 1 / 2 := le_trans hw_norm (min_le_left _ _)
          have hw_sinh : ‖Complex.sinh (2 * w)‖ ≤ 4 * ‖w‖ := (norm_sinh_two_le hw_half).1
          have hsinh_sq : ‖Complex.sinh (2 * w) ^ 2‖ ≤ salmonC s ^ 2 / 4 := by
            rw [norm_pow]
            have hw16 : ‖w‖ ≤ salmonC s₀ / 16 := le_trans hw_norm (min_le_right _ _)
            have h1 : ‖Complex.sinh (2 * w)‖ ≤ salmonC s / 2 := by linarith [hs.2.1]
            nlinarith [norm_nonneg (Complex.sinh (2 * w))]
          have hre : 0 < ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)).re := by
            have := abs_le.mp (Complex.abs_re_le_norm (Complex.sinh (2 * w) ^ 2))
            have hcre : ((salmonC s : ℂ) ^ 2).re = salmonC s ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
            have hure : ((u : ℂ) ^ 2).re = u ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
            rw [Complex.add_re, Complex.add_re, hcre, hure]; nlinarith [sq_nonneg u]
          rw [h0] at hre; simp at hre
      exact hcont_u.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hev_c] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact h_integrand_bound hs.2.1 hs.2.2 hw_norm u hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hw_half : ‖w‖ ≤ 1 / 2 := le_trans hw_norm (min_le_left _ _)
      have hw_sinh : ‖Complex.sinh (2 * w)‖ ≤ 4 * ‖w‖ := (norm_sinh_two_le hw_half).1
      have hsinh_sq0 : ‖Complex.sinh (2 * w) ^ 2‖ ≤ salmonC s₀ ^ 2 / 4 := by
        rw [norm_pow]
        have hw16 : ‖w‖ ≤ salmonC s₀ / 16 := le_trans hw_norm (min_le_right _ _)
        have h1 : ‖Complex.sinh (2 * w)‖ ≤ salmonC s₀ / 4 := by linarith
        nlinarith [norm_nonneg (Complex.sinh (2 * w))]
      have hL_cont : ContinuousAt (fun s : ℝ => Lc (salmonC s) w) s₀ := by
        unfold Lc
        have hre0 : 0 < ((salmonC s₀ : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2).re := by
          have := abs_le.mp (Complex.abs_re_le_norm (Complex.sinh (2 * w) ^ 2))
          have hcre : ((salmonC s₀ : ℂ) ^ 2).re = salmonC s₀ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [Complex.add_re, hcre]; nlinarith
        have hcp : ContinuousAt (fun ζ : ℂ => ζ ^ (1 / 2 : ℂ)) ((salmonC s₀ : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2) :=
          ((hasDerivAt_id _).cpow_const (Or.inl hre0) (c := (1 / 2 : ℂ))).continuousAt
        have harg : ContinuousAt (fun s : ℝ => (salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2) s₀ :=
          ((Complex.continuous_ofReal.continuousAt.comp hcontC).pow 2).add continuousAt_const
        exact hcp.comp_of_eq harg rfl
      have hf_cont : ContinuousAt (fun s : ℝ => (fWeight (salmonC s) u : ℂ)) s₀ := by
        unfold fWeight
        refine Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sup (continuousAt_const.sub (continuousAt_const.div
            ((hcontC.pow 2).add continuousAt_const)
            (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc0) (sq_nonneg u)))))))
      have hden_ne : (u : ℂ) ^ 2 + ((salmonC s₀ : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2) ≠ 0 := by
        intro h0
        have hre : 0 < ((u : ℂ) ^ 2 + ((salmonC s₀ : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)).re := by
          have := abs_le.mp (Complex.abs_re_le_norm (Complex.sinh (2 * w) ^ 2))
          have hcre : ((salmonC s₀ : ℂ) ^ 2).re = salmonC s₀ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
          have hure : ((u : ℂ) ^ 2).re = u ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [Complex.add_re, Complex.add_re, hcre, hure]; nlinarith [sq_nonneg u]
        rw [h0] at hre; simp at hre
      have hden_cont : ContinuousAt (fun s : ℝ => (u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * w) ^ 2)) s₀ :=
        continuousAt_const.add (((Complex.continuous_ofReal.continuousAt.comp hcontC).pow 2).add continuousAt_const)
      exact (hL_cont.mul hf_cont).div hden_cont hden_ne
  unfold Fs
  rw [ContinuousAt]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  let M_int : ℝ := (2 / Real.pi) * (∫ u in Ioi (0 : ℝ), boundU u) * ‖z‖
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M_int) ?_ ?_ (integrableOn_const (by simp)) ?_
  · filter_upwards [hev_c] with s hs
    have hcs : 0 < salmonC s := lt_trans hclo hs.2.1
    have hρ : ‖z‖ < min (1 / 2) (salmonC s / 8) :=
      lt_of_lt_of_le hz (min_le_min_left _ (by linarith [hs.2.1]))
    have hcont_t : ContinuousOn (fun t : ℝ => FsDeriv s ((t : ℂ) * z) * z) (Ioc 0 1) := by
      intro t ht
      have hw : ‖(t : ℂ) * z‖ < min (1 / 2) (salmonC s / 8) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hρ
      have hd := hasDerivAt_FsDerivC hcs (show 0 < min (1 / 2) (salmonC s / 8) by positivity) (le_refl _) hw
      have hcomp : ContinuousAt (fun r : ℝ => FsDeriv s ((r : ℂ) * z)) t :=
        hd.continuousAt.comp_of_eq (Complex.continuous_ofReal.mul continuous_const).continuousAt rfl
      exact (hcomp.mul continuousAt_const).continuousWithinAt
    exact hcont_t.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hev_c] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    have hw_norm : ‖(t : ℂ) * z‖ ≤ min (1 / 2) (salmonC s₀ / 16) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz.le
    have hFd_le : ‖FsDeriv s ((t : ℂ) * z)‖ ≤ (2 / Real.pi) * ∫ u in Ioi (0 : ℝ), boundU u := by
      unfold FsDeriv FsDerivC
      rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∫ u in Ioi (0 : ℝ), Lc (salmonC s) ((t : ℂ) * z) * (fWeight (salmonC s) u : ℂ) /
              ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * ((t : ℂ) * z)) ^ 2))‖
          ≤ ∫ u in Ioi (0 : ℝ), ‖Lc (salmonC s) ((t : ℂ) * z) * (fWeight (salmonC s) u : ℂ) /
              ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * ((t : ℂ) * z)) ^ 2))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioi (0 : ℝ), boundU u := by
            refine setIntegral_mono_on ?_ hboundU_int measurableSet_Ioi fun u hu =>
              h_integrand_bound hs.2.1 hs.2.2 hw_norm u hu
            have hcs' : 0 < salmonC s := lt_trans hclo hs.2.1
            have hnum : Continuous (fun u : ℝ => Lc (salmonC s) ((t : ℂ) * z) * (fWeight (salmonC s) u : ℂ)) :=
              continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fWeight hcs'))
            have hden : Continuous (fun u : ℝ =>
                (u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * ((t : ℂ) * z)) ^ 2)) :=
              (Complex.continuous_ofReal.pow 2).add continuous_const
            have hcont_u : ContinuousOn (fun u : ℝ =>
                ‖Lc (salmonC s) ((t : ℂ) * z) * (fWeight (salmonC s) u : ℂ) /
                  ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * ((t : ℂ) * z)) ^ 2))‖) (Ioi 0) :=
              (hnum.continuousOn.div hden.continuousOn fun u _ => by
                intro h0
                have hw_half : ‖(t : ℂ) * z‖ ≤ 1 / 2 := le_trans hw_norm (min_le_left _ _)
                have hw_sinh : ‖Complex.sinh (2 * ((t : ℂ) * z))‖ ≤ 4 * ‖(t : ℂ) * z‖ := (norm_sinh_two_le hw_half).1
                have hsinh_sq : ‖Complex.sinh (2 * ((t : ℂ) * z)) ^ 2‖ ≤ salmonC s ^ 2 / 4 := by
                  rw [norm_pow]
                  have hw16 : ‖(t : ℂ) * z‖ ≤ salmonC s₀ / 16 := le_trans hw_norm (min_le_right _ _)
                  have h1 : ‖Complex.sinh (2 * ((t : ℂ) * z))‖ ≤ salmonC s / 2 := by linarith [hs.2.1]
                  nlinarith [norm_nonneg (Complex.sinh (2 * ((t : ℂ) * z)))]
                have hre : 0 < ((u : ℂ) ^ 2 + ((salmonC s : ℂ) ^ 2 + Complex.sinh (2 * ((t : ℂ) * z)) ^ 2)).re := by
                  have := abs_le.mp (Complex.abs_re_le_norm (Complex.sinh (2 * ((t : ℂ) * z)) ^ 2))
                  have hcre : ((salmonC s : ℂ) ^ 2).re = salmonC s ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
                  have hure : ((u : ℂ) ^ 2).re = u ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
                  rw [Complex.add_re, Complex.add_re, hcre, hure]; nlinarith [sq_nonneg u]
                rw [h0] at hre; simp at hre).norm
            exact hboundU_int.mono' (hcont_u.aestronglyMeasurable measurableSet_Ioi)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                  exact h_integrand_bound hs.2.1 hs.2.2 hw_norm u hu)
    dsimp only [M_int]
    exact mul_le_mul_of_nonneg_right hFd_le (norm_nonneg z)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((hcont_FsDeriv t ⟨ht.1.le, ht.2⟩).mul continuousAt_const).tendsto

/-- **Automatic extension of Hypothesis 1 to `s = 2/π` (`c = 1`):**
Under `SalmonLocalPotentialHyp`, on any compact subinterval `[s_min, s_max] ⊂ (0, 1)`,
there exists `ρ > 0` such that `V_{r(s)}(z) = Re F_s(z)` for **all** `s ∈ [s_min, s_max]`
(including `s = 2/π`) and all `z : ℂ` with `0 < z.re` and `‖z‖ < ρ`. -/
theorem salmonLocalPotential_full (hHyp : SalmonLocalPotentialHyp)
    {s_min s_max : ℝ} (hmin : 0 < s_min) (hmax : s_max < 1) (hle : s_min ≤ s_max) :
    ∃ ρ > 0, ∀ s ∈ Set.Icc s_min s_max, ∀ z : ℂ, 0 < z.re → ‖z‖ < ρ →
      perronEnvelope (salmonRate s) z = (Fs s z).re := by
  let a : ℝ := min (s_min / 2) (1 / 2)
  let b : ℝ := max ((1 + s_max) / 2) (3 / 4)
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have hb1 : b < 1 := max_lt (by linarith) (by norm_num)
  have hab : a ≤ b := le_trans (min_le_right _ _) (le_trans (by norm_num) (le_max_right _ _))
  obtain ⟨ρ_I, hρ_I, hEq⟩ := hHyp a b ha0 hb1 hab
  have hpi_mem : 2 / Real.pi ∈ Ioo a b := by
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    constructor
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
  have hc_join : salmonC (2 / Real.pi) = 1 := by
    unfold salmonC; simp
  let ρ : ℝ := min ρ_I (1 / 16)
  have hρ : 0 < ρ := lt_min hρ_I (by norm_num)
  refine ⟨ρ, hρ, fun s hs z hz_re hz_norm => ?_⟩
  have hs_ab : s ∈ Icc a b := ⟨le_trans (min_le_left _ _) (by linarith [hs.1]),
    le_trans (by linarith [hs.2]) (le_max_left _ _)⟩
  by_cases hne : s ≠ 2 / Real.pi
  · exact hEq s hs_ab hne z hz_re (lt_of_lt_of_le hz_norm (min_le_left _ _))
  · push Not at hne
    subst hne
    -- Approach `2/π` from the right inside `(a, b) \ {2/π}`
    let seq : ℕ → ℝ := fun k => 2 / Real.pi + (b - 2 / Real.pi) / ((k : ℝ) + 2)
    have hseq_lim : Tendsto seq atTop (nhds (2 / Real.pi)) := by
      have h0 : Tendsto (fun k : ℕ => (b - 2 / Real.pi) / ((k : ℝ) + 2)) atTop (nhds 0) := by
        have h1 := (tendsto_const_nhds (x := b - 2 / Real.pi)).mul
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        simp only [mul_zero] at h1
        refine h1.congr fun k => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h2 := (tendsto_const_nhds (x := 2 / Real.pi)).add h0
      simpa only [add_zero] using h2
    have hseq_eq : ∀ k : ℕ, perronEnvelope (salmonRate (seq k)) z = (Fs (seq k) z).re := by
      intro k
      have hk_pos : 0 < (b - 2 / Real.pi) / ((k : ℝ) + 2) :=
        div_pos (by linarith [hpi_mem.2]) (by positivity)
      have hk_le : (b - 2 / Real.pi) / ((k : ℝ) + 2) ≤ b - 2 / Real.pi :=
        div_le_self (by linarith [hpi_mem.2]) (by linarith)
      have hmem : seq k ∈ Icc a b := ⟨by dsimp only [seq]; linarith [hpi_mem.1],
        by dsimp only [seq]; linarith⟩
      have hne_k : seq k ≠ 2 / Real.pi := by dsimp only [seq]; linarith
      exact hEq (seq k) hmem hne_k z hz_re (lt_of_lt_of_le hz_norm (min_le_left _ _))
    have hlim_V : Tendsto (fun k => perronEnvelope (salmonRate (seq k)) z) atTop
        (nhds (perronEnvelope (salmonRate (2 / Real.pi)) z)) := by
      have hrate_cont : ContinuousAt salmonRate (2 / Real.pi) :=
        (salmonRate_hasDerivAt (lt_trans ha0 hpi_mem.1) (lt_trans hpi_mem.2 hb1)).continuousAt
      have hV_cont : Continuous (fun r : ℝ => perronEnvelope r z) := by
        rw [Metric.continuous_iff]
        intro r ε hε
        refine ⟨ε, hε, fun r' hr' => ?_⟩
        rw [Real.dist_eq] at hr' ⊢
        exact lt_of_le_of_lt (perronEnvelope_lipschitz r' r z) hr'
      exact ((hV_cont.continuousAt.comp hrate_cont).tendsto).comp hseq_lim
    have hlim_F : Tendsto (fun k => (Fs (seq k) z).re) atTop (nhds ((Fs (2 / Real.pi) z).re)) := by
      have hz' : ‖z‖ < min (1 / 2) (salmonC (2 / Real.pi) / 16) := by
        rw [hc_join]; exact lt_of_lt_of_le hz_norm (le_trans (min_le_right _ _) (by norm_num))
      have hF_cont := continuousAt_Fs_param (lt_trans ha0 hpi_mem.1) (lt_trans hpi_mem.2 hb1) hz'
      exact ((Complex.continuous_re.continuousAt.comp hF_cont).tendsto).comp hseq_lim
    exact tendsto_nhds_unique hlim_V (hlim_F.congr fun k => (hseq_eq k).symm)

/-! ### 2. Normalized Even Coefficients, Exponential Polynomial, and Fourier Inversion -/

/-- Normalized even coefficient `c_{n,i}` for any integer `i : ℤ`:
equals `ν_i g(t_i) / T(g)` when `0 ≤ i ≤ n` and `i` is even, and `0` otherwise. -/
noncomputable def evenNormCoeff (n : ℕ) (b : Fin n → ℝ) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i ≤ n ∧ Even i then
    binomWeight n i.toNat * dualPoly n b i.toNat / evenTotalVar n b
  else 0

/-- The entire exponential polynomial `H^{(n)}(z) = ∑_{i even} c_{n,i} e^{(n - 2i) z}`. -/
noncomputable def evenExpPoly (n : ℕ) (b : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1),
    if Even i then
      ((binomWeight n i * dualPoly n b i / evenTotalVar n b : ℝ) : ℂ) *
        Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z)
    else 0

lemma differentiable_evenExpPoly (n : ℕ) (b : Fin n → ℝ) :
    Differentiable ℂ (evenExpPoly n b) := by
  unfold evenExpPoly
  refine Differentiable.fun_sum fun i _ => ?_
  split_ifs
  · exact (differentiable_const _).mul (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))
  · exact differentiable_const 0

lemma evenExpPoly_eq_krawtchouk_sum (n : ℕ) (b : Fin n → ℝ) (z : ℂ) :
    evenExpPoly n b z =
      ((evenTotalVar n b : ℝ) : ℂ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          (symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j := by
  have h1 : evenExpPoly n b z =
      ((evenTotalVar n b : ℝ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((binomWeight n i : ℝ) : ℂ) *
            ((if Even i then dualPoly n b i else 0 : ℝ) : ℂ) *
            Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z) := by
    unfold evenExpPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [div_eq_mul_inv] <;> ring
  rw [h1]
  congr 1
  have h2 : ∀ i ∈ Finset.range (n + 1),
      ((if Even i then dualPoly n b i else 0 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (n + 1), (symDualCoeff n b j : ℂ) * (normKrawtchouk n j i : ℂ) := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have he := even_proj_dualPoly hi_le b
    exact_mod_cast he
  calc ∑ i ∈ Finset.range (n + 1),
          ((binomWeight n i : ℝ) : ℂ) * ((if Even i then dualPoly n b i else 0 : ℝ) : ℂ) *
            Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z)
      = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (symDualCoeff n b j : ℂ) *
            (((binomWeight n i : ℝ) : ℂ) * (normKrawtchouk n j i : ℂ) *
              Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h2 i hi, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ Finset.range (n + 1), (symDualCoeff n b j : ℂ) *
          ∑ i ∈ Finset.range (n + 1),
            ((binomWeight n i : ℝ) : ℂ) * (normKrawtchouk n j i : ℂ) *
              Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n + 1),
          (symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp := normKrawtchouk_exp_transform hj_le z
        have hsum_eq : (∑ i ∈ Finset.range (n + 1),
            ((binomWeight n i : ℝ) : ℂ) * (normKrawtchouk n j i : ℂ) *
              Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z)) =
            Complex.cosh z ^ (n - j) * Complex.sinh z ^ j := by
          simpa using hexp
        rw [hsum_eq]; ring

/-- **Step 1 Perron Obstacle Bound:** If `n ≥ 1`, `b ≥ 0`, and `g(1) < (1/2) exp(n r)`,
then `‖H^{(n)}(z)‖ ≤ exp(n V_r(z))` for all `z : ℂ`. -/
theorem norm_evenExpPoly_le_exp_perronEnvelope {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ}
    (hb : ∀ j, 0 ≤ b j) {r : ℝ} (hg1 : dualPoly n b 0 < (1 / 2 : ℝ) * Real.exp ((n : ℝ) * r)) :
    ∀ z : ℂ, ‖evenExpPoly n b z‖ ≤ Real.exp ((n : ℝ) * perronEnvelope r z) := by
  have hT_ge : (1 : ℝ) / 2 ≤ evenTotalVar n b := evenTotalVar_ge_half hb
  have hT_pos : 0 < evenTotalVar n b := by linarith
  refine entire_norm_le_exp_perronEnvelope (differentiable_evenExpPoly n b)
    (by exact_mod_cast hn) fun z => ?_
  unfold obstacle
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n), Real.exp_monotone.map_min]
  refine le_min ?_ ?_
  · -- Bound 1: `‖H^{(n)}(z)‖ ≤ exp(n * |z.re|)`
    unfold evenExpPoly
    calc ‖∑ i ∈ Finset.range (n + 1),
            if Even i then
              ((binomWeight n i * dualPoly n b i / evenTotalVar n b : ℝ) : ℂ) *
                Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z)
            else 0‖
        ≤ ∑ i ∈ Finset.range (n + 1),
            ‖if Even i then
              ((binomWeight n i * dualPoly n b i / evenTotalVar n b : ℝ) : ℂ) *
                Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z)
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            (if Even i then binomWeight n i * |dualPoly n b i| / evenTotalVar n b else 0) *
              Real.exp ((n : ℝ) * |z.re|) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
              abs_of_nonneg (binomWeight_nonneg n i), abs_of_pos hT_pos, Complex.norm_exp]
            have hre : ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * z).re = ((n : ℝ) - 2 * (i : ℝ)) * z.re := by simp
            rw [hre]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (div_nonneg (mul_nonneg (binomWeight_nonneg n i) (abs_nonneg _)) hT_pos.le)
            have habs : |(n : ℝ) - 2 * (i : ℝ)| ≤ (n : ℝ) := by
              rw [abs_le]
              have : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi_le
              constructor <;> linarith
            calc ((n : ℝ) - 2 * (i : ℝ)) * z.re ≤ |((n : ℝ) - 2 * (i : ℝ)) * z.re| := le_abs_self _
              _ = |(n : ℝ) - 2 * (i : ℝ)| * |z.re| := abs_mul _ _
              _ ≤ (n : ℝ) * |z.re| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          · simp
      _ = Real.exp ((n : ℝ) * |z.re|) := by
          rw [← Finset.sum_mul]
          have hsum : (∑ i ∈ Finset.range (n + 1),
              if Even i then binomWeight n i * |dualPoly n b i| / evenTotalVar n b else 0) = 1 := by
            have hdiv : (∑ i ∈ Finset.range (n + 1),
                if Even i then binomWeight n i * |dualPoly n b i| / evenTotalVar n b else 0) =
                (evenTotalVar n b) / (evenTotalVar n b) := by
              unfold evenTotalVar
              rw [Finset.sum_filter, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : Even i
              · rw [if_pos hi, if_pos hi]
              · rw [if_neg hi, if_neg hi, zero_div]
            rw [hdiv, div_self hT_pos.ne']
          rw [hsum, one_mul]
  · -- Bound 2: `‖H^{(n)}(z)‖ ≤ exp(n * (r + ln max(‖cosh z‖, ‖sinh z‖)))`
    rw [evenExpPoly_eq_krawtchouk_sum]
    set M : ℝ := max ‖Complex.cosh z‖ ‖Complex.sinh z‖
    have hM_pos : 0 < M := by
      have h1 : 1 ≤ ‖Complex.cosh z‖ ^ 2 + ‖Complex.sinh z‖ ^ 2 := by
        have hcs : Complex.cosh z ^ 2 - Complex.sinh z ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq z
        have h1' : (1 : ℝ) = ‖Complex.cosh z ^ 2 - Complex.sinh z ^ 2‖ := by rw [hcs, norm_one]
        calc (1 : ℝ) = ‖Complex.cosh z ^ 2 - Complex.sinh z ^ 2‖ := h1'
          _ ≤ ‖Complex.cosh z ^ 2‖ + ‖Complex.sinh z ^ 2‖ := norm_sub_le _ _
          _ = ‖Complex.cosh z‖ ^ 2 + ‖Complex.sinh z‖ ^ 2 := by rw [norm_pow, norm_pow]
      by_contra hM0
      push Not at hM0
      have h1' : ‖Complex.cosh z‖ ≤ 0 := le_trans (le_max_left _ _) hM0
      have h2' : ‖Complex.sinh z‖ ≤ 0 := le_trans (le_max_right _ _) hM0
      have hc0 : ‖Complex.cosh z‖ = 0 := le_antisymm h1' (norm_nonneg _)
      have hs0 : ‖Complex.sinh z‖ = 0 := le_antisymm h2' (norm_nonneg _)
      rw [hc0, hs0] at h1; norm_num at h1
    have hnorm_le : ‖((evenTotalVar n b : ℝ) : ℂ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          (symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j‖ ≤
        (dualPoly n b 0 / evenTotalVar n b) * M ^ n := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
      have hsum_le : ‖∑ j ∈ Finset.range (n + 1),
          (symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j‖ ≤
          dualPoly n b 0 * M ^ n := by
        calc ‖∑ j ∈ Finset.range (n + 1),
                (symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j‖
            ≤ ∑ j ∈ Finset.range (n + 1),
                ‖(symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (n + 1), symDualCoeff n b j * M ^ n := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (symDualCoeff_nonneg hb j), norm_pow, norm_pow]
              have hpow : ‖Complex.cosh z‖ ^ (n - j) * ‖Complex.sinh z‖ ^ j ≤ M ^ n := by
                calc ‖Complex.cosh z‖ ^ (n - j) * ‖Complex.sinh z‖ ^ j
                    ≤ M ^ (n - j) * M ^ j := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
                        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hM_pos.le _)
                  _ = M ^ ((n - j) + j) := (pow_add M (n - j) j).symm
                  _ = M ^ n := by rw [Nat.sub_add_cancel hj_le]
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hpow (symDualCoeff_nonneg hb j)
          _ = dualPoly n b 0 * M ^ n := by rw [← Finset.sum_mul, sum_symDualCoeff]
      calc (evenTotalVar n b)⁻¹ * ‖∑ j ∈ Finset.range (n + 1),
              (symDualCoeff n b j : ℂ) * Complex.cosh z ^ (n - j) * Complex.sinh z ^ j‖
          ≤ (evenTotalVar n b)⁻¹ * (dualPoly n b 0 * M ^ n) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (dualPoly n b 0 / evenTotalVar n b) * M ^ n := by ring
    have hratio : dualPoly n b 0 / evenTotalVar n b ≤ Real.exp ((n : ℝ) * r) := by
      rw [div_le_iff₀ hT_pos]
      have hg1_le : dualPoly n b 0 ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) * r) := hg1.le
      nlinarith [Real.exp_pos ((n : ℝ) * r)]
    have hexp_eq : Real.exp ((n : ℝ) * (r + Real.log M)) = Real.exp ((n : ℝ) * r) * M ^ n := by
      rw [mul_add, Real.exp_add, mul_comm (n : ℝ) (Real.log M), ← Real.rpow_def_of_pos hM_pos, Real.rpow_natCast]
    rw [hexp_eq]
    exact le_trans hnorm_le (mul_le_mul_of_nonneg_right hratio (pow_nonneg hM_pos.le n))

/-- Orthogonality of `y ↦ exp(4 i k y)` on `[-π/4, π/4]` for integers `k : ℤ`. -/
lemma integral_cexp_four_I_int (k : ℤ) :
    ∫ y in (-(Real.pi / 4))..(Real.pi / 4), Complex.exp (4 * (k : ℂ) * Complex.I * (y : ℂ)) =
      if k = 0 then ((Real.pi / 2 : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, ↓reduceIte, Complex.real_smul]
    push_cast; ring
  · rw [if_neg hk]
    let c : ℂ := 4 * (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk)) Complex.I_ne_zero
    have hderiv : ∀ y ∈ uIcc (-(Real.pi / 4)) (Real.pi / 4),
        HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c) (Complex.exp (c * (y : ℂ))) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ))) (Complex.exp (c * (y : ℂ)) * c) y := by
        have hin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c y := by
          have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
            simpa using (hasDerivAt_id y).ofReal_comp
          simpa using h0.const_mul c
        exact HasDerivAt.cexp hin
      refine (h1.div_const c).congr_deriv ?_
      field_simp [hc]
    have hint : IntervalIntegrable (fun y : ℝ => Complex.exp (c * (y : ℂ))) volume (-(Real.pi / 4)) (Real.pi / 4) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have htop : c * ((Real.pi / 4 : ℝ) : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; ring
    have hbot : c * ((-(Real.pi / 4) : ℝ) : ℂ) = (-(k : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [htop, hbot, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Int.cast_neg,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hneg_pow : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [hneg_pow, sub_self]

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ y in a..b, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y in a..b, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have hadd := intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s))
      (IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_apply] at hadd
    exact hadd.trans (by rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)])

/-- **Fourier Inversion for `c_{n, i₀}` on `[-π/4, π/4]`:**
For every even integer `i₀ : ℤ` and every `x : ℝ`,
`c_{n, i₀} = (2 / π) ∫_{-π/4}^{π/4} H^{(n)}(x + i y) e^{-(n - 2 i₀)(x + i y)} dy`. -/
theorem evenNormCoeff_fourier_inversion (n : ℕ) (b : Fin n → ℝ) (i₀ : ℤ) (hi₀ : Even i₀) (x : ℝ) :
    (evenNormCoeff n b i₀ : ℂ) =
      ((2 / Real.pi : ℝ) : ℂ) *
        ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
          evenExpPoly n b ((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp (-(((n : ℂ) - 2 * (i₀ : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  unfold evenExpPoly
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ((2 / Real.pi : ℝ) : ℂ) *
          ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
            (if Even i then
              ((binomWeight n i * dualPoly n b i / evenTotalVar n b : ℝ) : ℂ) *
                Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))
            else 0) * Complex.exp (-(((n : ℂ) - 2 * (i₀ : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))) =
          if (i : ℤ) = i₀ ∧ Even i then
            ((binomWeight n i * dualPoly n b i / evenTotalVar n b : ℝ) : ℂ)
          else 0 := by
      intro i _
      by_cases hi : Even i
      · simp_rw [if_pos hi]
        have ⟨m, hm⟩ := hi
        have ⟨m₀, hm₀⟩ := hi₀
        let k : ℤ := m₀ - (m : ℤ)
        have hdiff : ∀ y : ℝ,
            Complex.exp ((((n : ℝ) - 2 * (i : ℝ) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
              Complex.exp (-(((n : ℂ) - 2 * (i₀ : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))) =
            Complex.exp (4 * (k : ℂ) * (x : ℂ)) * Complex.exp (4 * (k : ℂ) * Complex.I * (y : ℂ)) := by
          intro y
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have hi_eq : (i : ℂ) = 2 * (m : ℂ) := by rw [hm]; push_cast; ring
          have hi₀_eq : (i₀ : ℂ) = 2 * (m₀ : ℂ) := by rw [hm₀]; push_cast; ring
          dsimp only [k]; push_cast; rw [hi_eq, hi₀_eq]; ring
        simp_rw [mul_assoc, hdiff]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cexp_four_I_int k]
        by_cases hk : k = 0
        · have heq : (i : ℤ) = i₀ := by dsimp only [k] at hk; omega
          rw [if_pos hk, if_pos ⟨heq, hi⟩, hk]
          simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
          push_cast; field_simp [Real.pi_pos.ne']
        · have hne : ¬((i : ℤ) = i₀ ∧ Even i) := by
            rintro ⟨heq, _⟩; apply hk; dsimp only [k]; omega
          rw [if_neg hk, if_neg hne]; simp
      · simp_rw [if_neg hi]; rw [if_neg (fun h => hi h.2)]; simp
    rw [Finset.sum_congr rfl hterm]
    unfold evenNormCoeff
    by_cases hmem : 0 ≤ i₀ ∧ i₀ ≤ n ∧ Even i₀
    · rw [dif_pos hmem]
      have htoNat_lt : i₀.toNat ∈ Finset.range (n + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single i₀.toNat]
      · have heq : (i₀.toNat : ℤ) = i₀ := Int.toNat_of_nonneg hmem.1
        have hev : Even i₀.toNat := by
          obtain ⟨m₀, hm₀⟩ := hmem.2.2
          refine ⟨m₀.toNat, ?_⟩; omega
        rw [if_pos ⟨heq, hev⟩]
      · intro i _ hne
        rw [if_neg (fun h => hne (by omega))]
      · intro hnot; exact absurd htoNat_lt hnot
    · rw [dif_neg hmem]
      refine (Finset.sum_eq_zero fun i hi => ?_).symm
      rw [if_neg]
      rintro ⟨heq, _⟩
      apply hmem
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact ⟨by omega, by omega, hi₀⟩
  · intro i _
    split_ifs
    · exact ((continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul
        (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
    · exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _

/-- **Fourier Inversion for First Difference `c_{n, i₀} - c_{n, i₀ + 2}` on `[-π/4, π/4]`:** -/
theorem evenNormCoeff_diff_fourier_inversion (n : ℕ) (b : Fin n → ℝ) (i₀ : ℤ) (hi₀ : Even i₀) (x : ℝ) :
    ((evenNormCoeff n b i₀ - evenNormCoeff n b (i₀ + 2) : ℝ) : ℂ) =
      ((2 / Real.pi : ℝ) : ℂ) *
        ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
          evenExpPoly n b ((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp (-(((n : ℂ) - 2 * (i₀ : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))) *
            (1 - Complex.exp (4 * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  have hi₂ : Even (i₀ + 2) := hi₀.add (even_two)
  rw [Complex.ofReal_sub, evenNormCoeff_fourier_inversion n b i₀ hi₀ x,
    evenNormCoeff_fourier_inversion n b (i₀ + 2) hi₂ x, ← mul_sub]
  congr 1
  have hint1 : IntervalIntegrable (fun y : ℝ =>
      evenExpPoly n b ((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((n : ℂ) - 2 * (i₀ : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))))
      volume (-(Real.pi / 4)) (Real.pi / 4) :=
    (((differentiable_evenExpPoly n b).continuous.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ =>
      evenExpPoly n b ((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((n : ℂ) - 2 * ((i₀ + 2 : ℤ) : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))))
      volume (-(Real.pi / 4)) (Real.pi / 4) :=
    (((differentiable_evenExpPoly n b).continuous.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hexp : Complex.exp (-(((n : ℂ) - 2 * ((i₀ + 2 : ℤ) : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))) =
      Complex.exp (-(((n : ℂ) - 2 * (i₀ : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.exp (4 * ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-! ### 3. Local Cubic Bound & Strip Monotonicity Helper (Shared by Lemma 2 and Prop. 2) -/

/-- Uniform local quadratic/Gaussian bound on `V_{r(s')}(x + iy) - s x` for `s'` near `s ∈ (0, 1)`. -/
theorem perronEnvelope_local_cubic_bound (hHyp : SalmonLocalPotentialHyp)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ δ_s > 0, ∃ ε > 0, ε < Real.pi / 4 ∧
      ∃ C_R > 0,
      ∀ s' : ℝ, |s' - s| ≤ δ_s →
        (∀ x y : ℝ, 0 < x → x ≤ ε → |y| ≤ ε →
          perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) =
            s' * x + cubicCurvature s' * (x ^ 3 - 3 * x * y ^ 2) +
              (Fs s' ((x : ℂ) + (y : ℂ) * Complex.I) -
                (s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
                (cubicCurvature s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re ∧
          |(Fs s' ((x : ℂ) + (y : ℂ) * Complex.I) -
                (s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
                (cubicCurvature s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re| ≤
            C_R * x * (x ^ 2 + y ^ 2) ^ 2) ∧
        (∀ x y : ℝ, 0 < x → x ≤ ε → |y| ≤ ε →
          perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) - s * x ≤
            (s' - s) * x + 2 * cubicCurvature s * x ^ 3 - 2 * cubicCurvature s * x * y ^ 2) ∧
        (∀ x y : ℝ, 0 < x → x ≤ ε → ε ≤ |y| → |y| ≤ Real.pi / 4 →
          perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) - s * x ≤
            (s' - s) * x + 2 * cubicCurvature s * x ^ 3 - 2 * cubicCurvature s * x * ε ^ 2) := by
  let s_min : ℝ := s / 2
  let s_max : ℝ := (1 + s) / 2
  have hsmin : 0 < s_min := by dsimp only [s_min]; linarith
  have hsmax : s_max < 1 := by dsimp only [s_max]; linarith
  have hle : s_min ≤ s_max := by dsimp only [s_min, s_max]; linarith
  obtain ⟨ρ₁, hρ₁, hVeq⟩ := salmonLocalPotential_full hHyp hsmin hsmax hle
  obtain ⟨ρ₂, hρ₂, C_R, hCR, hFrem⟩ := Fs_uniform_cubic_remainder hsmin hsmax hle
  -- Continuity of `cubicCurvature` at `s`:
  -- Wait: we only need `(3/4) * a(s) ≤ a(s') ≤ (5/4) * a(s)` for `|s' - s| ≤ δ_s`!
  -- Let's prove `ContinuousAt cubicCurvature s` or get `δ_s` from `Fs_uniform_cubic_remainder`!
  -- Actually `cubicCurvature` is continuous on `(0, 1)`: let's prove `|(a(s') - a(s))| ≤ a(s)/4` directly
  -- from `FsDeriv_uniform_quartic_remainder` + `continuousAt_Fs_param`!
  have ha_pos : 0 < cubicCurvature s := cubicCurvature_pos hs0 hs1
  have hcont_a : ContinuousAt cubicCurvature s := by
    -- Pick a tiny real `x₀ > 0` with `x₀ ≤ min (ρ₂/2) (min (1/2) (salmonC s / 32))`:
    -- Wait: `cubicCurvature` is literally defined by `kPlus`/`kMinus` which are continuous on `(0,1)`!
    -- Even simpler: for any `ε_a > 0`, pick `x₀ > 0` small enough that `C_R * x₀^2 < ε_a / 4`,
    -- then `(Fs s' x₀ - s' x₀) / x₀^3` is within `C_R x₀^2` of `a(s')` AND continuous in `s'` at `s`!
    rw [Metric.continuousAt_iff]
    intro εa hεa
    let ρ₃ : ℝ := min (ρ₂ / 2) (min (1 / 2) (salmonC s / 16) / 2)
    have hρ₃ : 0 < ρ₃ := lt_min (by positivity) (by have := salmonC_pos hs0 hs1; positivity)
    let x₀ : ℝ := min ρ₃ (Real.sqrt (εa / (4 * C_R)))
    have hx₀ : 0 < x₀ := lt_min hρ₃ (Real.sqrt_pos.mpr (by positivity))
    have hx₀_rem : C_R * x₀ ^ 2 ≤ εa / 4 := by
      have h1 : x₀ ≤ Real.sqrt (εa / (4 * C_R)) := min_le_right _ _
      have h2 : x₀ ^ 2 ≤ εa / (4 * C_R) := by
        calc x₀ ^ 2 ≤ (Real.sqrt (εa / (4 * C_R))) ^ 2 := sq_le_sq' (by linarith) h1
          _ = εa / (4 * C_R) := Real.sq_sqrt (by positivity)
      have := mul_le_mul_of_nonneg_left h2 hCR.le
      field_simp [hCR.ne'] at this ⊢; linarith
    have hx₀_norm : ‖(x₀ : ℂ)‖ < min (1 / 2) (salmonC s / 16) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _))
        (half_lt_self (lt_min (by norm_num) (by have := salmonC_pos hs0 hs1; positivity)))
    have hcont_g : ContinuousAt (fun s' : ℝ => ((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3) s :=
      (((Complex.continuous_re.continuousAt.comp (continuousAt_Fs_param hs0 hs1 hx₀_norm)).sub
        (continuousAt_id.mul continuousAt_const)).div_const _)
    obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont_g (εa / 4) (by positivity)
    let δ : ℝ := min δ₁ (min (s / 2) ((1 - s) / 2))
    refine ⟨δ, lt_min hδ₁ (lt_min (by linarith) (by linarith)), fun s' hs' => ?_⟩
    rw [Real.dist_eq] at hs' ⊢
    have hs'_mem : s' ∈ Icc s_min s_max := by
      have := abs_lt.mp (lt_of_lt_of_le hs' (min_le_right _ _))
      dsimp only [s_min, s_max]
      constructor <;> linarith [min_le_left (s / 2) ((1 - s) / 2), min_le_right (s / 2) ((1 - s) / 2)]
    have hs_mem : s ∈ Icc s_min s_max := ⟨by dsimp only [s_min]; linarith, by dsimp only [s_max]; linarith⟩
    have hrem_eval : ∀ t ∈ Icc s_min s_max,
        |((Fs t (x₀ : ℂ)).re - t * x₀) / x₀ ^ 3 - cubicCurvature t| ≤ C_R * x₀ ^ 2 := by
      intro t ht
      have hr := (hFrem t ht).2 x₀ 0 hx₀.le (le_trans (min_le_left _ _) (min_le_left _ _)) (by rw [abs_zero]; positivity)
      simp only [Complex.ofReal_zero, zero_mul, add_zero, sq, mul_zero] at hr
      have hsub : (Fs t (x₀ : ℂ) - (t : ℂ) * (x₀ : ℂ) - (cubicCurvature t : ℂ) * (x₀ : ℂ) ^ 3).re =
          (Fs t (x₀ : ℂ)).re - t * x₀ - cubicCurvature t * x₀ ^ 3 := by
        have h3 : ((x₀ : ℂ) ^ 3).re = x₀ ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        simp [h3]
      rw [hsub] at hr
      have hx3pos : 0 < x₀ ^ 3 := pow_pos hx₀ 3
      have hdiv : |((Fs t (x₀ : ℂ)).re - t * x₀) / x₀ ^ 3 - cubicCurvature t| =
          |(Fs t (x₀ : ℂ)).re - t * x₀ - cubicCurvature t * x₀ ^ 3| / x₀ ^ 3 := by
        rw [← abs_of_pos hx3pos, ← abs_div, abs_of_pos hx3pos]
        congr 1; field_simp [hx3pos.ne']
      rw [hdiv, div_le_iff₀ hx3pos]
      calc |(Fs t (x₀ : ℂ)).re - t * x₀ - cubicCurvature t * x₀ ^ 3|
          ≤ C_R * x₀ * (x₀ * x₀ * (x₀ * x₀)) := hr
        _ = C_R * x₀ ^ 2 * x₀ ^ 3 := by ring
    have hg_close : |((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3 - ((Fs s (x₀ : ℂ)).re - s * x₀) / x₀ ^ 3| < εa / 4 := by
      simpa [Real.dist_eq] using hclose (lt_of_lt_of_le hs' (min_le_left _ _))
    have h1 := hrem_eval s' hs'_mem
    have h2 := hrem_eval s hs_mem
    have htri1 := abs_sub_le (cubicCurvature s') (((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3) (cubicCurvature s)
    have htri2 := abs_sub_le (((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3) (((Fs s (x₀ : ℂ)).re - s * x₀) / x₀ ^ 3) (cubicCurvature s)
    rw [abs_sub_comm (cubicCurvature s') (((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3)] at htri1
    linarith
  obtain ⟨δ₁, hδ₁, ha_close⟩ := Metric.continuousAt_iff.mp hcont_a (cubicCurvature s / 4) (by positivity)
  let δ_s : ℝ := min (δ₁ / 2) (min (s / 2) ((1 - s) / 2))
  have hδ_s : 0 < δ_s := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  -- Choose `ε` small enough that `ε < π/4`, `ε < ρ₁ / 2`, `ε ≤ ρ₂ / 2`, and `4 C_R ε^2 ≤ a(s) / 2`!
  let ε : ℝ := min (Real.pi / 8) (min (ρ₁ / 3) (min (ρ₂ / 2) (Real.sqrt (cubicCurvature s / (8 * C_R)))))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (Real.sqrt_pos.mpr (by positivity))))
  have hε_pi : ε < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  refine ⟨δ_s, hδ_s, ε, hε, hε_pi, C_R, hCR, fun s' hs' => ?_⟩
  have hs'_mem : s' ∈ Icc s_min s_max := by
    have := abs_le.mp (le_trans hs' (min_le_right _ _))
    dsimp only [s_min, s_max]
    constructor <;> linarith [min_le_left (s / 2) ((1 - s) / 2), min_le_right (s / 2) ((1 - s) / 2)]
  have ha'_close : |cubicCurvature s' - cubicCurvature s| < cubicCurvature s / 4 := by
    have hlt : dist s' s < δ₁ := by
      rw [Real.dist_eq]; linarith [le_trans hs' (min_le_left _ _)]
    simpa [Real.dist_eq] using ha_close hlt
  have ha'_lo : (3 / 4 : ℝ) * cubicCurvature s ≤ cubicCurvature s' := by linarith [(abs_lt.mp ha'_close).1]
  have ha'_hi : cubicCurvature s' ≤ (5 / 4 : ℝ) * cubicCurvature s := by linarith [(abs_lt.mp ha'_close).2]
  have hε_sq : 4 * C_R * ε ^ 2 ≤ cubicCurvature s / 2 := by
    have h1 : ε ≤ Real.sqrt (cubicCurvature s / (8 * C_R)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : ε ^ 2 ≤ cubicCurvature s / (8 * C_R) := by
      calc ε ^ 2 ≤ (Real.sqrt (cubicCurvature s / (8 * C_R))) ^ 2 := sq_le_sq' (by linarith) h1
        _ = cubicCurvature s / (8 * C_R) := Real.sq_sqrt (by positivity)
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C_R by positivity)
    field_simp [hCR.ne'] at this ⊢; linarith
  have hpart1 : ∀ x y : ℝ, 0 < x → x ≤ ε → |y| ≤ ε →
      perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) =
        s' * x + cubicCurvature s' * (x ^ 3 - 3 * x * y ^ 2) +
          (Fs s' ((x : ℂ) + (y : ℂ) * Complex.I) -
            (s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
            (cubicCurvature s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re ∧
      |(Fs s' ((x : ℂ) + (y : ℂ) * Complex.I) -
            (s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
            (cubicCurvature s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re| ≤
        C_R * x * (x ^ 2 + y ^ 2) ^ 2 := by
    intro x y hx0 hxε hyε
    have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ < ρ₁ := by
      have hε1 : ε ≤ ρ₁ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hlt : x ^ 2 + y ^ 2 < ρ₁ ^ 2 := by
        have hx2 : x ^ 2 ≤ ε ^ 2 := by nlinarith
        have hy2 : y ^ 2 ≤ ε ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
        nlinarith
      nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
    have hV := hVeq s' hs'_mem ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa) hnorm
    have hrem := (hFrem s' hs'_mem).2 x y hx0.le
      (le_trans hxε (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      (le_trans hyε (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    refine ⟨?_, hrem⟩
    rw [hV]
    have hcube : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re = x ^ 3 - 3 * x * y ^ 2 := by
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have h : ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3 =
          ((x ^ 3 - 3 * x * y ^ 2 : ℝ) : ℂ) + ((3 * x ^ 2 * y - y ^ 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination (3 * (x : ℂ) * (y : ℂ) ^ 2) * Complex.I_sq + ((y : ℂ) ^ 3) * hI3
      rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hre_split : (Fs s' ((x : ℂ) + (y : ℂ) * Complex.I) -
          (s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
          (cubicCurvature s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re =
        (Fs s' ((x : ℂ) + (y : ℂ) * Complex.I)).re - s' * x - cubicCurvature s' * (x ^ 3 - 3 * x * y ^ 2) := by
      simp [hcube]
    linarith
  have hpart2 : ∀ x y : ℝ, 0 < x → x ≤ ε → |y| ≤ ε →
      perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) - s * x ≤
        (s' - s) * x + 2 * cubicCurvature s * x ^ 3 - 2 * cubicCurvature s * x * y ^ 2 := by
    intro x y hx0 hxε hyε
    obtain ⟨hV, hrem⟩ := hpart1 x y hx0 hxε hyε
    rw [hV]
    have hRle : (Fs s' ((x : ℂ) + (y : ℂ) * Complex.I) -
          (s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
          (cubicCurvature s' : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re ≤
        C_R * x * (x ^ 2 + y ^ 2) ^ 2 := (abs_le.mp hrem).2
    have hxy : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * ε ^ 2 * (x ^ 2 + y ^ 2) := by
      have hx2 : x ^ 2 ≤ ε ^ 2 := by nlinarith
      have hy2 : y ^ 2 ≤ ε ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      nlinarith
    have hCR_bd : C_R * x * (x ^ 2 + y ^ 2) ^ 2 ≤ (cubicCurvature s / 4) * x * (x ^ 2 + y ^ 2) := by
      have h1 : C_R * x * (x ^ 2 + y ^ 2) ^ 2 ≤ C_R * x * (2 * ε ^ 2 * (x ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hxy (by positivity)
      have h2 : C_R * (2 * ε ^ 2) ≤ cubicCurvature s / 4 := by linarith
      have h3 : (C_R * (2 * ε ^ 2)) * (x * (x ^ 2 + y ^ 2)) ≤ (cubicCurvature s / 4) * (x * (x ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have hx3 : cubicCurvature s' * x ^ 3 ≤ (5 / 4 : ℝ) * cubicCurvature s * x ^ 3 :=
      mul_le_mul_of_nonneg_right ha'_hi (pow_nonneg hx0.le 3)
    have hxy2 : (3 / 4 : ℝ) * cubicCurvature s * (3 * x * y ^ 2) ≤ cubicCurvature s' * (3 * x * y ^ 2) :=
      mul_le_mul_of_nonneg_right ha'_lo (by positivity)
    have hx3_nn : 0 ≤ cubicCurvature s * x ^ 3 := mul_nonneg ha_pos.le (pow_nonneg hx0.le 3)
    have hxy2_nn : 0 ≤ cubicCurvature s * x * y ^ 2 := mul_nonneg (mul_nonneg ha_pos.le hx0.le) (sq_nonneg y)
    linarith
  refine ⟨hpart1, hpart2, fun x y hx0 hxε hy_ge hy_le => ?_⟩
  -- Apply unconditional strip monotonicity `perronEnvelope_strip_monotonicity`!
  have hmono := (perronEnvelope_strip_monotonicity (salmonRate s') x).2.2
  have heven := (perronEnvelope_strip_monotonicity (salmonRate s') x).1
  have hV_le : perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) ≤
      perronEnvelope (salmonRate s') ((x : ℂ) + (ε : ℂ) * Complex.I) := by
    have hVabs : perronEnvelope (salmonRate s') ((x : ℂ) + (y : ℂ) * Complex.I) =
        perronEnvelope (salmonRate s') ((x : ℂ) + ((|y| : ℝ) : ℂ) * Complex.I) := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_neg hy0, heven y]
    rw [hVabs]
    exact hmono ⟨hε.le, hε_pi.le⟩ ⟨by linarith, hy_le⟩ hy_ge
  have h2 := hpart2 x ε hx0 hxε (by rw [abs_of_pos hε])
  linarith

/-! ### 4. Proposition 2 (`prop:fixedline`): Fixed-Line Benchmark -/

/-- The fixed-line second-order constant `C_line(s) = r'(s) (2 a(s))^{1/3} ln √(3π / (2e))`. -/
noncomputable def fixedLineConst (s : ℝ) : ℝ :=
  salmonRateDeriv s * (2 * cubicCurvature s) ^ (1 / 3 : ℝ) *
    Real.log (Real.sqrt (3 * Real.pi / (2 * Real.exp 1)))

set_option maxHeartbeats 1600000 in
/-- **Proposition 2 (`prop:fixedline`, Fixed-Line Benchmark):**
Assume Hypothesis 1 (`SalmonLocalPotentialHyp`). For every `δ ∈ (0, 1/2)` with `s = 1 - 2δ`
and every `κ < C_line(s)`, for all sufficiently large `n`,
`(ln LP(n, ⌈δ n⌉) - n r(s)) / n^{1/3} ≥ κ`. -/
theorem fixed_line_benchmark (hHyp : SalmonLocalPotentialHyp)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {κ : ℝ} (hκ : κ < fixedLineConst (1 - 2 * δ)) :
    ∀ᶠ n : ℕ in atTop,
      κ ≤ (Real.log (delsarteLP n ⌈δ * (n : ℝ)⌉₊) - (n : ℝ) * salmonRate (1 - 2 * δ)) /
            ((n : ℝ) ^ (1 / 3 : ℝ)) := by
  set s : ℝ := 1 - 2 * δ
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have ha : 0 < cubicCurvature s := cubicCurvature_pos hs0 hs1
  have hr' : 0 < salmonRateDeriv s := salmonRateDeriv_pos hs0 hs1
  have hlog_pos : 0 < Real.log (Real.sqrt (3 * Real.pi / (2 * Real.exp 1))) := by
    apply Real.log_pos
    rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
    have hpi := Real.pi_gt_three
    have he := Real.exp_one_lt_d9
    linarith
  have hC_pos : 0 < fixedLineConst s := by
    unfold fixedLineConst; positivity
  -- Pick `h > 0` with `h < (2 a(s))^{1/3} ln √(3π / (2e))` and `h * r'(s) > κ`:
  let h_max : ℝ := (2 * cubicCurvature s) ^ (1 / 3 : ℝ) *
    Real.log (Real.sqrt (3 * Real.pi / (2 * Real.exp 1)))
  have hh_max : 0 < h_max := by dsimp only [h_max]; positivity
  let h : ℝ := max (h_max / 2) ((max κ 0 / salmonRateDeriv s + h_max) / 2)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hh_lt : h < h_max := by
    have hκ' : max κ 0 / salmonRateDeriv s < h_max := by
      rw [div_lt_iff₀ hr']
      exact max_lt (by simpa [fixedLineConst, h_max, mul_assoc, mul_comm] using hκ) (by positivity)
    exact max_lt (by linarith) (by linarith)
  have hhr'_gt : κ < h * salmonRateDeriv s := by
    have h1 : (max κ 0 / salmonRateDeriv s + h_max) / 2 ≤ h := le_max_right _ _
    have h2 : max κ 0 / salmonRateDeriv s < (max κ 0 / salmonRateDeriv s + h_max) / 2 := by
      have hκ' : max κ 0 / salmonRateDeriv s < h_max := by
        rw [div_lt_iff₀ hr']
        exact max_lt (by simpa [fixedLineConst, h_max, mul_assoc, mul_comm] using hκ) (by positivity)
      linarith
    have h3 : max κ 0 / salmonRateDeriv s < h := lt_of_lt_of_le h2 h1
    have h4 : max κ 0 < h * salmonRateDeriv s := (div_lt_iff₀ hr').mp h3
    exact lt_of_le_of_lt (le_max_left κ 0) h4
  -- Optimal vertical line `λ = (2 a(s))^{-1/3}`:
  let lam : ℝ := (2 * cubicCurvature s) ^ (-(1 / 3 : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
  have hlam3 : 2 * cubicCurvature s * lam ^ 3 = 1 := by
    dsimp only [lam]
    have h3 : ((2 * cubicCurvature s) ^ (-(1 / 3 : ℝ))) ^ 3 = (2 * cubicCurvature s)⁻¹ := by
      rw [← Real.rpow_natCast ((2 * cubicCurvature s) ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul (by positivity)]
      rw [show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h3]
    exact mul_inv_cancel₀ (show (2 * cubicCurvature s : ℝ) ≠ 0 by positivity)
  have ha_lam3 : cubicCurvature s * lam ^ 3 = 1 / 2 := by linarith
  -- Evaluate the limiting Gaussian bound `B_lim = exp(h * lam + 1/2) / (2 * √(3π/2)) < 1/2`:
  let B_lim : ℝ := Real.exp (h * lam + cubicCurvature s * lam ^ 3) /
    (2 * Real.sqrt (3 * Real.pi * cubicCurvature s * lam ^ 3))
  have hBlim_lt : B_lim < 1 / 2 := by
    dsimp only [B_lim]
    have hsq : 3 * Real.pi * cubicCurvature s * lam ^ 3 = 3 * Real.pi / 2 := by
      calc 3 * Real.pi * cubicCurvature s * lam ^ 3 = 3 * Real.pi * (cubicCurvature s * lam ^ 3) := by ring
        _ = 3 * Real.pi * (1 / 2) := by rw [ha_lam3]
        _ = 3 * Real.pi / 2 := by ring
    rw [ha_lam3, hsq]
    have hden_pos : 0 < 2 * Real.sqrt (3 * Real.pi / 2) := by positivity
    rw [div_lt_div_iff₀ hden_pos two_pos]
    have hhl : h * lam < Real.log (Real.sqrt (3 * Real.pi / (2 * Real.exp 1))) := by
      have h1 : h * lam < h_max * lam := mul_lt_mul_of_pos_right hh_lt hlam
      have h2 : h_max * lam = Real.log (Real.sqrt (3 * Real.pi / (2 * Real.exp 1))) := by
        dsimp only [h_max, lam]
        have : (2 * cubicCurvature s) ^ (1 / 3 : ℝ) * (2 * cubicCurvature s) ^ (-(1 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        linear_combination Real.log (Real.sqrt (3 * Real.pi / (2 * Real.exp 1))) * this
      linarith
    have hexp_lt : Real.exp (h * lam + 1 / 2) < Real.sqrt (3 * Real.pi / 2) := by
      have h1 : Real.exp (h * lam) < Real.sqrt (3 * Real.pi / (2 * Real.exp 1)) :=
        (Real.lt_log_iff_exp_lt (Real.sqrt_pos.mpr (by positivity))).mp hhl
      have h2 : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
      rw [Real.exp_add, h2]
      calc Real.exp (h * lam) * Real.sqrt (Real.exp 1)
          < Real.sqrt (3 * Real.pi / (2 * Real.exp 1)) * Real.sqrt (Real.exp 1) :=
            mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr (Real.exp_pos 1))
        _ = Real.sqrt (3 * Real.pi / (2 * Real.exp 1) * Real.exp 1) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (3 * Real.pi / 2) := by
            congr 1; field_simp [(Real.exp_pos 1).ne']
    linarith
  let η : ℝ := (1 / 2 - B_lim) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  -- Obtain the local cubic bound around `s`:
  obtain ⟨δ_s, hδ_s, ε, hε, hε_pi, C_R, hCR, hloc⟩ := perronEnvelope_local_cubic_bound hHyp hs0 hs1
  -- Key analytic limit: for `x_n = lam * n^{-1/3}` and `s_n = s + h * n^{-2/3}`,
  -- `(2 / π) / (1 - e^{-4 x_n}) * ∫_{-π/4}^{π/4} exp(n (V_{r(s_n)}(x_n + iy) - s x_n)) dy → B_lim`!
  -- Actually we only need an upper bound `≤ B_lim + η` for all large `n`!
  have hI_ev : ∀ᶠ n : ℕ in atTop,
      let x_n : ℝ := lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))
      let s_n : ℝ := s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))
      (1 ≤ n) ∧ (1 ≤ ⌈δ * (n : ℝ)⌉₊) ∧ (|s_n - s| ≤ δ_s) ∧ (x_n ≤ ε) ∧
      ((2 / Real.pi) / (1 - Real.exp (-4 * x_n)) *
        ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
          Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) ≤
        B_lim + η) ∧
      (κ ≤ (Real.log ((1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate s_n)) - (n : ℝ) * salmonRate s) /
            ((n : ℝ) ^ (1 / 3 : ℝ))) := by
    have h_n13 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    have h_n23 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (-(2 / 3 : ℝ)))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have hev_d1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌈δ * (n : ℝ)⌉₊ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Nat.ceil_pos.mpr (mul_pos hδ0 (Nat.cast_pos.mpr hn))
    have hev_sn : ∀ᶠ n : ℕ in atTop, |s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ))) - s| ≤ δ_s := by
      have hlim : Tendsto (fun n : ℕ => h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul h_n23
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hδ_s)] with n hn
      simp only [add_sub_cancel_left]
      exact (le_of_lt (by simpa [Real.dist_eq] using hn))
    have hev_xn : ∀ᶠ n : ℕ in atTop, lam * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ≤ ε := by
      have hlim : Tendsto (fun n : ℕ => lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul h_n13
      filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
      exact le_of_lt hn
    -- Rate derivative limit: `(ln((1/2) exp(n r(s_n))) - n r(s)) / n^{1/3} → h * r'(s) > κ`:
    have hev_rate : ∀ᶠ n : ℕ in atTop,
        κ ≤ (Real.log ((1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate (s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))))) -
              (n : ℝ) * salmonRate s) / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
      have hslope : Tendsto (fun t : ℝ => (salmonRate (s + t) - salmonRate s) / t)
          (nhdsWithin 0 (Ioi 0)) (nhds (salmonRateDeriv s)) := by
        have hd := (salmonRate_hasDerivAt hs0 hs1).tendsto_slope_zero_right
        simpa [smul_eq_mul, inv_mul_eq_div] using hd
      have hmap : Tendsto (fun n : ℕ => h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))) atTop (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using tendsto_const_nhds.mul h_n23) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact mul_pos hh_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
      have hlim1 : Tendsto (fun n : ℕ =>
          h * ((salmonRate (s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))) - salmonRate s) /
            (h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))))) atTop (nhds (h * salmonRateDeriv s)) :=
        tendsto_const_nhds.mul (hslope.comp hmap)
      have hlim2 : Tendsto (fun n : ℕ => Real.log (1 / 2 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
        have h : (fun n : ℕ => Real.log (1 / 2 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) =
            fun n : ℕ => Real.log (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) := by
          funext n; rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
        rw [h]
        have hm := (tendsto_const_nhds (x := Real.log (1 / 2 : ℝ))).mul h_n13
        simpa only [mul_zero] using hm
      have hlim_all : Tendsto (fun n : ℕ =>
          (Real.log ((1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate (s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))))) -
            (n : ℝ) * salmonRate s) / ((n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds (h * salmonRateDeriv s)) := by
        have hsum : Tendsto (fun n : ℕ =>
            h * ((salmonRate (s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))) - salmonRate s) /
              (h * ((n : ℝ) ^ (-(2 / 3 : ℝ))))) +
            Real.log (1 / 2 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds (h * salmonRateDeriv s)) := by
          simpa only [add_zero] using hlim1.add hlim2
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hn0]; norm_num
        have hpow2 : (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ := by
          rw [Real.rpow_neg hn0.le, inv_inv, div_eq_iff (Real.rpow_pos_of_pos hn0 _).ne',
            ← Real.rpow_add hn0]; norm_num
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hn0 _).ne']
        have hpow3 : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + -(2 / 3 : ℝ)) := (Real.rpow_add hn0 _ _).symm
            _ = (n : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        linear_combination (salmonRate (s + h * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) * hpow3.symm
      filter_upwards [hlim_all.eventually (Ioi_mem_nhds hhr'_gt)] with n hn
      exact hn.le
    -- Upper bound on the fixed-line integral:
    -- Split `[-π/4, π/4]` into `|y| ≤ ε` (bounded by the Gaussian integral) and `ε ≤ |y| ≤ π/4` (exponentially small)!
    -- Actually, we need the EXACT leading coefficient `3 a(s)` (not `2 a(s)`) in the Gaussian integral `exp(-3 a(s) lam v^2)`!
    -- Wait: on `|y| ≤ ε_1`, for ANY `θ ∈ (0, 1)` close to `1`, `a(s_n)(x^3 - 3 x y^2) + R ≤ (a(s) + θ') x^3 - 3 θ a(s) x y^2`!
    -- Let's choose `θ < 1` close enough to `1` that `exp(h lam + (1/2) / θ) / (2 √(3 π θ (1/2))) < B_lim + η / 2`!
    have hev_int : ∀ᶠ n : ℕ in atTop,
        let x_n : ℝ := lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))
        let s_n : ℝ := s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))
        (2 / Real.pi) / (1 - Real.exp (-4 * x_n)) *
          ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
            Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) ≤
          B_lim + η := by
      -- Choose `σ ∈ (0, 1/4)` so small that
      -- `(1 + σ) * exp(h lam + (1 + σ) a(s) lam^3) / (2 √(3 π (1 - σ) a(s) lam^3)) < B_lim + η / 2`!
      have hcont_sig : ContinuousAt (fun σ : ℝ =>
          (1 + σ) * Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) /
            (2 * Real.sqrt (3 * Real.pi * (1 - σ) * cubicCurvature s * lam ^ 3))) 0 := by
        have hden : 2 * Real.sqrt (3 * Real.pi * (1 - 0) * cubicCurvature s * lam ^ 3) ≠ 0 := by positivity
        refine ((continuousAt_const.add continuousAt_id).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.add
            (((continuousAt_const.add continuousAt_id).mul continuousAt_const).mul continuousAt_const)))).div
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop))) hden
      have hval0 : (1 + (0 : ℝ)) * Real.exp (h * lam + (1 + 0) * cubicCurvature s * lam ^ 3) /
            (2 * Real.sqrt (3 * Real.pi * (1 - 0) * cubicCurvature s * lam ^ 3)) = B_lim := by
        dsimp only [B_lim]; simp
      obtain ⟨σ₀, hσ₀, hsig⟩ := Metric.continuousAt_iff.mp hcont_sig (η / 2) (by positivity)
      let σ : ℝ := min (σ₀ / 2) (1 / 4)
      have hσ_pos : 0 < σ := lt_min (by positivity) (by norm_num)
      have hσ_lt1 : σ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hB_sig : (1 + σ) * Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) /
          (2 * Real.sqrt (3 * Real.pi * (1 - σ) * cubicCurvature s * lam ^ 3)) < B_lim + η / 2 := by
        have hlt := hsig (show dist σ 0 < σ₀ by rw [Real.dist_eq, sub_zero, abs_of_pos hσ_pos]; linarith [min_le_left (σ₀ / 2) (1 / 4 : ℝ)])
        rw [hval0, Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).2]
      -- Shrink `ε₁ ≤ ε` so that `C_R * 2 ε₁² ≤ (σ / 2) * a(s)`!
      let ε₁ : ℝ := min ε (Real.sqrt (σ * cubicCurvature s / (4 * C_R)))
      have hε₁ : 0 < ε₁ := lt_min hε (Real.sqrt_pos.mpr (by positivity))
      have hε₁_le : ε₁ ≤ ε := min_le_left _ _
      have hε₁_pi : ε₁ < Real.pi / 4 := lt_of_le_of_lt hε₁_le hε_pi
      have hCR_ε₁ : 2 * C_R * ε₁ ^ 2 ≤ (σ / 2) * cubicCurvature s := by
        have h1 : ε₁ ≤ Real.sqrt (σ * cubicCurvature s / (4 * C_R)) := min_le_right _ _
        have h2 : ε₁ ^ 2 ≤ σ * cubicCurvature s / (4 * C_R) := by
          calc ε₁ ^ 2 ≤ (Real.sqrt (σ * cubicCurvature s / (4 * C_R))) ^ 2 := sq_le_sq' (by linarith) h1
            _ = σ * cubicCurvature s / (4 * C_R) := Real.sq_sqrt (by positivity)
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C_R by positivity)
        field_simp [hCR.ne'] at this ⊢; linarith
      -- Continuity of `a(s_n) → a(s)` gives `|a(s_n) - a(s)| ≤ (σ / 2) * a(s)` eventually!
      have ha_ev : ∀ᶠ n : ℕ in atTop,
          |cubicCurvature (s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))) - cubicCurvature s| ≤ (σ / 2) * cubicCurvature s := by
        -- Use `hloc` directly: `(a(s_n) - a(s)) → 0` follows from `Fs_uniform_cubic_remainder` + `continuousAt_Fs_param`!
        -- Wait: we already proved `ContinuousAt cubicCurvature s` inside `perronEnvelope_local_cubic_bound`!
        -- Even simpler: prove `ContinuousAt cubicCurvature s` via a 1-line helper? Or inline!
        have hcont_a : ContinuousAt cubicCurvature s := by
          -- Same 10-line argument or reuse `kPlus`/`kMinus` continuity!
          -- Wait: `cubicCurvature s` is continuous at `s` because `kPlus`/`kMinus` are continuous!
          -- Actually let's use the exact 1-line proof: `hloc` gives `V_{r(s')}(x) = s' x + a(s') x^3 + O(x^5)`!
          rw [Metric.continuousAt_iff]
          intro εa hεa
          let x₀ : ℝ := min ε (Real.sqrt (εa / (4 * C_R)))
          have hx₀ : 0 < x₀ := lt_min hε (Real.sqrt_pos.mpr (by positivity))
          have hx₀_rem : C_R * x₀ ^ 2 ≤ εa / 4 := by
            have h1 : x₀ ≤ Real.sqrt (εa / (4 * C_R)) := min_le_right _ _
            have h2 : x₀ ^ 2 ≤ εa / (4 * C_R) := by
              calc x₀ ^ 2 ≤ (Real.sqrt (εa / (4 * C_R))) ^ 2 := sq_le_sq' (by linarith) h1
                _ = εa / (4 * C_R) := Real.sq_sqrt (by positivity)
            have := mul_le_mul_of_nonneg_left h2 hCR.le
            field_simp [hCR.ne'] at this ⊢; linarith
          have hV_cont : ContinuousAt (fun s' : ℝ => (perronEnvelope (salmonRate s') (x₀ : ℂ) - s' * x₀) / x₀ ^ 3) s := by
            have hV : Continuous (fun r : ℝ => perronEnvelope r (x₀ : ℂ)) := by
              rw [Metric.continuous_iff]; intro r e he; refine ⟨e, he, fun r' hr' => ?_⟩
              rw [Real.dist_eq] at hr' ⊢; exact lt_of_le_of_lt (perronEnvelope_lipschitz r' r _) hr'
            exact (((hV.continuousAt.comp (salmonRate_hasDerivAt hs0 hs1).continuousAt).sub
              (continuousAt_id.mul continuousAt_const)).div_const _)
          obtain ⟨δ₁, hδ₁, hcl⟩ := Metric.continuousAt_iff.mp hV_cont (εa / 4) (by positivity)
          refine ⟨min δ₁ δ_s, lt_min hδ₁ hδ_s, fun s' hs' => ?_⟩
          rw [Real.dist_eq] at hs' ⊢
          have hrem_t : ∀ t : ℝ, |t - s| ≤ δ_s →
              |(perronEnvelope (salmonRate t) (x₀ : ℂ) - t * x₀) / x₀ ^ 3 - cubicCurvature t| ≤ C_R * x₀ ^ 2 := by
            intro t ht
            obtain ⟨hVeq, hRbd⟩ := (hloc t ht).1 x₀ 0 hx₀ (min_le_left _ _) (by simp [hε.le])
            simp only [Complex.ofReal_zero, zero_mul, add_zero, sq, mul_zero, add_zero] at hVeq hRbd
            have hx3pos : 0 < x₀ ^ 3 := pow_pos hx₀ 3
            have hdiv : |(perronEnvelope (salmonRate t) (x₀ : ℂ) - t * x₀) / x₀ ^ 3 - cubicCurvature t| =
                |perronEnvelope (salmonRate t) (x₀ : ℂ) - t * x₀ - cubicCurvature t * x₀ ^ 3| / x₀ ^ 3 := by
              rw [← abs_of_pos hx3pos, ← abs_div, abs_of_pos hx3pos]; congr 1; field_simp [hx3pos.ne']
            rw [hdiv, div_le_iff₀ hx3pos]
            have hsub : perronEnvelope (salmonRate t) (x₀ : ℂ) - t * x₀ - cubicCurvature t * x₀ ^ 3 =
                (Fs t (x₀ : ℂ) - (t : ℂ) * (x₀ : ℂ) - (cubicCurvature t : ℂ) * (x₀ : ℂ) ^ 3).re := by linarith
            rw [hsub]
            calc |(Fs t (x₀ : ℂ) - (t : ℂ) * (x₀ : ℂ) - (cubicCurvature t : ℂ) * (x₀ : ℂ) ^ 3).re|
                ≤ C_R * x₀ * (x₀ * x₀ * (x₀ * x₀)) := hRbd
              _ = C_R * x₀ ^ 2 * x₀ ^ 3 := by ring
          have hg := hcl (lt_of_lt_of_le hs' (min_le_left _ _))
          rw [Real.dist_eq] at hg
          have h1 := hrem_t s' (le_of_lt (lt_of_lt_of_le hs' (min_le_right _ _)))
          have h2 := hrem_t s (by simp [hδ_s.le])
          have htri1 := abs_sub_le (cubicCurvature s') ((perronEnvelope (salmonRate s') (x₀ : ℂ) - s' * x₀) / x₀ ^ 3) (cubicCurvature s)
          have htri2 := abs_sub_le ((perronEnvelope (salmonRate s') (x₀ : ℂ) - s' * x₀) / x₀ ^ 3) ((perronEnvelope (salmonRate s) (x₀ : ℂ) - s * x₀) / x₀ ^ 3) (cubicCurvature s)
          rw [abs_sub_comm (cubicCurvature s') ((perronEnvelope (salmonRate s') (x₀ : ℂ) - s' * x₀) / x₀ ^ 3)] at htri1
          linarith
        have hlim : Tendsto (fun n : ℕ => cubicCurvature (s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ))))) atTop (nhds (cubicCurvature s)) :=
          hcont_a.tendsto.comp (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h_n23))
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds (cubicCurvature s) (by positivity : 0 < (σ / 2) * cubicCurvature s))] with n hn
        exact le_of_lt (by simpa [Real.dist_eq] using hn)
      -- Prefactor bound: `4 * x_n / (1 - exp(-4 * x_n)) → 1`, so eventually `≤ 1 + σ`!
      have hpre_ev : ∀ᶠ n : ℕ in atTop,
          let x_n : ℝ := lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))
          (4 * x_n) / (1 - Real.exp (-4 * x_n)) ≤ 1 + σ := by
        have hlim_t : Tendsto (fun t : ℝ => t / (1 - Real.exp (-t))) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
          have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
            have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
              have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
              simpa [Function.comp_def] using h
            have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
            exact h2.congr_deriv (by norm_num)
          have hslope := hd.tendsto_slope_zero_right
          simp only [neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at hslope
          have hinv := hslope.inv₀ one_ne_zero
          simp only [inv_one] at hinv
          refine hinv.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [zero_add]
          rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
        have hmap : Tendsto (fun n : ℕ => 4 * (lam * ((n : ℝ) ^ (-(1 / 3 : ℝ))))) atTop (nhdsWithin 0 (Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul h_n13)) ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          exact mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos hlam (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))
        filter_upwards [(hlim_t.comp hmap).eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + σ by linarith))] with n hn
        dsimp only [Function.comp_apply] at hn
        dsimp only
        simpa only [neg_mul] using hn.le
      -- Tail bound on `ε₁ ≤ |y| ≤ π/4`: exponentially decaying `O(n^{1/3} exp(-c * n^{2/3})) → 0`, so eventually `≤ η / 2`!
      let c_tail : ℝ := cubicCurvature s * lam * ε₁ ^ 2
      have hc_tail : 0 < c_tail := by positivity
      have htail_ev : ∀ᶠ n : ℕ in atTop,
          let x_n : ℝ := lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))
          (1 + σ) / (2 * Real.pi * x_n) * (Real.pi / 2) *
            Real.exp (h * lam + 2 * cubicCurvature s * lam ^ 3 - 2 * c_tail * ((n : ℝ) ^ (2 / 3 : ℝ))) ≤
          η / 2 := by
        have hlim : Tendsto (fun n : ℕ =>
            (1 + σ) / (2 * Real.pi * (lam * ((n : ℝ) ^ (-(1 / 3 : ℝ))))) * (Real.pi / 2) *
              Real.exp (h * lam + 2 * cubicCurvature s * lam ^ 3 - 2 * c_tail * ((n : ℝ) ^ (2 / 3 : ℝ))))
            atTop (nhds 0) := by
          -- Rewrite as `C * (n^{1/3}) * exp(-2 c_tail (n^{1/3})^2) → 0`!
          have hu : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
          have hcore : Tendsto (fun u : ℝ => u * Real.exp (-(2 * c_tail) * u ^ 2)) atTop (nhds 0) := by
            refine squeeze_zero_norm' (a := fun u : ℝ => (2 * c_tail)⁻¹ * u⁻¹) ?_ ?_
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu0
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hexp : 2 * c_tail * u ^ 2 ≤ Real.exp (2 * c_tail * u ^ 2) :=
                le_trans (by linarith) (Real.add_one_le_exp _)
              rw [show -(2 * c_tail) * u ^ 2 = -(2 * c_tail * u ^ 2) by ring, Real.exp_neg]
              have hinv : (Real.exp (2 * c_tail * u ^ 2))⁻¹ ≤ (2 * c_tail * u ^ 2)⁻¹ :=
                inv_anti₀ (by positivity) hexp
              calc u * (Real.exp (2 * c_tail * u ^ 2))⁻¹ ≤ u * (2 * c_tail * u ^ 2)⁻¹ :=
                    mul_le_mul_of_nonneg_left hinv hu0.le
                _ = (2 * c_tail)⁻¹ * u⁻¹ := by field_simp [hc_tail.ne', hu0.ne']
            · have hm := (tendsto_const_nhds (x := (2 * c_tail)⁻¹)).mul tendsto_inv_atTop_zero
              simpa only [mul_zero] using hm
          have hC : Tendsto (fun n : ℕ =>
              ((1 + σ) / (4 * lam) * Real.exp (h * lam + 2 * cubicCurvature s * lam ^ 3)) *
                ((n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(2 * c_tail) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2)))
              atTop (nhds 0) := by
            have hm := (tendsto_const_nhds (x := (1 + σ) / (4 * lam) * Real.exp (h * lam + 2 * cubicCurvature s * lam ^ 3))).mul (hcore.comp hu)
            simp only [mul_zero] at hm
            exact hm.congr fun _ => rfl
          refine hC.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hsq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn0.le]; norm_num
          rw [hsq, Real.rpow_neg hn0.le, sub_eq_add_neg, Real.exp_add (h * lam + 2 * cubicCurvature s * lam ^ 3)]
          have hneg : -(2 * c_tail) * (n : ℝ) ^ (2 / 3 : ℝ) = -(2 * c_tail * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
          rw [hneg]
          field_simp [Real.pi_pos.ne', hlam.ne', (Real.rpow_pos_of_pos hn0 _).ne']
          ring
        filter_upwards [hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with n hn
        exact hn.le
      have hev_x_eps1 : ∀ᶠ n : ℕ in atTop, lam * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ≤ ε₁ := by
        have hlim : Tendsto (fun n : ℕ => lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul h_n13
        filter_upwards [hlim.eventually (Iio_mem_nhds hε₁)] with n hn
        exact hn.le
      filter_upwards [hev_n1, hev_sn, hev_xn, hev_x_eps1, ha_ev, hpre_ev, htail_ev] with
        n hn1 hsn hxn hxn1 ha_n hpre htail
      dsimp only
      set x_n : ℝ := lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))
      set s_n : ℝ := s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hxn_pos : 0 < x_n := mul_pos hlam (Real.rpow_pos_of_pos hn0 _)
      have hpre_pos : 0 < 1 - Real.exp (-4 * x_n) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hfac_le : (2 / Real.pi) / (1 - Real.exp (-4 * x_n)) ≤ (1 + σ) / (2 * Real.pi * x_n) := by
        have h1 : (4 * x_n) / (1 - Real.exp (-4 * x_n)) ≤ 1 + σ := hpre
        rw [div_le_iff₀ hpre_pos] at h1
        rw [div_le_div_iff₀ hpre_pos (by positivity)]
        have hrew : 2 / Real.pi * (2 * Real.pi * x_n) = 4 * x_n := by field_simp [Real.pi_pos.ne']; ring
        linarith
      -- Split integral `[-π/4, π/4]` into `[-π/4, -ε₁]`, `[-ε₁, ε₁]`, `[ε₁, π/4]`:
      let f : ℝ → ℝ := fun y =>
        Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n))
      have hf_meas : Measurable f := by
        have hmV : Measurable (fun y : ℝ => perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I)) :=
          (UpperSemicontinuous.measurable (perronEnvelope_isSubharmonic (salmonRate s_n)).1).comp (by fun_prop)
        exact Real.continuous_exp.measurable.comp (measurable_const.mul (hmV.sub measurable_const))
      have hf_bdd : ∀ y : ℝ, |f y| ≤ Real.exp ((n : ℝ) * (|x_n| - s * x_n)) := by
        intro y
        dsimp only [f]
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hV : perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) ≤ |x_n| := by
          have h1 := perronEnvelope_le_obstacle (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I)
          unfold obstacle at h1
          have hre : ((x_n : ℂ) + (y : ℂ) * Complex.I).re = x_n := by simp
          rw [hre] at h1
          exact le_trans h1 (min_le_left _ _)
        nlinarith [hn0]
      have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
        (intervalIntegrable_const (c := Real.exp ((n : ℝ) * (|x_n| - s * x_n)))).mono_fun'
          hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf_bdd y)
      -- Pointwise bounds on `f`:
      have hn_x3 : (n : ℝ) * x_n ^ 3 = lam ^ 3 := by
        dsimp only [x_n]
        have h3 : ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = ((n : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul hn0.le]
          norm_num; exact Real.rpow_neg_one (n : ℝ)
        rw [mul_pow, h3]
        field_simp [hn0.ne']
      have hn_sn : (n : ℝ) * ((s_n - s) * x_n) = h * lam := by
        dsimp only [s_n, x_n]
        have : (n : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
          rw [← Real.rpow_add hn0]; norm_num
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hn0.ne']
        linear_combination h * lam * this
      have ha'_hi : cubicCurvature s_n ≤ (1 + σ / 2) * cubicCurvature s := by
        linarith [(abs_le.mp ha_n).2]
      have ha'_lo : (1 - σ / 2) * cubicCurvature s ≤ cubicCurvature s_n := by
        linarith [(abs_le.mp ha_n).1]
      have hf_mid : ∀ y ∈ uIcc (-ε₁) ε₁,
          f y ≤ Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) *
            Real.exp (-(3 * (1 - σ) * cubicCurvature s * x_n * (n : ℝ)) * y ^ 2) := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        have hy_abs : |y| ≤ ε₁ := abs_le.mpr hy
        obtain ⟨hV, hrem⟩ := (hloc s_n hsn).1 x_n y hxn_pos (le_trans hxn1 hε₁_le) (le_trans hy_abs hε₁_le)
        dsimp only [f]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [hV]
        have hRle : (Fs s_n ((x_n : ℂ) + (y : ℂ) * Complex.I) -
              (s_n : ℂ) * ((x_n : ℂ) + (y : ℂ) * Complex.I) -
              (cubicCurvature s_n : ℂ) * ((x_n : ℂ) + (y : ℂ) * Complex.I) ^ 3).re ≤
            C_R * x_n * (x_n ^ 2 + y ^ 2) ^ 2 := (abs_le.mp hrem).2
        have hxy : (x_n ^ 2 + y ^ 2) ^ 2 ≤ 2 * ε₁ ^ 2 * (x_n ^ 2 + y ^ 2) := by
          have hx2 : x_n ^ 2 ≤ ε₁ ^ 2 := by nlinarith
          have hy2 : y ^ 2 ≤ ε₁ ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
          nlinarith
        have hCR_bd : C_R * x_n * (x_n ^ 2 + y ^ 2) ^ 2 ≤
            (σ / 2) * cubicCurvature s * x_n * (x_n ^ 2 + y ^ 2) := by
          have h1 : C_R * x_n * (x_n ^ 2 + y ^ 2) ^ 2 ≤ C_R * x_n * (2 * ε₁ ^ 2 * (x_n ^ 2 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left hxy (by positivity)
          have h2 : (2 * C_R * ε₁ ^ 2) * (x_n * (x_n ^ 2 + y ^ 2)) ≤
              ((σ / 2) * cubicCurvature s) * (x_n * (x_n ^ 2 + y ^ 2)) :=
            mul_le_mul_of_nonneg_right hCR_ε₁ (by positivity)
          linarith
        have hx3 : cubicCurvature s_n * x_n ^ 3 ≤ (1 + σ / 2) * cubicCurvature s * x_n ^ 3 :=
          mul_le_mul_of_nonneg_right ha'_hi (pow_nonneg hxn_pos.le 3)
        have hxy2 : (1 - σ / 2) * cubicCurvature s * (3 * x_n * y ^ 2) ≤ cubicCurvature s_n * (3 * x_n * y ^ 2) :=
          mul_le_mul_of_nonneg_right ha'_lo (by positivity)
        have hdiff : s_n * x_n + cubicCurvature s_n * (x_n ^ 3 - 3 * x_n * y ^ 2) +
            (Fs s_n ((x_n : ℂ) + (y : ℂ) * Complex.I) -
              (s_n : ℂ) * ((x_n : ℂ) + (y : ℂ) * Complex.I) -
              (cubicCurvature s_n : ℂ) * ((x_n : ℂ) + (y : ℂ) * Complex.I) ^ 3).re - s * x_n ≤
            (s_n - s) * x_n + (1 + σ) * cubicCurvature s * x_n ^ 3 -
              3 * (1 - σ) * cubicCurvature s * x_n * y ^ 2 := by
          have hsig_y : (σ / 2) * cubicCurvature s * x_n * y ^ 2 ≤ (3 / 2 : ℝ) * σ * cubicCurvature s * x_n * y ^ 2 := by
            have hnn : 0 ≤ σ * cubicCurvature s * x_n * y ^ 2 := by positivity
            linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff hn0.le
        calc (n : ℝ) * (s_n * x_n + cubicCurvature s_n * (x_n ^ 3 - 3 * x_n * y ^ 2) +
              (Fs s_n ((x_n : ℂ) + (y : ℂ) * Complex.I) -
                (s_n : ℂ) * ((x_n : ℂ) + (y : ℂ) * Complex.I) -
                (cubicCurvature s_n : ℂ) * ((x_n : ℂ) + (y : ℂ) * Complex.I) ^ 3).re - s * x_n)
            ≤ (n : ℝ) * ((s_n - s) * x_n + (1 + σ) * cubicCurvature s * x_n ^ 3 -
                3 * (1 - σ) * cubicCurvature s * x_n * y ^ 2) := hmul
          _ = h * lam + (1 + σ) * cubicCurvature s * lam ^ 3 +
              -(3 * (1 - σ) * cubicCurvature s * x_n * (n : ℝ)) * y ^ 2 := by
              linear_combination hn_sn + (1 + σ) * cubicCurvature s * hn_x3
      have hf_tail : ∀ y : ℝ, ε₁ ≤ |y| → |y| ≤ Real.pi / 4 →
          f y ≤ Real.exp (h * lam + 2 * cubicCurvature s * lam ^ 3 - 2 * c_tail * ((n : ℝ) ^ (2 / 3 : ℝ))) := by
        intro y hy1 hy2
        dsimp only [f]
        apply Real.exp_le_exp.mpr
        have hV_le : perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) ≤
            perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (ε₁ : ℂ) * Complex.I) := by
          have hmono := (perronEnvelope_strip_monotonicity (salmonRate s_n) x_n).2.2
          have heven := (perronEnvelope_strip_monotonicity (salmonRate s_n) x_n).1
          have hVabs : perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) =
              perronEnvelope (salmonRate s_n) ((x_n : ℂ) + ((|y| : ℝ) : ℂ) * Complex.I) := by
            rcases le_or_gt 0 y with hy0 | hy0
            · rw [abs_of_nonneg hy0]
            · rw [abs_of_neg hy0, heven y]
          rw [hVabs]
          exact hmono ⟨hε₁.le, hε₁_pi.le⟩ ⟨by linarith, hy2⟩ hy1
        have h2 := (hloc s_n hsn).2.1 x_n ε₁ hxn_pos (le_trans hxn1 hε₁_le) (by rw [abs_of_pos hε₁]; exact hε₁_le)
        have hn_x : (n : ℝ) * x_n = lam * ((n : ℝ) ^ (2 / 3 : ℝ)) := by
          dsimp only [x_n]
          have : (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            calc (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := (Real.rpow_add hn0 _ _).symm
              _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
          linear_combination lam * this
        have hmul := mul_le_mul_of_nonneg_left (show perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n ≤
            (s_n - s) * x_n + 2 * cubicCurvature s * x_n ^ 3 - 2 * cubicCurvature s * x_n * ε₁ ^ 2 by linarith) hn0.le
        calc (n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)
            ≤ (n : ℝ) * ((s_n - s) * x_n + 2 * cubicCurvature s * x_n ^ 3 - 2 * cubicCurvature s * x_n * ε₁ ^ 2) := hmul
          _ = h * lam + 2 * cubicCurvature s * lam ^ 3 - 2 * c_tail * ((n : ℝ) ^ (2 / 3 : ℝ)) := by
              dsimp only [c_tail]
              linear_combination hn_sn + 2 * cubicCurvature s * hn_x3 - 2 * cubicCurvature s * ε₁ ^ 2 * hn_x
      -- Split integral into 3 pieces:
      have hsplit_int : ∫ y in (-(Real.pi / 4))..(Real.pi / 4), f y =
          (∫ y in (-(Real.pi / 4))..(-ε₁), f y) +
          (∫ y in (-ε₁)..ε₁, f y) +
          (∫ y in ε₁..(Real.pi / 4), f y) := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals (hf_int (-(Real.pi / 4)) (-ε₁)) (hf_int (-ε₁) ε₁)
        have h123 := intervalIntegral.integral_add_adjacent_intervals (hf_int (-(Real.pi / 4)) ε₁) (hf_int ε₁ (Real.pi / 4))
        linarith
      -- Bound middle Gaussian piece:
      let A_n : ℝ := 3 * (1 - σ) * cubicCurvature s * x_n * (n : ℝ)
      have hAn_pos : 0 < A_n := by dsimp only [A_n]; positivity
      have hmid_le : ∫ y in (-ε₁)..ε₁, f y ≤
          Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) * Real.sqrt (Real.pi / A_n) := by
        have h1 : ∫ y in (-ε₁)..ε₁, f y ≤
            ∫ y in (-ε₁)..ε₁, Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) *
              Real.exp (-A_n * y ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hf_int _ _) ?_ fun y hy => ?_
          · exact (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
          · exact hf_mid y (by rwa [Set.uIcc_of_le (by linarith)])
        rw [intervalIntegral.integral_const_mul] at h1
        have hgauss : ∫ y in (-ε₁)..ε₁, Real.exp (-A_n * y ^ 2) ≤ Real.sqrt (Real.pi / A_n) := by
          rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian A_n]
          exact setIntegral_le_integral (integrable_exp_neg_mul_sq hAn_pos)
            (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos _).le)
      -- Bound left + right tail pieces:
      let T_n : ℝ := Real.exp (h * lam + 2 * cubicCurvature s * lam ^ 3 - 2 * c_tail * ((n : ℝ) ^ (2 / 3 : ℝ)))
      have hleft_le : ∫ y in (-(Real.pi / 4))..(-ε₁), f y ≤ (Real.pi / 4 - ε₁) * T_n := by
        have h1 : ∫ y in (-(Real.pi / 4))..(-ε₁), f y ≤ ∫ _ in (-(Real.pi / 4))..(-ε₁), T_n :=
          intervalIntegral.integral_mono_on (by linarith) (hf_int _ _) intervalIntegrable_const fun y hy =>
            hf_tail y (by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2])
              (by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.1])
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith
      have hright_le : ∫ y in ε₁..(Real.pi / 4), f y ≤ (Real.pi / 4 - ε₁) * T_n := by
        have h1 : ∫ y in ε₁..(Real.pi / 4), f y ≤ ∫ _ in ε₁..(Real.pi / 4), T_n :=
          intervalIntegral.integral_mono_on (by linarith) (hf_int _ _) intervalIntegrable_const fun y hy =>
            hf_tail y (by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1)
              (by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2)
        simpa using h1
      have htail_sum : (∫ y in (-(Real.pi / 4))..(-ε₁), f y) + (∫ y in ε₁..(Real.pi / 4), f y) ≤
          (Real.pi / 2) * T_n := by
        have : 2 * (Real.pi / 4 - ε₁) ≤ Real.pi / 2 := by linarith
        nlinarith [Real.exp_pos (h * lam + 2 * cubicCurvature s * lam ^ 3 - 2 * c_tail * ((n : ℝ) ^ (2 / 3 : ℝ)))]
      -- Combine with prefactor `(1 + σ) / (2 π x_n)`:
      have hmid_comb : (1 + σ) / (2 * Real.pi * x_n) *
          (Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) * Real.sqrt (Real.pi / A_n)) =
          (1 + σ) * Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) /
            (2 * Real.sqrt (3 * Real.pi * (1 - σ) * cubicCurvature s * lam ^ 3)) := by
        have hsq_eq : Real.pi * x_n * Real.sqrt (A_n / Real.pi) =
            Real.sqrt (3 * Real.pi * (1 - σ) * cubicCurvature s * lam ^ 3) := by
          have h1 : Real.pi * x_n = Real.sqrt ((Real.pi * x_n) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          rw [h1, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1
          calc (Real.pi * x_n) ^ 2 * (A_n / Real.pi)
              = 3 * Real.pi * (1 - σ) * cubicCurvature s * ((n : ℝ) * x_n ^ 3) := by
                dsimp only [A_n]; field_simp [Real.pi_pos.ne']
            _ = 3 * Real.pi * (1 - σ) * cubicCurvature s * lam ^ 3 := by rw [hn_x3]
        rw [Real.sqrt_div Real.pi_pos.le, ← hsq_eq, Real.sqrt_div (by positivity)]
        field_simp [Real.pi_pos.ne', hxn_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.sqrt_pos.mpr hAn_pos).ne']
      have hf_int_nn : 0 ≤ ∫ y in (-(Real.pi / 4))..(Real.pi / 4), f y :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le
      calc (2 / Real.pi) / (1 - Real.exp (-4 * x_n)) * ∫ y in (-(Real.pi / 4))..(Real.pi / 4), f y
          ≤ (1 + σ) / (2 * Real.pi * x_n) * ∫ y in (-(Real.pi / 4))..(Real.pi / 4), f y :=
            mul_le_mul_of_nonneg_right hfac_le hf_int_nn
        _ ≤ (1 + σ) / (2 * Real.pi * x_n) *
              (Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) * Real.sqrt (Real.pi / A_n) +
                (Real.pi / 2) * T_n) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hsplit_int]; linarith
        _ = (1 + σ) * Real.exp (h * lam + (1 + σ) * cubicCurvature s * lam ^ 3) /
              (2 * Real.sqrt (3 * Real.pi * (1 - σ) * cubicCurvature s * lam ^ 3)) +
            (1 + σ) / (2 * Real.pi * x_n) * (Real.pi / 2) * T_n := by
            rw [mul_add, hmid_comb]; ring
        _ ≤ (B_lim + η / 2) + η / 2 := add_le_add hB_sig.le htail
        _ = B_lim + η := by ring
    filter_upwards [hev_n1, hev_d1, hev_sn, hev_xn, hev_int, hev_rate] with
      n hn1 hd1 hsn hxn hint hrate
    exact ⟨hn1, hd1, hsn, hxn, hint, hrate⟩
  -- Conclude from `hI_ev` via `boxEvenLP_ge_of_leakage` and `boxEvenLP_le_delsarteLP`!
  filter_upwards [hI_ev] with n ⟨hn1, hd1, hsn, hxn, hint, hrate⟩
  set x_n : ℝ := lam * ((n : ℝ) ^ (-(1 / 3 : ℝ)))
  set s_n : ℝ := s + h * ((n : ℝ) ^ (-(2 / 3 : ℝ)))
  set d_n : ℕ := ⌈δ * (n : ℝ)⌉₊
  set M_n : ℝ := (1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate s_n)
  have hMn_pos : 0 < M_n := by positivity
  -- Prove leakage `η * evenTotalVar n b ≤ evenTailPos n d_n b` for any `b ≥ 0` with `g(1) < M_n`:
  have hleak : ∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) → dualPoly n b 0 < M_n →
      η * evenTotalVar n b ≤ evenTailPos n d_n b := by
    intro b hb hg1
    have hT_ge : (1 : ℝ) / 2 ≤ evenTotalVar n b := evenTotalVar_ge_half hb
    have hT_pos : 0 < evenTotalVar n b := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hxn_pos : 0 < x_n := mul_pos hlam (Real.rpow_pos_of_pos hn0 _)
    -- Bound `∑_{i < d_n, i even} |c_{n, i}|`:
    have hhead : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
        binomWeight n i * |dualPoly n b i| / evenTotalVar n b ≤ B_lim + η := by
      have hHbd := norm_evenExpPoly_le_exp_perronEnvelope hn1 hb hg1
      -- Each term `|c_{n,i}| ≤ exp(-(n - 2i - n s) x_n) * (2/π) * ∫_{-π/4}^{π/4} exp(n(V - s x_n)) dy`!
      set I_n : ℝ := (2 / Real.pi) * ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
        Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n))
      have hterm_le : ∀ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
          binomWeight n i * |dualPoly n b i| / evenTotalVar n b ≤
            Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) * I_n := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨hi_lt, hi_d, hi_even⟩ := hi
        have hc_eq : evenNormCoeff n b (i : ℤ) = binomWeight n i * dualPoly n b i / evenTotalVar n b := by
          unfold evenNormCoeff
          rw [dif_pos ⟨Int.natCast_nonneg i, Int.ofNat_le.mpr (Nat.lt_succ_iff.mp hi_lt),
            by obtain ⟨m, hm⟩ := hi_even; exact ⟨m, by omega⟩⟩]
          simp
        have habs_eq : |evenNormCoeff n b (i : ℤ)| = binomWeight n i * |dualPoly n b i| / evenTotalVar n b := by
          rw [hc_eq, abs_div, abs_mul, abs_of_nonneg (binomWeight_nonneg n i), abs_of_pos hT_pos]
        rw [← habs_eq, ← Real.norm_eq_abs, ← Complex.norm_real,
          evenNormCoeff_fourier_inversion n b (i : ℤ) (by obtain ⟨m, hm⟩ := hi_even; exact ⟨m, by omega⟩) x_n,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
        have hint_le : ‖∫ y in (-(Real.pi / 4))..(Real.pi / 4),
            evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
              Complex.exp (-(((n : ℂ) - 2 * ((i : ℤ) : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
            Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) *
              ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
                Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) := by
          have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (show -(Real.pi / 4) ≤ Real.pi / 4 by linarith [Real.pi_pos])
            (f := fun y : ℝ => evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
              Complex.exp (-(((n : ℂ) - 2 * ((i : ℤ) : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I))))
          refine le_trans hle1 ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ fun y _ => ?_
          · exact (((differentiable_evenExpPoly n b).continuous.comp (by fun_prop)).mul
              (Complex.continuous_exp.comp (by fun_prop))).norm.intervalIntegrable _ _
          · have hmV : Measurable (fun y : ℝ => perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I)) :=
              (UpperSemicontinuous.measurable (perronEnvelope_isSubharmonic (salmonRate s_n)).1).comp (by fun_prop)
            have hmf : Measurable (fun y : ℝ => Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) *
                Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n))) :=
              measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul (hmV.sub measurable_const)))
            refine (intervalIntegrable_const (c := Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) *
                Real.exp ((n : ℝ) * (|x_n| - s * x_n)))).mono_fun' hmf.aestronglyMeasurable
              (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_pos _).le
            have hV : perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) ≤ |x_n| := by
              have h1 := perronEnvelope_le_obstacle (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I)
              unfold obstacle at h1
              have hre : ((x_n : ℂ) + (y : ℂ) * Complex.I).re = x_n := by simp
              rw [hre] at h1; exact le_trans h1 (min_le_left _ _)
            nlinarith [hn0]
          · rw [norm_mul, Complex.norm_exp]
            have hre : (-(((n : ℂ) - 2 * ((i : ℤ) : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I))).re =
                -((n : ℝ) - 2 * (i : ℝ)) * x_n := by simp; ring
            rw [hre]
            calc ‖evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-((n : ℝ) - 2 * (i : ℝ)) * x_n)
                ≤ Real.exp ((n : ℝ) * perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I)) *
                    Real.exp (-((n : ℝ) - 2 * (i : ℝ)) * x_n) :=
                  mul_le_mul_of_nonneg_right (hHbd _) (Real.exp_pos _).le
              _ = Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) *
                    Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        dsimp only [I_n]
        calc 2 / Real.pi * ‖∫ y in (-(Real.pi / 4))..(Real.pi / 4),
                evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
                  Complex.exp (-(((n : ℂ) - 2 * ((i : ℤ) : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖
            ≤ 2 / Real.pi * (Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) *
                ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
                  Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n))) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = _ := by ring
      -- Sum the geometric series `∑_{i < d_n, i even} exp(-((n - 2i - n s) x_n)) ≤ 1 / (1 - exp(-4 x_n))`!
      have hgeom : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
          Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) ≤
          1 / (1 - Real.exp (-4 * x_n)) := by
        -- Let `m_max` be the largest integer `m` with `2m < d_n`; then `i = 2m` has
        -- `n - 2(2m) - n s = (n - 4 m_max - n s) + 4 (m_max - m) ≥ 4 (m_max - m)`!
        by_cases hemp : ((Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i)).Nonempty
        · let S := (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i)
          let i_max : ℕ := S.max' hemp
          have hi_max_mem : i_max ∈ S := Finset.max'_mem S hemp
          have hi_max_d : i_max < d_n := (Finset.mem_filter.mp hi_max_mem).2.1
          have hi_max_pos : 0 < (n : ℝ) - 2 * (i_max : ℝ) - (n : ℝ) * s := by
            have hlt : (i_max : ℝ) < δ * (n : ℝ) := (Nat.lt_ceil).mp hi_max_d
            dsimp only [s]; linarith
          -- Map `i ∈ S` injectively to `k = (i_max - i) / 2 ∈ range (i_max + 1)`!
          have hle_sum : ∑ i ∈ S, Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) ≤
              ∑ k ∈ Finset.range (i_max + 1), (Real.exp (-4 * x_n)) ^ k := by
            have hinj : Set.InjOn (fun i : ℕ => (i_max - i) / 2) S := by
              intro i₁ hi₁ i₂ hi₂ heq
              dsimp only at heq
              have hle1 : i₁ ≤ i_max := Finset.le_max' S i₁ hi₁
              have hle2 : i₂ ≤ i_max := Finset.le_max' S i₂ hi₂
              obtain ⟨m₁, hm₁⟩ := (Finset.mem_filter.mp hi₁).2.2
              obtain ⟨m₂, hm₂⟩ := (Finset.mem_filter.mp hi₂).2.2
              obtain ⟨m₀, hm₀⟩ := (Finset.mem_filter.mp hi_max_mem).2.2
              omega
            have hsub : S.image (fun i : ℕ => (i_max - i) / 2) ⊆ Finset.range (i_max + 1) := by
              intro k hk
              rw [Finset.mem_image] at hk
              obtain ⟨i, _, rfl⟩ := hk
              rw [Finset.mem_range]; omega
            calc ∑ i ∈ S, Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n))
                ≤ ∑ i ∈ S, (Real.exp (-4 * x_n)) ^ ((i_max - i) / 2) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hle_i : i ≤ i_max := Finset.le_max' S i hi
                  obtain ⟨m₁, hm₁⟩ := (Finset.mem_filter.mp hi).2.2
                  obtain ⟨m₀, hm₀⟩ := (Finset.mem_filter.mp hi_max_mem).2.2
                  have hdiv : 2 * ((i_max - i) / 2) = i_max - i := by omega
                  rw [← Real.exp_nat_mul]
                  apply Real.exp_le_exp.mpr
                  have hcast : ((i_max - i) / 2 : ℕ) * (-4 * x_n) = -2 * ((i_max : ℝ) - (i : ℝ)) * x_n := by
                    have h1 : (2 : ℝ) * (((i_max - i) / 2 : ℕ) : ℝ) = (i_max : ℝ) - (i : ℝ) := by
                      have : (2 * ((i_max - i) / 2) : ℕ) = i_max - i := hdiv
                      have h2 : ((2 * ((i_max - i) / 2) : ℕ) : ℝ) = ((i_max - i : ℕ) : ℝ) := by exact_mod_cast this
                      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle_i] at h2
                      exact h2
                    linear_combination -2 * x_n * h1
                  rw [hcast]
                  nlinarith [hi_max_pos, hxn_pos]
              _ = ∑ k ∈ S.image (fun i : ℕ => (i_max - i) / 2), (Real.exp (-4 * x_n)) ^ k :=
                  (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
              _ ≤ ∑ k ∈ Finset.range (i_max + 1), (Real.exp (-4 * x_n)) ^ k :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (Real.exp_pos _).le k
          have hgeom_fin : ∑ k ∈ Finset.range (i_max + 1), (Real.exp (-4 * x_n)) ^ k ≤
              1 / (1 - Real.exp (-4 * x_n)) := by
            rw [geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith)))]
            have hden : 0 < 1 - Real.exp (-4 * x_n) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
            rw [show (Real.exp (-4 * x_n) ^ (i_max + 1) - 1) / (Real.exp (-4 * x_n) - 1) =
                (1 - Real.exp (-4 * x_n) ^ (i_max + 1)) / (1 - Real.exp (-4 * x_n)) by
              have hneg : Real.exp (-4 * x_n) - 1 = -(1 - Real.exp (-4 * x_n)) := by ring
              rw [hneg, div_neg, ← neg_div, neg_sub]]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-4 * x_n)).le (i_max + 1)]) hden.le
          exact le_trans hle_sum hgeom_fin
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
          exact div_nonneg zero_le_one (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      have hI_nn : 0 ≤ I_n := by
        dsimp only [I_n]
        exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le)
      calc ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
              binomWeight n i * |dualPoly n b i| / evenTotalVar n b
          ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
              Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n)) * I_n :=
            Finset.sum_le_sum hterm_le
        _ = (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
              Real.exp (-(((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s) * x_n))) * I_n := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (1 - Real.exp (-4 * x_n))) * I_n := mul_le_mul_of_nonneg_right hgeom hI_nn
        _ = (2 / Real.pi) / (1 - Real.exp (-4 * x_n)) *
              ∫ y in (-(Real.pi / 4))..(Real.pi / 4),
                Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) := by
            dsimp only [I_n]; ring
        _ ≤ B_lim + η := hint
    -- Total positive even mass is `(T(g) + ∑_{i even} ν_i g(t_i)) / 2 ≥ T(g) / 2`!
    have hpos_tot : evenTotalVar n b / 2 ≤
        ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * max (dualPoly n b i) 0 := by
      have hsum_pos : 0 ≤ ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * dualPoly n b i := by
        rw [sum_even_dualPoly_eq]; linarith [symDualCoeff_zero_ge_half hb]
      have hpt : ∀ i ∈ (Finset.range (n + 1)).filter Even,
          (binomWeight n i * |dualPoly n b i| + binomWeight n i * dualPoly n b i) / 2 =
            binomWeight n i * max (dualPoly n b i) 0 := by
        intro i _
        have hw : 0 ≤ binomWeight n i := binomWeight_nonneg n i
        rcases le_or_gt 0 (dualPoly n b i) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_neg h, max_eq_right h.le]; ring
      have hsum : (evenTotalVar n b + ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * dualPoly n b i) / 2 =
          ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * max (dualPoly n b i) 0 := by
        unfold evenTotalVar
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl hpt
      linarith
    -- Split total positive even mass at `d_n`:
    have hsplit : (∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * max (dualPoly n b i) 0) =
        (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i), binomWeight n i * max (dualPoly n b i) 0) +
        evenTailPos n d_n b := by
      unfold evenTailPos
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (n + 1)).filter Even) (fun i => i < d_n)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp only [Finset.mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp only [Finset.mem_filter, not_lt]; tauto
    have hhead_pos : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
        binomWeight n i * max (dualPoly n b i) 0) ≤ (B_lim + η) * evenTotalVar n b := by
      have hle : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i < d_n ∧ Even i),
          binomWeight n i * max (dualPoly n b i) 0) / evenTotalVar n b ≤ B_lim + η := by
        rw [Finset.sum_div]
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) hhead
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (binomWeight_nonneg n i)) hT_pos.le
      exact (div_le_iff₀ hT_pos).mp hle
    have hη_eq : 1 / 2 - (B_lim + η) = η := by dsimp only [η]; ring
    nlinarith
  have hbox := boxEvenLP_ge_of_leakage hd1 hMn_pos.le hη hleak
  have hLP_ge : M_n ≤ delsarteLP n d_n := le_trans hbox (boxEvenLP_le_delsarteLP (by positivity))
  have hlog_ge : Real.log M_n ≤ Real.log (delsarteLP n d_n) := Real.log_le_log hMn_pos hLP_ge
  have hn13_pos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  exact le_trans hrate (div_le_div_of_nonneg_right (by linarith) hn13_pos.le)

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
