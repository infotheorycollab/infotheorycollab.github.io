/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessHermite

/-!
# Theorem 2 (Part 5b): Even-Measure Hermite Plancherel & Real Power-Series Majorant

Completes the two analytic pillars for the Cauchy–Hermite perturbation bound
(Appendix B.3, eq. (20) of `paper/poisson-channel-support-bounds/main.tex`):
1. `evenHermiteConvMeasure` and its exact Plancherel identity
   `evenHermiteConvDiff_l2_eq_plancherel` (lifting `hermite_diag_kernel_plancherel` to
   differences of finite positive Borel measures on `[0, ∞)`).
2. `evenHermiteConvDiff_l2_bound`: frequency-cutoff `L²` bound
   `‖G_m‖_{L²(ℝ)} ≤ (m! * Ω^m) * (3 ‖F_0‖_{L²(ℝ)} + 1)` for `Ω = √(2.6 k + 20 log B)`.
3. Elementary real power-series expansion and majorant for
   `Φ_±(t; x) = exp(∓ (γ_θ x² / 8)(2t + t²)) (1 + t)^{± 2k}` without complex analysis:
   `|c_m^±(x)| * ρ^m ≤ exp(19 k ρ)` for all `0 < ρ ≤ 1/2`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Even-Measure Hermite Convolution & Plancherel Identity -/

/-- Even root-coordinate Hermite convolution
    `G_m(μ)(x) = (1/2) ∫ ((r - x)^m φ(x - r) + (-r - x)^m φ(x + r)) dμ(u)` with `r = 2√u`. -/
noncomputable def evenHermiteConvMeasure (m : ℕ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : ℝ,
    ((rootCoord u - x) ^ m * gaussPdf (x - rootCoord u) +
     (-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)) ∂μ

lemma evenHermiteConvMeasure_zero (μ : Measure ℝ) (x : ℝ) :
    evenHermiteConvMeasure 0 μ x = evenGaussConvMeasure 1 μ x := by
  unfold evenHermiteConvMeasure evenGaussConvMeasure
  simp only [pow_zero, one_mul]

/-- Uniform bound on `|t|^m * gaussPdf t`: there exists `C_m ≥ 0` such that
    `|t|^m * gaussPdf t ≤ C_m * exp(-t^2 / 4)` for all `t : ℝ`. -/
lemma abs_pow_mul_gaussPdf_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ m * gaussPdf t ≤ C * Real.exp (-(t ^ 2) / 4) := by
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 4)),
    by positivity, fun t => ?_⟩
  unfold gaussPdf
  have hexp : Real.exp (-(t ^ 2) / 2) = Real.exp (-(t ^ 2) / 4) * Real.exp (-(t ^ 2) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpoly : |t| ^ m * Real.exp (-(t ^ 2) / 4) ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 4) := by
    have h1 : (|t| / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (|t| / 2) :=
      Real.pow_div_factorial_le_exp (|t| / 2) (by positivity) m
    have h2 : |t| / 2 ≤ t ^ 2 / 4 + 1 / 4 := by
      have : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at this; linarith
    have h3 : Real.exp (|t| / 2) * Real.exp (-(t ^ 2) / 4) ≤ Real.exp (1 / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : |t| ^ m / (2 ^ m * (m.factorial : ℝ)) ≤ Real.exp (|t| / 2) := by
      rw [div_pow] at h1; rwa [div_div] at h1
    have hpos : (0 : ℝ) < 2 ^ m * (m.factorial : ℝ) := by positivity
    have h6 : |t| ^ m * Real.exp (-(t ^ 2) / 4) / (2 ^ m * (m.factorial : ℝ)) ≤ Real.exp (1 / 4) := by
      calc _ = |t| ^ m / (2 ^ m * (m.factorial : ℝ)) * Real.exp (-(t ^ 2) / 4) := by ring
        _ ≤ Real.exp (|t| / 2) * Real.exp (-(t ^ 2) / 4) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ ≤ Real.exp (1 / 4) := h3
    exact ((div_le_iff₀ hpos).mp h6).trans_eq (mul_comm _ _)
  calc |t| ^ m * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ m * Real.exp (-(t ^ 2) / 4)) * Real.exp (-(t ^ 2) / 4) := by
        rw [hexp]; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 4)) * Real.exp (-(t ^ 2) / 4) := by
        gcongr

private lemma gaussPdf_pos'' (x : ℝ) : 0 < gaussPdf x := by
  unfold gaussPdf; positivity

lemma continuous_evenHermiteConvMeasure (m : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (evenHermiteConvMeasure m μ) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := abs_pow_mul_gaussPdf_le m
  unfold evenHermiteConvMeasure
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ : ℝ => 2 * C) ?_ ?_ (integrable_const _) ?_)
  · intro x; unfold gaussPdf rootCoord; exact (by fun_prop : Continuous _).aestronglyMeasurable
  · intro x; refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs]
    have h1 : |(rootCoord u - x) ^ m * gaussPdf (x - rootCoord u)| ≤ C := by
      rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg (gaussPdf_pos'' _).le]
      exact (hC_bd _).trans (mul_le_of_le_one_right hC_nn (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - rootCoord u)])))
    have h2 : |(-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)| ≤ C := by
      rw [abs_mul, abs_pow, show |-rootCoord u - x| = |x + rootCoord u| by
        rw [show -rootCoord u - x = -(x + rootCoord u) by ring, abs_neg],
        abs_of_nonneg (gaussPdf_pos'' _).le]
      exact (hC_bd _).trans (mul_le_of_le_one_right hC_nn (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x + rootCoord u)])))
    exact (abs_add_le _ _).trans (by linarith)
  · refine Filter.Eventually.of_forall fun u => ?_
    unfold gaussPdf rootCoord; fun_prop

lemma continuous_evenGaussConvMeasure_one (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (evenGaussConvMeasure 1 μ) := by
  have h := continuous_evenHermiteConvMeasure 0 μ
  have hEq : evenGaussConvMeasure 1 μ = evenHermiteConvMeasure 0 μ :=
    funext fun x => (evenHermiteConvMeasure_zero μ x).symm
  rwa [hEq]

set_option maxHeartbeats 400000 in
/-- Exact Hermite–Plancherel inner product for two finite positive Borel measures on `[0, ∞)`:
    `∫ x, G_m(μ₁)(x) * G_m(μ₂)(x) = (2π)⁻¹ ∫ ω, μ₁^(ω) μ₂^(ω) He_m(ω)² e^{-ω²}`. -/
theorem evenHermiteConvMeasure_inner_eq_plancherel (m : ℕ)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    Integrable (fun x : ℝ => evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₂ x) ∧
    Integrable (fun ω : ℝ => evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω *
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) ∧
    (∫ x : ℝ, evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₂ x) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω *
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := abs_pow_mul_gaussPdf_le m
  -- Define the symmetrized Hermite kernel `K(x, u) = (r - x)^m φ(x - r) + (-r - x)^m φ(x + r)`
  let K : ℝ → ℝ → ℝ := fun x u =>
    (rootCoord u - x) ^ m * gaussPdf (x - rootCoord u) +
    (-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)
  have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    dsimp only [K]; unfold rootCoord gaussPdf; fun_prop
  have hK_bd : ∀ x u : ℝ, |K x u| ≤ C * (Real.exp (-((x - rootCoord u) ^ 2) / 4) +
      Real.exp (-((x + rootCoord u) ^ 2) / 4)) := fun x u => by
    dsimp only [K]
    have h1 : |(rootCoord u - x) ^ m * gaussPdf (x - rootCoord u)| ≤
        C * Real.exp (-((x - rootCoord u) ^ 2) / 4) := by
      rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg (gaussPdf_pos'' _).le]
      exact hC_bd (x - rootCoord u)
    have h2 : |(-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)| ≤
        C * Real.exp (-((x + rootCoord u) ^ 2) / 4) := by
      rw [abs_mul, abs_pow, show |-rootCoord u - x| = |x + rootCoord u| by
        rw [show -rootCoord u - x = -(x + rootCoord u) by ring, abs_neg],
        abs_of_nonneg (gaussPdf_pos'' _).le]
      exact hC_bd (x + rootCoord u)
    calc |K x u| ≤ |(rootCoord u - x) ^ m * gaussPdf (x - rootCoord u)| +
          |(-rootCoord u - x) ^ m * gaussPdf (x + rootCoord u)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hK_unif : ∀ x u : ℝ, |K x u| ≤ 2 * C := fun x u => by
    have h1 : Real.exp (-((x - rootCoord u) ^ 2) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - rootCoord u)])
    have h2 : Real.exp (-((x + rootCoord u) ^ 2) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x + rootCoord u)])
    have h3 := hK_bd x u
    nlinarith [hC_nn]
  -- Product integrability of `(x, (u, v)) ↦ K x u * K x v` on `volume.prod (μ₁.prod μ₂)`:
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) => K q.1 q.2.1 * K q.1 q.2.2)
      (volume.prod (μ₁.prod μ₂)) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => K q.1 q.2.1 * K q.1 q.2.2)
        (volume.prod (μ₁.prod μ₂)) :=
      ((hK_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        (hK_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    have h1 : ∀ p : ℝ × ℝ, Integrable (fun x : ℝ => K x p.1 * K x p.2) volume := fun p => by
      have hdom : Integrable (fun x : ℝ => (2 * C) * (C * (Real.exp (-((x - rootCoord p.1) ^ 2) / 4) +
          Real.exp (-((x + rootCoord p.1) ^ 2) / 4)))) volume := by
        have hg : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 4)) volume := by
          have := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
          refine this.congr (Filter.Eventually.of_forall fun t => ?_); dsimp only; congr 1; ring
        have h1' : Integrable (fun x : ℝ => Real.exp (-((x - rootCoord p.1) ^ 2) / 4)) volume :=
          hg.comp_sub_right (rootCoord p.1)
        have h2' : Integrable (fun x : ℝ => Real.exp (-((x + rootCoord p.1) ^ 2) / 4)) volume :=
          hg.comp_add_right (rootCoord p.1)
        exact ((h1'.add h2').const_mul C).const_mul (2 * C)
      refine hdom.mono'
        (((hK_cont.comp (continuous_id.prodMk continuous_const)).mul
          (hK_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |K x p.1| * |K x p.2| ≤ |K x p.1| * (2 * C) :=
            mul_le_mul_of_nonneg_left (hK_unif x p.2) (abs_nonneg _)
        _ = (2 * C) * |K x p.1| := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK_bd x p.1) (by positivity)
    refine ⟨Filter.Eventually.of_forall h1, ?_⟩
    have hconst_bd : ∀ p : ℝ × ℝ, ∫ x : ℝ, ‖K x p.1 * K x p.2‖ ≤ 4 * C ^ 2 * (2 * Real.sqrt (4 * Real.pi)) := fun p => by
      have hg : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 4)) volume := by
        have := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
        refine this.congr (Filter.Eventually.of_forall fun t => ?_); dsimp only; congr 1; ring
      have hg_val : ∫ t : ℝ, Real.exp (-(t ^ 2) / 4) = Real.sqrt (4 * Real.pi) := by
        have hEq : (fun t : ℝ => Real.exp (-(t ^ 2) / 4)) = (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
          funext fun t => by congr 1; ring
        rw [hEq, integral_gaussian (1 / 4 : ℝ)]; congr 1; ring
      have h1' : Integrable (fun x : ℝ => Real.exp (-((x - rootCoord p.1) ^ 2) / 4)) volume :=
        hg.comp_sub_right (rootCoord p.1)
      have h2' : Integrable (fun x : ℝ => Real.exp (-((x + rootCoord p.1) ^ 2) / 4)) volume :=
        hg.comp_add_right (rootCoord p.1)
      calc ∫ x : ℝ, ‖K x p.1 * K x p.2‖
          ≤ ∫ x : ℝ, (2 * C) * (C * (Real.exp (-((x - rootCoord p.1) ^ 2) / 4) +
              Real.exp (-((x + rootCoord p.1) ^ 2) / 4))) := by
            refine integral_mono (h1 p).norm (((h1'.add h2').const_mul C).const_mul (2 * C)) fun x => ?_
            rw [Real.norm_eq_abs, abs_mul]
            calc |K x p.1| * |K x p.2| ≤ |K x p.1| * (2 * C) :=
                  mul_le_mul_of_nonneg_left (hK_unif x p.2) (abs_nonneg _)
              _ = (2 * C) * |K x p.1| := mul_comm _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left (hK_bd x p.1) (by positivity)
        _ = 2 * C ^ 2 * ((∫ x : ℝ, Real.exp (-((x - rootCoord p.1) ^ 2) / 4)) +
              (∫ x : ℝ, Real.exp (-((x + rootCoord p.1) ^ 2) / 4))) := by
            rw [integral_const_mul, integral_const_mul, integral_add h1' h2']; ring
        _ = 2 * C ^ 2 * (Real.sqrt (4 * Real.pi) + Real.sqrt (4 * Real.pi)) := by
            rw [MeasureTheory.integral_sub_right_eq_self (fun t => Real.exp (-(t ^ 2) / 4)) (rootCoord p.1),
              MeasureTheory.integral_add_right_eq_self (fun t => Real.exp (-(t ^ 2) / 4)) (rootCoord p.1), hg_val]
        _ ≤ 4 * C ^ 2 * (2 * Real.sqrt (4 * Real.pi)) := by nlinarith [Real.sqrt_nonneg (4 * Real.pi)]
    refine (integrable_const (4 * C ^ 2 * (2 * Real.sqrt (4 * Real.pi)))).mono' ?_ ?_
    · have hmeas_swap : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => ‖K q.2 q.1.1 * K q.2 q.1.2‖)
          ((μ₁.prod μ₂).prod volume) :=
        (((hK_cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
          (hK_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).norm).aestronglyMeasurable
      exact hmeas_swap.integral_prod_right'
    · exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hconst_bd p
  -- Express `evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₂ x` as `(1/4) ∫ K x p.1 * K x p.2 d(μ₁.prod μ₂)`:
  have hpt_x : ∀ x : ℝ, evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₂ x =
      (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, K x p.1 * K x p.2 ∂(μ₁.prod μ₂) := fun x => by
    unfold evenHermiteConvMeasure
    have hK_int₁ : Integrable (fun u : ℝ => K x u) μ₁ :=
      (integrable_const (2 * C)).mono'
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hK_unif x u)
    have hK_int₂ : Integrable (fun v : ℝ => K x v) μ₂ :=
      (integrable_const (2 * C)).mono'
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hK_unif x v)
    rw [integral_prod_mul (f := fun u => K x u) (g := fun v => K x v)]
    ring
  have hint_x : Integrable (fun x : ℝ => evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₂ x) := by
    simp_rw [hpt_x]
    exact hprod_int.integral_prod_left.const_mul (1 / 4 : ℝ)
  -- Fourier-side integrability:
  have hM1 : ∀ ω : ℝ, |evenFourierMeasure μ₁ ω| ≤ (μ₁ univ).toReal := fun ω => by
    unfold evenFourierMeasure
    calc |∫ u : ℝ, Real.cos (ω * rootCoord u) ∂μ₁|
        ≤ ∫ u : ℝ, |Real.cos (ω * rootCoord u)| ∂μ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ _u : ℝ, (1 : ℝ) ∂μ₁ :=
          integral_mono (integrable_cos_rootCoord_measure μ₁ ω).abs (integrable_const 1)
            fun u => Real.abs_cos_le_one _
      _ = (μ₁ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
  have hM2 : ∀ ω : ℝ, |evenFourierMeasure μ₂ ω| ≤ (μ₂ univ).toReal := fun ω => by
    unfold evenFourierMeasure
    calc |∫ u : ℝ, Real.cos (ω * rootCoord u) ∂μ₂|
        ≤ ∫ u : ℝ, |Real.cos (ω * rootCoord u)| ∂μ₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _u : ℝ, (1 : ℝ) ∂μ₂ :=
          integral_mono (integrable_cos_rootCoord_measure μ₂ ω).abs (integrable_const 1)
            fun u => Real.abs_cos_le_one _
      _ = (μ₂ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
  have hF_prod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      Real.cos (q.1 * rootCoord q.2.1) * Real.cos (q.1 * rootCoord q.2.2) *
        probHermite m q.1 ^ 2 * Real.exp (-(q.1 ^ 2)))
      (volume.prod (μ₁.prod μ₂)) := by
    have hcont_F : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        Real.cos (q.1 * rootCoord q.2.1) * Real.cos (q.1 * rootCoord q.2.2) *
          probHermite m q.1 ^ 2 * Real.exp (-(q.1 ^ 2))) := by
      unfold rootCoord
      exact ((((Real.continuous_cos.comp (continuous_fst.mul (continuous_const.mul (Real.continuous_sqrt.comp (continuous_fst.comp continuous_snd))))).mul
        (Real.continuous_cos.comp (continuous_fst.mul (continuous_const.mul (Real.continuous_sqrt.comp (continuous_snd.comp continuous_snd)))))).mul
        ((continuous_probHermite m).comp continuous_fst |>.pow 2)).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg)))
    have hdom_ω : Integrable (fun ω : ℝ => probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) volume := by
      have h := integrable_hermite_fourier_pair m m 0 0
      refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [hermiteTrig, sq]
    have hdom_prod : Integrable (fun q : ℝ × (ℝ × ℝ) => probHermite m q.1 ^ 2 * Real.exp (-(q.1 ^ 2)))
        (volume.prod (μ₁.prod μ₂)) :=
      hdom_ω.comp_fst (μ := volume) (ν := μ₁.prod μ₂)
    refine hdom_prod.mono' hcont_F.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (probHermite m q.1)),
      abs_of_nonneg (Real.exp_pos _).le]
    have h1 := Real.abs_cos_le_one (q.1 * rootCoord q.2.1)
    have h2 := Real.abs_cos_le_one (q.1 * rootCoord q.2.2)
    have h3 : |Real.cos (q.1 * rootCoord q.2.1)| * |Real.cos (q.1 * rootCoord q.2.2)| ≤ 1 := by
      nlinarith [abs_nonneg (Real.cos (q.1 * rootCoord q.2.1))]
    calc |Real.cos (q.1 * rootCoord q.2.1)| * |Real.cos (q.1 * rootCoord q.2.2)| *
          probHermite m q.1 ^ 2 * Real.exp (-(q.1 ^ 2))
        ≤ 1 * probHermite m q.1 ^ 2 * Real.exp (-(q.1 ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (Real.exp_pos _).le
      _ = probHermite m q.1 ^ 2 * Real.exp (-(q.1 ^ 2)) := by ring
  have hpt_ω : ∀ ω : ℝ, evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω *
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) =
      ∫ p : ℝ × ℝ, Real.cos (ω * rootCoord p.1) * Real.cos (ω * rootCoord p.2) *
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) ∂(μ₁.prod μ₂) := fun ω => by
    unfold evenFourierMeasure
    rw [← integral_prod_mul (f := fun u => Real.cos (ω * rootCoord u))
      (g := fun v => Real.cos (ω * rootCoord v)), mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  have hint_ω : Integrable (fun ω : ℝ => evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω *
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) := by
    simp_rw [hpt_ω]
    exact hF_prod_int.integral_prod_left
  refine ⟨hint_x, hint_ω, ?_⟩
  -- Swap integrals via Fubini and apply `hermite_diag_kernel_plancherel` on each pair `(p.1, p.2)`:
  simp_rw [hpt_x, hpt_ω]
  have hswap1 := integral_integral_swap (f := fun x (p : ℝ × ℝ) => K x p.1 * K x p.2) hprod_int
  have hswap2 := integral_integral_swap (f := fun ω (p : ℝ × ℝ) =>
    Real.cos (ω * rootCoord p.1) * Real.cos (ω * rootCoord p.2) * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) hF_prod_int
  rw [integral_const_mul, hswap1, hswap2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  set r := rootCoord p.1
  set s := rootCoord p.2
  have hexp_K : ∀ x : ℝ, K x p.1 * K x p.2 =
      ((r - x) ^ m * gaussPdf (x - r) * ((s - x) ^ m * gaussPdf (x - s)) +
       (r - x) ^ m * gaussPdf (x - r) * ((-s - x) ^ m * gaussPdf (x - (-s)))) +
      ((-r - x) ^ m * gaussPdf (x - (-r)) * ((s - x) ^ m * gaussPdf (x - s)) +
       (-r - x) ^ m * gaussPdf (x - (-r)) * ((-s - x) ^ m * gaussPdf (x - (-s)))) := fun x => by
    dsimp only [K, r, s]; simp only [sub_neg_eq_add]; ring
  have hint_pair : ∀ a b : ℝ, Integrable (fun x : ℝ =>
      (a - x) ^ m * gaussPdf (x - a) * ((b - x) ^ m * gaussPdf (x - b))) volume := fun a b => by
    have hg : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 4)) volume := by
      have := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
      refine this.congr (Filter.Eventually.of_forall fun t => ?_); dsimp only; congr 1; ring
    have hdom : Integrable (fun x : ℝ => C ^ 2 * Real.exp (-((x - a) ^ 2) / 4)) volume :=
      (hg.comp_sub_right a).const_mul (C ^ 2)
    refine hdom.mono' (by unfold gaussPdf; fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_sub_comm a x, abs_sub_comm b x,
      abs_of_nonneg (gaussPdf_pos'' _).le, abs_of_nonneg (gaussPdf_pos'' _).le]
    have ha := hC_bd (x - a)
    have hb := (hC_bd (x - b)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - b)])) hC_nn)
    rw [mul_one] at hb
    calc |x - a| ^ m * gaussPdf (x - a) * (|x - b| ^ m * gaussPdf (x - b))
        ≤ (C * Real.exp (-((x - a) ^ 2) / 4)) * C :=
          mul_le_mul ha hb (mul_nonneg (pow_nonneg (abs_nonneg _) _) (gaussPdf_pos'' _).le) (by positivity)
      _ = C ^ 2 * Real.exp (-((x - a) ^ 2) / 4) := by ring
  simp_rw [hexp_K]
  have hint12 : Integrable (fun x : ℝ =>
      (r - x) ^ m * gaussPdf (x - r) * ((s - x) ^ m * gaussPdf (x - s)) +
      (r - x) ^ m * gaussPdf (x - r) * ((-s - x) ^ m * gaussPdf (x - -s))) volume :=
    (hint_pair r s).add (hint_pair r (-s))
  have hint34 : Integrable (fun x : ℝ =>
      (-r - x) ^ m * gaussPdf (x - -r) * ((s - x) ^ m * gaussPdf (x - s)) +
      (-r - x) ^ m * gaussPdf (x - -r) * ((-s - x) ^ m * gaussPdf (x - -s))) volume :=
    (hint_pair (-r) s).add (hint_pair (-r) (-s))
  rw [integral_add hint12 hint34,
    integral_add (hint_pair r s) (hint_pair r (-s)),
    integral_add (hint_pair (-r) s) (hint_pair (-r) (-s)),
    hermite_diag_kernel_plancherel m r s, hermite_diag_kernel_plancherel m r (-s),
    hermite_diag_kernel_plancherel m (-r) s, hermite_diag_kernel_plancherel m (-r) (-s)]
  have hfi : ∀ d : ℝ, Integrable (fun ω : ℝ => probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * d)) volume := fun d => by
    have h := integrable_hermite_fourier_pair m m 0 d
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [hermiteTrig, sq]
  have hfi12 : Integrable (fun ω : ℝ =>
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (s - r)) +
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (-s - r))) volume :=
    (hfi (s - r)).add (hfi (-s - r))
  have hfi34 : Integrable (fun ω : ℝ =>
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (s - -r)) +
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (-s - -r))) volume :=
    (hfi (s - -r)).add (hfi (-s - -r))
  rw [← mul_add, ← mul_add, ← mul_add, ← integral_add (hfi (s - r)) (hfi (-s - r)),
    ← integral_add (hfi (s - (-r))) (hfi (-s - (-r))),
    ← integral_add hfi12 hfi34,
    ← mul_assoc, mul_comm (1 / 4 : ℝ) (2 * Real.pi)⁻¹, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hcos : Real.cos (ω * (s - r)) + Real.cos (ω * (-s - r)) +
      (Real.cos (ω * (s - -r)) + Real.cos (ω * (-s - -r))) =
      4 * (Real.cos (ω * r) * Real.cos (ω * s)) := by
    have h1 : ω * (-s - r) = -(ω * (s + r)) := by ring
    have h2 : ω * (s - -r) = ω * (s + r) := by ring
    have h3 : ω * (-s - -r) = -(ω * (s - r)) := by ring
    rw [h1, h2, h3, Real.cos_neg, Real.cos_neg]
    have ha : Real.cos (ω * (s - r)) = Real.cos (ω * s) * Real.cos (ω * r) + Real.sin (ω * s) * Real.sin (ω * r) := by
      rw [mul_sub, Real.cos_sub]
    have hb : Real.cos (ω * (s + r)) = Real.cos (ω * s) * Real.cos (ω * r) - Real.sin (ω * s) * Real.sin (ω * r) := by
      rw [mul_add, Real.cos_add]
    linarith
  calc (1 / 4 : ℝ) * ((probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (s - r)) +
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (-s - r))) +
       (probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (s - -r)) +
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (-s - -r))))
      = (1 / 4 : ℝ) * (probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) *
        (Real.cos (ω * (s - r)) + Real.cos (ω * (-s - r)) +
         (Real.cos (ω * (s - -r)) + Real.cos (ω * (-s - -r))))) := by ring
    _ = _ := by rw [hcos]; ring

/-- Plancherel `L²` identity for the difference `G_m = evenHermiteConvMeasure m μ₁ - evenHermiteConvMeasure m μ₂`. -/
theorem evenHermiteConvDiff_l2_eq_plancherel (m : ℕ)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    Integrable (fun x : ℝ => (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x) ^ 2) ∧
    Integrable (fun ω : ℝ => (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) ∧
    (∫ x : ℝ, (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x) ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) := by
  have h11 := evenHermiteConvMeasure_inner_eq_plancherel m μ₁ μ₁
  have h12 := evenHermiteConvMeasure_inner_eq_plancherel m μ₁ μ₂
  have h21 := evenHermiteConvMeasure_inner_eq_plancherel m μ₂ μ₁
  have h22 := evenHermiteConvMeasure_inner_eq_plancherel m μ₂ μ₂
  have hx : ∀ x : ℝ, (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x) ^ 2 =
      (evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₁ x -
       evenHermiteConvMeasure m μ₁ x * evenHermiteConvMeasure m μ₂ x) -
      (evenHermiteConvMeasure m μ₂ x * evenHermiteConvMeasure m μ₁ x -
       evenHermiteConvMeasure m μ₂ x * evenHermiteConvMeasure m μ₂ x) := fun x => by ring
  have hω : ∀ ω : ℝ, (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) =
      (evenFourierMeasure μ₁ ω * evenFourierMeasure μ₁ ω * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) -
       evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) -
      (evenFourierMeasure μ₂ ω * evenFourierMeasure μ₁ ω * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) -
       evenFourierMeasure μ₂ ω * evenFourierMeasure μ₂ ω * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) :=
    fun ω => by ring
  have hint_x : Integrable (fun x : ℝ => (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x) ^ 2) := by
    simp_rw [hx]; exact (h11.1.sub h12.1).sub (h21.1.sub h22.1)
  have hint_ω : Integrable (fun ω : ℝ => (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
      probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))) := by
    simp_rw [hω]; exact (h11.2.1.sub h12.2.1).sub (h21.2.1.sub h22.2.1)
  refine ⟨hint_x, hint_ω, ?_⟩
  simp_rw [hx, hω]
  have ix1 := integral_sub (h11.1.sub h12.1) (h21.1.sub h22.1)
  have ix2 := integral_sub h11.1 h12.1
  have ix3 := integral_sub h21.1 h22.1
  have iω1 := integral_sub (h11.2.1.sub h12.2.1) (h21.2.1.sub h22.2.1)
  have iω2 := integral_sub h11.2.1 h12.2.1
  have iω3 := integral_sub h21.2.1 h22.2.1
  dsimp only [Pi.sub_apply] at ix1 ix2 ix3 iω1 iω2 iω3
  rw [ix1, ix2, ix3, iω1, iω2, iω3, h11.2.2, h12.2.2, h21.2.2, h22.2.2]; ring

/-! ## 2. Frequency-Cutoff `L²` Bound on `G_m` -/

/-- Pointwise Hermite estimate given a cutoff with controlled Fourier tail. -/
private lemma evenHermiteConvDiff_pt_bound (m : ℕ) {Ω F : ℝ}
    (hΩ_pos : 0 < Ω) (hΩ_sq_ge : 400 ≤ Ω ^ 2)
    (hF_tail : F ^ 2 * Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10) (ω : ℝ) :
    F ^ 2 * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) ≤
      ((m.factorial : ℝ) * Ω ^ m) ^ 2 *
        (9 * (F ^ 2 * Real.exp (-(ω ^ 2))) + (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) := by
  set A : ℝ := ((m.factorial : ℝ) * Ω ^ m) ^ 2
  have hA_nn : 0 ≤ A := sq_nonneg _
  have hHe := probHermite_cauchy_bound m ω (inv_pos.mpr hΩ_pos)
  rw [inv_pow, div_inv_eq_mul] at hHe
  have hHe_sq : probHermite m ω ^ 2 ≤ A * Real.exp (2 * |ω| / Ω + 1 / Ω ^ 2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hHe 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq
    refine hsq.trans_eq ?_
    dsimp only [A]; congr 2; push_cast; field_simp
  by_cases hω : |ω| ≤ Ω
  · have hexp9 : Real.exp (2 * |ω| / Ω + 1 / Ω ^ 2) ≤ 9 := by
      have h1 : 2 * |ω| / Ω + 1 / Ω ^ 2 ≤ 2 + 1 / 400 := by
        have ha : 2 * |ω| / Ω ≤ 2 := by rw [div_le_iff₀ hΩ_pos]; linarith
        have hb : 1 / Ω ^ 2 ≤ 1 / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h2 : Real.exp (2 + 1 / 400 : ℝ) ≤ 9 := by
        have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have h2a : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h2b : Real.exp (1 / 400 : ℝ) ≤ 101 / 100 := by
          have := Real.add_one_le_exp (-(1 / 400 : ℝ))
          rw [Real.exp_neg] at this
          have := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp (show (399 / 400 : ℝ) ≤ (Real.exp (1 / 400 : ℝ))⁻¹ by linarith)
          linarith
        have hsplit : Real.exp (2 + 1 / 400 : ℝ) = Real.exp 2 * Real.exp (1 / 400 : ℝ) := Real.exp_add _ _
        rw [hsplit, h2a]
        have hsq : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
        nlinarith [Real.exp_pos (1 / 400 : ℝ)]
      exact (Real.exp_le_exp.mpr h1).trans h2
    have htail_nn : 0 ≤ (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2) := by positivity
    calc F ^ 2 * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))
        ≤ F ^ 2 * (A * 9) * Real.exp (-(ω ^ 2)) := by
          gcongr; exact hHe_sq.trans (mul_le_mul_of_nonneg_left hexp9 hA_nn)
      _ = A * (9 * (F ^ 2 * Real.exp (-(ω ^ 2)))) := by ring
      _ ≤ A * (9 * (F ^ 2 * Real.exp (-(ω ^ 2))) + (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn) hA_nn
  · push_neg at hω
    have hω_sq : Ω ^ 2 ≤ ω ^ 2 := by
      have := pow_le_pow_left₀ hΩ_pos.le hω.le 2; rwa [sq_abs] at this
    have hexp_tail : 2 * |ω| / Ω + 1 / Ω ^ 2 - ω ^ 2 ≤ -(97 / 100 : ℝ) * Ω ^ 2 - (1 / 50 : ℝ) * ω ^ 2 := by
      have ha : 2 * |ω| / Ω ≤ (1 / 200 : ℝ) * ω ^ 2 := by
        have h1 : 2 * |ω| ≤ 2 * (ω ^ 2 / Ω) := by
          have : |ω| * Ω ≤ ω ^ 2 := by
            have : |ω| * Ω ≤ |ω| * |ω| := mul_le_mul_of_nonneg_left hω.le (abs_nonneg _)
            rwa [← sq, sq_abs] at this
          rw [mul_div_assoc', le_div_iff₀ hΩ_pos]; linarith
        have h2 : 2 * |ω| / Ω ≤ 2 * ω ^ 2 / Ω ^ 2 := by
          rw [div_le_iff₀ hΩ_pos]
          calc 2 * |ω| ≤ 2 * (ω ^ 2 / Ω) := h1
            _ = 2 * ω ^ 2 / Ω ^ 2 * Ω := by field_simp
        have h3 : 2 * ω ^ 2 / Ω ^ 2 ≤ (1 / 200 : ℝ) * ω ^ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ω]
        linarith
      have hb : 1 / Ω ^ 2 ≤ (1 / 400 : ℝ) * ω ^ 2 := by
        have h1 : 1 / Ω ^ 2 ≤ 1 / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2 : (1 : ℝ) ≤ ω ^ 2 := by linarith
        nlinarith
      linarith
    have hterm1_nn : 0 ≤ 9 * (F ^ 2 * Real.exp (-(ω ^ 2))) := by positivity
    calc F ^ 2 * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))
        ≤ F ^ 2 * (A * Real.exp (2 * |ω| / Ω + 1 / Ω ^ 2)) * Real.exp (-(ω ^ 2)) := by gcongr
      _ = A * (F ^ 2 * Real.exp (2 * |ω| / Ω + 1 / Ω ^ 2 - ω ^ 2)) := by
          rw [sub_eq_add_neg, Real.exp_add (2 * |ω| / Ω + 1 / Ω ^ 2)]; ring
      _ ≤ A * (F ^ 2 *
            (Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2))) := by
          rw [← Real.exp_add]; gcongr; linarith
      _ = A * ((F ^ 2 * Real.exp (-(97 / 100 : ℝ) * Ω ^ 2)) *
            Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) := by ring
      _ ≤ A * ((1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) := by gcongr
      _ ≤ A * (9 * (F ^ 2 * Real.exp (-(ω ^ 2))) + (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hterm1_nn) hA_nn

/-- Frequency-cutoff Hermite estimate for any finite pair of measures whose
sum of masses obeys the Gaussian-tail bound at the selected cutoff. -/
theorem evenHermiteConvDiff_l2_bound_of_frequency_cutoff (m : ℕ) {Ω : ℝ}
    (hΩ_pos : 0 < Ω) (hΩ_sq_ge : 400 ≤ Ω ^ 2)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hM : ((μ₁ univ).toReal + (μ₂ univ).toReal) ^ 2 *
      Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10) :
    ∫ x : ℝ, (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x) ^ 2 ≤
      ((m.factorial : ℝ) * Ω ^ m) ^ 2 *
        (9 * (∫ x : ℝ, (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) ^ 2) + 1) := by
  have hpl_m := evenHermiteConvDiff_l2_eq_plancherel m μ₁ μ₂
  have hpl_0 := evenHermiteConvDiff_l2_eq_plancherel 0 μ₁ μ₂
  have hF0_eq : ∫ x : ℝ, (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
        Real.exp (-(ω ^ 2)) := by
    have h0 := hpl_0.2.2
    simp_rw [evenHermiteConvMeasure_zero] at h0
    simp only [probHermite, one_pow, mul_one] at h0
    exact h0
  rw [hpl_m.2.2, hF0_eq]
  set A : ℝ := ((m.factorial : ℝ) * Ω ^ m) ^ 2
  have hF_bd : ∀ ω : ℝ, |evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω| ≤
      (μ₁ univ).toReal + (μ₂ univ).toReal := fun ω => by
    have h1 : |evenFourierMeasure μ₁ ω| ≤ (μ₁ univ).toReal := by
      unfold evenFourierMeasure
      calc |∫ u : ℝ, Real.cos (ω * rootCoord u) ∂μ₁|
          ≤ ∫ u : ℝ, |Real.cos (ω * rootCoord u)| ∂μ₁ := abs_integral_le_integral_abs
        _ ≤ ∫ _u : ℝ, (1 : ℝ) ∂μ₁ :=
            integral_mono (integrable_cos_rootCoord_measure μ₁ ω).abs (integrable_const 1)
              fun u => Real.abs_cos_le_one _
        _ = (μ₁ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
    have h2 : |evenFourierMeasure μ₂ ω| ≤ (μ₂ univ).toReal := by
      unfold evenFourierMeasure
      calc |∫ u : ℝ, Real.cos (ω * rootCoord u) ∂μ₂|
          ≤ ∫ u : ℝ, |Real.cos (ω * rootCoord u)| ∂μ₂ := abs_integral_le_integral_abs
        _ ≤ ∫ _u : ℝ, (1 : ℝ) ∂μ₂ :=
            integral_mono (integrable_cos_rootCoord_measure μ₂ ω).abs (integrable_const 1)
              fun u => Real.abs_cos_le_one _
        _ = (μ₂ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
    linarith [abs_sub (evenFourierMeasure μ₁ ω) (evenFourierMeasure μ₂ ω)]
  have hF_tail (ω : ℝ) : (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
      Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10 := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans hM
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF_bd ω) 2
  have hpt : ∀ ω : ℝ,
      (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) ≤
      A * (9 * ((evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * Real.exp (-(ω ^ 2))) +
        (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) := fun ω =>
    evenHermiteConvDiff_pt_bound m hΩ_pos hΩ_sq_ge (hF_tail ω) ω
  -- Integrate `hpt` over `ℝ`:
  have h0_int : Integrable (fun ω : ℝ => (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
      Real.exp (-(ω ^ 2))) volume := by
    have h := hpl_0.2.1; simp only [probHermite, one_pow, mul_one] at h; exact h
  have hgauss_int : Integrable (fun ω : ℝ => (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 50 by norm_num)).const_mul (1 / 10 : ℝ)
  have hgauss_val : ∫ ω : ℝ, (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2) ≤ 2 * Real.pi := by
    rw [integral_const_mul, integral_gaussian (1 / 50 : ℝ)]
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_three]
    have h1 : Real.sqrt (Real.pi / (1 / 50 : ℝ)) ≤ 20 * Real.pi := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    linarith
  have hint_le := integral_mono hpl_m.2.1 ((h0_int.const_mul 9).add hgauss_int |>.const_mul A) hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_add (h0_int.const_mul 9) hgauss_int, integral_const_mul] at hint_le
  set I0 : ℝ := ∫ ω : ℝ, (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * Real.exp (-(ω ^ 2))
  set I1 : ℝ := ∫ ω : ℝ, (1 / 10 : ℝ) * Real.exp (-(1 / 50 : ℝ) * ω ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)
  have htail_le : (2 * Real.pi)⁻¹ * I1 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hgauss_val
  calc (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 *
        probHermite m ω ^ 2 * Real.exp (-(ω ^ 2))
      ≤ (2 * Real.pi)⁻¹ * (A * (9 * I0 + I1)) := hmul
    _ = A * (9 * ((2 * Real.pi)⁻¹ * I0) + (2 * Real.pi)⁻¹ * I1) := by ring
    _ ≤ A * (9 * ((2 * Real.pi)⁻¹ * I0) + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add_right htail_le _) (sq_nonneg _)

/-- Frequency-cutoff `L²` bound for `G_m = evenHermiteConvMeasure m μ₁ - evenHermiteConvMeasure m μ₂`:
    with `Ω = √(2.6 k + 20 log B)`, if `(μ₁ univ).toReal + (μ₂ univ).toReal ≤ 260 B * exp(1.25 k)`
    and `B ≥ 10^9`, then
    `∫ G_m(x)^2 dx ≤ (m! * Ω^m)^2 * (9 * ∫ F_0(x)^2 dx + 1)`. -/
theorem evenHermiteConvDiff_l2_bound (m : ℕ) {B : ℝ} (hB : (10 : ℝ) ^ 9 ≤ B)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hM : (μ₁ univ).toReal + (μ₂ univ).toReal ≤ 260 * B * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ))) :
    let k := gammaWeightK B
    let Ω := Real.sqrt ((13 / 5 : ℝ) * (k : ℝ) + 20 * Real.log B)
    ∫ x : ℝ, (evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x) ^ 2 ≤
      ((m.factorial : ℝ) * Ω ^ m) ^ 2 *
        (9 * (∫ x : ℝ, (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) ^ 2) + 1) := by
  intro k Ω
  have hB_pos : 0 < B := by positivity
  have hlogB : 20 ≤ Real.log B := by
    have h1 : Real.exp 20 ≤ B := by
      have he : Real.exp 1 < 14 / 5 := by linarith [Real.exp_one_lt_d9]
      have h20 : Real.exp 20 = ((Real.exp 1) ^ 5) ^ 4 := by
        rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
      have h5 : (Real.exp 1) ^ 5 ≤ 173 := by
        calc (Real.exp 1) ^ 5 ≤ (14 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 5
          _ ≤ 173 := by norm_num
      have h4 : ((Real.exp 1) ^ 5) ^ 4 ≤ (10 : ℝ) ^ 9 := by
        calc ((Real.exp 1) ^ 5) ^ 4 ≤ (173 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h5 4
          _ ≤ (10 : ℝ) ^ 9 := by norm_num
      linarith
    rwa [Real.le_log_iff_exp_le hB_pos]
  have hΩ_sq : Ω ^ 2 = (13 / 5 : ℝ) * (k : ℝ) + 20 * Real.log B :=
    Real.sq_sqrt (by positivity)
  have hΩ_sq_ge : 400 ≤ Ω ^ 2 := by rw [hΩ_sq]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr (by positivity)
  refine evenHermiteConvDiff_l2_bound_of_frequency_cutoff m hΩ_pos hΩ_sq_ge μ₁ μ₂ ?_
  have hM_sq : ((μ₁ univ).toReal + (μ₂ univ).toReal) ^ 2 ≤
      (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (μ₁ univ).toReal + (μ₂ univ).toReal) hM 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    refine hsq.trans_eq ?_
    congr 2
    ring
  have hcrush : (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10 := by
    have hexp_comb : Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤
        Real.exp (-(19 : ℝ) * Real.log B) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      rw [hΩ_sq]; nlinarith [Nat.cast_nonneg (α := ℝ) k, hlogB]
    have hB19 : Real.exp (-(19 : ℝ) * Real.log B) = (B ^ (19 : ℕ))⁻¹ := by
      rw [neg_mul, Real.exp_neg, show (19 : ℝ) * Real.log B = ((19 : ℕ) : ℝ) * Real.log B by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hB_pos 19)]
    have hB17 : (260 : ℝ) ^ 2 * 10 ≤ B ^ (17 : ℕ) := by
      have h1 : (10 : ℝ) ^ 9 ≤ B ^ (1 : ℕ) := by simpa using hB
      have h2 : B ^ (1 : ℕ) ≤ B ^ (17 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
      norm_num at h1 ⊢; linarith
    calc (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(97 / 100 : ℝ) * Ω ^ 2)
        = (260 * B) ^ 2 * (Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(97 / 100 : ℝ) * Ω ^ 2)) := by ring
      _ ≤ (260 * B) ^ 2 * (B ^ (19 : ℕ))⁻¹ := by
          rw [← hB19]; exact mul_le_mul_of_nonneg_left hexp_comb (sq_nonneg _)
      _ = 260 ^ 2 / B ^ (17 : ℕ) := by
          rw [mul_pow, ← div_eq_mul_inv]
          have hBne : B ≠ 0 := hB_pos.ne'
          field_simp
      _ ≤ 1 / 10 := by rw [div_le_iff₀ (pow_pos hB_pos 17)]; linarith
  exact (mul_le_mul_of_nonneg_right hM_sq (Real.exp_pos _).le).trans hcrush

/-! ## 3. Elementary Real Power-Series Expansion & Majorant for `Φ_±(t; x)` -/

/-- Recursive coefficients of `(1 - r)^{-n} = ∑_{j ≥ 0} negBinomCoeff n j * r^j`. -/
def negBinomCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j => ∑ i ∈ Finset.range (j + 1), negBinomCoeff n i

/-- `HasSum` for `(1 - r)⁻¹ ^ n` when `|r| < 1`. -/
lemma hasSum_negBinomCoeff (n : ℕ) :
    ∀ {r : ℝ}, |r| < 1 → HasSum (fun j : ℕ => (negBinomCoeff n j : ℝ) * r ^ j) ((1 - r)⁻¹ ^ n) := by
  induction n with
  | zero =>
    intro r _
    rw [pow_zero]
    have h := hasSum_single (0 : ℕ) (f := fun j : ℕ => (negBinomCoeff 0 j : ℝ) * r ^ j)
      (fun j hj => by cases j with | zero => exact absurd rfl hj | succ j' => simp [negBinomCoeff])
    simpa [negBinomCoeff] using h
  | succ n ih =>
    intro r hr
    have hr_abs : |(|r|)| < 1 := by rwa [abs_abs]
    have hsn : Summable (fun j : ℕ => ‖(negBinomCoeff n j : ℝ) * r ^ j‖) := by
      have h := (ih hr_abs).summable
      refine h.congr fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have hsg : Summable (fun j : ℕ => ‖r ^ j‖) := by
      have h := (hasSum_geometric_of_abs_lt_one hr_abs).summable
      refine h.congr fun j => ?_
      rw [Real.norm_eq_abs, abs_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm hsn hsg
    rw [(ih hr).tsum_eq, (hasSum_geometric_of_abs_lt_one hr).tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun j => ?_
    simp only [negBinomCoeff, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi_le]

/-- Coefficients of `exp(a t + b t^2) = ∑_{m ≥ 0} expQuadCoeff a b m * t^m`. -/
noncomputable def expQuadCoeff (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (m / 2 + 1),
    (a ^ (m - 2 * l) / ((m - 2 * l).factorial : ℝ)) * (b ^ l / (l.factorial : ℝ))

private lemma real_hasSum_exp' (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_expQuadCoeff (a b t : ℝ) :
    HasSum (fun m : ℕ => expQuadCoeff a b m * t ^ m) (Real.exp (a * t + b * t ^ 2)) := by
  let f : ℕ → ℝ := fun j => (a * t) ^ j / (j.factorial : ℝ)
  let g : ℕ → ℝ := fun j => if j % 2 = 0 then (b * t ^ 2) ^ (j / 2) / ((j / 2).factorial : ℝ) else 0
  have hf_sum : HasSum f (Real.exp (a * t)) := real_hasSum_exp' (a * t)
  have hf_norm : Summable (fun j => ‖f j‖) := by
    have h := (real_hasSum_exp' (|a * t|)).summable
    refine h.congr fun j => ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hg_sum : HasSum g (Real.exp (b * t ^ 2)) := by
    have h := real_hasSum_exp' (b * t ^ 2)
    have hinj : Function.Injective (fun l : ℕ => 2 * l) := fun _ _ h => by dsimp only at h; omega
    refine (Function.Injective.hasSum_iff hinj (f := g) (fun j hj => by
      dsimp only [g]; split_ifs with h2
      · exfalso; exact hj ⟨j / 2, by dsimp only; omega⟩
      · rfl)).mp ?_
    refine h.congr_fun fun l => ?_
    dsimp only [g, Function.comp_apply]
    have hmod : (2 * l) % 2 = 0 := by omega
    have hdiv : (2 * l) / 2 = l := by omega
    rw [if_pos hmod, hdiv]
  have hg_norm : Summable (fun j => ‖g j‖) := by
    have h := real_hasSum_exp' (|b * t ^ 2|)
    have hinj : Function.Injective (fun l : ℕ => 2 * l) := fun _ _ h => by dsimp only at h; omega
    have hcomp : HasSum (fun j => ‖g j‖) (Real.exp (|b * t ^ 2|)) := by
      refine (Function.Injective.hasSum_iff hinj (f := fun j => ‖g j‖) (fun j hj => by
        dsimp only [g]; split_ifs with h2
        · exfalso; exact hj ⟨j / 2, by dsimp only; omega⟩
        · simp)).mp ?_
      refine h.congr_fun fun l => ?_
      dsimp only [g, Function.comp_apply]
      have hmod : (2 * l) % 2 = 0 := by omega
      have hdiv : (2 * l) / 2 = l := by omega
      rw [if_pos hmod, hdiv, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact hcomp.summable
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, ← Real.exp_add] at hprod
  refine hprod.congr_fun fun m => ?_
  -- Match `∑ k ∈ range (m+1), f k * g (m - k)` with `expQuadCoeff a b m * t^m`:
  dsimp only [f, g, expQuadCoeff]
  rw [Finset.sum_mul]
  have hfilt : ∑ k ∈ Finset.range (m + 1),
      (a * t) ^ k / (k.factorial : ℝ) *
        (if (m - k) % 2 = 0 then (b * t ^ 2) ^ ((m - k) / 2) / (((m - k) / 2).factorial : ℝ) else 0) =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => (m - k) % 2 = 0),
        (a * t) ^ k / (k.factorial : ℝ) *
          ((b * t ^ 2) ^ ((m - k) / 2) / (((m - k) / 2).factorial : ℝ)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [hfilt]
  have hbij : (Finset.range (m + 1)).filter (fun k => (m - k) % 2 = 0) =
      (Finset.range (m / 2 + 1)).image (fun l => m - 2 * l) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hev⟩; exact ⟨(m - k) / 2, by omega, by omega⟩
    · rintro ⟨l, hl, rfl⟩; omega
  rw [hbij, Finset.sum_image (fun l1 hl1 l2 hl2 h => by
    have h1 := Finset.mem_range.mp hl1; have h2 := Finset.mem_range.mp hl2; omega)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl_le : 2 * l ≤ m := by have := Finset.mem_range.mp hl; omega
  have hsub : (m - (m - 2 * l)) / 2 = l := by omega
  have htm : t ^ (m - 2 * l) * t ^ (2 * l) = t ^ m := by rw [← pow_add, Nat.sub_add_cancel hl_le]
  rw [hsub, mul_pow, mul_pow, ← pow_mul, ← htm]; ring

/-- Binomial power-series coefficients for `(1 + t)^n` (`pos = true`) and `(1 + t)^{-n}` (`pos = false`). -/
noncomputable def powBinomCoeff (pos : Bool) (n r : ℕ) : ℝ :=
  if pos then (if r ≤ n then (n.choose r : ℝ) else 0)
  else (-1 : ℝ) ^ r * (negBinomCoeff n r : ℝ)

lemma hasSum_powBinomCoeff (pos : Bool) (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun r : ℕ => powBinomCoeff pos n r * t ^ r)
      (if pos then (1 + t) ^ n else ((1 + t) ^ n)⁻¹) := by
  cases pos with
  | true =>
    simp only [↓reduceIte, powBinomCoeff]
    have hfin : (1 + t) ^ n = ∑ r ∈ Finset.range (n + 1),
        (if r ≤ n then (n.choose r : ℝ) else 0) * t ^ r := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [if_pos hle, one_pow, mul_one, mul_comm]
    rw [hfin]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1)) fun r hr => ?_
    have hgt : ¬ r ≤ n := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [hgt]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, powBinomCoeff]
    have hneg : |(-t)| < 1 := by rwa [abs_neg]
    have h := hasSum_negBinomCoeff n hneg
    rw [sub_neg_eq_add, inv_pow] at h
    refine h.congr_fun fun r => ?_
    rw [neg_eq_neg_one_mul, mul_pow]; ring

/-- Power-series coefficients of `Φ_±(t) = exp(a t + b t^2) * (1 + t)^{± 2k}`. -/
noncomputable def phiCoeff (pos : Bool) (a b : ℝ) (k m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), expQuadCoeff a b (m - r) * powBinomCoeff pos (2 * k) r

lemma hasSum_phiCoeff (pos : Bool) (a b : ℝ) (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ => phiCoeff pos a b k m * t ^ m)
      (Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) := by
  have ht_abs : |(|t|)| < 1 := by rwa [abs_abs]
  have hf_norm : Summable (fun m : ℕ => ‖expQuadCoeff a b m * t ^ m‖) := by
    have h := (hasSum_expQuadCoeff |a| |b| |t|).summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) h
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) _)
    dsimp only [expQuadCoeff]
    calc |∑ l ∈ Finset.range (m / 2 + 1), (a ^ (m - 2 * l) / ((m - 2 * l).factorial : ℝ)) * (b ^ l / (l.factorial : ℝ))|
        ≤ ∑ l ∈ Finset.range (m / 2 + 1), |(a ^ (m - 2 * l) / ((m - 2 * l).factorial : ℝ)) * (b ^ l / (l.factorial : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun l _ => by
          rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hg_norm : Summable (fun r : ℕ => ‖powBinomCoeff pos (2 * k) r * t ^ r‖) := by
    cases pos with
    | true =>
      have h := (hasSum_powBinomCoeff true (2 * k) ht_abs).summable
      refine h.congr fun r => ?_
      simp only [powBinomCoeff, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow]
      split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    | false =>
      have h := (hasSum_negBinomCoeff (2 * k) ht_abs).summable
      refine h.congr fun r => ?_
      simp only [powBinomCoeff, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [(hasSum_expQuadCoeff a b t).tsum_eq, (hasSum_powBinomCoeff pos (2 * k) ht).tsum_eq] at hprod
  refine hprod.congr_fun fun m => ?_
  dsimp only [phiCoeff]
  rw [Finset.sum_mul]
  -- Swap index `r` ↔ `m - r`:
  rw [← Finset.sum_range_reflect (fun r => expQuadCoeff a b (m - r) * powBinomCoeff pos (2 * k) r * t ^ m) (m + 1)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 : m + 1 - 1 - r = m - r := by omega
  have h2 : m - (m - r) = r := by omega
  rw [h1, h2]
  have htm : t ^ r * t ^ (m - r) = t ^ m := by rw [← pow_add, Nat.add_sub_cancel' hr_le]
  rw [← htm]; ring

/-- The coefficient majorant depends on the absolute linear and quadratic
coefficients and on the order of the binomial factor. -/
theorem abs_phiCoeff_mul_pow_le_of_majorant (pos : Bool) {a b ρ L : ℝ} {k : ℕ}
    (hL : |a| + |b| / 2 + 4 * (k : ℝ) ≤ L)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (m : ℕ) :
    |phiCoeff pos a b k m| * ρ ^ m ≤ Real.exp (L * ρ) := by
  have hρ_lt : |ρ| < 1 := by rw [abs_of_pos hρ0]; linarith
  -- Bound `|phiCoeff pos a b k m| * ρ^m` by the `m`-th term of the nonnegative Cauchy product:
  have hterm_le : |phiCoeff pos a b k m| * ρ ^ m ≤
      (∑' j : ℕ, expQuadCoeff |a| |b| j * ρ ^ j) *
      (∑' r : ℕ, |powBinomCoeff pos (2 * k) r| * ρ ^ r) := by
    have h1 : Summable (fun j : ℕ => ‖expQuadCoeff |a| |b| j * ρ ^ j‖) := by
      have h := (hasSum_expQuadCoeff |a| |b| ρ).summable
      refine h.congr fun j => ?_
      have hnn : 0 ≤ expQuadCoeff |a| |b| j * ρ ^ j := by
        dsimp only [expQuadCoeff]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg hρ0.le _)
      rw [Real.norm_of_nonneg hnn]
    have h2 : Summable (fun r : ℕ => ‖|powBinomCoeff pos (2 * k) r| * ρ ^ r‖) := by
      cases pos with
      | true =>
        have h := (hasSum_powBinomCoeff true (2 * k) hρ_lt).summable
        refine h.congr fun r => ?_
        simp only [powBinomCoeff, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_abs, abs_pow,
          abs_of_pos hρ0]
        split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      | false =>
        have h := (hasSum_negBinomCoeff (2 * k) hρ_lt).summable
        refine h.congr fun r => ?_
        simp only [powBinomCoeff, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_abs,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hρ0, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have hprod := hasSum_sum_range_mul_of_summable_norm h1 h2
    have hle_tsum := le_hasSum hprod m fun n _ =>
      Finset.sum_nonneg fun r _ => mul_nonneg
        (mul_nonneg (by dsimp only [expQuadCoeff]; exact Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg hρ0.le _))
        (mul_nonneg (abs_nonneg _) (pow_nonneg hρ0.le _))
    refine le_trans ?_ hle_tsum
    -- Bound `|phiCoeff| * ρ^m` by `∑ r ∈ range (m+1), expQuadCoeff |a| |b| r * ρ^r * (|powBinomCoeff| * ρ^{m-r})`:
    dsimp only [phiCoeff]
    rw [← Finset.sum_range_reflect (fun r => expQuadCoeff a b (m - r) * powBinomCoeff pos (2 * k) r) (m + 1)]
    calc |∑ r ∈ Finset.range (m + 1), expQuadCoeff a b (m - (m + 1 - 1 - r)) * powBinomCoeff pos (2 * k) (m + 1 - 1 - r)| * ρ ^ m
        ≤ (∑ r ∈ Finset.range (m + 1), |expQuadCoeff a b (m - (m + 1 - 1 - r)) * powBinomCoeff pos (2 * k) (m + 1 - 1 - r)|) * ρ ^ m :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hρ0.le _)
      _ = ∑ r ∈ Finset.range (m + 1), |expQuadCoeff a b r| * ρ ^ r * (|powBinomCoeff pos (2 * k) (m - r)| * ρ ^ (m - r)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr => ?_
          have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1' : m + 1 - 1 - r = m - r := by omega
          have h2' : m - (m - r) = r := by omega
          rw [h1', h2', abs_mul]
          have hρm : ρ ^ m = ρ ^ r * ρ ^ (m - r) := by rw [← pow_add, Nat.add_sub_cancel' hr_le]
          rw [hρm]; ring
      _ ≤ ∑ r ∈ Finset.range (m + 1), expQuadCoeff |a| |b| r * ρ ^ r * (|powBinomCoeff pos (2 * k) (m - r)| * ρ ^ (m - r)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          gcongr
          dsimp only [expQuadCoeff]
          calc |∑ l ∈ Finset.range (r / 2 + 1), (a ^ (r - 2 * l) / ((r - 2 * l).factorial : ℝ)) * (b ^ l / (l.factorial : ℝ))|
              ≤ ∑ l ∈ Finset.range (r / 2 + 1), |(a ^ (r - 2 * l) / ((r - 2 * l).factorial : ℝ)) * (b ^ l / (l.factorial : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = _ := Finset.sum_congr rfl fun l _ => by
                rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow,
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  -- Evaluate the two tsums:
  have htsum1 : (∑' j : ℕ, expQuadCoeff |a| |b| j * ρ ^ j) = Real.exp (|a| * ρ + |b| * ρ ^ 2) :=
    (hasSum_expQuadCoeff |a| |b| ρ).tsum_eq
  have htsum2 : (∑' r : ℕ, |powBinomCoeff pos (2 * k) r| * ρ ^ r) ≤ Real.exp (4 * (k : ℝ) * ρ) := by
    cases pos with
    | true =>
      have hEq : (fun r : ℕ => |powBinomCoeff true (2 * k) r| * ρ ^ r) =
          (fun r : ℕ => powBinomCoeff true (2 * k) r * ρ ^ r) := by
        ext r; simp only [powBinomCoeff, ↓reduceIte]
        split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      rw [hEq, (hasSum_powBinomCoeff true (2 * k) hρ_lt).tsum_eq, if_pos rfl]
      have h1 : 1 + ρ ≤ Real.exp (2 * ρ) := by linarith [Real.add_one_le_exp (2 * ρ)]
      calc (1 + ρ) ^ (2 * k) ≤ (Real.exp (2 * ρ)) ^ (2 * k) := pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (4 * (k : ℝ) * ρ) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    | false =>
      have hEq : (fun r : ℕ => |powBinomCoeff false (2 * k) r| * ρ ^ r) =
          (fun r : ℕ => (negBinomCoeff (2 * k) r : ℝ) * ρ ^ r) := by
        ext r; simp only [powBinomCoeff, Bool.false_eq_true, ↓reduceIte, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      rw [hEq, (hasSum_negBinomCoeff (2 * k) hρ_lt).tsum_eq]
      -- `(1 - ρ)⁻¹ ≤ exp (2 * ρ)` on `0 ≤ ρ ≤ 1/2` (since `exp(-2ρ) ≤ 1 - ρ` by convexity):
      have h1 : (1 - ρ)⁻¹ ≤ Real.exp (2 * ρ) := by
        rw [inv_le_comm₀ (by linarith) (Real.exp_pos _), ← Real.exp_neg]
        -- `exp(-2ρ) ≤ 1 - ρ` on `[0, 1/2]` since `exp(-2ρ) ≤ (1 - 2ρ) + (2ρ)^2 / 2`? Wait:
        -- For `x = 2ρ ∈ [0, 1]`, `exp(-x) = 1 / exp(x) ≤ 1 / (1 + x) ≤ 1 - x / 2`!
        have hexp : 1 + 2 * ρ ≤ Real.exp (2 * ρ) := by linarith [Real.add_one_le_exp (2 * ρ)]
        have hinv : Real.exp (-(2 * ρ)) ≤ (1 + 2 * ρ)⁻¹ := by
          rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) (by linarith)).mpr hexp
        have halg : (1 + 2 * ρ)⁻¹ ≤ 1 - ρ := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        exact hinv.trans halg
      calc (1 - ρ)⁻¹ ^ (2 * k) ≤ (Real.exp (2 * ρ)) ^ (2 * k) :=
            pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 _
        _ = Real.exp (4 * (k : ℝ) * ρ) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  rw [htsum1] at hterm_le
  calc |phiCoeff pos a b k m| * ρ ^ m
      ≤ Real.exp (|a| * ρ + |b| * ρ ^ 2) * Real.exp (4 * (k : ℝ) * ρ) :=
        hterm_le.trans (mul_le_mul_of_nonneg_left htsum2 (Real.exp_pos _).le)
    _ = Real.exp (|a| * ρ + |b| * ρ ^ 2 + 4 * (k : ℝ) * ρ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (L * ρ) := by
        apply Real.exp_le_exp.mpr
        have hquad : |b| * ρ ^ 2 ≤ |b| / 2 * ρ := by
          have hρsq := mul_le_mul_of_nonneg_right hρ1 hρ0.le
          nlinarith only [mul_le_mul_of_nonneg_left hρsq (abs_nonneg b)]
        nlinarith only [hquad, mul_le_mul_of_nonneg_right hL hρ0.le]

/-- Elementary real majorant for `phiCoeff`:
    if `|a| ≤ 12 k`, `|b| ≤ 6 k`, and `0 < ρ ≤ 1/2`, then
    `|phiCoeff pos a b k m| * ρ ^ m ≤ exp (19 * k * ρ)`. -/
theorem abs_phiCoeff_mul_pow_le (pos : Bool) {a b ρ : ℝ} {k : ℕ}
    (ha : |a| ≤ 12 * (k : ℝ)) (hb : |b| ≤ 6 * (k : ℝ))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (m : ℕ) :
    |phiCoeff pos a b k m| * ρ ^ m ≤ Real.exp (19 * (k : ℝ) * ρ) := by
  exact abs_phiCoeff_mul_pow_le_of_majorant pos (by linarith only [ha, hb]) hρ0 hρ1 m

/-- A coefficient bound with an arbitrary majorant and a degree at most
half that majorant. -/
theorem abs_phiCoeff_mul_factorial_le_of_majorant (pos : Bool) {a b L : ℝ} {k m : ℕ}
    (hL : |a| + |b| / 2 + 4 * (k : ℝ) ≤ L)
    (hm1 : 1 ≤ m) (hm2 : 2 * (m : ℝ) ≤ L) :
    |phiCoeff pos a b k m| * (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * L ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith only [hm_pos, hm2]
  set ρ : ℝ := (m : ℝ) / (L)
  have hρ0 : 0 < ρ := div_pos hm_pos hL_pos
  have hρ1 : ρ ≤ 1 / 2 := by
    dsimp only [ρ]; rw [div_le_iff₀ hL_pos]
    linarith only [hm2]
  have hbd := abs_phiCoeff_mul_pow_le_of_majorant pos hL hρ0 hρ1 m
  have hρL : L * ρ = (m : ℝ) := by dsimp only [ρ]; field_simp [hL_pos.ne']
  rw [hρL] at hbd
  have hfac := nat_factorial_le_exp_mul hm1
  have hcoeff : |phiCoeff pos a b k m| ≤ (L / (m : ℝ)) ^ m * Real.exp (m : ℝ) := by
    have h1 : |phiCoeff pos a b k m| ≤ Real.exp (m : ℝ) / ρ ^ m := (le_div_iff₀ (pow_pos hρ0 m)).mpr hbd
    refine h1.trans_eq ?_
    dsimp only [ρ]; rw [div_pow, div_div_eq_mul_div, div_pow]; ring
  calc |phiCoeff pos a b k m| * (m.factorial : ℝ)
      ≤ ((L / (m : ℝ)) ^ m * Real.exp (m : ℝ)) *
          (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
        mul_le_mul hcoeff hfac (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp 1 * (m : ℝ) * (L) ^ m := by
        rw [div_pow, div_pow, ← Real.exp_nat_mul]
        have hne1 : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
        have hne2 : Real.exp 1 ^ m ≠ 0 := pow_ne_zero m (Real.exp_pos 1).ne'
        rw [← Real.exp_nat_mul, mul_one] at *
        field_simp

/-- For `1 ≤ m ≤ ⌊19 k / 2⌋`, `|phiCoeff pos a b k m| * m! ≤ e * m * (19 k)^m`. -/
theorem abs_phiCoeff_mul_factorial_le (pos : Bool) {a b : ℝ} {k m : ℕ}
    (ha : |a| ≤ 12 * (k : ℝ)) (hb : |b| ≤ 6 * (k : ℝ))
    (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ 19 * k) :
    |phiCoeff pos a b k m| * (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * (19 * (k : ℝ)) ^ m := by
  have hm2_real : 2 * (m : ℝ) ≤ 19 * (k : ℝ) := by exact_mod_cast hm2
  exact abs_phiCoeff_mul_factorial_le_of_majorant pos (by linarith only [ha, hb]) hm1 hm2_real

/-- The Taylor remainder on one quarter of the unit interval, with any
coefficient majorant and any truncation degree. -/
theorem phi_tail_sum_le_of_majorant (pos : Bool) {a b t L : ℝ} {k : ℕ}
    (hL : |a| + |b| / 2 + 4 * (k : ℝ) ≤ L)
    (ht : |t| ≤ 1 / 4) (M1 : ℕ) :
    |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
      ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m| ≤
      2 * Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) := by
  have ht1 : |t| < 1 := by linarith
  have hsum := hasSum_phiCoeff pos a b k ht1
  have hshift := (hasSum_nat_add_iff' (M1 + 1)).mpr hsum
  have htsum_eq : (Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
      ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m =
      ∑' j : ℕ, phiCoeff pos a b k (j + (M1 + 1)) * t ^ (j + (M1 + 1)) := hshift.tsum_eq.symm
  rw [htsum_eq]
  -- Use the coefficient majorant at radius one half for the tail terms.
  have hterm : ∀ j : ℕ, ‖phiCoeff pos a b k (j + (M1 + 1)) * t ^ (j + (M1 + 1))‖ ≤
      Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) * (2 * |t|) ^ j := fun j => by
    have hbd := abs_phiCoeff_mul_pow_le_of_majorant pos hL (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl (j + (M1 + 1))
    have hc : |phiCoeff pos a b k (j + (M1 + 1))| ≤
        Real.exp (L / 2) * 2 ^ (j + (M1 + 1)) := by
      have h1 : |phiCoeff pos a b k (j + (M1 + 1))| / 2 ^ (j + (M1 + 1)) ≤ Real.exp (L / 2) := by
        calc |phiCoeff pos a b k (j + (M1 + 1))| / 2 ^ (j + (M1 + 1))
            = |phiCoeff pos a b k (j + (M1 + 1))| * (1 / 2 : ℝ) ^ (j + (M1 + 1)) := by
              rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ Real.exp (L * (1 / 2 : ℝ)) := hbd
          _ = Real.exp (L / 2) := by congr 1; ring
      exact (div_le_iff₀ (by positivity)).mp h1
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |phiCoeff pos a b k (j + (M1 + 1))| * |t| ^ (j + (M1 + 1))
        ≤ (Real.exp (L / 2) * 2 ^ (j + (M1 + 1))) * |t| ^ (j + (M1 + 1)) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg _) _)
      _ = Real.exp (L / 2) * (2 * |t|) ^ (j + (M1 + 1)) := by rw [mul_pow]; ring
      _ = Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) * (2 * |t|) ^ j := by
          rw [pow_add]; ring
  have hgeom : HasSum (fun j : ℕ => Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) * (2 * |t|) ^ j)
      (Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) * (1 - 2 * |t|)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hnorm_sum : Summable (fun j : ℕ => ‖phiCoeff pos a b k (j + (M1 + 1)) * t ^ (j + (M1 + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
  calc |∑' j : ℕ, phiCoeff pos a b k (j + (M1 + 1)) * t ^ (j + (M1 + 1))|
      = ‖∑' j : ℕ, phiCoeff pos a b k (j + (M1 + 1)) * t ^ (j + (M1 + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖phiCoeff pos a b k (j + (M1 + 1)) * t ^ (j + (M1 + 1))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) * (2 * |t|) ^ j :=
        hnorm_sum.tsum_le_tsum hterm hgeom.summable
    _ = Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) * (1 - 2 * |t|)⁻¹ := hgeom.tsum_eq
    _ ≤ 2 * Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) := by
        have hinv : (1 - 2 * |t|)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hnn : 0 ≤ Real.exp (L / 2) * (2 * |t|) ^ (M1 + 1) := by positivity
        nlinarith

/-- Tail bound for `Φ_±(t) = exp(a t + b t^2) (1 + t)^{± 2k}` past degree `M_1 = ⌊19 k / 2⌋`:
    if `|t| ≤ 1 / 4`, then
    `|Φ_±(t) - ∑_{m=0}^{M_1} c_m t^m| ≤ 2 * exp(19 k / 2) * (2 |t|)^{M_1 + 1}`. -/
theorem phi_tail_sum_le (pos : Bool) {a b t : ℝ} {k : ℕ}
    (ha : |a| ≤ 12 * (k : ℝ)) (hb : |b| ≤ 6 * (k : ℝ))
    (ht : |t| ≤ 1 / 4) :
    let M1 := (19 * k) / 2
    |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
      ∑ m ∈ Finset.range (M1 + 1), phiCoeff pos a b k m * t ^ m| ≤
      2 * Real.exp ((19 / 2 : ℝ) * (k : ℝ)) * (2 * |t|) ^ (M1 + 1) := by
  intro M1
  have hL : |a| + |b| / 2 + 4 * (k : ℝ) ≤ 19 * (k : ℝ) := by linarith only [ha, hb]
  have h := phi_tail_sum_le_of_majorant pos hL ht M1
  rw [show 19 * (k : ℝ) / 2 = (19 / 2 : ℝ) * (k : ℝ) by ring] at h
  exact h

run_cmd do
  for result in #[``evenHermiteConvDiff_l2_bound_of_frequency_cutoff, ``evenHermiteConvDiff_l2_bound,
      ``abs_phiCoeff_mul_pow_le_of_majorant, ``abs_phiCoeff_mul_factorial_le_of_majorant,
      ``phi_tail_sum_le_of_majorant] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
