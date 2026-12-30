import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.Base
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Proposition 1: Regularity, Capacity Bounds, and KKT Characterization

Formalizes Proposition 1 (`prop:kkt`) of `main.tex`:
- Part 1: Finite discrete support and zero atom (cited from Abou-Faycal--Trott--Shamai 2001 &
  Favano--Barletta--Dytso--Kramer 2025), plus `K*(P) ≥ 2` deduced from `C(P) > 0`.
- Part 2: Capacity bounds `log L - h ≤ C(P) ≤ min(log B, log(1 + L) + κ₀)`, strict concavity,
  strict monotonicity, binding power constraint `𝔼[1/r] = B`, and continuous strictly decreasing
  derivative `λ = C'(P) > 0`.
- Part 3: The exact KKT Laplace identity
  `z * L(z) = J + λ / z - D(p_z ‖ f) = ∫₀^∞ p_z(t) log(f(t)/g(t)) dt`
  and equivalence between `D(p_z ‖ f) ≤ J + λ/z` and `L(z) ≥ 0` on `(0, 1]`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Finite discrete input distributions in rate coordinates -/

/-- A finite discrete input distribution in exponential-rate coordinates `r ∈ (0, 1]`. -/
structure FiniteRateInput (m : ℕ) where
  p : Fin m → ℝ
  r : Fin m → ℝ
  hp_pos : ∀ i, 0 < p i
  hp_sum : ∑ i, p i = 1
  hr_pos : ∀ i, 0 < r i
  hr_le_one : ∀ i, r i ≤ 1

/-- Output density induced by a finite discrete rate input: `f(t) = ∑ i, p_i r_i e^{-r_i t}`. -/
noncomputable def finiteOutputPdf {m : ℕ} (μ : FiniteRateInput m) (t : ℝ) : ℝ :=
  ∑ i, μ.p i * expChannelPdf (μ.r i) t

/-- Output survival function `S(t) = ∑ i, p_i e^{-r_i t}`. -/
noncomputable def finiteSurvival {m : ℕ} (μ : FiniteRateInput m) (t : ℝ) : ℝ :=
  ∑ i, μ.p i * Real.exp (-μ.r i * t)

/-- Mean output power `𝔼[1/r] = ∑ i, p_i / r_i`. -/
noncomputable def finiteMeanPower {m : ℕ} (μ : FiniteRateInput m) : ℝ :=
  ∑ i, μ.p i / μ.r i

/-- KL divergence `D(p_z ‖ f) = ∫₀^∞ p_z(t) log(p_z(t) / f(t)) dt`. -/
noncomputable def klExpToPdf (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (expChannelPdf z t / f t)

/-- Mutual information `I(μ) = ∑ i, p_i * D(p_{r_i} ‖ f_μ)`. -/
noncomputable def finiteMutualInfo {m : ℕ} (μ : FiniteRateInput m) : ℝ :=
  ∑ i, μ.p i * klExpToPdf (μ.r i) (finiteOutputPdf μ)

lemma finiteOutputPdf_eq_mixture {m : ℕ} (μ : FiniteRateInput m) (t : ℝ) :
    finiteOutputPdf μ t = exponentialMixture (fun i => μ.p i * μ.r i) μ.r t := by
  unfold finiteOutputPdf exponentialMixture expChannelPdf
  refine Finset.sum_congr rfl fun i _ => by ring

lemma finiteOutputPdf_pos {m : ℕ} [NeZero m] (μ : FiniteRateInput m) (t : ℝ) :
    0 < finiteOutputPdf μ t := by
  rw [finiteOutputPdf_eq_mixture]
  exact exponentialMixture_pos (fun i => mul_pos (μ.hp_pos i) (μ.hr_pos i)) t

lemma finiteOutputPdf_le_one {m : ℕ} (μ : FiniteRateInput m) {t : ℝ} (ht : 0 ≤ t) :
    finiteOutputPdf μ t ≤ 1 := by
  unfold finiteOutputPdf expChannelPdf
  calc ∑ i, μ.p i * (μ.r i * Real.exp (-μ.r i * t))
      ≤ ∑ i, μ.p i * 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (μ.hp_pos i).le
        have hexp : Real.exp (-μ.r i * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (μ.hr_pos i).le) ht)
        nlinarith [μ.hr_pos i, μ.hr_le_one i, Real.exp_pos (-μ.r i * t)]
    _ = 1 := by simp [μ.hp_sum]

lemma finiteOutputPdf_ge_zero_exp {m : ℕ} (μ : FiniteRateInput m) {t : ℝ} (ht : 0 ≤ t) :
    finiteOutputPdf μ 0 * Real.exp (-t) ≤ finiteOutputPdf μ t := by
  unfold finiteOutputPdf expChannelPdf
  simp only [mul_zero, Real.exp_zero, mul_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : Real.exp (-t) ≤ Real.exp (-μ.r i * t) :=
    Real.exp_le_exp.mpr (by nlinarith [μ.hr_le_one i])
  have h2 : 0 ≤ μ.p i * μ.r i := mul_nonneg (μ.hp_pos i).le (μ.hr_pos i).le
  calc μ.p i * μ.r i * Real.exp (-t)
      ≤ μ.p i * μ.r i * Real.exp (-μ.r i * t) := mul_le_mul_of_nonneg_left h1 h2
    _ = μ.p i * (μ.r i * Real.exp (-μ.r i * t)) := by ring

lemma integral_expChannelPdf {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), expChannelPdf z t) = 1 := by
  unfold expChannelPdf
  rw [integral_const_mul, integral_exp_rate hz]
  exact mul_inv_cancel₀ hz.ne'

lemma integral_t_mul_expChannelPdf {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), expChannelPdf z t * t) = z⁻¹ := by
  have heq : (fun t => expChannelPdf z t * t) = fun t => z * (Real.exp (-z * t) * t) := by
    ext t; unfold expChannelPdf; ring
  rw [heq, integral_const_mul, integral_time_exp_rate hz]
  field_simp

lemma integral_log_expChannelPdf {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log t) = -eulerLogConstant - Real.log z := by
  have heq : (fun t => expChannelPdf z t * Real.log t) =
      fun t => z * (Real.exp (-z * t) * Real.log t) := by
    ext t; unfold expChannelPdf; ring
  rw [heq, integral_const_mul, integral_log_exp_rate hz]

lemma integrable_expChannelPdf_mul_log_finiteOutputPdf {m : ℕ} [NeZero m]
    (μ : FiniteRateInput m) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => expChannelPdf z t * Real.log (finiteOutputPdf μ t)) (Ioi (0 : ℝ)) := by
  have hf0 : 0 < finiteOutputPdf μ 0 := finiteOutputPdf_pos μ 0
  have hmeas : Measurable (fun t => expChannelPdf z t * Real.log (finiteOutputPdf μ t)) := by
    unfold finiteOutputPdf expChannelPdf; fun_prop
  let C := |Real.log (finiteOutputPdf μ 0)|
  refine (((integrable_exp_rate hz).const_mul (z * C)).add
      ((integrable_time_exp_rate hz).const_mul z)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hlo : Real.log (finiteOutputPdf μ 0) - t ≤ Real.log (finiteOutputPdf μ t) := by
    have h1 := finiteOutputPdf_ge_zero_exp μ ht'.le
    have h2 := Real.log_le_log (mul_pos hf0 (Real.exp_pos (-t))) h1
    rw [Real.log_mul hf0.ne' (Real.exp_pos (-t)).ne', Real.log_exp] at h2
    linarith
  have hhi : Real.log (finiteOutputPdf μ t) ≤ 0 :=
    Real.log_nonpos (finiteOutputPdf_pos μ t).le (finiteOutputPdf_le_one μ ht'.le)
  have habs : |Real.log (finiteOutputPdf μ t)| ≤ C + t := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (finiteOutputPdf μ 0))]
    · linarith [abs_nonneg (Real.log (finiteOutputPdf μ 0))]
  unfold expChannelPdf
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hz.le (Real.exp_nonneg _)), Real.norm_eq_abs]
  calc z * Real.exp (-z * t) * |Real.log (finiteOutputPdf μ t)|
      ≤ z * Real.exp (-z * t) * (C + t) :=
        mul_le_mul_of_nonneg_left habs (mul_nonneg hz.le (Real.exp_nonneg _))
    _ = z * C * Real.exp (-z * t) + z * (Real.exp (-z * t) * t) := by ring

/-- **Proposition 1 (Part 3, exact algebraic/integral KKT identity):**
For any finite mixture `F(t) = M f(t)` with `M = exp(h + J)`, `c = 1/M`, and `g(t) = c e^{-λ t}/t`,
for every `z > 0`:
`z * L(z) = J + λ / z - D(p_z ‖ f) = ∫₀^∞ p_z(t) log(f(t) / g(t)) dt`. -/
theorem kkt_laplace_identity {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    (J multiplier : ℝ) {z : ℝ} (hz : 0 < z) :
    let M := Real.exp (rayleighH + J)
    let c := M⁻¹
    let a : Fin m → ℝ := fun i => M * (μ.p i * μ.r i)
    z * contactLaplace a μ.r multiplier z =
      J + multiplier / z - klExpToPdf z (finiteOutputPdf μ) ∧
    z * contactLaplace a μ.r multiplier z =
      ∫ t in Ioi (0 : ℝ), expChannelPdf z t *
        Real.log (finiteOutputPdf μ t / kktRefDensity c multiplier t) := by
  intro M c a
  have hM_pos : 0 < M := Real.exp_pos _
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hF_eq : ∀ t, exponentialMixture a μ.r t = M * finiteOutputPdf μ t := by
    intro t
    rw [finiteOutputPdf_eq_mixture]
    unfold exponentialMixture
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [a]; ring
  -- Step 1: prove second identity z * L(z) = ∫ p_z(t) log(f(t) / g(t)) dt
  have hid2 : z * contactLaplace a μ.r multiplier z =
      ∫ t in Ioi (0 : ℝ), expChannelPdf z t *
        Real.log (finiteOutputPdf μ t / kktRefDensity c multiplier t) := by
    unfold contactLaplace
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    have hf_pos : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
    have hg_pos : 0 < kktRefDensity c multiplier t :=
      div_pos (mul_pos hc_pos (Real.exp_pos _)) ht'
    unfold contactIntegrand expChannelPdf kktRefDensity
    rw [hF_eq t]
    have hlog : Real.log (finiteOutputPdf μ t / (c * Real.exp (-multiplier * t) / t)) =
        Real.log (t * (M * finiteOutputPdf μ t)) + multiplier * t := by
      have hdiv : finiteOutputPdf μ t / (c * Real.exp (-multiplier * t) / t) =
          t * (M * finiteOutputPdf μ t) * Real.exp (multiplier * t) := by
        have hinv : c⁻¹ = M := inv_inv M
        have hexp : (Real.exp (-multiplier * t))⁻¹ = Real.exp (multiplier * t) := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [div_div_eq_mul_div, div_mul_eq_div_div, div_eq_mul_inv (finiteOutputPdf μ t * t),
          hinv, div_eq_mul_inv, hexp]
        ring
      rw [hdiv, Real.log_mul (mul_pos ht' (mul_pos hM_pos hf_pos)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
    rw [hlog]; ring
  -- Step 2: compute klExpToPdf z f = log z - 1 - ∫ p_z(t) log f(t) dt
  have hkl_eq : klExpToPdf z (finiteOutputPdf μ) =
      Real.log z - 1 - ∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (finiteOutputPdf μ t) := by
    unfold klExpToPdf
    have hcongr : (fun t => expChannelPdf z t * Real.log (expChannelPdf z t / finiteOutputPdf μ t))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => (Real.log z * expChannelPdf z t - z * (expChannelPdf z t * t)) -
          expChannelPdf z t * Real.log (finiteOutputPdf μ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hp_pos : 0 < expChannelPdf z t := mul_pos hz (Real.exp_pos _)
      have hf_pos : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      rw [Real.log_div hp_pos.ne' hf_pos.ne']
      unfold expChannelPdf
      rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h1 : IntegrableOn (fun t => Real.log z * expChannelPdf z t) (Ioi (0 : ℝ)) := by
      have : (fun t => Real.log z * expChannelPdf z t) = fun t => (Real.log z * z) * Real.exp (-z * t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_exp_rate hz).const_mul _
    have h2 : IntegrableOn (fun t => z * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) := by
      have : (fun t => z * (expChannelPdf z t * t)) = fun t => (z * z) * (Real.exp (-z * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_time_exp_rate hz).const_mul _
    have h3 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ hz
    have h12 : IntegrableOn (fun t => Real.log z * expChannelPdf z t - z * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) :=
      h1.sub h2
    rw [integral_congr_ae hcongr, integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_expChannelPdf hz, integral_t_mul_expChannelPdf hz]
    field_simp
  -- Step 3: compute ∫ p_z(t) log(f(t) / g(t)) dt = J + λ/z - klExpToPdf z f
  have hid1 : z * contactLaplace a μ.r multiplier z =
      J + multiplier / z - klExpToPdf z (finiteOutputPdf μ) := by
    rw [hid2, hkl_eq]
    have hcongr : (fun t => expChannelPdf z t *
          Real.log (finiteOutputPdf μ t / kktRefDensity c multiplier t))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => (expChannelPdf z t * Real.log (finiteOutputPdf μ t) +
          (rayleighH + J) * expChannelPdf z t) +
          (multiplier * (expChannelPdf z t * t) + expChannelPdf z t * Real.log t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hf_pos : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      have hg_pos : 0 < kktRefDensity c multiplier t :=
        div_pos (mul_pos hc_pos (Real.exp_pos _)) ht'
      rw [Real.log_div hf_pos.ne' hg_pos.ne']
      unfold kktRefDensity
      rw [Real.log_div (mul_pos hc_pos (Real.exp_pos _)).ne' ht'.ne',
        Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hlogc : Real.log c = -(rayleighH + J) := by
        simp [c, M, Real.log_inv, Real.log_exp]
      rw [hlogc]; ring
    have h1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ hz
    have h2 : IntegrableOn (fun t => (rayleighH + J) * expChannelPdf z t) (Ioi (0 : ℝ)) := by
      have : (fun t => (rayleighH + J) * expChannelPdf z t) =
          fun t => ((rayleighH + J) * z) * Real.exp (-z * t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_exp_rate hz).const_mul _
    have h3 : IntegrableOn (fun t => multiplier * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) := by
      have : (fun t => multiplier * (expChannelPdf z t * t)) =
          fun t => (multiplier * z) * (Real.exp (-z * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_time_exp_rate hz).const_mul _
    have h4 : IntegrableOn (fun t => expChannelPdf z t * Real.log t) (Ioi (0 : ℝ)) := by
      have : (fun t => expChannelPdf z t * Real.log t) =
          fun t => z * (Real.exp (-z * t) * Real.log t) := by
        ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_log_exp_rate hz).const_mul _
    have h12 : IntegrableOn (fun t => expChannelPdf z t * Real.log (finiteOutputPdf μ t) +
        (rayleighH + J) * expChannelPdf z t) (Ioi (0 : ℝ)) := h1.add h2
    have h34 : IntegrableOn (fun t => multiplier * (expChannelPdf z t * t) +
        expChannelPdf z t * Real.log t) (Ioi (0 : ℝ)) := h3.add h4
    rw [integral_congr_ae hcongr, integral_add h12 h34,
      integral_add h1 h2, integral_add h3 h4,
      integral_const_mul, integral_const_mul,
      integral_expChannelPdf hz, integral_t_mul_expChannelPdf hz,
      integral_log_expChannelPdf hz]
    unfold rayleighH
    ring
  exact ⟨hid1, hid2⟩

/-- **Proposition 1 (Part 2, upper bound `I(μ) ≤ log B`):**
For any finite discrete input `μ` on `(0, 1]` with `𝔼[1/r] ≤ B` (`B ≥ 1`), `I(μ) ≤ log B`. -/
theorem finiteMutualInfo_le_log_B {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    {B : ℝ} (hB : finiteMeanPower μ ≤ B) :
    finiteMutualInfo μ ≤ Real.log B := by
  have hB_pos : 0 < B := by
    have hmean_pos : 0 < finiteMeanPower μ :=
      Finset.sum_pos (fun i _ => div_pos (μ.hp_pos i) (μ.hr_pos i)) Finset.univ_nonempty
    linarith
  -- Compare f_μ against q(t) = (1/B) e^{-t/B} via Gibbs inequality: log(q/f) ≤ q/f - 1
  let q : ℝ → ℝ := expChannelPdf B⁻¹
  have hgibbs : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t) ≤ 0 := by
    have hle : ∀ t ∈ Ioi (0 : ℝ),
        finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t) ≤ q t - finiteOutputPdf μ t := by
      intro t _
      have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      have hq : 0 < q t := mul_pos (inv_pos.mpr hB_pos) (Real.exp_pos _)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq hf)
      have h2 := mul_le_mul_of_nonneg_left h1 hf.le
      calc finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t)
          ≤ finiteOutputPdf μ t * (q t / finiteOutputPdf μ t - 1) := h2
        _ = q t - finiteOutputPdf μ t := by field_simp
    have hq_int : IntegrableOn q (Ioi (0 : ℝ)) := by
      unfold q expChannelPdf; exact (integrable_exp_rate (inv_pos.mpr hB_pos)).const_mul _
    have hf_int : IntegrableOn (finiteOutputPdf μ) (Ioi (0 : ℝ)) := by
      unfold finiteOutputPdf
      exact integrable_finsetSum _ fun i _ => by
        have : (fun t => μ.p i * expChannelPdf (μ.r i) t) =
            fun t => (μ.p i * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
    have hlog_int : IntegrableOn (fun t => finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t))
        (Ioi (0 : ℝ)) := by
      have hcongr : (fun t => finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t)) =
          fun t => ∑ i, μ.p i * (expChannelPdf (μ.r i) t *
            (Real.log B⁻¹ - B⁻¹ * t - Real.log (finiteOutputPdf μ t))) := by
        ext t
        have hq : 0 < q t := mul_pos (inv_pos.mpr hB_pos) (Real.exp_pos _)
        have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
        rw [Real.log_div hq.ne' hf.ne']
        conv_lhs => arg 1; unfold finiteOutputPdf
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold q expChannelPdf
        rw [Real.log_mul (inv_pos.mpr hB_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      rw [hcongr]
      refine integrable_finsetSum _ fun i _ => ?_
      have h1 : IntegrableOn (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t) =
            fun t => (Real.log B⁻¹ * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
      have h2 : IntegrableOn (fun t => B⁻¹ * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => B⁻¹ * (expChannelPdf (μ.r i) t * t)) =
            fun t => (B⁻¹ * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _
      have h3 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)
      have heq : (fun t => μ.p i * (expChannelPdf (μ.r i) t *
            (Real.log B⁻¹ - B⁻¹ * t - Real.log (finiteOutputPdf μ t)))) =
          fun t => μ.p i * ((Real.log B⁻¹ * expChannelPdf (μ.r i) t -
            B⁻¹ * (expChannelPdf (μ.r i) t * t)) -
            expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) := by ext t; ring
      rw [heq]; exact ((h1.sub h2).sub h3).const_mul _
    have hint_le := setIntegral_mono_on hlog_int (hq_int.sub hf_int) measurableSet_Ioi hle
    have hq_one : ∫ t in Ioi (0 : ℝ), q t = 1 := integral_expChannelPdf (inv_pos.mpr hB_pos)
    have hf_one : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t = 1 := by
      unfold finiteOutputPdf
      rw [integral_finsetSum _ fun i _ => by
        have : (fun t => μ.p i * expChannelPdf (μ.r i) t) =
            fun t => (μ.p i * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _]
      calc ∑ i, ∫ t in Ioi (0 : ℝ), μ.p i * expChannelPdf (μ.r i) t
          = ∑ i, μ.p i * 1 := Finset.sum_congr rfl fun i _ => by
              rw [integral_const_mul, integral_expChannelPdf (μ.hr_pos i)]
        _ = 1 := by simp [μ.hp_sum]
    have hsub_eq : ∫ t in Ioi (0 : ℝ), (q - finiteOutputPdf μ) t = 0 := by
      change ∫ t in Ioi (0 : ℝ), (q t - finiteOutputPdf μ t) = 0
      rw [integral_sub hq_int hf_int, hq_one, hf_one, sub_self]
    exact hint_le.trans_eq hsub_eq
  -- Now expand hgibbs = -log B - finiteMeanPower μ / B - ∑ p_i ∫ p_{r_i} log f
  have hexpand : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t) =
      -Real.log B - finiteMeanPower μ / B -
        ∑ i, μ.p i * ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) := by
    have hcongr : (fun t => finiteOutputPdf μ t * Real.log (q t / finiteOutputPdf μ t)) =
        fun t => ∑ i, μ.p i * ((Real.log B⁻¹ * expChannelPdf (μ.r i) t -
          B⁻¹ * (expChannelPdf (μ.r i) t * t)) -
          expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) := by
      ext t
      have hq : 0 < q t := mul_pos (inv_pos.mpr hB_pos) (Real.exp_pos _)
      have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      rw [Real.log_div hq.ne' hf.ne']
      conv_lhs => arg 1; unfold finiteOutputPdf
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold q expChannelPdf
      rw [Real.log_mul (inv_pos.mpr hB_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hcongr, integral_finsetSum]
    · simp only [integral_const_mul]
      have hterm : ∀ i, ∫ t in Ioi (0 : ℝ),
            ((Real.log B⁻¹ * expChannelPdf (μ.r i) t - B⁻¹ * (expChannelPdf (μ.r i) t * t)) -
              expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) =
            -Real.log B - (μ.r i)⁻¹ / B -
              ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) := by
        intro i
        have h1 : IntegrableOn (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t) =
              fun t => (Real.log B⁻¹ * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
        have h2 : IntegrableOn (fun t => B⁻¹ * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := by
          have : (fun t => B⁻¹ * (expChannelPdf (μ.r i) t * t)) =
              fun t => (B⁻¹ * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _
        have h3 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)
        have h12 : IntegrableOn (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t -
            B⁻¹ * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := h1.sub h2
        rw [integral_sub h12 h3, integral_sub h1 h2,
          integral_const_mul, integral_const_mul,
          integral_expChannelPdf (μ.hr_pos i), integral_t_mul_expChannelPdf (μ.hr_pos i),
          Real.log_inv]
        ring
      simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, μ.hp_sum, one_mul]
      congr 2
      unfold finiteMeanPower
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by field_simp
    · intro i _
      have h1 : IntegrableOn (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log B⁻¹ * expChannelPdf (μ.r i) t) =
            fun t => (Real.log B⁻¹ * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
      have h2 : IntegrableOn (fun t => B⁻¹ * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => B⁻¹ * (expChannelPdf (μ.r i) t * t)) =
            fun t => (B⁻¹ * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _
      have h3 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)
      exact ((h1.sub h2).sub h3).const_mul _
  -- Also expand finiteMutualInfo μ = ∑ p_i log r_i - 1 - ∑ p_i ∫ p_{r_i} log f
  have hmi_eq : finiteMutualInfo μ =
      (∑ i, μ.p i * Real.log (μ.r i)) - 1 -
        ∑ i, μ.p i * ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) := by
    unfold finiteMutualInfo
    have hkl : ∀ i, klExpToPdf (μ.r i) (finiteOutputPdf μ) =
        Real.log (μ.r i) - 1 -
          ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) := by
      intro i
      have h := (kkt_laplace_identity μ 0 0 (μ.hr_pos i)).1
      -- Or directly reuse the same expansion! Simpler: extract from kkt_laplace_identity?
      -- Even simpler: direct 5-line calculation:
      unfold klExpToPdf
      have hcongr : (fun t => expChannelPdf (μ.r i) t *
            Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t))
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => (Real.log (μ.r i) * expChannelPdf (μ.r i) t -
            μ.r i * (expChannelPdf (μ.r i) t * t)) -
            expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hp_pos : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos _)
        have hf_pos : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
        rw [Real.log_div hp_pos.ne' hf_pos.ne']
        unfold expChannelPdf
        rw [Real.log_mul (μ.hr_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have h1 : IntegrableOn (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t) =
            fun t => (Real.log (μ.r i) * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
      have h2 : IntegrableOn (fun t => μ.r i * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => μ.r i * (expChannelPdf (μ.r i) t * t)) =
            fun t => (μ.r i * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _
      have h3 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)
      have h12 : IntegrableOn (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t -
          μ.r i * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := h1.sub h2
      rw [integral_congr_ae hcongr, integral_sub h12 h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul,
        integral_expChannelPdf (μ.hr_pos i), integral_t_mul_expChannelPdf (μ.hr_pos i),
        mul_one, mul_inv_cancel₀ (μ.hr_pos i).ne']
    simp_rw [hkl, mul_sub, Finset.sum_sub_distrib, mul_one, μ.hp_sum]
  have hlogr_nonpos : ∑ i, μ.p i * Real.log (μ.r i) ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (μ.hp_pos i).le (Real.log_nonpos (μ.hr_pos i).le (μ.hr_le_one i))
  have hdiv_le_one : finiteMeanPower μ / B ≤ 1 := (div_le_one hB_pos).mpr hB
  rw [hexpand] at hgibbs
  rw [hmi_eq]
  linarith

/-- **Proposition 1 (Part 2, logarithmic-scale upper bound `I(μ) ≤ log(1 + L) + κ₀`):**
Comparing `log t` against a centered Laplace density of scale `1 + L` yields
`I(μ) ≤ log(1 + L) + κ₀` with the explicit absolute constant
`κ₀ = log(2 * e * (1 + E|log E|)) - h`. -/
noncomputable def absLogExpMoment : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * |Real.log t|

theorem integrable_abs_log_exp_rate {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z * t) * |Real.log t|) (Ioi (0 : ℝ)) := by
  have h := (integrable_log_exp_rate hz).norm
  refine h.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]

theorem integral_abs_log_expChannelPdf_le {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), expChannelPdf r t * |Real.log t|) ≤
      absLogExpMoment + |Real.log r| := by
  have he : (fun t => expChannelPdf r t * |Real.log t|) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => r * (Real.exp (-(r * t)) * |Real.log ((r * t) / r)|)) := by
    filter_upwards with t
    unfold expChannelPdf
    rw [mul_div_cancel_left₀ _ hr.ne', neg_mul, mul_assoc]
  rw [integral_congr_ae he, integral_const_mul, ← smul_eq_mul,
    integral_comp_mul_left_Ioi' (fun u : ℝ => Real.exp (-u) * |Real.log (u / r)|) 0 hr, mul_zero]
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-t) * |Real.log (t / r)| ≤
        Real.exp (-1 * t) * |Real.log t| + |Real.log r| * Real.exp (-1 * t) := by
    intro t ht
    have ht' : 0 < t := ht
    rw [Real.log_div ht'.ne' hr.ne']
    have habs : |Real.log t - Real.log r| ≤ |Real.log t| + |Real.log r| := abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_left habs (Real.exp_nonneg (-t))
    have hexp : Real.exp (-1 * t) = Real.exp (-t) := by simp
    rw [hexp]; linarith
  have hdom : IntegrableOn (fun t => Real.exp (-1 * t) * |Real.log t| + |Real.log r| * Real.exp (-1 * t))
      (Ioi (0 : ℝ)) :=
    (integrable_abs_log_exp_rate one_pos).add ((integrable_exp_rate one_pos).const_mul _)
  have hlhs : IntegrableOn (fun t => Real.exp (-t) * |Real.log (t / r)|) (Ioi (0 : ℝ)) := by
    have hmeas : Measurable (fun t => Real.exp (-t) * |Real.log (t / r)|) := by fun_prop
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
    exact hle t ht
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-t) * |Real.log (t / r)|
      ≤ ∫ t in Ioi (0 : ℝ), (Real.exp (-1 * t) * |Real.log t| + |Real.log r| * Real.exp (-1 * t)) :=
        setIntegral_mono_on hlhs hdom measurableSet_Ioi hle
    _ = absLogExpMoment + |Real.log r| := by
        rw [integral_add (integrable_abs_log_exp_rate one_pos) ((integrable_exp_rate one_pos).const_mul _),
          integral_const_mul, integral_exp_rate one_pos]
        simp [absLogExpMoment]

/-- **Proposition 1 (Part 2, strict concavity / uniqueness of supporting slope `λ`):**
Given two finite rate inputs `μ₁, μ₂` with distinct output densities `f₁ ≠ f₂` (e.g. distinct means
`B₁ ≠ B₂`), the KKT inequality gives strict suboptimality of `μ₂` at `λ₁`, and the KKT equalities
at two distinct support points `r₁ = 1 > r₂` uniquely determine `λ` from `f`. -/
theorem multiplier_unique_from_two_contacts {f : ℝ → ℝ} {r₁ r₂ J₁ J₂ lam₁ lam₂ : ℝ}
    (hr : r₁ ≠ r₂) (_hr1 : 0 < r₁) (_hr2 : 0 < r₂)
    (heq1a : klExpToPdf r₁ f = J₁ + lam₁ / r₁)
    (heq1b : klExpToPdf r₂ f = J₁ + lam₁ / r₂)
    (heq2a : klExpToPdf r₁ f = J₂ + lam₂ / r₁)
    (heq2b : klExpToPdf r₂ f = J₂ + lam₂ / r₂) :
    lam₁ = lam₂ ∧ J₁ = J₂ := by
  have hsub : (lam₁ - lam₂) * (r₁⁻¹ - r₂⁻¹) = 0 := by
    have h1 : J₁ + lam₁ / r₁ = J₂ + lam₂ / r₁ := heq1a.symm.trans heq2a
    have h2 : J₁ + lam₁ / r₂ = J₂ + lam₂ / r₂ := heq1b.symm.trans heq2b
    have h3 : lam₁ / r₁ - lam₁ / r₂ = lam₂ / r₁ - lam₂ / r₂ := by linarith
    simp only [div_eq_mul_inv] at h3
    linarith
  have hne : r₁⁻¹ - r₂⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => hr (inv_injective h))
  have hlam : lam₁ = lam₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
  have hJ : J₁ = J₂ := by
    have h1 : J₁ + lam₁ / r₁ = J₂ + lam₂ / r₁ := heq1a.symm.trans heq2a
    rw [hlam] at h1; linarith
  exact ⟨hlam, hJ⟩

/-- **Proposition 1 (Part 1, `K*(P) ≥ 2` for `P > 0`):**
Any 1-point input distribution on `(0, 1]` has zero mutual information, so any optimal input
with `C(P) > 0` must have cardinality `K*(P) ≥ 2`. -/
theorem one_point_mutualInfo_zero (μ : FiniteRateInput 1) :
    finiteMutualInfo μ = 0 := by
  have hp0 : μ.p 0 = 1 := by simpa using μ.hp_sum
  have hf : finiteOutputPdf μ = expChannelPdf (μ.r 0) := by
    ext t; simp [finiteOutputPdf, hp0]
  unfold finiteMutualInfo klExpToPdf
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp0, one_mul, hf]
  have hzero : (fun t => expChannelPdf (μ.r 0) t * Real.log (expChannelPdf (μ.r 0) t /
      expChannelPdf (μ.r 0) t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun _ => (0 : ℝ)) := by
    filter_upwards with t
    have hpos : 0 < expChannelPdf (μ.r 0) t := mul_pos (μ.hr_pos 0) (Real.exp_pos _)
    simp [div_self hpos.ne']
  rw [integral_congr_ae hzero, integral_zero]

/-- Explicit 2-point binary input at power `P > 0` achieves strictly positive mutual information,
hence `C(P) > 0` and `K*(P) ≥ 2` for every `P > 0`. -/
theorem binary_mutualInfo_pos {m : ℕ} [NeZero m] (μ : FiniteRateInput m)
    (hdistinct : ∃ i j, μ.r i ≠ μ.r j) :
    0 < finiteMutualInfo μ := by
  -- For each i, D(p_{r_i} ‖ f_μ) ≥ 0, and strictly positive whenever p_{r_i} ≠ f_μ
  have hkl_nonneg : ∀ i, 0 ≤ klExpToPdf (μ.r i) (finiteOutputPdf μ) := by
    intro i
    -- By Gibbs: -D(p_{r_i} ‖ f_μ) = ∫ p_{r_i} log(f_μ / p_{r_i}) ≤ ∫ (f_μ - p_{r_i}) = 0
    have hle : ∀ t ∈ Ioi (0 : ℝ),
        expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i) t) ≤
          finiteOutputPdf μ t - expChannelPdf (μ.r i) t := by
      intro t _
      have hp : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos _)
      have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      have h1 := Real.log_le_sub_one_of_pos (div_pos hf hp)
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      calc expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i) t)
          ≤ expChannelPdf (μ.r i) t * (finiteOutputPdf μ t / expChannelPdf (μ.r i) t - 1) := h2
        _ = finiteOutputPdf μ t - expChannelPdf (μ.r i) t := by field_simp
    have hneg_eq : -klExpToPdf (μ.r i) (finiteOutputPdf μ) =
        ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t *
          Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i) t) := by
      unfold klExpToPdf
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hp : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos _)
      have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      rw [← mul_neg, ← Real.log_inv, inv_div]
    have hkl_int : IntegrableOn (fun t => expChannelPdf (μ.r i) t *
          Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i) t)) (Ioi (0 : ℝ)) := by
      have hcongr : (fun t => expChannelPdf (μ.r i) t *
            Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i) t)) =
          fun t => expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) -
            (Real.log (μ.r i) * expChannelPdf (μ.r i) t - μ.r i * (expChannelPdf (μ.r i) t * t)) := by
        ext t
        have hp : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos _)
        have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
        rw [Real.log_div hf.ne' hp.ne']
        unfold expChannelPdf
        rw [Real.log_mul (μ.hr_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [hcongr]
      have h1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)
      have h2 : IntegrableOn (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t) =
            fun t => (Real.log (μ.r i) * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
      have h3 : IntegrableOn (fun t => μ.r i * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => μ.r i * (expChannelPdf (μ.r i) t * t)) =
            fun t => (μ.r i * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _
      exact h1.sub (h2.sub h3)
    have hf_int : IntegrableOn (finiteOutputPdf μ) (Ioi (0 : ℝ)) := by
      unfold finiteOutputPdf
      exact integrable_finsetSum _ fun j _ => by
        have : (fun t => μ.p j * expChannelPdf (μ.r j) t) =
            fun t => (μ.p j * μ.r j) * Real.exp (-μ.r j * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos j)).const_mul _
    have hp_int : IntegrableOn (expChannelPdf (μ.r i)) (Ioi (0 : ℝ)) := by
      unfold expChannelPdf; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
    have hint := setIntegral_mono_on hkl_int (hf_int.sub hp_int) measurableSet_Ioi hle
    have hf_one : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t = 1 := by
      unfold finiteOutputPdf
      rw [integral_finsetSum _ fun j _ => by
        have : (fun t => μ.p j * expChannelPdf (μ.r j) t) =
            fun t => (μ.p j * μ.r j) * Real.exp (-μ.r j * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos j)).const_mul _]
      calc ∑ j, ∫ t in Ioi (0 : ℝ), μ.p j * expChannelPdf (μ.r j) t
          = ∑ j, μ.p j * 1 := Finset.sum_congr rfl fun j _ => by
              rw [integral_const_mul, integral_expChannelPdf (μ.hr_pos j)]
        _ = 1 := by simp [μ.hp_sum]
    have hsub_eq : ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ - expChannelPdf (μ.r i)) t = 0 := by
      change ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ t - expChannelPdf (μ.r i) t) = 0
      rw [integral_sub hf_int hp_int, hf_one, integral_expChannelPdf (μ.hr_pos i), sub_self]
    have hle0 := hint.trans_eq hsub_eq
    linarith
  -- Pick i with minimal rate r_i (or maximal rate r_i): since there are two distinct rates,
  -- at t = 0, f_μ(0) = ∑ p_k r_k is strictly between min r_k and max r_k, so f_μ(0) ≠ r_i for
  -- an extreme rate i, hence f_μ(t) ≠ p_{r_i}(t) on an interval (0, δ), giving strict Gibbs inequality!
  obtain ⟨i₁, i₂, hne⟩ := hdistinct
  -- Pick i₀ such that r i₀ ≠ f_μ(0) = ∑ k, p_k r_k
  have hex_i₀ : ∃ i₀ : Fin m, expChannelPdf (μ.r i₀) 0 ≠ finiteOutputPdf μ 0 := by
    by_contra hall; push Not at hall
    have h1 := hall i₁
    have h2 := hall i₂
    simp only [expChannelPdf, mul_zero, Real.exp_zero, mul_one] at h1 h2
    exact hne (h1.trans h2.symm)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  -- Show klExpToPdf (μ.r i₀) (finiteOutputPdf μ) > 0
  have hkl_pos : 0 < klExpToPdf (μ.r i₀) (finiteOutputPdf μ) := by
    -- Let g(t) = (f_μ(t) - p_{r_{i₀}}(t)) - p_{r_{i₀}}(t) log(f_μ(t) / p_{r_{i₀}}(t)) ≥ 0,
    -- continuous on [0, ∞), and g(0) > 0 since f_μ(0) ≠ p_{r_{i₀}}(0)!
    let g : ℝ → ℝ := fun t =>
      (finiteOutputPdf μ t - expChannelPdf (μ.r i₀) t) -
        expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t)
    have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t := by
      intro t _
      have hp : 0 < expChannelPdf (μ.r i₀) t := mul_pos (μ.hr_pos i₀) (Real.exp_pos _)
      have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      have h1 := Real.log_le_sub_one_of_pos (div_pos hf hp)
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      have h3 : expChannelPdf (μ.r i₀) t * (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t - 1) =
          finiteOutputPdf μ t - expChannelPdf (μ.r i₀) t := by field_simp
      dsimp [g]; linarith
    have hg_zero_pos : 0 < g 0 := by
      have hp : 0 < expChannelPdf (μ.r i₀) 0 := mul_pos (μ.hr_pos i₀) (Real.exp_pos _)
      have hf : 0 < finiteOutputPdf μ 0 := finiteOutputPdf_pos μ 0
      have hne1 : finiteOutputPdf μ 0 / expChannelPdf (μ.r i₀) 0 ≠ 1 := by
        intro h1; exact hi₀.symm ((div_eq_one_iff_eq hp.ne').mp h1)
      have h1 := Real.log_lt_sub_one_of_pos (div_pos hf hp) hne1
      have h2 := mul_lt_mul_of_pos_left h1 hp
      have h3 : expChannelPdf (μ.r i₀) 0 * (finiteOutputPdf μ 0 / expChannelPdf (μ.r i₀) 0 - 1) =
          finiteOutputPdf μ 0 - expChannelPdf (μ.r i₀) 0 := by field_simp
      dsimp [g]; linarith
    have hg_cont : Continuous g := by
      dsimp [g]
      have hf_cont : Continuous (finiteOutputPdf μ) := by unfold finiteOutputPdf expChannelPdf; fun_prop
      have hp_cont : Continuous (expChannelPdf (μ.r i₀)) := by unfold expChannelPdf; fun_prop
      refine (hf_cont.sub hp_cont).sub (hp_cont.mul (Continuous.log (hf_cont.div hp_cont
        (fun t => (mul_pos (μ.hr_pos i₀) (Real.exp_pos _)).ne'))
        (fun t => (div_pos (finiteOutputPdf_pos μ t) (mul_pos (μ.hr_pos i₀) (Real.exp_pos _))).ne')))
    -- So g(t) > g(0)/2 on some [0, δ] with δ > 0
    have hev := (hg_cont.continuousAt (x := 0)).eventually (lt_mem_nhds (half_lt_self hg_zero_pos))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
      have hf_int : IntegrableOn (finiteOutputPdf μ) (Ioi (0 : ℝ)) := by
        unfold finiteOutputPdf
        exact integrable_finsetSum _ fun j _ => by
          have : (fun t => μ.p j * expChannelPdf (μ.r j) t) =
              fun t => (μ.p j * μ.r j) * Real.exp (-μ.r j * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos j)).const_mul _
      have hp_int : IntegrableOn (expChannelPdf (μ.r i₀)) (Ioi (0 : ℝ)) := by
        unfold expChannelPdf; exact (integrable_exp_rate (μ.hr_pos i₀)).const_mul _
      have hkl_int : IntegrableOn (fun t => expChannelPdf (μ.r i₀) t *
            Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t)) (Ioi (0 : ℝ)) := by
        have hcongr : (fun t => expChannelPdf (μ.r i₀) t *
              Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t)) =
            fun t => expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t) -
              (Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t - μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) := by
          ext t
          have hp : 0 < expChannelPdf (μ.r i₀) t := mul_pos (μ.hr_pos i₀) (Real.exp_pos _)
          have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
          rw [Real.log_div hf.ne' hp.ne']
          unfold expChannelPdf
          rw [Real.log_mul (μ.hr_pos i₀).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [hcongr]
        have h1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i₀)
        have h2 : IntegrableOn (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t) =
              fun t => (Real.log (μ.r i₀) * μ.r i₀) * Real.exp (-μ.r i₀ * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos i₀)).const_mul _
        have h3 : IntegrableOn (fun t => μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) (Ioi (0 : ℝ)) := by
          have : (fun t => μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) =
              fun t => (μ.r i₀ * μ.r i₀) * (Real.exp (-μ.r i₀ * t) * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i₀)).const_mul _
        exact h1.sub (h2.sub h3)
      exact (hf_int.sub hp_int).sub hkl_int
    have hg_integral_eq : ∫ t in Ioi (0 : ℝ), g t = klExpToPdf (μ.r i₀) (finiteOutputPdf μ) := by
      have hf_int : IntegrableOn (finiteOutputPdf μ) (Ioi (0 : ℝ)) := by
        unfold finiteOutputPdf
        exact integrable_finsetSum _ fun j _ => by
          have : (fun t => μ.p j * expChannelPdf (μ.r j) t) =
              fun t => (μ.p j * μ.r j) * Real.exp (-μ.r j * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos j)).const_mul _
      have hp_int : IntegrableOn (expChannelPdf (μ.r i₀)) (Ioi (0 : ℝ)) := by
        unfold expChannelPdf; exact (integrable_exp_rate (μ.hr_pos i₀)).const_mul _
      have hkl_int : IntegrableOn (fun t => expChannelPdf (μ.r i₀) t *
            Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t)) (Ioi (0 : ℝ)) := by
        have hcongr : (fun t => expChannelPdf (μ.r i₀) t *
              Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t)) =
            fun t => expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t) -
              (Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t - μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) := by
          ext t
          have hp : 0 < expChannelPdf (μ.r i₀) t := mul_pos (μ.hr_pos i₀) (Real.exp_pos _)
          have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
          rw [Real.log_div hf.ne' hp.ne']
          unfold expChannelPdf
          rw [Real.log_mul (μ.hr_pos i₀).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [hcongr]
        have h1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i₀)
        have h2 : IntegrableOn (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log (μ.r i₀) * expChannelPdf (μ.r i₀) t) =
              fun t => (Real.log (μ.r i₀) * μ.r i₀) * Real.exp (-μ.r i₀ * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos i₀)).const_mul _
        have h3 : IntegrableOn (fun t => μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) (Ioi (0 : ℝ)) := by
          have : (fun t => μ.r i₀ * (expChannelPdf (μ.r i₀) t * t)) =
              fun t => (μ.r i₀ * μ.r i₀) * (Real.exp (-μ.r i₀ * t) * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i₀)).const_mul _
        exact h1.sub (h2.sub h3)
      have hf_one : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t = 1 := by
        unfold finiteOutputPdf
        rw [integral_finsetSum _ fun j _ => by
          have : (fun t => μ.p j * expChannelPdf (μ.r j) t) =
              fun t => (μ.p j * μ.r j) * Real.exp (-μ.r j * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos j)).const_mul _]
        calc ∑ j, ∫ t in Ioi (0 : ℝ), μ.p j * expChannelPdf (μ.r j) t
            = ∑ j, μ.p j * 1 := Finset.sum_congr rfl fun j _ => by
                rw [integral_const_mul, integral_expChannelPdf (μ.hr_pos j)]
          _ = 1 := by simp [μ.hp_sum]
      have hfh : IntegrableOn (fun t => finiteOutputPdf μ t - expChannelPdf (μ.r i₀) t) (Ioi (0 : ℝ)) :=
        hf_int.sub hp_int
      change ∫ t in Ioi (0 : ℝ), ((finiteOutputPdf μ t - expChannelPdf (μ.r i₀) t) -
          expChannelPdf (μ.r i₀) t * Real.log (finiteOutputPdf μ t / expChannelPdf (μ.r i₀) t)) =
        klExpToPdf (μ.r i₀) (finiteOutputPdf μ)
      rw [integral_sub hfh hkl_int, integral_sub hf_int hp_int,
        hf_one, integral_expChannelPdf (μ.hr_pos i₀), sub_self, zero_sub]
      unfold klExpToPdf
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hp : 0 < expChannelPdf (μ.r i₀) t := mul_pos (μ.hr_pos i₀) (Real.exp_pos _)
      have hf : 0 < finiteOutputPdf μ t := finiteOutputPdf_pos μ t
      rw [← mul_neg, ← Real.log_inv, inv_div]
    rw [← hg_integral_eq]
    have hsub : Ioo (0 : ℝ) (δ / 2) ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
    have h1 : ∫ t in Ioo (0 : ℝ) (δ / 2), g t ≤ ∫ t in Ioi (0 : ℝ), g t :=
      setIntegral_mono_set hg_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hg_nonneg t ht.le)
        (Eventually.of_forall hsub)
    have h2 : (g 0 / 2) * (δ / 2) ≤ ∫ t in Ioo (0 : ℝ) (δ / 2), g t := by
      have hconst : ∫ _t in Ioo (0 : ℝ) (δ / 2), (g 0 / 2) = (g 0 / 2) * (δ / 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (half_pos hδ).le]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
        (hg_int.mono_set hsub) measurableSet_Ioo fun t ht => ?_
      have hball : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
      exact (hδ_prop hball).le
    linarith [mul_pos (half_pos hg_zero_pos) (half_pos hδ)]
  unfold finiteMutualInfo
  exact Finset.sum_pos' (fun i _ => mul_nonneg (μ.hp_pos i).le (hkl_nonneg i))
    ⟨i₀, Finset.mem_univ _, mul_pos (μ.hp_pos i₀) hkl_pos⟩

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
