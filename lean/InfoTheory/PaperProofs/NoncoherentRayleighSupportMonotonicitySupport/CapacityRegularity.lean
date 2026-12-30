import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.CitedInputs

/-!
# Proposition 1 (Part 2): Concavity, Uniqueness, Capacity Bounds, and Binding Budget

Formalizes the convexity, uniqueness, and capacity-bound properties of `rayleighCapacity P`:
- Convex mixtures of `FiniteRateInput`s and the exact KL concavity identity
  `I(θ μ₁ + (1 - θ) μ₂) - (θ I(μ₁) + (1 - θ) I(μ₂)) = θ D(f₁ ‖ f_mix) + (1 - θ) D(f₂ ‖ f_mix)`.
- Strict positivity of `D(f₁ ‖ f₂)` for distinct output densities, and uniqueness of the
  canonical ordered optimal law `μ_P` (via `expPoly_linIndep`).
- Concavity of `C(P)` on `[0, ∞)`.
- Both upper bounds and the lower bound of eq. (7):
  `log L - h ≤ C(P) ≤ min(log B, log(1 + L) + κ₀)`.
- Strict monotonicity, binding power constraint `𝔼_{μ_P}[1/r] = 1 + P`, and strict concavity
  of `C(P)` on `(0, ∞)`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Helper Integrability and KL Divergence Between Output Densities -/

lemma integrable_finiteOutputPdf {m : ℕ} (μ : FiniteRateInput m) :
    IntegrableOn (finiteOutputPdf μ) (Ioi (0 : ℝ)) := by
  unfold finiteOutputPdf
  exact integrable_finsetSum _ fun i _ => by
    have : (fun t => μ.p i * expChannelPdf (μ.r i) t) =
        fun t => (μ.p i * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
    rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _

lemma integral_finiteOutputPdf {m : ℕ} (μ : FiniteRateInput m) :
    ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t = 1 := by
  unfold finiteOutputPdf
  rw [integral_finsetSum _ fun i _ => by
    have : (fun t => μ.p i * expChannelPdf (μ.r i) t) =
        fun t => (μ.p i * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
    rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _]
  calc ∑ i, ∫ t in Ioi (0 : ℝ), μ.p i * expChannelPdf (μ.r i) t
      = ∑ i, μ.p i * 1 := Finset.sum_congr rfl fun i _ => by
          rw [integral_const_mul, integral_expChannelPdf (μ.hr_pos i)]
    _ = 1 := by simp [μ.hp_sum]

lemma integral_t_mul_finiteOutputPdf {m : ℕ} (μ : FiniteRateInput m) :
    ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * t = finiteMeanPower μ := by
  have heq : (fun t => finiteOutputPdf μ t * t) =
      fun t => ∑ i, μ.p i * (expChannelPdf (μ.r i) t * t) := by
    ext t; unfold finiteOutputPdf; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq, integral_finsetSum _ fun i _ => by
    have : (fun t => μ.p i * (expChannelPdf (μ.r i) t * t)) =
        fun t => (μ.p i * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
    rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _]
  unfold finiteMeanPower
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_t_mul_expChannelPdf (μ.hr_pos i), div_eq_mul_inv]

/-- KL divergence `D(f_μ ‖ f_ν)` between the output densities of two finite rate inputs. -/
noncomputable def outputPdfKL {m₁ m₂ : ℕ} (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) : ℝ :=
  ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ₁ t * Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t)

lemma integrable_outputPdf_mul_log_ratio {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) :
    IntegrableOn (fun t => finiteOutputPdf μ₁ t *
      Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t)) (Ioi (0 : ℝ)) := by
  have heq : (fun t => finiteOutputPdf μ₁ t * Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t)) =
      fun t => ∑ i, μ₁.p i * (expChannelPdf (μ₁.r i) t * Real.log (finiteOutputPdf μ₁ t) -
        expChannelPdf (μ₁.r i) t * Real.log (finiteOutputPdf μ₂ t)) := by
    ext t
    rw [Real.log_div (finiteOutputPdf_pos μ₁ t).ne' (finiteOutputPdf_pos μ₂ t).ne']
    conv_lhs => arg 1; unfold finiteOutputPdf
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ =>
    ((integrable_expChannelPdf_mul_log_finiteOutputPdf μ₁ (μ₁.hr_pos i)).sub
      (integrable_expChannelPdf_mul_log_finiteOutputPdf μ₂ (μ₁.hr_pos i))).const_mul _

/-- Gibbs inequality: `D(f_μ₁ ‖ f_μ₂) ≥ 0`. -/
theorem outputPdfKL_nonneg {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) :
    0 ≤ outputPdfKL μ₁ μ₂ := by
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      finiteOutputPdf μ₁ t - finiteOutputPdf μ₂ t ≤
        finiteOutputPdf μ₁ t * Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t) := by
    intro t _
    have h1 := finiteOutputPdf_pos μ₁ t
    have h2 := finiteOutputPdf_pos μ₂ t
    have hlog := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have hmul := mul_le_mul_of_nonneg_left hlog h1.le
    have hinv : Real.log (finiteOutputPdf μ₂ t / finiteOutputPdf μ₁ t) =
        -Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hmul
    have halg : finiteOutputPdf μ₁ t * (finiteOutputPdf μ₂ t / finiteOutputPdf μ₁ t - 1) =
        finiteOutputPdf μ₂ t - finiteOutputPdf μ₁ t := by field_simp [h1.ne']
    linarith
  have hint := setIntegral_mono_on
    ((integrable_finiteOutputPdf μ₁).sub (integrable_finiteOutputPdf μ₂))
    (integrable_outputPdf_mul_log_ratio μ₁ μ₂) measurableSet_Ioi hle
  have hzero : ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ₁ - finiteOutputPdf μ₂) t = 0 := by
    change ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ₁ t - finiteOutputPdf μ₂ t) = 0
    rw [integral_sub (integrable_finiteOutputPdf μ₁) (integrable_finiteOutputPdf μ₂),
      integral_finiteOutputPdf μ₁, integral_finiteOutputPdf μ₂, sub_self]
  exact hzero.symm.trans_le hint

/-- Strict Gibbs inequality: if `f_μ₁ t₀ ≠ f_μ₂ t₀` for some `t₀ > 0`, then `D(f_μ₁ ‖ f_μ₂) > 0`. -/
theorem outputPdfKL_pos_of_ne {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hne : finiteOutputPdf μ₁ t₀ ≠ finiteOutputPdf μ₂ t₀) :
    0 < outputPdfKL μ₁ μ₂ := by
  let g : ℝ → ℝ := fun t =>
    finiteOutputPdf μ₁ t * Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t) -
      (finiteOutputPdf μ₁ t - finiteOutputPdf μ₂ t)
  have hg_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t _ => by
    have h1 := finiteOutputPdf_pos μ₁ t
    have h2 := finiteOutputPdf_pos μ₂ t
    have hlog := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have hmul := mul_le_mul_of_nonneg_left hlog h1.le
    have hinv : Real.log (finiteOutputPdf μ₂ t / finiteOutputPdf μ₁ t) =
        -Real.log (finiteOutputPdf μ₁ t / finiteOutputPdf μ₂ t) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hmul
    have halg : finiteOutputPdf μ₁ t * (finiteOutputPdf μ₂ t / finiteOutputPdf μ₁ t - 1) =
        finiteOutputPdf μ₂ t - finiteOutputPdf μ₁ t := by field_simp [h1.ne']
    dsimp [g]; linarith
  have hg_pos : 0 < g t₀ := by
    have h1 := finiteOutputPdf_pos μ₁ t₀
    have h2 := finiteOutputPdf_pos μ₂ t₀
    have hdiv_ne : finiteOutputPdf μ₂ t₀ / finiteOutputPdf μ₁ t₀ ≠ 1 := by
      intro h; exact hne ((div_eq_one_iff_eq h1.ne').mp h).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos h2 h1) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hlog h1
    have hinv : Real.log (finiteOutputPdf μ₂ t₀ / finiteOutputPdf μ₁ t₀) =
        -Real.log (finiteOutputPdf μ₁ t₀ / finiteOutputPdf μ₂ t₀) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hmul
    have halg : finiteOutputPdf μ₁ t₀ * (finiteOutputPdf μ₂ t₀ / finiteOutputPdf μ₁ t₀ - 1) =
        finiteOutputPdf μ₂ t₀ - finiteOutputPdf μ₁ t₀ := by field_simp [h1.ne']
    dsimp [g]; linarith
  have hg_cont : Continuous g := by
    have hf1 : Continuous (finiteOutputPdf μ₁) := by unfold finiteOutputPdf expChannelPdf; fun_prop
    have hf2 : Continuous (finiteOutputPdf μ₂) := by unfold finiteOutputPdf expChannelPdf; fun_prop
    dsimp [g]
    exact (hf1.mul (Continuous.log (hf1.div hf2 fun t => (finiteOutputPdf_pos μ₂ t).ne')
      fun t => (div_pos (finiteOutputPdf_pos μ₁ t) (finiteOutputPdf_pos μ₂ t)).ne')).sub (hf1.sub hf2)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrable_outputPdf_mul_log_ratio μ₁ μ₂).sub
      ((integrable_finiteOutputPdf μ₁).sub (integrable_finiteOutputPdf μ₂))
  have hg_eq : ∫ t in Ioi (0 : ℝ), g t = outputPdfKL μ₁ μ₂ := by
    dsimp [g, outputPdfKL]
    have h12 : IntegrableOn (fun t => finiteOutputPdf μ₁ t - finiteOutputPdf μ₂ t) (Ioi (0 : ℝ)) :=
      (integrable_finiteOutputPdf μ₁).sub (integrable_finiteOutputPdf μ₂)
    rw [integral_sub (integrable_outputPdf_mul_log_ratio μ₁ μ₂) h12,
      integral_sub (integrable_finiteOutputPdf μ₁) (integrable_finiteOutputPdf μ₂),
      integral_finiteOutputPdf μ₁, integral_finiteOutputPdf μ₂, sub_self, sub_zero]
  rw [← hg_eq]
  have hev := (hg_cont.continuousAt (x := t₀)).eventually (lt_mem_nhds (half_lt_self hg_pos))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  let ε := min (δ / 2) (t₀ / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos ht₀)
  have hsub : Ioo (t₀ - ε) (t₀ + ε) ⊆ Ioi (0 : ℝ) := fun t ht =>
    show (0 : ℝ) < t by have : ε ≤ t₀ / 2 := min_le_right _ _; linarith [ht.1]
  have h1 : ∫ t in Ioo (t₀ - ε) (t₀ + ε), g t ≤ ∫ t in Ioi (0 : ℝ), g t :=
    setIntegral_mono_set hg_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hg_nn t ht)
      (Eventually.of_forall hsub)
  have h2 : (g t₀ / 2) * (2 * ε) ≤ ∫ t in Ioo (t₀ - ε) (t₀ + ε), g t := by
    have hconst : ∫ _t in Ioo (t₀ - ε) (t₀ + ε), (g t₀ / 2) = (g t₀ / 2) * (2 * ε) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
      (hg_int.mono_set hsub) measurableSet_Ioo fun t ht => ?_
    have hball : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have : ε ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    exact (hδ_prop hball).le
  linarith [mul_pos (half_pos hg_pos) (by linarith : 0 < 2 * ε)]

/-! ### Convex Mixture of Two Finite Rate Inputs -/

/-- Convex mixture `θ μ₁ + (1 - θ) μ₂` of two finite discrete inputs for `0 < θ < 1`. -/
noncomputable def mixFiniteRateInput {m₁ m₂ : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) : FiniteRateInput (m₁ + m₂) where
  p := Fin.addCases (fun i => θ * μ₁.p i) (fun j => (1 - θ) * μ₂.p j)
  r := Fin.addCases μ₁.r μ₂.r
  hp_pos := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left]; exact mul_pos hθ0 (μ₁.hp_pos i)
    · simp only [Fin.addCases_right]; exact mul_pos (by linarith) (μ₂.hp_pos j)
  hp_sum := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, μ₁.hp_sum, μ₂.hp_sum]
    ring
  hr_pos := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left]; exact μ₁.hr_pos i
    · simp only [Fin.addCases_right]; exact μ₂.hr_pos j
  hr_le_one := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left]; exact μ₁.hr_le_one i
    · simp only [Fin.addCases_right]; exact μ₂.hr_le_one j

lemma finiteOutputPdf_mix {m₁ m₂ : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) (t : ℝ) :
    finiteOutputPdf (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂) t =
      θ * finiteOutputPdf μ₁ t + (1 - θ) * finiteOutputPdf μ₂ t := by
  unfold finiteOutputPdf mixFiniteRateInput
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]

lemma finiteMeanPower_mix {m₁ m₂ : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) :
    finiteMeanPower (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂) =
      θ * finiteMeanPower μ₁ + (1 - θ) * finiteMeanPower μ₂ := by
  unfold finiteMeanPower mixFiniteRateInput
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, mul_div_assoc, ← Finset.mul_sum]

/-- Exact identity for the mutual information of a convex mixture:
`I(θ μ₁ + (1 - θ) μ₂) = θ I(μ₁) + (1 - θ) I(μ₂) + θ D(f₁ ‖ f_mix) + (1 - θ) D(f₂ ‖ f_mix)`. -/
theorem finiteMutualInfo_mix_eq {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) :
    let μ := mixFiniteRateInput hθ0 hθ1 μ₁ μ₂
    finiteMutualInfo μ =
      θ * finiteMutualInfo μ₁ + (1 - θ) * finiteMutualInfo μ₂ +
        θ * outputPdfKL μ₁ μ + (1 - θ) * outputPdfKL μ₂ μ := by
  intro μ
  haveI : NeZero (m₁ + m₂) := ⟨by have := NeZero.ne m₁; omega⟩
  -- Helper: ∑ p_i * D(p_{r_i} ‖ f_μ) = I(ν) + D(f_ν ‖ f_μ)
  have hdecomp : ∀ {k : ℕ} [NeZero k] (ν : FiniteRateInput k),
      ∑ i, ν.p i * klExpToPdf (ν.r i) (finiteOutputPdf μ) =
        finiteMutualInfo ν + outputPdfKL ν μ := by
    intro k _ ν
    have hterm : ∀ i : Fin k, klExpToPdf (ν.r i) (finiteOutputPdf μ) -
        klExpToPdf (ν.r i) (finiteOutputPdf ν) =
        ∫ t in Ioi (0 : ℝ), expChannelPdf (ν.r i) t *
          Real.log (finiteOutputPdf ν t / finiteOutputPdf μ t) := by
      intro i
      have hkl_int : ∀ {n : ℕ} [NeZero n] (η : FiniteRateInput n),
          IntegrableOn (fun t => expChannelPdf (ν.r i) t *
            Real.log (expChannelPdf (ν.r i) t / finiteOutputPdf η t)) (Ioi (0 : ℝ)) := by
        intro n _ η
        have heq : (fun t => expChannelPdf (ν.r i) t *
              Real.log (expChannelPdf (ν.r i) t / finiteOutputPdf η t)) =
            fun t => (Real.log (ν.r i) * expChannelPdf (ν.r i) t -
              ν.r i * (expChannelPdf (ν.r i) t * t)) -
              expChannelPdf (ν.r i) t * Real.log (finiteOutputPdf η t) := by
          ext t
          have hp : 0 < expChannelPdf (ν.r i) t := mul_pos (ν.hr_pos i) (Real.exp_pos _)
          rw [Real.log_div hp.ne' (finiteOutputPdf_pos η t).ne']
          conv_lhs => arg 2; arg 1; unfold expChannelPdf
          rw [Real.log_mul (ν.hr_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [heq]
        have h1 : IntegrableOn (fun t => Real.log (ν.r i) * expChannelPdf (ν.r i) t) (Ioi (0 : ℝ)) := by
          have : (fun t => Real.log (ν.r i) * expChannelPdf (ν.r i) t) =
              fun t => (Real.log (ν.r i) * ν.r i) * Real.exp (-ν.r i * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (ν.hr_pos i)).const_mul _
        have h2 : IntegrableOn (fun t => ν.r i * (expChannelPdf (ν.r i) t * t)) (Ioi (0 : ℝ)) := by
          have : (fun t => ν.r i * (expChannelPdf (ν.r i) t * t)) =
              fun t => (ν.r i * ν.r i) * (Real.exp (-ν.r i * t) * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_time_exp_rate (ν.hr_pos i)).const_mul _
        exact (h1.sub h2).sub (integrable_expChannelPdf_mul_log_finiteOutputPdf η (ν.hr_pos i))
      unfold klExpToPdf
      rw [← integral_sub (hkl_int μ) (hkl_int ν)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hp : 0 < expChannelPdf (ν.r i) t := mul_pos (ν.hr_pos i) (Real.exp_pos _)
      rw [Real.log_div hp.ne' (finiteOutputPdf_pos μ t).ne',
        Real.log_div hp.ne' (finiteOutputPdf_pos ν t).ne',
        Real.log_div (finiteOutputPdf_pos ν t).ne' (finiteOutputPdf_pos μ t).ne']
      ring
    have hkl_sum : outputPdfKL ν μ =
        ∑ i, ν.p i * ∫ t in Ioi (0 : ℝ), expChannelPdf (ν.r i) t *
          Real.log (finiteOutputPdf ν t / finiteOutputPdf μ t) := by
      unfold outputPdfKL
      have heq : (fun t => finiteOutputPdf ν t * Real.log (finiteOutputPdf ν t / finiteOutputPdf μ t)) =
          fun t => ∑ i, ν.p i * (expChannelPdf (ν.r i) t *
            Real.log (finiteOutputPdf ν t / finiteOutputPdf μ t)) := by
        ext t; conv_lhs => arg 1; unfold finiteOutputPdf
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      · intro i _
        have heq' : (fun t => ν.p i * (expChannelPdf (ν.r i) t *
              Real.log (finiteOutputPdf ν t / finiteOutputPdf μ t))) =
            fun t => ν.p i * (expChannelPdf (ν.r i) t * Real.log (finiteOutputPdf ν t) -
              expChannelPdf (ν.r i) t * Real.log (finiteOutputPdf μ t)) := by
          ext t; rw [Real.log_div (finiteOutputPdf_pos ν t).ne' (finiteOutputPdf_pos μ t).ne']; ring
        rw [heq']
        exact ((integrable_expChannelPdf_mul_log_finiteOutputPdf ν (ν.hr_pos i)).sub
          (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (ν.hr_pos i))).const_mul _
    rw [hkl_sum]; unfold finiteMutualInfo
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [← hterm i]; ring
  have hLHS : finiteMutualInfo μ =
      θ * (∑ i, μ₁.p i * klExpToPdf (μ₁.r i) (finiteOutputPdf μ)) +
      (1 - θ) * (∑ j, μ₂.p j * klExpToPdf (μ₂.r j) (finiteOutputPdf μ)) := by
    unfold finiteMutualInfo
    rw [Fin.sum_univ_add]
    simp only [μ, mixFiniteRateInput, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]
  rw [hLHS, hdecomp μ₁, hdecomp μ₂]
  ring

/-- Concavity of `finiteMutualInfo` under convex mixtures (strict when output densities differ). -/
theorem finiteMutualInfo_mix_ge {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) :
    θ * finiteMutualInfo μ₁ + (1 - θ) * finiteMutualInfo μ₂ ≤
      finiteMutualInfo (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂) := by
  haveI : NeZero (m₁ + m₂) := ⟨by have := NeZero.ne m₁; omega⟩
  rw [finiteMutualInfo_mix_eq hθ0 hθ1 μ₁ μ₂]
  linarith [mul_nonneg hθ0.le (outputPdfKL_nonneg μ₁ (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂)),
    mul_nonneg (by linarith : 0 ≤ 1 - θ) (outputPdfKL_nonneg μ₂ (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂))]

theorem finiteMutualInfo_mix_gt {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hne : finiteOutputPdf μ₁ t₀ ≠ finiteOutputPdf μ₂ t₀) :
    θ * finiteMutualInfo μ₁ + (1 - θ) * finiteMutualInfo μ₂ <
      finiteMutualInfo (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂) := by
  haveI : NeZero (m₁ + m₂) := ⟨by have := NeZero.ne m₁; omega⟩
  have hne1 : finiteOutputPdf μ₁ t₀ ≠ finiteOutputPdf (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂) t₀ := by
    rw [finiteOutputPdf_mix]; intro h; apply hne; nlinarith
  have hpos1 := outputPdfKL_pos_of_ne μ₁ (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂) ht₀ hne1
  have hnn2 := outputPdfKL_nonneg μ₂ (mixFiniteRateInput hθ0 hθ1 μ₁ μ₂)
  rw [finiteMutualInfo_mix_eq hθ0 hθ1 μ₁ μ₂]
  linarith [mul_pos hθ0 hpos1, mul_nonneg (by linarith : 0 ≤ 1 - θ) hnn2]

/-! ### Uniqueness of Ordered Finite Rate Input from Output Density -/

/-- Two ordered finite rate inputs with identical output densities on `(0, ∞)` have the same
cardinality, rates, and probabilities. -/
theorem ordered_unique_of_outputPdf_eq {m₁ m₂ : ℕ}
    (μ₁ : OrderedFiniteRateInput m₁) (μ₂ : OrderedFiniteRateInput m₂)
    (hpdf : ∀ t > 0, finiteOutputPdf μ₁.toFiniteRateInput t =
      finiteOutputPdf μ₂.toFiniteRateInput t) :
    ∃ hcard : m₁ = m₂,
      (∀ i : Fin m₁, μ₁.r i = μ₂.r (i.cast hcard)) ∧
      (∀ i : Fin m₁, μ₁.p i = μ₂.p (i.cast hcard)) := by
  -- Use expPoly_linIndep on the merged set of distinct rates!
  classical
  -- First show the range of μ₁.r equals the range of μ₂.r, and coefficients match on each rate.
  have hrange : ∀ r : ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = r), μ₁.p i * μ₁.r i) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = r), μ₂.p j * μ₂.r j) := by
    let S : Finset ℝ := Finset.univ.image μ₁.r ∪ Finset.univ.image μ₂.r
    let k := S.card
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let rates : Fin k → ℝ := fun idx => (e idx).1
    have hrates_inj : Function.Injective rates := fun a b hab =>
      e.injective (Subtype.ext hab)
    let c : Fin k → ℝ := fun idx =>
      (∑ i ∈ Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = rates idx), μ₁.p i * μ₁.r i) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = rates idx), μ₂.p j * μ₂.r j)
    let P : Fin k → Polynomial ℝ := fun idx => Polynomial.C (c idx)
    have hzero : ∀ t > 0, expPoly P rates t = 0 := by
      intro t ht
      unfold expPoly
      simp only [P, Polynomial.eval_C, c, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ idx : Fin k,
          (∑ i ∈ Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = rates idx), μ₁.p i * μ₁.r i) *
            Real.exp (-rates idx * t) = finiteOutputPdf μ₁.toFiniteRateInput t := by
        calc ∑ idx : Fin k,
              (∑ i ∈ Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = rates idx), μ₁.p i * μ₁.r i) *
                Real.exp (-rates idx * t)
            = ∑ s ∈ S, (∑ i ∈ Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = s),
                μ₁.p i * μ₁.r i * Real.exp (-s * t)) := by
              rw [← Finset.sum_attach S]
              refine Fintype.sum_equiv e _ _ fun idx => ?_
              rw [Finset.sum_mul]
          _ = ∑ s ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = s),
                μ₁.p i * expChannelPdf (μ₁.r i) t := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
              have hri : μ₁.r i = s := (Finset.mem_filter.mp hi).2
              unfold expChannelPdf; rw [hri]; ring
          _ = ∑ i : Fin m₁, μ₁.p i * expChannelPdf (μ₁.r i) t := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := μ₁.r) (t := S)
                (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
          _ = finiteOutputPdf μ₁.toFiniteRateInput t := rfl
      have h2 : ∑ idx : Fin k,
          (∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = rates idx), μ₂.p j * μ₂.r j) *
            Real.exp (-rates idx * t) = finiteOutputPdf μ₂.toFiniteRateInput t := by
        calc ∑ idx : Fin k,
              (∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = rates idx), μ₂.p j * μ₂.r j) *
                Real.exp (-rates idx * t)
            = ∑ s ∈ S, (∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = s),
                μ₂.p j * μ₂.r j * Real.exp (-s * t)) := by
              rw [← Finset.sum_attach S]
              refine Fintype.sum_equiv e _ _ fun idx => ?_
              rw [Finset.sum_mul]
          _ = ∑ s ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = s),
                μ₂.p j * expChannelPdf (μ₂.r j) t := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => ?_
              have hrj : μ₂.r j = s := (Finset.mem_filter.mp hj).2
              unfold expChannelPdf; rw [hrj]; ring
          _ = ∑ j : Fin m₂, μ₂.p j * expChannelPdf (μ₂.r j) t := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := μ₂.r) (t := S)
                (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
          _ = finiteOutputPdf μ₂.toFiniteRateInput t := rfl
      rw [h1, h2, hpdf t ht, sub_self]
    have hP0 := expPoly_linIndep P rates hrates_inj hzero
    intro r
    by_cases hr : r ∈ S
    · let idx := e.symm ⟨r, hr⟩
      have hidx : rates idx = r := by simp [rates, idx]
      have hc0 : c idx = 0 := Polynomial.C_eq_zero.mp (hP0 idx)
      dsimp [c] at hc0
      rw [hidx] at hc0
      linarith
    · have h1 : Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = r) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact hr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
      have h2 : Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = r) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact hr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩))
      simp [h1, h2]
  -- Deduce image μ₁.r = image μ₂.r
  have himg : Finset.univ.image μ₁.r = Finset.univ.image μ₂.r := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hpos : 0 < ∑ i' ∈ Finset.univ.filter (fun i' : Fin m₁ => μ₁.r i' = μ₁.r i),
          μ₁.p i' * μ₁.r i' :=
        Finset.sum_pos' (fun i' _ => mul_nonneg (μ₁.hp_pos i').le (μ₁.hr_pos i').le)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, mul_pos (μ₁.hp_pos i) (μ₁.hr_pos i)⟩
      rw [hrange (μ₁.r i)] at hpos
      have hne : (Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = μ₁.r i)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨j, rfl⟩
      have hpos : 0 < ∑ j' ∈ Finset.univ.filter (fun j' : Fin m₂ => μ₂.r j' = μ₂.r j),
          μ₂.p j' * μ₂.r j' :=
        Finset.sum_pos' (fun j' _ => mul_nonneg (μ₂.hp_pos j').le (μ₂.hr_pos j').le)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, mul_pos (μ₂.hp_pos j) (μ₂.hr_pos j)⟩
      rw [← hrange (μ₂.r j)] at hpos
      have hne : (Finset.univ.filter (fun i : Fin m₁ => μ₁.r i = μ₂.r j)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  -- Since μ₁.r and μ₂.r are StrictAnti, they have the same cardinality and match index-by-index!
  have hcard : m₁ = m₂ := by
    have h1 := Finset.card_image_of_injective Finset.univ μ₁.hr_anti.injective
    have h2 := Finset.card_image_of_injective Finset.univ μ₂.hr_anti.injective
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    rw [← h1, himg, h2]
  -- Two StrictAnti maps Fin m₁ → ℝ with the same image must be equal!
  have hr_eq : ∀ i : Fin m₁, μ₁.r i = μ₂.r (i.cast hcard) := by
    -- Induction on i.1 (or order-isomorphism uniqueness of Fin m₁ with OrderDual)
    let f₁ : Fin m₁ → ℝᵒᵈ := fun i => OrderDual.toDual (μ₁.r i)
    let f₂ : Fin m₁ → ℝᵒᵈ := fun i => OrderDual.toDual (μ₂.r (i.cast hcard))
    have hf1 : StrictMono f₁ := fun a b hab => μ₁.hr_anti hab
    have hf2 : StrictMono f₂ := fun a b hab => μ₂.hr_anti (by exact hab)
    have hrange_eq : Set.range f₁ = Set.range f₂ := by
      ext x
      simp only [Set.mem_range, f₁, f₂]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : μ₁.r i ∈ Finset.univ.image μ₂.r := by
          rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        refine ⟨j.cast hcard.symm, ?_⟩
        simpa [hj] using hi
      · rintro ⟨i, hi⟩
        have hmem : μ₂.r (i.cast hcard) ∈ Finset.univ.image μ₁.r := by
          rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        refine ⟨j, ?_⟩
        simpa [hj] using hi
    -- Prove f₁ i = f₂ i by strong induction on i.1
    suffices h : ∀ (k : ℕ) (hk : k < m₁), f₁ ⟨k, hk⟩ = f₂ ⟨k, hk⟩ by
      intro i; exact OrderDual.toDual.injective (h i.1 i.2)
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let i : Fin m₁ := ⟨k, hk⟩
      have hmem1 : f₁ i ∈ Set.range f₂ := by rw [← hrange_eq]; exact ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem1
      have hji : ¬ j < i := fun hlt => by
        have h1 := ih j.1 hlt j.2
        have h2 : f₁ j = f₁ i := h1.trans hj
        have hjeq : j = i := hf1.injective h2
        exact lt_irrefl i (hjeq ▸ hlt)
      have hij : ¬ i < j := fun hlt => by
        have hmem2 : f₂ i ∈ Set.range f₁ := by rw [hrange_eq]; exact ⟨i, rfl⟩
        obtain ⟨k', hk'⟩ := hmem2
        have hki : k' < i := hf1.lt_iff_lt.mp (by rw [hk', ← hj]; exact hf2 hlt)
        have h1 := ih k'.1 hki k'.2
        have h2 : f₂ k' = f₂ i := h1.symm.trans hk'
        have hkeq : k' = i := hf2.injective h2
        exact lt_irrefl i (hkeq ▸ hki)
      have heq : j = i := le_antisymm (not_lt.mp hij) (not_lt.mp hji)
      rw [← hj, heq]
  have hp_eq : ∀ i : Fin m₁, μ₁.p i = μ₂.p (i.cast hcard) := by
    intro i
    have h := hrange (μ₁.r i)
    have hf1 : Finset.univ.filter (fun i' : Fin m₁ => μ₁.r i' = μ₁.r i) = {i} := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun heq => μ₁.hr_anti.injective heq, fun heq => by rw [heq]⟩
    have hf2 : Finset.univ.filter (fun j : Fin m₂ => μ₂.r j = μ₁.r i) = {i.cast hcard} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hr_eq i]
      exact ⟨fun heq => μ₂.hr_anti.injective heq, fun heq => by rw [heq]⟩
    rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton, hr_eq i] at h
    exact mul_right_cancel₀ (μ₂.hr_pos (i.cast hcard)).ne' h
  exact ⟨hcard, hr_eq, hp_eq⟩

/-- **Uniqueness of the optimal ordered law (Proposition 1, Part 1):**
Any ordered finite rate input achieving `C(P)` at power `P > 0` coincides with `opt.law P hP`. -/
theorem optimal_law_unique (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    {n : ℕ} (hn : 0 < n) (ν : OrderedFiniteRateInput n)
    (hpow : finiteMeanPower ν.toFiniteRateInput ≤ 1 + P)
    (hopt : finiteMutualInfo ν.toFiniteRateInput = rayleighCapacity P) :
    ∃ hcard : n = opt.card P,
      (∀ i : Fin n, ν.r i = (opt.law P hP).r (i.cast hcard)) ∧
      (∀ i : Fin n, ν.p i = (opt.law P hP).p (i.cast hcard)) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  refine ordered_unique_of_outputPdf_eq ν (opt.law P hP) fun t ht => ?_
  by_contra hne
  let μ_mix := mixFiniteRateInput (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    ν.toFiniteRateInput (opt.law P hP).toFiniteRateInput
  have hpow_mix : finiteMeanPower μ_mix ≤ 1 + P := by
    rw [finiteMeanPower_mix]; linarith [opt.feasible hP]
  have hgt := finiteMutualInfo_mix_gt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    ν.toFiniteRateInput (opt.law P hP).toFiniteRateInput ht hne
  have hle := opt.optimal hP μ_mix hpow_mix
  rw [← rayleighCapacity_eq_optimal opt hP] at hle hgt
  linarith

/-! ### Concavity and Monotonicity of `rayleighCapacity` -/

theorem rayleighCapacity_mono {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hle : P₁ ≤ P₂) :
    rayleighCapacity P₁ ≤ rayleighCapacity P₂ := by
  refine csSup_le (achievableFiniteMI_nonempty hP₁) ?_
  rintro y ⟨m, hm, μ, hpow, rfl⟩
  exact rayleighCapacity_ge_of_admissible (hP₁.trans hle) μ (by linarith)

theorem rayleighCapacity_concaveOn : ConcaveOn ℝ (Ici (0 : ℝ)) rayleighCapacity := by
  refine ⟨convex_Ici 0, fun P₁ hP₁ P₂ hP₂ a b ha hb hab => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have ha_lt1 : a < 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  -- Show for any ε > 0, a C(P₁) + (1-a) C(P₂) - ε ≤ C(a P₁ + (1-a) P₂)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  by_contra hlt; push Not at hlt
  let δ := (a * rayleighCapacity P₁ + (1 - a) * rayleighCapacity P₂) -
    rayleighCapacity (a * P₁ + (1 - a) * P₂)
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨y₁, ⟨m₁, hm₁, μ₁, hpow₁, rfl⟩, hy₁⟩ :=
    exists_lt_of_lt_csSup (achievableFiniteMI_nonempty hP₁) (by linarith : rayleighCapacity P₁ - δ / 2 < rayleighCapacity P₁)
  obtain ⟨y₂, ⟨m₂, hm₂, μ₂, hpow₂, rfl⟩, hy₂⟩ :=
    exists_lt_of_lt_csSup (achievableFiniteMI_nonempty hP₂) (by linarith : rayleighCapacity P₂ - δ / 2 < rayleighCapacity P₂)
  let μ := mixFiniteRateInput ha_pos ha_lt1 μ₁ μ₂
  haveI : NeZero (m₁ + m₂) := ⟨by have := NeZero.ne m₁; omega⟩
  have hpow : finiteMeanPower μ ≤ 1 + (a * P₁ + (1 - a) * P₂) := by
    rw [finiteMeanPower_mix]; nlinarith
  have hle : finiteMutualInfo μ ≤ rayleighCapacity (a * P₁ + (1 - a) * P₂) :=
    rayleighCapacity_ge_of_admissible (by nlinarith [Set.mem_Ici.mp hP₁, Set.mem_Ici.mp hP₂]) μ hpow
  have hge := finiteMutualInfo_mix_ge ha_pos ha_lt1 μ₁ μ₂
  nlinarith

/-! ### Capacity Upper Bound `log(1 + L) + κ₀` and Lower Bound `log L - h` (eq. (7)) -/

/-- The absolute constant `κ₀ = log(2 e (1 + E|log E|)) - h` in Proposition 1, eq. (7). -/
noncomputable def rayleighKappa0 : ℝ :=
  Real.log (2 * Real.exp 1 * (1 + absLogExpMoment)) - rayleighH

lemma absLogExpMoment_nonneg : 0 ≤ absLogExpMoment :=
  integral_nonneg fun t => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)

/-- **Proposition 1 (Part 2, logarithmic-scale upper bound):**
For every `P ≥ 0`, `C(P) ≤ log(1 + log(1 + P)) + κ₀`. -/
theorem rayleighCapacity_le_log_one_add_L {P : ℝ} (hP : 0 ≤ P) :
    rayleighCapacity P ≤ Real.log (1 + Real.log (1 + P)) + rayleighKappa0 := by
  let B := 1 + P
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  let L := Real.log B
  have hL_nn : 0 ≤ L := Real.log_nonneg hB1
  let s := 1 + L + absLogExpMoment
  have hs_pos : 0 < s := by linarith [absLogExpMoment_nonneg]
  -- Comparison density q(t) = (1 / (2 s t)) * exp(-|log t| / s) on (0, ∞)
  let q : ℝ → ℝ := fun t => (2 * s * t)⁻¹ * Real.exp (-|Real.log t| / s)
  -- Show ∫₀^∞ q(t) dt = 1 by splitting at t = 1 into (0, 1] and (1, ∞)
  have hq_int1 : IntegrableOn q (Ioc (0 : ℝ) 1) ∧ ∫ t in Ioc (0 : ℝ) 1, q t = 1 / 2 := by
    have hcongr : EqOn q (fun t => (2 * s)⁻¹ * t ^ (s⁻¹ - 1)) (Ioc (0 : ℝ) 1) := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have hlog_np : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht.2
      simp only [q, abs_of_nonpos hlog_np, neg_neg, Real.rpow_def_of_pos ht_pos]
      rw [show (Real.log t * (s⁻¹ - 1)) = Real.log t / s - Real.log t by ring,
        Real.exp_sub, Real.exp_log ht_pos]
      field_simp [hs_pos.ne', ht_pos.ne']
    have hint_pow : IntegrableOn (fun t : ℝ => t ^ (s⁻¹ - 1)) (Ioc (0 : ℝ) 1) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.symm]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith [inv_pos.mpr hs_pos])
    have hint_q : IntegrableOn q (Ioc (0 : ℝ) 1) :=
      IntegrableOn.congr_fun (hint_pow.const_mul (2 * s)⁻¹) hcongr.symm measurableSet_Ioc
    refine ⟨hint_q, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith [inv_pos.mpr hs_pos]))]
    have hs_inv : s⁻¹ - 1 + 1 = s⁻¹ := by ring
    rw [hs_inv, Real.one_rpow, Real.zero_rpow (inv_pos.mpr hs_pos).ne', sub_zero]
    field_simp [hs_pos.ne']
  have hq_int2 : IntegrableOn q (Ioi (1 : ℝ)) ∧ ∫ t in Ioi (1 : ℝ), q t = 1 / 2 := by
    have hcongr : EqOn q (fun t => (2 * s)⁻¹ * t ^ (-s⁻¹ - 1)) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
      simp only [q, abs_of_nonneg hlog_nn, Real.rpow_def_of_pos ht_pos]
      rw [show (Real.log t * (-s⁻¹ - 1)) = -Real.log t / s - Real.log t by ring,
        Real.exp_sub, Real.exp_log ht_pos]
      field_simp [hs_pos.ne', ht_pos.ne']
    have hint_pow : IntegrableOn (fun t : ℝ => t ^ (-s⁻¹ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [inv_pos.mpr hs_pos]) zero_lt_one
    have hint_q : IntegrableOn q (Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun (hint_pow.const_mul (2 * s)⁻¹) hcongr.symm measurableSet_Ioi
    refine ⟨hint_q, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith [inv_pos.mpr hs_pos]) zero_lt_one]
    have hs_inv : -s⁻¹ - 1 + 1 = -s⁻¹ := by ring
    rw [hs_inv, Real.one_rpow]
    field_simp [hs_pos.ne']
  have hq_int : IntegrableOn q (Ioi (0 : ℝ)) := by
    have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hu]; exact hq_int1.1.union hq_int2.1
  have hq_one : ∫ t in Ioi (0 : ℝ), q t = 1 := by
    have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
    rw [hu, setIntegral_union hdisj measurableSet_Ioi hq_int1.1 hq_int2.1, hq_int1.2, hq_int2.2]
    norm_num
  -- Now bound finiteMutualInfo μ for any admissible μ
  refine csSup_le (achievableFiniteMI_nonempty hP) ?_
  rintro y ⟨m, hm, μ, hpow, rfl⟩
  have hq_pos : ∀ t > 0, 0 < q t := fun t ht => mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)
  -- Step 1: ∫ f log(q/f) ≤ 0 by Gibbs
  have hlogq_eq : ∀ t > 0, Real.log (q t) = -Real.log (2 * s) - Real.log t - |Real.log t| / s := by
    intro t ht
    dsimp [q]
    rw [Real.log_mul (inv_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul (by positivity : (2 * s : ℝ) ≠ 0) ht.ne', Real.log_exp]
    ring
  have hf_logq_int : IntegrableOn (fun t => finiteOutputPdf μ t * Real.log (q t)) (Ioi (0 : ℝ)) := by
    have hcongr : (fun t => finiteOutputPdf μ t * Real.log (q t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => ∑ i, μ.p i * ((-Real.log (2 * s)) * expChannelPdf (μ.r i) t -
          expChannelPdf (μ.r i) t * Real.log t -
          s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hlogq_eq t ht]
      conv_lhs => arg 1; unfold finiteOutputPdf
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine (integrable_finsetSum _ fun i _ => ?_).congr hcongr.symm
    have h1 : IntegrableOn (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
      have : (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t) =
          fun t => ((-Real.log (2 * s)) * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
    have h2 : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log t) (Ioi (0 : ℝ)) := by
      have : (fun t => expChannelPdf (μ.r i) t * Real.log t) =
          fun t => μ.r i * (Real.exp (-μ.r i * t) * Real.log t) := by ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_log_exp_rate (μ.hr_pos i)).const_mul _
    have h3 : IntegrableOn (fun t => s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) (Ioi (0 : ℝ)) := by
      have : (fun t => s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) =
          fun t => (s⁻¹ * μ.r i) * (Real.exp (-μ.r i * t) * |Real.log t|) := by ext t; unfold expChannelPdf; ring
      rw [this]; exact (integrable_abs_log_exp_rate (μ.hr_pos i)).const_mul _
    exact ((h1.sub h2).sub h3).const_mul _
  have hf_logf_int : IntegrableOn (fun t => finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t)) (Ioi (0 : ℝ)) := by
    have heq : (fun t => finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t)) =
        fun t => ∑ i, μ.p i * (expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) := by
      ext t; conv_lhs => arg 1; unfold finiteOutputPdf
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ => (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)).const_mul _
  have hgibbs : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (q t) ≤
      ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t) := by
    have hsub_le : ∫ t in Ioi (0 : ℝ), (finiteOutputPdf μ t * Real.log (q t) -
        finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t)) ≤ 0 := by
      have hle : ∀ t ∈ Ioi (0 : ℝ),
          finiteOutputPdf μ t * Real.log (q t) - finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t) ≤
            q t - finiteOutputPdf μ t := fun t ht => by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hq_pos t ht) (finiteOutputPdf_pos μ t))
        have h2 := mul_le_mul_of_nonneg_left h1 (finiteOutputPdf_pos μ t).le
        rw [Real.log_div (hq_pos t ht).ne' (finiteOutputPdf_pos μ t).ne'] at h2
        have halg : finiteOutputPdf μ t * (q t / finiteOutputPdf μ t - 1) = q t - finiteOutputPdf μ t := by
          field_simp [(finiteOutputPdf_pos μ t).ne']
        linarith
      have hint := setIntegral_mono_on (hf_logq_int.sub hf_logf_int)
        (hq_int.sub (integrable_finiteOutputPdf μ)) measurableSet_Ioi hle
      have hzero : ∫ t in Ioi (0 : ℝ), (q - finiteOutputPdf μ) t = 0 := by
        change ∫ t in Ioi (0 : ℝ), (q t - finiteOutputPdf μ t) = 0
        rw [integral_sub hq_int (integrable_finiteOutputPdf μ), hq_one, integral_finiteOutputPdf μ, sub_self]
      exact hint.trans_eq hzero
    rw [integral_sub hf_logq_int hf_logf_int] at hsub_le
    linarith
  -- Step 2: Express finiteMutualInfo μ = ∑ p_i log r_i - 1 - ∫ f log f
  have hmi_eq : finiteMutualInfo μ = (∑ i, μ.p i * Real.log (μ.r i)) - 1 -
      ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t) := by
    have hflogf_sum : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t) =
        ∑ i, μ.p i * ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) := by
      have heq : (fun t => finiteOutputPdf μ t * Real.log (finiteOutputPdf μ t)) =
          fun t => ∑ i, μ.p i * (expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) := by
        ext t; conv_lhs => arg 1; unfold finiteOutputPdf
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum _ fun i _ =>
        (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)).const_mul _]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hflogf_sum]
    unfold finiteMutualInfo
    have hkl : ∀ i, klExpToPdf (μ.r i) (finiteOutputPdf μ) =
        Real.log (μ.r i) - 1 - ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t) := by
      intro i
      have h := (kkt_laplace_identity μ 0 0 (μ.hr_pos i)).1
      -- Direct evaluation using kkt_laplace_identity or short inline
      unfold klExpToPdf
      have hcongr : (fun t => expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t))
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => (Real.log (μ.r i) * expChannelPdf (μ.r i) t - μ.r i * (expChannelPdf (μ.r i) t * t)) -
            expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hp : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos (-μ.r i * t))
        rw [Real.log_div hp.ne' (finiteOutputPdf_pos μ t).ne',
          show expChannelPdf (μ.r i) t = μ.r i * Real.exp (-μ.r i * t) from rfl,
          Real.log_mul (μ.hr_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have h1 : IntegrableOn (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t) =
            fun t => (Real.log (μ.r i) * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
      have h2 : IntegrableOn (fun t => μ.r i * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => μ.r i * (expChannelPdf (μ.r i) t * t)) =
            fun t => (μ.r i * μ.r i) * (Real.exp (-μ.r i * t) * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate (μ.hr_pos i)).const_mul _
      have h12 : IntegrableOn (fun t => Real.log (μ.r i) * expChannelPdf (μ.r i) t -
          μ.r i * (expChannelPdf (μ.r i) t * t)) (Ioi (0 : ℝ)) := h1.sub h2
      rw [integral_congr_ae hcongr, integral_sub h12 (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i)),
        integral_sub h1 h2, integral_const_mul, integral_const_mul,
        integral_expChannelPdf (μ.hr_pos i), integral_t_mul_expChannelPdf (μ.hr_pos i),
        mul_one, mul_inv_cancel₀ (μ.hr_pos i).ne']
    simp_rw [hkl, mul_sub, Finset.sum_sub_distrib, mul_one, μ.hp_sum]
  -- Step 3: Evaluate ∫ f log q = -log(2 s) + γ + ∑ p_i log r_i - (1/s) ∑ p_i ∫ p_{r_i} |log t|
  have hf_logq_ge : -Real.log (2 * s) + eulerLogConstant + (∑ i, μ.p i * Real.log (μ.r i)) - 1 ≤
      ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ t * Real.log (q t) := by
    have hcongr : (fun t => finiteOutputPdf μ t * Real.log (q t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => ∑ i, μ.p i * ((-Real.log (2 * s)) * expChannelPdf (μ.r i) t -
          expChannelPdf (μ.r i) t * Real.log t -
          s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hlogq_eq t ht]
      conv_lhs => arg 1; unfold finiteOutputPdf
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae hcongr, integral_finsetSum]
    · have hterm : ∀ i, ∫ t in Ioi (0 : ℝ), μ.p i * ((-Real.log (2 * s)) * expChannelPdf (μ.r i) t -
            expChannelPdf (μ.r i) t * Real.log t -
            s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) ≥
          μ.p i * (-Real.log (2 * s) + eulerLogConstant + Real.log (μ.r i) -
            s⁻¹ * (absLogExpMoment + |Real.log (μ.r i)|)) := by
        intro i
        have h1 : IntegrableOn (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
          have : (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t) =
              fun t => ((-Real.log (2 * s)) * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
        have h2 : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log t) (Ioi (0 : ℝ)) := by
          have : (fun t => expChannelPdf (μ.r i) t * Real.log t) =
              fun t => μ.r i * (Real.exp (-μ.r i * t) * Real.log t) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_log_exp_rate (μ.hr_pos i)).const_mul _
        have h3 : IntegrableOn (fun t => s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) (Ioi (0 : ℝ)) := by
          have : (fun t => s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) =
              fun t => (s⁻¹ * μ.r i) * (Real.exp (-μ.r i * t) * |Real.log t|) := by ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_abs_log_exp_rate (μ.hr_pos i)).const_mul _
        have h12 : IntegrableOn (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t -
            expChannelPdf (μ.r i) t * Real.log t) (Ioi (0 : ℝ)) := h1.sub h2
        rw [integral_const_mul, integral_sub h12 h3, integral_sub h1 h2,
          integral_const_mul, integral_const_mul, integral_expChannelPdf (μ.hr_pos i),
          integral_log_expChannelPdf (μ.hr_pos i)]
        have habs := integral_abs_log_expChannelPdf_le (μ.hr_pos i)
        have hs_inv_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr hs_pos.le
        have hmul := mul_le_mul_of_nonneg_left habs hs_inv_nn
        have hpmul := mul_le_mul_of_nonneg_left (show -Real.log (2 * s) + eulerLogConstant + Real.log (μ.r i) -
            s⁻¹ * (absLogExpMoment + |Real.log (μ.r i)|) ≤
            (-Real.log (2 * s) * 1 - (-eulerLogConstant - Real.log (μ.r i)) -
              s⁻¹ * ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * |Real.log t|) by linarith) (μ.hp_pos i).le
        exact hpmul
      -- Also ∑ p_i |log r_i| ≤ L by Jensen (log(1/r_i) ≤ 1/(B r_i) - 1 + log B)
      have hjensen : ∑ i, μ.p i * |Real.log (μ.r i)| ≤ L := by
        have hle_i : ∀ i, |Real.log (μ.r i)| ≤ (μ.r i)⁻¹ / B - 1 + L := fun i => by
          have hlog_np : Real.log (μ.r i) ≤ 0 := Real.log_nonpos (μ.hr_pos i).le (μ.hr_le_one i)
          rw [abs_of_nonpos hlog_np]
          have h1 := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr (μ.hr_pos i)) hB_pos)
          rw [Real.log_div (inv_pos.mpr (μ.hr_pos i)).ne' hB_pos.ne', Real.log_inv] at h1
          dsimp [L]; linarith
        calc ∑ i, μ.p i * |Real.log (μ.r i)|
            ≤ ∑ i, μ.p i * ((μ.r i)⁻¹ / B - 1 + L) := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hle_i i) (μ.hp_pos i).le
          _ = finiteMeanPower μ / B - 1 + L := by
              have : ∑ i, μ.p i * ((μ.r i)⁻¹ / B - 1 + L) =
                  (∑ i, μ.p i / μ.r i) / B + (L - 1) * (∑ i, μ.p i) := by
                rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by field_simp [(μ.hr_pos i).ne', hB_pos.ne']; ring
              rw [this, μ.hp_sum]; unfold finiteMeanPower; ring
          _ ≤ 1 - 1 + L := by linarith [(div_le_one hB_pos).mpr hpow]
          _ = L := by ring
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hterm i
      have hrhs_eq : ∑ i, μ.p i * (-Real.log (2 * s) + eulerLogConstant + Real.log (μ.r i) -
            s⁻¹ * (absLogExpMoment + |Real.log (μ.r i)|)) =
          -Real.log (2 * s) + eulerLogConstant + (∑ i, μ.p i * Real.log (μ.r i)) -
            s⁻¹ * (absLogExpMoment + ∑ i, μ.p i * |Real.log (μ.r i)|) := by
        have : ∑ i, μ.p i * (-Real.log (2 * s) + eulerLogConstant + Real.log (μ.r i) -
              s⁻¹ * (absLogExpMoment + |Real.log (μ.r i)|)) =
            (-Real.log (2 * s) + eulerLogConstant - s⁻¹ * absLogExpMoment) * (∑ i, μ.p i) +
              (∑ i, μ.p i * Real.log (μ.r i)) - s⁻¹ * (∑ i, μ.p i * |Real.log (μ.r i)|) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, μ.hp_sum]; ring
      rw [hrhs_eq] at hsum
      have hfrac : s⁻¹ * (absLogExpMoment + ∑ i, μ.p i * |Real.log (μ.r i)|) ≤ 1 := by
        rw [inv_mul_le_one₀ hs_pos]
        dsimp [s]; linarith
      linarith
    · intro i _
      have h1 : IntegrableOn (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
        have : (fun t => (-Real.log (2 * s)) * expChannelPdf (μ.r i) t) =
            fun t => ((-Real.log (2 * s)) * μ.r i) * Real.exp (-μ.r i * t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate (μ.hr_pos i)).const_mul _
      have h2 : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log t) (Ioi (0 : ℝ)) := by
        have : (fun t => expChannelPdf (μ.r i) t * Real.log t) =
            fun t => μ.r i * (Real.exp (-μ.r i * t) * Real.log t) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_log_exp_rate (μ.hr_pos i)).const_mul _
      have h3 : IntegrableOn (fun t => s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) (Ioi (0 : ℝ)) := by
        have : (fun t => s⁻¹ * (expChannelPdf (μ.r i) t * |Real.log t|)) =
            fun t => (s⁻¹ * μ.r i) * (Real.exp (-μ.r i * t) * |Real.log t|) := by ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_abs_log_exp_rate (μ.hr_pos i)).const_mul _
      exact ((h1.sub h2).sub h3).const_mul _
  -- Step 4: Combine to get I(μ) ≤ log(2 s) + 1 - h ≤ log(1 + L) + κ₀
  have hs_le : s ≤ (1 + L) * (1 + absLogExpMoment) := by
    dsimp [s]; nlinarith [absLogExpMoment_nonneg]
  have hlog_s : Real.log (2 * s) + 1 ≤ Real.log (1 + L) + Real.log (2 * Real.exp 1 * (1 + absLogExpMoment)) := by
    have h1 : Real.log (2 * s) + 1 = Real.log (2 * Real.exp 1 * s) := by
      rw [show 2 * Real.exp 1 * s = Real.exp 1 * (2 * s) by ring,
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; ring
    have h2 : Real.log (1 + L) + Real.log (2 * Real.exp 1 * (1 + absLogExpMoment)) =
        Real.log (2 * Real.exp 1 * ((1 + L) * (1 + absLogExpMoment))) := by
      have hpos1 : (0 : ℝ) < 1 + L := by linarith
      have hpos2 : (0 : ℝ) < 2 * Real.exp 1 * (1 + absLogExpMoment) :=
        mul_pos (mul_pos two_pos (Real.exp_pos 1)) (by linarith [absLogExpMoment_nonneg])
      rw [← Real.log_mul hpos1.ne' hpos2.ne']
      congr 1; ring
    rw [h1, h2]
    exact Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
  unfold rayleighKappa0 rayleighH at *
  linarith

/-- Helper: for any `t > 0`, `h > 0`, `N : ℕ`, the unimodal Riemann sum
`h * ∑_{k=0}^{N-1} (t e^{-k h}) exp(-t e^{-k h})` is at most `1 + 2 h`. -/
private lemma unimodal_exp_riemann_sum_le {t h : ℝ} (ht : 0 < t) (hh_pos : 0 < h) (N : ℕ) :
    h * ∑ k : Fin N, (t * Real.exp (-((k.1 : ℝ) * h))) *
      Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h)))) ≤ 1 + 2 * h := by
  let ψ : ℝ → ℝ := fun x => (t * Real.exp (-x)) * Real.exp (-(t * Real.exp (-x)))
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (mul_nonneg ht.le (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hψ_le1 : ∀ x, ψ x ≤ 1 := fun x => by
    have h1 : t * Real.exp (-x) + 1 ≤ Real.exp (t * Real.exp (-x)) := by
      linarith [Real.add_one_le_exp (t * Real.exp (-x))]
    have hψeq : ψ x = (t * Real.exp (-x)) / Real.exp (t * Real.exp (-x)) := by
      dsimp [ψ]; rw [Real.exp_neg (t * Real.exp (-x)), div_eq_mul_inv]
    rw [hψeq, div_le_one (Real.exp_pos _)]; linarith
  have hψ_inc : ∀ x₁ x₂, x₁ ≤ x₂ → x₂ ≤ Real.log t → ψ x₁ ≤ ψ x₂ := by
    intro x₁ x₂ hle hx₂
    have hu2 : 1 ≤ t * Real.exp (-x₂) := by
      have h1 : Real.exp (-Real.log t) ≤ Real.exp (-x₂) := Real.exp_le_exp.mpr (neg_le_neg hx₂)
      rw [Real.exp_neg (Real.log t), Real.exp_log ht] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      rwa [mul_inv_cancel₀ ht.ne'] at h2
    have hu12 : t * Real.exp (-x₂) ≤ t * Real.exp (-x₁) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) ht.le
    dsimp [ψ]
    have ha : 0 < t * Real.exp (-x₂) := lt_of_lt_of_le zero_lt_one hu2
    have hdiff : t * Real.exp (-x₁) - t * Real.exp (-x₂) ≥ 0 := sub_nonneg.mpr hu12
    have hexp : t * Real.exp (-x₁) / (t * Real.exp (-x₂)) ≤
        Real.exp (t * Real.exp (-x₁) - t * Real.exp (-x₂)) := by
      have h1 : t * Real.exp (-x₁) / (t * Real.exp (-x₂)) =
          1 + (t * Real.exp (-x₁) - t * Real.exp (-x₂)) / (t * Real.exp (-x₂)) := by
        field_simp [ha.ne']; ring
      have h2 : (t * Real.exp (-x₁) - t * Real.exp (-x₂)) / (t * Real.exp (-x₂)) ≤
          t * Real.exp (-x₁) - t * Real.exp (-x₂) := div_le_self hdiff hu2
      linarith [Real.add_one_le_exp (t * Real.exp (-x₁) - t * Real.exp (-x₂))]
    rw [div_le_iff₀ ha] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(t * Real.exp (-x₁)))).le
    have hcancel : Real.exp (t * Real.exp (-x₁) - t * Real.exp (-x₂)) * Real.exp (-(t * Real.exp (-x₁))) =
        Real.exp (-(t * Real.exp (-x₂))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (t * Real.exp (-x₁)) * Real.exp (-(t * Real.exp (-x₁)))
        ≤ (Real.exp (t * Real.exp (-x₁) - t * Real.exp (-x₂)) * (t * Real.exp (-x₂))) *
            Real.exp (-(t * Real.exp (-x₁))) := hmul
      _ = (t * Real.exp (-x₂)) * (Real.exp (t * Real.exp (-x₁) - t * Real.exp (-x₂)) *
            Real.exp (-(t * Real.exp (-x₁)))) := by ring
      _ = (t * Real.exp (-x₂)) * Real.exp (-(t * Real.exp (-x₂))) := by rw [hcancel]
  have hψ_dec : ∀ x₁ x₂, Real.log t ≤ x₁ → x₁ ≤ x₂ → ψ x₂ ≤ ψ x₁ := by
    intro x₁ x₂ hx₁ hle
    have hu1 : t * Real.exp (-x₁) ≤ 1 := by
      have h1 : Real.exp (-x₁) ≤ Real.exp (-Real.log t) := Real.exp_le_exp.mpr (neg_le_neg hx₁)
      rw [Real.exp_neg (Real.log t), Real.exp_log ht] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      rwa [mul_inv_cancel₀ ht.ne'] at h2
    have hu21 : t * Real.exp (-x₂) ≤ t * Real.exp (-x₁) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) ht.le
    dsimp [ψ]
    have ha : 0 < t * Real.exp (-x₂) := mul_pos ht (Real.exp_pos _)
    have hb : 0 < t * Real.exp (-x₁) := mul_pos ht (Real.exp_pos _)
    have hlog : Real.log (t * Real.exp (-x₂) / (t * Real.exp (-x₁))) ≤
        t * Real.exp (-x₂) / (t * Real.exp (-x₁)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha hb)
    have hstep : t * Real.exp (-x₂) / (t * Real.exp (-x₁)) - 1 ≤
        t * Real.exp (-x₂) - t * Real.exp (-x₁) := by
      have : t * Real.exp (-x₂) / (t * Real.exp (-x₁)) - 1 =
          -(t * Real.exp (-x₁) - t * Real.exp (-x₂)) / (t * Real.exp (-x₁)) := by
        field_simp [hb.ne']; ring
      rw [this, neg_div]
      have hge : t * Real.exp (-x₁) - t * Real.exp (-x₂) ≤
          (t * Real.exp (-x₁) - t * Real.exp (-x₂)) / (t * Real.exp (-x₁)) :=
        le_div_self (sub_nonneg.mpr hu21) hb hu1
      linarith
    have hlog2 : Real.log (t * Real.exp (-x₂)) - t * Real.exp (-x₂) ≤
        Real.log (t * Real.exp (-x₁)) - t * Real.exp (-x₁) := by
      rw [Real.log_div ha.ne' hb.ne'] at hlog; linarith
    have hexp := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb,
      div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg] at hexp
    exact hexp
  have hψ_int : ∀ a b : ℝ, a ≤ b →
      ∫ x in a..b, ψ x = Real.exp (-(t * Real.exp (-b))) - Real.exp (-(t * Real.exp (-a))) := by
    intro a b _
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun x => Real.exp (-(t * Real.exp (-x)))) (ψ x) x := fun x _ => by
      have h1 : HasDerivAt (fun x => -(t * Real.exp (-x))) (t * Real.exp (-x)) x := by
        have h0 : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x := h0.exp
        have h3 : HasDerivAt (fun x : ℝ => -(t * Real.exp (-x))) (-(t * (Real.exp (-x) * (-1)))) x :=
          (h2.const_mul t).neg
        convert h3 using 1; ring
      simpa [ψ, mul_comm] using h1.exp
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _)
  let S_left := Finset.univ.filter fun k : Fin N => ((k.1 : ℝ) + 1) * h ≤ Real.log t
  let S_right := Finset.univ.filter fun k : Fin N => Real.log t ≤ ((k.1 : ℝ) - 1) * h
  let S_mid := Finset.univ.filter fun k : Fin N =>
    ¬(((k.1 : ℝ) + 1) * h ≤ Real.log t) ∧ ¬(Real.log t ≤ ((k.1 : ℝ) - 1) * h)
  have hmid_card : S_mid.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image S_mid (fun k : Fin N => k.1)
      (Finset.card_pos.mp (by omega))
    have hsub : S_mid ⊆ Finset.univ.filter (fun k : Fin N => k.1 = k₀.1 ∨ k.1 = k₀.1 + 1) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hge : k₀.1 ≤ k.1 := hk₀_min k hk
      have hk0_hi : Real.log t < ((k₀.1 : ℝ) + 1) * h := by
        have := (Finset.mem_filter.mp hk₀_mem).2.1; linarith
      have hk_lo : ((k.1 : ℝ) - 1) * h < Real.log t := by
        have := (Finset.mem_filter.mp hk).2.2; linarith
      have hlt : (k.1 : ℝ) < (k₀.1 : ℝ) + 2 := by nlinarith
      have hlt_nat : k.1 < k₀.1 + 2 := by exact_mod_cast hlt
      omega
    have hle2 : (Finset.univ.filter (fun k : Fin N => k.1 = k₀.1 ∨ k.1 = k₀.1 + 1)).card ≤ 2 := by
      calc (Finset.univ.filter (fun k : Fin N => k.1 = k₀.1 ∨ k.1 = k₀.1 + 1)).card
          ≤ (Finset.univ.filter (fun k : Fin N => k.1 = k₀.1) ∪
              Finset.univ.filter (fun k : Fin N => k.1 = k₀.1 + 1)).card := by
            refine Finset.card_le_card fun k hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
            exact hk
        _ ≤ (Finset.univ.filter (fun k : Fin N => k.1 = k₀.1)).card +
              (Finset.univ.filter (fun k : Fin N => k.1 = k₀.1 + 1)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add
            (Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega))
            (Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega))
        _ = 2 := by norm_num
    exact absurd (le_trans (Finset.card_le_card hsub) hle2) (by omega)
  have hleft_le : ∀ k ∈ S_left, h * ψ ((k.1 : ℝ) * h) ≤
      ∫ x in ((k.1 : ℝ) * h)..(((k.1 : ℝ) + 1) * h), ψ x := by
    intro k hk
    have hk_hi : ((k.1 : ℝ) + 1) * h ≤ Real.log t := (Finset.mem_filter.mp hk).2
    have hconst : h * ψ ((k.1 : ℝ) * h) =
        ∫ _x in ((k.1 : ℝ) * h)..(((k.1 : ℝ) + 1) * h), ψ ((k.1 : ℝ) * h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _) fun x hx =>
        hψ_inc _ _ hx.1 (hx.2.trans hk_hi)
  have hright_le : ∀ k ∈ S_right, h * ψ ((k.1 : ℝ) * h) ≤
      ∫ x in (((k.1 : ℝ) - 1) * h)..((k.1 : ℝ) * h), ψ x := by
    intro k hk
    have hk_lo : Real.log t ≤ ((k.1 : ℝ) - 1) * h := (Finset.mem_filter.mp hk).2
    have hconst : h * ψ ((k.1 : ℝ) * h) =
        ∫ _x in (((k.1 : ℝ) - 1) * h)..((k.1 : ℝ) * h), ψ ((k.1 : ℝ) * h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _) fun x hx =>
        hψ_dec _ _ (hk_lo.trans hx.1) hx.2
  have hsum_left : ∑ k ∈ S_left, h * ψ ((k.1 : ℝ) * h) ≤
      Real.exp (-(t * Real.exp (-Real.log t))) := by
    have hterm : ∀ k ∈ S_left, h * ψ ((k.1 : ℝ) * h) ≤
        Real.exp (-(t * Real.exp (-(((k.1 : ℝ) + 1) * h)))) -
          Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h)))) := by
      intro k hk; rw [← hψ_int _ _ (by linarith)]; exact hleft_le k hk
    by_cases hne : S_left.Nonempty
    · obtain ⟨k_max, hk_mem, hk_max⟩ := Finset.exists_max_image S_left (fun k : Fin N => k.1) hne
      calc ∑ k ∈ S_left, h * ψ ((k.1 : ℝ) * h)
          ≤ ∑ k ∈ S_left, (Real.exp (-(t * Real.exp (-(((k.1 : ℝ) + 1) * h)))) -
              Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h))))) := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.range (k_max.1 + 1),
              (Real.exp (-(t * Real.exp (-(((k : ℝ) + 1) * h)))) -
                Real.exp (-(t * Real.exp (-((k : ℝ) * h))))) := by
            have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-(t * Real.exp (-(((k : ℝ) + 1) * h)))) -
                Real.exp (-(t * Real.exp (-((k : ℝ) * h)))) := fun k => by
              rw [sub_nonneg]; apply Real.exp_le_exp.mpr; apply neg_le_neg
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht.le
            calc ∑ k ∈ S_left, (Real.exp (-(t * Real.exp (-(((k.1 : ℝ) + 1) * h)))) -
                    Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h)))))
                = ∑ k ∈ S_left.image Fin.val, (Real.exp (-(t * Real.exp (-(((k : ℝ) + 1) * h)))) -
                    Real.exp (-(t * Real.exp (-((k : ℝ) * h))))) := by
                  rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
              _ ≤ ∑ k ∈ Finset.range (k_max.1 + 1), _ :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun n hn => by
                      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
                      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_max k hk)))
                    (fun k _ _ => hnn k)
        _ = Real.exp (-(t * Real.exp (-(((k_max.1 : ℝ) + 1) * h)))) - Real.exp (-(t * Real.exp 0)) := by
            have hcast : ∑ k ∈ Finset.range (k_max.1 + 1),
                (Real.exp (-(t * Real.exp (-(((k : ℝ) + 1) * h)))) -
                  Real.exp (-(t * Real.exp (-((k : ℝ) * h))))) =
                ∑ k ∈ Finset.range (k_max.1 + 1),
                  (Real.exp (-(t * Real.exp (-(((k + 1 : ℕ) : ℝ) * h)))) -
                    Real.exp (-(t * Real.exp (-((k : ℝ) * h))))) :=
              Finset.sum_congr rfl fun k _ => by push_cast; rfl
            rw [hcast, Finset.sum_range_sub (fun k => Real.exp (-(t * Real.exp (-((k : ℝ) * h)))))]
            simp
        _ ≤ Real.exp (-(t * Real.exp (-Real.log t))) := by
            have hk_hi : ((k_max.1 : ℝ) + 1) * h ≤ Real.log t := (Finset.mem_filter.mp hk_mem).2
            have h1 : Real.exp (-(t * Real.exp (-(((k_max.1 : ℝ) + 1) * h)))) ≤
                Real.exp (-(t * Real.exp (-Real.log t))) := by
              apply Real.exp_le_exp.mpr; apply neg_le_neg
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hk_hi)) ht.le
            linarith [Real.exp_pos (-(t * Real.exp 0))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact (Real.exp_pos _).le
  have hsum_right : ∑ k ∈ S_right, h * ψ ((k.1 : ℝ) * h) ≤
      1 - Real.exp (-(t * Real.exp (-Real.log t))) := by
    have hterm : ∀ k ∈ S_right, h * ψ ((k.1 : ℝ) * h) ≤
        Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h)))) -
          Real.exp (-(t * Real.exp (-(((k.1 : ℝ) - 1) * h)))) := by
      intro k hk; rw [← hψ_int _ _ (by linarith)]; exact hright_le k hk
    by_cases hne : S_right.Nonempty
    · obtain ⟨k_min, hk_mem, hk_min⟩ := Finset.exists_min_image S_right (fun k : Fin N => k.1) hne
      have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-(t * Real.exp (-((k : ℝ) * h)))) -
          Real.exp (-(t * Real.exp (-(((k : ℝ) - 1) * h)))) := fun k => by
        rw [sub_nonneg]; apply Real.exp_le_exp.mpr; apply neg_le_neg
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht.le
      calc ∑ k ∈ S_right, h * ψ ((k.1 : ℝ) * h)
          ≤ ∑ k ∈ S_right, (Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h)))) -
              Real.exp (-(t * Real.exp (-(((k.1 : ℝ) - 1) * h))))) := Finset.sum_le_sum hterm
        _ = ∑ k ∈ S_right.image Fin.val, (Real.exp (-(t * Real.exp (-((k : ℝ) * h)))) -
              Real.exp (-(t * Real.exp (-(((k : ℝ) - 1) * h))))) := by
            rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
        _ ≤ ∑ k ∈ Finset.Ico k_min.1 N, (Real.exp (-(t * Real.exp (-((k : ℝ) * h)))) -
              Real.exp (-(t * Real.exp (-(((k : ℝ) - 1) * h))))) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn => by
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
                exact Finset.mem_Ico.mpr ⟨hk_min k hk, k.2⟩)
              (fun k _ _ => hnn k)
        _ = Real.exp (-(t * Real.exp (-(((N : ℝ) - 1) * h)))) -
              Real.exp (-(t * Real.exp (-(((k_min.1 : ℝ) - 1) * h)))) := by
            have hle : k_min.1 ≤ N := k_min.2.le
            have hIco : ∑ k ∈ Finset.Ico k_min.1 N,
                (Real.exp (-(t * Real.exp (-((k : ℝ) * h)))) -
                  Real.exp (-(t * Real.exp (-(((k : ℝ) - 1) * h))))) =
                ∑ j ∈ Finset.range (N - k_min.1),
                  (Real.exp (-(t * Real.exp (-((((k_min.1 + (j + 1) : ℕ) : ℝ) - 1) * h)))) -
                    Real.exp (-(t * Real.exp (-((((k_min.1 + j : ℕ) : ℝ) - 1) * h))))) := by
              rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring_nf
            rw [hIco, Finset.sum_range_sub (fun j =>
              Real.exp (-(t * Real.exp (-((((k_min.1 + j : ℕ) : ℝ) - 1) * h)))))]
            have hadd : k_min.1 + (N - k_min.1) = N := Nat.add_sub_cancel' hle
            simp [hadd]
        _ ≤ 1 - Real.exp (-(t * Real.exp (-Real.log t))) := by
            have h1 : Real.exp (-(t * Real.exp (-(((N : ℝ) - 1) * h)))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (Real.exp_nonneg _)))
            have hk_lo : Real.log t ≤ ((k_min.1 : ℝ) - 1) * h := (Finset.mem_filter.mp hk_mem).2
            have h2 : Real.exp (-(t * Real.exp (-Real.log t))) ≤
                Real.exp (-(t * Real.exp (-(((k_min.1 : ℝ) - 1) * h)))) := by
              apply Real.exp_le_exp.mpr; apply neg_le_neg
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hk_lo)) ht.le
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have : Real.exp (-(t * Real.exp (-Real.log t))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (Real.exp_nonneg _)))
      linarith
  have hsum_mid : ∑ k ∈ S_mid, h * ψ ((k.1 : ℝ) * h) ≤ 2 * h := by
    calc ∑ k ∈ S_mid, h * ψ ((k.1 : ℝ) * h)
        ≤ ∑ _k ∈ S_mid, h := Finset.sum_le_sum fun k _ => by nlinarith [hψ_le1 ((k.1 : ℝ) * h)]
      _ = (S_mid.card : ℝ) * h := by simp
      _ ≤ 2 * h := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmid_card) hh_pos.le
  rw [Finset.mul_sum]
  have hcov : Finset.univ ⊆ S_left ∪ (S_right ∪ S_mid) := fun k _ => by
    simp only [S_left, S_right, S_mid, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hnn : ∀ k : Fin N, 0 ≤ h * ψ ((k.1 : ℝ) * h) := fun k => mul_nonneg hh_pos.le (hψ_nn _)
  have hunion_le : ∀ (A B : Finset (Fin N)),
      ∑ k ∈ A ∪ B, h * ψ ((k.1 : ℝ) * h) ≤
        ∑ k ∈ A, h * ψ ((k.1 : ℝ) * h) + ∑ k ∈ B, h * ψ ((k.1 : ℝ) * h) := fun A B => by
    have h' := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun k : Fin N => h * ψ ((k.1 : ℝ) * h))
    have hinter : 0 ≤ ∑ k ∈ A ∩ B, h * ψ ((k.1 : ℝ) * h) := Finset.sum_nonneg fun k _ => hnn k
    linarith
  calc ∑ k : Fin N, h * ψ ((k.1 : ℝ) * h)
      ≤ ∑ k ∈ S_left ∪ (S_right ∪ S_mid), h * ψ ((k.1 : ℝ) * h) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun k _ _ => hnn k)
    _ ≤ ∑ k ∈ S_left, h * ψ ((k.1 : ℝ) * h) + ∑ k ∈ S_right ∪ S_mid, h * ψ ((k.1 : ℝ) * h) :=
        hunion_le S_left (S_right ∪ S_mid)
    _ ≤ ∑ k ∈ S_left, h * ψ ((k.1 : ℝ) * h) +
          (∑ k ∈ S_right, h * ψ ((k.1 : ℝ) * h) + ∑ k ∈ S_mid, h * ψ ((k.1 : ℝ) * h)) := by
        linarith [hunion_le S_right S_mid]
    _ ≤ Real.exp (-(t * Real.exp (-Real.log t))) +
          ((1 - Real.exp (-(t * Real.exp (-Real.log t)))) + 2 * h) := by linarith
    _ = 1 + 2 * h := by ring

/-- **Proposition 1 (Part 2, logarithmic lower bound):**
For every `P > 0` with `1 + P > e`, `log(log(1 + P)) - h ≤ C(P)`. -/
theorem log_L_sub_h_le_rayleighCapacity {P : ℝ} (hB : Real.exp 1 < 1 + P) :
    Real.log (Real.log (1 + P)) - rayleighH ≤ rayleighCapacity P := by
  let B := 1 + P
  have hB_pos : 0 < B := lt_trans (Real.exp_pos 1) hB
  have hP_pos : 0 < P := by have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  let L := Real.log B
  have hL_gt1 : 1 < L := by
    dsimp [L]; rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hB
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  suffices hN : ∀ N : ℕ, 0 < N →
      Real.log L - Real.log (1 + 2 * L / (N : ℝ)) - rayleighH ≤ rayleighCapacity P by
    have htend : Tendsto (fun N : ℕ => Real.log L - Real.log (1 + 2 * L / (N : ℝ)) - rayleighH)
        atTop (𝓝 (Real.log L - Real.log (1 + 0) - rayleighH)) := by
      refine ((tendsto_const_nhds.sub ?_).sub tendsto_const_nhds)
      refine (Real.continuousAt_log (by norm_num)).tendsto.comp ?_
      refine tendsto_const_nhds.add ?_
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [add_zero, Real.log_one, sub_zero] at htend
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun N hN1 => hN N hN1⟩)
  intro N hN_pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL_pos hN_real
  let μN : FiniteRateInput N :=
    { p := fun _ => (N : ℝ)⁻¹
      r := fun k => Real.exp (-(k.1 : ℝ) * h)
      hp_pos := fun _ => inv_pos.mpr hN_real
      hp_sum := by simp [Finset.sum_const, Finset.card_univ, mul_inv_cancel₀ hN_real.ne']
      hr_pos := fun _ => Real.exp_pos _
      hr_le_one := fun k => Real.exp_le_one_iff.mpr (by nlinarith [hh_pos, Nat.cast_nonneg (α := ℝ) k.1]) }
  have hpow : finiteMeanPower μN ≤ B := by
    unfold finiteMeanPower
    simp only [μN, div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_neg, ← Finset.mul_sum]
    have hterm : ∀ k : Fin N, Real.exp ((k.1 : ℝ) * h) ≤
        h⁻¹ * (Real.exp (((k.1 : ℕ) + 1 : ℝ) * h) - Real.exp ((k.1 : ℝ) * h)) := by
      intro k
      have h1 : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
      have h2 : Real.exp (((k.1 : ℕ) + 1 : ℝ) * h) - Real.exp ((k.1 : ℝ) * h) =
          Real.exp ((k.1 : ℝ) * h) * (Real.exp h - 1) := by
        rw [show ((k.1 : ℕ) + 1 : ℝ) * h = (k.1 : ℝ) * h + h by ring, Real.exp_add]; ring
      rw [h2, ← mul_assoc, mul_comm h⁻¹, mul_assoc]
      have hge1 : 1 ≤ h⁻¹ * (Real.exp h - 1) := by
        rw [one_le_inv_mul₀ hh_pos]; exact h1
      nlinarith [Real.exp_pos ((k.1 : ℝ) * h)]
    have htele : ∑ k : Fin N, (Real.exp (((k.1 : ℕ) + 1 : ℝ) * h) - Real.exp ((k.1 : ℝ) * h)) =
        Real.exp L - 1 := by
      have heq : ∑ k : Fin N, (Real.exp (((k.1 : ℕ) + 1 : ℝ) * h) - Real.exp ((k.1 : ℝ) * h)) =
          ∑ k ∈ Finset.range N, (Real.exp (((k + 1 : ℕ) : ℝ) * h) - Real.exp ((k : ℝ) * h)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (((k : ℝ) + 1) * h) - Real.exp ((k : ℝ) * h))]
        refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
      rw [heq, Finset.sum_range_sub (fun k => Real.exp ((k : ℝ) * h))]
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
      congr 2; dsimp [h]; field_simp [hN_real.ne']
    have hsum_le : ∑ k : Fin N, Real.exp ((k.1 : ℝ) * h) ≤ h⁻¹ * (Real.exp L - 1) := by
      calc ∑ k : Fin N, Real.exp ((k.1 : ℝ) * h)
          ≤ ∑ k : Fin N, h⁻¹ * (Real.exp (((k.1 : ℕ) + 1 : ℝ) * h) - Real.exp ((k.1 : ℝ) * h)) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = h⁻¹ * (Real.exp L - 1) := by rw [← Finset.mul_sum, htele]
    have hmul : (N : ℝ)⁻¹ * (h⁻¹ * (Real.exp L - 1)) = (B - 1) / L := by
      rw [Real.exp_log hB_pos]; dsimp [h]; field_simp [hN_real.ne', hL_pos.ne']
    have hleB : (B - 1) / L ≤ B := by
      rw [div_le_iff₀ hL_pos]; nlinarith [hL_gt1, hB_pos]
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, Real.exp ((k.1 : ℝ) * h)
        ≤ (N : ℝ)⁻¹ * (h⁻¹ * (Real.exp L - 1)) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_real.le)
      _ = (B - 1) / L := hmul
      _ ≤ B := hleB
  have htf_le : ∀ t > 0, t * finiteOutputPdf μN t ≤ (1 + 2 * h) / L := by
    intro t ht
    have htf_eq : t * finiteOutputPdf μN t = L⁻¹ * (h * ∑ k : Fin N,
        (t * Real.exp (-((k.1 : ℝ) * h))) * Real.exp (-(t * Real.exp (-((k.1 : ℝ) * h))))) := by
      unfold finiteOutputPdf expChannelPdf
      simp only [μN]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [h]; field_simp [hL_pos.ne', hN_real.ne']
    rw [htf_eq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (unimodal_exp_riemann_sum_le ht hh_pos N) (inv_nonneg.mpr hL_pos.le)
  -- Step 3: Deduce finiteMutualInfo μN ≥ log L - log(1 + 2 * h) - rayleighH
  have hmi_ge : Real.log L - Real.log (1 + 2 * h) - rayleighH ≤ finiteMutualInfo μN := by
    -- Express finiteMutualInfo μN = -rayleighH - ∫ f_N(t) log(t f_N(t)) dt
    have hmi_id : finiteMutualInfo μN = -rayleighH -
        ∫ t in Ioi (0 : ℝ), finiteOutputPdf μN t * Real.log (t * finiteOutputPdf μN t) := by
      have hcongr : (fun t => finiteOutputPdf μN t * Real.log (t * finiteOutputPdf μN t))
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => finiteOutputPdf μN t * Real.log t +
            finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.log_mul ht.ne' (finiteOutputPdf_pos μN t).ne']; ring
      have hflogt_int : IntegrableOn (fun t => finiteOutputPdf μN t * Real.log t) (Ioi (0 : ℝ)) := by
        have heq : (fun t => finiteOutputPdf μN t * Real.log t) =
            fun t => ∑ k, μN.p k * (expChannelPdf (μN.r k) t * Real.log t) := by
          ext t; conv_lhs => arg 1; unfold finiteOutputPdf
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun k _ => by
          have : (fun t => μN.p k * (expChannelPdf (μN.r k) t * Real.log t)) =
              fun t => (μN.p k * μN.r k) * (Real.exp (-μN.r k * t) * Real.log t) := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_log_exp_rate (μN.hr_pos k)).const_mul _
      have hflogf_int : IntegrableOn (fun t => finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) (Ioi (0 : ℝ)) := by
        have heq : (fun t => finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) =
            fun t => ∑ k, μN.p k * (expChannelPdf (μN.r k) t * Real.log (finiteOutputPdf μN t)) := by
          ext t; conv_lhs => arg 1; unfold finiteOutputPdf
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun k _ =>
          (integrable_expChannelPdf_mul_log_finiteOutputPdf μN (μN.hr_pos k)).const_mul _
      have hflogt_val : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μN t * Real.log t =
          -eulerLogConstant - ∑ k, μN.p k * Real.log (μN.r k) := by
        have heq : (fun t => finiteOutputPdf μN t * Real.log t) =
            fun t => ∑ k, μN.p k * (expChannelPdf (μN.r k) t * Real.log t) := by
          ext t; conv_lhs => arg 1; unfold finiteOutputPdf
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [heq, integral_finsetSum _ fun k _ => by
          have : (fun t => μN.p k * (expChannelPdf (μN.r k) t * Real.log t)) =
              fun t => (μN.p k * μN.r k) * (Real.exp (-μN.r k * t) * Real.log t) := by
            ext t; unfold expChannelPdf; ring
          rw [this]; exact (integrable_log_exp_rate (μN.hr_pos k)).const_mul _]
        calc ∑ k, ∫ t in Ioi (0 : ℝ), μN.p k * (expChannelPdf (μN.r k) t * Real.log t)
            = ∑ k, μN.p k * (-eulerLogConstant - Real.log (μN.r k)) :=
              Finset.sum_congr rfl fun k _ => by
                rw [integral_const_mul, integral_log_expChannelPdf (μN.hr_pos k)]
          _ = (-eulerLogConstant) * (∑ k, μN.p k) - ∑ k, μN.p k * Real.log (μN.r k) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = -eulerLogConstant - ∑ k, μN.p k * Real.log (μN.r k) := by rw [μN.hp_sum, mul_one]
      have hflogf_val : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t) =
          (∑ k, μN.p k * Real.log (μN.r k)) - 1 - finiteMutualInfo μN := by
        have hsum : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t) =
            ∑ k, μN.p k * ∫ t in Ioi (0 : ℝ), expChannelPdf (μN.r k) t * Real.log (finiteOutputPdf μN t) := by
          have heq : (fun t => finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) =
              fun t => ∑ k, μN.p k * (expChannelPdf (μN.r k) t * Real.log (finiteOutputPdf μN t)) := by
            ext t; conv_lhs => arg 1; unfold finiteOutputPdf
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq, integral_finsetSum _ fun k _ =>
            (integrable_expChannelPdf_mul_log_finiteOutputPdf μN (μN.hr_pos k)).const_mul _]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        rw [hsum]; unfold finiteMutualInfo
        have hkl : ∀ k, klExpToPdf (μN.r k) (finiteOutputPdf μN) =
            Real.log (μN.r k) - 1 - ∫ t in Ioi (0 : ℝ), expChannelPdf (μN.r k) t * Real.log (finiteOutputPdf μN t) := by
          intro k
          unfold klExpToPdf
          have hcongr' : (fun t => expChannelPdf (μN.r k) t * Real.log (expChannelPdf (μN.r k) t / finiteOutputPdf μN t))
              =ᵐ[volume.restrict (Ioi (0 : ℝ))]
              (fun t => (Real.log (μN.r k) * expChannelPdf (μN.r k) t - μN.r k * (expChannelPdf (μN.r k) t * t)) -
                expChannelPdf (μN.r k) t * Real.log (finiteOutputPdf μN t)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
            have hp : 0 < expChannelPdf (μN.r k) t := mul_pos (μN.hr_pos k) (Real.exp_pos (-μN.r k * t))
            rw [Real.log_div hp.ne' (finiteOutputPdf_pos μN t).ne',
              show expChannelPdf (μN.r k) t = μN.r k * Real.exp (-μN.r k * t) from rfl,
              Real.log_mul (μN.hr_pos k).ne' (Real.exp_pos _).ne', Real.log_exp (-μN.r k * t)]; ring
          have h1 : IntegrableOn (fun t => Real.log (μN.r k) * expChannelPdf (μN.r k) t) (Ioi (0 : ℝ)) := by
            have : (fun t => Real.log (μN.r k) * expChannelPdf (μN.r k) t) =
                fun t => (Real.log (μN.r k) * μN.r k) * Real.exp (-μN.r k * t) := by ext t; unfold expChannelPdf; ring
            rw [this]; exact (integrable_exp_rate (μN.hr_pos k)).const_mul _
          have h2 : IntegrableOn (fun t => μN.r k * (expChannelPdf (μN.r k) t * t)) (Ioi (0 : ℝ)) := by
            have : (fun t => μN.r k * (expChannelPdf (μN.r k) t * t)) =
                fun t => (μN.r k * μN.r k) * (Real.exp (-μN.r k * t) * t) := by ext t; unfold expChannelPdf; ring
            rw [this]; exact (integrable_time_exp_rate (μN.hr_pos k)).const_mul _
          have h12 : IntegrableOn (fun t => Real.log (μN.r k) * expChannelPdf (μN.r k) t -
              μN.r k * (expChannelPdf (μN.r k) t * t)) (Ioi (0 : ℝ)) := h1.sub h2
          rw [integral_congr_ae hcongr', integral_sub h12 (integrable_expChannelPdf_mul_log_finiteOutputPdf μN (μN.hr_pos k)),
            integral_sub h1 h2, integral_const_mul, integral_const_mul,
            integral_expChannelPdf (μN.hr_pos k), integral_t_mul_expChannelPdf (μN.hr_pos k),
            mul_one, mul_inv_cancel₀ (μN.hr_pos k).ne']
        simp_rw [hkl, mul_sub, Finset.sum_sub_distrib, mul_one, μN.hp_sum]
        ring
      rw [integral_congr_ae hcongr, integral_add hflogt_int hflogf_int, hflogt_val, hflogf_val]
      unfold rayleighH; ring
    have hlog_ub : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μN t * Real.log (t * finiteOutputPdf μN t) ≤
        Real.log ((1 + 2 * h) / L) := by
      have hflogtf_int : IntegrableOn (fun t => finiteOutputPdf μN t * Real.log (t * finiteOutputPdf μN t)) (Ioi (0 : ℝ)) := by
        have hcongr : (fun t => finiteOutputPdf μN t * Real.log (t * finiteOutputPdf μN t))
            =ᵐ[volume.restrict (Ioi (0 : ℝ))]
            (fun t => finiteOutputPdf μN t * Real.log t +
              finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.log_mul ht.ne' (finiteOutputPdf_pos μN t).ne']; ring
        have h1 : IntegrableOn (fun t => finiteOutputPdf μN t * Real.log t) (Ioi (0 : ℝ)) := by
          have heq : (fun t => finiteOutputPdf μN t * Real.log t) =
              fun t => ∑ k, μN.p k * (expChannelPdf (μN.r k) t * Real.log t) := by
            ext t; conv_lhs => arg 1; unfold finiteOutputPdf
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq]
          exact integrable_finsetSum _ fun k _ => by
            have : (fun t => μN.p k * (expChannelPdf (μN.r k) t * Real.log t)) =
                fun t => (μN.p k * μN.r k) * (Real.exp (-μN.r k * t) * Real.log t) := by
              ext t; unfold expChannelPdf; ring
            rw [this]; exact (integrable_log_exp_rate (μN.hr_pos k)).const_mul _
        have h2 : IntegrableOn (fun t => finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) (Ioi (0 : ℝ)) := by
          have heq : (fun t => finiteOutputPdf μN t * Real.log (finiteOutputPdf μN t)) =
              fun t => ∑ k, μN.p k * (expChannelPdf (μN.r k) t * Real.log (finiteOutputPdf μN t)) := by
            ext t; conv_lhs => arg 1; unfold finiteOutputPdf
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq]
          exact integrable_finsetSum _ fun k _ =>
            (integrable_expChannelPdf_mul_log_finiteOutputPdf μN (μN.hr_pos k)).const_mul _
        exact (h1.add h2).congr hcongr.symm
      have hconst : ∫ t in Ioi (0 : ℝ), Real.log ((1 + 2 * h) / L) * finiteOutputPdf μN t =
          Real.log ((1 + 2 * h) / L) := by
        rw [integral_const_mul, integral_finiteOutputPdf μN, mul_one]
      rw [← hconst]
      refine setIntegral_mono_on hflogtf_int ((integrable_finiteOutputPdf μN).const_mul _)
        measurableSet_Ioi fun t ht => ?_
      rw [mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos ht (finiteOutputPdf_pos μN t)) (htf_le t ht))
        (finiteOutputPdf_pos μN t).le
    rw [Real.log_div (by positivity) hL_pos.ne'] at hlog_ub
    linarith
  have h2h : 2 * h = 2 * L / (N : ℝ) := by dsimp [h]; ring
  rw [← h2h]
  exact hmi_ge.trans (rayleighCapacity_ge_of_admissible hP_pos.le μN hpow)

/-! ### Strict Increasingness, Binding Budget, and Strict Concavity -/

theorem rayleighCapacity_tendsto_atTop :
    Tendsto rayleighCapacity atTop atTop := by
  refine tendsto_atTop_mono' (f₁ := fun P => Real.log (Real.log (1 + P)) - rayleighH) atTop ?_ ?_
  · exact eventually_atTop.mpr ⟨Real.exp 1, fun P hP =>
      log_L_sub_h_le_rayleighCapacity (by linarith)⟩
  · have h1 : Tendsto (fun P : ℝ => Real.log (1 + P)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
    exact (Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds

/-- `C(P)` is strictly increasing on `[0, ∞)` (since it is concave, finite, and unbounded). -/
theorem rayleighCapacity_strictMonoOn : StrictMonoOn rayleighCapacity (Ici (0 : ℝ)) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  have hle := rayleighCapacity_mono hP₁ hlt.le
  rcases eq_or_lt_of_le hle with heq | hgt
  · exfalso
    -- If C(P₁) = C(P₂) with P₁ < P₂, concavity forces C(P) ≤ C(P₂) for all P ≥ P₂,
    -- contradicting C(P) → ∞!
    obtain ⟨P₃, hP₃⟩ := (rayleighCapacity_tendsto_atTop.eventually_gt_atTop (rayleighCapacity P₂)).exists_forall_of_atTop
    let Q := max P₃ (P₂ + 1)
    have hQ_gt : P₂ < Q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hQ_C : rayleighCapacity P₂ < rayleighCapacity Q := hP₃ Q (le_max_left _ _)
    let θ := (P₂ - P₁) / (Q - P₁)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - θ) * P₁ + θ * Q = P₂ := by
      dsimp [θ]; field_simp [show Q - P₁ ≠ 0 by linarith]; ring
    have hconc := rayleighCapacity_concaveOn.2 hP₁ (show (0 : ℝ) ≤ Q by linarith [Set.mem_Ici.mp hP₁])
      (by linarith : 0 ≤ 1 - θ) hθ0.le (by ring)
    simp only [smul_eq_mul, hcomb, heq] at hconc
    nlinarith
  · exact hgt

/-- **Proposition 1 (Part 2, binding power budget):**
For every `P > 0`, the optimal law satisfies `𝔼_{μ_P}[1/r] = 1 + P`. -/
theorem optimal_meanPower_eq (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    finiteMeanPower (opt.law P hP).toFiniteRateInput = 1 + P := by
  have hle := opt.feasible hP
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    haveI : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
    let P' := finiteMeanPower (opt.law P hP).toFiniteRateInput - 1
    have hP'_nn : 0 ≤ P' := by linarith [finiteMeanPower_ge_one (opt.law P hP).toFiniteRateInput]
    have hP'_lt : P' < P := by linarith
    have hle' : finiteMutualInfo (opt.law P hP).toFiniteRateInput ≤ rayleighCapacity P' :=
      rayleighCapacity_ge_of_admissible hP'_nn (opt.law P hP).toFiniteRateInput (by linarith)
    rw [← rayleighCapacity_eq_optimal opt hP] at hle'
    exact not_lt.mpr hle' (rayleighCapacity_strictMonoOn hP'_nn hP.le hP'_lt)

/-- **Proposition 1 (Part 2, strict concavity of `C(P)`):**
Given `CitedOptimalLaw`, `rayleighCapacity` is strictly concave on `(0, ∞)`. -/
theorem rayleighCapacity_strictConcaveOn (opt : CitedOptimalLaw) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) rayleighCapacity := by
  refine ⟨convex_Ioi 0, fun P₁ hP₁ P₂ hP₂ hne a b ha hb hab => ?_⟩
  haveI : NeZero (opt.card P₁) := ⟨(opt.card_pos hP₁).ne'⟩
  haveI : NeZero (opt.card P₂) := ⟨(opt.card_pos hP₂).ne'⟩
  have ha_lt1 : a < 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  -- Distinct powers P₁ ≠ P₂ => distinct mean powers => distinct output densities!
  have hne_pdf : ∃ t > 0, finiteOutputPdf (opt.law P₁ hP₁).toFiniteRateInput t ≠
      finiteOutputPdf (opt.law P₂ hP₂).toFiniteRateInput t := by
    by_contra hall; push Not at hall
    have h1 := integral_t_mul_finiteOutputPdf (opt.law P₁ hP₁).toFiniteRateInput
    have h2 := integral_t_mul_finiteOutputPdf (opt.law P₂ hP₂).toFiniteRateInput
    have heq : (∫ t in Ioi (0 : ℝ), finiteOutputPdf (opt.law P₁ hP₁).toFiniteRateInput t * t) =
        ∫ t in Ioi (0 : ℝ), finiteOutputPdf (opt.law P₂ hP₂).toFiniteRateInput t * t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hall t ht]
    rw [h1, h2, optimal_meanPower_eq opt hP₁, optimal_meanPower_eq opt hP₂] at heq
    exact hne (by linarith)
  obtain ⟨t₀, ht₀, hne_t₀⟩ := hne_pdf
  let μ := mixFiniteRateInput ha ha_lt1 (opt.law P₁ hP₁).toFiniteRateInput (opt.law P₂ hP₂).toFiniteRateInput
  haveI : NeZero (opt.card P₁ + opt.card P₂) := ⟨by have := opt.card_pos hP₁; omega⟩
  have hpow : finiteMeanPower μ ≤ 1 + (a * P₁ + (1 - a) * P₂) := by
    rw [finiteMeanPower_mix, optimal_meanPower_eq opt hP₁, optimal_meanPower_eq opt hP₂]; ring_nf; rfl
  have hgt := finiteMutualInfo_mix_gt ha ha_lt1
    (opt.law P₁ hP₁).toFiniteRateInput (opt.law P₂ hP₂).toFiniteRateInput ht₀ hne_t₀
  have hle := rayleighCapacity_ge_of_admissible (by nlinarith [Set.mem_Ioi.mp hP₁, Set.mem_Ioi.mp hP₂]) μ hpow
  rw [← rayleighCapacity_eq_optimal opt hP₁, ← rayleighCapacity_eq_optimal opt hP₂] at hgt
  simp only [smul_eq_mul]
  exact lt_of_lt_of_le hgt hle

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
