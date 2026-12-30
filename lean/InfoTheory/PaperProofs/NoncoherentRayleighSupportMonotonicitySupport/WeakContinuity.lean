import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.OptimalKKT
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Item 4 (Part A): Pinsker Inequality, Weak Continuity of Optimal Laws, and Uniform Convergence of $L, L', L''$

Formalizes Step 1 of Theorem 3(1) for the actual capacity-achieving law `opt.law P hP`:
- `pinsker_pointwise` and `pinsker_outputPdf`: Pinsker's inequality
  `(∫₀^∞ |f₁ - f₂|)² ≤ 2 D(f₁ ‖ f₂)` via the elementary inequality
  `3(u - 1)² ≤ (2u + 4)(u log u - u + 1)`.
- `outputPdfKL_optimal_le`: exact KKT KL bound
  `D(f_Q ‖ f_P) ≤ C(P) + C'(P)(Q - P) - C(Q)`.
- `tendsto_weak_optimal`: weak convergence `∫ g(r) dμ_Q → ∫ g(r) dμ_{P₀}` for every
  `g ∈ C([0, 1])` via Pinsker + survival convergence + Weierstrass approximation.
- `tendsto_uniform_contactLaplace_derivs`: uniform convergence of `L_Q^{(k)} → L_{P₀}^{(k)}`
  on any compact interval `[a, b] ⊂ (0, ∞)`.
-/

open Filter MeasureTheory Set Polynomial
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Pinsker's Inequality for Output Densities -/

/-- Elementary Pinsker-type inequality: `3(u - 1)² ≤ (2u + 4)(u log u - u + 1)` for all `u > 0`. -/
theorem pinsker_pointwise {u : ℝ} (hu : 0 < u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * (u * Real.log u - u + 1) := by
  let φ : ℝ → ℝ := fun x => (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let φ' : ℝ → ℝ := fun x => (4 * x + 4) * Real.log x - 8 * (x - 1)
  have hφ_deriv : ∀ x > 0, HasDerivAt φ (φ' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 2 * t + 4) 2 x := by
      convert ((hasDerivAt_id x).const_mul 2).add_const 4 using 1
      · ext t; simp
      · ring
    have h2 : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1) (Real.log x) x := by
      have hxl : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
      have hsub := (hxl.sub (hasDerivAt_id x)).add_const 1
      convert hsub using 1
      · ext t; simp
      · field_simp [hx.ne']; ring
    have h3 : HasDerivAt (fun t : ℝ => 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
      have hp := ((hasDerivAt_id x).sub_const 1).pow 2
      convert hp.const_mul 3 using 1
      · ext t; simp
      · simp; ring
    convert (h1.mul h2).sub h3 using 1
    dsimp [φ']; ring
  have hφ'_deriv : ∀ x > 0, HasDerivAt φ' (4 * (Real.log x + x⁻¹ - 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 4 * t + 4) 4 x := by
      convert ((hasDerivAt_id x).const_mul 4).add_const 4 using 1
      · ext t; simp
      · ring
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h3 : HasDerivAt (fun t : ℝ => 8 * (t - 1)) 8 x := by
      convert ((hasDerivAt_id x).sub_const 1).const_mul 8 using 1
      · ext t; simp
      · ring
    convert (h1.mul h2).sub h3 using 1
    field_simp [hx.ne']; ring
  have hφ''_nn : ∀ x > 0, 0 ≤ 4 * (Real.log x + x⁻¹ - 1) := by
    intro x hx
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hlog
    linarith
  have hφ'_mono : MonotoneOn φ' (Ioi (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hφ'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hφ'_deriv x (by rw [interior_Ioi] at hx; exact hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hφ'_deriv x hx).deriv]; exact hφ''_nn x hx)
  have hφ'_1 : φ' 1 = 0 := by simp [φ']
  have hφ_1 : φ 1 = 0 := by simp [φ]
  have hφ_nn : 0 ≤ φ u := by
    rcases le_total 1 u with h1u | hu1
    · have hmono : MonotoneOn φ (Ici (1 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun x hx => (hφ_deriv x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hφ_deriv x (by rw [interior_Ici] at hx; exact lt_trans one_pos hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [(hφ_deriv x (lt_trans one_pos hx)).deriv, ← hφ'_1]
            exact hφ'_mono (Set.mem_Ioi.mpr one_pos)
              (Set.mem_Ioi.mpr (lt_trans one_pos hx)) (le_of_lt hx))
      rw [← hφ_1]; exact hmono (Set.mem_Ici.mpr le_rfl) h1u h1u
    · have hanti : AntitoneOn φ (Ioc (0 : ℝ) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun x hx => (hφ_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hφ_deriv x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Ioc] at hx
            rw [(hφ_deriv x hx.1).deriv, ← hφ'_1]
            exact hφ'_mono (Set.mem_Ioi.mpr hx.1)
              (Set.mem_Ioi.mpr one_pos) (le_of_lt hx.2))
      rw [← hφ_1]; exact hanti ⟨hu, hu1⟩ ⟨one_pos, le_rfl⟩ hu1
  dsimp [φ] at hφ_nn; linarith

/-- Pinsker's inequality for output densities of finite discrete rate distributions:
`(∫₀^∞ |f₁(t) - f₂(t)| dt)² ≤ 2 * outputPdfKL μ₁ μ₂`. -/
theorem pinsker_outputPdf {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (μ₁ : FiniteRateInput m₁) (μ₂ : FiniteRateInput m₂) :
    (∫ t in Ioi (0 : ℝ), |finiteOutputPdf μ₁ t - finiteOutputPdf μ₂ t|) ^ 2 ≤ 2 * outputPdfKL μ₁ μ₂ := by
  let f₁ := finiteOutputPdf μ₁
  let f₂ := finiteOutputPdf μ₂
  have hf₁_int : IntegrableOn f₁ (Ioi (0 : ℝ)) := integrable_finiteOutputPdf μ₁
  have hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ)) := integrable_finiteOutputPdf μ₂
  have hf₁_one : ∫ t in Ioi (0 : ℝ), f₁ t = 1 := integral_finiteOutputPdf μ₁
  have hf₂_one : ∫ t in Ioi (0 : ℝ), f₂ t = 1 := integral_finiteOutputPdf μ₂
  let A : ℝ → ℝ := fun t => |f₁ t - f₂ t| / Real.sqrt (2 * f₁ t + 4 * f₂ t)
  let B : ℝ → ℝ := fun t => Real.sqrt (2 * f₁ t + 4 * f₂ t)
  have hB2_eq : ∀ t > 0, B t ^ 2 = 2 * f₁ t + 4 * f₂ t := fun t _ =>
    Real.sq_sqrt (by linarith [finiteOutputPdf_pos μ₁ t, finiteOutputPdf_pos μ₂ t])
  have hB2_int : IntegrableOn (fun t => B t ^ 2) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t => 2 * f₁ t + 4 * f₂ t) (Ioi (0 : ℝ)) :=
      (hf₁_int.const_mul 2).add (hf₂_int.const_mul 4)
    exact h1.congr_fun (fun t ht => (hB2_eq t ht).symm) measurableSet_Ioi
  have hB2_val : ∫ t in Ioi (0 : ℝ), B t ^ 2 = 6 := by
    have hcongr : ∫ t in Ioi (0 : ℝ), B t ^ 2 = ∫ t in Ioi (0 : ℝ), (2 * f₁ t + 4 * f₂ t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => hB2_eq t ht
    rw [hcongr, integral_add (hf₁_int.const_mul 2) (hf₂_int.const_mul 4),
      integral_const_mul, integral_const_mul, hf₁_one, hf₂_one]
    ring
  have hpt : ∀ t > 0, 3 * A t ^ 2 ≤ f₁ t * Real.log (f₁ t / f₂ t) - f₁ t + f₂ t := by
    intro t ht
    have h1 := finiteOutputPdf_pos μ₁ t
    have h2 := finiteOutputPdf_pos μ₂ t
    have hden : 0 < 2 * f₁ t + 4 * f₂ t := by linarith
    have hpin := pinsker_pointwise (div_pos h1 h2)
    have hA2 : A t ^ 2 = (f₁ t - f₂ t) ^ 2 / (2 * f₁ t + 4 * f₂ t) := by
      dsimp [A]; rw [div_pow, sq_abs, Real.sq_sqrt hden.le]
    rw [hA2, mul_div_assoc', div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hpin (sq_nonneg (f₂ t))
    have hlhs : f₂ t ^ 2 * (3 * (f₁ t / f₂ t - 1) ^ 2) = 3 * (f₁ t - f₂ t) ^ 2 := by
      have hne : f₂ t ≠ 0 := h2.ne'
      rw [div_sub_one hne, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 hne)]
    have hrhs : f₂ t ^ 2 * ((2 * (f₁ t / f₂ t) + 4) * (f₁ t / f₂ t * Real.log (f₁ t / f₂ t) - f₁ t / f₂ t + 1)) =
        (f₁ t * Real.log (f₁ t / f₂ t) - f₁ t + f₂ t) * (2 * f₁ t + 4 * f₂ t) := by
      set L := Real.log (f₁ t / f₂ t)
      have hne : f₂ t ≠ 0 := h2.ne'
      field_simp [hne]
    linarith
  have hkl_sub : IntegrableOn (fun t => f₁ t * Real.log (f₁ t / f₂ t) - f₁ t) (Ioi (0 : ℝ)) :=
    (integrable_outputPdf_mul_log_ratio μ₁ μ₂).sub hf₁_int
  have hkl_int : IntegrableOn (fun t => f₁ t * Real.log (f₁ t / f₂ t) - f₁ t + f₂ t) (Ioi (0 : ℝ)) :=
    hkl_sub.add hf₂_int
  have hA2_int : IntegrableOn (fun t => A t ^ 2) (Ioi (0 : ℝ)) := by
    have hmeas : Measurable (fun t => A t ^ 2) := by
      have hf1 : Measurable f₁ := by unfold f₁ finiteOutputPdf expChannelPdf; fun_prop
      have hf2 : Measurable f₂ := by unfold f₂ finiteOutputPdf expChannelPdf; fun_prop
      dsimp [A]; fun_prop
    refine (hkl_int.div_const 3).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [hpt t ht]
  have hA2_le : ∫ t in Ioi (0 : ℝ), A t ^ 2 ≤ outputPdfKL μ₁ μ₂ / 3 := by
    have h1 := setIntegral_mono_on hA2_int (hkl_int.div_const 3) measurableSet_Ioi
      fun t ht => by linarith [hpt t ht]
    have h2 : ∫ t in Ioi (0 : ℝ), (f₁ t * Real.log (f₁ t / f₂ t) - f₁ t + f₂ t) / 3 =
        outputPdfKL μ₁ μ₂ / 3 := by
      rw [integral_div, integral_add hkl_sub hf₂_int,
        integral_sub (integrable_outputPdf_mul_log_ratio μ₁ μ₂) hf₁_int, hf₁_one, hf₂_one]
      unfold outputPdfKL; ring
    linarith
  have habs_int : IntegrableOn (fun t => |f₁ t - f₂ t|) (Ioi (0 : ℝ)) :=
    (hf₁_int.sub hf₂_int).norm
  have hAB_eq : ∀ t > 0, |f₁ t - f₂ t| = A t * B t := fun t _ => by
    dsimp [A, B]
    have hden : 0 < 2 * f₁ t + 4 * f₂ t := by linarith [finiteOutputPdf_pos μ₁ t, finiteOutputPdf_pos μ₂ t]
    exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hden).ne').symm
  have hcs_s : ∀ s > 0, ∫ t in Ioi (0 : ℝ), |f₁ t - f₂ t| ≤
      (s / 2) * (∫ t in Ioi (0 : ℝ), A t ^ 2) + (1 / (2 * s)) * 6 := by
    intro s hs
    have hdom : IntegrableOn (fun t => (s / 2) * A t ^ 2 + (1 / (2 * s)) * B t ^ 2) (Ioi (0 : ℝ)) :=
      (hA2_int.const_mul _).add (hB2_int.const_mul _)
    have hmono := setIntegral_mono_on habs_int hdom measurableSet_Ioi fun t ht => by
      rw [hAB_eq t ht]
      have hsq := sq_nonneg (Real.sqrt s * A t - (1 / Real.sqrt s) * B t)
      have hst : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      have hst_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      have hexp : (Real.sqrt s * A t - (1 / Real.sqrt s) * B t) ^ 2 =
          s * A t ^ 2 - 2 * (A t * B t) + (1 / s) * B t ^ 2 := by
        have h1 : (Real.sqrt s * A t - (1 / Real.sqrt s) * B t) ^ 2 =
            Real.sqrt s ^ 2 * A t ^ 2 - 2 * (A t * B t) + (1 / Real.sqrt s ^ 2) * B t ^ 2 := by
          field_simp [hst_ne]; ring
        rw [h1, hst]
      have hdiv2 : 1 / (2 * s) * B t ^ 2 = (1 / s * B t ^ 2) / 2 := by field_simp [hs.ne']
      linarith
    rw [integral_add (hA2_int.const_mul _) (hB2_int.const_mul _),
      integral_const_mul, integral_const_mul, hB2_val] at hmono
    exact hmono
  let I := ∫ t in Ioi (0 : ℝ), |f₁ t - f₂ t|
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  have hIA_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), A t ^ 2 := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hI_sq : I ^ 2 ≤ 6 * (∫ t in Ioi (0 : ℝ), A t ^ 2) := by
    by_cases hA0 : ∫ t in Ioi (0 : ℝ), A t ^ 2 = 0
    · have hI0 : I = 0 := by
        by_contra hne
        have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
        have h1 := hcs_s (6 / I) (div_pos (by norm_num) hI_pos)
        rw [hA0, mul_zero, zero_add] at h1
        have h2 : 1 / (2 * (6 / I)) * 6 = I / 2 := by field_simp [hI_pos.ne']
        linarith
      rw [hI0, hA0]; norm_num
    · have hA_pos : 0 < ∫ t in Ioi (0 : ℝ), A t ^ 2 := lt_of_le_of_ne hIA_nn (Ne.symm hA0)
      let s := Real.sqrt (6 / (∫ t in Ioi (0 : ℝ), A t ^ 2))
      have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (by norm_num) hA_pos)
      have h1 := hcs_s s hs
      have hs_sq : s ^ 2 = 6 / (∫ t in Ioi (0 : ℝ), A t ^ 2) := Real.sq_sqrt (div_nonneg (by norm_num) hIA_nn)
      have hprod : (s / 2) * (∫ t in Ioi (0 : ℝ), A t ^ 2) + (1 / (2 * s)) * 6 =
          Real.sqrt (6 * (∫ t in Ioi (0 : ℝ), A t ^ 2)) := by
        have hsq_eq : ((s / 2) * (∫ t in Ioi (0 : ℝ), A t ^ 2) + (1 / (2 * s)) * 6) ^ 2 =
            6 * (∫ t in Ioi (0 : ℝ), A t ^ 2) := by
          have hmul : s ^ 2 * (∫ t in Ioi (0 : ℝ), A t ^ 2) = 6 := by
            rw [hs_sq]; exact div_mul_cancel₀ _ hA_pos.ne'
          field_simp [hs.ne']
          nlinarith
        have hnn : 0 ≤ (s / 2) * (∫ t in Ioi (0 : ℝ), A t ^ 2) + (1 / (2 * s)) * 6 := by positivity
        rw [← Real.sqrt_sq hnn, hsq_eq]
      rw [hprod] at h1
      calc I ^ 2 ≤ (Real.sqrt (6 * (∫ t in Ioi (0 : ℝ), A t ^ 2))) ^ 2 := by nlinarith
        _ = 6 * (∫ t in Ioi (0 : ℝ), A t ^ 2) := Real.sq_sqrt (by positivity)
  linarith

/-! ### Exact KKT KL Bound and L¹ Convergence -/

/-- Exact KKT KL bound for two optimal laws:
`outputPdfKL (opt.law Q) (opt.law P) ≤ C(P) + C'(P)(Q - P) - C(Q)`. -/
theorem outputPdfKL_optimal_le (opt : CitedOptimalLaw) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    outputPdfKL (opt.law Q hQ).toFiniteRateInput (opt.law P hP).toFiniteRateInput ≤
      rayleighCapacity P + deriv rayleighCapacity P * (Q - P) - rayleighCapacity Q := by
  let μQ := (opt.law Q hQ).toFiniteRateInput
  let μP := (opt.law P hP).toFiniteRateInput
  have : NeZero (opt.card Q) := ⟨by have := optimal_card_ge_two opt hQ; omega⟩
  have : NeZero (opt.card P) := ⟨by have := optimal_card_ge_two opt hP; omega⟩
  -- Identity: ∑ p_{Q,i} D(p_{r_{Q,i}} ‖ f_P) = I(μQ) + D(f_Q ‖ f_P)
  have hdecomp : ∑ i : Fin (opt.card Q), μQ.p i *
      (∫ t in Ioi (0 : ℝ), expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t / finiteOutputPdf μP t)) =
      finiteMutualInfo μQ + outputPdfKL μQ μP := by
    have hterm : ∀ i : Fin (opt.card Q),
        ∫ t in Ioi (0 : ℝ), expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t / finiteOutputPdf μP t) =
        (∫ t in Ioi (0 : ℝ), expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t / finiteOutputPdf μQ t)) +
        (∫ t in Ioi (0 : ℝ), expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μQ t / finiteOutputPdf μP t)) := by
      intro i
      have hch : IntegrableOn (fun t => expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t)) (Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun t => (μQ.r i * Real.log (μQ.r i)) * Real.exp (-μQ.r i * t) -
            (μQ.r i ^ 2) * (Real.exp (-μQ.r i * t) * t)) (Ioi (0 : ℝ)) :=
          ((integrable_exp_rate (μQ.hr_pos i)).const_mul _).sub ((integrable_time_exp_rate (μQ.hr_pos i)).const_mul _)
        exact h1.congr_fun (fun t _ => by
          unfold expChannelPdf
          rw [Real.log_mul (μQ.hr_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring) measurableSet_Ioi
      have h1 : IntegrableOn (fun t => expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t / finiteOutputPdf μQ t)) (Ioi (0 : ℝ)) := by
        have hlog := integrable_expChannelPdf_mul_log_finiteOutputPdf μQ (μQ.hr_pos i)
        have hsub : IntegrableOn (fun t => expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t) -
            expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μQ t)) (Ioi (0 : ℝ)) := hch.sub hlog
        refine hsub.congr_fun (fun t _ => ?_) measurableSet_Ioi
        have hc : 0 < expChannelPdf (μQ.r i) t := mul_pos (μQ.hr_pos i) (Real.exp_pos _)
        rw [Real.log_div hc.ne' (finiteOutputPdf_pos μQ t).ne']; ring
      have h2 : IntegrableOn (fun t => expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μQ t / finiteOutputPdf μP t)) (Ioi (0 : ℝ)) := by
        have hlog1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μQ (μQ.hr_pos i)
        have hlog2 := integrable_expChannelPdf_mul_log_finiteOutputPdf μP (μQ.hr_pos i)
        have hsub : IntegrableOn (fun t => expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μQ t) -
            expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μP t)) (Ioi (0 : ℝ)) := hlog1.sub hlog2
        refine hsub.congr_fun (fun t _ => ?_) measurableSet_Ioi
        rw [Real.log_div (finiteOutputPdf_pos μQ t).ne' (finiteOutputPdf_pos μP t).ne']; ring
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hc : 0 < expChannelPdf (μQ.r i) t := mul_pos (μQ.hr_pos i) (Real.exp_pos _)
      have hfQ := finiteOutputPdf_pos μQ t
      have hfP := finiteOutputPdf_pos μP t
      rw [← mul_add, ← Real.log_mul (div_pos hc hfQ).ne' (div_pos hfQ hfP).ne']
      congr 2; field_simp [hfQ.ne']
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    congr 1
    unfold outputPdfKL
    have hsum_int : ∀ i : Fin (opt.card Q),
        IntegrableOn (fun t => μQ.p i * (expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μQ t / finiteOutputPdf μP t)))
          (Ioi (0 : ℝ)) := fun i => by
      have hlog1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μQ (μQ.hr_pos i)
      have hlog2 := integrable_expChannelPdf_mul_log_finiteOutputPdf μP (μQ.hr_pos i)
      have hsub : IntegrableOn (fun t => expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μQ t) -
          expChannelPdf (μQ.r i) t * Real.log (finiteOutputPdf μP t)) (Ioi (0 : ℝ)) := hlog1.sub hlog2
      exact (hsub.congr_fun (fun t _ => by
        rw [Real.log_div (finiteOutputPdf_pos μQ t).ne' (finiteOutputPdf_pos μP t).ne']; ring) measurableSet_Ioi).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => hsum_int i]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    unfold finiteOutputPdf
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- KKT upper bound at every rate μQ.r i ∈ (0, 1]
  have hkkt := (optimal_kkt_of_supporting_slope opt hP
    (fun P' hP' => rayleighCapacity_le_tangent opt hP hP')).1
  have hsum_le : ∑ i : Fin (opt.card Q), μQ.p i *
      (∫ t in Ioi (0 : ℝ), expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t / finiteOutputPdf μP t)) ≤
      rayleighCapacity P + deriv rayleighCapacity P * (Q - P) := by
    calc ∑ i, μQ.p i * (∫ t in Ioi (0 : ℝ), expChannelPdf (μQ.r i) t * Real.log (expChannelPdf (μQ.r i) t / finiteOutputPdf μP t))
        ≤ ∑ i, μQ.p i * (rayleighCapacity P - deriv rayleighCapacity P * (1 + P) +
            deriv rayleighCapacity P / μQ.r i) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (hkkt (μQ.r i) ⟨μQ.hr_pos i, μQ.hr_le_one i⟩) (μQ.hp_pos i).le
      _ = (rayleighCapacity P - deriv rayleighCapacity P * (1 + P)) * (∑ i, μQ.p i) +
            deriv rayleighCapacity P * (∑ i, μQ.p i / μQ.r i) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_mul, mul_comm]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = rayleighCapacity P + deriv rayleighCapacity P * (Q - P) := by
          have hmean : ∑ i, μQ.p i / μQ.r i = 1 + Q := optimal_meanPower_eq opt hQ
          rw [μQ.hp_sum, mul_one, hmean]; ring
  have hCQ : finiteMutualInfo μQ = rayleighCapacity Q := (rayleighCapacity_eq_optimal opt hQ).symm
  linarith

/-- L¹ convergence of optimal output densities as `Q → P₀ > 0`. -/
theorem tendsto_l1_outputPdf_optimal (opt : CitedOptimalLaw) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    Tendsto (fun Q => if hQ : 0 < Q then
        ∫ t in Ioi (0 : ℝ), |finiteOutputPdf (opt.law Q hQ).toFiniteRateInput t -
          finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput t| else 0) (𝓝 P₀) (𝓝 0) := by
  have hC_cont : ContinuousAt rayleighCapacity P₀ :=
    (hasDerivAt_rayleighCapacity opt hP₀).continuousAt
  have hrhs_tend : Tendsto (fun Q => Real.sqrt (2 * max (rayleighCapacity P₀ +
      deriv rayleighCapacity P₀ * (Q - P₀) - rayleighCapacity Q) 0)) (𝓝 P₀) (𝓝 0) := by
    have h1 : Tendsto (fun Q => rayleighCapacity P₀ + deriv rayleighCapacity P₀ * (Q - P₀) - rayleighCapacity Q)
        (𝓝 P₀) (𝓝 0) := by
      have hlin : ContinuousAt (fun Q => rayleighCapacity P₀ + deriv rayleighCapacity P₀ * (Q - P₀)) P₀ := by fun_prop
      have hsub := hlin.tendsto.sub hC_cont.tendsto
      have h0 : rayleighCapacity P₀ + deriv rayleighCapacity P₀ * (P₀ - P₀) - rayleighCapacity P₀ = 0 := by ring
      simpa [h0] using hsub
    have h2 : Tendsto (fun Q => 2 * max (rayleighCapacity P₀ + deriv rayleighCapacity P₀ * (Q - P₀) - rayleighCapacity Q) 0)
        (𝓝 P₀) (𝓝 0) := by
      have hm := (h1.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul 2
      have h0 : (2 : ℝ) * max (0 : ℝ) 0 = 0 := by norm_num
      rwa [h0] at hm
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto.comp h2)
    rwa [Real.sqrt_zero] at hsq
  refine squeeze_zero' ?_ ?_ hrhs_tend
  · filter_upwards with Q
    split_ifs with hQ
    · exact setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
    · exact le_rfl
  · filter_upwards [eventually_gt_nhds hP₀] with Q hQ
    rw [dif_pos hQ]
    have : NeZero (opt.card Q) := ⟨by have := optimal_card_ge_two opt hQ; omega⟩
    have : NeZero (opt.card P₀) := ⟨by have := optimal_card_ge_two opt hP₀; omega⟩
    have hpin := pinsker_outputPdf (opt.law Q hQ).toFiniteRateInput (opt.law P₀ hP₀).toFiniteRateInput
    have hkl := outputPdfKL_optimal_le opt hP₀ hQ
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), |finiteOutputPdf (opt.law Q hQ).toFiniteRateInput t -
        finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput t| :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (hpin.trans (by linarith [le_max_left (rayleighCapacity P₀ + deriv rayleighCapacity P₀ * (Q - P₀) - rayleighCapacity Q) 0]))

/-! ### Weak Convergence of Optimal Input Laws on `[0, 1]` -/

/-- Survival function identity `∫_t^∞ finiteOutputPdf μ s ds = ∑ p_i e^{-r_i t}` for `t ≥ 0`. -/
lemma survival_eq_integral_outputPdf {m : ℕ} [NeZero m] (μ : FiniteRateInput m) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, μ.p i * Real.exp (-μ.r i * t) = ∫ s in Ioi t, finiteOutputPdf μ s := by
  have hterm : ∀ i : Fin m, μ.p i * Real.exp (-μ.r i * t) =
      ∫ s in Ioi t, μ.p i * expChannelPdf (μ.r i) s := by
    intro i
    rw [integral_const_mul]
    congr 1
    have hshift : ∫ s in Ioi t, expChannelPdf (μ.r i) s =
        ∫ u in Ioi (0 : ℝ), expChannelPdf (μ.r i) (u + t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun x => expChannelPdf (μ.r i) (x + t)) u) (-t)]
      congr 1; ext s; simp only [Set.indicator, Set.mem_Ioi]
      by_cases h : t < s
      · rw [if_pos h, if_pos (by linarith)]; congr 1; ring
      · rw [if_neg h, if_neg (by linarith)]
    rw [hshift]
    have heq : (fun u => expChannelPdf (μ.r i) (u + t)) =
        fun u => (μ.r i * Real.exp (-μ.r i * t)) * Real.exp (-μ.r i * u) := by
      ext u; unfold expChannelPdf
      rw [show -μ.r i * (u + t) = -μ.r i * t + -μ.r i * u by ring, Real.exp_add]; ring
    rw [heq, integral_const_mul, integral_exp_rate (μ.hr_pos i)]
    field_simp [(μ.hr_pos i).ne']
  simp_rw [hterm]
  have hint_i : ∀ i : Fin m, IntegrableOn (fun s => μ.p i * expChannelPdf (μ.r i) s) (Ioi t) := fun i => by
    have h1 : IntegrableOn (fun s => (μ.p i * μ.r i) * Real.exp (-μ.r i * s)) (Ioi (0 : ℝ)) :=
      (integrable_exp_rate (μ.hr_pos i)).const_mul _
    have h2 : IntegrableOn (fun s => μ.p i * expChannelPdf (μ.r i) s) (Ioi (0 : ℝ)) :=
      h1.congr_fun (fun s _ => by unfold expChannelPdf; ring) measurableSet_Ioi
    exact h2.mono_set (Ioi_subset_Ioi ht)
  rw [← integral_finsetSum _ fun i _ => hint_i i]
  rfl

/-- Weak convergence of `opt.law Q` to `opt.law P₀` as `Q → P₀ > 0`, for any continuous test
function `g` on `[0, 1]`. -/
theorem tendsto_weak_optimal (opt : CitedOptimalLaw) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    Tendsto (fun Q => if hQ : 0 < Q then
        ∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i) else 0)
      (𝓝 P₀) (𝓝 (∑ i, (opt.law P₀ hP₀).p i * g ((opt.law P₀ hP₀).r i))) := by
  have : NeZero (opt.card P₀) := ⟨by have := optimal_card_ge_two opt hP₀; omega⟩
  have hsurv : ∀ k : ℕ, Tendsto (fun Q => if hQ : 0 < Q then
      ∑ i, (opt.law Q hQ).p i * (Real.exp (-(opt.law Q hQ).r i)) ^ k else 0)
      (𝓝 P₀) (𝓝 (∑ i, (opt.law P₀ hP₀).p i * (Real.exp (-(opt.law P₀ hP₀).r i)) ^ k)) := by
    intro k
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hl1 := (Metric.tendsto_nhds.mp (tendsto_l1_outputPdf_optimal opt hP₀)) ε hε
    filter_upwards [hl1, eventually_gt_nhds hP₀] with Q hQl1 hQ
    rw [dif_pos hQ, Real.dist_eq]
    rw [dif_pos hQ, Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)] at hQl1
    have : NeZero (opt.card Q) := ⟨by have := optimal_card_ge_two opt hQ; omega⟩
    have hexp_k : ∀ r : ℝ, (Real.exp (-r)) ^ k = Real.exp (-r * (k : ℝ)) := fun r => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hexp_k]
    rw [survival_eq_integral_outputPdf (opt.law Q hQ).toFiniteRateInput (Nat.cast_nonneg k),
      survival_eq_integral_outputPdf (opt.law P₀ hP₀).toFiniteRateInput (Nat.cast_nonneg k),
      ← integral_sub ((integrable_finiteOutputPdf _).mono_set (Ioi_subset_Ioi (Nat.cast_nonneg k)))
        ((integrable_finiteOutputPdf _).mono_set (Ioi_subset_Ioi (Nat.cast_nonneg k)))]
    calc |∫ s in Ioi (k : ℝ), (finiteOutputPdf (opt.law Q hQ).toFiniteRateInput s - finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput s)|
        ≤ ∫ s in Ioi (k : ℝ), |finiteOutputPdf (opt.law Q hQ).toFiniteRateInput s - finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput s| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi (0 : ℝ), |finiteOutputPdf (opt.law Q hQ).toFiniteRateInput s - finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput s| :=
          setIntegral_mono_set ((integrable_finiteOutputPdf _).sub (integrable_finiteOutputPdf _)).norm
            (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall (Ioi_subset_Ioi (Nat.cast_nonneg k)))
      _ < ε := hQl1
  have hpoly : ∀ p : ℝ[X], Tendsto (fun Q => if hQ : 0 < Q then
      ∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i)) else 0)
      (𝓝 P₀) (𝓝 (∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i)))) := by
    intro p
    have hsum : Tendsto (fun Q => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
        (if hQ : 0 < Q then ∑ i, (opt.law Q hQ).p i * (Real.exp (-(opt.law Q hQ).r i)) ^ k else 0))
        (𝓝 P₀) (𝓝 (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
          (∑ i, (opt.law P₀ hP₀).p i * (Real.exp (-(opt.law P₀ hP₀).r i)) ^ k))) := by
      induction (Finset.range (p.natDegree + 1)) using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        have h1 := (hsurv a).const_mul (p.coeff a)
        have h2 := h1.add ih
        simpa [Finset.sum_insert ha] using h2
    have hrew : ∀ (m : ℕ) (μ : FiniteRateInput m),
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (∑ i, μ.p i * (Real.exp (-μ.r i)) ^ k) =
        ∑ i, μ.p i * p.eval (Real.exp (-μ.r i)) := fun m μ => by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew _ (opt.law P₀ hP₀).toFiniteRateInput] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_nhds hP₀] with Q hQ
    simp only [dif_pos hQ]
    exact hrew _ (opt.law Q hQ).toFiniteRateInput
  rw [Metric.tendsto_nhds]
  intro ε hε
  let f : ℝ → ℝ := fun x => g (-Real.log x)
  have hf_cont : ContinuousOn f (Icc (Real.exp (-1)) 1) := by
    refine hg.comp (ContinuousOn.neg (Real.continuousOn_log.mono fun x hx => ?_)) fun x hx => ?_
    · exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-1)) hx.1)
    · constructor
      · have := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos (-1)) hx.1) hx.2
        rw [Real.log_one] at this; linarith
      · have := Real.log_le_log (Real.exp_pos (-1)) hx.1
        rw [Real.log_exp] at this; linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (Real.exp (-1)) 1 f hf_cont (ε / 3) (by positivity)
  have hpoly_ev := (Metric.tendsto_nhds.mp (hpoly p)) (ε / 3) (by positivity)
  filter_upwards [hpoly_ev, eventually_gt_nhds hP₀] with Q hQp hQ
  rw [dif_pos hQ, Real.dist_eq] at hQp ⊢
  have herr : ∀ (m : ℕ) (μ : FiniteRateInput m),
      |(∑ i, μ.p i * g (μ.r i)) - (∑ i, μ.p i * p.eval (Real.exp (-μ.r i)))| ≤ ε / 3 := by
    intro m μ
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (μ.p i * g (μ.r i) - μ.p i * p.eval (Real.exp (-μ.r i)))|
        ≤ ∑ i, |μ.p i * g (μ.r i) - μ.p i * p.eval (Real.exp (-μ.r i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, μ.p i * (ε / 3) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_sub, abs_mul, abs_of_pos (μ.hp_pos i)]
          have hmem : Real.exp (-μ.r i) ∈ Icc (Real.exp (-1)) 1 :=
            ⟨Real.exp_le_exp.mpr (by linarith [μ.hr_le_one i]),
             Real.exp_le_one_iff.mpr (by linarith [μ.hr_pos i])⟩
          have hpi := hp (Real.exp (-μ.r i)) hmem
          dsimp [f] at hpi; rw [Real.log_exp, neg_neg] at hpi
          rw [abs_sub_comm] at hpi
          exact mul_le_mul_of_nonneg_left hpi.le (μ.hp_pos i).le
      _ = ε / 3 := by rw [← Finset.sum_mul, μ.hp_sum, one_mul]
  have h1 := herr _ (opt.law Q hQ).toFiniteRateInput
  have h2 := herr _ (opt.law P₀ hP₀).toFiniteRateInput
  have htri : |(∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i)) -
      (∑ i, (opt.law P₀ hP₀).p i * g ((opt.law P₀ hP₀).r i))| ≤
      |(∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i)) -
        (∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i)))| +
      |(∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))) -
        (∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i)))| +
      |(∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i))) -
        (∑ i, (opt.law P₀ hP₀).p i * g ((opt.law P₀ hP₀).r i))| := by
    have ha := abs_add_le
      ((∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i)) -
        (∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))) +
       ((∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))) -
        (∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i)))))
      ((∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i))) -
        (∑ i, (opt.law P₀ hP₀).p i * g ((opt.law P₀ hP₀).r i)))
    have hb := abs_add_le
      ((∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i)) -
        (∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))))
      ((∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))) -
        (∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i))))
    have hEq : (∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i)) -
        (∑ i, (opt.law P₀ hP₀).p i * g ((opt.law P₀ hP₀).r i)) =
        ((∑ i, (opt.law Q hQ).p i * g ((opt.law Q hQ).r i)) -
          (∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))) +
         ((∑ i, (opt.law Q hQ).p i * p.eval (Real.exp (-(opt.law Q hQ).r i))) -
          (∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i))))) +
        ((∑ i, (opt.law P₀ hP₀).p i * p.eval (Real.exp (-(opt.law P₀ hP₀).r i))) -
          (∑ i, (opt.law P₀ hP₀).p i * g ((opt.law P₀ hP₀).r i))) := by ring
    rw [hEq]; linarith
  rw [abs_sub_comm] at h2
  linarith

/-! ### Uniform Convergence of `L_Q, L'_Q, L''_Q` on Compact Subsets of `(0, ∞)` -/

/-- Continuity of `Q ↦ optScaleM opt Q` at every `P₀ > 0`. -/
lemma tendsto_optScaleM (opt : CitedOptimalLaw) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    Tendsto (optScaleM opt) (𝓝 P₀) (𝓝 (optScaleM opt P₀)) := by
  have hC : ContinuousAt rayleighCapacity P₀ := (hasDerivAt_rayleighCapacity opt hP₀).continuousAt
  have hlam : ContinuousAt (deriv rayleighCapacity) P₀ :=
    (continuousOn_deriv_rayleighCapacity opt P₀ hP₀).continuousAt (isOpen_Ioi.mem_nhds hP₀)
  have hJ : ContinuousAt (optDualJ opt) P₀ :=
    hC.sub (hlam.mul (continuousAt_const.add continuousAt_id))
  exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.add hJ)).tendsto

/-- Uniform convergence of `iteratedDeriv k L_Q → iteratedDeriv k L_{P₀}` on any compact
interval `[a, b] ⊂ (0, ∞)`. -/
theorem tendsto_uniform_contactLaplace_derivs (opt : CitedOptimalLaw) {P₀ : ℝ} (hP₀ : 0 < P₀)
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ ε > 0, ∀ᶠ Q in 𝓝 P₀, ∃ hQ : 0 < Q, ∀ z ∈ Icc a b,
      |iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r (deriv rayleighCapacity P₀)) z| < ε := by
  have : NeZero (opt.card P₀) := ⟨by have := optimal_card_ge_two opt hP₀; omega⟩
  let M₀ := optScaleM opt P₀
  have hM₀_pos : 0 < M₀ := Real.exp_pos _
  let lam₀ := deriv rayleighCapacity P₀
  let f0_zero := ∑ i, (opt.law P₀ hP₀).p i * (opt.law P₀ hP₀).r i
  have hf0_zero_pos : 0 < f0_zero :=
    Finset.sum_pos (fun i _ => mul_pos ((opt.law P₀ hP₀).hp_pos i) ((opt.law P₀ hP₀).hr_pos i))
      Finset.univ_nonempty
  have hM_ev : ∀ᶠ Q in 𝓝 P₀, M₀ / 2 ≤ optScaleM opt Q ∧ optScaleM opt Q ≤ 2 * M₀ := by
    have h1 := (tendsto_optScaleM opt hP₀).eventually
      (Ioo_mem_nhds (show M₀ / 2 < M₀ by linarith [hM₀_pos]) (show M₀ < 2 * M₀ by linarith [hM₀_pos]))
    filter_upwards [h1] with Q hMQ
    exact ⟨hMQ.1.le, hMQ.2.le⟩
  have hlam_ev : ∀ᶠ Q in 𝓝 P₀, |deriv rayleighCapacity Q| ≤ |lam₀| + 1 := by
    have hlam : ContinuousAt (deriv rayleighCapacity) P₀ :=
      (continuousOn_deriv_rayleighCapacity opt P₀ hP₀).continuousAt (isOpen_Ioi.mem_nhds hP₀)
    have h1 := hlam.tendsto.eventually (Metric.ball_mem_nhds lam₀ one_pos)
    filter_upwards [h1] with Q hQ
    simp only [Metric.mem_ball, Real.dist_eq] at hQ
    have := abs_sub_abs_le_abs_sub (deriv rayleighCapacity Q) lam₀
    linarith
  have hf0_ev : ∀ᶠ Q in 𝓝 P₀, ∃ hQ : 0 < Q, f0_zero / 2 ≤ ∑ i, (opt.law Q hQ).p i * (opt.law Q hQ).r i := by
    have hw := (tendsto_weak_optimal opt hP₀ (g := id) continuousOn_id).eventually
      (lt_mem_nhds (half_lt_self hf0_zero_pos))
    filter_upwards [eventually_gt_nhds hP₀, hw] with Q hQ hQw
    rw [dif_pos hQ] at hQw
    exact ⟨hQ, hQw.le⟩
  let C₀ := |Real.log (M₀ / 2 * (f0_zero / 2))| + |Real.log (2 * M₀)| + 1
  let C₁ := 1 + |lam₀| + 1
  have hU_unif : ∀ᶠ Q in 𝓝 P₀, ∃ hQ : 0 < Q, ∀ t > 0,
      |contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t| ≤
        |Real.log t| + C₀ + C₁ * t := by
    filter_upwards [hM_ev, hlam_ev, hf0_ev] with Q ⟨hM_lo, hM_hi⟩ hlam_bd ⟨hQ, hf0_lo⟩
    refine ⟨hQ, fun t ht => ?_⟩
    have hF_eq : exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t =
        optScaleM opt Q * finiteOutputPdf (opt.law Q hQ).toFiniteRateInput t := by
      unfold exponentialMixture optCoeffs finiteOutputPdf expChannelPdf
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hf_le : finiteOutputPdf (opt.law Q hQ).toFiniteRateInput t ≤ 1 := by
      unfold finiteOutputPdf expChannelPdf
      calc ∑ i, (opt.law Q hQ).p i * ((opt.law Q hQ).r i * Real.exp (-(opt.law Q hQ).r i * t))
          ≤ ∑ i, (opt.law Q hQ).p i * 1 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (mul_le_one₀ ((opt.law Q hQ).hr_le_one i) (Real.exp_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [(opt.law Q hQ).hr_pos i]))) ((opt.law Q hQ).hp_pos i).le
        _ = 1 := by simp [(opt.law Q hQ).hp_sum]
    have hf_ge : (f0_zero / 2) * Real.exp (-t) ≤ finiteOutputPdf (opt.law Q hQ).toFiniteRateInput t := by
      unfold finiteOutputPdf expChannelPdf
      calc (f0_zero / 2) * Real.exp (-t)
          ≤ (∑ i, (opt.law Q hQ).p i * (opt.law Q hQ).r i) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right hf0_lo (Real.exp_nonneg _)
        _ = ∑ i, (opt.law Q hQ).p i * ((opt.law Q hQ).r i * Real.exp (-t)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i, (opt.law Q hQ).p i * ((opt.law Q hQ).r i * Real.exp (-(opt.law Q hQ).r i * t)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(opt.law Q hQ).hr_le_one i]))
                ((opt.law Q hQ).hr_pos i).le) ((opt.law Q hQ).hp_pos i).le
    have : NeZero (opt.card Q) := ⟨by have := optimal_card_ge_two opt hQ; omega⟩
    have hF_pos : 0 < exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t := by
      rw [hF_eq]; exact mul_pos (Real.exp_pos _) (finiteOutputPdf_pos _ t)
    have hF_lo : (M₀ / 2 * (f0_zero / 2)) * Real.exp (-t) ≤
        exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t := by
      rw [hF_eq, mul_assoc]
      exact mul_le_mul hM_lo hf_ge (by positivity) (Real.exp_pos _).le
    have hF_hi : exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t ≤ 2 * M₀ := by
      rw [hF_eq]; nlinarith [finiteOutputPdf_pos (opt.law Q hQ).toFiniteRateInput t]
    have hlog_lo : Real.log (M₀ / 2 * (f0_zero / 2)) - t ≤
        Real.log (exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t) := by
      have h1 := Real.log_le_log (by positivity) hF_lo
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hlog_hi : Real.log (exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t) ≤
        Real.log (2 * M₀) := Real.log_le_log hF_pos hF_hi
    have hlog_abs : |Real.log (exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t)| ≤
        |Real.log (M₀ / 2 * (f0_zero / 2))| + |Real.log (2 * M₀)| + t := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log (M₀ / 2 * (f0_zero / 2))), abs_nonneg (Real.log (2 * M₀))]
      · linarith [le_abs_self (Real.log (2 * M₀)), abs_nonneg (Real.log (M₀ / 2 * (f0_zero / 2)))]
    unfold contactIntegrand
    rw [Real.log_mul ht.ne' hF_pos.ne']
    have h1 := abs_add_le (Real.log t + Real.log (exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t))
      (deriv rayleighCapacity Q * t)
    have h2 := abs_add_le (Real.log t) (Real.log (exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t))
    rw [abs_mul, abs_of_pos ht] at h1
    dsimp [C₀, C₁]; nlinarith
  have hdom_int : ∀ j : ℕ, IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t)) (Ioi (0 : ℝ)) := by
    intro j
    have h1 : IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-a * t) * |Real.log t|) (Ioi (0 : ℝ)) := by
      have hhalf := integrable_abs_log_exp_rate (half_pos ha)
      have hmeas : Measurable (fun t : ℝ => t ^ j * Real.exp (-a * t) * |Real.log t|) := by fun_prop
      have htend : Tendsto (fun t : ℝ => t ^ j * Real.exp (-(a / 2) * t)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (tendsto_id.const_mul_atTop (half_pos ha))
        have hs := h.const_mul ((a / 2) ^ j)⁻¹
        rw [mul_zero] at hs
        refine hs.congr fun t => ?_
        dsimp; rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j (half_pos ha).ne'), one_mul, neg_mul]
      obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
      obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (show ContinuousOn (fun t : ℝ => t ^ j * Real.exp (-(a / 2) * t)) (Icc 0 (max M 1)) by fun_prop)
      refine (hhalf.const_mul (max (max B₀ 1) 1)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hsp : t ^ j * Real.exp (-a * t) * |Real.log t| =
          (t ^ j * Real.exp (-(a / 2) * t)) * (Real.exp (-(a / 2) * t) * |Real.log t|) := by
        rw [show -a * t = -(a / 2) * t + -(a / 2) * t by ring, Real.exp_add]; ring
      rw [hsp, Real.norm_of_nonneg (by positivity)]
      have hle : t ^ j * Real.exp (-(a / 2) * t) ≤ max (max B₀ 1) 1 := by
        by_cases htM : t ≤ max M 1
        · have h' := hB₀ t ⟨ht'.le, htM⟩
          rw [Real.norm_of_nonneg (by positivity)] at h'
          exact h'.trans (le_trans (le_max_left _ _) (le_max_left _ _))
        · push Not at htM
          exact (hM t (le_trans (le_max_left M 1) htM.le)).le.trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h2 := (integrable_pow_mul_exp_rate j ha).const_mul C₀
    have h3 := (integrable_pow_mul_exp_rate (j + 1) ha).const_mul C₁
    have heq : (fun t : ℝ => t ^ j * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t)) =
        fun t => (t ^ j * Real.exp (-a * t) * |Real.log t| + C₀ * (t ^ j * Real.exp (-a * t))) +
          C₁ * (t ^ (j + 1) * Real.exp (-a * t)) := by ext t; ring
    rw [heq]; exact (h1.add h2).add h3
  have hpt_tend : ∀ z ∈ Icc a b, Tendsto (fun Q => if hQ : 0 < Q then
      iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z else 0)
      (𝓝 P₀) (𝓝 (iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z)) := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
    have hrew_P0 : iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z =
        (-1) ^ k * ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-z * t) *
          contactIntegrand (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀ t :=
      iteratedDeriv_laplace (fun w hw => integrable_exp_contactIntegrand (optCoeffs_pos opt hP₀) lam₀ hw) k hz_pos
    rw [hrew_P0]
    have hint_tend : Tendsto (fun Q => ∫ t in Ioi (0 : ℝ),
        if hQ : 0 < Q then t ^ k * Real.exp (-z * t) *
          contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t else 0)
        (𝓝 P₀) (𝓝 (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-z * t) *
          contactIntegrand (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀ t)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun t => t ^ k * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t)) ?_ ?_ (hdom_int k) ?_
      · filter_upwards with Q
        split_ifs with hQ
        · have hm : Measurable (fun t => t ^ k * Real.exp (-z * t) *
              contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t) := by
            unfold contactIntegrand exponentialMixture; fun_prop
          exact hm.aestronglyMeasurable
        · exact aestronglyMeasurable_const
      · filter_upwards [hU_unif] with Q ⟨hQ, hUQ⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        rw [dif_pos hQ, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos ht', abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-z * t) ≤ Real.exp (-a * t) := Real.exp_le_exp.mpr (by nlinarith [hz.1])
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (pow_nonneg ht'.le k)) (hUQ t ht') (abs_nonneg _) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hf_t : Tendsto (fun Q => if hQ : 0 < Q then finiteOutputPdf (opt.law Q hQ).toFiniteRateInput t else 0)
            (𝓝 P₀) (𝓝 (finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput t)) := by
          have hg_c : ContinuousOn (fun r : ℝ => r * Real.exp (-r * t)) (Icc 0 1) := by fun_prop
          simpa [finiteOutputPdf, expChannelPdf] using tendsto_weak_optimal opt hP₀ hg_c
        have hF_t : Tendsto (fun Q => if hQ : 0 < Q then
            exponentialMixture (optCoeffs opt hQ) (opt.law Q hQ).r t else 0)
            (𝓝 P₀) (𝓝 (exponentialMixture (optCoeffs opt hP₀) (opt.law P₀ hP₀).r t)) := by
          have hmul := (tendsto_optScaleM opt hP₀).mul hf_t
          have hP0_eq : M₀ * finiteOutputPdf (opt.law P₀ hP₀).toFiniteRateInput t =
              exponentialMixture (optCoeffs opt hP₀) (opt.law P₀ hP₀).r t := by
            unfold exponentialMixture optCoeffs finiteOutputPdf expChannelPdf
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hP0_eq] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_nhds hP₀] with Q hQ
          simp only [dif_pos hQ, exponentialMixture, optCoeffs, finiteOutputPdf, expChannelPdf]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hlam_t : Tendsto (deriv rayleighCapacity) (𝓝 P₀) (𝓝 lam₀) :=
          (continuousOn_deriv_rayleighCapacity opt P₀ hP₀).continuousAt (isOpen_Ioi.mem_nhds hP₀)
        have hU_t : Tendsto (fun Q => if hQ : 0 < Q then
            contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t else 0)
            (𝓝 P₀) (𝓝 (contactIntegrand (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀ t)) := by
          have hF0_pos : 0 < exponentialMixture (optCoeffs opt hP₀) (opt.law P₀ hP₀).r t :=
            exponentialMixture_pos (optCoeffs_pos opt hP₀) t
          have hlog := (Real.continuousAt_log (mul_pos ht hF0_pos).ne').tendsto.comp (hF_t.const_mul t)
          have hcomb := hlog.add (hlam_t.mul_const t)
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_nhds hP₀] with Q hQ
          simp [dif_pos hQ, contactIntegrand]
        refine (hU_t.const_mul (t ^ k * Real.exp (-z * t))).congr' ?_
        filter_upwards [eventually_gt_nhds hP₀] with Q hQ
        simp [dif_pos hQ]
    refine (hint_tend.const_mul ((-1 : ℝ) ^ k)).congr' ?_
    filter_upwards [eventually_gt_nhds hP₀] with Q hQ
    have : NeZero (opt.card Q) := ⟨by have := optimal_card_ge_two opt hQ; omega⟩
    simp only [dif_pos hQ]
    exact (iteratedDeriv_laplace (fun w hw => integrable_exp_contactIntegrand (optCoeffs_pos opt hQ)
      (deriv rayleighCapacity Q) hw) k hz_pos).symm
  let K := (∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t)) + 1
  have hK_pos : 0 < K := by
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => by
        have ht' : 0 < t := ht
        have hC0 : 0 ≤ C₀ := by positivity
        have hC1 : 0 ≤ C₁ := by positivity
        positivity
    linarith
  have hLip : ∀ᶠ Q in 𝓝 P₀, ∃ hQ : 0 < Q, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z₁ -
       iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z₂| ≤
        K * |z₁ - z₂| := by
    filter_upwards [hU_unif] with Q ⟨hQ, hUQ⟩
    refine ⟨hQ, fun z₁ hz₁ z₂ hz₂ => ?_⟩
    have : NeZero (opt.card Q) := ⟨by have := optimal_card_ge_two opt hQ; omega⟩
    have hz₁_pos : 0 < z₁ := lt_of_lt_of_le ha hz₁.1
    have hz₂_pos : 0 < z₂ := lt_of_lt_of_le ha hz₂.1
    unfold contactLaplace
    rw [iteratedDeriv_laplace (fun w hw => integrable_exp_contactIntegrand (optCoeffs_pos opt hQ) (deriv rayleighCapacity Q) hw) k hz₁_pos,
      iteratedDeriv_laplace (fun w hw => integrable_exp_contactIntegrand (optCoeffs_pos opt hQ) (deriv rayleighCapacity Q) hw) k hz₂_pos,
      ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hint_z : ∀ z ∈ Icc a b, IntegrableOn (fun t => t ^ k * Real.exp (-z * t) *
        contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t) (Ioi (0 : ℝ)) := by
      intro z hz
      have hm : Measurable (fun t => t ^ k * Real.exp (-z * t) *
          contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t) := by
        unfold contactIntegrand exponentialMixture; fun_prop
      refine (hdom_int k).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos ht', abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-z * t) ≤ Real.exp (-a * t) := Real.exp_le_exp.mpr (by nlinarith [hz.1])
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (pow_nonneg ht'.le k)) (hUQ t ht') (abs_nonneg _) (by positivity)
    rw [← integral_sub (hint_z z₁ hz₁) (hint_z z₂ hz₂)]
    have hexp_lip : ∀ t > 0, |Real.exp (-z₁ * t) - Real.exp (-z₂ * t)| ≤ t * Real.exp (-a * t) * |z₁ - z₂| := by
      intro t ht
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z => Real.exp (-z * t))
        (s := Icc a b) (C := t * Real.exp (-a * t))
        (fun z _ => (by fun_prop : Differentiable ℝ (fun z => Real.exp (-z * t))).differentiableAt)
        (fun z hz => by
          have hd : HasDerivAt (fun w => Real.exp (-w * t)) (-t * Real.exp (-z * t)) z := by
            convert ((hasDerivAt_id z).neg.mul_const t).exp using 1
            · ext w; simp [neg_mul]
            · simp [neg_mul]; ring
          rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hz.1])) ht.le)
        (convex_Icc a b) hz₂ hz₁
      simpa [Real.norm_eq_abs] using hmv
    calc |∫ t in Ioi (0 : ℝ), (t ^ k * Real.exp (-z₁ * t) *
            contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t -
            t ^ k * Real.exp (-z₂ * t) *
            contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t)|
        ≤ ∫ t in Ioi (0 : ℝ), |t ^ k * Real.exp (-z₁ * t) *
            contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t -
            t ^ k * Real.exp (-z₂ * t) *
            contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioi (0 : ℝ), |z₁ - z₂| * (t ^ (k + 1) * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t)) := by
          refine setIntegral_mono_on ((hint_z z₁ hz₁).sub (hint_z z₂ hz₂)).norm
            ((hdom_int (k + 1)).const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht' : 0 < t := ht
          have hfac : t ^ k * Real.exp (-z₁ * t) * contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t -
              t ^ k * Real.exp (-z₂ * t) * contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t =
              t ^ k * (Real.exp (-z₁ * t) - Real.exp (-z₂ * t)) *
              contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t := by ring
          rw [hfac, abs_mul, abs_mul, abs_pow, abs_of_pos ht']
          calc t ^ k * |Real.exp (-z₁ * t) - Real.exp (-z₂ * t)| *
                |contactIntegrand (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q) t|
              ≤ t ^ k * (t * Real.exp (-a * t) * |z₁ - z₂|) * (|Real.log t| + C₀ + C₁ * t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hexp_lip t ht') (pow_nonneg ht'.le k))
                  (hUQ t ht') (abs_nonneg _) (by positivity)
            _ = |z₁ - z₂| * (t ^ (k + 1) * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t)) := by
                rw [pow_succ]; ring
      _ = |z₁ - z₂| * ∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-a * t) * (|Real.log t| + C₀ + C₁ * t) :=
          integral_const_mul _ _
      _ ≤ K * |z₁ - z₂| := by dsimp [K]; nlinarith [abs_nonneg (z₁ - z₂)]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) * (3 * K / ε))
  let N1 := N + 1
  let grid : Fin (N1 + 1) → ℝ := fun j => a + (b - a) * (j.1 : ℝ) / (N1 : ℝ)
  have hgrid_mem : ∀ j : Fin (N1 + 1), grid j ∈ Icc a b := fun j => by
    dsimp [grid]
    have hj_le : (j.1 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by positivity
    constructor
    · have : 0 ≤ (b - a) * (j.1 : ℝ) / (N1 : ℝ) := by positivity
      linarith
    · have : (b - a) * (j.1 : ℝ) / (N1 : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hN1_pos]; nlinarith
      linarith
  have hgrid_ev : ∀ᶠ Q in 𝓝 P₀, ∀ j : Fin (N1 + 1),
      |(if hQ : 0 < Q then
          iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j)
        else 0) -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j)| < ε / 3 := by
    rw [eventually_all]
    intro j
    have h := (Metric.tendsto_nhds.mp (hpt_tend (grid j) (hgrid_mem j))) (ε / 3) (by positivity)
    filter_upwards [h] with Q hQ; simpa [Real.dist_eq] using hQ
  have hLip0 : ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z₁ -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z₂| ≤
        K * |z₁ - z₂| := by
    obtain ⟨_, h0⟩ := hLip.self_of_nhds
    exact h0
  filter_upwards [hLip, hgrid_ev] with Q ⟨hQ, hLipQ⟩ hgridQ
  refine ⟨hQ, fun z hz => ?_⟩
  have hj_ex : ∃ j : Fin (N1 + 1), |z - grid j| < ε / (3 * K) := by
    by_cases hab_eq : a = b
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
      have hz_eq : z = a := le_antisymm (hab_eq ▸ hz.2) hz.1
      rw [hz_eq]; simp [grid, hab_eq]; positivity
    · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
      let idx := min N1 (Nat.floor ((z - a) / (b - a) * (N1 : ℝ)))
      refine ⟨⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
      have hratio_nn : 0 ≤ (z - a) / (b - a) * (N1 : ℝ) := by
        have : 0 ≤ z - a := sub_nonneg.mpr hz.1
        have : 0 < b - a := sub_pos.mpr hab_lt
        positivity
      have hratio_le : (z - a) / (b - a) * (N1 : ℝ) ≤ (N1 : ℝ) := by
        have h1 : (z - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab_lt)).mpr (by linarith [hz.2])
        nlinarith
      have hidx_eq : idx = Nat.floor ((z - a) / (b - a) * (N1 : ℝ)) :=
        min_eq_right (Nat.floor_le_of_le hratio_le)
      have hfl_le : (idx : ℝ) ≤ (z - a) / (b - a) * (N1 : ℝ) := by
        rw [hidx_eq]; exact Nat.floor_le hratio_nn
      have hfl_gt : (z - a) / (b - a) * (N1 : ℝ) < (idx : ℝ) + 1 := by
        rw [hidx_eq]; exact Nat.lt_floor_add_one _
      have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by positivity
      have hdiff_nn : 0 ≤ z - grid ⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
        dsimp [grid]
        have h1 : (b - a) * (idx : ℝ) / (N1 : ℝ) ≤ z - a := by
          rw [div_le_iff₀ hN1_pos]
          have hmul := mul_le_mul_of_nonneg_left hfl_le (sub_pos.mpr hab_lt).le
          have hrhs : (b - a) * ((z - a) / (b - a) * (N1 : ℝ)) = (z - a) * (N1 : ℝ) := by
            field_simp [(sub_pos.mpr hab_lt).ne']
          linarith
        linarith
      have hdiff_lt : z - grid ⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩ < (b - a) / (N1 : ℝ) := by
        dsimp [grid]
        have h1 : z - a < (b - a) * ((idx : ℝ) + 1) / (N1 : ℝ) := by
          rw [lt_div_iff₀ hN1_pos]
          have hmul := mul_lt_mul_of_pos_left hfl_gt (sub_pos.mpr hab_lt)
          have hlhs : (b - a) * ((z - a) / (b - a) * (N1 : ℝ)) = (z - a) * (N1 : ℝ) := by
            field_simp [(sub_pos.mpr hab_lt).ne']
          linarith
        have h2 : (b - a) * ((idx : ℝ) + 1) / (N1 : ℝ) - (b - a) * (idx : ℝ) / (N1 : ℝ) = (b - a) / (N1 : ℝ) := by ring
        linarith
      rw [abs_of_nonneg hdiff_nn]
      have hstep : (b - a) / (N1 : ℝ) < ε / (3 * K) := by
        rw [div_lt_div_iff₀ hN1_pos (by positivity)]
        have hN1_gt : (b - a) * (3 * K / ε) < (N1 : ℝ) := by
          have : (N : ℝ) < (N1 : ℝ) := by exact_mod_cast Nat.lt_succ_self N
          linarith
        have hmul := mul_lt_mul_of_pos_right hN1_gt hε
        have hlhs : (b - a) * (3 * K / ε) * ε = (b - a) * (3 * K) := by field_simp [hε.ne']
        linarith
      exact lt_trans hdiff_lt hstep
  obtain ⟨j, hj⟩ := hj_ex
  have h1 := hLipQ z hz (grid j) (hgrid_mem j)
  have h2 := hgridQ j; rw [dif_pos hQ] at h2
  have h3 := hLip0 (grid j) (hgrid_mem j) z hz
  rw [abs_sub_comm (grid j) z] at h3
  have hK_eps : K * |z - grid j| < ε / 3 := by
    have := mul_lt_mul_of_pos_left hj hK_pos
    have : K * (ε / (3 * K)) = ε / 3 := by field_simp [hK_pos.ne']
    linarith
  have htri : |iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
      iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z| ≤
      |iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
       iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j)| +
      |iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j) -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j)| +
      |iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j) -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z| := by
    have ha := abs_add_le
      ((iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
        iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j)) +
       (iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j) -
        iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j)))
      (iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j) -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z)
    have hb := abs_add_le
      (iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
       iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j))
      (iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j) -
       iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j))
    have hEq : iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
        iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z =
        ((iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) z -
          iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j)) +
         (iteratedDeriv k (contactLaplace (optCoeffs opt hQ) (opt.law Q hQ).r (deriv rayleighCapacity Q)) (grid j) -
          iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j))) +
        (iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) (grid j) -
         iteratedDeriv k (contactLaplace (optCoeffs opt hP₀) (opt.law P₀ hP₀).r lam₀) z) := by ring
    rw [hEq]; linarith
  linarith

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
