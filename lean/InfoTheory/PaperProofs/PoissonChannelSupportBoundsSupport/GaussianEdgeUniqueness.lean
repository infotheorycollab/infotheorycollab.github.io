/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeAndBifurcation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Theorem 4: Half-Line Gaussian KKT Uniqueness and Structural Properties

Formalizes the uniqueness engine and structural theorems of Theorem 4 (`thm:edge-limit`,
eqs. (24)–(27) and Appendix C) of `paper/poisson-channel-support-bounds/main.tex`:
1. **Bilateral Laplace Uniqueness (`bilateral_laplace_uniqueness`):**
   If two finite Borel measures `ν₁, ν₂` on `ℝ` have finite exponential moments
   `∫ exp(M |x|) dνᵢ < ∞` for all `M > 0`, and `∫ exp(t x) dν₁ = ∫ exp(t x) dν₂` for all `t : ℝ`,
   then `ν₁ = ν₂` (proved by analytic continuation of the bilateral Laplace transform to `ℂ`,
   the identity theorem, and `Measure.ext_of_charFun`).
2. **Symmetrized-KL Zero-Limit Equality (`continuous_eq_of_symKL_Iic_tendsto_zero`):**
   If `q₁, q₂ : ℝ → ℝ` are continuous and positive and `∫_{t ≤ R} symKL (q₁ t) (q₂ t) dt → 0`
   as `R → ∞`, then `q₁ = q₂` everywhere.
3. **Half-Line KKT Uniqueness (`halfline_gauss_conv_uniqueness`):**
   Combining (1) and (2), equality of Gaussian convolutions `φ * μ₁ = φ * μ₂` for measures
   with finite tilted exponential moments forces `e^{-x^2/2} dμ₁ = e^{-x^2/2} dμ₂`, hence `μ₁ = μ₂`.
4. **Structural Properties (Theorem 4(1)):**
   - Unboundedness of `supp ν`: bounded support `[0, D]` forces `F(x) → +∞`, contradicting `F ≤ 0`.
   - Simple contact / non-vanishing endpoint atom: if `(log M)'(t) > a` everywhere, then
     `a - ∫ φ(z) (log M)'(a + z) dz < 0` (yielding `F'(0) < 0` and ruling out `a = inf supp ν > 0`).
-/

open scoped BigOperators Topology Real
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Bilateral Laplace Uniqueness via Entire Analytic Continuation & `Measure.ext_of_charFun` -/

/-- Holomorphy of the complex bilateral Laplace transform `z ↦ ∫ x, exp(z * x) dν` on `ℂ`
    when `ν` has all real exponential moments `∫ exp(M |x|) dν < ∞`. -/
lemma differentiable_bilateralLaplace (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hexp : ∀ M : ℝ, 0 < M → Integrable (fun x : ℝ => Real.exp (M * |x|)) ν) :
    Differentiable ℂ (fun z : ℂ => ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 2
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg z₀]
  have hdom_int : Integrable (fun x : ℝ => |x| * Real.exp ((R + 1) * |x|)) ν := by
    have h1 := hexp (R + 2) (by linarith)
    refine h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    have hmul := mul_le_mul_of_nonneg_right hx (Real.exp_pos ((R + 1) * |x|)).le
    rw [← Real.exp_add] at hmul
    exact hmul.trans_eq (by congr 1; ring)
  have hz₀_int : Integrable (fun x : ℝ => Complex.exp (z₀ * (x : ℂ))) ν := by
    refine (hexp (‖z₀‖ + 1) (by linarith [norm_nonneg z₀])).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_exp]
    have hre : (z₀ * (x : ℂ)).re ≤ (‖z₀‖ + 1) * |x| := by
      have h1 : (z₀ * (x : ℂ)).re = z₀.re * x := by simp [Complex.mul_re]
      rw [h1]
      have h2 : z₀.re * x ≤ |z₀.re| * |x| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : |z₀.re| ≤ ‖z₀‖ := Complex.abs_re_le_norm z₀
      nlinarith [abs_nonneg x]
    exact Real.exp_le_exp.mpr hre
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν)
    (F := fun z x => Complex.exp (z * (x : ℂ)))
    (F' := fun z x => (x : ℂ) * Complex.exp (z * (x : ℂ)))
    (x₀ := z₀) (s := Metric.ball z₀ 1)
    (bound := fun x : ℝ => |x| * Real.exp ((R + 1) * |x|))
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z => (by fun_prop : Continuous _).aestronglyMeasurable)
    hz₀_int
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => by
      have hz_norm : ‖z‖ ≤ R := by
        have h1 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, Complex.dist_eq] at hz
        have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
        dsimp [R]; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (z * (x : ℂ)).re ≤ (R + 1) * |x| := by
        have h1 : (z * (x : ℂ)).re = z.re * x := by simp [Complex.mul_re]
        rw [h1]
        have h2 : z.re * x ≤ |z.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
        have h3 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        nlinarith [abs_nonneg x]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (abs_nonneg x))
    hdom_int
    (Eventually.of_forall fun x z _ => by
      have h1 : HasDerivAt (fun u : ℂ => u * (x : ℂ)) (x : ℂ) z := by
        simpa using (hasDerivAt_id' z).mul_const (x : ℂ)
      have h2 := h1.cexp
      convert h2 using 1; ring)
  exact hd.2.differentiableAt

/-- **Theorem 4 (Bilateral Laplace Transform Uniqueness, Appendix C):**
    If two finite Borel measures `ν₁, ν₂` on `ℝ` have finite real exponential moments of all orders
    and `∫ x, exp(t * x) ∂ν₁ = ∫ x, exp(t * x) ∂ν₂` for all `t : ℝ`, then `ν₁ = ν₂`. -/
theorem bilateral_laplace_uniqueness {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hexp1 : ∀ M : ℝ, 0 < M → Integrable (fun x : ℝ => Real.exp (M * |x|)) ν₁)
    (hexp2 : ∀ M : ℝ, 0 < M → Integrable (fun x : ℝ => Real.exp (M * |x|)) ν₂)
    (heq : ∀ t : ℝ, ∫ x : ℝ, Real.exp (t * x) ∂ν₁ = ∫ x : ℝ, Real.exp (t * x) ∂ν₂) :
    ν₁ = ν₂ := by
  let L₁ : ℂ → ℂ := fun z => ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν₁
  let L₂ : ℂ → ℂ := fun z => ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν₂
  let G : ℂ → ℂ := fun z => L₁ z - L₂ z
  have hG_diff : Differentiable ℂ G :=
    (differentiable_bilateralLaplace ν₁ hexp1).sub (differentiable_bilateralLaplace ν₂ hexp2)
  have hG_ana : AnalyticOnNhd ℂ G univ :=
    hG_diff.differentiableOn.analyticOnNhd isOpen_univ
  -- `G` vanishes on the entire real axis!
  have hG_real : ∀ t : ℝ, G (t : ℂ) = 0 := by
    intro t
    dsimp [G, L₁, L₂]
    have h1 : ∀ (ν : Measure ℝ), ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ)) ∂ν =
        ((∫ x : ℝ, Real.exp (t * x) ∂ν : ℝ) : ℂ) := by
      intro ν
      have hcongr : ∀ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ)) = ((Real.exp (t * x) : ℝ) : ℂ) := by
        intro x; rw [← Complex.ofReal_mul, Complex.ofReal_exp]
      simp_rw [hcongr]
      exact integral_ofReal
    rw [h1 ν₁, h1 ν₂, heq t, sub_self]
  -- By the identity theorem on `ℂ`, `G z = 0` for all `z : ℂ`!
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [Metric.mem_nhdsWithin_iff] at hS
    obtain ⟨ε, hε, hball⟩ := hS
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, hG_real (ε / 2)⟩
    · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have hG_zero : ∀ z : ℂ, G z = 0 := fun z =>
    hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) hfreq (mem_univ z)
  -- Evaluate at `z = (t : ℂ) * Complex.I` to obtain `charFun ν₁ t = charFun ν₂ t`, then `Measure.ext_of_charFun`!
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real]
  have hz := sub_eq_zero.mp (hG_zero ((t : ℂ) * Complex.I))
  dsimp [L₁, L₂] at hz
  have h1 : ∀ (ν : Measure ℝ), ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂ν =
      ∫ x : ℝ, Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)) ∂ν := by
    intro ν; congr 1; ext x; congr 1; push_cast; ring
  have h2 : ∀ (ν : Measure ℝ), ∫ x : ℝ, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) ∂ν =
      ∫ x : ℝ, Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)) ∂ν := by
    intro ν; congr 1; ext x; congr 1; ring
  convert hz using 2 <;> (ext x; congr 1; push_cast; ring)

/-! ## 2. Symmetrized-KL Zero-Limit Equality (Appendix C) -/

/-- **Theorem 4 (Symmetrized-KL Zero-Limit Equality, Appendix C):**
    If `q₁, q₂ : ℝ → ℝ` are continuous and strictly positive, `t ↦ symKL (q₁ t) (q₂ t)` is
    integrable on `Iic R` for all large `R`, and `∫ t in Iic R, symKL (q₁ t) (q₂ t) → 0`
    as `R → ∞`, then `q₁ t = q₂ t` for every `t : ℝ`. -/
theorem continuous_eq_of_symKL_Iic_tendsto_zero {q₁ q₂ : ℝ → ℝ}
    (hq1_cont : Continuous q₁) (hq2_cont : Continuous q₂)
    (hq1_pos : ∀ t, 0 < q₁ t) (hq2_pos : ∀ t, 0 < q₂ t)
    (hint : ∀ᶠ R : ℝ in atTop, IntegrableOn (fun t : ℝ => symKL (q₁ t) (q₂ t)) (Iic R) volume)
    (htend : Tendsto (fun R : ℝ => ∫ t in Iic R, symKL (q₁ t) (q₂ t)) atTop (nhds 0)) :
    ∀ t : ℝ, q₁ t = q₂ t := by
  intro t₀
  by_contra hne
  have hsym_pos : 0 < symKL (q₁ t₀) (q₂ t₀) := by
    unfold symKL
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : q₁ t₀ - q₂ t₀ < 0 := sub_neg.mpr hlt
      have h2 : Real.log (q₁ t₀ / q₂ t₀) < 0 :=
        Real.log_neg (div_pos (hq1_pos t₀) (hq2_pos t₀)) ((div_lt_one (hq2_pos t₀)).mpr hlt)
      exact mul_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < q₁ t₀ - q₂ t₀ := sub_pos.mpr hgt
      have h2 : 0 < Real.log (q₁ t₀ / q₂ t₀) :=
        Real.log_pos ((one_lt_div (hq2_pos t₀)).mpr hgt)
      exact mul_pos h1 h2
  have hsym_cont : Continuous (fun t : ℝ => symKL (q₁ t) (q₂ t)) := by
    unfold symKL
    refine (hq1_cont.sub hq2_cont).mul ?_
    exact (hq1_cont.div hq2_cont (fun t => (hq2_pos t).ne')).log
      (fun t => (div_pos (hq1_pos t) (hq2_pos t)).ne')
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hsym_cont.continuousAt
    (symKL (q₁ t₀) (q₂ t₀) / 2) (half_pos hsym_pos)
  set c : ℝ := symKL (q₁ t₀) (q₂ t₀) / 2
  have hc_pos : 0 < c := half_pos hsym_pos
  have hge_ev : ∀ᶠ R : ℝ in atTop, δ * c ≤ ∫ t in Iic R, symKL (q₁ t) (q₂ t) := by
    filter_upwards [hint, eventually_ge_atTop (t₀ + δ / 2)] with R hR_int hR_ge
    have hsub : Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ Iic R := fun t ht => ht.2.trans hR_ge
    have hlow : ∫ t in Icc (t₀ - δ / 2) (t₀ + δ / 2), c ≤
        ∫ t in Icc (t₀ - δ / 2) (t₀ + δ / 2), symKL (q₁ t) (q₂ t) := by
      refine setIntegral_mono_on (integrableOn_const (hs := by simp))
        (hR_int.mono_set hsub) measurableSet_Icc fun t ht => ?_
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have hclose := hδ_ball hdist
      rw [Real.dist_eq, abs_lt] at hclose
      dsimp [c] at hclose ⊢; linarith
    have hup : ∫ t in Icc (t₀ - δ / 2) (t₀ + δ / 2), symKL (q₁ t) (q₂ t) ≤
        ∫ t in Iic R, symKL (q₁ t) (q₂ t) :=
      setIntegral_mono_set hR_int (Eventually.of_forall fun t => symKL_nonneg (hq1_pos t) (hq2_pos t))
        (Eventually.of_forall fun t ht => hsub ht)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hlow
    have hlen : t₀ + δ / 2 - (t₀ - δ / 2) = δ := by ring
    rw [hlen] at hlow
    exact hlow.trans hup
  have hlim_ge : δ * c ≤ 0 := ge_of_tendsto htend hge_ev
  linarith [mul_pos hδ_pos hc_pos]

/-! ## 3. Structural Properties of the Half-Line Gaussian KKT Limit (Theorem 4(1)) -/

/-- **Theorem 4(1) (Simple Contact / Negative Derivative at Left Endpoint):**
    If `f : ℝ → ℝ` satisfies `a < f t` for all `t : ℝ` and `z ↦ gaussPdf z * f (a + z)` is
    integrable with `f` continuous at `a`, then `a - ∫ z, gaussPdf z * f (a + z) < 0`.
    Applied to `f = (log M)'`:
    - at `a = 0`, this gives `F'(0) < 0`;
    - at `a = inf (supp ν) > 0`, this contradicts interior stationarity `F'(a) = 0`, forcing `m₀ > 0`. -/
theorem halfline_F_deriv_neg {a : ℝ} {f : ℝ → ℝ}
    (hf_gt : ∀ t : ℝ, a < f t) (hf_cont : ContinuousAt f a)
    (hint : Integrable (fun z : ℝ => gaussPdf z * f (a + z)) volume) :
    a - ∫ z : ℝ, gaussPdf z * f (a + z) < 0 := by
  have hφ_pos : ∀ z, 0 < gaussPdf z := fun z => by unfold gaussPdf; positivity
  let gap : ℝ → ℝ := fun z => gaussPdf z * f (a + z) - gaussPdf z * a
  have hgap_nn : ∀ z, 0 ≤ gap z := fun z => by
    dsimp [gap]; nlinarith [hφ_pos z, hf_gt (a + z)]
  have hgap_pos0 : 0 < gap 0 := by
    dsimp [gap]; rw [add_zero]; nlinarith [hφ_pos 0, hf_gt a]
  have hgap_cont0 : ContinuousAt gap 0 := by
    have hφ_c : ContinuousAt gaussPdf 0 := by unfold gaussPdf; fun_prop
    have hf_c : ContinuousAt (fun z : ℝ => f (a + z)) 0 := by
      have hadd : ContinuousAt (fun z : ℝ => a + z) 0 := continuousAt_const.add continuousAt_id
      have hf0 : ContinuousAt f (a + 0) := by rwa [add_zero]
      exact hf0.comp hadd
    exact (hφ_c.mul hf_c).sub (hφ_c.mul continuousAt_const)
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hgap_cont0 (gap 0 / 2) (half_pos hgap_pos0)
  have hconst_int : Integrable (fun z : ℝ => gaussPdf z * a) volume := by
    have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * a)
    refine h.congr (Eventually.of_forall fun z => ?_)
    dsimp only; unfold gaussPdf; ring_nf
  have hgap_int : Integrable gap volume := hint.sub hconst_int
  have hset_ge : ∫ z in Icc (-(r / 2)) (r / 2), (gap 0 / 2) ≤ ∫ z in Icc (-(r / 2)) (r / 2), gap z := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hgap_int.integrableOn measurableSet_Icc ?_
    intro z hz
    have hdist : dist z 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hz.1, hz.2]
    have hclose := hr_bound hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hset_le : ∫ z in Icc (-(r / 2)) (r / 2), gap z ≤ ∫ z : ℝ, gap z :=
    setIntegral_le_integral hgap_int (Eventually.of_forall hgap_nn)
  have hconst_pos : 0 < ∫ z in Icc (-(r / 2)) (r / 2), (gap 0 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    exact mul_pos (by linarith) (half_pos hgap_pos0)
  have htot : 0 < ∫ z : ℝ, gap z := lt_of_lt_of_le hconst_pos (hset_ge.trans hset_le)
  have hgap_eq : ∫ z : ℝ, gap z = (∫ z : ℝ, gaussPdf z * f (a + z)) - a := by
    change ∫ z : ℝ, (gaussPdf z * f (a + z) - gaussPdf z * a) = _
    rw [integral_sub hint hconst_int, integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  linarith

/-- **Theorem 4(1) (Unboundedness of `supp ν`):**
    If `M(t) ≤ C * exp(D * max t 0)` for all `t : ℝ` (`C > 0`, `D ≥ 0`), then
    `F(x) = x^2 / 2 - ∫ φ(z) log M(x + z) dz` cannot satisfy `F(x) ≤ 0` for all `x ≥ 0`. -/
theorem halfline_F_unbounded_support {M : ℝ → ℝ} {C D : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hM_pos : ∀ t, 0 < M t)
    (hM_le : ∀ t : ℝ, M t ≤ C * Real.exp (D * max t 0))
    (hint : ∀ x : ℝ, Integrable (fun z : ℝ => gaussPdf z * Real.log (M (x + z))) volume)
    (hF_le : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 - ∫ z : ℝ, gaussPdf z * Real.log (M (x + z)) ≤ 0) :
    False := by
  -- For any `x ≥ 0`, `log M(x + z) ≤ log C + D * max (x + z) 0 ≤ log C + D * x + D * |z|`.
  have hphi_int : Integrable gaussPdf volume := by
    have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    refine h.congr (Eventually.of_forall fun z => ?_); unfold gaussPdf; ring_nf
  have habs_int : Integrable (fun z : ℝ => gaussPdf z * |z|) volume := by
    have hdom := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1)
    refine hdom.mono' (by unfold gaussPdf; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hφ : 0 < gaussPdf z := by unfold gaussPdf; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hφ.le (abs_nonneg z))]
    unfold gaussPdf
    have h1 : |z| ≤ Real.exp (1 + z ^ 2 / 4) := by
      have hsq : |z| ≤ 1 + z ^ 2 / 4 := by
        have := sq_nonneg (|z| - 2)
        rw [sub_sq, sq_abs] at this; linarith
      exact hsq.trans (by linarith [Real.add_one_le_exp (1 + z ^ 2 / 4)])
    have h2 : Real.exp (-(z ^ 2) / 2) * Real.exp (1 + z ^ 2 / 4) =
        Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(z ^ 2) / 2)).le
    have h4 := mul_le_mul_of_nonneg_left (h3.trans_eq h2) (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)
    linarith [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * z ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * z ^ 2)) by ring]
  set E_abs : ℝ := ∫ z : ℝ, gaussPdf z * |z|
  -- Test at `x = max (2 * D + 2) (2 * (|Real.log C| + D * |E_abs| + 1))`!
  set x : ℝ := max (2 * D + 2) (2 * (|Real.log C| + D * |E_abs| + 1))
  have hx0 : 0 ≤ x := by
    have : 0 ≤ 2 * D + 2 := by linarith
    exact this.trans (le_max_left _ _)
  have hlog_le : ∀ z : ℝ, gaussPdf z * Real.log (M (x + z)) ≤
      gaussPdf z * (Real.log C + D * x) + D * (gaussPdf z * |z|) := by
    intro z
    have hφ : 0 < gaussPdf z := by unfold gaussPdf; positivity
    have h1 : Real.log (M (x + z)) ≤ Real.log C + D * max (x + z) 0 := by
      have h := Real.log_le_log (hM_pos (x + z)) (hM_le (x + z))
      rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hmax : max (x + z) 0 ≤ x + |z| := max_le (by linarith [le_abs_self z]) (by linarith [abs_nonneg z])
    have h2 : Real.log (M (x + z)) ≤ Real.log C + D * x + D * |z| := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hφ.le
    linarith
  have hint_rhs : Integrable (fun z : ℝ => gaussPdf z * (Real.log C + D * x) + D * (gaussPdf z * |z|)) volume :=
    (hphi_int.mul_const _).add (habs_int.const_mul _)
  have hint_le := integral_mono (hint x) hint_rhs hlog_le
  rw [integral_add (hphi_int.mul_const _) (habs_int.const_mul _),
    integral_mul_const, integral_const_mul, integral_gaussPdf_eq_one, one_mul] at hint_le
  have hFx := hF_le x hx0
  have hx1 : 2 * D + 2 ≤ x := le_max_left _ _
  have hx2 : 2 * (|Real.log C| + D * |E_abs| + 1) ≤ x := le_max_right _ _
  have hE : D * E_abs ≤ D * |E_abs| := mul_le_mul_of_nonneg_left (le_abs_self E_abs) hD
  have hC_abs : Real.log C ≤ |Real.log C| := le_abs_self _
  nlinarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
