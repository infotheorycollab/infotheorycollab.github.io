import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Sharpness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Functionals, Chebyshev Association, and Lemma 1 (`lem:basic`)

Defines the real-line functionals for `f : Density 1` (`pdf1`, `giniMean`,
`collisionFunc`, `supPdf`, `entropyScale`, `cdf`, `tailFunc`), proves Chebyshev's
association inequality on probability measures, and establishes the core properties
of 1D log-concave densities (Lemma 1 of `reverse-epi-log-concave-sharp-constant`):
- Convexity of support, continuity on interior, exponential tails, boundedness,
  square-integrability, finite first moment, and finite differential entropy.
- Density-quantile concavity, quantile integral formulas, tent-function bounds
  `e⁻¹ ≤ s_Z M_Z ≤ 1`, and Jensen's bound `s_Z T_Z ≥ 2/e`.
-/

open scoped BigOperators NNReal Real Topology
open InfoTheory MeasureTheory Set Real Filter

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### 1D Density Functionals -/

/-- The 1D coordinate density `x ↦ f.pdf (fun _ => x)`. -/
noncomputable def pdf1 (f : Density 1) (x : ℝ) : ℝ :=
  f.pdf (fun _ => x)

lemma pdf1_nonneg (f : Density 1) (x : ℝ) : 0 ≤ pdf1 f x :=
  f.nonneg (fun _ => x)

lemma pdf1_integrable (f : Density 1) : Integrable (pdf1 f) volume :=
  (Bridge.integrable_fin1_iff (pdf1 f)).mp (by
    have heq : (fun x : Fin 1 → ℝ => pdf1 f (x 0)) = f.pdf := by
      funext x; unfold pdf1; congr 1; funext i; rw [Fin.eq_zero i]
    rw [heq]; exact f.integrable)

lemma pdf1_integral_one (f : Density 1) : ∫ x : ℝ, pdf1 f x = 1 := by
  have heq : (fun x : Fin 1 → ℝ => pdf1 f (x 0)) = f.pdf := by
    funext x; unfold pdf1; congr 1; funext i; rw [Fin.eq_zero i]
  rw [← Bridge.integral_fin1_eq (pdf1 f), heq]
  exact f.integral_one

lemma pdf1_ae_meas (f : Density 1) : AEStronglyMeasurable (pdf1 f) volume :=
  (pdf1_integrable f).aestronglyMeasurable

lemma diffEntropy_eq_integral_pdf1 (f : Density 1) :
    diffEntropy f = ∫ x : ℝ, (if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)) := by
  unfold diffEntropy
  have heq : (fun x : Fin 1 → ℝ =>
      if f.pdf x ≤ 0 then 0 else -f.pdf x * Real.log (f.pdf x)) =
      (fun x : Fin 1 → ℝ =>
      if pdf1 f (x 0) ≤ 0 then 0 else -pdf1 f (x 0) * Real.log (pdf1 f (x 0))) := by
    funext x
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.eq_zero i).symm
    simp only [pdf1, hx]
  rw [heq]
  exact Bridge.integral_fin1_eq (fun t => if pdf1 f t ≤ 0 then 0 else -pdf1 f t * Real.log (pdf1 f t))

/-- Entropy scale `s_Z = exp(h(Z) - 1)`. -/
noncomputable def entropyScale (f : Density 1) : ℝ :=
  Real.exp (diffEntropy f - 1)

lemma entropyScale_pos (f : Density 1) : 0 < entropyScale f :=
  Real.exp_pos _

/-- Gini mean difference `G_Z = E|Z - Z'| = ∫∫ |x - y| f(x) f(y) dx dy`. -/
noncomputable def giniMean (f : Density 1) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, |x - y| * pdf1 f x * pdf1 f y

/-- Collision functional `T_Z = 2 ∫ f(x)^2 dx`. -/
noncomputable def collisionFunc (f : Density 1) : ℝ :=
  2 * ∫ x : ℝ, (pdf1 f x) ^ 2

/-- Supremum of `f` on its positive support `M_Z = sup_{f > 0} f`. -/
noncomputable def supPdf (f : Density 1) : ℝ :=
  sSup (pdf1 f '' {x : ℝ | 0 < pdf1 f x})

/-- Cumulative distribution function `F(t) = ∫_{-∞}^t f(x) dx`. -/
noncomputable def cdf (f : Density 1) (t : ℝ) : ℝ :=
  ∫ x in Iic t, pdf1 f x

/-- Survival / tail function `F̄(t) = ∫_t^∞ f(x) dx`. -/
noncomputable def tailFunc (f : Density 1) (t : ℝ) : ℝ :=
  ∫ x in Ioi t, pdf1 f x

/-- Entropy power ratio `ρ(X, Y) = N(X + Y) / (N(X) + N(Y))`. -/
noncomputable def epiRatio (f g : Density 1) : ℝ :=
  entropyPower (Bridge.convDensity f g) / (entropyPower f + entropyPower g)

lemma epiRatio_eq_scale (f g : Density 1) :
    epiRatio f g = (entropyScale (Bridge.convDensity f g)) ^ 2 /
      ((entropyScale f) ^ 2 + (entropyScale g) ^ 2) := by
  unfold epiRatio entropyPower entropyScale
  simp only [Nat.cast_one, div_one]
  have hpi : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  rw [← mul_add, mul_div_mul_left _ _ (div_pos one_pos hpi).ne']
  have hsq (h : ℝ) : Real.exp (2 * h) = Real.exp 2 * (Real.exp (h - 1)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hsq (diffEntropy (Bridge.convDensity f g)), hsq (diffEntropy f), hsq (diffEntropy g),
    ← mul_add, mul_div_mul_left _ _ (Real.exp_pos 2).ne']

/-! ### Chebyshev's Association Inequality -/

/-- **Chebyshev's Association Inequality (same monotonicity):**
for any probability measure `μ` on `ℝ` and `φ, ψ ∈ L¹(μ)` with `φ * ψ ∈ L¹(μ)`,
if `φ` and `ψ` are both monotone (or both antitone) on `Set.univ`, then
`(∫ φ ∂μ) * (∫ ψ ∂μ) ≤ ∫ (φ * ψ) ∂μ`. -/
theorem chebyshev_assoc_same {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hφψ : Integrable (fun t => φ t * ψ t) μ)
    (hmono : ∀ s t : ℝ, 0 ≤ (φ s - φ t) * (ψ s - ψ t)) :
    (∫ t, φ t ∂μ) * (∫ t, ψ t ∂μ) ≤ ∫ t, φ t * ψ t ∂μ := by
  have hint_l : Integrable (fun p : ℝ × ℝ => φ p.1 * ψ p.1) (μ.prod μ) :=
    hφψ.comp_fst μ
  have hint_r : Integrable (fun p : ℝ × ℝ => φ p.2 * ψ p.2) (μ.prod μ) :=
    hφψ.comp_snd μ
  have hint_12 : Integrable (fun p : ℝ × ℝ => φ p.1 * ψ p.2) (μ.prod μ) :=
    hφ.mul_prod hψ
  have hint_21 : Integrable (fun p : ℝ × ℝ => φ p.2 * ψ p.1) (μ.prod μ) :=
    (hψ.mul_prod hφ).congr (Filter.Eventually.of_forall fun p => mul_comm _ _)
  have hint_diff : Integrable (fun p : ℝ × ℝ => (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) (μ.prod μ) := by
    have heq : (fun p : ℝ × ℝ => (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) =
        (fun p : ℝ × ℝ => φ p.1 * ψ p.1 + φ p.2 * ψ p.2 - φ p.1 * ψ p.2 - φ p.2 * ψ p.1) := by
      funext p; ring
    rw [heq]
    exact ((hint_l.add hint_r).sub hint_12).sub hint_21
  have hnn : 0 ≤ ∫ p : ℝ × ℝ, (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) ∂(μ.prod μ) :=
    integral_nonneg fun p => hmono p.1 p.2
  have hexp : ∫ p : ℝ × ℝ, (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) ∂(μ.prod μ) =
      2 * (∫ t, φ t * ψ t ∂μ) - 2 * ((∫ t, φ t ∂μ) * (∫ t, ψ t ∂μ)) := by
    have heq : (fun p : ℝ × ℝ => (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) =
        (fun p : ℝ × ℝ => (φ p.1 * ψ p.1 + φ p.2 * ψ p.2) - (φ p.1 * ψ p.2 + φ p.2 * ψ p.1)) := by
      funext p; ring
    have hint_sum1 : Integrable (fun p : ℝ × ℝ => φ p.1 * ψ p.1 + φ p.2 * ψ p.2) (μ.prod μ) :=
      hint_l.add hint_r
    have hint_sum2 : Integrable (fun p : ℝ × ℝ => φ p.1 * ψ p.2 + φ p.2 * ψ p.1) (μ.prod μ) :=
      hint_12.add hint_21
    rw [heq, integral_sub hint_sum1 hint_sum2,
      integral_add hint_l hint_r, integral_add hint_12 hint_21]
    have h1 : ∫ p : ℝ × ℝ, φ p.1 * ψ p.1 ∂(μ.prod μ) = ∫ t, φ t * ψ t ∂μ := by
      rw [MeasureTheory.integral_prod (f := fun p : ℝ × ℝ => φ p.1 * ψ p.1) hint_l]
      simp [integral_const]
    have h2 : ∫ p : ℝ × ℝ, φ p.2 * ψ p.2 ∂(μ.prod μ) = ∫ t, φ t * ψ t ∂μ := by
      rw [MeasureTheory.integral_prod (f := fun p : ℝ × ℝ => φ p.2 * ψ p.2) hint_r]
      simp [integral_const]
    have h3 : ∫ p : ℝ × ℝ, φ p.1 * ψ p.2 ∂(μ.prod μ) = (∫ t, φ t ∂μ) * (∫ t, ψ t ∂μ) :=
      integral_prod_mul φ ψ
    have h4 : ∫ p : ℝ × ℝ, φ p.2 * ψ p.1 ∂(μ.prod μ) = (∫ t, φ t ∂μ) * (∫ t, ψ t ∂μ) := by
      have : (fun p : ℝ × ℝ => φ p.2 * ψ p.1) = (fun p : ℝ × ℝ => ψ p.1 * φ p.2) := by
        funext p; ring
      rw [this, integral_prod_mul ψ φ, mul_comm]
    rw [h1, h2, h3, h4]; ring
  linarith

/-- **Chebyshev's Association Inequality (opposite monotonicity):**
if `φ` and `ψ` have opposite monotonicity (`(φ s - φ t) * (ψ s - ψ t) ≤ 0`), then
`∫ (φ * ψ) ∂μ ≤ (∫ φ ∂μ) * (∫ ψ ∂μ)`. -/
theorem chebyshev_assoc_opp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hφψ : Integrable (fun t => φ t * ψ t) μ)
    (hopp : ∀ s t : ℝ, (φ s - φ t) * (ψ s - ψ t) ≤ 0) :
    ∫ t, φ t * ψ t ∂μ ≤ (∫ t, φ t ∂μ) * (∫ t, ψ t ∂μ) := by
  have h := chebyshev_assoc_same hφ hψ.neg (by simpa [mul_neg] using hφψ.neg) (fun s t => by
    simp only [Pi.neg_apply]; linarith [hopp s t])
  have h1 : (∫ t, (-ψ) t ∂μ) = -(∫ t, ψ t ∂μ) := integral_neg ψ
  have h2 : (∫ t, φ t * (-ψ) t ∂μ) = -(∫ t, φ t * ψ t ∂μ) := by
    simp_rw [Pi.neg_apply, mul_neg]; exact integral_neg _
  rw [h1, h2] at h
  linarith

/-! ### Lemma 1(i): Support, Continuity, Exponential Tails, Boundedness, Finite Entropy -/

lemma logConcave_support_convex {f : Density 1} (hlc : LogConcaveLineDensity f) :
    Convex ℝ {x : ℝ | 0 < pdf1 f x} :=
  hlc.1

lemma logConcave_support_nonempty {f : Density 1} :
    {x : ℝ | 0 < pdf1 f x}.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ x : ℝ, pdf1 f x = 0 := fun x => by
    have hx : ¬ 0 < pdf1 f x := by
      intro h; exact Set.eq_empty_iff_forall_notMem.mp hemp x h
    linarith [pdf1_nonneg f x]
  have hint : ∫ x : ℝ, pdf1 f x = 0 := by simp [h0]
  linarith [pdf1_integral_one f]

/-- Secant slope inequality for a concave function on a subset of `ℝ`. -/
private lemma concave_secant_le {S : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ S g)
    {a b c : ℝ} (ha : a ∈ S) (_hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    (g c - g b) / (c - b) ≤ (g b - g a) / (b - a) := by
  have hac : 0 < c - a := by linarith
  have h1 : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) hac.le
  have h2 : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) hac.le
  have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp [hac.ne']; ring
  have hcomb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]; field_simp [hac.ne']; ring
  have hineq := hg.2 ha hc h1 h2 hsum
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  rw [div_le_div_iff₀ (by linarith : 0 < c - b) (by linarith : 0 < b - a)]
  have hmul := mul_le_mul_of_nonneg_left hineq hac.le
  have hl : (c - a) * ((c - b) / (c - a) * g a + (b - a) / (c - a) * g c) =
      (c - b) * g a + (b - a) * g c := by field_simp [hac.ne']
  linarith

/-- If `f` is log-concave on `ℝ`, then `f` is continuous on the interior of its support. -/
lemma logConcave_continuousOn_interior {f : Density 1} (hlc : LogConcaveLineDensity f) :
    ContinuousOn (pdf1 f) (interior {x : ℝ | 0 < pdf1 f x}) := by
  have hlc' : ConcaveOn ℝ {x : ℝ | 0 < pdf1 f x} (fun x => Real.log (pdf1 f x)) := hlc
  have hcont_log : ContinuousOn (fun x => Real.log (pdf1 f x)) (interior {x : ℝ | 0 < pdf1 f x}) := by
    have hconv : ConvexOn ℝ {x : ℝ | 0 < pdf1 f x} (fun x => -Real.log (pdf1 f x)) := hlc'.neg
    exact (hconv.continuousOn_interior.neg).congr fun x _ => (neg_neg _).symm
  have hcont_exp : ContinuousOn (fun x => Real.exp (Real.log (pdf1 f x))) (interior {x : ℝ | 0 < pdf1 f x}) :=
    Real.continuous_exp.comp_continuousOn hcont_log
  refine hcont_exp.congr fun x hx => ?_
  exact (Real.exp_log (interior_subset hx)).symm

/-- Positive support of a log-concave density has nonempty interior (since `∫ f = 1`). -/
lemma logConcave_support_interior_nonempty {f : Density 1} (hlc : LogConcaveLineDensity f) :
    (interior {x : ℝ | 0 < pdf1 f x}).Nonempty := by
  set S := {x : ℝ | 0 < pdf1 f x}
  have hconv : Convex ℝ S := hlc.1
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  -- A convex subset of `ℝ` with empty interior is subsingleton, hence has measure 0:
  have hsub : S.Subsingleton := by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hsub_Ioo : Ioo a b ⊆ S := fun x hx => by
        have hmem : x ∈ segment ℝ a b := by
          rw [segment_eq_Icc hab.le]; exact ⟨hx.1.le, hx.2.le⟩
        exact hconv.segment_subset ha hb hmem
      have hmid : (a + b) / 2 ∈ interior S :=
        interior_mono hsub_Ioo (by rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩)
      exact Set.eq_empty_iff_forall_notMem.mp hemp _ hmid
    · have hsub_Ioo : Ioo b a ⊆ S := fun x hx => by
        have hmem : x ∈ segment ℝ b a := by
          rw [segment_eq_Icc hba.le]; exact ⟨hx.1.le, hx.2.le⟩
        exact hconv.segment_subset hb ha hmem
      have hmid : (a + b) / 2 ∈ interior S :=
        interior_mono hsub_Ioo (by rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩)
      exact Set.eq_empty_iff_forall_notMem.mp hemp _ hmid
  have hvol0 : volume S = 0 := hsub.countable.measure_zero volume
  have hae0 : pdf1 f =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hvol0
    change 0 < pdf1 f x
    exact lt_of_le_of_ne (pdf1_nonneg f x) (Ne.symm hx)
  have hint : ∫ x : ℝ, pdf1 f x = 0 := by rw [integral_congr_ae hae0]; simp
  linarith [pdf1_integral_one f]

/-- Exponential right-tail decay for a log-concave density:
there exist `κ > 0` and `C > 0` such that `f(x) ≤ C * exp(-κ * x)` for all `x ≥ 0`. -/
lemma logConcave_right_exp_bound {f : Density 1} (hlc : LogConcaveLineDensity f) :
    ∃ (κ C : ℝ), 0 < κ ∧ 0 < C ∧ ∀ x : ℝ, 0 ≤ x → pdf1 f x ≤ C * Real.exp (-κ * x) := by
  set S := {x : ℝ | 0 < pdf1 f x}
  have hlc' : ConcaveOn ℝ S (fun x => Real.log (pdf1 f x)) := hlc
  -- Case 1: `S` is bounded above by some `R ≥ 0`:
  by_cases hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ S, x ≤ R
  · obtain ⟨R, hR0, hR⟩ := hbdd
    -- Also `f` is bounded on `[0, R]`? Even better: take any `y₀ ∈ interior S`!
    -- Wait: on any `[0, R]`, `f` is bounded above by a supporting line of `log f` at `y₀ ∈ interior S`!
    obtain ⟨y₀, hy₀⟩ := logConcave_support_interior_nonempty hlc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
    have hy0_mem : y₀ ∈ S := interior_subset hy₀
    have hyL_mem : y₀ - ε / 2 ∈ S := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, show y₀ - ε / 2 - y₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith))
    have hyR_mem : y₀ + ε / 2 ∈ S := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, show y₀ + ε / 2 - y₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]; linarith))
    -- Concave function `g = log f` lies below two secant rays from `y₀`, hence bounded above on `S`:
    set mL := (Real.log (pdf1 f y₀) - Real.log (pdf1 f (y₀ - ε / 2))) / (ε / 2)
    set mR := (Real.log (pdf1 f (y₀ + ε / 2)) - Real.log (pdf1 f y₀)) / (ε / 2)
    have hlog_ub : ∀ x ∈ S, Real.log (pdf1 f x) ≤
        max (Real.log (pdf1 f y₀) + mL * (x - y₀)) (Real.log (pdf1 f y₀) + mR * (x - y₀)) := by
      intro x hx
      by_cases hxy : y₀ ≤ x
      · apply le_trans _ (le_max_left _ _)
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · simp
        · have h1 := concave_secant_le hlc' hyL_mem hy0_mem hx (by linarith) hlt
          rw [sub_sub_cancel] at h1
          have hmul := (div_le_iff₀ (by linarith : 0 < x - y₀)).mp h1
          dsimp only [mL]; linarith
      · apply le_trans _ (le_max_right _ _)
        have hlt : x < y₀ := lt_of_not_ge hxy
        have h1 := concave_secant_le hlc' hx hy0_mem hyR_mem hlt (by linarith)
        rw [add_sub_cancel_left] at h1
        have hmul := (le_div_iff₀ (by linarith : 0 < y₀ - x)).mp h1
        dsimp only [mR]; linarith
    -- For `x ∈ [0, R] ∩ S`, `log f(x)` is bounded above by some `M0`:
    set M0 := Real.log (pdf1 f y₀) + max (|mL| * (R + |y₀|)) (|mR| * (R + |y₀|))
    refine ⟨1, Real.exp (M0 + R), zero_lt_one, Real.exp_pos _, fun x hx0 => ?_⟩
    by_cases hxS : x ∈ S
    · have hxR : x ≤ R := hR x hxS
      have habs : |x - y₀| ≤ R + |y₀| := by
        calc |x - y₀| ≤ |x| + |y₀| := abs_sub x y₀
          _ = x + |y₀| := by rw [abs_of_nonneg hx0]
          _ ≤ R + |y₀| := by linarith
      have h1 : Real.log (pdf1 f y₀) + mL * (x - y₀) ≤ M0 := by
        have : mL * (x - y₀) ≤ |mL| * |x - y₀| := by
          rw [← abs_mul]; exact le_abs_self _
        have : |mL| * |x - y₀| ≤ |mL| * (R + |y₀|) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        dsimp only [M0]; linarith [le_max_left (|mL| * (R + |y₀|)) (|mR| * (R + |y₀|))]
      have h2 : Real.log (pdf1 f y₀) + mR * (x - y₀) ≤ M0 := by
        have : mR * (x - y₀) ≤ |mR| * |x - y₀| := by
          rw [← abs_mul]; exact le_abs_self _
        have : |mR| * |x - y₀| ≤ |mR| * (R + |y₀|) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        dsimp only [M0]; linarith [le_max_right (|mL| * (R + |y₀|)) (|mR| * (R + |y₀|))]
      have hlogx : Real.log (pdf1 f x) ≤ M0 := (hlog_ub x hxS).trans (max_le h1 h2)
      calc pdf1 f x = Real.exp (Real.log (pdf1 f x)) := (Real.exp_log hxS).symm
        _ ≤ Real.exp M0 := Real.exp_le_exp.mpr hlogx
        _ ≤ Real.exp (M0 + R) * Real.exp (-1 * x) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    · have hfx0 : pdf1 f x = 0 := le_antisymm (not_lt.mp hxS) (pdf1_nonneg f x)
      rw [hfx0]; positivity
  · -- Case 2: `S` is unbounded above. Pick `y₀ ∈ interior S` and `y₁ > y₀` with `f(y₁) < f(y₀)`:
    push Not at hbdd
    obtain ⟨y₀, hy₀⟩ := logConcave_support_interior_nonempty hlc
    have hy0_mem : y₀ ∈ S := interior_subset hy₀
    have hex_y1 : ∃ y₁ : ℝ, y₀ < y₁ ∧ y₁ ∈ S ∧ pdf1 f y₁ < pdf1 f y₀ := by
      by_contra hall
      push Not at hall
      -- Every `y > y₀` is in `S` (since `S` is convex and unbounded above):
      have hall_in : ∀ y : ℝ, y₀ < y → y ∈ S := fun y hy => by
        obtain ⟨R, hRS, hRy⟩ := hbdd (max y 0) (le_max_right y 0)
        have hmem : y ∈ segment ℝ y₀ R := by
          rw [segment_eq_Icc (by linarith [le_max_left y 0])]; exact ⟨hy.le, (le_max_left y 0).trans hRy.le⟩
        exact hlc.1.segment_subset hy0_mem hRS hmem
      -- So `pdf1 f y ≥ pdf1 f y₀ > 0` for all `y > y₀`, contradicting `∫ f = 1`:
      have hge : ∀ y ∈ Ioc y₀ (y₀ + 2 / pdf1 f y₀), pdf1 f y₀ ≤ pdf1 f y := fun y hy =>
        hall y hy.1 (hall_in y hy.1)
      have hint_sub : ∫ y in Ioc y₀ (y₀ + 2 / pdf1 f y₀), pdf1 f y ≤ 1 := by
        calc ∫ y in Ioc y₀ (y₀ + 2 / pdf1 f y₀), pdf1 f y
            ≤ ∫ y : ℝ, pdf1 f y :=
              setIntegral_le_integral (pdf1_integrable f) (Filter.Eventually.of_forall (pdf1_nonneg f))
          _ = 1 := pdf1_integral_one f
      have hint_lb : 2 ≤ ∫ y in Ioc y₀ (y₀ + 2 / pdf1 f y₀), pdf1 f y := by
        have hy0_pos : 0 < pdf1 f y₀ := hy0_mem
        have hlen : 0 < 2 / pdf1 f y₀ := div_pos (by norm_num) hy0_pos
        calc (2 : ℝ) = ((y₀ + 2 / pdf1 f y₀) - y₀) * pdf1 f y₀ := by
              field_simp [hy0_pos.ne']; ring
          _ = ∫ _y in Ioc y₀ (y₀ + 2 / pdf1 f y₀), pdf1 f y₀ := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          _ ≤ ∫ y in Ioc y₀ (y₀ + 2 / pdf1 f y₀), pdf1 f y :=
              setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                (pdf1_integrable f).integrableOn measurableSet_Ioc hge
      linarith
    obtain ⟨y₁, hy01, hy1_mem, hf1_lt⟩ := hex_y1
    set κ : ℝ := (Real.log (pdf1 f y₀) - Real.log (pdf1 f y₁)) / (y₁ - y₀)
    have hκ_pos : 0 < κ := div_pos (sub_pos.mpr (Real.log_lt_log hy1_mem hf1_lt)) (by linarith)
    -- For all `x ≥ y₁`, `log f(x) ≤ log f(y₁) - κ * (x - y₁)`:
    have htail : ∀ x : ℝ, y₁ ≤ x → pdf1 f x ≤ pdf1 f y₁ * Real.exp (-κ * (x - y₁)) := by
      intro x hx1
      by_cases hxS : x ∈ S
      · rcases eq_or_lt_of_le hx1 with rfl | hlt
        · simp
        · have h1 := concave_secant_le hlc' hy0_mem hy1_mem hxS hy01 hlt
          have hmul := (div_le_iff₀ (by linarith : 0 < x - y₁)).mp h1
          have hlog : Real.log (pdf1 f x) ≤ Real.log (pdf1 f y₁) + (-κ) * (x - y₁) := by
            have hneg : (Real.log (pdf1 f y₁) - Real.log (pdf1 f y₀)) / (y₁ - y₀) = -κ := by
              dsimp only [κ]; ring
            rw [hneg] at hmul; linarith
          have hy1_pos : 0 < pdf1 f y₁ := hy1_mem
          calc pdf1 f x = Real.exp (Real.log (pdf1 f x)) := (Real.exp_log hxS).symm
            _ ≤ Real.exp (Real.log (pdf1 f y₁) + (-κ) * (x - y₁)) := Real.exp_le_exp.mpr hlog
            _ = pdf1 f y₁ * Real.exp (-κ * (x - y₁)) := by rw [Real.exp_add, Real.exp_log hy1_pos]
      · have hfx0 : pdf1 f x = 0 := le_antisymm (not_lt.mp hxS) (pdf1_nonneg f x)
        rw [hfx0]; exact mul_nonneg (pdf1_nonneg f y₁) (Real.exp_pos _).le
    -- Also `f` is bounded on `[0, y₁]` by a supporting line at `y₀` (using `y₀ - ε/2` and `y₁`):
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
    have hyL_mem : y₀ - ε / 2 ∈ S :=
      interior_subset (hball (by
        rw [Metric.mem_ball, Real.dist_eq, show y₀ - ε / 2 - y₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith))
    set mL := (Real.log (pdf1 f y₀) - Real.log (pdf1 f (y₀ - ε / 2))) / (ε / 2)
    set M0 := Real.log (pdf1 f y₀) + max (|mL| * (|y₁| + |y₀|)) (κ * (|y₁| + |y₀|))
    refine ⟨κ, max (pdf1 f y₁ * Real.exp (κ * y₁)) (Real.exp (M0 + κ * max y₁ 0)), hκ_pos,
      lt_of_lt_of_le (mul_pos hy1_mem (Real.exp_pos _)) (le_max_left _ _), fun x hx0 => ?_⟩
    by_cases hx1 : y₁ ≤ x
    · calc pdf1 f x ≤ pdf1 f y₁ * Real.exp (-κ * (x - y₁)) := htail x hx1
        _ = (pdf1 f y₁ * Real.exp (κ * y₁)) * Real.exp (-κ * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ max (pdf1 f y₁ * Real.exp (κ * y₁)) (Real.exp (M0 + κ * max y₁ 0)) * Real.exp (-κ * x) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · by_cases hxS : x ∈ S
      · have hxlt : x < y₁ := lt_of_not_ge hx1
        have habs : |x - y₀| ≤ |y₁| + |y₀| := by
          have hx_le : |x| ≤ |y₁| := by rw [abs_of_nonneg hx0]; exact hxlt.le.trans (le_abs_self y₁)
          calc |x - y₀| ≤ |x| + |y₀| := abs_sub x y₀
            _ ≤ |y₁| + |y₀| := by linarith
        have hlogx : Real.log (pdf1 f x) ≤ M0 := by
          by_cases hxy : y₀ ≤ x
          · rcases eq_or_lt_of_le hxy with rfl | hlt
            · dsimp only [M0]; linarith [le_max_left (|mL| * (|y₁| + |y₀|)) (κ * (|y₁| + |y₀|)),
                mul_nonneg (abs_nonneg mL) (add_nonneg (abs_nonneg y₁) (abs_nonneg y₀))]
            · have h1 := concave_secant_le hlc' hyL_mem hy0_mem hxS (by linarith) hlt
              rw [sub_sub_cancel] at h1
              have hmul := (div_le_iff₀ (by linarith : 0 < x - y₀)).mp h1
              have h2 : mL * (x - y₀) ≤ |mL| * |x - y₀| := by rw [← abs_mul]; exact le_abs_self _
              have h3 : |mL| * |x - y₀| ≤ |mL| * (|y₁| + |y₀|) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
              have hmax := le_max_left (|mL| * (|y₁| + |y₀|)) (κ * (|y₁| + |y₀|))
              change Real.log (pdf1 f x) ≤ Real.log (pdf1 f y₀) + max (|mL| * (|y₁| + |y₀|)) (κ * (|y₁| + |y₀|))
              have hmul' : Real.log (pdf1 f x) - Real.log (pdf1 f y₀) ≤ mL * (x - y₀) := hmul
              linarith
          · have hlt : x < y₀ := lt_of_not_ge hxy
            have h1 := concave_secant_le hlc' hxS hy0_mem hy1_mem hlt hy01
            have hmul := (le_div_iff₀ (by linarith : 0 < y₀ - x)).mp h1
            have h2 : Real.log (pdf1 f x) ≤ Real.log (pdf1 f y₀) + κ * (y₀ - x) := by
              have hneg : (Real.log (pdf1 f y₁) - Real.log (pdf1 f y₀)) / (y₁ - y₀) = -κ := by
                dsimp only [κ]; ring
              rw [hneg] at hmul; linarith
            have h3 : κ * (y₀ - x) ≤ κ * (|y₁| + |y₀|) := by
              have : y₀ - x ≤ |x - y₀| := by rw [abs_sub_comm]; exact le_abs_self _
              exact mul_le_mul_of_nonneg_left (this.trans habs) hκ_pos.le
            dsimp only [M0]; linarith [le_max_right (|mL| * (|y₁| + |y₀|)) (κ * (|y₁| + |y₀|))]
        calc pdf1 f x = Real.exp (Real.log (pdf1 f x)) := (Real.exp_log hxS).symm
          _ ≤ Real.exp M0 := Real.exp_le_exp.mpr hlogx
          _ ≤ Real.exp (M0 + κ * max y₁ 0) * Real.exp (-κ * x) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have : x ≤ max y₁ 0 := hxlt.le.trans (le_max_left _ _)
              nlinarith
          _ ≤ max (pdf1 f y₁ * Real.exp (κ * y₁)) (Real.exp (M0 + κ * max y₁ 0)) * Real.exp (-κ * x) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      · have hfx0 : pdf1 f x = 0 := le_antisymm (not_lt.mp hxS) (pdf1_nonneg f x)
        rw [hfx0]; positivity

/-- Reflection of a log-concave density is log-concave. -/
lemma logConcave_reflect {f : Density 1} (hlc : LogConcaveLineDensity f) :
    LogConcaveLineDensity (Bridge.scaleDensity1D f (a := -1) (by norm_num)) := by
  have hpdf : ∀ x : ℝ, pdf1 (Bridge.scaleDensity1D f (a := -1) (by norm_num)) x = pdf1 f (-x) := fun x => by
    unfold pdf1 Bridge.scaleDensity1D; norm_num
  unfold LogConcaveLineDensity
  have hS : {x : ℝ | 0 < (Bridge.scaleDensity1D f (a := -1) (by norm_num)).pdf (fun _ => x)} =
      Neg.neg ⁻¹' {x : ℝ | 0 < pdf1 f x} := by
    ext x; change 0 < pdf1 (Bridge.scaleDensity1D f (a := -1) (by norm_num)) x ↔ 0 < pdf1 f (-x)
    rw [hpdf]
  rw [hS]
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · change 0 < pdf1 f (-(a • x + b • y))
    have : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_eq_mul]; ring
    rw [this]; exact hlc.1 hx hy ha hb hab
  · simp only [show ∀ z, (Bridge.scaleDensity1D f (a := -1) (by norm_num)).pdf (fun _ => z) = pdf1 f (-z) from hpdf]
    have : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_eq_mul]; ring
    rw [this]; exact hlc.2 hx hy ha hb hab

/-- **Lemma 1(i) — Two-sided exponential tail bound and boundedness:**
for any log-concave density `f`, there exist `κ > 0` and `C > 0` such that
`f(x) ≤ C * exp(-κ * |x|)` for all `x ∈ ℝ`. -/
theorem logConcave_exp_bound {f : Density 1} (hlc : LogConcaveLineDensity f) :
    ∃ (κ C : ℝ), 0 < κ ∧ 0 < C ∧ ∀ x : ℝ, pdf1 f x ≤ C * Real.exp (-κ * |x|) := by
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hR⟩ := logConcave_right_exp_bound hlc
  obtain ⟨κ₂, C₂, hκ₂, hC₂, hL⟩ := logConcave_right_exp_bound (logConcave_reflect hlc)
  refine ⟨min κ₁ κ₂, max C₁ C₂, lt_min hκ₁ hκ₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    calc pdf1 f x ≤ C₁ * Real.exp (-κ₁ * x) := hR x hx
      _ ≤ max C₁ C₂ * Real.exp (-(min κ₁ κ₂) * x) := by
          apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (le_trans hC₁.le (le_max_left _ _))
          nlinarith [min_le_left κ₁ κ₂]
  · rw [abs_of_nonpos hx]
    have hpdf_neg : pdf1 (Bridge.scaleDensity1D f (a := -1) (by norm_num)) (-x) = pdf1 f x := by
      unfold pdf1 Bridge.scaleDensity1D; norm_num
    calc pdf1 f x = pdf1 (Bridge.scaleDensity1D f (a := -1) (by norm_num)) (-x) := hpdf_neg.symm
      _ ≤ C₂ * Real.exp (-κ₂ * (-x)) := hL (-x) (by linarith)
      _ ≤ max C₁ C₂ * Real.exp (-(min κ₁ κ₂) * (-x)) := by
          apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (le_trans hC₂.le (le_max_right _ _))
          nlinarith [min_le_right κ₁ κ₂]

/-- Exponential integrability of `exp(-κ |x|)` on `ℝ` for `κ > 0`. -/
lemma integrable_exp_neg_mul_abs {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : ℝ => Real.exp (-κ * |x|)) volume := by
  have hIci : IntegrableOn (fun x : ℝ => Real.exp (-κ * x)) (Ici 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -κ) (by linarith) (0 : ℝ)).congr_set_ae Ioi_ae_eq_Ici.symm
  have hpos : Integrable (fun x : ℝ => (Ici (0 : ℝ)).indicator (fun t => Real.exp (-κ * t)) x) volume :=
    hIci.integrable_indicator measurableSet_Ici
  have hneg : Integrable (fun x : ℝ => (Ici (0 : ℝ)).indicator (fun t => Real.exp (-κ * t)) (-x)) volume :=
    hpos.comp_neg
  refine (hpos.add hneg).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · have h1 : x ∈ Ici (0 : ℝ) := hx
    have hnn : 0 ≤ (Ici (0 : ℝ)).indicator (fun t => Real.exp (-κ * t)) (-x) :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    simp only [Pi.add_apply, Set.indicator_of_mem h1, abs_of_nonneg hx]
    linarith
  · have h1 : -x ∈ Ici (0 : ℝ) := neg_nonneg.mpr hx
    have hnn : 0 ≤ (Ici (0 : ℝ)).indicator (fun t => Real.exp (-κ * t)) x :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    simp only [Pi.add_apply, Set.indicator_of_mem h1, abs_of_nonpos hx]
    linarith

/-- **Lemma 1(i) — Exponential moment, boundedness, square-integrability, and finite entropy:** -/
theorem logConcave_basic_integrability {f : Density 1} (hlc : LogConcaveLineDensity f) :
    (∃ κ > 0, Integrable (fun x : ℝ => Real.exp (κ * |x|) * pdf1 f x) volume) ∧
    (∃ M > 0, ∀ x : ℝ, pdf1 f x ≤ M) ∧
    Integrable (fun x : ℝ => (pdf1 f x) ^ 2) volume ∧
    Integrable (fun x : ℝ => |x| * pdf1 f x) volume ∧
    HasFiniteDiffEntropy f := by
  obtain ⟨κ, C, hκ, hC, hbound⟩ := logConcave_exp_bound hlc
  have hκ2 : 0 < κ / 2 := by linarith
  have hexp_int : Integrable (fun x : ℝ => Real.exp (κ / 2 * |x|) * pdf1 f x) volume := by
    refine Integrable.mono' ((integrable_exp_neg_mul_abs hκ2).const_mul C)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul (pdf1_ae_meas f))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pdf1_nonneg f x))]
    calc Real.exp (κ / 2 * |x|) * pdf1 f x
        ≤ Real.exp (κ / 2 * |x|) * (C * Real.exp (-κ * |x|)) :=
          mul_le_mul_of_nonneg_left (hbound x) (Real.exp_pos _).le
      _ = C * Real.exp (-(κ / 2) * |x|) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hbdd : ∀ x : ℝ, pdf1 f x ≤ C := fun x =>
    (hbound x).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))
  have hsq : Integrable (fun x : ℝ => (pdf1 f x) ^ 2) volume := by
    refine Integrable.mono' ((pdf1_integrable f).const_mul C)
      ((pdf1_ae_meas f).pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hbdd x) (pdf1_nonneg f x)
  have hmom1 : Integrable (fun x : ℝ => |x| * pdf1 f x) volume := by
    refine Integrable.mono' (hexp_int.const_mul (2 / κ))
      (continuous_abs.aestronglyMeasurable.mul (pdf1_ae_meas f)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (pdf1_nonneg f x))]
    have h1 : κ / 2 * |x| ≤ Real.exp (κ / 2 * |x|) := by
      linarith [Real.add_one_le_exp (κ / 2 * |x|)]
    have h2 : |x| ≤ (2 / κ) * Real.exp (κ / 2 * |x|) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / κ)
      have hl : (2 / κ) * (κ / 2 * |x|) = |x| := by field_simp [hκ.ne']
      linarith
    calc |x| * pdf1 f x ≤ ((2 / κ) * Real.exp (κ / 2 * |x|)) * pdf1 f x :=
          mul_le_mul_of_nonneg_right h2 (pdf1_nonneg f x)
      _ = (2 / κ) * (Real.exp (κ / 2 * |x|) * pdf1 f x) := by ring
  have hent : HasFiniteDiffEntropy f := by
    unfold HasFiniteDiffEntropy
    have heq : (fun x : Fin 1 → ℝ => if f.pdf x ≤ 0 then 0 else -f.pdf x * Real.log (f.pdf x)) =
        (fun x : Fin 1 → ℝ => if pdf1 f (x 0) ≤ 0 then 0 else -pdf1 f (x 0) * Real.log (pdf1 f (x 0))) := by
      funext x
      have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.eq_zero i).symm
      simp only [pdf1, hx]
    rw [heq]
    rw [Bridge.integrable_fin1_iff (fun t => if pdf1 f t ≤ 0 then 0 else -pdf1 f t * Real.log (pdf1 f t))]
    -- Bound `|v log v| ≤ max(2/e, |log C|) * sqrt(v)` for `0 ≤ v ≤ C`, and `sqrt(f(x)) ≤ sqrt(C) * exp(-(κ/2)|x|)`:
    set K : ℝ := (2 / Real.exp 1 + Real.sqrt C * |Real.log C|) * Real.sqrt C
    have hK_nn : 0 ≤ K := by positivity
    refine Integrable.mono' ((integrable_exp_neg_mul_abs hκ2).const_mul K) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hm : Measurable (fun v : ℝ => if v ≤ 0 then (0 : ℝ) else -v * Real.log v) :=
        Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const (measurable_id.neg.mul Real.measurable_log)
      exact (hm.comp_aemeasurable (pdf1_ae_meas f).aemeasurable).aestronglyMeasurable
    · by_cases hfx : pdf1 f x ≤ 0
      · simp [hfx]; positivity
      · push Not at hfx
        rw [ite_eq_right (not_le.mpr hfx), neg_mul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos hfx]
        have hv_bound : pdf1 f x * |Real.log (pdf1 f x)| ≤
            (2 / Real.exp 1 + Real.sqrt C * |Real.log C|) * Real.sqrt (pdf1 f x) := by
          have hsqv : Real.sqrt (pdf1 f x) * Real.sqrt (pdf1 f x) = pdf1 f x := Real.mul_self_sqrt hfx.le
          rcases le_total 1 (pdf1 f x) with hv1 | hv1
          · rw [abs_of_nonneg (Real.log_nonneg hv1)]
            have hlogC : Real.log (pdf1 f x) ≤ |Real.log C| :=
              (Real.log_le_log hfx (hbdd x)).trans (le_abs_self _)
            have h1le : Real.sqrt (pdf1 f x) ≤ Real.sqrt C := Real.sqrt_le_sqrt (hbdd x)
            have hv_le : pdf1 f x ≤ Real.sqrt C * Real.sqrt (pdf1 f x) := by
              calc pdf1 f x = Real.sqrt (pdf1 f x) * Real.sqrt (pdf1 f x) := hsqv.symm
                _ ≤ Real.sqrt C * Real.sqrt (pdf1 f x) := mul_le_mul_of_nonneg_right h1le (Real.sqrt_nonneg _)
            have h1 : pdf1 f x * Real.log (pdf1 f x) ≤ (Real.sqrt C * Real.sqrt (pdf1 f x)) * |Real.log C| :=
              mul_le_mul hv_le hlogC (Real.log_nonneg hv1) (by positivity)
            have hpos_t : 0 ≤ (2 / Real.exp 1) * Real.sqrt (pdf1 f x) := by positivity
            linarith
          · rw [abs_of_nonpos (Real.log_nonpos hfx.le hv1)]
            have hpos : 0 < Real.sqrt (pdf1 f x) := Real.sqrt_pos.mpr hfx
            have hlog_div_e : Real.log (1 / Real.sqrt (pdf1 f x)) ≤ (1 / Real.sqrt (pdf1 f x)) / Real.exp 1 := by
              have hle := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos hpos) (Real.exp_pos 1))
              rw [Real.log_div (div_pos one_pos hpos).ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
              linarith
            have hlog_eq : Real.log (1 / Real.sqrt (pdf1 f x)) = -(1 / 2) * Real.log (pdf1 f x) := by
              rw [Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub, Real.log_sqrt hfx.le]; ring
            have h2 : -Real.log (pdf1 f x) ≤ (2 / Real.exp 1) / Real.sqrt (pdf1 f x) := by
              rw [hlog_eq] at hlog_div_e
              have hrw : (1 / Real.sqrt (pdf1 f x)) / Real.exp 1 = (1 / 2) * ((2 / Real.exp 1) / Real.sqrt (pdf1 f x)) := by ring
              linarith
            have h3 := mul_le_mul_of_nonneg_left h2 hfx.le
            have hl : pdf1 f x * ((2 / Real.exp 1) / Real.sqrt (pdf1 f x)) = (2 / Real.exp 1) * Real.sqrt (pdf1 f x) := by
              calc pdf1 f x * ((2 / Real.exp 1) / Real.sqrt (pdf1 f x))
                  = (Real.sqrt (pdf1 f x) * Real.sqrt (pdf1 f x)) * ((2 / Real.exp 1) / Real.sqrt (pdf1 f x)) := by rw [hsqv]
                _ = (2 / Real.exp 1) * Real.sqrt (pdf1 f x) := by field_simp [hpos.ne']
            rw [hl] at h3
            have hpos_t : 0 ≤ (Real.sqrt C * |Real.log C|) * Real.sqrt (pdf1 f x) := by positivity
            linarith
        have hsqrt_f : Real.sqrt (pdf1 f x) ≤ Real.sqrt C * Real.exp (-(κ / 2) * |x|) := by
          calc Real.sqrt (pdf1 f x) ≤ Real.sqrt (C * Real.exp (-κ * |x|)) := Real.sqrt_le_sqrt (hbound x)
            _ = Real.sqrt C * Real.sqrt (Real.exp (-κ * |x|)) := Real.sqrt_mul hC.le _
            _ = Real.sqrt C * Real.exp (-(κ / 2) * |x|) := by
                rw [← Real.exp_half]; congr 2; ring
        have hstep := hv_bound.trans (mul_le_mul_of_nonneg_left hsqrt_f (by positivity))
        linarith
  exact ⟨⟨κ / 2, hκ2, hexp_int⟩, ⟨C, hC, hbdd⟩, hsq, hmom1, hent⟩

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
