import Mathlib.MeasureTheory.Function.ContinuousMapDense
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.L2Helpers

/-!
# Continuity and Vanishing at Infinity of `L²` Convolutions

For `f, g ∈ L²(ℝ)`, the convolution `conv f g` is continuous on `ℝ` and vanishes at infinity
(`Filter.Tendsto (conv f g) (Filter.cocompact ℝ) (nhds 0)`).

This is used in:
- **Lemma 2 (`EulerLagrange.lean`)**: `f * g * g` is continuous and tends to `0` at infinity,
  yielding continuous compactly supported versions of extremizers.
- **Lemma 3 (`StrictMonotonicity.lean`)**: `q * q` and `T_q` are continuous.
- **Lemma 5(d) (`Fourier.lean`)**: `f * g * g` is continuous so its periodization equals its
  Fourier series pointwise.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- A rearrangement can blow up near the origin. Its value at the origin is
irrelevant to the integrals. Only continuous representatives need `IsSymmDecr`. -/
def IsSymmDecrOffZero (f : ℝ → ℝ) : Prop :=
  IsEvenFn f ∧ AntitoneOn f (Ioi 0)

lemma IsSymmDecr.offZero {f : ℝ → ℝ} (hf : IsSymmDecr f) : IsSymmDecrOffZero f :=
  ⟨hf.1, hf.2.mono Ioi_subset_Ici_self⟩

lemma IsSymmDecrOffZero.measurable {f : ℝ → ℝ} (hf : IsSymmDecrOffZero f) :
    Measurable f := by
  apply measurable_of_measurable_on_compl_singleton (0 : ℝ)
  have ha : Antitone (fun x : Ioi (0 : ℝ) => f x) := fun a b hab => hf.2 a.2 b.2 hab
  let r : {x : ℝ // x ≠ 0} → Ioi (0 : ℝ) := fun x => ⟨|x.val|, abs_pos.mpr x.property⟩
  have hr : Measurable r := (continuous_abs.measurable.comp measurable_subtype_coe).subtype_mk
  have heq : {x : ℝ | x ≠ 0}.domRestrict f = (fun x : Ioi (0 : ℝ) => f x) ∘ r := by
    ext x
    change f x.val = f |x.val|
    rcases le_total 0 x.val with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hf.1]
  rw [heq]
  exact ha.measurable.comp hr

/-- Pointwise Cauchy–Schwarz bound for `L²` convolution:
`|conv f g x| ≤ l2Norm f * l2Norm g` for all `x : ℝ`. -/
lemma abs_conv_le_l2Norm_mul {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) (x : ℝ) :
    |conv f g x| ≤ l2Norm f * l2Norm g := by
  unfold conv
  have hg_sub : HasFiniteL2 (fun y => g (x - y)) := hasFiniteL2_comp_sub_left hg x
  have hcs := l2Inner_le_mul_l2Norm hf hg_sub
  unfold l2Inner at hcs
  have hnorm : l2Norm (fun y => g (x - y)) = l2Norm g := by
    unfold l2Norm l2Sq
    congr 1
    exact integral_sub_left_eq_self (fun u => g u ^ 2) volume x
  rw [hnorm] at hcs
  exact hcs

/-- Bilinear error bound for `L²` convolution:
`|conv f g x - conv φ ψ x| ≤ l2Norm (fun y => f y - φ y) * l2Norm g + l2Norm φ * l2Norm (fun y => g y - ψ y)`. -/
lemma abs_conv_sub_conv_le {f g φ ψ : ℝ → ℝ}
    (hf : HasFiniteL2 f) (hg : HasFiniteL2 g)
    (hφ : HasFiniteL2 φ) (hψ : HasFiniteL2 ψ) (x : ℝ) :
    |conv f g x - conv φ ψ x| ≤
      l2Norm (fun y => f y - φ y) * l2Norm g + l2Norm φ * l2Norm (fun y => g y - ψ y) := by
  have hfg_int : Integrable (fun y => f y * g (x - y)) volume :=
    integrable_fun_mul hf (hasFiniteL2_comp_sub_left hg x)
  have hφg_int : Integrable (fun y => φ y * g (x - y)) volume :=
    integrable_fun_mul hφ (hasFiniteL2_comp_sub_left hg x)
  have hφψ_int : Integrable (fun y => φ y * ψ (x - y)) volume :=
    integrable_fun_mul hφ (hasFiniteL2_comp_sub_left hψ x)
  have h1 : conv f g x - conv φ g x = conv (fun y => f y - φ y) g x := by
    unfold conv
    rw [← integral_sub hfg_int hφg_int]
    congr 1; ext y; ring
  have h2 : conv φ g x - conv φ ψ x = conv φ (fun y => g y - ψ y) x := by
    unfold conv
    rw [← integral_sub hφg_int hφψ_int]
    congr 1; ext y; ring
  have hsplit : conv f g x - conv φ ψ x =
      conv (fun y => f y - φ y) g x + conv φ (fun y => g y - ψ y) x := by
    linarith
  rw [hsplit]
  calc |conv (fun y => f y - φ y) g x + conv φ (fun y => g y - ψ y) x|
      ≤ |conv (fun y => f y - φ y) g x| + |conv φ (fun y => g y - ψ y) x| := abs_add_le _ _
    _ ≤ l2Norm (fun y => f y - φ y) * l2Norm g + l2Norm φ * l2Norm (fun y => g y - ψ y) :=
        add_le_add
          (abs_conv_le_l2Norm_mul (hasFiniteL2_fun_sub hf hφ) hg x)
          (abs_conv_le_l2Norm_mul hφ (hasFiniteL2_fun_sub hg hψ) x)

/-- For `φ, ψ ∈ C_c(ℝ)`, `conv φ ψ` is continuous. -/
lemma continuous_conv_of_hasCompactSupport {φ ψ : ℝ → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ)
    (hψc : Continuous ψ) (hψk : HasCompactSupport ψ) :
    Continuous (conv φ ψ) := by
  -- Use dominated convergence / uniform continuity of `ψ` on `ℝ`
  have hψu : UniformContinuous ψ := hψk.uniformContinuous_of_continuous hψc
  have hφ_int : Integrable φ volume := hφc.integrable_of_hasCompactSupport hφk
  have hφ_abs_int : Integrable (fun y => |φ y|) volume := hφ_int.abs
  have hM : 0 ≤ ∫ y, |φ y| := integral_nonneg (fun _ => abs_nonneg _)
  rw [Metric.continuous_iff]
  intro x ε hε
  -- Choose `δ > 0` such that `|u - v| < δ → |ψ u - ψ v| < ε / (∫ |φ| + 1)`
  have hden : 0 < (∫ y, |φ y|) + 1 := by linarith
  have hε' : 0 < ε / ((∫ y, |φ y|) + 1) := div_pos hε hden
  rw [Metric.uniformContinuous_iff] at hψu
  rcases hψu (ε / ((∫ y, |φ y|) + 1)) hε' with ⟨δ, hδ, hδ_spec⟩
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  rw [Real.dist_eq] at hx' ⊢
  have h1 : Integrable (fun y => φ y * ψ (x' - y)) volume := by
    have hφ2 : HasFiniteL2 φ := hφc.memLp_of_hasCompactSupport hφk
    have hψ2 : HasFiniteL2 ψ := hψc.memLp_of_hasCompactSupport hψk
    exact integrable_fun_mul hφ2 (hasFiniteL2_comp_sub_left hψ2 x')
  have h2 : Integrable (fun y => φ y * ψ (x - y)) volume := by
    have hφ2 : HasFiniteL2 φ := hφc.memLp_of_hasCompactSupport hφk
    have hψ2 : HasFiniteL2 ψ := hψc.memLp_of_hasCompactSupport hψk
    exact integrable_fun_mul hφ2 (hasFiniteL2_comp_sub_left hψ2 x)
  have hsub : conv φ ψ x' - conv φ ψ x = ∫ y, φ y * (ψ (x' - y) - ψ (x - y)) := by
    unfold conv
    rw [← integral_sub h1 h2]
    congr 1; ext y; ring
  rw [hsub]
  have hbound : ∀ y, |φ y * (ψ (x' - y) - ψ (x - y))| ≤ |φ y| * (ε / ((∫ y, |φ y|) + 1)) := by
    intro y
    rw [abs_mul]
    have hdist : dist (x' - y) (x - y) < δ := by
      rw [Real.dist_eq]; simpa [sub_sub_sub_cancel_right] using hx'
    have hψd := hδ_spec hdist
    rw [Real.dist_eq] at hψd
    exact mul_le_mul_of_nonneg_left hψd.le (abs_nonneg _)
  have hsub_int : Integrable (fun y => φ y * (ψ (x' - y) - ψ (x - y))) volume :=
    (h1.sub h2).congr (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  calc |∫ y, φ y * (ψ (x' - y) - ψ (x - y))|
      ≤ ∫ y, |φ y * (ψ (x' - y) - ψ (x - y))| := abs_integral_le_integral_abs
    _ ≤ ∫ y, |φ y| * (ε / ((∫ y, |φ y|) + 1)) :=
        integral_mono hsub_int.abs (hφ_abs_int.mul_const _) hbound
    _ = (∫ y, |φ y|) * (ε / ((∫ y, |φ y|) + 1)) := integral_mul_const _ _
    _ < ((∫ y, |φ y|) + 1) * (ε / ((∫ y, |φ y|) + 1)) := by
        nlinarith [hε']
    _ = ε := mul_div_cancel₀ ε hden.ne'

/-- For `φ, ψ ∈ C_c(ℝ)`, `conv φ ψ` vanishes outside a bounded interval. -/
lemma conv_eq_zero_of_large_abs_of_hasCompactSupport {φ ψ : ℝ → ℝ}
    (hφk : HasCompactSupport φ) (hψk : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → conv φ ψ x = 0 := by
  obtain ⟨R1, hR1⟩ := hφk.isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ := hψk.isBounded.subset_closedBall 0
  refine ⟨max R1 0 + max R2 0, by positivity, fun x hx => ?_⟩
  unfold conv
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hφ0 : φ y = 0
  · simp [hφ0]
  · have hy1 : |y| ≤ max R1 0 := by
      have hmem : y ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hφ0)
      have hb := hR1 hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    have hxy : max R2 0 < |x - y| := by
      have htri : |x| ≤ |x - y| + |y| := by
        have := abs_add_le (x - y) y
        simpa [sub_add_cancel] using this
      linarith
    have hψ0 : ψ (x - y) = 0 := by
      by_contra hne
      have hmem : x - y ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hne)
      have hb := hR2 hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      linarith [le_max_left R2 0]
    simp [hψ0]

/-- Approximation of any `f ∈ L²(ℝ)` by `φ ∈ C_c(ℝ)` in `l2Norm`. -/
lemma exists_hasCompactSupport_l2Norm_sub_lt {f : ℝ → ℝ} (hf : HasFiniteL2 f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, HasCompactSupport φ ∧ Continuous φ ∧ HasFiniteL2 φ ∧
      l2Norm (fun y => f y - φ y) < ε := by
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := by rwa [h2]
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨φ, hφk, hint, hφc, hφm⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hε2
  rw [h2] at hφm
  refine ⟨φ, hφk, hφc, hφm, ?_⟩
  have hsq : l2Sq (fun y => f y - φ y) ≤ (ε / 2) ^ 2 := by
    unfold l2Sq
    have heq : (fun y => (f y - φ y) ^ 2) = (fun y => ‖f y - φ y‖ ^ (2 : ℝ)) := by
      ext y; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [heq]
    exact hint
  have hnorm : l2Norm (fun y => f y - φ y) ≤ ε / 2 := by
    unfold l2Norm
    calc Real.sqrt (l2Sq (fun y => f y - φ y))
        ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  linarith

/-- For `f, g ∈ L²(ℝ)`, `conv f g` is continuous on `ℝ`. -/
theorem continuous_conv_of_hasFiniteL2 {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    Continuous (conv f g) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hg_den : 0 < l2Norm g + 1 := by linarith [l2Norm_nonneg g]
  obtain ⟨φ, hφk, hφc, hφ2, hφ_err⟩ :=
    exists_hasCompactSupport_l2Norm_sub_lt hf (div_pos (show 0 < ε / 6 by linarith) hg_den)
  have hφ_den : 0 < l2Norm φ + 1 := by linarith [l2Norm_nonneg φ]
  obtain ⟨ψ, hψk, hψc, hψ2, hψ_err⟩ :=
    exists_hasCompactSupport_l2Norm_sub_lt hg (div_pos (show 0 < ε / 6 by linarith) hφ_den)
  have hunif : ∀ z, |conv f g z - conv φ ψ z| < ε / 3 := by
    intro z
    have h1 := abs_conv_sub_conv_le hf hg hφ2 hψ2 z
    have h2 : l2Norm (fun y => f y - φ y) * l2Norm g < ε / 6 := by
      calc l2Norm (fun y => f y - φ y) * l2Norm g
          ≤ l2Norm (fun y => f y - φ y) * (l2Norm g + 1) := by
            nlinarith [l2Norm_nonneg (fun y => f y - φ y)]
        _ < (ε / 6 / (l2Norm g + 1)) * (l2Norm g + 1) :=
            mul_lt_mul_of_pos_right hφ_err hg_den
        _ = ε / 6 := div_mul_cancel₀ _ hg_den.ne'
    have h3 : l2Norm φ * l2Norm (fun y => g y - ψ y) < ε / 6 := by
      calc l2Norm φ * l2Norm (fun y => g y - ψ y)
          ≤ (l2Norm φ + 1) * l2Norm (fun y => g y - ψ y) := by
            nlinarith [l2Norm_nonneg (fun y => g y - ψ y)]
        _ < (l2Norm φ + 1) * (ε / 6 / (l2Norm φ + 1)) :=
            mul_lt_mul_of_pos_left hψ_err hφ_den
        _ = ε / 6 := mul_div_cancel₀ _ hφ_den.ne'
    linarith
  have hcont := continuous_conv_of_hasCompactSupport hφc hφk hψc hψk
  rw [Metric.continuous_iff] at hcont
  obtain ⟨δ, hδ, hδ_spec⟩ := hcont x (ε / 3) hε3
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  have hmid := hδ_spec x' hx'
  rw [Real.dist_eq] at hmid ⊢
  have htri : |conv f g x' - conv f g x| ≤
      |conv f g x' - conv φ ψ x'| + |conv φ ψ x' - conv φ ψ x| + |conv φ ψ x - conv f g x| := by
    have h1 := abs_add_le ((conv f g x' - conv φ ψ x') + (conv φ ψ x' - conv φ ψ x))
      (conv φ ψ x - conv f g x)
    have h2 := abs_add_le (conv f g x' - conv φ ψ x') (conv φ ψ x' - conv φ ψ x)
    have h3 : (conv f g x' - conv φ ψ x') + (conv φ ψ x' - conv φ ψ x) + (conv φ ψ x - conv f g x) =
        conv f g x' - conv f g x := by ring
    rw [h3] at h1
    linarith
  rw [abs_sub_comm (conv φ ψ x) (conv f g x)] at htri
  linarith [hunif x', hunif x]

/-- For `f, g ∈ L²(ℝ)`, `conv f g` vanishes at infinity: for every `ε > 0`,
there exists `R ≥ 0` such that `|x| > R → |conv f g x| < ε`. -/
theorem conv_vanishes_at_infty {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → |conv f g x| < ε := by
  have hg_den : 0 < l2Norm g + 1 := by linarith [l2Norm_nonneg g]
  obtain ⟨φ, hφk, _, hφ2, hφ_err⟩ :=
    exists_hasCompactSupport_l2Norm_sub_lt hf (div_pos (show 0 < ε / 2 by linarith) hg_den)
  have hφ_den : 0 < l2Norm φ + 1 := by linarith [l2Norm_nonneg φ]
  obtain ⟨ψ, hψk, _, hψ2, hψ_err⟩ :=
    exists_hasCompactSupport_l2Norm_sub_lt hg (div_pos (show 0 < ε / 2 by linarith) hφ_den)
  obtain ⟨R, hR0, hR⟩ := conv_eq_zero_of_large_abs_of_hasCompactSupport hφk hψk
  refine ⟨R, hR0, fun x hx => ?_⟩
  have h0 : conv φ ψ x = 0 := hR x hx
  have h1 := abs_conv_sub_conv_le hf hg hφ2 hψ2 x
  rw [h0, sub_zero] at h1
  have h2 : l2Norm (fun y => f y - φ y) * l2Norm g < ε / 2 := by
    calc l2Norm (fun y => f y - φ y) * l2Norm g
        ≤ l2Norm (fun y => f y - φ y) * (l2Norm g + 1) := by
          nlinarith [l2Norm_nonneg (fun y => f y - φ y)]
      _ < (ε / 2 / (l2Norm g + 1)) * (l2Norm g + 1) :=
          mul_lt_mul_of_pos_right hφ_err hg_den
      _ = ε / 2 := div_mul_cancel₀ _ hg_den.ne'
  have h3 : l2Norm φ * l2Norm (fun y => g y - ψ y) < ε / 2 := by
    calc l2Norm φ * l2Norm (fun y => g y - ψ y)
        ≤ (l2Norm φ + 1) * l2Norm (fun y => g y - ψ y) := by
          nlinarith [l2Norm_nonneg (fun y => g y - ψ y)]
      _ < (l2Norm φ + 1) * (ε / 2 / (l2Norm φ + 1)) :=
          mul_lt_mul_of_pos_left hψ_err hφ_den
      _ = ε / 2 := mul_div_cancel₀ _ hφ_den.ne'
  linarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
