import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseJ

/-!
# Entire extensions of Gaussian averages

`kn g z = ∫ g(y) e^{yz - z²/2} dγ(y)` is the shifted Gaussian kernel form of `x ↦ E g(x+Z)`.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The shifted Gaussian kernel applied to `g`. -/
noncomputable def kn (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ y, (g y : ℂ) * Complex.exp (y * z - z ^ 2 / 2) ∂ga

lemma kn_norm (y : ℝ) {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖Complex.exp (y * z - z ^ 2 / 2)‖ ≤ Real.exp (M ^ 2 / 2) * Real.exp (M * |y|) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, add_comm]
  have h0 := norm_nonneg z
  have h1 : ‖z‖ ^ 2 ≤ M ^ 2 := by gcongr
  have h2 : |y| * ‖z‖ ≤ M * |y| := by rw [mul_comm]; gcongr
  simp only [Complex.norm_ofNat]
  linarith

/-- Averages of functions of exponential growth extend to entire functions. -/
theorem kn_diff {g : ℝ → ℝ} (hg : Continuous g) {A b : ℝ} (hA : 0 ≤ A)
    (h : ∀ y, |g y| ≤ A * Real.exp (b * |y|)) : Differentiable ℂ (kn g) := by
  intro z₀
  set M := ‖z₀‖ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hball : ∀ z ∈ ball z₀ 1, ‖z‖ ≤ M := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z z₀]
  have hgc : Continuous fun y : ℝ => (g y : ℂ) := Complex.continuous_ofReal.comp hg
  have hF : ∀ z : ℂ, Continuous fun y : ℝ => (g y : ℂ) * Complex.exp (y * z - z ^ 2 / 2) :=
    fun z => by fun_prop
  have hb : ∀ z, ‖z‖ ≤ M → ∀ y : ℝ, ‖(g y : ℂ) * Complex.exp (y * z - z ^ 2 / 2)‖ ≤
      A * Real.exp (M ^ 2 / 2) * Real.exp ((b + M) * |y|) := fun z hz y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, Real.exp_add]
    calc _ ≤ (A * Real.exp (b * |y|)) * (Real.exp (M ^ 2 / 2) * Real.exp (M * |y|)) :=
          mul_le_mul (h y) (kn_norm y hz) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (y : ℝ) => (g y : ℂ) * Complex.exp (y * z - z ^ 2 / 2))
    (F' := fun z (y : ℝ) => (g y : ℂ) * (Complex.exp (y * z - z ^ 2 / 2) * (y - z)))
    (bound := fun y => (1 + M) * (A * Real.exp (M ^ 2 / 2)) * Real.exp ((b + M + 1) * |y|))
    (ball_mem_nhds z₀ one_pos) (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    ?_ ?_ (Eventually.of_forall fun y z hz => ?_) ((ga_moment _).const_mul _)
    (Eventually.of_forall fun y z hz => ?_)).2.differentiableAt
  · exact ((ga_moment _).const_mul _).mono' (hF z₀).aestronglyMeasurable
      (Eventually.of_forall (hb z₀ (by linarith)))
  · exact (by fun_prop : Continuous fun y : ℝ =>
      (g y : ℂ) * (Complex.exp (y * z₀ - z₀ ^ 2 / 2) * (y - z₀))).aestronglyMeasurable
  · have h1 := hball z hz
    have h2 : ‖(y : ℂ) - z‖ ≤ (1 + M) * Real.exp |y| := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have e1 : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
      have e2 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
      nlinarith
    rw [← mul_assoc, norm_mul]
    calc _ ≤ (A * Real.exp (M ^ 2 / 2) * Real.exp ((b + M) * |y|)) * ((1 + M) * Real.exp |y|) :=
          mul_le_mul (hb z h1 y) h2 (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (b + M + 1) * |y| = (b + M) * |y| + |y| by ring, Real.exp_add]; ring
  · have h1 : HasDerivAt (fun z : ℂ => (y : ℂ) * z - z ^ 2 / 2) (y - z) z := by
      refine (((hasDerivAt_id z).const_mul (y : ℂ)).sub
        (((hasDerivAt_id z).pow 2).div_const 2)).congr_deriv ?_
      simp only [id]; ring
    exact h1.cexp.const_mul _

/-- On the real line the kernel is the Gaussian average. -/
lemma kn_real {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    kn g x = ((∫ z, g (x + z) ∂ga : ℝ) : ℂ) := by
  rw [ga_ref hg, ← integral_complex_ofReal, kn]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  push_cast
  congr 2; ring

/-- Entire functions agreeing on the real line agree. -/
lemma entire_ext {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) ?_
  have ht : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
    · have : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using this
  exact ht.frequently (Frequently.of_forall fun n => h _)

/-- `J` is an entire function that agrees with `J_a` on the real line. -/
structure Ext (a : ℝ) (J : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ J
  real : ∀ x : ℝ, J x = (Jc a x : ℂ)

/-- **Existence and uniqueness of the entire continuation of `J_a`.** -/
theorem ext_exists_unique (a : ℝ) : ∃! J : ℂ → ℂ, Ext a J := by
  refine ⟨kn fun y => Real.log (Real.cosh (a * y)),
    ⟨kn_diff (lc_cont a) zero_le_one (lc_growth a), fun x => kn_real (lc_cont a) x⟩, fun J hJ => ?_⟩
  exact entire_ext hJ.entire (kn_diff (lc_cont a) zero_le_one (lc_growth a)) fun x => by
    rw [hJ.real, kn_real (lc_cont a)]; rfl

variable {a : ℝ} {J : ℂ → ℂ}

/-- The continuation is even. -/
lemma ext_even (h : Ext a J) (z : ℂ) : J (-z) = J z := by
  have := entire_ext (h.entire.comp differentiable_neg) h.entire fun x => by
    rw [Function.comp_apply, ← Complex.ofReal_neg, h.real, h.real, Jc_even]
  exact congrFun this z

/-- Its derivative is the continuation of `E a tanh(a(x+Z))`. -/
lemma ext_deriv (h : Ext a J) (z : ℂ) :
    HasDerivAt J (kn (fun y => a * Real.tanh (a * y)) z) z := by
  have hk : Differentiable ℂ (kn fun y => a * Real.tanh (a * y)) :=
    kn_diff (b := 0) (th_cont a) (abs_nonneg a) fun y => by simpa using th_bdd a y
  have e : deriv J = kn fun y => a * Real.tanh (a * y) := by
    refine entire_ext h.entire.deriv hk fun x => ?_
    rw [kn_real (th_cont a)]
    have h1 : HasDerivAt (fun x : ℝ => J x) (deriv J x) x :=
      (h.entire x).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ => J x) ((J1 a x : ℝ) : ℂ) x := by
      simp only [h.real]; exact (Jc_deriv a x).ofReal_comp
    exact h1.unique h2
  rw [← e]; exact (h.entire z).hasDerivAt

end InfoTheory.PaperProofs.PolygonalGaussianSupport
