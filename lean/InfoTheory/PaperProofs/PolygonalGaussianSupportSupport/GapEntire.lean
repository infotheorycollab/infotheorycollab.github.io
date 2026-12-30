import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Planar

/-!
# The gap as an entire function, and its zeros on polynomial curves
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

open Noise

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R : ℝ}

/-- Entire continuation of `F_μ` to `ℂ²`. -/
noncomputable def FF (μ : Measure (ℝ × ℝ)) (s : ℂ × ℂ) : ℂ :=
  (s.1 ^ 2 + s.2 ^ 2) / 2 - Complex.exp (-(s.1 ^ 2 + s.2 ^ 2) / 2) *
    Lap pl.γ (fun y => (pl.lg μ y : ℂ)) s - (pl.Iv μ : ℂ)

lemma lg_ok (hμ : Bal μ R) : LapOK pl.γ (fun y => (pl.lg μ y : ℂ)) := by
  have hc := lg_cont (N := pl) hμ
  refine ⟨(Complex.continuous_ofReal.comp hc).aestronglyMeasurable, fun a => ?_⟩
  have h0 := pl.moment (‖pl.ip‖ * R + 2 * |a|)
  refine (h0.const_mul (Real.exp (‖pl.ip‖ * R ^ 2 / 2))).mono' (by
    have : Continuous fun y : ℝ × ℝ => ‖(pl.lg μ y : ℂ)‖ * Real.exp (a * (|y.1| + |y.2|)) := by
      fun_prop
    exact this.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs, add_mul,
    Real.exp_add, ← mul_assoc]
  refine mul_le_mul (lg_growth hμ y) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
  have h1 : |y.1| ≤ ‖y‖ := norm_fst_le y
  have h2 : |y.2| ≤ ‖y‖ := norm_snd_le y
  calc a * (|y.1| + |y.2|) ≤ |a| * (|y.1| + |y.2|) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
    _ ≤ |a| * (2 * ‖y‖) := by gcongr; linarith
    _ = _ := by ring

lemma FF_differentiable (hμ : Bal μ R) : Differentiable ℂ (FF μ) := by
  have := lap_differentiable (lg_ok hμ)
  unfold FF; fun_prop

lemma FF_rc (hμ : Bal μ R) (s : ℝ × ℝ) : FF μ (rc s) = (pl.gap μ s : ℂ) := by
  rw [gap_eq hμ, Dv, int_ref (lg_cont hμ)]
  have e : Lap pl.γ (fun y => (pl.lg μ y : ℂ)) (rc s) =
      ((∫ y, pl.lg μ y * Real.exp (s.1 * y.1 + s.2 * y.2) ∂pl.γ : ℝ) : ℂ) := by
    rw [Lap, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [rc]; push_cast; rfl
  have e2 : ∫ y, pl.lg μ y * Real.exp (pl.den s y) ∂pl.γ =
      Real.exp (-(s.1 ^ 2 + s.2 ^ 2) / 2) *
        ∫ y, pl.lg μ y * Real.exp (s.1 * y.1 + s.2 * y.2) ∂pl.γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : Real.exp (pl.den s y) = Real.exp (-(s.1 ^ 2 + s.2 ^ 2) / 2) *
        Real.exp (s.1 * y.1 + s.2 * y.2) := by
      rw [← Real.exp_add]; congr 1; simp only [den, pl_ip, dot]; ring
    simp only [this]; ring
  rw [e2, FF, e]
  have e3 : pl.ip s s / 2 = (s.1 ^ 2 + s.2 ^ 2) / 2 := by rw [pl_ip, dot]; ring
  rw [e3]
  simp only [rc, Iv]
  push_cast; ring

/-- Quadratic growth of the gap at real infinity. -/
lemma gap_growth (hμ : Bal μ R) : ∃ A B : ℝ, ∀ s, ‖s‖ ^ 2 / 2 - A * ‖s‖ - B ≤ pl.gap μ s := by
  have hR := bal_nonneg hμ
  have hn : Integrable (fun z : ℝ × ℝ => ‖z‖) pl.γ := by
    refine (pl.moment 1).mono' continuous_norm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_norm]; linarith [Real.add_one_le_exp (1 * ‖z‖)]
  set c := ‖pl.ip‖ with hc
  refine ⟨c * R, c * R * (∫ z, ‖z‖ ∂pl.γ) + c * R ^ 2 / 2 + pl.Iv μ, fun s => ?_⟩
  have h1 : ∫ z, pl.lg μ (s + z) ∂pl.γ ≤
      ∫ z, (c * R * ‖s‖ + c * R ^ 2 / 2 + c * R * ‖z‖) ∂pl.γ := by
    refine integral_mono (lg_shift_int hμ s) ((integrable_const _).add (hn.const_mul _)) fun z => ?_
    refine ((le_abs_self _).trans (abs_lg_le hμ _)).trans ?_
    have h2 : c * R * ‖s + z‖ ≤ c * R * (‖s‖ + ‖z‖) := by
      have := norm_nonneg pl.ip
      gcongr; exact norm_add_le s z
    unfold gr; linarith
  rw [integral_add (integrable_const _) (hn.const_mul _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h3 : ‖s‖ ^ 2 ≤ pl.ip s s := by
    rw [pl_ip, dot, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |s.1| |s.2| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, sq_abs] <;>
      nlinarith [mul_self_nonneg s.1, mul_self_nonneg s.2]
  rw [gap_eq hμ, Dv]
  unfold Iv; linarith

lemma gap_tendsto (hμ : Bal μ R) {ι : Type*} {l : Filter ι} {s : ι → ℝ × ℝ}
    (hs : Tendsto (fun i => ‖s i‖) l atTop) : Tendsto (fun i => pl.gap μ (s i)) l atTop := by
  obtain ⟨A, B, h⟩ := gap_growth hμ
  refine tendsto_atTop_mono (fun i => h (s i)) ?_
  have h1 : Tendsto (fun x : ℝ => x * (x / 2 - A) - B) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀ ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const two_pos)
  exact (h1.comp hs).congr fun i => by simp only [Function.comp]; ring

/-- The gap has finitely many zeros on every compact arc of an unbounded entire curve. -/
lemma finite_on_curve (hμ : Bal μ R) {p : ℝ → ℝ × ℝ} {P : ℂ → ℂ × ℂ} (hP : Differentiable ℂ P)
    (hp : ∀ u : ℝ, P u = rc (p u)) (hinf : Tendsto (fun u => ‖p u‖) atTop atTop) {S : Set ℝ}
    (hS : IsCompact S) : {u ∈ S | pl.gap μ (p u) = 0}.Finite := by
  have hf : Differentiable ℂ fun z => FF μ (P z) := (FF_differentiable hμ).comp hP
  have hval : ∀ u : ℝ, FF μ (P u) = (pl.gap μ (p u) : ℂ) := fun u => by rw [hp, FF_rc hμ]
  obtain ⟨u₀, hu₀⟩ := ((gap_tendsto hμ hinf).eventually (eventually_gt_atTop 0)).exists
  have h1 := finite_zeros hf (a := (u₀ : ℂ)) (by
    rw [hval]; exact_mod_cast hu₀.ne') (hS.image Complex.continuous_ofReal)
  refine Set.Finite.of_finite_image (f := ((↑) : ℝ → ℂ)) (h1.subset ?_)
    Complex.ofReal_injective.injOn
  rintro _ ⟨u, ⟨hu, h0⟩, rfl⟩
  exact ⟨mem_image_of_mem _ hu, by rw [hval, h0]; simp⟩

/-- Polynomial arcs carry finitely many contacts. -/
theorem finite_on_poly (hμ : Bal μ R) (p₁ p₂ : Polynomial ℝ) (a b : ℝ) :
    {s ∈ (fun u : ℝ => (p₁.eval u, p₂.eval u)) '' Icc a b | pl.gap μ s = 0}.Finite := by
  by_cases hc : p₁.degree ≤ 0 ∧ p₂.degree ≤ 0
  · obtain ⟨h1, h2⟩ := hc
    rw [Polynomial.degree_le_zero_iff] at h1 h2
    refine (Set.finite_singleton (p₁.coeff 0, p₂.coeff 0)).subset ?_
    rintro _ ⟨⟨u, -, rfl⟩, -⟩
    rw [h1, h2]; simp
  · have hinf : Tendsto (fun u : ℝ => ‖(p₁.eval u, p₂.eval u)‖) atTop atTop := by
      rw [not_and_or, not_le, not_le] at hc
      rcases hc with h | h
      · exact tendsto_atTop_mono (fun u => norm_fst_le (p₁.eval u, p₂.eval u))
          (Polynomial.tendsto_norm_atTop _ h (tendsto_norm_atTop_atTop))
      · exact tendsto_atTop_mono (fun u => norm_snd_le (p₁.eval u, p₂.eval u))
          (Polynomial.tendsto_norm_atTop _ h (tendsto_norm_atTop_atTop))
    have h := finite_on_curve hμ (p := fun u => (p₁.eval u, p₂.eval u))
      (P := fun z => ((p₁.map Complex.ofRealHom).eval z, (p₂.map Complex.ofRealHom).eval z))
      ((Polynomial.differentiable _).prodMk (Polynomial.differentiable _)) (fun u => by
        simp only [rc, Prod.mk.injEq]
        exact ⟨Polynomial.eval_map_apply .., Polynomial.eval_map_apply ..⟩) hinf
      (isCompact_Icc (a := a) (b := b))
    refine (h.image fun u : ℝ => (p₁.eval u, p₂.eval u)).subset ?_
    rintro _ ⟨⟨u, hu, rfl⟩, h0⟩
    exact ⟨u, ⟨hu, h0⟩, rfl⟩

/-- A bounded part of a straight line carries finitely many contacts. -/
lemma finite_on_line (hμ : Bal μ R) (a v : ℝ × ℝ) (hv : v ≠ 0) (L : ℝ) :
    {s : ℝ × ℝ | (∃ u : ℝ, s = a + u • v) ∧ ‖s‖ ≤ L ∧ pl.gap μ s = 0}.Finite := by
  have hv0 := norm_pos_iff.mpr hv
  have hinf : Tendsto (fun u : ℝ => ‖a + u • v‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun u : ℝ => u * ‖v‖ - ‖a‖) (fun u => ?_)
      (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hv0))
    have h1 : ‖u • v‖ ≤ ‖a + u • v‖ + ‖a‖ := by
      have := norm_sub_le (a + u • v) a
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs] at h1
    have := mul_le_mul_of_nonneg_right (le_abs_self u) hv0.le
    linarith
  have h := finite_on_curve hμ (p := fun u => a + u • v)
    (P := fun z => ((a.1 : ℂ) + z * v.1, (a.2 : ℂ) + z * v.2)) (by fun_prop) (fun u => by
      simp [rc]) hinf (isCompact_Icc (a := -((L + ‖a‖) / ‖v‖)) (b := (L + ‖a‖) / ‖v‖))
  refine (h.image fun u : ℝ => a + u • v).subset ?_
  rintro _ ⟨⟨u, rfl⟩, hL, h0⟩
  refine ⟨u, ⟨abs_le.mp ?_, h0⟩, rfl⟩
  rw [le_div_iff₀ hv0]
  have := norm_sub_le (a + u • v) a
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
  linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
