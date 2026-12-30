import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformCited
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformLimit
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformShape

/-!
# Uniform counts of contacts on moving segments

Along a convergent sequence of laws, the gaps restricted to segments with convergent starting points
and unit directions have boundedly many zeros.  The segments may shrink to a point.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform

open Noise

variable {D : ℝ}

/-- Complexified line through `a` with direction `d`. -/
noncomputable def cl (a d : ℝ × ℝ) (w : ℂ) : ℂ × ℂ := ((a.1 : ℂ) + w * d.1, (a.2 : ℂ) + w * d.2)

lemma cl_real (a d : ℝ × ℝ) (u : ℝ) : cl a d u = rc (a + u • d) := by simp [cl, rc]

lemma cl_differentiable (a d : ℝ × ℝ) : Differentiable ℂ (cl a d) := by unfold cl; fun_prop

lemma cl_lim {a d : ℕ → ℝ × ℝ} {a₀ d₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hd : Tendsto d atTop (𝓝 d₀)) (z : ℂ) :
    Tendsto (fun p : ℕ × ℂ => cl (a p.1) (d p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (cl a₀ d₀ z)) := by
  have ha' : Tendsto (fun p : ℕ × ℂ => a p.1) (atTop ×ˢ 𝓝 z) (𝓝 a₀) := ha.comp tendsto_fst
  have hd' : Tendsto (fun p : ℕ × ℂ => d p.1) (atTop ×ˢ 𝓝 z) (𝓝 d₀) := hd.comp tendsto_fst
  have hz : Tendsto (fun p : ℕ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have c1 : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) := by fun_prop
  have c2 : Continuous fun x : ℝ × ℝ => (x.2 : ℂ) := by fun_prop
  have a1 : Tendsto (fun p : ℕ × ℂ => ((a p.1).1 : ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (a₀.1 : ℂ)) :=
    (c1.tendsto a₀).comp ha'
  have a2 : Tendsto (fun p : ℕ × ℂ => ((a p.1).2 : ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (a₀.2 : ℂ)) :=
    (c2.tendsto a₀).comp ha'
  have d1 : Tendsto (fun p : ℕ × ℂ => ((d p.1).1 : ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (d₀.1 : ℂ)) :=
    (c1.tendsto d₀).comp hd'
  have d2 : Tendsto (fun p : ℕ × ℂ => ((d p.1).2 : ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (d₀.2 : ℂ)) :=
    (c2.tendsto d₀).comp hd'
  unfold cl
  exact (a1.add (hz.mul d1)).prodMk_nhds (a2.add (hz.mul d2))

lemma line_ne_zero {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hμ : Bal μ D) (a₀ : ℝ × ℝ)
    {d₀ : ℝ × ℝ} (hd₀ : ‖d₀‖ = 1) : ∃ z : ℂ, FF μ (cl a₀ d₀ z) ≠ 0 := by
  have hinf : Tendsto (fun u : ℝ => ‖a₀ + u • d₀‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun u : ℝ => u - ‖a₀‖) (fun u => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h1 := norm_sub_le (a₀ + u • d₀) a₀
    rw [add_sub_cancel_left, norm_smul, hd₀, mul_one, Real.norm_eq_abs] at h1
    linarith [le_abs_self u]
  obtain ⟨u, hu⟩ := ((gap_tendsto hμ hinf).eventually (eventually_gt_atTop 0)).exists
  refine ⟨u, ?_⟩
  rw [cl_real, FF_rc hμ]
  exact_mod_cast hu.ne'

attribute [local irreducible] FF cl in
/-- Uniform count of the zeros of the gaps on moving lines. -/
lemma line_count (hz : LocalZeroCount) {ν : ℕ → Measure (ℝ × ℝ)} {μ : Measure (ℝ × ℝ)}
    (hw : WConv ν μ D) (hI : Tendsto (fun n => pl.Iv (ν n)) atTop (𝓝 (pl.Iv μ)))
    {a d : ℕ → ℝ × ℝ} {a₀ d₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hd₀ : ‖d₀‖ = 1) {C : Set ℂ} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ᶠ n in atTop, {w ∈ C | FF (ν n) (cl (a n) (d n) w) = 0}.encard ≤ N := by
  haveI := hw.prob
  have h1 : Differentiable ℂ fun w => FF μ (cl a₀ d₀ w) :=
    (FF_differentiable hw.bal).comp (cl_differentiable a₀ d₀)
  have h2 : ∀ n, Differentiable ℂ fun w => FF (ν n) (cl (a n) (d n) w) := fun n => by
    haveI := hw.probs n
    exact (FF_differentiable (hw.bals n)).comp (cl_differentiable _ _)
  have h3 : ∀ z, Tendsto (fun p : ℕ × ℂ => FF (ν p.1) (cl (a p.1) (d p.1) p.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (FF μ (cl a₀ d₀ z))) := fun z => by
    have h4 : Tendsto (fun p : ℕ × ℂ => (p.1, cl (a p.1) (d p.1) p.2)) (atTop ×ˢ 𝓝 z)
      (atTop ×ˢ 𝓝 (cl a₀ d₀ z)) := tendsto_fst.prodMk (cl_lim ha hd z)
    exact (hw.FF_lim hI (cl a₀ d₀ z)).comp h4
  exact zeros_compact_one hz h1 h2 h3 (line_ne_zero hw.bal a₀ hd₀) hC

/-- Uniform count of the zeros of the gaps on moving segments. -/
lemma segment_count (hz : LocalZeroCount) {ν : ℕ → Measure (ℝ × ℝ)} {μ : Measure (ℝ × ℝ)}
    (hw : WConv ν μ D) (hI : Tendsto (fun n => pl.Iv (ν n)) atTop (𝓝 (pl.Iv μ)))
    {a b d : ℕ → ℝ × ℝ} {a₀ d₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hd₀ : ‖d₀‖ = 1) (hab : ∀ n, b n = a n + ‖b n - a n‖ • d n) (hL : ∀ n, ‖b n - a n‖ ≤ 2 * D) :
    ∃ N : ℕ, ∀ᶠ n in atTop, {x ∈ segment ℝ (a n) (b n) | pl.gap (ν n) x = 0}.encard ≤ N := by
  obtain ⟨N, hN⟩ := line_count hz hw hI ha hd hd₀
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * D)).image Complex.continuous_ofReal)
  refine ⟨N, hN.mono fun n hn => ?_⟩
  haveI := hw.probs n
  have hsub : {x ∈ segment ℝ (a n) (b n) | pl.gap (ν n) x = 0} ⊆ (fun w : ℂ => a n + w.re • d n) ''
      {w ∈ Complex.ofReal '' Icc 0 (2 * D) | FF (ν n) (cl (a n) (d n) w) = 0} := by
    rintro x ⟨hx, h0⟩
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := seg_param (hab n) hx
    refine ⟨(u : ℂ), ⟨⟨u, ⟨hu0, hu1.trans (hL n)⟩, rfl⟩, ?_⟩, by simp only [Complex.ofReal_re]⟩
    rw [cl_real, FF_rc (hw.bals n), h0, Complex.ofReal_zero]
  exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans hn)

end InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform
