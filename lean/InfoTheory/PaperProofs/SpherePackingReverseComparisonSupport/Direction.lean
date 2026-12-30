import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.ConeFormula
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Axis

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric
open scoped RealInnerProductSpace

variable {n : ℕ} {t : ℝ}

def window (n : ℕ) := ball (0:H n) 1 \ {0}
def polar (x : H n) := ‖x‖⁻¹ • x
def above (p : H n) (t : ℝ) := {x : H n | ‖x‖ < 1 ∧ t*‖x‖ < ⟪p,x⟫}

theorem window_volume (n : ℕ) : volume.real (window n) = v (n+1) := by
  rw [window, Measure.real, measure_sdiff_null (measure_singleton _), InnerProductSpace.volume_ball,
    dimH, ENNReal.ofReal_one, one_pow,one_mul,ENNReal.toReal_ofReal
      (show 0 ≤ (√π)^(n+1)/Gamma (((n+1:ℕ):ℝ)/2+1) from (v_pos _).le)]
  rfl

theorem window_finite (n : ℕ) : volume (window n) ≠ ⊤ :=
  measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne

theorem polar_unit {x : H n} (hx : x ∈ window n) : ‖polar x‖ = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
  rw [polar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn]

theorem align_unit (p : H n) (hp : ‖p‖ = 1) :
    ∃ T : H n ≃ₗᵢ[ℝ] H n, ∀ x, (T x).fst = ⟪p,x⟫ := by
  have he : ‖p‖ = ‖axis n 1‖ := by
    rw [hp, ← sq_eq_sq₀ zero_le_one (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change (1:ℝ)^2 = ‖(1:ℝ)‖^2 + ‖(0:E n)‖^2
    simp
  let T := (Submodule.span ℝ {p-axis n 1})ᗮ.reflection
  refine ⟨T,fun x => ?_⟩
  have hT : T p = axis n 1 := Submodule.reflection_sub he
  rw [← T.inner_map_map p x,hT,WithLp.prod_inner_apply]
  change (T x).fst = ⟪(1:ℝ),(T x).fst⟫ + ⟪(0:E n),(T x).snd⟫
  simp [Real.inner_apply]

theorem above_subset (p : H n) (t : ℝ) : above p t ⊆ window n := by
  rintro x ⟨hx,h⟩
  refine ⟨by simpa using hx,?_⟩
  intro hz
  have : x = 0 := hz
  subst x
  simp at h

theorem above_measurable (p : H n) (t : ℝ) : MeasurableSet (above p t) := by
  unfold above
  exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
    (isOpen_lt (continuous_const.mul continuous_norm)
      (show Continuous (fun x : H n => ⟪p,x⟫) by fun_prop)).measurableSet

theorem above_volume {m : ℕ} (p : H (m+2)) (hp : ‖p‖ = 1)
    (ht : 0 < t) (hu : t < 1) :
    volume.real (above p t) / v (m+3) = body m t / Z (m+2) := by
  obtain ⟨T,hT⟩ := align_unit p hp
  let f : H (m+2) → ℝ × E (m+2) := WithLp.ofLp ∘ T
  have he : above p t = f ⁻¹' cone (m+2) t := by
    ext x
    change (‖x‖ < 1 ∧ t*‖x‖ < ⟪p,x⟫) ↔
      ((T x).fst^2 + ‖(T x).snd‖^2 < 1 ∧
        t*√((T x).fst^2+‖(T x).snd‖^2) < (T x).fst)
    have h := WithLp.prod_norm_sq_eq_of_L2 (T x)
    rw [T.norm_map,Real.norm_eq_abs,sq_abs] at h
    rw [← h, sqrt_sq (norm_nonneg _),hT, ← sq_lt_sq₀ (norm_nonneg x) zero_le_one,one_pow]
  have hm : MeasurePreserving f :=
    (WithLp.volume_preserving_ofLp ℝ (E (m+2))).comp T.measurePreserving
  rw [he, Measure.real,hm.measure_preimage
    (show MeasurableSet (cone (m+2) t) by unfold cone; measurability).nullMeasurableSet]
  exact cone_formula m ht hu

open Lean in
run_cmd do
  for result in [``window_volume, ``window_finite, ``polar_unit, ``align_unit, ``above_subset, ``above_measurable, ``above_volume] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
