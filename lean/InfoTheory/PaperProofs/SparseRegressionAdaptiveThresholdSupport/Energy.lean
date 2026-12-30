import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Model
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianEnergy

/-! Two-sided chi-square tail with the paper's constant and the law of `X v`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

/-- The symmetric chi-square bound of Appendix A, valid for every `u > 0`. -/
theorem chiSquare_two_sided {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    (gaussianRows n).real {x | u ≤ |rowEnergy x / n - 1|} ≤
      2 * exp (-((n : ℝ)/8 * min (u^2) u)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hup : (gaussianRows n).real {x | (n : ℝ)*(1+u) ≤ rowEnergy x} ≤
      exp (-((n : ℝ)/8 * min (u^2) u)) := by
    refine (gaussianRows_energy_upper n hu).trans (exp_le_exp.mpr ?_)
    have h1 : 0 < 4*(1+u) := by positivity
    have h2 : min (u^2) u / 8 ≤ u^2/(4*(1+u)) := by
      rw [div_le_div_iff₀ (by norm_num) h1]
      rcases le_total u 1 with h | h
      · nlinarith [min_le_left (u^2) u, mul_le_mul_of_nonneg_right (min_le_left (u^2) u) h1.le,
          mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)]
      · nlinarith [mul_le_mul_of_nonneg_right (min_le_right (u^2) u) h1.le,
          mul_nonneg hu.le (sub_nonneg.mpr h)]
    have h3 := mul_le_mul_of_nonneg_left h2 hnR.le
    have e1 : -(n : ℝ)*u^2/(4*(1+u)) = -((n : ℝ)*(u^2/(4*(1+u)))) := by ring
    rw [e1]
    linarith
  have hlow : (gaussianRows n).real {x | rowEnergy x ≤ (n : ℝ)*(1-u)} ≤
      exp (-((n : ℝ)/8 * min (u^2) u)) := by
    have hnonneg : ∀ x : Fin n → ℝ, 0 ≤ rowEnergy x := fun x => sum_nonneg fun i _ => sq_nonneg _
    rcases lt_trichotomy u 1 with h | h | h
    · refine (gaussianRows_energy_lower n ⟨hu, h⟩).trans (exp_le_exp.mpr ?_)
      have := mul_le_mul_of_nonneg_left (min_le_left (u^2) u) hnR.le
      nlinarith [mul_nonneg hnR.le (sq_nonneg u)]
    · subst h
      have hsub : {x : Fin n → ℝ | rowEnergy x ≤ (n : ℝ)*(1-1)} ⊆
          {x | rowEnergy x ≤ (n : ℝ)*(1-3/4)} := by
        intro x hx
        simp only [Set.mem_setOf_eq] at hx ⊢
        linarith
      refine (measureReal_mono hsub).trans
        ((gaussianRows_energy_lower n ⟨by norm_num, by norm_num⟩).trans (exp_le_exp.mpr ?_))
      norm_num
      linarith
    · have he : {x : Fin n → ℝ | rowEnergy x ≤ (n : ℝ)*(1-u)} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact (mul_neg_of_pos_of_neg hnR (by linarith)).trans_le (hnonneg x)
      rw [he, measureReal_empty]
      positivity
  have hsub : {x : Fin n → ℝ | u ≤ |rowEnergy x / n - 1|} ⊆
      {x | (n : ℝ)*(1+u) ≤ rowEnergy x} ∪ {x | rowEnergy x ≤ (n : ℝ)*(1-u)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h | h
    · left
      have := (le_div_iff₀ hnR).mp (show 1+u ≤ rowEnergy x / n by linarith)
      linarith
    · right
      have := (div_le_iff₀ hnR).mp (show rowEnergy x / n ≤ 1-u by linarith)
      linarith
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem measurable_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) : Measurable (fun r : ι → ℝ => ∑ j, r j * v j) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _

private theorem stdGaussian_inner_unit {ι : Type*} [Fintype ι] {w : EuclideanSpace ℝ ι} (hw : ‖w‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (innerSL ℝ w) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hw]
  norm_num

/-- A unit-norm combination of independent standard normals is standard normal. -/
theorem map_dot_unit {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∑ j, v j ^ 2 = 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun r => ∑ j, r j * v j) =
      gaussianReal 0 1 := by
  have hw : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [hv]
  have h1 := stdGaussian_inner_unit hw
  have he : (fun r : ι → ℝ => ∑ j, r j * v j) =
      (innerSL ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ ι)) ∘ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
    funext r
    simp [PiLp.inner_apply]
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  rw [he, ← Measure.map_map (innerSL ℝ _).continuous.measurable hm, map_pi_eq_stdGaussian]
  exact h1

/-- For a unit vector `v`, the coordinates of `X v` are independent standard normals. -/
theorem map_design_mulVec {n p : ℕ} {v : Fin p → ℝ} (hv : ∑ j, v j ^ 2 = 1) :
    (designMeasure n p).map (fun X => X.mulVec v) = gaussianRows n := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)
    (f := fun _ => fun r : Fin p → ℝ => ∑ j, r j * v j) (fun _ => (measurable_dot v).aemeasurable)
  simp_rw [map_dot_unit hv] at h
  exact h

theorem measurable_mulVec {n p : ℕ} (v : Fin p → ℝ) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ => X.mulVec v) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold Matrix.mulVec dotProduct
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul_const _

theorem norm_designApply_sq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    ‖designApply X v‖^2 = rowEnergy (X.mulVec v) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Concentration of `‖X v‖^2 / n` about one for a fixed unit vector. -/
theorem design_energy_tail {n p : ℕ} (hn : 0 < n) {v : Fin p → ℝ} (hv : ∑ j, v j ^ 2 = 1)
    {u : ℝ} (hu : 0 < u) :
    (designMeasure n p).real {X | u ≤ |‖designApply X v‖^2 / n - 1|} ≤
      2 * exp (-((n : ℝ)/8 * min (u^2) u)) := by
  have hm : MeasurableSet {x : Fin n → ℝ | u ≤ |rowEnergy x / n - 1|} :=
    measurableSet_le measurable_const (by unfold rowEnergy; fun_prop)
  have h := chiSquare_two_sided hn hu
  rw [← map_design_mulVec hv, map_measureReal_apply (measurable_mulVec v) hm] at h
  simp only [norm_designApply_sq]
  exact h

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
