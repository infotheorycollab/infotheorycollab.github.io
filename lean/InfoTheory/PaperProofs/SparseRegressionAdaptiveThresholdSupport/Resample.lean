import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Energy
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.StandardGaussianTail

/-! Replacing one column by an independent standard normal column leaves the design
law unchanged. This is the exact independence used for null columns. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
open InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n p : ℕ}

/-- Replace column `j` of `X` by `x`. -/
def replaceColumn (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ := fun i => Function.update (X i) j (x i)

private theorem row_resample (j : Fin p) :
    MeasurePreserving (fun q : (Fin p → ℝ) × ℝ => Function.update q.1 j q.2)
      ((Measure.pi fun _ : Fin p => gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin p => gaussianReal 0 1) := by
  have hm : Measurable (fun q : (Fin p → ℝ) × ℝ => Function.update q.1 j q.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · have hh : (fun q : (Fin p → ℝ) × ℝ => Function.update q.1 j q.2 i) = fun q => q.1 i := by
        funext q; simp [h]
      rw [hh]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun q : (Fin p → ℝ) × ℝ => Function.update q.1 j q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s j Set.univ)) ×ˢ (s j) := by
    ext ⟨x, c⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h2
      · simpa [hi] using h1 i
  rw [he, Measure.prod_prod, Measure.pi_pi]
  rw [← mul_prod_erase univ (fun i => gaussianReal 0 1 (Function.update s j Set.univ i)) (mem_univ j),
    ← mul_prod_erase univ (fun i => gaussianReal 0 1 (s i)) (mem_univ j)]
  rw [Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- Resampling one column preserves the design law. -/
theorem design_resample (j : Fin p) :
    MeasurePreserving (fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) => replaceColumn j q.1 q.2)
      ((designMeasure n p).prod (gaussianRows n)) (designMeasure n p) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow (Fin p → ℝ) ℝ (Fin n)
    (fun _ => Measure.pi fun _ : Fin p => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have h2 := measurePreserving_pi
    (fun _ : Fin n => (Measure.pi fun _ : Fin p => gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)
    (fun _ => row_resample j)
  exact h2.comp h1.symm

theorem measurable_columnScore_pair (j : Fin p) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × Obs n => columnScore q.1 q.2 j) := by
  unfold columnScore
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × Obs n => q.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × Obs n => q.2 i) := by fun_prop
  exact h1.mul h2

/-- A fixed nonzero direction: the normalized correlation with a fresh column is standard normal. -/
theorem fresh_column_tail {r : Obs n} (hr : r ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianRows n) {x | t * ‖r‖ ≤ ∑ i, x i * r i} ≤ ENNReal.ofReal (exp (-t^2/2)) := by
  have hp : 0 < ‖r‖ := norm_pos_iff.mpr hr
  let v : Fin n → ℝ := fun i => r i / ‖r‖
  have hv : ∑ i, v i ^ 2 = 1 := by
    simp only [v, div_pow]
    rw [← sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self (by positivity)]
  have he : {x : Fin n → ℝ | t * ‖r‖ ≤ ∑ i, x i * r i} =
      (fun x : Fin n → ℝ => ∑ i, x i * v i) ⁻¹' Set.Ici t := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici, v]
    rw [← le_div_iff₀ hp, sum_div]
    simp only [mul_div_assoc]
  have h := map_dot_unit hv
  change (gaussianRows n).map _ = _ at h
  rw [he, ← Measure.map_apply (measurable_dot v) measurableSet_Ici, h]
  have h2 := standard_gaussian_tail_upper t
  rw [max_eq_left ht] at h2
  unfold standardGaussianTail at h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) (Set.Ici t))]
  exact ENNReal.ofReal_le_ofReal h2

/-- A null column tested against a direction that does not depend on it passes the
test at level `t` with probability at most `exp(-t²/2)`. -/
theorem null_column_test (σ : ℝ) (j : Fin p) (f : Sample n p → Obs n) (hf : Measurable f)
    (hind : ∀ X x z, f (replaceColumn j X x, z) = f (X, z)) {t : ℝ} (ht : 0 ≤ t) :
    (regressionMeasure n p σ).real {ω | f ω ≠ 0 ∧ t * ‖f ω‖ ≤ columnScore ω.1 (f ω) j} ≤
      exp (-t^2/2) := by
  let A : Set (Sample n p) := {ω | f ω ≠ 0 ∧ t * ‖f ω‖ ≤ columnScore ω.1 (f ω) j}
  have hA : MeasurableSet A := by
    have h0 : MeasurableSet {ω : Sample n p | f ω = 0} := hf (measurableSet_singleton 0)
    refine h0.compl.inter (measurableSet_le (f := fun ω => t * ‖f ω‖)
      (g := fun ω => columnScore ω.1 (f ω) j) ?_ ?_)
    · exact (measurable_norm.comp hf).const_mul t
    · have hpair : Measurable (fun ω : Sample n p => (ω.1, f ω)) := measurable_fst.prodMk hf
      exact (measurable_columnScore_pair j).comp hpair
  have hbound : regressionMeasure n p σ A ≤ ENNReal.ofReal (exp (-t^2/2)) := by
    unfold regressionMeasure
    rw [Measure.prod_apply_symm hA]
    have hz (z : Obs n) : designMeasure n p ((fun X => (X, z)) ⁻¹' A) ≤
        ENNReal.ofReal (exp (-t^2/2)) := by
      have hAz : MeasurableSet ((fun X : Matrix (Fin n) (Fin p) ℝ => (X, z)) ⁻¹' A) :=
        measurable_prodMk_right hA
      have hpre := (design_resample (n := n) j).measure_preimage hAz.nullMeasurableSet
      rw [← hpre, Measure.prod_apply ((design_resample (n := n) j).measurable hAz)]
      have hX (X : Matrix (Fin n) (Fin p) ℝ) :
          gaussianRows n (Prod.mk X ⁻¹' ((fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) =>
            replaceColumn j q.1 q.2) ⁻¹' ((fun X => (X, z)) ⁻¹' A))) ≤
          ENNReal.ofReal (exp (-t^2/2)) := by
        have hs : Prod.mk X ⁻¹' ((fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) =>
            replaceColumn j q.1 q.2) ⁻¹' ((fun X => (X, z)) ⁻¹' A)) =
            {x | f (X, z) ≠ 0 ∧ t * ‖f (X, z)‖ ≤ ∑ i, x i * (f (X, z)) i} := by
          ext x
          simp only [A, Set.mem_preimage, Set.mem_setOf_eq, hind, columnScore, replaceColumn,
            Function.update_self]
        rw [hs]
        by_cases h0 : f (X, z) = 0
        · simp [h0]
        · refine le_trans (measure_mono ?_) (fresh_column_tail h0 ht)
          exact fun x hx => hx.2
      calc _ ≤ ∫⁻ _X, ENNReal.ofReal (exp (-t^2/2)) ∂(designMeasure n p) := lintegral_mono hX
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    calc _ ≤ ∫⁻ _z, ENNReal.ofReal (exp (-t^2/2)) ∂(noiseMeasure n σ) := lintegral_mono hz
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hbound

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
