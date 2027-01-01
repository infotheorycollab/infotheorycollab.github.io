module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Scaling a Gamma variable by a positive constant divides its rate by that constant. -/
theorem gammaMeasure_map_pos_mul {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    (gammaMeasure a r).map (fun x => c * x) = gammaMeasure a (r / c) := by
  let e := MeasurableEquiv.mulLeft₀ c hc.ne'
  have hvol : (volume : Measure ℝ).map e = ENNReal.ofReal c⁻¹ • volume := by
    rw [MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left hc.ne', abs_of_nonneg (by positivity)]
  have hp : Measurable (fun y => gammaPDF a r (e.symm y)) :=
    (measurable_gammaPDFReal a r).ennreal_ofReal.comp e.symm.measurable
  have hmp : MeasurePreserving e volume (volume.map e) := ⟨e.measurable, rfl⟩
  change (gammaMeasure a r).map e = _
  ext s hs
  rw [gammaMeasure, gammaMeasure, Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  have H := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun y => gammaPDF a r (e.symm y)) s
  simp only [e.symm_apply_apply] at H
  rw [H, hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hp]
  refine setLIntegral_congr_fun hs fun y _ => ?_
  have he : e.symm y = c⁻¹ * y := rfl
  rw [he]
  by_cases hy : 0 ≤ y
  · rw [gammaPDF_eq, ite_eq_left (mul_nonneg (by positivity) hy), gammaPDF_eq, ite_eq_left hy,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hr.le hc.le, Real.mul_rpow (by positivity) hy, Real.inv_rpow hc.le,
      Real.rpow_sub_one hc.ne']
    have heq : r * (c⁻¹ * y) = (r / c) * y := by ring
    rw [heq]
    field_simp [hc.ne', (Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hc a).ne']
  · rw [gammaPDF_of_neg (mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hy)),
      gammaPDF_of_neg (lt_of_not_ge hy), mul_zero]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
