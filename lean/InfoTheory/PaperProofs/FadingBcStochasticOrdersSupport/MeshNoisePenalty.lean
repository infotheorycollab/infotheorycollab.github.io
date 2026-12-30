import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MoreCapable

/-! The first term of the mesh perturbation estimate via I–MMSE.
The derivative of information at positive gain is bounded by 1/s. -/

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem mesh_noise_penalty (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hv : Integrable (fun x => ‖x‖^2) ν)
    {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hη' : η < 1) :
    complexGainInformationReal ν (s/(1-η)) ≤
      complexGainInformationReal ν s - Real.log (1-η) := by
  have h₁ : 0 < 1-η := sub_pos.mpr hη'
  rcases hs.eq_or_lt with he|hs'
  · subst s
    rw [zero_div]
    linarith only [Real.log_nonpos h₁.le (sub_le_self 1 hη.le)]
  let f := complexGainInformationReal ν
  let d := fun x => (complexGainMMSE ν x).toReal
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt f (d x) x :=
    (complexGainInformation_hasDerivWithinAt hImmse ν hv (le_of_lt hx)).2.hasDerivAt
      (Ici_mem_nhds hx)
  have hmono : MonotoneOn (Real.log - f) (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x⁻¹ - d x) (convex_Ioi 0)
    · intro x hx
      exact ((Real.hasDerivAt_log (ne_of_gt hx)).sub (hd x hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      exact ((Real.hasDerivAt_log hx'.ne').sub (hd x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      apply sub_nonneg.mpr
      refine (complexGainMMSE_le_optimalLinearRisk ν hv hx'.le).trans ?_
      have hp : 0 ≤ ∫ y, ‖y‖^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
      rw [← one_div,div_le_div_iff₀ (by positivity) hx']
      linarith
  have hl : s ≤ s/(1-η) := (le_div_iff₀ h₁).mpr (by nlinarith)
  have h := hmono hs' (hs'.trans_le hl) hl
  rw [Pi.sub_apply,Pi.sub_apply,Real.log_div hs'.ne' h₁.ne'] at h
  change f _ ≤ f _ - _
  linarith only [h]

open Lean in
run_cmd do
  let decl := ``mesh_noise_penalty
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
