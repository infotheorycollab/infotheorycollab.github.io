import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedLaw
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The entropy of the normalized residue is the negative relative
entropy against Haar probability. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1
local notation "H" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

noncomputable def wrapEntropy (L : ℝ) :=
  -(∫ x, wrapDensity L x * Real.log (wrapDensity L x) ∂H)

theorem wrapEntropy_interval (L : ℝ) :
    wrapEntropy L = -(∫ x in Set.Ioc (0:ℝ) 1,
      wrapDensity L (x : UnitAddCircle) * Real.log (wrapDensity L (x : UnitAddCircle))) := by
  have hv : (volume : Measure UnitAddCircle) = H := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [wrapEntropy, ← hv, ← UnitAddCircle.integral_preimage 0, zero_add]

theorem wrapEntropy_kl {L : ℝ} (hL : 0 < L) :
    klDiv ((γ).map (normalizedWrap L)) H ≠ ∞ ∧
    (klDiv ((γ).map (normalizedWrap L)) H).toReal = -wrapEntropy L := by
  let ν := (γ).map (normalizedWrap L)
  let f := fun x => ENNReal.ofReal (wrapDensity L x)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (wrapDensity_continuous L).measurable
  have hv : ν = (H).withDensity f := normalizedWrap_law hL
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (normalizedWrap_measurable L).aemeasurable).mpr inferInstance
  have hac : ν ≪ H := by rw [hv]; exact withDensity_absolutelyContinuous _ _
  have hl : llr ν H =ᵐ[ν] fun x => Real.log (wrapDensity L x) := by
    refine hac.ae_le ?_
    rw [hv]
    filter_upwards [Measure.rnDeriv_withDensity H hf] with x hx
    rw [llr,hx,show (f x).toReal = wrapDensity L x from
      ENNReal.toReal_ofReal (wrapDensity_pos hL x).le]
  have hc : Continuous (fun x => Real.log (wrapDensity L x)) :=
    (wrapDensity_continuous L).log (fun x => (wrapDensity_pos hL x).ne')
  have hi : Integrable (llr ν H) ν :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr hl.symm
  change klDiv ν H ≠ ∞ ∧ (klDiv ν H).toReal = _
  refine ⟨klDiv_ne_top hac hi,?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp),integral_congr_ae hl,hv,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    wrapEntropy,neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,show (f x).toReal = wrapDensity L x from
    ENNReal.toReal_ofReal (wrapDensity_pos hL x).le]

open Lean in
run_cmd do
  for decl in [``wrapEntropy, ``wrapEntropy_interval, ``wrapEntropy_kl] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
