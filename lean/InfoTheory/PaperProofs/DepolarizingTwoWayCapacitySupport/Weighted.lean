import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Densities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric
open scoped ENNReal ComplexConjugate

def law (a : ℝ) (f : ℂ → ℝ) := (circleLaw.withDensity
  (fun z => ENNReal.ofReal (f z))).map (coord a)

variable {a x : ℝ} {f : ℂ → ℝ} {g : ℝ → ℝ}

theorem coord_meas (a : ℝ) : Measurable (coord a) := by unfold coord;fun_prop

theorem law_lift (hf : Measurable f) {p : ℝ → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ z ∂circleLaw, p (coord a z)) : ∀ᵐ x ∂law a f, p x := by
  rw [law,ae_map_iff (coord_meas a).aemeasurable hp,ae_withDensity_iff hf.ennreal_ofReal]
  exact h.mono fun _ hz _ => hz

theorem law_mem (ha : 1 < a) (hf : Measurable f) :
    ∀ᵐ x ∂law a f, x ∈ Set.Icc (1:ℝ) (a^2) := by
  apply law_lift hf measurableSet_Icc
  exact circle_mem.mono fun z hz => coord_mem ha (by simpa [mem_sphere] using hz)

theorem law_avoid (ha : 1 < a) (hf : Measurable f) (x : ℝ) :
    ∀ᵐ y ∂law a f, y ≠ x := by
  by_cases hx : x ∈ Set.Icc (1:ℝ) (a^2)
  · obtain ⟨w,hw,rfl⟩ := coord_preimage ha hx
    apply law_lift hf (measurableSet_eq_fun measurable_id measurable_const).compl
    filter_upwards [circle_mem,circle_avoid w,circle_avoid (conj w)] with z hz hn hm
    have he := projected_distance ha (by simpa [mem_sphere] using hz : ‖z‖ = 1) hw
    have h₁ : 0 < a^2-1 := by nlinarith
    have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have h₃ := norm_pos_iff.mpr (sub_ne_zero.mpr hm)
    exact (sub_ne_zero.mp (abs_pos.mp (he.symm ▸ (by positivity : 0 < (a^2-1)/4*‖z-w‖*‖z-conj w‖)))).symm
  exact (law_mem ha hf).mono fun y hy h => hx (h ▸ hy)

theorem law_integrable (hf : Measurable f) (hn : ∀ᵐ z ∂circleLaw, 0 ≤ f z)
    (hg : Measurable g) (h : Integrable (fun z => f z * g (coord a z)) circleLaw) :
    Integrable g (law a f) := by
  rw [law,integrable_map_measure hg.aestronglyMeasurable (coord_meas a).aemeasurable,
    integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact h.congr (hn.mono fun z hz => by simp [ENNReal.toReal_ofReal hz])

theorem law_int (hf : Measurable f) (hn : ∀ᵐ z ∂circleLaw, 0 ≤ f z) (hg : Measurable g) :
    ∫ x, g x ∂law a f = ∫ z, f z * g (coord a z) ∂circleLaw := by
  rw [law,integral_map (coord_meas a).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hn.mono fun z hz => by simp [ENNReal.toReal_ofReal hz])

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.coord_meas, ``Carleman.law_lift, ``Carleman.law_mem, ``Carleman.law_avoid, ``Carleman.law_integrable, ``Carleman.law_int] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
