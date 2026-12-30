import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveGaussianScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoReservedSmoothing
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalTranslation
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem mimoReservedCross_flat_eq_translate {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) :
    (mimoReservedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm =
      (conditionalTranslate (((mimoSmoothedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm).prod
        (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) (1/4))) id).snd := by
  let r := mimoQuadratureCount N
  let e := blockUnflatten n r
  let S := mimoSmoothedCrossLaw code H j δ
  let G := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r => gaussianReal 0 1))
  let f := fun z : Fin n → Fin r → ℝ => e.symm z
  let g := fun z : Fin n → Fin r → ℝ => e.symm (fun t i => (1/2 : ℝ)*z t i)
  have hf : Measurable f := e.symm.measurable
  have hg : Measurable g := by unfold g; fun_prop
  have hgm : G.map g = vectorGaussian (0 : Fin (n*r) → ℝ) (1/4) := by
    unfold g
    rw [show (fun z : Fin n → Fin r → ℝ => e.symm (fun t i => (1/2 : ℝ)*z t i)) = e.symm ∘ (fun z t i => (1/2 : ℝ)*z t i) from rfl,
      ← Measure.map_map e.symm.measurable (by fun_prop), mimoQuarterNoise_law,
      ← blockUnflatten_gaussian (v := (1/4 : ℝ≥0)), Measure.map_map e.symm.measurable e.measurable,
      e.symm_comp_self, Measure.map_id]
  have hp := Measure.map_prod_map S G hf hg
  rw [hgm] at hp
  unfold mimoReservedCrossLaw conditionalTranslate Measure.snd
  change ((S.prod G).map (fun z t i => z.1 t i + (1/2 : ℝ)*z.2 t i)).map e.symm = _
  change _ = Measure.map Prod.snd (Measure.map (fun z => (z.1,z.2+z.1)) ((S.map f).prod (vectorGaussian (0 : Fin (n*r) → ℝ) (1/4))))
  rw [hp, Measure.map_map e.symm.measurable (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop), Measure.map_map (by fun_prop) (hf.prodMap hg)]
  congr 1
  funext z
  change e.symm (fun t i => z.1 t i + (1/2 : ℝ) * z.2 t i) = e.symm (fun t i => (1/2 : ℝ)*z.2 t i) + e.symm z.1
  funext i
  simp [blockFlatten_apply, e, add_comm]

open Lean in
run_cmd do
  for decl in #[``mimoReservedCross_flat_eq_translate] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
