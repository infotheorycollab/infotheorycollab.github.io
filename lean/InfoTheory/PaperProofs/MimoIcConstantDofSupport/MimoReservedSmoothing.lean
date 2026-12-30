import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedFlatBounds

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoSmoothedCrossJoint {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) :
    Measure (Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) :=
  (mimoSmoothedCrossLaw code H j δ).map (fun x => ((),x))

instance mimoSmoothedCrossJoint_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) :
    IsProbabilityMeasure (mimoSmoothedCrossJoint code H j δ) := by
  unfold mimoSmoothedCrossJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem mimoQuarterNoise_law {n r : ℕ} :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r => gaussianReal 0 1))).map
      (fun z t i => (1/2 : ℝ) * z t i) =
      Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) (1/4)) := by
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : Fin r → ℝ => fun i => (1/2 : ℝ)*z i)).aemeasurable)]
  congr 1
  funext t
  unfold vectorGaussian
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : ℝ => (1/2 : ℝ)*z)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    norm_num

theorem mimoReservedCrossLaw_eq_smoothed {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) :
    mimoReservedCrossLaw code H j δ = (smoothedBlockJoint (mimoSmoothedCrossJoint code H j δ) (1/4)).snd := by
  unfold mimoReservedCrossLaw smoothedBlockJoint mimoSmoothedCrossJoint Measure.snd
  let S := mimoSmoothedCrossLaw code H j δ
  let G := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1))
  let q : (Fin n → Fin (mimoQuadratureCount N) → ℝ) → _ := fun z t i => (1/2 : ℝ)*z t i
  have hq : Measurable q := by unfold q; fun_prop
  have hp := Measure.map_prod_map S G (show Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => ((),x)) by fun_prop) hq
  rw [mimoQuarterNoise_law] at hp
  rw [hp, Measure.map_map measurable_snd (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  for decl in #[``mimoSmoothedCrossJoint_probability, ``mimoQuarterNoise_law, ``mimoReservedCrossLaw_eq_smoothed] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
