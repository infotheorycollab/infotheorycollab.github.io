import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoSmoothedCrossMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoResidualCleanJoint {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ)
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) :
    Measure ((Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) :=
  ((mimoResidualOutputLaw (n := n) B).prod (mimoSmoothedCrossLaw code H j δ)).map
    (fun z => (z.1,z.1+z.2))

instance mimoResidualCleanJoint_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ)
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) :
    IsProbabilityMeasure (mimoResidualCleanJoint code H j δ B) := by
  unfold mimoResidualCleanJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem mimoResidualCleanJoint_moments {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ)
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ)
    (t : Fin n) (i : Fin (mimoQuadratureCount N)) :
    Integrable (fun z => (z.2 t i)^2) (mimoResidualCleanJoint code H j δ B) := by
  let μ := mimoResidualOutputLaw (n := n) B
  let ν := mimoSmoothedCrossLaw code H j δ
  have h1 := (mimoResidualOutputLaw_moments B t i).comp_fst ν
  have h2 := (mimoSmoothedCrossLaw_moments code H j δ hδ t i).comp_snd μ
  have m1 : MemLp (fun z : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => z.1 t i) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 h1
  have m2 : MemLp (fun z : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => z.2 t i) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 h2
  unfold mimoResidualCleanJoint
  apply (integrable_map_measure (show AEStronglyMeasurable
    (fun z : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) _ from
      (show Measurable (fun z : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t i)^2) by fun_prop).aestronglyMeasurable)
    (by fun_prop : Measurable (fun z : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.1,z.1+z.2))).aemeasurable).2
  simpa [Function.comp_def] using (m1.add m2).integrable_sq

theorem mimoResidualShift_eq_smoothed {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ)
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) :
    blockIndependentShift (mimoResidualOutputLaw (n := n) B) (mimoReservedCrossLaw code H j δ) id =
      smoothedBlockJoint (mimoResidualCleanJoint code H j δ B) (1/4) := by
  let μ := mimoResidualOutputLaw (n := n) B
  let ν := mimoSmoothedCrossLaw code H j δ
  let G := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1))
  let q : (Fin n → Fin (mimoQuadratureCount N) → ℝ) → _ := fun z t i => (1/2 : ℝ) * z t i
  let a : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) → _ := fun z => z.1 + q z.2
  let b : (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) → _ := fun z => (z.1,z.1+z.2)
  have hq : Measurable q := by unfold q; fun_prop
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have h1 := Measure.map_prod_map μ (ν.prod G) measurable_id ha
  rw [Measure.map_id] at h1
  have h2 := Measure.map_prod_map (μ.prod ν) G hb hq
  unfold blockIndependentShift mimoReservedCrossLaw smoothedBlockJoint mimoResidualCleanJoint
  rw [← mimoQuarterNoise_law]
  change (μ.prod ((ν.prod G).map a)).map _ = (((μ.prod ν).map b).prod (G.map q)).map _
  rw [h1, Measure.map_map (by fun_prop) (measurable_id.prodMap ha), h2,
    Measure.map_map (by fun_prop) (hb.prodMap hq), Measure.prodAssoc_prod.symm,
    Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext z
  dsimp [Function.comp_def, Prod.map, a, b, q]
  congr 1
  change (z.1.2 + (fun t i => (1/2 : ℝ) * z.2 t i)) + z.1.1 =
    (z.1.1 + z.1.2) + (fun t i => (1/2 : ℝ) * z.2 t i)
  abel

open Lean in
run_cmd do
  for decl in #[``mimoResidualCleanJoint_probability, ``mimoResidualCleanJoint_moments, ``mimoResidualShift_eq_smoothed] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
