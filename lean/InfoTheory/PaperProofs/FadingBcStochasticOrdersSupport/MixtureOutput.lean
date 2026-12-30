import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureMoments

/-! The actual output of a finite input shifted by standard complex
Gaussian noise in real coordinates. -/

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

noncomputable def fadingTableLaw (p : I → ℝ) (x : I → ℂ) : Measure ℂ :=
  Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (x i)

theorem fadingTableLaw_probability {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (x : I → ℂ) : IsProbabilityMeasure (fadingTableLaw p x) := by
  constructor
  simp [fadingTableLaw,Measure.sum_apply_of_countable,tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hp']

noncomputable def tablePlaneJoint (p : I → ℝ) (x : I → ℂ) (s : ℝ) :=
  conditionalTranslate ((fadingTableLaw p x).prod
    (vectorGaussian (0 : Fin 2 → ℝ) (1/2))) (fun a => Real.sqrt s • planeParts a)

private theorem plane_shift (m : Fin 2 → ℝ) :
    (vectorGaussian (0 : Fin 2 → ℝ) (1/2)).map (fun y => y + m) =
      vectorGaussian m (1/2) := by
  unfold vectorGaussian
  change Measure.map (fun y : Fin 2 → ℝ => fun j => y j + m j) _ = _
  rw [Measure.pi_map_pi (fun j => (by fun_prop : Measurable (fun z : ℝ => z + m j)).aemeasurable)]
  congr 1
  funext j
  simp [gaussianReal_map_add_const]

private theorem tablePlane_row (x : ℂ) (r : ℝ≥0∞) (d : ℂ → Fin 2 → ℝ) (hd : Measurable d) :
    ((r • Measure.dirac x).prod (vectorGaussian (0 : Fin 2 → ℝ) (1/2))).map
      (fun z => z.2 + d z.1) = r • vectorGaussian (d x) (1/2) := by
  rw [Measure.prod_smul_left,Measure.map_smul r (show Measurable (fun z : ℂ × (Fin 2 → ℝ) => z.2 + d z.1) by fun_prop).aemeasurable,Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  exact congrArg (fun ν => r • ν) (plane_shift (d x))

theorem tablePlaneJoint_snd (p : I → ℝ) (x : I → ℂ) (s : ℝ) :
    (tablePlaneJoint p x s).snd =
      Measure.sum (fun i => ENNReal.ofReal (p i) •
        vectorGaussian (Real.sqrt s • planeParts (x i)) (1/2)) := by
  let d := fun a => Real.sqrt s • planeParts a
  have hm : Measurable d := planeParts.measurable.const_smul (Real.sqrt s)
  have hg : Measurable (fun z : ℂ × (Fin 2 → ℝ) => (z.1,z.2 + d z.1)) := by fun_prop
  unfold tablePlaneJoint conditionalTranslate
  rw [Measure.snd,Measure.map_map measurable_snd hg]
  change ((fadingTableLaw p x).prod _).map (fun z => z.2 + d z.1) = _
  rw [fadingTableLaw,Measure.prod_sum_left,Measure.map_sum (show Measurable (fun z : ℂ × (Fin 2 → ℝ) => z.2 + d z.1) by fun_prop).aemeasurable]
  exact congrArg Measure.sum (funext fun i => tablePlane_row (x i) (ENNReal.ofReal (p i)) d hm)

theorem tablePlaneJoint_density {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (x : I → ℂ) (s : ℝ) :
    (tablePlaneJoint p x s).snd =
      volume.withDensity (fun y => ENNReal.ofReal (Real.pi⁻¹ * finitePlaneMixture p (planeParts ∘ x) s y)) := by
  let b := fun i => Real.sqrt s • planeParts (x i)
  let f := fun i => ENNReal.ofReal (p i) • (fun y => ENNReal.ofReal (vectorGaussianPDF (b i) (1/2) y))
  have hf (i) : Measurable (f i) := by unfold f vectorGaussianPDF; fun_prop
  have he : (fun y => ENNReal.ofReal (Real.pi⁻¹ * finitePlaneMixture p (planeParts ∘ x) s y)) =
      ∑' i, f i := by
    rw [tsum_fintype]
    funext y
    rw [finitePlaneMixture,Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (f := fun i => Real.pi⁻¹ * (p i * fadingPlaneBump 1 (Real.sqrt s • (planeParts ∘ x) i) y)) (fun i _ => mul_nonneg (by positivity)
        (mul_nonneg (hp i) (Real.exp_pos _).le)),Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (hp i),
      fadingPlaneBump_pdf _ (show (0:ℝ≥0)<1/2 by norm_num),NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_ofNat,Function.comp_apply,b]
    rw [show 2*Real.pi*(1/2) = Real.pi by ring,show (2*(1/2:ℝ))⁻¹ = 1 by norm_num,mul_left_comm]
  rw [tablePlaneJoint_snd,he,withDensity_tsum hf]
  congr 1
  funext i
  unfold f
  rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top,vectorGaussian_eq_withDensity _ (by norm_num)]

open Lean in
run_cmd do
  for decl in [``fadingTableLaw,``fadingTableLaw_probability,``tablePlaneJoint,
      ``tablePlaneJoint_snd,``tablePlaneJoint_density] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
