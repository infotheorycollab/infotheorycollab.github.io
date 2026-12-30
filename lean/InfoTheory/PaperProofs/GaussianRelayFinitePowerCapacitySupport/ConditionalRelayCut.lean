import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.DirectInformation
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.GaussianCutInformation

/-! The relay cut after subtracting a linear prediction from the relay observation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open MimoIcConstantDof
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem shift_and_drop (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r y : Ω → ℝ) (hr : Measurable r) (hy : Measurable y) (b : ℝ → ℝ) (hb : Measurable b)
    (hKL : conditionalReferenceKL (μ.map (fun p ↦ (r p,y p))) (gaussianReal 0 1) ≠ ⊤)
    (hi : Integrable (fun p ↦ y p ^ 2) μ)
    (hs : Integrable (fun p ↦ (y p + b (r p))^2) μ) :
    observationEntropy μ r y ≤ observationEntropy μ (fun _ ↦ ()) (fun p ↦ y p + b (r p)) := by
  let P := μ.map (fun p ↦ (r p,y p))
  let Q := gaussianReal 0 1
  let f (p : ℝ × ℝ) := (p.1,p.2 + b p.1)
  have hm := hr.prodMk hy
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h := conditional_unitGaussian_entropy_translate P b hb hKL
    ((integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr hi)
    ((integrable_map_measure ((measurable_snd.comp hf).pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr hs)
  have hd := conditionalReferenceEntropy_coarsen (P.map f) Q unitGaussianCost
    (fun _ ↦ ()) measurable_const h.1
  have he : ((P.map f).map (Prod.map (fun _ ↦ ()) id)) = μ.map (fun p ↦ ((),y p + b (r p))) := by
    unfold P
    rw [Measure.map_map hf hm, Measure.map_map (by fun_prop) (hf.comp hm)]
    rfl
  rw [he] at hd
  exact h.2.symm.le.trans hd

set_option maxHeartbeats 600000 in
theorem conditional_relay_cut (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x r z : Ω → ℝ) (hx : Measurable x) (hr : Measurable r) (hz : Measurable z)
    (hInd : IndepFun (fun p ↦ (x p,r p)) z μ) (hZ : μ.map z = gaussianReal 0 1)
    (a t : ℝ) (hY : Integrable (fun p ↦ (a*x p + z p)^2) μ)
    (hS : Integrable (fun p ↦ (a * (x p + t * r p))^2) μ) :
    conditionalMutualInformation μ x (fun p ↦ a*x p + z p) r ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ∫ p, (a * (x p + t * r p))^2 ∂μ)) := by
  let u (p : Ω) := (x p,r p)
  let y (p : Ω) := a*x p + z p
  let f (p : ℝ × ℝ) := a * (p.1 + t * p.2)
  let s (p : Ω) := f (u p) + z p
  let Q := gaussianReal 0 1
  have hu : Measurable u := hx.prodMk hr
  have hy : Measurable y := (measurable_const.mul hx).add hz
  have hf : Measurable f := by unfold f; fun_prop
  have hs : Measurable s := (hf.comp hu).add hz
  have hz2 : MemLp z 2 μ := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr
    ((integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hz.aemeasurable).mp
      (by rw [hZ]; exact (memLp_id_gaussianReal 2).integrable_sq))
  have hi : Integrable (fun p ↦ s p ^ 2) μ :=
    (((memLp_two_iff_integrable_sq (hf.comp hu).aestronglyMeasurable).mpr hS).add hz2).integrable_sq
  have hYS (p) : z p + a*x p = y p := add_comm _ _
  have hSS (p) : z p + f (u p) = s p := add_comm _ _
  have h0 := conditional_unitGaussian_entropy_of_indep_shift μ (fun p ↦ (r p,x p)) z
    (hr.prodMk hx) hz (hInd.comp measurable_swap measurable_id) hZ (fun p ↦ a*p.2)
    (by fun_prop) (by simp_rw [hYS]; exact hY)
  have h1 := conditional_unitGaussian_entropy_of_indep_shift μ u z hu hz hInd hZ f hf
    (by simp_rw [hSS]; exact hi)
  dsimp only at h0 h1
  simp_rw [hYS] at h0
  simp_rw [hSS] at h1
  have hL := conditionalMutualInformation_eq_reference_entropy_difference μ x y r hx hy hr Q
    unitGaussianCost h0.1
  have hR := observation_information μ u s hu hs h1.1
  have hK := coarsen_conditioning μ (fun p ↦ (r p,x p)) y (hr.prodMk hx) hy Q
    Prod.fst measurable_fst h0.1
  let b (w : ℝ) := a*t*w
  have hE (p) : y p + b (r p) = s p := by unfold y b s f u; ring
  have hDrop := shift_and_drop μ r y hr hy b (by unfold b; fun_prop) hK hY (by simp_rw [hE]; exact hi)
  simp_rw [hE] at hDrop
  refine le_trans ?_ (mutualInformation_le_gaussian_second_moment μ u z f hu hz hf hInd hZ hS)
  apply (ENNReal.toReal_le_toReal hL.1 hR.1).mp
  rw [hL.2,hR.2]
  unfold observationEntropy
  rw [h0.2,h1.2]
  exact sub_le_sub hDrop le_rfl

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
