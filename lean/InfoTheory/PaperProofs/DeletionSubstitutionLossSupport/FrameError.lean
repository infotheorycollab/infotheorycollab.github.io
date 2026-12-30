import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BucketCompare
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory ProbabilityTheory
open Profile (Space)
open Bridge
open Tiling (roundingError weightError changeAt knotTime changesIn)
variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] [Finite α]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {n h b m : ℕ} [NeZero b]
variable {x : Word n} {q w T δ c s : ℝ} {P : Space b m}

theorem finite_comp_int (f : α → ℝ) {g : Ω → α}
    (hg : Measurable g) (hf : Measurable f) : Integrable (f ∘ g) μ := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun a => ‖f a‖)
  exact (integrable_const B).mono' (hf.comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => hB ⟨g a,rfl⟩)

theorem maxError_integrable {g : Ω → Word n} {Y : Ω → Positions b}
    (hg : Measurable g) (hy : MeasurePreserving Y μ (Profile.bridge T (knotTime δ))) :
    Integrable (fun a => maxError (roundedVector (g a) T w (knotTime δ),Y a)) μ := by
  have h₁ := finite_comp_int (μ := μ) (fun y : Word n =>
    ‖roundedVector y T w (knotTime (b:=b) δ)‖) hg (measurable_of_finite _)
  have hG : Integrable (fun z : Positions b => z) (Profile.bridge T (knotTime δ)) :=
    IsGaussian.integrable_fun_id
  have h₂ : Integrable (fun a => ‖Y a‖) μ := hy.integrable_comp_of_integrable hG.norm
  have hm : Measurable (fun a => maxError (roundedVector (g a) T w (knotTime δ),Y a)) := by
    have he : Measurable (fun z : Positions b × Positions b => maxError z) := by
      unfold maxError
      fun_prop
    exact he.comp (((measurable_of_finite (fun y : Word n =>
      roundedVector y T w (knotTime (b:=b) δ))).comp hg).prodMk hy.measurable)
  refine (h₁.add h₂).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ maxError _ from norm_nonneg _)]
  exact (maxError_le _).trans (dist_le_norm_add_norm _ _)

theorem alignmentError_integrable {g : Ω → FrameState h n} {Y : Ω → Positions b}
    (hg : Measurable g) (hy : MeasurePreserving Y μ (Profile.bridge T (knotTime δ))) :
    Integrable (fun a => alignmentError x P q w T δ c s (g a,Y a)) μ := by
  have hm : Measurable (fun a => (g a).2) := measurable_snd.comp hg
  have he := maxError_integrable (w := w) hm hy
  have hi (i : Fin n) : Integrable (fun a => changeAt x i *
    (maxError (roundedVector (g a).2 T w (knotTime δ),Y a) +
      |Tiling.residual q (knotTime δ (Tiling.cellAt b i)/T) (g a).2 i|/w)) μ := by
    refine (he.add ?_).const_mul _
    exact finite_comp_int (fun y : Word n =>
      |Tiling.residual q (knotTime δ (Tiling.cellAt b i)/T) y i|/w) hm (measurable_of_finite _)
  have hj (i : Fin b) : Integrable (fun a =>
    4 * max (c*changesIn x i - δ*Profile.intensity s (P i)) 0 * |Y a i|) μ :=
    (hy.integrable_comp_of_integrable (Profile.bridge_int _ _ i)).const_mul _
  exact ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul (4*c)).add
    (integrable_finsetSum Finset.univ (fun i _ => hj i))

end

run_cmd do
  for result in #[``finite_comp_int, ``maxError_integrable, ``alignmentError_integrable] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
