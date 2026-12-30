import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameResample
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open scoped ENNReal
variable {α Ω Ω' : Type} [Fintype α] [MeasurableSpace Ω] [MeasurableSpace Ω']

def finiteMix (P : ProbDist α) (M : α → Measure Ω) : Measure Ω :=
  ∑ i, ENNReal.ofReal (P.pmf i) • M i

theorem finiteMix_apply (P : ProbDist α) (M : α → Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) :
    finiteMix P M s = ∑ i, ENNReal.ofReal (P.pmf i) * M i s := by
  classical
  unfold finiteMix
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Measure.add_apply,
    Measure.smul_apply,ih,smul_eq_mul]

theorem mix_integrable (P : ProbDist α) (M : α → Measure Ω) {f : Ω → ℝ}
    (hi : ∀ i, Integrable f (M i)) : Integrable f (finiteMix P M) :=
  integrable_finsetSum_measure.mpr fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top

theorem mix_integral (P : ProbDist α) (M : α → Measure Ω) {f : Ω → ℝ}
    (hi : ∀ i, Integrable f (M i)) :
    ∫ x, f x ∂finiteMix P M = ∑ i, P.pmf i * ∫ x, f x ∂M i := by
  unfold finiteMix
  rw [integral_finsetSum_measure (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (P.nonneg i),smul_eq_mul]

theorem mix_probability (P : ProbDist α) (M : α → Measure Ω)
    (h : ∀ i, IsProbabilityMeasure (M i)) : IsProbabilityMeasure (finiteMix P M) := by
  letI (i : α) : IsProbabilityMeasure (M i) := h i
  constructor
  rw [finiteMix_apply P M MeasurableSet.univ]
  simp only [measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.nonneg i),
    P.sum_one,ENNReal.ofReal_one]

theorem mix_map (P : ProbDist α) (M : α → Measure Ω) {f : Ω → Ω'} (hf : Measurable f) :
    (finiteMix P M).map f = finiteMix P (fun i => (M i).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs,finiteMix_apply P M (hf hs),finiteMix_apply P _ hs]
  exact Finset.sum_congr rfl fun i _ => by rw [Measure.map_apply hf hs]

end

run_cmd do
  for result in #[``finiteMix_apply, ``mix_integrable, ``mix_integral, ``mix_probability, ``mix_map] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
