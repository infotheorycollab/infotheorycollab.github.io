import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CovarianceMaximum
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MomentRepresentation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module ProbabilityTheory Weak Ent
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q : Measure E} [IsProbabilityMeasure Q]

theorem moment_strict_of_density (hQ : finiteLaw Q)
    {C : E →L[ℝ] E} (hC : Moments Q C) {v : E} (hv : v ≠ 0) :
    0 < ⟪v,C v⟫ := by
  let L := innerSL ℝ v
  let K := L.toLinearMap.ker
  have hK : K ≠ ⊤ := by
    intro he
    have hm : v ∈ K := by rw [he]; simp
    have hz : ⟪v,v⟫ = 0 := hm
    exact (real_inner_self_pos.mpr hv).ne' hz
  have hvol := Measure.addHaar_submodule (volume : Measure E) K hK
  have hzero : Q K = 0 := hQ.1.1 hvol
  have hv₂ : MemLp (fun x => ⟪v,x⟫) 2 Q :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hQ.2).const_inner v
  have hnonneg : 0 ≤ ⟪v,C v⟫ := by
    rw [← hC.project]
    exact integral_nonneg fun _ => sq_nonneg _
  by_contra! hbad
  have hz : (∫ x, ⟪v,x⟫^2 ∂Q) = 0 := by rw [hC.project,hbad.antisymm hnonneg]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv₂.integrable_sq).mp hz
  have hmem : ∀ᵐ x ∂Q, x ∈ K := by
    filter_upwards [hae] with x hx
    change ⟪v,x⟫ = 0
    change ⟪v,x⟫^2 = 0 at hx
    nlinarith
  have hcompl : Q ((K : Set E)ᶜ) = 0 := mem_ae_iff.mp hmem
  have hmeas : MeasurableSet (K : Set E) := measurableSet_eq_fun L.continuous.measurable measurable_const
  have hall := measure_add_measure_compl (μ := Q) hmeas
  rw [hzero,hcompl,add_zero,measure_univ] at hall
  exact zero_ne_one hall

theorem positive_centered_covariance (hQ : finiteLaw Q) :
    ∃ S : E ≃ₗ[ℝ] E, S.toLinearMap.IsPositive ∧
      Moments (center Q) S.toLinearMap.toContinuousLinearMap ∧
        0 < LinearMap.trace ℝ E S.toLinearMap := by
  have hf := (center_entropy hQ).1
  let C := covarianceOperator (center Q)
  have hC : Moments (center Q) C :=
    canonical_moments ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hf.2)
  have hpos (v : E) (hv : v ≠ 0) : 0 < ⟪v,C v⟫ := moment_strict_of_density hf hC hv
  obtain ⟨S,hS⟩ := equiv_of_strict_positive (J := C.toLinearMap) hpos
  refine ⟨S,by rw [hS]; exact moment_pos hC,by rw [hS]; exact hC,?_⟩
  let b := stdOrthonormalBasis ℝ E
  have hn : 0 < finrank ℝ E := finrank_pos
  haveI : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0,hn⟩⟩
  rw [hS,LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_pos (fun i _ => hpos (b i) (b.orthonormal.ne_zero i)) Finset.univ_nonempty

open Lean in
run_cmd do
  for n in #[``moment_strict_of_density, ``positive_centered_covariance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
