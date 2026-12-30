import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleDerandomization
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow

/-! The countable refinement preserves a lower rate bound along with the
finite support and maximum atom comparisons. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- For every lower bound on the discrete strategy's rate, select an actual
schedule law achieving that lower bound with the carrier and atom guarantees
of Proposition 1(2). -/
theorem DiscreteStrategy.exists_refined_schedule_law_of_rate_le {q : ℝ} (D : DiscreteStrategy q)
    (hq0 : 0 < q) (hq1 : q < 1) {γ : ℝ} (hγ : γ ≤ D.rate) :
    ∃ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      γ ≤ scheduleLawRate q (μ : Measure (Continuation 0)) ∧
      (∀ m : ℕ, D.SupportLe m → ∃ S : Finset (Continuation 0), S.card ≤ m ∧
        (μ : Measure (Continuation 0)) (S : Set (Continuation 0))ᶜ = 0) ∧
      D.maxAtom ≤ ⨆ C : Continuation 0, ((μ : Measure (Continuation 0)) {C}).toReal := by
  let F := D.refinementFlow hq0 hq1
  have hF := D.refinementFlow_finiteMean hq0 hq1
  have hMean : F.mean = D.meanT := by
    simp only [DAGFlow.mean, DiscreteStrategy.meanT, F, D.refinementFlow_outP hq0 hq1]
  have hDpos : 0 < D.meanT := by
    rw [← hMean]
    exact one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
  obtain ⟨M, hM, hSupport, hAtom⟩ := D.exists_countable_schedule_table hq0 hq1 γ
    (sub_nonneg.mpr ((le_div_iff₀ hDpos).mp hγ))
  obtain ⟨hFin, hm, hI⟩ := M.scheduleMeasure_functionals hq0 hq1
  refine ⟨⟨M.scheduleMeasure, inferInstance⟩, hFin, ?_, fun m h => M.scheduleMeasure_finite_carrier (hSupport m h),
    hAtom.trans M.maxAtom_le_scheduleMeasure⟩
  change γ ≤ scheduleLawMutualInfo q M.scheduleMeasure / scheduleLawMean q M.scheduleMeasure
  rw [hm, hI]
  exact (le_div_iff₀ (one_pos.trans_le ((M.flow.toDistN hq0 hq1).mean_ge_one M.finiteMean))).mpr
    (sub_nonneg.mp hM)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DiscreteStrategy.exists_refined_schedule_law_of_rate_le
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_refined_schedule_law_of_rate_le depends on disallowed axioms: {extra}"
