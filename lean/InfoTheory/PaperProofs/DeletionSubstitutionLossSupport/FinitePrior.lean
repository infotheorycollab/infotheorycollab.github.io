import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Objective
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {b m : ℕ} {δ s T : ℝ} {u : Fin b → ℝ}

def Atomic (ν : Prior b m) :=
  ∃ A : Set (Space b m), A.Finite ∧ ∀ᵐ P ∂(ν : Measure (Space b m)), P ∈ A

theorem prior_approx (ν : Prior b m) :
    ∃ η : ℕ → Prior b m, (∀ n, Atomic (η n)) ∧ Tendsto η atTop (𝓝 ν) := by
  have h : StronglyMeasurable (id : Space b m → Space b m) := measurable_id.stronglyMeasurable
  let η := fun n => ν.map (h.approx n)
  refine ⟨η,?_,?_⟩
  · intro n
    refine ⟨Set.range (h.approx n),(h.approx n).finite_range,?_⟩
    apply ae_map_iff ((h.approx n).measurable.aemeasurable)
      (show MeasurableSet {P | P ∈ Set.range (h.approx n)} from
        (h.approx n).finite_range.measurableSet) |>.mpr
    exact Eventually.of_forall fun P => ⟨P,rfl⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have he (n : ℕ) : (∫ P, g P ∂(η n : Measure (Space b m))) =
      ∫ P, g (h.approx n P) ∂(ν : Measure (Space b m)) :=
    integral_map (h.approx n).measurable.aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (h.approx n).measurable).aestronglyMeasurable)
    (integrable_const _)
  · exact fun n => Eventually.of_forall fun P => g.norm_coe_le_norm _
  exact Eventually.of_forall fun P => (g.continuous.tendsto P).comp (h.tendsto_approx P)

theorem finite_prior {T : ℕ} (hT : 2 ≤ T) {ε : ℝ} (he : 0 < ε) :
    ∃ ν, Atomic ν ∧ cost T ν / (T:ℝ) < value T + ε := by
  obtain ⟨ν,hν,_⟩ := value_attained hT
  obtain ⟨η,hη,hh⟩ := prior_approx ν
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : Continuous (cost T) := objective_continuous _ _
    (by unfold cell; positivity) (by unfold lag; positivity)
  have hu := (((hc.tendsto ν).comp hh).div_const (T:ℝ)).eventually
    (gt_mem_nhds (show cost T ν/(T:ℝ) < value T + ε by linarith))
  obtain ⟨n,hn⟩ := hu.exists
  exact ⟨η n,hη n,hn⟩

run_cmd do
  for result in #[``prior_approx, ``finite_prior] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
