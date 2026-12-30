import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FinitePrior
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AtomicDivergence
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open InfoTheory MeasureTheory ProbabilityTheory Real Filter Topology
variable {b m : ℕ} {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
  {μ : Measure A} [IsProbabilityMeasure μ]

theorem on_atoms {S : Set A} [Fintype S] (h : ∀ᵐ x ∂μ, x ∈ S) (f : A → ℝ) :
    (∫ x, f x ∂μ) = ∑ i : S, μ.real {i.val} * f i.val := by
  classical
  let g (i : S) := ({i.val} : Set A).indicator (fun _ => f i.val)
  have he : f =ᵐ[μ] fun x => ∑ i : S, g i x := by
    filter_upwards [h] with x hx
    rw [Finset.sum_eq_single_of_mem (⟨x,hx⟩ : S) (Finset.mem_univ _)]
    · simp [g]
    intro i _ hi
    have hi' : x ≠ i.val := fun e => hi (Subtype.ext e.symm)
    simp [g,hi']
  rw [integral_congr_ae he, integral_finsetSum (μ := μ) (f := g) Finset.univ (fun i _ =>
    (integrable_const (f i.val)).indicator (measurableSet_singleton i.val))]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const _ (measurableSet_singleton _)

theorem realize_atoms {ν : Prior b m} (h : Atomic ν) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ProbDist ι) (a : ι → Space b m), ν = atomLaw P a := by
  obtain ⟨S,hS,hh⟩ := h
  let := hS.fintype
  let μ := (ν : Measure (Space b m))
  let P : ProbDist S := {
    pmf i := μ.real {i.val}
    nonneg i := measureReal_nonneg
    sum_one := by simpa [μ] using (on_atoms hh (fun _ => (1:ℝ))).symm }
  refine ⟨S,inferInstance,P,Subtype.val,?_⟩
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  have he := (on_atoms hh (s.indicator 1)).trans
    (atom_integral P Subtype.val (s.indicator 1)).symm
  rw [integral_indicator_one hs,integral_indicator_one hs] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (ν : Measure (Space b m)) s)
    (measure_ne_top (atomLaw P Subtype.val : Measure (Space b m)) s)).mp he

run_cmd do
  for result in #[``on_atoms, ``realize_atoms] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
