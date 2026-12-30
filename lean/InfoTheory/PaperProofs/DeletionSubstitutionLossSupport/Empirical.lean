import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WeakComparison
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Batch (Ω : Type) (n : ℕ) := Fin (n+1) → Ω

noncomputable def law (μ : Measure Ω) (n : ℕ) : Measure (Batch Ω n) :=
  Measure.pi (fun _ => μ)

instance law_prob (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (law μ n) := by unfold law; infer_instance

noncomputable def average (f : Ω → ℝ) (n : ℕ) (s : Batch Ω n) :=
  (n+1:ℝ)⁻¹ * ∑ i, f (s i)

theorem average_pos {f : Ω → ℝ} (h : ∀ z, 0 < f z) (n : ℕ) (s : Batch Ω n) :
    0 < average f n s := by
  unfold average
  exact mul_pos (by positivity) (Finset.sum_pos (fun i _ => h _) Finset.univ_nonempty)

theorem average_integrable {f : Ω → ℝ} (hi : Integrable f μ) (n : ℕ) :
    Integrable (average f n) (law μ n) := by
  unfold law average
  exact (integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval _ i).integrable_comp_of_integrable hi).const_mul _

theorem average_integral {f : Ω → ℝ} (hi : Integrable f μ) (n : ℕ) :
    ∫ s, average f n s ∂law μ n = ∫ z, f z ∂μ := by
  have h (i : Fin (n+1)) : MeasurePreserving (fun s : Batch Ω n => s i) (law μ n) μ :=
    measurePreserving_eval _ i
  have he (i : Fin (n+1)) : ∫ s, f (s i) ∂law μ n = ∫ z, f z ∂μ := by
    conv_rhs => rw [← (h i).map_eq, integral_map (h i).measurable.aemeasurable
      (by rw [(h i).map_eq];exact hi.aestronglyMeasurable)]
  unfold average
  have hi₁ (i : Fin (n+1)) : Integrable (fun s : Batch Ω n => f (s i)) (law μ n) :=
    (h i).integrable_comp_of_integrable hi
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi₁ i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,← mul_assoc,inv_mul_cancel₀ (by positivity : (n+1:ℝ) ≠ 0),one_mul]

theorem average_mem {f : Ω → ℝ} (hi : MemLp f 2 μ) (n : ℕ) :
    MemLp (average f n) 2 (law μ n) := by
  have h (i : Fin (n+1)) : MeasurePreserving (fun s : Batch Ω n => s i) (law μ n) μ :=
    measurePreserving_eval _ i
  have h1 (i : Fin (n+1)) : MemLp (fun z : Batch Ω n => f (z i)) 2 (law μ n) :=
    hi.comp_measurePreserving (h i)
  exact (memLp_finsetSum _ (fun i _ => h1 i)).const_mul _

theorem average_variance {f : Ω → ℝ} (hi : MemLp f 2 μ) (n : ℕ) :
    variance (average f n) (law μ n) = variance f μ / (n+1:ℝ) := by
  have he : average f n = (n+1:ℝ)⁻¹ • ∑ i, fun s : Batch Ω n => f (s i) := by
    ext
    simp [average]
  rw [he,variance_smul,law,variance_sum_pi (X := fun _ => f) (fun _ => hi)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

run_cmd do
  for result in #[``law_prob, ``average_pos, ``average_integrable, ``average_integral, ``average_mem, ``average_variance] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
