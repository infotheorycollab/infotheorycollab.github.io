import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ShiftMetric
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Empirical
variable {b m : ℕ} {δ s : ℝ}

open scoped ENNReal
local instance finiteTwo : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
noncomputable instance measurableBundle : MeasurableSpace (Bundle b) := borel _
instance borelBundle : BorelSpace (Bundle b) := ⟨rfl⟩
theorem line_countable : SecondCountableTopology Line := by infer_instance

noncomputable def axes (b : ℕ) : Set (Bundle b) := (exists_hilbertBasis ℝ (Bundle b)).choose
noncomputable def basis (b : ℕ) : HilbertBasis (axes b) ℝ (Bundle b) :=
  (exists_hilbertBasis ℝ (Bundle b)).choose_spec.choose

theorem countable_basis {ι : Type} (u : HilbertBasis ι ℝ (Bundle b)) : Countable ι := by
  let s := fun i => Metric.ball (u i) (1/2)
  apply Pairwise.countable_of_isOpen_disjoint (s := s) _ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨u i,Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  have he := dist_triangle (u i) y (u j)
  rw [dist_comm (u i) y] at he
  have hd : dist (u i) (u j) < 1 := by linarith [Metric.mem_ball.mp hi,Metric.mem_ball.mp hj]
  rw [dist_eq_norm] at hd
  have hn := norm_sub_sq_real (u i) (u j)
  rw [u.orthonormal.1 i,u.orthonormal.1 j,u.orthonormal.2 hij] at hn
  nlinarith [norm_nonneg (u i-u j)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : Ω → EuclideanSpace ℝ (Fin b)}

noncomputable def alignment (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ (Fin b))
    (δ s : ℝ) (P : Space b m) := hilbertInfo μ (basis b) (shifts δ s P ∘ Z)

theorem alignment_change (hδ : 0 ≤ δ) (hs : 0 < s) (P Q : Space b m)
    (hm : Measurable Z) (hz : ∀ i, Integrable (fun a => |Z a i|) μ) :
    alignment μ Z δ s P ≤ alignment μ Z δ s Q +
      ∑ i, 2*δ*|intensity s (P i)-intensity s (Q i)| * (∫ a, |Z a i| ∂μ) := by
  haveI : Countable (axes b) := countable_basis (basis b)
  let e := fun a => ∑ i, 4*δ*|intensity s (P i)-intensity s (Q i)| * |Z a i|
  have hi : Integrable e μ := integrable_finsetSum _ (fun i _ => (hz i).const_mul _)
  have hu := hilbert_compare (basis b) (basis b)
    ((shifts_continuous δ s P).measurable.comp hm)
    ((shifts_continuous δ s Q).measurable.comp hm)
    (shifts_integrable hδ hs P hz) (shifts_integrable hδ hs Q hz)
    (u := 0) hi (fun a d => by
      rw [add_zero]
      exact metric_change hδ hs P Q (Z a) (Z d))
  rw [zero_div,add_zero] at hu
  refine hu.trans_eq ?_
  congr 1
  unfold e
  rw [integral_finsetSum _ (fun i _ => (hz i).const_mul _),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  ring

run_cmd do
  for result in #[``line_countable, ``countable_basis, ``alignment_change] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
