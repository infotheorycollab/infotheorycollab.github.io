import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Transport
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Boundary

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def slice (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (j k : ℕ) : Measure (EuclideanSpace ℝ ι) :=
  countLaw (experiment p hT u (k := fun l => min k (sites p T l))
    (fun _ => min_le_right _ _)) j

instance slice_prob (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (j k : ℕ) : IsProbabilityMeasure (slice p hT u j k) := by
  unfold slice
  infer_instance

theorem slice_eq (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    {k : ℕ → ℕ} (hk : ∀ j, k j ≤ sites p T j) (j : ℕ) :
    slice p hT u j (k j) = (countLaw (experiment p hT u hk) j : Measure (EuclideanSpace ℝ ι)) := by
  simp only [slice, countLaw, ProbabilityMeasure.coe_mk, countVector, experiment,
    min_eq_left (hk j)]
  rfl

def SmallCost {E : Type} [MetricSpace E] [MeasurableSpace E] (P Q : Measure E) (ε : ℝ) :=
  ∃ C : Measure (E × E), C.fst = P ∧ C.snd = Q ∧
    Integrable (fun z => dist z.1 z.2) C ∧ ∫ z, dist z.1 z.2 ∂C < ε

theorem gaussian_integrable (T : ℝ) (u : ι → ℝ) :
    Integrable (fun x => ‖x‖^2) (multivariateGaussian 0 (covMatrix T u)) := by
  have hM := IsGaussian.memLp_id (multivariateGaussian 0 (covMatrix T u))
    ((2:ℕ) : ℝ≥0∞) (by simp)
  exact hM.integrable_norm_pow'

theorem conditional_coupling (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T)
    {k : ℕ → ℕ} (hk : ∀ j, k j ≤ sites p T j)
    (h1 : Tendsto (fun j => (k j:ℝ) / ((sites p T j:ℝ)*p.q j)) atTop (𝓝 1))
    (h2 : Tendsto (fun j => ((sites p T j:ℝ)-k j) /
      ((sites p T j:ℝ)*(1-p.q j))) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, SmallCost (slice p hT u j (k j))
      (multivariateGaussian 0 (covMatrix T u)) ε := by
  let A := experiment p hT u hk
  have hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T) :=
    conditional_scale p hT (fun j => k j) h1 h2
  have hv (i : ι) : Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T)) :=
    (prefix_fraction (v := u i/T) ⟨div_nonneg (hu i).1 hT.le,(div_le_one hT).mpr (hu i).2⟩).comp
      (sites_top p hT)
  have hb := (second_limit A hT hw hv).eventually (gt_mem_nhds (lt_add_one _))
  have hc := couple_L1 (weak_bridge A hT hw hv) (fun j => count_integrable A j _)
    (gaussian_integrable T u) (hb.mono fun j hj => le_of_lt hj) hε
  filter_upwards [hc] with j hj
  rw [slice_eq p hT u hk]
  exact hj

run_cmd do
  for result in #[``slice_prob, ``slice_eq, ``gaussian_integrable, ``conditional_coupling] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
