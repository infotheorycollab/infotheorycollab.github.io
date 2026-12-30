import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Points

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def maskSlice (n k : ℕ) : Measure (Word n) :=
  (Fintype.card (Shuffle n) : ℝ≥0∞)⁻¹ •
    ∑ σ : Shuffle n, Measure.dirac (canonical n k ∘ σ)

instance maskSlice_prob (n k : ℕ) : IsProbabilityMeasure (maskSlice n k) := by
  constructor
  simp [maskSlice, Measure.finsetSum_apply, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

theorem sample_slice (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (j k : ℕ) (hk : k ≤ sites p T j) :
    (maskSlice (sites p T j) k).map (fun m => roundedVector m T (w p j) u) =
      slice p hT u j k := by
  have hm := measurable_of_finite (fun m : Word (sites p T j) => roundedVector m T (w p j) u)
  ext s hs
  rw [Measure.map_apply hm hs]
  simp only [maskSlice, slice, countLaw, ProbabilityMeasure.coe_mk, countVector, experiment,
    min_eq_left hk, smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have he : roundedVector (canonical (sites p T j) k ∘ σ) T (w p j) u =
      WithLp.toLp 2 (fun i => deviation (slot (sites p T j) k ∘ σ) k (w p j)
        (prefixSet (sites p T j) (u i/T))) := by
    ext i
    exact rounded_perm hk σ (u i/T) (w p j)
  rw [← Measure.map_apply hm hs, Measure.map_dirac]
  exact congrArg (fun x => Measure.dirac x s) he

theorem maskSlice_conditional {n k : ℕ} {q : ℝ} (hq : q ∈ Interior) (hk : k ≤ n)
    (f : Word n → ℝ) :
    ∫ m, f m ∂maskSlice n k =
      (∑ m, (if count m = k then (masks hq n).pmf m else 0)*f m) / sliceMass hq n k := by
  rw [conditional_expectation hq hk,maskSlice,integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [mean,div_eq_mul_inv,mul_comm]

noncomputable def sampleLaw (n k : ℕ) (L : Measure (Points n)) : Measure (Sample n) :=
  (maskSlice n k).prod L

instance sample_prob (n k : ℕ) (L : Measure (Points n)) [IsProbabilityMeasure L] :
    IsProbabilityMeasure (sampleLaw n k L) := by
  unfold sampleLaw
  infer_instance

theorem sample_rounded (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (j k : ℕ) (hk : k ≤ sites p T j) (L : Measure (Points (sites p T j)))
    [IsProbabilityMeasure L] :
    (sampleLaw (sites p T j) k L).map (fun z => roundedVector z.1 T (w p j) u) =
      slice p hT u j k := by
  rw [← sample_slice p hT u j k hk,← Measure.fst_prod (μ := maskSlice (sites p T j) k) (ν := L),
    Measure.fst, Measure.map_map (measurable_of_finite _) measurable_fst]
  rfl

run_cmd do
  for result in #[``maskSlice_prob, ``sample_slice, ``maskSlice_conditional, ``sample_prob, ``sample_rounded] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
