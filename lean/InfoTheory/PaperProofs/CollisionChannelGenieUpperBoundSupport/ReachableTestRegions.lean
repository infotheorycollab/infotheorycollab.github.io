import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AdaptiveCountScan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.FiniteHorizonPoissonPartition
import Lean.Util.CollectAxioms

/-! Only finitely many spatial tests are needed for a finite adaptive horizon. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω Γ α : Type*}

/-- Regions listed by any reachable history in slots `0, …, T-1`.
The list can include later pieces that a stopped scan does not inspect. -/
def reachableTestRegions (history : ℕ → Ω → Γ) (tests : ℕ → Γ → List (Set α)) (T : ℕ) :
    Set (Set α) :=
  ⋃ t ∈ Iio T, ⋃ h ∈ range (history t), {E | E ∈ tests t h}

/-- Membership is exactly occurrence on a realized history before the horizon. -/
theorem mem_reachableTestRegions (history : ℕ → Ω → Γ)
    (tests : ℕ → Γ → List (Set α)) (T : ℕ) (E : Set α) :
    E ∈ reachableTestRegions history tests T ↔ ∃ t < T, ∃ ω, E ∈ tests t (history t ω) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := mem_iUnion.mp h
    obtain ⟨ht, hh⟩ := mem_iUnion.mp ht
    obtain ⟨h, hh⟩ := mem_iUnion.mp hh
    obtain ⟨hreach, htest⟩ := mem_iUnion.mp hh
    obtain ⟨ω, rfl⟩ := hreach
    exact ⟨t, ht, ω, htest⟩
  · rintro ⟨t, ht, ω, htest⟩
    exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, mem_iUnion.mpr
      ⟨history t ω, mem_iUnion.mpr ⟨mem_range_self ω, htest⟩⟩⟩⟩

theorem reachableTestRegions_finite (history : ℕ → Ω → Γ)
    (tests : ℕ → Γ → List (Set α)) (T : ℕ)
    (hfinite : ∀ t < T, (range (history t)).Finite) :
    (reachableTestRegions history tests T).Finite := by
  have hT : (Iio T : Set ℕ).Finite := by
    simpa only [Finset.coe_range] using (Finset.range T).finite_toSet
  exact hT.biUnion (t := fun t => ⋃ h ∈ range (history t), {E | E ∈ tests t h})
    fun t ht => (hfinite t ht).biUnion (t := fun h => {E | E ∈ tests t h})
      fun h _ => (tests t h).finite_toSet

/-- The finite ambient region containing all tests made along any reachable
history before the horizon. -/
def reachableTestUnion (history : ℕ → Ω → Γ) (tests : ℕ → Γ → List (Set α)) (T : ℕ) :
    Set α :=
  ⋃ E ∈ reachableTestRegions history tests T, E

theorem reachableTestRegions_subset_union (history : ℕ → Ω → Γ)
    (tests : ℕ → Γ → List (Set α)) {T : ℕ} {E : Set α}
    (hE : E ∈ reachableTestRegions history tests T) :
    E ⊆ reachableTestUnion history tests T :=
  fun _ hx => mem_iUnion.mpr ⟨E, mem_iUnion.mpr ⟨hE, hx⟩⟩

/-- Finite reachability gives a single finite enumeration of all planned
regions, and its union is precisely the reachable ambient region. -/
theorem reachableTestRegions_enumerate (history : ℕ → Ω → Γ)
    (tests : ℕ → Γ → List (Set α)) (T : ℕ)
    (hfinite : ∀ t < T, (range (history t)).Finite) :
    ∃ (n : ℕ) (region : Fin n → Set α), range region = reachableTestRegions history tests T ∧
      (⋃ i, region i) = reachableTestUnion history tests T := by
  classical
  let S := reachableTestRegions history tests T
  letI : Fintype S := (reachableTestRegions_finite history tests T hfinite).fintype
  let index := (Fintype.equivFin S).symm
  let region : Fin (Fintype.card S) → Set α := fun i => (index i).1
  have hr : range region = S := by
    ext E
    constructor
    · rintro ⟨i, rfl⟩
      exact (index i).2
    · intro hE
      exact ⟨index.symm ⟨E, hE⟩, by simp [region]⟩
  refine ⟨Fintype.card S, region, hr, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hE : region i ∈ S := by
      rw [← hr]
      exact mem_range_self i
    exact reachableTestRegions_subset_union history tests hE hi
  · intro hx
    obtain ⟨E, hE⟩ := mem_iUnion.mp hx
    obtain ⟨hE, hxE⟩ := mem_iUnion.mp hE
    have hEr : E ∈ range region := by
      rw [hr]
      exact hE
    obtain ⟨i, rfl⟩ := hEr
    exact mem_iUnion.mpr ⟨i, hxE⟩

variable [MeasurableSpace α]

/-- The union of the reachable measurable finite-measure tests has finite
measure, without a uniform bound on the number or size of any slot's tests. -/
theorem reachableTestUnion_measurable_finite (μ : Measure α) (history : ℕ → Ω → Γ)
    (tests : ℕ → Γ → List (Set α)) (T : ℕ)
    (hfinite : ∀ t < T, (range (history t)).Finite)
    (hvalid : ∀ t < T, ∀ ω E, E ∈ tests t (history t ω) → MeasurableSet E ∧ μ E ≠ ∞) :
    MeasurableSet (reachableTestUnion history tests T) ∧ μ (reachableTestUnion history tests T) ≠ ∞ := by
  obtain ⟨n, region, hr, hu⟩ := reachableTestRegions_enumerate history tests T hfinite
  have hregion (i : Fin n) : MeasurableSet (region i) ∧ μ (region i) ≠ ∞ := by
    have hi : region i ∈ reachableTestRegions history tests T := by
      rw [← hr]
      exact mem_range_self i
    obtain ⟨t, ht, ω, he⟩ := (mem_reachableTestRegions history tests T _).mp hi
    exact hvalid t ht ω _ he
  rw [← hu]
  exact horizon_test_union_finite μ region (fun i => (hregion i).1) (fun i => (hregion i).2)

/-- Positive Poisson Boolean atoms for the actual reachable tests. Every
listed region on a realized history is exactly a union of Boolean atoms.
The product realization starts from a Poisson configuration law on the
ambient union. It does not identify the input process's packet field
with that law. -/
theorem reachableTestRegions_poisson_partition (μ : Measure α) (history : ℕ → Ω → Γ)
    (tests : ℕ → Γ → List (Set α)) (T : ℕ)
    (hfinite : ∀ t < T, (range (history t)).Finite)
    (hvalid : ∀ t < T, ∀ ω E, E ∈ tests t (history t ω) → MeasurableSet E ∧ μ E ≠ ∞)
    (hpositive : μ (reachableTestUnion history tests T) ≠ 0) :
    let U := reachableTestUnion history tests T
    ∃ (n : ℕ) (region : Fin n → Set α),
      range region = reachableTestRegions history tests T ∧
      (∀ t < T, ∀ ω E, E ∈ tests t (history t ω) →
        ∃ i : Fin n, E = ⋃ b : {b : Fin n → Bool // b i = true}, horizonBooleanAtom U region b.1) ∧
      ∃ (k : ℕ) (index : Fin (k + 1) ≃ {b : Fin n → Bool // μ (horizonBooleanAtom U region b) ≠ 0}),
        let cell := fun i => horizonBooleanAtom U region (index i).1
        (spatialPoissonCellLaw μ U).map (poissonFinitePartitionSplit k cell) =
          Measure.pi (fun i => spatialPoissonCellLaw μ (cell i)) := by
  let U := reachableTestUnion history tests T
  obtain ⟨n, region, hr, _⟩ := reachableTestRegions_enumerate history tests T hfinite
  obtain ⟨hU, hUfin⟩ := reachableTestUnion_measurable_finite μ history tests T hfinite hvalid
  have hm (i : Fin n) : MeasurableSet (region i) := by
    have hi : region i ∈ reachableTestRegions history tests T := by
      rw [← hr]
      exact mem_range_self i
    obtain ⟨t, ht, ω, he⟩ := (mem_reachableTestRegions history tests T _).mp hi
    exact (hvalid t ht ω _ he).1
  refine ⟨n, region, hr, ?_, horizon_positive_atom_configurations μ U region hU hm hpositive hUfin⟩
  intro t ht ω E hE
  have hreach := (mem_reachableTestRegions history tests T E).mpr ⟨t, ht, ω, hE⟩
  have hsub : E ⊆ U := reachableTestRegions_subset_union history tests hreach
  have hEnum : E ∈ range region := by rwa [hr]
  obtain ⟨i, hi⟩ := hEnum
  refine ⟨i, ?_⟩
  rw [← horizonBooleanAtom_recovers_test U region i, hi, inter_eq_right.mpr hsub]

omit [MeasurableSpace α] in
/-- With Borel-region labels, the planned scan pieces give the finite list
of candidate tests for each reachable count history. -/
def countScanTestRegions (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω (Set α))
    (t : ℕ) (h : List (List GenieReveal)) : List (Set α) :=
  (plan t h).pieces.map GenieCountPiece.label

omit [MeasurableSpace α] in
theorem adaptiveCountScan_reachable_histories_finite
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω (Set α)) (t : ℕ) :
    (range (adaptiveCountScanHistory plan t)).Finite :=
  adaptiveHistory_finite_range (fun u h => (plan u h).report)
    (fun u h => genieCountTrace_finite_range ⟨0, none⟩ (plan u h).pieces) t

/-- Applying the finite spatial partition to the measurable labels of
all reachable count-scan plans. An actually inspected piece is included
because every inspected piece belongs to that slot's plan. -/
theorem adaptiveCountScan_reachable_test_partition (μ : Measure α)
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω (Set α)) (T : ℕ)
    (hvalid : ∀ t < T, ∀ ω E, E ∈ countScanTestRegions plan t (adaptiveCountScanHistory plan t ω) →
      MeasurableSet E ∧ μ E ≠ ∞)
    (hpositive : μ (reachableTestUnion (adaptiveCountScanHistory plan) (countScanTestRegions plan) T) ≠ 0) :
    let history := adaptiveCountScanHistory plan
    let tests := countScanTestRegions plan
    let U := reachableTestUnion history tests T
    ∃ (n : ℕ) (region : Fin n → Set α),
      range region = reachableTestRegions history tests T ∧
      (∀ t < T, ∀ ω E, E ∈ tests t (history t ω) →
        ∃ i : Fin n, E = ⋃ b : {b : Fin n → Bool // b i = true}, horizonBooleanAtom U region b.1) ∧
      ∃ (k : ℕ) (index : Fin (k + 1) ≃ {b : Fin n → Bool // μ (horizonBooleanAtom U region b) ≠ 0}),
        let cell := fun i => horizonBooleanAtom U region (index i).1
        (spatialPoissonCellLaw μ U).map (poissonFinitePartitionSplit k cell) =
          Measure.pi (fun i => spatialPoissonCellLaw μ (cell i)) :=
  reachableTestRegions_poisson_partition μ (adaptiveCountScanHistory plan) (countScanTestRegions plan) T
    (fun t _ => adaptiveCountScan_reachable_histories_finite plan t) hvalid hpositive

open Lean Elab Command in
run_cmd do
  for n in [``mem_reachableTestRegions, ``reachableTestRegions_finite,
      ``reachableTestRegions_subset_union, ``reachableTestRegions_enumerate,
      ``reachableTestUnion_measurable_finite, ``reachableTestRegions_poisson_partition,
      ``adaptiveCountScan_reachable_histories_finite, ``adaptiveCountScan_reachable_test_partition] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
