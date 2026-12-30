import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryFloor

/-! Theorem 2(c) for the actual bi-infinite source and both channels.
The extended-real liminf allows the ratio to grow without bound. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {α : Type*} {l : Filter α} {t p R : α → ℝ} {μ : α → ProbabilityMeasure Paths}
    {m : α → ℕ}

theorem bec_memory_lower (hs : ∀ i, ShiftStationary (μ i))
    (hne : NearOptimal l t (fun i => t i*Real.log 2-R i) (Real.log 2-1/2))
    (hr : ∀ᶠ i in l, LegalPaths (μ i) ∧ ∃ (ht : 0 ≤ t i) (hu : t i ≤ 1),
      RateLimit (erasureDmc (t i) ht hu) (fromPaths (μ i) (hs i)) (R i))
    (hm : ∀ᶠ i in l, MarkovOrder (μ i) (m i)) :
    1 ≤ liminf (fun i => (((m i:ℝ)/idealLength (Real.log 2-1/2) (t i) : ℝ) : EReal)) l := by
  refine memory_liminf hs stable_bec hne ?_ hm
  filter_upwards [hr] with i ⟨hl,ht,hu,hR⟩
  exact ⟨hl,bec_witness _ _ ht hu hR⟩

theorem bsc_memory_lower (hs : ∀ i, ShiftStationary (μ i))
    (hne : NearOptimal l (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)-R i) (1/6))
    (hr : ∀ᶠ i in l, LegalPaths (μ i) ∧ ∃ (hp : 0 ≤ p i) (hu : p i ≤ 1),
      RateLimit (bsc (p i) hp hu) (fromPaths (μ i) (hs i)) (R i))
    (hm : ∀ᶠ i in l, MarkovOrder (μ i) (m i)) :
    1 ≤ liminf (fun i => (((m i:ℝ)/idealLength (1/6) ((1-2*p i)^2) : ℝ) : EReal)) l := by
  refine memory_liminf hs stable_bsc hne ?_ hm
  filter_upwards [hr] with i ⟨hl,hp,hu,hR⟩
  exact ⟨hl,bsc_witness _ _ hp hu hR⟩

end
run_cmd do
  for result in #[``bec_memory_lower, ``bsc_memory_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
