import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TriangleLimit

/-! Theorem 2(a,b) for the actual channel information rates. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {α : Type*} {l : Filter α} {t p R : α → ℝ} {S : α → StationaryInput}

structure ProfileLimits (l : Filter α) (S : α → StationaryInput) (t : α → ℝ) (J : ℝ) : Prop where
  defect : Tendsto (fun i => corrScale (t i)*defectProbability (S i)) l (𝓝 (biasOpt J))
  lags : ∀ B : ℝ, 0 ≤ B → Tendsto (fun i => maxLagDeviation (S i) J (t i) B) l (𝓝 0)

theorem bec_near_optimal (hne : NearOptimal l t (fun i => t i*Real.log 2-R i) (Real.log 2-1/2))
    (hr : ∀ᶠ i in l, (S i).Legal ∧ ∃ (ht : 0 ≤ t i) (hu : t i ≤ 1),
      RateLimit (erasureDmc (t i) ht hu) (S i) (R i)) :
    ProfileLimits l S t (Real.log 2-1/2) := by
  have h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) deficit (t i) (t i*Real.log 2-R i) := by
    filter_upwards [hr] with i ⟨hl,ht,hu,hR⟩
    exact ⟨hl,bec_witness _ _ ht hu hR⟩
  exact ⟨defect_limit stable_bec hne h,triangle_limit stable_bec hne h⟩

theorem bsc_near_optimal (hne : NearOptimal l (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)-R i) (1/6))
    (hr : ∀ᶠ i in l, (S i).Legal ∧ ∃ (hp : 0 ≤ p i) (hu : p i ≤ 1),
      RateLimit (bsc (p i) hp hu) (S i) (R i)) :
    ProfileLimits l S (fun i => (1-2*p i)^2) (1/6) := by
  have h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) (fun u => u^2/2) ((1-2*p i)^2)
      (Real.log 2-Real.binEntropy (p i)-R i) := by
    filter_upwards [hr] with i ⟨hl,hp,hu,hR⟩
    exact ⟨hl,bsc_witness _ _ hp hu hR⟩
  exact ⟨defect_limit stable_bsc hne h,triangle_limit stable_bsc hne h⟩

end
run_cmd do
  for result in #[``bec_near_optimal, ``bsc_near_optimal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
