import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ExponentialLag
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectGrid

/-! Proposition 1. For each finite grid the joint mass function
of the increments converges pointwise to the product of the stated
Poisson masses. The initial count is identically zero. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure Paths}
  {hs : ∀ i, ShiftStationary (μ i)} {m : ι → ℕ} {t p : ι → ℝ} {a : ℝ}

structure PoissonDefects (l : Filter ι) (μ : ι → ProbabilityMeasure Paths)
    (hs : ∀ i, ShiftStationary (μ i)) (m : ι → ℕ) (t : ι → ℝ) (a : ℝ) : Prop where
  intensity : Tendsto (fun i => corrScale (t i)*defectProbability (fromPaths (μ i) (hs i))) l (𝓝 a)
  hazard : Tendsto (fun i => corrScale (t i)*contextQ (hs i) (m i)) l (𝓝 (2*a))
  increments : ∀ (g : ℕ → ℝ), Monotone g → g 0 = 0 → ∀ (j : ℕ → ℕ) (n : ℕ),
    Tendsto (fun i => (μ i : Measure Paths).real (gridAtom (corrScale (t i)) g j n)) l
      (𝓝 (∏ k ∈ range n, poissonAtom (a*(g (k+1)-g k)) (j k)))
  profile : ∀ B ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ Set.Icc (0:ℝ) B,
    |(fromPaths (μ i) (hs i)).r ⌊corrScale (t i)*x⌋₊ - Real.exp (-(2*a*x))| < ε

theorem SharpStats.poisson (h : SharpStats l μ hs m t a) : PoissonDefects l μ hs m t a := by
  refine ⟨h.bias.congr' ?_,h.hazard,fun _ hg h0 j n => RarePairs.grid hg h0 j h.rare n,
    fun B _ he => h.rare.profile B he⟩
  filter_upwards [h.legal] with i hi
  rw [defect_probability (fromPaths_legal _ (hs i) hi.1)]

theorem bec_poisson_defects (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (h : NearShort l μ m t
      (fun i => t i*Real.log 2-stationaryNats (erasureDmc (t i) (ht i) (hu i))
        (fromPaths (μ i) (hs i))) erasureArea) :
    PoissonDefects l μ hs m t (biasOpt erasureArea) :=
  (bec_sharp_stats hs ht hu h).poisson

theorem bsc_poisson_defects (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : NearShort l μ m (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)-stationaryNats (bsc (p i) (hp i) (hu i))
        (fromPaths (μ i) (hs i))) (1/4)) :
    PoissonDefects l μ hs m (fun i => (1-2*p i)^2) (biasOpt (1/4)) :=
  (bsc_sharp_stats hs hp hu h).poisson

end
run_cmd do
  for result in #[``SharpStats.poisson, ``bec_poisson_defects, ``bsc_poisson_defects] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
