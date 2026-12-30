import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tests

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {T B ρ : ℝ}

noncomputable def flips (w : Outcome ι) (h : ρ ∈ Set.Icc (0:ℝ) 1) : Bias ι where
  r i := ρ * sign (w i)
  bound i := by
    rw [abs_mul, abs_of_nonneg h.1]
    unfold sign
    split <;> simp [h.2]

variable {k : ℕ}

theorem centered_flips (w y : Outcome (Fin k)) (h : ρ ∈ Set.Icc (0:ℝ) 1)
    (b : Test) (H m : ℝ) :
    statistic (pairForm k b H m ρ) (flips w h) y =
      quad (pairForm k b H m ρ) (fun i => sign (y i)) -
      ρ^2 * quad (pairForm k b H m ρ) (fun i => sign (w i)) := by
  simp only [statistic,flips,pair_quad,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem centered_fair (y : Outcome (Fin k)) (b : Test) (H m : ℝ) :
    statistic (pairForm k b H m ρ) (fair _) y =
      quad (pairForm k b H m ρ) (fun i => sign (y i)) := by
  simp [statistic,fair,pair_quad]

/-- Lemma 3. The first conclusion covers every input word at once. The second
    uses independent fair output bits, with zero shift by centered_fair. -/
theorem lemma_tests (p : Path) (hT : 0 < T) (hB : 0 < B) (K : ℕ → ℕ)
    (hK : Tendsto (fun n => (K n:ℝ) / ((sites p T n:ℝ)*p.q n)) atTop (𝓝 1))
    {b : J → Test} (hb : ∀ i, Regular (b i) T B)
    {U : Set (ProbabilityMeasure (EuclideanSpace ℝ J))} (hU : U ∈ 𝓝 (testNoise b)) :
    ∀ᶠ n in atTop, ∃ h : p.ρ n ∈ Set.Icc (0:ℝ) 1,
      (∀ w : Outcome (Fin (K n)), imageLaw (flips w h)
        (jointStatistic b (timeMesh p T n) (lagMesh p n) (p.ρ n) (flips w h)) ∈ U) ∧
      imageLaw (fair (Fin (K n)))
        (jointStatistic b (timeMesh p T n) (lagMesh p n) (p.ρ n) (fair _)) ∈ U := by
  filter_upwards [p.bias.eventually self_mem_nhdsWithin,
    (p.bias.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one),
    uniform_tests p hT hB K hK hb hU] with n hn hn' hu
  have h : p.ρ n ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hn,le_of_lt hn'⟩
  refine ⟨h,fun w => hu _ (fun i => ?_),hu _ (fun _ => by simp [fair,h.1])⟩
  change |p.ρ n * sign (w i)| ≤ p.ρ n
  rw [abs_mul,abs_of_nonneg h.1]
  unfold sign
  split <;> simp

run_cmd do
  for result in #[``centered_flips, ``centered_fair, ``lemma_tests] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
