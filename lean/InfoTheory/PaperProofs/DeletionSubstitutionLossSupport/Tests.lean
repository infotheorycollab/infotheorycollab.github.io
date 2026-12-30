import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Combined
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Mesh

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {T B : ℝ}

noncomputable def testNoise (b : J → Test) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨multivariateGaussian 0 (testCov b), inferInstance⟩

theorem joint_tests (p : Path) (hT : 0 < T) (hB : 0 < B) (K : ℕ → ℕ)
    (hK : Tendsto (fun n => (K n:ℝ) / ((sites p T n:ℝ)*p.q n)) atTop (𝓝 1))
    {b : J → Test} (hb : ∀ i, Regular (b i) T B)
    (w : ∀ n, Bias (Fin (K n))) (hw : ∀ᶠ n in atTop, ∀ i, |(w n).r i| ≤ p.ρ n) :
    Tendsto (fun n => imageLaw (w n)
      (jointStatistic b (timeMesh p T n) (lagMesh p n) (p.ρ n) (w n)))
      atTop (𝓝 (testNoise b)) := by
  apply joint_limit w _ _ (testCov_symm b) (p.bias.mono_right nhdsWithin_le_nhds)
  · filter_upwards [p.bias.eventually self_mem_nhdsWithin,hw] with n hn hw'
    exact ⟨le_of_lt hn, hw'⟩
  intro t
  obtain ⟨R,hR,ha,hc,he⟩ := form_limits p hT hB K hK (combined_regular hb t)
  refine ⟨fun n => pairForm (K n) (combine b t) (timeMesh p T n) (lagMesh p n) (p.ρ n),
    R,fun _ _ => combined_statistic _ _ _ _ _ _ _, hR,ha,by simpa using hc,?_⟩
  rwa [combined_variance hb t] at he

noncomputable def fair (ι : Type) : Bias ι := ⟨fun _ => 0, by simp⟩

theorem uniform_tests (p : Path) (hT : 0 < T) (hB : 0 < B) (K : ℕ → ℕ)
    (hK : Tendsto (fun n => (K n:ℝ) / ((sites p T n:ℝ)*p.q n)) atTop (𝓝 1))
    {b : J → Test} (hb : ∀ i, Regular (b i) T B)
    {U : Set (ProbabilityMeasure (EuclideanSpace ℝ J))} (hU : U ∈ 𝓝 (testNoise b)) :
    ∀ᶠ n in atTop, ∀ w : Bias (Fin (K n)), (∀ i, |w.r i| ≤ p.ρ n) →
      imageLaw w (jointStatistic b (timeMesh p T n) (lagMesh p n) (p.ρ n) w) ∈ U := by
  classical
  let Bad (n : ℕ) (w : Bias (Fin (K n))) :=
    (∀ i, |w.r i| ≤ p.ρ n) ∧
      imageLaw w (jointStatistic b (timeMesh p T n) (lagMesh p n) (p.ρ n) w) ∉ U
  let w (n : ℕ) := if h : ∃ w, Bad n w then h.choose else fair (Fin (K n))
  have hw : ∀ᶠ n in atTop, ∀ i, |(w n).r i| ≤ p.ρ n := by
    filter_upwards [p.bias.eventually self_mem_nhdsWithin] with n hn
    unfold w
    split
    · rename_i h
      exact h.choose_spec.1
    · exact fun _ => by simp [fair,le_of_lt (show 0 < p.ρ n from hn)]
  filter_upwards [(joint_tests p hT hB K hK hb w hw).eventually hU] with n hn
  intro v hv
  by_contra h
  have hh : ∃ v, Bad n v := ⟨v,hv,h⟩
  have hw' : Bad n (w n) := by unfold w; rw [dif_pos hh]; exact hh.choose_spec
  exact hw'.2 hn


run_cmd do
  for result in #[``joint_tests, ``uniform_tests] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
