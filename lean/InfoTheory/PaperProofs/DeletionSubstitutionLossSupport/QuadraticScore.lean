import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputTest
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open MeasureTheory ProbabilityTheory Real InfoTheory Filter Topology
open Translation
variable {J : Type} [Fintype J] [DecidableEq J]
variable {k : ℕ} {ρ : ℝ}
noncomputable section

theorem image_integral (p : Bias (Fin k)) (f : Word k → EuclideanSpace ℝ J)
    (g : EuclideanSpace ℝ J → ℝ) :
    (∫ z, g z ∂(imageLaw p f : Measure (EuclideanSpace ℝ J))) =
      ∑ y, weight p y * g (f y) := by
  simp only [imageLaw,ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure (fun _ _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (weight_nonneg _ _),smul_eq_mul]

def rawStat (b : J → Test) (H m ρ : ℝ) (y : Word k) : EuclideanSpace ℝ J :=
  jointStatistic b H m ρ (fair _) y

def meanStat (b : J → Test) (H m ρ : ℝ) (w : Word k) : EuclideanSpace ℝ J :=
  ρ^2 • rawStat b H m ρ w

theorem raw_identity (b : J → Test) (H m : ℝ) (h : ρ ∈ Set.Icc (0:ℝ) 1)
    (w y : Word k) :
    rawStat b H m ρ y =
      meanStat b H m ρ w + jointStatistic b H m ρ (flips w h) y := by
  ext j
  change statistic (pairForm k (b j) H m ρ) (fair _) y =
    ρ^2 * statistic (pairForm k (b j) H m ρ) (fair _) w +
    statistic (pairForm k (b j) H m ρ) (flips w h) y
  rw [centered_flips,centered_fair,centered_fair]
  ring

def biasLaw (b : J → Test) (H m ρ : ℝ) (p : Bias (Fin k)) : Measure (EuclideanSpace ℝ J) :=
  imageLaw p (jointStatistic b H m ρ p)

theorem score_identity (hr : ρ ∈ Interior) (b : J → Test) (H m : ℝ)
    (g : EuclideanSpace ℝ J → ℝ) (w : Word k) :
    (∑ y, (Translation.row hr w).pmf y * normScore (fun z => g (rawStat b H m ρ z)) y) =
      (∫ z, g (meanStat b H m ρ w + z) ∂biasLaw b H m ρ (flips w ⟨hr.1.le,hr.2.le⟩)) +
      1 - (∫ z, exp (g z) ∂biasLaw b H m ρ (fair (Fin k))) := by
  simp only [normScore,mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul]
  unfold biasLaw
  rw [image_integral,image_integral]
  simp only [Observation.row_weight,uniform_weight]
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  rw [raw_identity b H m ⟨hr.1.le,hr.2.le⟩ w y]

end

run_cmd do
  for result in #[``image_integral, ``raw_identity, ``score_identity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
