import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.QuadraticScore
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianCertificates
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open MeasureTheory ProbabilityTheory Real InfoTheory Filter Topology Translation
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A : Type} {x : A → EuclideanSpace ℝ J}
variable {k : ℕ} {ρ R ε M e : ℝ} {b : J → Test} {H m : ℝ}
variable {U : Set (ProbabilityMeasure (EuclideanSpace ℝ J))}
noncomputable section

def trusted (U : Set (ProbabilityMeasure (EuclideanSpace ℝ J))) (b : J → Test)
    (H m ρ : ℝ) (k : ℕ) :=
  ∃ h : ρ ∈ Set.Icc (0:ℝ) 1,
    (∀ w : Word k, imageLaw (flips w h)
      (jointStatistic b H m ρ (flips w h)) ∈ U) ∧
    imageLaw (fair (Fin k)) (jointStatistic b H m ρ (fair _)) ∈ U

theorem shift_change (p : Bias (Fin k)) (g : EuclideanSpace ℝ J → ℝ)
    (hl : ∀ y z, g y - g z ≤ R*‖y-z‖) (u v : EuclideanSpace ℝ J) :
    (∫ z, g (u+z) ∂biasLaw b H m ρ p) ≤
      (∫ z, g (v+z) ∂biasLaw b H m ρ p) + R*‖u-v‖ := by
  unfold biasLaw
  rw [image_integral,image_integral,← sub_le_iff_le_add',← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ y, weight p y * (R*‖u-v‖) := by
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg p y)
      simpa using hl (u+jointStatistic b H m ρ p y) (v+jointStatistic b H m ρ p y)
    _ = _ := by rw [← Finset.sum_mul,weight_sum,one_mul]

theorem row_certificate (hr : ρ ∈ Interior) (hR : 0 ≤ R) (hε : 0 < ε) (he : 0 ≤ e)
    (g : EuclideanSpace ℝ J → ℝ) (hg : ∀ y, |g y| ≤ M)
    (hl : ∀ y z, g y - g z ≤ R*‖y-z‖)
    (ht : ∀ μ ∈ U, (∫ y, exp (g y) ∂(μ : Measure (EuclideanSpace ℝ J))) ≤
      (∫ y, exp (g y) ∂stdGaussian _) + ε ∧
      ∀ a, (∫ y, g (x a+y) ∂stdGaussian _) ≤
        (∫ y, g (x a+y) ∂(μ : Measure (EuclideanSpace ℝ J))) + ε)
    (hu : trusted U b H m ρ k ∨ M + 1 ≤ e) :
    ∃ f : Word k → ℝ, ∀ w : Word k, ∀ a,
      (∫ y, g (x a+y) ∂stdGaussian _) - (∫ y, exp (g y) ∂stdGaussian _) + 1 ≤
        (∑ y, (Translation.row hr w).pmf y * normScore f y) + R*‖x a-meanStat b H m ρ w‖ + 2*ε + e := by
  rcases hu with ⟨h,hw,hf⟩|hu
  · refine ⟨fun y => g (rawStat b H m ρ y), fun w a => ?_⟩
    rw [score_identity]
    have ha := (ht _ hf).1
    have hc := (ht _ (hw w)).2 a
    have hh := shift_change (b := b) (H := H) (m := m) (ρ := ρ) (flips w h) g hl
      (x a) (meanStat b H m ρ w)
    unfold biasLaw at *
    linarith
  refine ⟨fun _ => 0,fun w a => ?_⟩
  simp only [normScore,exp_zero,mul_one,ProbDist.sum_one,zero_add,sub_self,mul_zero,
    Finset.sum_const_zero]
  have hv : (∫ y, g (x a+y) ∂stdGaussian _) ≤ M := by
    have hh := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ J))
      (f := fun y => g (x a+y)) (C := M)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg _)
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (by simpa using hh)
  have hn : 0 ≤ ∫ y, exp (g y) ∂stdGaussian _ := integral_nonneg fun y => (exp_pos _).le
  linarith [mul_nonneg hR (norm_nonneg (x a-meanStat b H m ρ w))]

end

run_cmd do
  for result in #[``shift_change, ``row_certificate] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
