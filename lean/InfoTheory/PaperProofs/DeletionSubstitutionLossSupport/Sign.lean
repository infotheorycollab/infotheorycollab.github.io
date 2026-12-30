import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianInfo
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Entropy

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι]
open InfoTheory

/-- Nats carried by one noisy sign, by output entropy minus conditional entropy.
The conditional probability of the minus sign is (1 − ρ sᵢ)/2. -/
noncomputable def binaryInformation (p : ProbDist ι) (s : ι → ℝ) (ρ : ℝ) :=
  binEntropy ((1-ρ*mean p s)/2) - ∑ i, p.pmf i * binEntropy ((1-ρ*s i)/2)

theorem sign_mean (p : ProbDist ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1) :
    |mean p s| ≤ 1 := by
  unfold mean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp [smul_eq_mul,abs_mul,hs,abs_of_nonneg (p.nonneg _),p.sum_one]

theorem sign_variance (p : ProbDist ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1) (ρ : ℝ) :
    ∑ i, p.pmf i * (‖center p (fun i => ρ*s i) i‖^2/2) = ρ^2*(1-mean p s^2)/2 := by
  have hm : mean p (fun i => ρ*s i) = ρ*mean p s := by
    simp only [mean,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  calc
    _ = ∑ i, (p.pmf i * (ρ^2*(1+mean p s^2)/2) - p.pmf i*s i * (ρ^2*mean p s)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [center,hm,Real.norm_eq_abs,sq_abs]
      have hh : s i ^ 2 = 1 := by rw [← sq_abs,hs,one_pow]
      ring_nf
      rw [hh]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,p.sum_one]
      simp only [mean,smul_eq_mul]
      ring

theorem binary_eq (p : ProbDist ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    binaryInformation p s ρ = revealed ρ - revealed (ρ*|mean p s|) := by
  have he (z : ℝ) : binEntropy ((1-ρ*z)/2) = binEntropy ((1-ρ*|z|)/2) := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz,show (1-ρ*(-z))/2 = 1-(1-ρ*z)/2 by ring,binEntropy_one_sub]
  have hc (i : ι) : binEntropy ((1-ρ*s i)/2) = binEntropy ((1-ρ)/2) := by
    rw [he,hs,mul_one]
  unfold binaryInformation revealed
  simp_rw [hc]
  rw [he (mean p s),← Finset.sum_mul,p.sum_one]
  ring

theorem sign_replacement (p : ProbDist ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2) :
    |binaryInformation p s ρ - information p (fun i => ρ*s i)| ≤ 22*ρ^4 := by
  have hg := small_information p (fun i => ρ*s i) hρ hl
    (by intro i; simp [Real.norm_eq_abs,abs_mul,hs,abs_of_nonneg hρ])
  rw [sign_variance p s hs] at hg
  have hm := mul_le_of_le_one_right hρ (sign_mean p s hs)
  have ha := revealed_taylor (show 0 ≤ ρ*|mean p s| by positivity) (hm.trans hl)
  have hb := ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 4)
    (by norm_num))
  rw [mul_pow, sq_abs] at hb
  rw [binary_eq p s hs hρ]
  rw [abs_le] at hg hb ⊢
  have hc := abs_le.mp (revealed_taylor hρ hl)
  constructor <;> linarith

run_cmd do
  for result in #[``sign_mean, ``sign_variance, ``binary_eq, ``sign_replacement] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
