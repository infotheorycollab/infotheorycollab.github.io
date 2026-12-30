import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameLoss
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real Observation
variable {ι α : Type} [Fintype ι] [Fintype α] {n k : ℕ} {ρ q ε : ℝ}
noncomputable section

def coupled (P : ProbDist ι) (Q : ι → ProbDist α) : ProbDist (ι × α) where
  pmf z := P.pmf z.1 * (Q z.1).pmf z.2
  nonneg z := mul_nonneg (P.nonneg _) ((Q _).nonneg _)
  sum_one := by
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,ProbDist.sum_one,mul_one]

theorem coupled_row (hr : ρ ∈ Interior) (P : ProbDist ι) (Q : ι → ProbDist α)
    (x : ι → α → Word k) (y : Word k) :
    (effective hr (coupled P Q) (Function.uncurry x)).pmf y =
      ∑ i, P.pmf i * (effective hr (Q i) (x i)).pmf y := by
  simp only [effective,coupled,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc,Function.uncurry]

theorem mix_point (P : ProbDist ι) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (p g : ι → ℝ) (hp : ∀ i, 0 < p i) (hm : r = ∑ i, P.pmf i * p i)
    (hg : ∑ i, P.pmf i * exp (g i) ≤ 1+ε) :
    r * log (r/u) + ∑ i, P.pmf i * (p i * g i) ≤
      (∑ i, P.pmf i * (p i * log (p i/u))) + r*ε := by
  have h (i) : p i * log (r/u) + p i * g i + p i - r*exp (g i) ≤ p i*log (p i/u) := by
    rw [log_div hr.ne' hu.ne',log_div (hp i).ne' hu.ne']
    have hi := variational_point (hp i) hr (g i)
    rw [log_div (hp i).ne' hr.ne'] at hi
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (P.nonneg i)
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← mul_assoc _ _ (log (r/u)),mul_left_comm (P.pmf _) r,← Finset.sum_mul,
    ← Finset.mul_sum,← hm] at hh
  linarith [mul_le_mul_of_nonneg_left hg hr.le]

theorem mix_energy (hr : ρ ∈ Interior) (P : ProbDist ι) (Q : ι → ProbDist α)
    (x : ι → α → Word k) (g : ι → Word k → ℝ)
    (hg : ∀ y, ∑ i, P.pmf i * exp (g i y) ≤ 1+ε) :
    energyAt hr (coupled P Q) (Function.uncurry x) +
      (∑ i, P.pmf i * ∑ y, (effective hr (Q i) (x i)).pmf y * g i y) ≤
    (∑ i, P.pmf i * energyAt hr (Q i) (x i)) + ε := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mix_point P (effective_pos hr (coupled P Q) (Function.uncurry x) y) (uniform_pos y)
      (fun i => (effective hr (Q i) (x i)).pmf y) (fun i => g i y)
      (fun i => effective_pos hr _ _ y) (coupled_row hr P Q x y) (hg y)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul] at h
  unfold energyAt cost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)),
    Finset.sum_comm (s := Finset.univ (α := ι))]
  exact h

end

run_cmd do
  for result in #[``coupled_row, ``mix_point, ``mix_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
