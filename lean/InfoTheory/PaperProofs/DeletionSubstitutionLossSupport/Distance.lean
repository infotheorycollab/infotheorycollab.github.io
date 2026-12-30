import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Agreement
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RawModulus

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory MeasureTheory
variable {n : ℕ} {q R : ℝ} (hq : q ∈ Interior)

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_gap (x y : Bool) : |sign x - sign y| = 2*gap x y := by
  cases x <;> cases y <;> norm_num [sign,gap]

theorem discord_nonneg (q : ℝ) (x u : Word n) (t : ℝ) : 0 ≤ discord q x u t := by
  unfold discord Set.indicator
  split
  · exact (gap_bound _ _).1
  exact le_rfl

noncomputable def disagreement (P : ProbDist (Word n)) :=
  ∑ x, P.pmf x * ∑ u, (masks hq n).pmf u * ∫ t, discord q x u t

theorem disagreement_nonneg (P : ProbDist (Word n)) : 0 ≤ disagreement hq P := by
  unfold disagreement
  exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (Finset.sum_nonneg fun u _ =>
    mul_nonneg ((masks hq n).nonneg u) (integral_nonneg (discord_nonneg q x u)))

theorem disagreement_eq (P : ProbDist (Word n)) :
    disagreement hq P = ∑ x, P.pmf x * ∫ t, expectDiscord hq x t := by
  unfold disagreement expectDiscord
  simp only [integral_finsetSum _ (fun u _ => (discord_integrable q _ u).const_mul _),
    integral_const_mul]

theorem l1_eq (P : ProbDist (Word n)) :
    (∑ x, P.pmf x * ∑ u, (masks hq n).pmf u *
      ∫ t in Set.Ico 0 (n*q), |sign (input q x t)-sign (sample x u t)|) =
      2*disagreement hq P := by
  simp only [disagreement,discord,integral_indicator measurableSet_Ico,sign_gap,
    integral_const_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring

theorem disagreement_bound (P : ProbDist (Word n)) (D : ℕ)
    (hR : 0 < R) (hv : (n:ℝ)*q*(1-q) ≤ R^2) :
    D*disagreement hq P ≤ 2*(D*(rawVariation hq P D + D)) + n*q*(2+R) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (expect_bound hq x D hR hv) (P.nonneg x))
  simp only [mul_left_comm (P.pmf _) (D:ℝ),mul_left_comm (P.pmf _) 2,mul_add,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,P.sum_one,one_mul] at h
  rw [disagreement_eq,rawVariation]
  linarith

run_cmd do
  for result in #[``sign_gap, ``discord_nonneg, ``disagreement_nonneg, ``disagreement_eq, ``l1_eq, ``disagreement_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
