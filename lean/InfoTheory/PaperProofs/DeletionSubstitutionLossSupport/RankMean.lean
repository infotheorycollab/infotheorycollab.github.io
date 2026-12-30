import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JumpMean
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankDiscord
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory MeasureTheory
variable {n k N D : ℕ} {q : ℝ}
noncomputable section

def lossRank (hq : q ∈ Interior) (x : Word n) (v : Word n) (D : ℕ) :=
  D * (2*(avgVariation hq D x + (∫ t, expectDiscord hq x t) + ∫ t, discord q x v t) + 3*D)

theorem localMean_total (hq : q ∈ Interior) (x v : Word n) (D : ℕ) (hn : (N:ℝ) ≤ n*q) :
    ∑ j ∈ Finset.range N, localMean hq x (extract v x) D j ≤ lossRank hq x v D := by
  have he (u : Word n) :
      ∑ j ∈ Finset.range N, twoSided (extract u x) D j (bit (extract v x) j) ≤
      D * (2*((variation D (extract u x):ℝ) + (∫ t, discord q x u t) +
        ∫ t, discord q x v t) + 3*D) := by
    refine (twoSided_sum _ _ N D).trans ?_
    rw [add_assoc (variation D (extract u x):ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((rank_discord x v u hn).trans_eq (add_comm _ _))) (by norm_num)) le_rfl) (by positivity)
  unfold localMean lossRank avgVariation expectDiscord
  rw [Finset.sum_comm,integral_finsetSum _ (fun u _ => (discord_integrable q x u).const_mul _)]
  simp only [← Finset.mul_sum,integral_const_mul]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (he u) ((masks hq n).nonneg u)
  simp only [mul_left_comm ((masks hq n).pmf _) (D:ℝ),mul_left_comm ((masks hq n).pmf _) 2,
    mul_add ((masks hq n).pmf _),Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,ProbDist.sum_one,one_mul] at ht
  exact ht

theorem lossRank_mean (hq : q ∈ Interior) (P : ProbDist (Word n)) (D : ℕ) :
    (∑ x, P.pmf x * ∑ v, (masks hq n).pmf v * lossRank hq x v D) =
    D * (2*(rawVariation hq P D + 2*disagreement hq P) + 3*D) := by
  have he (x : Word n) : (∫ t, expectDiscord hq x t) =
      ∑ v, (masks hq n).pmf v * ∫ t, discord q x v t := by
    unfold expectDiscord
    rw [integral_finsetSum _ (fun u _ => (discord_integrable q x u).const_mul _)]
    simp only [integral_const_mul]
  simp only [lossRank,he,rawVariation,disagreement,
    mul_left_comm ((masks hq n).pmf _) (D:ℝ),mul_left_comm ((masks hq n).pmf _) 2,
    mul_add ((masks hq n).pmf _),mul_left_comm (P.pmf _) (D:ℝ),mul_left_comm (P.pmf _) 2,
    mul_add (P.pmf _),Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,ProbDist.sum_one,one_mul]
  ring

end

run_cmd do
  for result in #[``localMean_total, ``lossRank_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
