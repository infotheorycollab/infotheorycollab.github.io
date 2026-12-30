import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Nats

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

noncomputable def marginal (P : ProbDist (Word n)) (k : ℕ) : ProbDist (Word k) where
  pmf y := ∑ x, P.pmf x * (givenLength hr hq x k).pmf y
  nonneg _ := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (given_pos hr hq x _ _).le
  sum_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ProbDist.sum_one,mul_one]

theorem marginal_pos (P : ProbDist (Word n)) (k : ℕ) (y : Word k) :
    0 < (marginal hr hq P k).pmf y := by
  simp only [marginal]
  apply Finset.sum_pos'
  · exact fun x _ => mul_nonneg (P.nonneg _) (given_pos hr hq x _ _).le
  have hp : ∃ x, 0 < P.pmf x := by
    by_contra! he
    have hf := Finset.sum_nonpos (s := Finset.univ) (fun x _ => he x)
    rw [P.sum_one] at hf
    norm_num at hf
  obtain ⟨x,hx⟩ := hp
  exact ⟨x,Finset.mem_univ _,mul_pos hx (given_pos hr hq x _ _)⟩

theorem marginal_emit (P : ProbDist (Word n)) (hk : k ≤ n) (y : Word k) :
    ((channel hr hq n).joint P).snd.pmf (emit n y) = sliceMass hq n k *
      (marginal hr hq P k).pmf y := by
  simp only [ProbDist.snd,DMC.joint,marginal,density hr hq _ hk,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _


run_cmd do
  for result in #[``marginal_pos, ``marginal_emit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
