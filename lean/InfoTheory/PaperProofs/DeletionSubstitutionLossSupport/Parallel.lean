import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Channel

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

noncomputable def parallel (U : DMC A B) (V : DMC C D) : DMC (A × C) (B × D) where
  trans x y := U.trans x.1 y.1 * V.trans x.2 y.2
  nonneg x y := mul_nonneg (U.nonneg _ _) (V.nonneg _ _)
  sum_one x := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, V.sum_one, mul_one, U.sum_one]

theorem parallel_fst (U : DMC A B) (V : DMC C D) (P : ProbDist (A × C)) :
    (((parallel U V).joint P).snd).fst = (U.joint P.fst).snd := by
  unfold ProbDist.fst ProbDist.snd DMC.joint parallel
  congr
  funext b
  dsimp only
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, V.sum_one, mul_one, Finset.sum_mul]

theorem parallel_snd (U : DMC A B) (V : DMC C D) (P : ProbDist (A × C)) :
    (((parallel U V).joint P).snd).snd = (V.joint P.snd).snd := by
  unfold ProbDist.snd DMC.joint parallel
  congr
  funext d
  dsimp only
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, U.sum_one, one_mul, Finset.sum_mul]

theorem parallel_MI (U : DMC A B) (V : DMC C D) (P : ProbDist (A × C)) :
    (parallel U V).mutualInfo P ≤ U.mutualInfo P.fst + V.mutualInfo P.snd := by
  have h := mutualInfo_nonneg (((parallel U V).joint P).snd)
  unfold mutualInfo at h
  rw [parallel_fst, parallel_snd] at h
  have hrow (x : A × C) : shannonEntropy (dmcRow (parallel U V) x) =
      shannonEntropy (dmcRow U x.1) + shannonEntropy (dmcRow V x.2) :=
    shannonEntropy_prod (dmcRow U x.1) (dmcRow V x.2)
  have h₁ : ∑ x : A × C, P.pmf x * shannonEntropy (dmcRow U x.1) =
      ∑ a : A, P.fst.pmf a * shannonEntropy (dmcRow U a) := by
    rw [Fintype.sum_prod_type]
    simp only [ProbDist.fst, Finset.sum_mul]
  have h₂ : ∑ x : A × C, P.pmf x * shannonEntropy (dmcRow V x.2) =
      ∑ c : C, P.snd.pmf c * shannonEntropy (dmcRow V c) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ProbDist.snd, Finset.sum_mul]
  simp only [DMC.mutualInfo, mutualInfo, dmc_joint_fst, dmc_joint_shannonEntropy, hrow,
    mul_add, Finset.sum_add_distrib, h₁, h₂]
  linarith

theorem parallel_le [Nonempty A] [Nonempty C] (U : DMC A B) (V : DMC C D) :
    (parallel U V).capacity ≤ U.capacity + V.capacity := by
  unfold DMC.capacity
  refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
  rintro _ ⟨P,rfl⟩
  exact (parallel_MI U V P).trans (add_le_add (dmc_mutualInfo_le_capacity _ _)
    (dmc_mutualInfo_le_capacity _ _))

run_cmd do
  for result in #[``parallel_fst, ``parallel_snd, ``parallel_MI, ``parallel_le] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
