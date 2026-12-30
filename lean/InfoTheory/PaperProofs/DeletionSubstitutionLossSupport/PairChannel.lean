import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Packing

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge Real

variable {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)

noncomputable def pairFlip := (bsc p h₀ h₁).power 2

noncomputable def oneMean (P : Prior) := P.d + (P.b+P.c)/2

theorem flipped_entropy (P : ProbDist (Word 2)) :
    shannonEntropy (((pairFlip h₀ h₁).joint P).snd) * log 2 =
      both (prior P) p + 2*binEntropy p := by
  rw [hnat, sum_word]
  simp [ProbDist.snd, DMC.joint, sum_word, pairFlip, DMC.power, bsc,
    Fin.prod_univ_two, both, prior, flipped]
  ring_nf

theorem flipped_mean (P : ProbDist (Word 2)) :
    oneMean (prior (((pairFlip h₀ h₁).joint P).snd)) =
      (prior P).a*p + ((prior P).b+(prior P).c)/2 + (prior P).d*(1-p) := by
  simp [oneMean, prior, ProbDist.snd, DMC.joint, sum_word, pairFlip, DMC.power, bsc,
    Fin.prod_univ_two]
  ring

theorem row_entropy (a b : Bool) :
    shannonEntropy (dmcRow (pairFlip h₀ h₁) ![a,b]) * log 2 = 2*binEntropy p := by
  rw [hnat, sum_word, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  cases a <;> cases b <;>
    simp [dmcRow, pairFlip, DMC.power, bsc, Fin.prod_univ_two, negMulLog_mul] <;> ring

theorem row_mean (a b : Bool) :
    oneMean (prior (dmcRow (pairFlip h₀ h₁) ![a,b])) =
      if a = b then (if a then 1-p else p) else 2⁻¹ := by
  cases a <;> cases b <;>
    simp [oneMean, prior, dmcRow, pairFlip, DMC.power, bsc, Fin.prod_univ_two] <;> ring

noncomputable def lengthEntropy : ℝ := negMulLog (1/4)*2 + negMulLog (1/2)

theorem row_packed (a b : Bool) :
    shannonEntropy (dmcRow (cascade (pairFlip h₀ h₁) (deletion half 2)) ![a,b]) * log 2 =
      lengthEntropy + (if a = b then binEntropy p else log 2)/2 + 2*binEntropy p / 4 := by
  have he : dmcRow (cascade (pairFlip h₀ h₁) (deletion half 2)) ![a,b] =
      ((deletion half 2).joint (dmcRow (pairFlip h₀ h₁) ![a,b])).snd := rfl
  rw [he, packed_entropy, row_entropy]
  unfold lengthEntropy
  simp only [← oneMean.eq_def, row_mean]
  cases a <;> cases b <;> simp

theorem cascade_snd {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (U : DMC α β) (V : DMC β γ) (P : ProbDist α) :
    ((cascade U V).joint P).snd = (V.joint (U.joint P).snd).snd := by
  unfold cascade ProbDist.snd DMC.joint
  congr
  funext y
  dsimp only
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem pair_MI (P : ProbDist (Word 2)) :
    (cascade (pairFlip h₀ h₁) (deletion half 2)).mutualInfo P * log 2 =
      twoInfo (prior P) p := by
  unfold DMC.mutualInfo mutualInfo
  rw [dmc_joint_fst, dmc_joint_shannonEntropy, cascade_snd, add_sub_add_left_eq_sub,
    sub_mul, Finset.sum_mul, sum_word]
  simp only [mul_assoc, row_packed, packed_entropy, flipped_entropy, ← oneMean.eq_def,
    flipped_mean, twoInfo, lengthEntropy]
  simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  have hs := (prior P).total
  simp only [prior] at hs ⊢
  linear_combination (-(negMulLog (1/4)*2 + negMulLog (1/2) + 2*binEntropy p/4)) * hs

run_cmd do
  for result in #[``flipped_entropy, ``flipped_mean, ``row_entropy, ``row_mean,
      ``row_packed, ``cascade_snd, ``pair_MI] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
