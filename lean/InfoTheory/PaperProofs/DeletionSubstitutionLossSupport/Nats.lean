import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Emission
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Entropy

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {α β : Type} [Fintype α] [Fintype β]

theorem entropy_nats (P : ProbDist α) :
    ∑ x, P.pmf x * log (P.pmf x) = -(shannonEntropy P * log 2) := by
  rw [shannonEntropy,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold negPLogP log2
  split
  · rename_i h
    simp [le_antisymm h (P.nonneg x)]
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp

theorem marginal_test (W : DMC α β) (P : ProbDist α) (g : β → ℝ) :
    ∑ x, P.pmf x * ∑ y, W.trans x y * g y =
      ∑ y, (W.joint P).snd.pmf y * g y := by
  simp only [DMC.joint,ProbDist.snd, Finset.mul_sum, Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem info_nats (W : DMC α β) (P : ProbDist α) :
    W.mutualInfo P * log 2 = ∑ x, P.pmf x * ∑ y, W.trans x y *
      (log (W.trans x y) - log ((W.joint P).snd.pmf y)) := by
  have hr (x : α) : ∑ y, W.trans x y * log (W.trans x y) =
      -(shannonEntropy (dmcRow W x) * log 2) := entropy_nats (dmcRow W x)
  simp only [mul_sub,Finset.sum_sub_distrib,hr]
  rw [marginal_test,entropy_nats]
  simp only [DMC.mutualInfo, mutualInfo, dmc_joint_fst, dmc_joint_shannonEntropy,
    mul_neg,Finset.sum_neg_distrib,← mul_assoc,← Finset.sum_mul]
  ring

theorem row_log {ρ : ℝ} (hr : ρ ∈ Interior) {n : ℕ} (x : Word n) :
    ∑ y, (row hr x).pmf y * log ((row hr x).pmf y) =
      n * (revealed ρ - log 2) := by
  induction n with
  | zero =>
    simp [row,dmcRow,DMC.power]
  | succ n ih =>
    obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective x
    have he (y : Word n) (z : Word 1) :
        (row hr (Fin.append l r)).pmf (Fin.append y z) = (row hr l).pmf y * (row hr r).pmf z :=
      append_flips _ _ _ _ _
    have h1 : ∑ z, (row hr r).pmf z * log ((row hr r).pmf z) = revealed ρ - log 2 := by
      rw [sum_bit,revealed,binEntropy,log_inv,log_inv]
      cases h : r 0 <;>
        simp [row,dmcRow,DMC.power,symm,bsc,bit,h] <;> ring
    rw [show Fin.appendEquiv n 1 (l,r) = Fin.append l r by rfl,word_sum]
    have hsplit (y : Word n) (z : Word 1) :
        (row hr (Fin.append l r)).pmf (Fin.append y z) *
          log ((row hr (Fin.append l r)).pmf (Fin.append y z)) =
        (row hr r).pmf z * ((row hr l).pmf y * log ((row hr l).pmf y)) +
        (row hr l).pmf y * ((row hr r).pmf z * log ((row hr r).pmf z)) := by
      rw [he,log_mul (row_pos hr _ _).ne' (row_pos hr _ _).ne']
      ring
    simp only [hsplit,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,ProbDist.sum_one,
      one_mul,h1,ih,Nat.cast_succ]
    ring

run_cmd do
  for result in #[``entropy_nats, ``marginal_test, ``info_nats, ``row_log] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
