import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Sites
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Reward

/-! Identify the finite polynomial at a real parameter with the independent mask expectation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

def deletionEquiv (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun := deleted
  invFun E i := decide (i ∈ E)
  left_inv D := by funext i; simp [deleted]
  right_inv E := by ext i; simp [deleted]

theorem weight_pow (d : ℝ) (D : Word n) :
    weight d D = d^(deleted D).card * (1-d)^(n-(deleted D).card) := by
  rw [weight,prod_ite,prod_const,prod_const]
  have hh := card_filter_add_card_filter_not (s := univ) (fun i => D i = true)
  rw [card_univ,Fintype.card_fin] at hh
  unfold deleted
  rw [show (univ.filter (fun i => ¬ D i = true)).card =
      n - (univ.filter (fun i => D i = true)).card by omega]

theorem raw_real (x : Word n) (s : Finset (Fin n)) (d : ℝ) :
    rawReward x s d = ((∑ D : Word n, weight d D * reward x s (deleted D) : ℝ) : ℂ) := by
  have hh : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  rw [rawReward,hh,← Equiv.sum_comp (deletionEquiv n),Complex.ofReal_sum]
  apply sum_congr rfl
  intro D _
  rw [weight_pow]
  push_cast
  rfl

theorem local_real (L : ℕ) (x : Word (6*L)) (d : ℝ) :
    (localReward L x d).re = (∑ D : Word (6*L), weight d D *
      reward x (places (6*L) (3*L)) (deleted D)) / (3*L:ℝ) := by
  rw [localReward,raw_real]
  have hh : ((3*L : ℕ):ℂ) = ((3*L:ℝ):ℂ) := by push_cast; rfl
  rw [hh,← Complex.ofReal_div,Complex.ofReal_re]
  rfl

open Lean in
run_cmd do
  for nm in #[``weight_pow,``raw_real,``local_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
