import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CollisionMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Enumeration
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MaskCount

/-! Lemma 3(1). Each skipped true site and each skipped alternative site consumes a constant factor, independently of the ambient length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem alternative_count (x : Word n) (D : Finset (Fin n)) :
    ((embeddings x univ D).card:ℝ) =
      ∑ s : Finset (Fin n), if s.sort.map x = Dᶜ.sort.map x then (1:ℝ) else 0 := by
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨compl,compl,compl_compl,compl_compl⟩
  have ht : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  rw [Mask.enum_card,← Mask.enum_count,ht,← Equiv.sum_comp e]
  simp [e,Mask.retain,show univ \ D = Dᶜ by ext; simp]

theorem embedding_moment (D : Finset (Fin n)) :
    (∑ x : Word n, ((embeddings x univ D).card:ℝ)) / (2:ℝ)^n ≤ 32^D.card := by
  rw [div_le_iff₀ (by positivity)]
  by_cases hz : D.card = 0
  · rw [hz,pow_zero,one_mul]
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
    · intro x _
      exact_mod_cast (show (embeddings x univ D).card ≤ 1 by
        simpa [hz] using (embedding_bounds x univ D).2)
    simp [Word]
  simp_rw [alternative_count]
  rw [sum_comm]
  have hh (s : Finset (Fin n)) :
      (∑ x : Word n, if s.sort.map x = Dᶜ.sort.map x then (1:ℝ) else 0) ≤
      2^n * cost (code Dᶜ) (code s) := by
    simpa only [eq_comm] using collision_mean Dᶜ s
  refine le_trans (sum_le_sum (fun s _ => hh s)) ?_
  rw [← mul_sum,mul_comm ((32:ℝ)^D.card)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (all_costs Dᶜ).trans ?_
  have hd : D.card ≤ n := by simpa using D.card_le_univ
  rw [card_compl,Fintype.card_fin,Nat.sub_sub_self hd,show (32:ℝ) = 2*16 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ D.card by omega))
    (by positivity)

open Lean in
run_cmd do
  for nm in #[``alternative_count,``embedding_moment] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
