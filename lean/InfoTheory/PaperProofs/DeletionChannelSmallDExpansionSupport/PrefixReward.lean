import Mathlib.Analysis.MeanInequalities
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Bernoulli

/-! The full embedding set contains all prefix embeddings, extended with the original suffix mask. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

open Mask

theorem prefix_le (x : Word n) (D : Finset (Fin n)) {m : ℕ} (h : m ≤ n) :
    logCount x (places n m) D ≤ logCount x univ D := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨E,rfl⟩ := (deletionEquiv (m+k)).surjective D
  have hh : places (m+k) (m+k) = univ := by ext; simp [places]
  change logCount x _ (deleted E) ≤ logCount x _ (deleted E)
  rw [← hh,log_prefix h,log_prefix le_rfl]
  rw [slice_append (padded x) 0 m k,slice_append (padded E) 0 m k,
    List.ofFn_fin_append,read_append]
  apply log_le_log
  · exact_mod_cast count_pos _ _
  exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (count_pos _ _)) (count_join _ _ _ _)

theorem reward_pow (x : Word n) (D : Finset (Fin n)) {m : ℕ} (h : m ≤ n)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖(reward x (places n m) D : ℂ)‖^p ≤ p^p * (embeddings x univ D).card := by
  have hp' : 0 < p := by linarith
  have hx : ‖(reward x (places n m) D : ℂ)‖ ≤ logCount x univ D := by
    rw [Complex.norm_real,Real.norm_eq_abs,reward,abs_of_nonneg (sub_nonneg.mpr (prefix_le x D h))]
    exact sub_le_self _ (log_bounds x _ _).1
  have ht : (0:ℝ) < (embeddings x univ D).card :=
    by exact_mod_cast (embedding_bounds x univ D).1
  have he : logCount x univ D ≤ p * exp (logCount x univ D / p) := by
    rw [mul_comm,← div_le_iff₀ hp']
    linarith [add_one_le_exp (logCount x univ D / p)]
  refine (rpow_le_rpow (norm_nonneg _) (hx.trans he) hp'.le).trans ?_
  rw [mul_rpow hp'.le (exp_pos _).le,← exp_mul,div_mul_cancel₀ _ hp'.ne',logCount,exp_log ht]

open Lean in
run_cmd do
  for nm in #[``prefix_le,``reward_pow] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
