import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ShiftTail

/-! Logarithmic score bounds at all shorter indices, with a quadratic envelope in the number of erasures. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

theorem log_score (a : ℝ) {k i : ℕ} (hi : i < k) (hl : 1 ≤ log k) (j : ℕ) :
    |centered a (i+j)| ≤ ((k:ℝ)*log k)*(2+|a|)*(j+1:ℝ)^2 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hp : (0:ℝ) < k := by linarith
  have hu : (1:ℝ) ≤ i+j+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have hh : (i+j+1:ℝ) ≤ k*(j+1:ℝ) := by
    have : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  have he := log_le_log (by linarith) hh
  rw [log_mul hp.ne' (by positivity)] at he
  have hx : log (i+j+1:ℝ) + |a| ≤ log k * (2+|a|) * (j+1:ℝ) := by
    calc
      _ ≤ log k + (j:ℝ) + |a| := by linarith [log_le_sub_one_of_pos (by positivity : 0 < (j+1:ℝ))]
      _ ≤ log k * (1+j+|a|:ℝ) := by nlinarith [show 0 ≤ (j:ℝ)+|a| by positivity]
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith [show 0 ≤ (j:ℝ)*|a| by positivity,Nat.cast_nonneg (α:=ℝ) j]
  rw [centered,Nat.cast_add,mul_comm a,← mul_sub,abs_mul,abs_of_pos (by linarith)]
  have hb := abs_sub (log (i+j+1:ℝ)) a
  rw [abs_of_nonneg (log_nonneg hu)] at hb
  exact (mul_le_mul hh (hb.trans hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem score_scale (a : ℝ) {t : ℂ} {k : ℕ} {M : ℝ}
    (hl : 1 ≤ log k) (ht : ‖t‖*((k:ℝ)*log k) ≤ M) :
    ScoreBound a t k (1+M*(2+|a|)) := by
  intro i hi j
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (log_score a hi hl j)
    (norm_nonneg t)) 1).trans ?_
  rw [← mul_assoc,← mul_assoc,add_mul,one_mul]
  exact add_le_add (one_le_pow₀ (by simp))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity))

open Lean in
run_cmd do
  for nm in #[``log_score,``score_scale] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
