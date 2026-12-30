import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapLaw

/-! Dual action of the full signed gap series on finite observables. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {n : ℕ} {t C : ℝ}

def selectedMean : {n : ℕ} → (Word n → ℂ) → (Fin (n-1) → ℕ) → ℂ
  | 0, F, _ => F Fin.elim0
  | _+1, F, k => ∑ x, (X.selected k x : ℂ) * F x

theorem selectedMean_bound (hn : 0 < n) {F : Word n → ℂ} (hf : ∀ x, ‖F x‖ ≤ C)
    (k : Fin (n-1) → ℕ) : ‖X.selectedMean F k‖ ≤ C := by
  cases n with
  | zero => omega
  | succ n =>
    rw [selectedMean]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ x, X.selected k x * C) ?_ ?_)
    · apply sum_le_sum
      intro x _
      have h : 0 ≤ X.selected k x := (X.fixed_nonneg _ _ _).1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hf _) h
    · rw [← sum_mul,X.selected_total,one_mul]

theorem dual (hn : 0 < n) (ht : |t| < 1) (F : Word n → ℂ) :
    gapSum t (X.selectedMean F) =
      ∑ x, (thin X.prob t (List.ofFn x) : ℂ) * F x := by
  cases n with
  | zero => omega
  | succ n =>
    have hs := hasSum_sum (s := univ) fun (x : Word (n+1)) _ =>
      (Complex.hasSum_ofReal.mpr (X.selected_hasSum ht x)).mul_right (F x)
    refine Eq.trans ?_ hs.tsum_eq
    unfold gapSum
    apply tsum_congr
    intro k
    simp [gapTerm,selectedMean,gapWeight,mul_sum,mul_assoc]

open Lean in
run_cmd do
  for nm in #[``selectedMean_bound, ``dual] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
