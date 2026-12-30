import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WindowEnergy
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Cost

/-! Expanding one complete register sweep into successive overlapping windows. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Context Matrix

theorem end_register (x y : Word n) : (List.ofFn y).foldl shift x = y := by
  apply List.ofFn_injective
  rw [shift_word,show (List.ofFn y).length = (List.ofFn x).length by simp,List.drop_left]

theorem register_window (x y : Word n) (i : Fin n) :
    ((List.ofFn y).take (i.val+1)).foldl shift x = window (Fin.append x y) i := by
  have hm : ((List.ofFn y).take (i.val+1)).length = i.val+1 := by
    simp [List.length_take]
  have ht : List.ofFn x ++ (List.ofFn y).take (i.val+1) =
      (List.ofFn (Fin.append x y)).take (n+(i.val+1)) := by
    rw [List.ofFn_fin_append,List.take_append,List.length_ofFn,
      List.take_of_length_le (show (List.ofFn x).length ≤ n+(i.val+1) by simp),Nat.add_sub_cancel_left]
  apply List.ofFn_injective
  rw [shift_word,hm,ht]
  apply List.ext_getElem
  · simp [List.length_drop,List.length_take]
  intro j hj hk
  rw [List.getElem_drop,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem path_values (v : Word n → ℝ) (x : Word n) (w : List Bool) :
    pathSum v w x = ∑ i : Fin w.length, v ((w.take (i.val+1)).foldl shift x) := by
  induction w generalizing x with
  | nil => simp [pathSum]
  | cons a w ih =>
    simp only [List.length_cons,Fin.sum_univ_succ,pathSum,ih,List.take_succ_cons,
      List.foldl_cons,Fin.val_zero,List.take_zero,List.foldl_nil,Fin.val_succ]

theorem sweep_path (v : Word n → ℝ) (x y : Word n) :
    sweep (fun i => (v i:ℂ)) (Fin.append x y) = (pathSum v (List.ofFn y) x : ℂ) := by
  rw [path_values,← Fin.sum_congr' _ (show n = (List.ofFn y).length by simp)]
  simp only [Fin.val_cast,register_window,Complex.ofReal_sum,sweep]

theorem eigen_sweep (v : Word n → ℝ) {r : Word n → ℝ} {t : ℝ}
    (he : transition shift (base v) *ᵥ r = t • r) (x : Word n) (m : ℕ) :
    (∑ y : Word m, exp (pathSum v (List.ofFn y) x) * r ((List.ofFn y).foldl shift x)) =
      2^m * t^m * r x := by
  induction m generalizing x with
  | zero => simp [Word,pathSum]
  | succ m ih =>
    rw [sum_cons m (fun w => exp (pathSum v w x) * r (w.foldl shift x))]
    simp only [pathSum,exp_add,List.foldl_cons,mul_assoc,sum_add_distrib,← mul_sum,ih]
    have ht := congrFun he x
    rw [transition_apply,Pi.smul_apply,smul_eq_mul,base,base] at ht
    rw [pow_succ,pow_succ]
    linarith only [congrArg (fun a => (2:ℝ)^m * t^m * a) ht]

open Lean in
run_cmd do
  for nm in #[``end_register,``register_window,``path_values,``sweep_path,``eigen_sweep] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
