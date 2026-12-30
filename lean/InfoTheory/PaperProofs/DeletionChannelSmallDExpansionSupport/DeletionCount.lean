import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Masks

/-! Mean and exponential moment of the exact number of deletions. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

def deletions (D : Word n) := ∑ i, if D i then 1 else 0

theorem length_read (x D : Word n) : (read x D).length + deletions D = n := by
  induction n with
  | zero => simp [read,deletions]
  | succ n ih =>
    have hh := ih (fun i => x i.succ) (fun i => D i.succ)
    unfold deletions at hh ⊢
    dsimp only at hh
    rw [Fin.sum_univ_succ]
    cases h : D 0
    · rw [show read x D = x 0 :: read (fun i => x i.succ) (fun i => D i.succ)
        by simp [read,h]]
      simp only [List.length_cons,Bool.false_eq_true,ite_false]
      omega
    · rw [show read x D = read (fun i => x i.succ) (fun i => D i.succ) by simp [read,h]]
      simp only [ite_true]
      omega

theorem cons_sum (d : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (∑ D : Word (n+1), weight d D * f (deletions D)) =
      d * (∑ D : Word n, weight d D * f (1 + deletions D)) +
      (1-d) * (∑ D : Word n, weight d D * f (deletions D)) := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,mul_sum]
  simp [e,weight,Fin.prod_univ_succ,deletions,Fin.sum_univ_succ,mul_assoc]

theorem mean_deletions (n : ℕ) (d : ℝ) :
    (∑ D : Word n, weight d D * (deletions D:ℝ)) = n*d := by
  induction n with
  | zero => simp [Word,deletions]
  | succ n ih =>
    rw [cons_sum d (fun k => k)]
    simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,sum_add_distrib,total,ih]
    ring

theorem exp_deletions (n : ℕ) (d : ℝ) :
    (∑ D : Word n, weight d D * exp (deletions D:ℝ)) = (1+d*(exp 1-1))^n := by
  induction n with
  | zero => simp [Word,deletions,weight]
  | succ n ih =>
    rw [cons_sum d (fun k => exp k)]
    simp only [Nat.cast_add,Nat.cast_one,exp_add,show ∀ D : Word n,
      weight d D * (exp 1 * exp (deletions D)) =
        exp 1 * (weight d D * exp (deletions D)) from fun _ => mul_left_comm _ _ _,
      ← mul_sum,ih,pow_succ]
    ring

open Lean in
run_cmd do
  for nm in #[``length_read,``cons_sum,``mean_deletions,``exp_deletions] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
