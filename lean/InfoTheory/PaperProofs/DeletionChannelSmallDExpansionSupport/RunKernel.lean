import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMean

/-! Unnormalized continuation weights. The two starting states of the recursion are the complete-run and residual-run tails. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

namespace RunLaw
variable (p : RunLaw)

def more (k : ℕ) := ∑' j : ℕ, p.tail (j+k)

theorem more_step {μ : ℝ} (hm : HasSum p.moment μ) (k : ℕ) :
    p.more k = p.tail k + p.more (k+1) := by
  have hh := ((summable_nat_add_iff k).mpr (p.tail_sum hm).summable).tsum_eq_zero_add
  simpa only [more,Nat.zero_add,show ∀ i, i+1+k = i+(k+1) by omega] using hh

def full (a : Bool) (k : ℕ) : List Bool → ℝ
  | [] => p.tail k
  | b::w => if b = a then full a (k+1) w else p.mass k * full b 0 w

def delayed (a : Bool) (k : ℕ) : List Bool → ℝ
  | [] => p.more k
  | b::w => if b = a then delayed a (k+1) w else p.tail k * p.full b 0 w

theorem full_nonneg (a : Bool) (k : ℕ) (w : List Bool) : 0 ≤ p.full a k w := by
  induction w generalizing a k with
  | nil => exact (p.tail_unit k).1
  | cons b w ih =>
    rw [full]
    split
    · exact ih _ _
    · exact mul_nonneg (p.nonneg _) (ih _ _)

theorem delayed_nonneg (a : Bool) (k : ℕ) (w : List Bool) : 0 ≤ p.delayed a k w := by
  induction w generalizing k with
  | nil => exact tsum_nonneg fun _ => (p.tail_unit _).1
  | cons b w ih =>
    rw [delayed]
    split
    · exact ih _
    · exact mul_nonneg (p.tail_unit _).1 (p.full_nonneg _ _ _)

theorem difference {μ : ℝ} (hm : HasSum p.moment μ) (a : Bool) (k : ℕ) (w : List Bool) :
    p.delayed a k w = p.full a k w + p.delayed a (k+1) w := by
  induction w generalizing k with
  | nil => exact p.more_step hm k
  | cons b w ih =>
    rw [delayed,full,delayed]
    split
    · exact ih _
    · rw [p.tail_step k,add_mul]

theorem full_total (a : Bool) (k : ℕ) (w : List Bool) :
    p.full a k (w ++ [false]) + p.full a k (w ++ [true]) = p.full a k w := by
  induction w generalizing a k with
  | nil =>
    cases a <;> simp [full,p.tail_zero] <;> linarith [p.tail_step k]
  | cons b w ih =>
    simp only [List.cons_append,full]
    split
    · exact ih _ _
    · rw [← mul_add,ih]

theorem delayed_total {μ : ℝ} (hm : HasSum p.moment μ) (a : Bool) (k : ℕ) (w : List Bool) :
    p.delayed a k (w ++ [false]) + p.delayed a k (w ++ [true]) = p.delayed a k w := by
  induction w generalizing k with
  | nil =>
    cases a <;> simp [delayed,full,p.tail_zero] <;> linarith [p.more_step hm k]
  | cons b w ih =>
    simp only [List.cons_append,delayed]
    split
    · exact ih _
    · rw [← mul_add,p.full_total]

end RunLaw

open Lean in
run_cmd do
  for nm in #[``RunLaw.more_step,``RunLaw.full_nonneg,``RunLaw.delayed_nonneg,``RunLaw.difference,``RunLaw.full_total,``RunLaw.delayed_total] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
