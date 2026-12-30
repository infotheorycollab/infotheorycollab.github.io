import InfoTheory.Core.Channels

/-! Concatenating disjoint embeddings gives supermultiplicativity for the
actual transition count in the binary deletion channel. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem count_empty (u : List Bool) : subseqCount u [] = 1 := by
  cases u <;> simp [subseqCount]

theorem count_prefix (x z w : List Bool) : subseqCount z w ≤ subseqCount (x ++ z) w := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih =>
    cases w with
    | nil => simp [count_empty]
    | cons b w => simpa only [List.cons_append,subseqCount] using ih.trans (Nat.le_add_right _ _)

theorem count_join (x y z w : List Bool) :
    subseqCount x y * subseqCount z w ≤ subseqCount (x ++ z) (y ++ w) := by
  induction x generalizing y with
  | nil => cases y <;> simp [subseqCount]
  | cons a x ih =>
    cases y with
    | nil => simpa [count_empty] using count_prefix (a::x) z w
    | cons b y =>
      by_cases h : a = b
      · simp only [List.cons_append,subseqCount,h,ite_true,add_mul]
        exact Nat.add_le_add (ih (b::y)) (ih y)
      · simpa only [List.cons_append,subseqCount,h,ite_false,add_zero] using ih (b::y)

theorem count_upper (x y : List Bool) : subseqCount x y ≤ 2^x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [subseqCount]
  | cons a x ih =>
    cases y with
    | nil => simpa [count_empty] using Nat.one_le_pow (x.length+1) 2 (by decide)
    | cons b y =>
      rw [subseqCount,List.length_cons,pow_succ]
      have := ih (b::y)
      have := ih y
      split <;> omega

open Lean in
run_cmd do
  for nm in #[``count_empty,``count_prefix,``count_join,``count_upper] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
