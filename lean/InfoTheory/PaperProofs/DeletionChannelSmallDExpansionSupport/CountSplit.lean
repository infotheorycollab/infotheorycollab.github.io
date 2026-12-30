import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FitJoin

/-! Split the count at an arbitrary cut. If the very next position is
forced at rank k, only split k can contribute to the convolution. -/
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

theorem convolution (x z v : List Bool) :
    subseqCount (x ++ z) v = ∑ k ∈ range (v.length+1),
      subseqCount x (v.take k) * subseqCount z (v.drop k) := by
  induction x generalizing v with
  | nil =>
    rw [sum_range_succ']
    cases v with
    | nil => simp [count_empty]
    | cons c v => simp [subseqCount]
  | cons c x ih =>
    cases v with
    | nil => simp [count_empty]
    | cons d v =>
      have hh := ih (d::v)
      rw [sum_range_succ'] at hh
      rw [List.cons_append,subseqCount,sum_range_succ']
      by_cases h : c = d
      · subst d
        simp only [ite_true,List.take_succ_cons,List.drop_succ_cons,subseqCount,
          List.take_zero,List.drop_zero,one_mul,List.length_cons,add_mul,sum_add_distrib] at hh ⊢
        rw [ih v]
        omega
      · simpa only [h,ite_false,add_zero,List.take_succ_cons,List.drop_succ_cons,
          subseqCount,List.take_zero,List.drop_zero,one_mul,List.length_cons] using hh

def Forced (x v : List Bool) (j i : ℕ) : Prop :=
  i < v.length ∧ ∀ a, Embeds x v a → a i = j

theorem forced_split (x z v : List Bool) (i : ℕ) (hf : Forced (x ++ z) v x.length i) :
    subseqCount (x ++ z) v =
      subseqCount x (v.take i) * subseqCount z (v.drop i) := by
  rw [convolution,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_lt hf.1))]
  intro k hk hne
  by_contra h
  obtain ⟨hx,hz⟩ := mul_ne_zero_iff.mp h
  obtain ⟨a,ha⟩ := count_path (Nat.pos_of_ne_zero hx)
  obtain ⟨b,hb⟩ := count_path (Nat.pos_of_ne_zero hz)
  have he := splice_embeds ha hb
  rw [List.take_append_drop] at he
  have hh := hf.2 _ he
  have ht := mem_range.mp hk
  rw [splice,List.length_take,min_eq_left (by omega : k ≤ v.length)] at hh
  have hi := hf.1
  split at hh
  · unfold Embeds at ha
    have := ha.bound i (by rw [List.length_take]; omega)
    omega
  · unfold Embeds at hb
    have := hb.step 0 (i-k) (by omega) (by rw [List.length_drop]; omega)
    omega

open Lean in
run_cmd do
  for nm in #[``convolution,``forced_split] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
