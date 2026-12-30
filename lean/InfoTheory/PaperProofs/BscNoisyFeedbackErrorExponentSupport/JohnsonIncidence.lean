import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The incidence matrices of the binary constant-weight levels. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset
variable {n w j : ℕ}

abbrev level (n w : ℕ) := (univ : Finset (Fin n)).powersetCard w
abbrev Slice (n w : ℕ) := ↥(level n w)

theorem card_level (n w : ℕ) : Fintype.card (Slice n w) = n.choose w := by
  simp [Slice,level]

theorem card_word (x : Slice n w) : x.val.card = w := (mem_powersetCard.mp x.property).2

def inc (n w j : ℕ) : Matrix (Slice n w) (Slice n j) ℝ :=
  Matrix.of fun x y => if y.val ⊆ x.val then 1 else 0

def gram (n w j : ℕ) := inc n w j * (inc n w j)ᵀ

theorem inc_diag (n w : ℕ) : inc n w w = 1 := by
  ext x y
  rw [inc,of_apply,Matrix.one_apply]
  by_cases h : y.val ⊆ x.val
  · have he : y=x := Subtype.ext (eq_of_subset_of_card_le h (by rw [card_word,card_word]))
    simp [he]
  have he : x ≠ y := by rintro rfl; exact h (Subset.refl _)
  simp [h,he]

theorem sum_indicator (n w : ℕ) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (∑ x : Slice n w, if P x.val then (1:ℝ) else 0) = ((level n w).filter P).card := by
  have hh := Finset.sum_attach (level n w) (fun s => if P s then (1:ℝ) else 0)
  conv_rhs at hh => rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simpa only [Slice,Finset.univ_eq_attach] using hh

theorem gram_apply (x y : Slice n w) (j : ℕ) :
    gram n w j x y = (((x.val ∩ y.val).card.choose j):ℝ) := by
  have he : (level n j).filter (fun s => s ⊆ x.val ∩ y.val) =
      (x.val ∩ y.val).powersetCard j := by
    ext s
    simp [level,mem_powersetCard,and_comm]
  rw [gram,Matrix.mul_apply,← card_powersetCard,← he,← sum_indicator]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [inc,of_apply,transpose_apply,subset_inter_iff]
  split_ifs <;> simp_all

theorem up_count (x y : Slice n w) :
    ((inc n (w+1) w)ᵀ * inc n (w+1) w) x y =
      if (x.val ∪ y.val).card ≤ w+1 then
        (((n-(x.val ∪ y.val).card).choose (w+1-(x.val ∪ y.val).card)):ℝ) else 0 := by
  let u := x.val ∪ y.val
  have he : ((inc n (w+1) w)ᵀ * inc n (w+1) w) x y =
      ((level n (w+1)).filter (u ⊆ ·)).card := by
    rw [Matrix.mul_apply,← sum_indicator]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [u,inc,of_apply,transpose_apply,union_subset_iff]
    split_ifs <;> simp_all
  rw [he]
  split
  · rename_i h
    rw [level,card_filter_powersetCard_subset u univ _ (subset_univ _) h,
      Finset.card_univ,Fintype.card_fin]
  · rename_i h
    have hz : (level n (w+1)).filter (u ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs,hu⟩ := mem_filter.mp hs
      exact h ((card_le_card hu).trans_eq (mem_powersetCard.mp hs).2)
    rw [hz]
    simp

theorem up_down (n w : ℕ) :
    (inc n (w+1) w)ᵀ * inc n (w+1) w =
      (if w=0 then 0 else gram n w (w-1)) + ((n:ℝ)-2*w) • (1 : Matrix (Slice n w) _ ℝ) := by
  ext x y
  rw [up_count,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  have hx := card_word x
  have hy := card_word y
  have hn : w ≤ n := by simpa [hx] using (card_le_univ x.val)
  by_cases h : x=y
  · subst y
    rw [union_idempotent,hx]
    by_cases hw : w=0
    · simp [hw]
    rw [ite_eq_right hw,gram_apply,inter_self,hx,Nat.choose_symm (show 1 ≤ w by omega)]
    simp [Nat.cast_sub hn]
    ring
  have hlt : (x.val ∩ y.val).card < w := by
    by_contra! h'
    have h₁ := eq_of_subset_of_card_le inter_subset_left (hx.trans_le h')
    have h₂ := eq_of_subset_of_card_le inter_subset_right (hy.trans_le h')
    exact h (Subtype.ext (h₁.symm.trans h₂))
  have hu := card_inter_add_card_union x.val y.val
  rw [ite_eq_right h,mul_zero,add_zero,ite_eq_right (show w ≠ 0 by omega),gram_apply]
  by_cases he : (x.val ∪ y.val).card ≤ w+1
  · rw [ite_eq_left he,show (x.val ∪ y.val).card = w+1 by omega,
      show (x.val ∩ y.val).card = w-1 by omega]
    simp
  rw [ite_eq_right he,Nat.choose_eq_zero_of_lt (show (x.val ∩ y.val).card < w-1 by omega)]
  simp

theorem raise_inc (n w j : ℕ) (hj : j ≤ w) :
    inc n (w+1) w * inc n w j = ((w:ℝ)+1-j) • inc n (w+1) j := by
  ext x y
  have he : (inc n (w+1) w * inc n w j) x y =
      ((level n w).filter (fun s => s ⊆ x.val ∧ y.val ⊆ s)).card := by
    rw [Matrix.mul_apply,← sum_indicator]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [inc,of_apply]
    split_ifs <;> simp_all
  rw [he,Matrix.smul_apply,smul_eq_mul,inc,of_apply]
  have hh : (level n w).filter (fun s => s ⊆ x.val ∧ y.val ⊆ s) =
      (x.val.powersetCard w).filter (y.val ⊆ ·) := by
    ext s
    simp only [level,mem_filter,mem_powersetCard,subset_univ,true_and]
    tauto
  rw [hh]
  split
  · rename_i h
    rw [card_filter_powersetCard_subset _ _ _ h (by rw [card_word]; exact hj),
      card_word,card_word,show w+1-j=w-j+1 by omega,Nat.choose_succ_self_right,
      Nat.cast_add,Nat.cast_sub hj,Nat.cast_one,mul_one]
    ring
  · rename_i h
    have hz : (x.val.powersetCard w).filter (y.val ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs,hu⟩ := mem_filter.mp hs
      exact h (hu.trans (mem_powersetCard.mp hs).1)
    simp [hz]

theorem raise_gram (n w j : ℕ) (hj : j ≤ w) :
    inc n (w+1) w * gram n w j * (inc n (w+1) w)ᵀ =
      ((w:ℝ)+1-j)^2 • gram n (w+1) j := by
  rw [gram,← Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.transpose_mul,raise_inc n w j hj,
    Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,gram]

end
open Lean Elab Command in
run_cmd do
  for result in #[``card_level,``card_word,``inc_diag,``sum_indicator,``gram_apply,``up_count,
      ``up_down,``raise_inc,``raise_gram] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
