import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassOuter

/-! Finite counting tools for random outer maps. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset
open scoped Classical

def count {A : Type} [Fintype A] (P : A → Prop) : ℝ :=
  ((univ.filter P).card:ℝ)

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

lemma count_eq (P : A → Prop) : count P = ∑ a, if P a then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,count]

lemma count_nonneg (P : A → Prop) : 0 ≤ count P := Nat.cast_nonneg _

lemma count_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : count P ≤ count Q :=
  Nat.cast_le.mpr (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ a,h a (mem_filter.mp ha).2⟩))

lemma count_union (P : I → A → Prop) :
    count (fun a => ∃ i, P i a) ≤ ∑ i, count (P i) := by
  simp_rw [count_eq]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    have hu := single_le_sum (f:=fun i => if P i a then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (mem_univ i)
    rwa [if_pos hi] at hu
  next => exact sum_nonneg fun _ _ => by split <;> norm_num

lemma count_exists {E : A → Prop} (h : count E < Fintype.card A) : ∃ a, ¬E a := by
  by_contra! h'
  simp [count,h'] at h

lemma count_set (P : A → Prop) (S : Finset A) (h : ∀ x, P x ↔ x ∈ S) : count P = (S.card:ℝ) :=
  congrArg (fun T : Finset A => (T.card:ℝ)) (Finset.ext fun x => by simp [h])

lemma count_all (P : A → Prop) (I : Type) [Fintype I] [DecidableEq I] :
    count (fun f : I → A => ∀ i, P (f i)) = (count P)^Fintype.card I := by
  let S := univ.filter P
  rw [count_set _ (Fintype.piFinset (fun _ : I => S))
    (fun x => by simp [Fintype.mem_piFinset,S]),Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  rfl

theorem count_onto [AddCommGroup A] [AddCommGroup B]
    {F : A → B} (hadd : ∀ a x, F (a+x) = F a + F x)
    (hs : Function.Surjective F) (P : B → Prop) :
    count (fun a => P (F a)) = Fintype.card A * (count P/Fintype.card B) := by
  choose g hg using hs
  let v (b : B) := if P b then (1:ℝ) else 0
  have hx (x : A) : ∑ y : B, v (F (x+g y)) = count P := by
    simp_rw [hadd,hg]
    rw [count_eq]
    exact Equiv.sum_comp (Equiv.addLeft (F x)) v
  have hy (y : B) : ∑ x, v (F (x+g y)) = count (fun x => P (F x)) := by
    rw [count_eq]
    exact Equiv.sum_comp (Equiv.addRight (g y)) (fun x => v (F x))
  have ht := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _ => hx x)
  rw [sum_comm] at ht
  simp_rw [hy,sum_const,nsmul_eq_mul,card_univ] at ht
  rw [← mul_div_assoc,eq_div_iff (by positivity),mul_comm]
  exact ht

open Lean in
run_cmd do
  for n in #[``count, ``count_eq, ``count_nonneg, ``count_mono, ``count_union,
      ``count_exists, ``count_set, ``count_all, ``count_onto] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
